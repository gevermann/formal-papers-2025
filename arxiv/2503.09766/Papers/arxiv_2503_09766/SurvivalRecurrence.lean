/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.SurvivalProp
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.BorelCantelli

/-!
# Survival Implies Recurrence for the Frog Model and Bi-Directional Firework Process

This module proves Theorem 1.7 (`\label{teo:recor}`, lines 207–210 and 468–508 of
`beta-ressubmissao_SPA-02Out.tex`), together with the
non-recurrence remark when survival has probability zero (lines 201–203), the equality of
recurrence and survival probabilities under finite mean initial population (lines 217–218), and
the analogous recurrence result for the bi-directional firework process `BFW(I)` (Remark 1.8,
lines 212–215).

## Main declarations

- `not_isFrogRecurrent_of_survival_zero`: extinction implies non-recurrence (lines 201–203).
- `frogProcess_rootVisits_eq_survival`: `P(V_0 = ∞) = P(FM(ℤ, L, η) survives)` when `E(η_0) < ∞`
  (lines 217–218).
- `frogProcess_cond_rootVisits_of_survives`: Theorem 1.7 (`\label{teo:recor}`),
  `P(V_0 = ∞ | FM(ℤ, L, η) survives) = 1`.
- `frogProcess_recurrent_of_survives_pos`: positive survival probability with `E(η_0) < ∞` implies
  `IsFrogRecurrent P η L S`.
- `measurableSet_bfwPercolates`: measurability of the bi-directional firework percolation event.
- `bfw_rootVisits_ae_of_percolates`, `bfw_cond_rootVisits_of_percolates`: Remark 1.8 for `BFW(I)`.

## Source correspondence

- Lines 201–203 (`beta-ressubmissao_SPA-02Out.tex`): `not_isFrogRecurrent_of_survival_zero`.
- Theorem 1.7 (`\label{teo:recor}`, lines 207–210 & 468–508):
  `frogProcess_cond_rootVisits_of_survives`, `frogProcess_recurrent_of_survives_pos`.
- Remark 1.8 (lines 212–215): `bfw_rootVisits_ae_of_percolates`,
  `bfw_cond_rootVisits_of_percolates`.
- Lines 217–218: `frogProcess_rootVisits_eq_survival`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Survival-implies-recurrence for the frog model (Theorem 1.7) -/

private lemma measurableSet_limsup_nat {Ω : Type*} [MeasurableSpace Ω] {s : ℕ → Set Ω}
    (hs : ∀ n : ℕ, MeasurableSet (s n)) :
    MeasurableSet (Filter.limsup s Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ hs m

private lemma ae_mem_limsup_of_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ → Set Ω} (hs : ∀ n : ℕ, MeasurableSet (s n))
    (h1 : P (Filter.limsup s Filter.atTop) = 1) :
    ∀ᵐ ω ∂P, ω ∈ Filter.limsup s Filter.atTop := by
  rw [ae_iff]
  exact (prob_compl_eq_one_sub (measurableSet_limsup_nat hs)).trans (by rw [h1, tsub_self])

private lemma tsum_succ_eq_top_of_pos_le_limsup {p : ℕ → ℝ≥0∞}
    (hp_anti : Antitone p) (hp_le1 : ∀ n : ℕ, p n ≤ 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hc_le : ENNReal.ofReal c ≤ Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * p n) Filter.atTop) :
    (∑' n : ℕ, p (n + 1)) = ⊤ := by
  let c' : ℝ := c / 2
  have hc'_pos : 0 < c' := by positivity
  have hlt_lim : ENNReal.ofReal c' <
      Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * p n) Filter.atTop :=
    ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by dsimp [c']; linarith)).trans_le hc_le
  have hfreq_enn : ∃ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal c' < (n : ℝ≥0∞) * p n :=
    Filter.frequently_lt_of_lt_limsup (h := hlt_lim)
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ c' < (n : ℝ) * (p n).toReal := by
    intro N
    obtain ⟨n, hnN, hn_lt⟩ := Filter.frequently_atTop.mp hfreq_enn N
    have hn_ne0 : n ≠ 0 := by
      rintro rfl
      simp at hn_lt
    have hne_top : (n : ℝ≥0∞) * p n ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := n))
        ((hp_le1 n).trans_lt ENNReal.one_lt_top).ne
    have hreal : c' < (n : ℝ) * (p n).toReal := by
      have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hc'_pos.le hne_top).mp hn_lt
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    exact ⟨n, hnN, Nat.one_le_iff_ne_zero.mpr hn_ne0, hreal⟩
  have hex_b : ∃ b : ℕ → ℕ,
      (∀ i : ℕ, 1 ≤ b i ∧ c' < (↑(b i) : ℝ) * (p (b i)).toReal) ∧
        (∀ i : ℕ, 2 * b i ≤ b (i + 1)) := by
    let b : ℕ → ℕ := Nat.rec (hfreq 1).choose fun _ prev ↦ (hfreq (2 * prev)).choose
    refine ⟨b, fun i ↦ ?_, fun i ↦ (hfreq (2 * b i)).choose_spec.1⟩
    cases i with
    | zero => exact (hfreq 1).choose_spec.2
    | succ i => exact (hfreq (2 * b i)).choose_spec.2
  obtain ⟨b, hb_spec, hb_step⟩ := hex_b
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ by
    have hk1 : 1 ≤ b k := (hb_spec k).1
    have h2 : 2 * b k ≤ b (k + 1) := hb_step k
    omega
  have hblock : ∀ i : ℕ,
      c' / 2 ≤ ∑ j ∈ Finset.Ico (b i) (b (i + 1)), (p (j + 1)).toReal := by
    intro i
    have hbi1 : 1 ≤ b (i + 1) := (hb_spec (i + 1)).1
    have hbi1_pos : (0 : ℝ) < (↑(b (i + 1)) : ℝ) := Nat.cast_pos.mpr hbi1
    have h2 : 2 * b i ≤ b (i + 1) := hb_step i
    have hterm : ∀ j ∈ Finset.Ico (b i) (b (i + 1)),
        c' / (↑(b (i + 1)) : ℝ) ≤ (p (j + 1)).toReal := by
      intro j hj
      have hj_lt : j < b (i + 1) := (Finset.mem_Ico.mp hj).2
      have hdiv : c' / (↑(b (i + 1)) : ℝ) ≤ (p (b (i + 1))).toReal :=
        (div_le_iff₀ hbi1_pos).mpr (by rw [mul_comm]; exact (hb_spec (i + 1)).2.le)
      have hmono : (p (b (i + 1))).toReal ≤ (p (j + 1)).toReal :=
        ENNReal.toReal_mono ((hp_le1 (j + 1)).trans_lt ENNReal.one_lt_top).ne
          (hp_anti (by omega))
      exact hdiv.trans hmono
    have hcard : (↑(b (i + 1)) : ℝ) ≤ 2 * ((b (i + 1) - b i : ℕ) : ℝ) := by
      have hnat : b (i + 1) ≤ 2 * (b (i + 1) - b i) := by omega
      exact_mod_cast hnat
    have hhalf : c' / 2 ≤ ((b (i + 1) - b i : ℕ) : ℝ) * (c' / (↑(b (i + 1)) : ℝ)) := by
      rw [div_le_iff₀ zero_lt_two, mul_comm _ (2 : ℝ), ← mul_assoc, mul_div_assoc',
        le_div_iff₀ hbi1_pos]
      have hmul : (↑(b (i + 1)) : ℝ) * c' ≤
          (2 * ((b (i + 1) - b i : ℕ) : ℝ)) * c' :=
        mul_le_mul_of_nonneg_right hcard hc'_pos.le
      linarith
    refine hhalf.trans ?_
    have hsum_const : ∑ _ ∈ Finset.Ico (b i) (b (i + 1)), c' / (↑(b (i + 1)) : ℝ) =
        ((b (i + 1) - b i : ℕ) : ℝ) * (c' / (↑(b (i + 1)) : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [← hsum_const]
    exact Finset.sum_le_sum hterm
  have hsum_Ico : ∀ N : ℕ,
      (N : ℝ) * (c' / 2) ≤ ∑ j ∈ Finset.Ico (b 0) (b N), (p (j + 1)).toReal := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hconsec := Finset.sum_Ico_consecutive (fun j ↦ (p (j + 1)).toReal)
          (hb_mono (Nat.zero_le N)) (hb_mono (Nat.le_succ N))
        rw [← hconsec]
        have hsucc : ((N + 1 : ℕ) : ℝ) * (c' / 2) = (N : ℝ) * (c' / 2) + c' / 2 := by
          push_cast; ring
        rw [hsucc]
        exact add_le_add ih (hblock N)
  by_contra hne_top
  have hsum : Summable (fun j : ℕ ↦ (p (j + 1)).toReal) :=
    ENNReal.summable_toReal hne_top
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' j : ℕ, (p (j + 1)).toReal) / (c' / 2))
  have hc2_pos : 0 < c' / 2 := by positivity
  have hlt : ∑' j : ℕ, (p (j + 1)).toReal < (N : ℝ) * (c' / 2) :=
    (div_lt_iff₀ hc2_pos).mp hN
  have hle_tsum : ∑ j ∈ Finset.Ico (b 0) (b N), (p (j + 1)).toReal ≤
      ∑' j : ℕ, (p (j + 1)).toReal := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ (p (j + 1)).toReal)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans ?_
    exact hsum.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg
  linarith [hsum_Ico N]

private lemma siteBundle_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) {g : ℕ → ℤ} (hg : Function.Injective g)
    (A : ℕ → Set (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)))) (hA : ∀ x : ℕ, MeasurableSet (A x)) :
    let F : ℕ → Set Ω := fun x ↦
      (fun ω ↦ (η ω (g x), (fun i ↦ L ω (g x) i, fun i n ↦ S ω (g x) i n))) ⁻¹' A x
    (∀ x : ℕ, MeasurableSet (F x)) ∧ iIndepSet F P := by
  intro F
  have hm_bundle : ∀ z : ℤ,
      Measurable (fun ω ↦ (η ω z, (fun i ↦ L ω z i, fun i n ↦ S ω z i n))) := fun z ↦
    (hfrog.measurable_η z).prodMk ((measurable_pi_iff.mpr fun i ↦ hfrog.measurable_L z i).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦ hfrog.measurable_S z i n))
  have hF_meas : ∀ x : ℕ, MeasurableSet (F x) := fun x ↦ (hm_bundle (g x)) (hA x)
  refine ⟨hF_meas, (iIndepSet_iff_meas_biInter hF_meas).mpr fun s ↦ ?_⟩
  have hind := (frogProcess_iIndepFun_siteBundle hfrog).precomp hg
  exact hind.measure_inter_preimage_eq_mul s fun x _ ↦ hA x

private lemma frogProcess_ae_survives_imp_rootVisits_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hsurv_pos : 0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)}) :
    ∀ᵐ ω ∂P, FrogSurvives (η ω) (L ω) (S ω) → frogRootVisits (η ω) (L ω) (S ω) = ⊤ := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  have hE_ne0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ 0 := by
    intro h0
    exact hsurv_pos.ne' (frogProcess_survives_zero_of_expectation_zero hfrog h0)
  have hEN_pos : 0 < (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal := ENNReal.toReal_pos hE_ne0 hE_fin
  have hη1_pos : 0 < P {ω | 1 ≤ η ω 0} := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae0 : ∀ᵐ ω ∂P, (η ω 0 : ℝ≥0∞) = 0 := by
      rw [ae_iff]
      have hsub : {ω | ¬ (η ω 0 : ℝ≥0∞) = 0} = {ω | 1 ≤ η ω 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Nat.cast_eq_zero]
        omega
      rwa [hsub]
    have hE0 : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) = 0 := by
      rw [lintegral_congr_ae hae0, lintegral_zero]
    exact hE_ne0 hE0
  have hlim_ge : (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≤
      Filter.limsup (fun n : ℕ ↦
        (n : ℝ≥0∞) * P {ω | (n : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) Filter.atTop := by
    by_contra! hlt
    exact hsurv_pos.ne' (frogProcess_survives_zero_of_limsup_lt hfrog hE_fin hlt)
  have hdiv_eq : (1 : ℝ≥0∞) / (2 * ∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (1 / (2 * (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P).toReal)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hE_fin]
  have htsum_max :
      (∑' n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) = ⊤ := by
    refine tsum_succ_eq_top_of_pos_le_limsup
      (fun a b hab ↦ measure_mono fun ω hω ↦
        (ENat.natCast_le_natCast.mpr hab).trans hω)
      (fun _ ↦ prob_le_one) (by positivity) (hdiv_eq ▸ hlim_ge)
  have htsum_right :
      (∑' n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0}) = ⊤ := by
    by_contra hne_top
    have hle :
        (∑' n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogMaxDisp (L ω) (S ω) 0 0}) ≤
          2 * ∑' n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun n ↦ frogProcess_maxDisp_tail_le_two_mul hfrog 0 0 (n + 1)
    rw [htsum_max, top_le_iff] at hle
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hne_top hle
  have htsum_left :
      (∑' n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) 0 0}) = ⊤ := by
    have hrew : ∀ n : ℕ, P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) 0 0} =
        P {ω | ((n + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} :=
      fun n ↦ frogProcess_leftDisp_tail_eq_rightDisp_tail hfrog 0 0 (n + 1)
    simp_rw [hrew]
    exact htsum_right
  let E_left (x : ℕ) : Set Ω :=
    {ω | 1 ≤ η ω ((x + 1 : ℕ) : ℤ) ∧
      ((x + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) ((x + 1 : ℕ) : ℤ) 0}
  let E_right (x : ℕ) : Set Ω :=
    {ω | 1 ≤ η ω (-((x + 1 : ℕ) : ℤ)) ∧
      ((x + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) (-((x + 1 : ℕ) : ℤ)) 0}
  let A_left (x : ℕ) : Set (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ))) :=
    {u | 1 ≤ u.1} ∩ ⋃ n : ℕ, {u | (n : ℕ∞) ≤ u.2.1 0} ∩
      {u | ((x + 1 : ℕ) : ℤ) ≤ ((x + 1 : ℕ) : ℤ) - u.2.2 0 n}
  let A_right (x : ℕ) : Set (ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ))) :=
    {u | 1 ≤ u.1} ∩ ⋃ n : ℕ, {u | (n : ℕ∞) ≤ u.2.1 0} ∩
      {u | ((x + 1 : ℕ) : ℤ) ≤ u.2.2 0 n - (-((x + 1 : ℕ) : ℤ))}
  have hA_left_meas : ∀ x : ℕ, MeasurableSet (A_left x) := fun x ↦ by
    refine (measurable_fst (MeasurableSet.of_discrete (s := Set.Ici 1))).inter
      (MeasurableSet.iUnion fun n ↦ ?_)
    have hm1 : Measurable fun u : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦ u.2.1 0 :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    have hm2 : Measurable fun u : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦
        ((x + 1 : ℕ) : ℤ) - u.2.2 0 n := by fun_prop
    exact (hm1 (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))).inter
      (hm2 (measurableSet_Ici (a := ((x + 1 : ℕ) : ℤ))))
  have hA_right_meas : ∀ x : ℕ, MeasurableSet (A_right x) := fun x ↦ by
    refine (measurable_fst (MeasurableSet.of_discrete (s := Set.Ici 1))).inter
      (MeasurableSet.iUnion fun n ↦ ?_)
    have hm1 : Measurable fun u : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦ u.2.1 0 :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    have hm2 : Measurable fun u : ℕ × ((ℕ → ℕ∞) × (ℕ → ℕ → ℤ)) ↦
        u.2.2 0 n - (-((x + 1 : ℕ) : ℤ)) := by fun_prop
    exact (hm1 (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞)))).inter
      (hm2 (measurableSet_Ici (a := ((x + 1 : ℕ) : ℤ))))
  have hE_left_eq : ∀ x : ℕ, E_left x =
      (fun ω ↦ (η ω ((x + 1 : ℕ) : ℤ),
        (fun i ↦ L ω ((x + 1 : ℕ) : ℤ) i, fun i n ↦ S ω ((x + 1 : ℕ) : ℤ) i n))) ⁻¹'
        A_left x := fun x ↦ by
    ext ω
    simp only [E_left, A_left, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    exact and_congr_right fun _ ↦ le_frogLeftDisp_iff (hfrog.start_at ω _ 0) (x + 1)
  have hE_right_eq : ∀ x : ℕ, E_right x =
      (fun ω ↦ (η ω (-((x + 1 : ℕ) : ℤ)),
        (fun i ↦ L ω (-((x + 1 : ℕ) : ℤ)) i, fun i n ↦ S ω (-((x + 1 : ℕ) : ℤ)) i n))) ⁻¹'
        A_right x := fun x ↦ by
    ext ω
    simp only [E_right, A_right, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    exact and_congr_right fun _ ↦ le_frogRightDisp_iff (hfrog.start_at ω _ 0) (x + 1)
  have hleft_bundle := siteBundle_iIndepSet hfrog
    (g := fun x : ℕ ↦ ((x + 1 : ℕ) : ℤ))
    ((Nat.cast_injective (R := ℤ)).comp Nat.succ_injective)
    A_left hA_left_meas
  have hright_bundle := siteBundle_iIndepSet hfrog
    (g := fun x : ℕ ↦ -((x + 1 : ℕ) : ℤ))
    (neg_injective.comp ((Nat.cast_injective (R := ℤ)).comp Nat.succ_injective))
    A_right hA_right_meas
  have hE_left_meas : ∀ x : ℕ, MeasurableSet (E_left x) := fun x ↦ by
    rw [hE_left_eq x]; exact hleft_bundle.1 x
  have hE_right_meas : ∀ x : ℕ, MeasurableSet (E_right x) := fun x ↦ by
    rw [hE_right_eq x]; exact hright_bundle.1 x
  have hE_left_eq_fn : E_left = fun x ↦
      (fun ω ↦ (η ω ((x + 1 : ℕ) : ℤ),
        (fun i ↦ L ω ((x + 1 : ℕ) : ℤ) i, fun i n ↦ S ω ((x + 1 : ℕ) : ℤ) i n))) ⁻¹'
        A_left x := funext hE_left_eq
  have hE_right_eq_fn : E_right = fun x ↦
      (fun ω ↦ (η ω (-((x + 1 : ℕ) : ℤ)),
        (fun i ↦ L ω (-((x + 1 : ℕ) : ℤ)) i, fun i n ↦ S ω (-((x + 1 : ℕ) : ℤ)) i n))) ⁻¹'
        A_right x := funext hE_right_eq
  have hE_left_indep : iIndepSet E_left P := hE_left_eq_fn ▸ hleft_bundle.2
  have hE_right_indep : iIndepSet E_right P := hE_right_eq_fn ▸ hright_bundle.2
  have hE_left_prob : ∀ x : ℕ, P (E_left x) =
      P {ω | 1 ≤ η ω 0} * P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) 0 0} := by
    intro x
    let z : ℤ := ((x + 1 : ℕ) : ℤ)
    have hinter : P (E_left x) =
        P {ω | 1 ≤ η ω z} * P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) z 0} :=
      (frogProcess_indep_η_leftDisp hfrog).measure_inter_preimage_eq_mul
        ((fun f : ℤ → ℕ ↦ f z) ⁻¹' Set.Ici 1)
        ((fun g : ℤ × ℕ → ℕ∞ ↦ g (z, 0)) ⁻¹' Set.Ici ((x + 1 : ℕ) : ℕ∞))
        ((measurable_pi_apply z) (measurableSet_Ici (a := 1)))
        ((measurable_pi_apply (z, 0)) (MeasurableSet.of_discrete (s := Set.Ici _)))
    have hη_eq : P {ω | 1 ≤ η ω z} = P {ω | 1 ≤ η ω 0} :=
      (hfrog.identDistrib_η z).measure_mem_eq (measurableSet_Ici (a := 1))
    have hD_eq : P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) z 0} =
        P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) 0 0} :=
      (frogProcess_identDistrib_leftDisp hfrog z 0).measure_mem_eq
        (MeasurableSet.of_discrete (s := Set.Ici _))
    rw [hinter, hη_eq, hD_eq]
  have hE_right_prob : ∀ x : ℕ, P (E_right x) =
      P {ω | 1 ≤ η ω 0} * P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} := by
    intro x
    let z : ℤ := -((x + 1 : ℕ) : ℤ)
    have hinter : P (E_right x) =
        P {ω | 1 ≤ η ω z} * P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z 0} :=
      (frogProcess_indep_η_rightDisp hfrog).measure_inter_preimage_eq_mul
        ((fun f : ℤ → ℕ ↦ f z) ⁻¹' Set.Ici 1)
        ((fun g : ℤ × ℕ → ℕ∞ ↦ g (z, 0)) ⁻¹' Set.Ici ((x + 1 : ℕ) : ℕ∞))
        ((measurable_pi_apply z) (measurableSet_Ici (a := 1)))
        ((measurable_pi_apply (z, 0)) (MeasurableSet.of_discrete (s := Set.Ici _)))
    have hη_eq : P {ω | 1 ≤ η ω z} = P {ω | 1 ≤ η ω 0} :=
      (hfrog.identDistrib_η z).measure_mem_eq (measurableSet_Ici (a := 1))
    have hD_eq : P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z 0} =
        P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} :=
      (frogProcess_identDistrib_rightDisp hfrog z 0).measure_mem_eq
        (MeasurableSet.of_discrete (s := Set.Ici _))
    rw [hinter, hη_eq, hD_eq]
  have hsum_left : (∑' x : ℕ, P (E_left x)) = ⊤ := by
    simp_rw [hE_left_prob, ENNReal.tsum_mul_left, htsum_left, ENNReal.mul_top hη1_pos.ne']
  have hsum_right : (∑' x : ℕ, P (E_right x)) = ⊤ := by
    simp_rw [hE_right_prob, ENNReal.tsum_mul_left, htsum_right, ENNReal.mul_top hη1_pos.ne']
  have hlim_left_ae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E_left Filter.atTop :=
    ae_mem_limsup_of_eq_one hE_left_meas
      (ProbabilityTheory.measure_limsup_eq_one hE_left_meas hE_left_indep hsum_left)
  have hlim_right_ae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E_right Filter.atTop :=
    ae_mem_limsup_of_eq_one hE_right_meas
      (ProbabilityTheory.measure_limsup_eq_one hE_right_meas hE_right_indep hsum_right)
  filter_upwards [frogProcess_ae_nn hfrog, frogProcess_ae_unbounded hfrog, hlim_left_ae,
    hlim_right_ae] with ω hnn hunb hleft hright hsurv
  have hleft_inf : Set.Infinite {x : ℕ | 1 ≤ x ∧ 1 ≤ η ω (x : ℤ) ∧
      (x : ℕ∞) ≤ frogLeftDisp (L ω) (S ω) (x : ℤ) 0} := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hleft
    refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
    obtain ⟨m, hmN, hm⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hleft N)
    exact ⟨m + 1, ⟨by omega, hm.1, hm.2⟩, by omega⟩
  have hright_inf : Set.Infinite {x : ℕ | 1 ≤ x ∧ 1 ≤ η ω (-(x : ℤ)) ∧
      (x : ℕ∞) ≤ frogRightDisp (L ω) (S ω) (-(x : ℤ)) 0} := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hright
    refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
    obtain ⟨m, hmN, hm⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hright N)
    exact ⟨m + 1, ⟨by omega, hm.1, hm.2⟩, by omega⟩
  rcases frogSurvives_forall_pos_or_neg_visited hsurv (hfrog.start_at ω) hnn hunb with hpos | hneg
  · exact frogRootVisits_top_of_pos_frequently hpos (hfrog.start_at ω) hnn hleft_inf
  · exact frogRootVisits_top_of_neg_frequently hneg (hfrog.start_at ω) hnn hright_inf

/-- If `FM(ℤ, L, η)` survives with probability `0`, then it is not recurrent. -/
theorem not_isFrogRecurrent_of_survival_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hsurv : P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0) :
    ¬ IsFrogRecurrent P η L S := by
  rw [isFrogRecurrent_iff, not_lt, nonpos_iff_eq_zero]
  exact le_antisymm ((frogRecurrent_le_survival P).trans hsurv.le) bot_le

/-- If `E(η_0) < ∞`, then `P(V_0 = ∞) = P(FM(ℤ, L, η) survives)`. -/
theorem frogProcess_rootVisits_eq_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤) :
    P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} =
      P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  by_cases h0 : P {ω | FrogSurvives (η ω) (L ω) (S ω)} = 0
  · have hzero : P {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} = 0 :=
      le_antisymm ((frogRecurrent_le_survival P).trans h0.le) bot_le
    rw [hzero, h0]
  · have hae :=
      frogProcess_ae_survives_imp_rootVisits_eq_top hfrog hE_fin (pos_iff_ne_zero.mpr h0)
    exact le_antisymm (frogRecurrent_le_survival P) (measure_mono_ae hae)

/-- If `E(η_0) < ∞` and `P(FM(ℤ, L, η) survives) > 0`, then vertex `0` is visited infinitely often
almost surely conditioned on survival. -/
theorem frogProcess_cond_rootVisits_of_survives {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hsurv_pos : 0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)}) :
    (ProbabilityTheory.cond P {ω | FrogSurvives (η ω) (L ω) (S ω)})
      {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤} = 1 := by
  let _ : IsProbabilityMeasure P := hfrog.isProbabilityMeasure
  let A : Set Ω := {ω | FrogSurvives (η ω) (L ω) (S ω)}
  let B : Set Ω := {ω | frogRootVisits (η ω) (L ω) (S ω) = ⊤}
  have hA_meas : MeasurableSet A :=
    measurableSet_frogSurvives hfrog.measurable_η hfrog.measurable_L hfrog.measurable_S
  have hae := frogProcess_ae_survives_imp_rootVisits_eq_top hfrog hE_fin hsurv_pos
  have hinter_eq : P (A ∩ B) = P A := le_antisymm (measure_mono Set.inter_subset_left)
    (measure_mono_ae (hae.mono fun ω hω hA ↦ ⟨hA, hω hA⟩))
  rw [ProbabilityTheory.cond_apply hA_meas P B, hinter_eq,
    ENNReal.inv_mul_cancel hsurv_pos.ne' (measure_ne_top P A)]

/-- If `E(η_0) < ∞` and `P(FM(ℤ, L, η) survives) > 0`, then `FM(ℤ, L, η)` is recurrent. -/
theorem frogProcess_recurrent_of_survives_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    (hfrog : IsFrogProcess P η L S) (hE_fin : (∫⁻ ω, (η ω 0 : ℝ≥0∞) ∂P) ≠ ⊤)
    (hsurv_pos : 0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)}) :
    IsFrogRecurrent P η L S := by
  rw [isFrogRecurrent_iff, frogProcess_rootVisits_eq_survival hfrog hE_fin]
  exact hsurv_pos

/-! ### Recurrence for the bi-directional firework process (Remark 1.8) -/

private lemma measurableSet_bfwNewAware_and_bfwAware {Ω : Type*} [MeasurableSpace Ω]
    {I : Ω → ℤ → ℕ∞} (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z)) (n : ℕ) :
    ∀ z : ℤ, MeasurableSet {ω | z ∈ bfwNewAware (I ω) n} ∧
      MeasurableSet {ω | z ∈ bfwAware (I ω) n} := by
  induction n with
  | zero =>
      intro z
      by_cases hz : z = 0 <;> simp [hz]
  | succ n ih =>
      intro z
      have hnew : MeasurableSet {ω | z ∈ bfwNewAware (I ω) (n + 1)} := by
        rw [show {ω | z ∈ bfwNewAware (I ω) (n + 1)} =
            ⋃ u : ℤ, {ω | u ∈ bfwNewAware (I ω) n} ∩ {ω | z ∈ bfwAware (I ω) n}ᶜ ∩
              {ω | (Int.natAbs (z - u) : ℕ∞) ≤ I ω u} by
          ext ω
          simp only [bfwNewAware_succ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_compl_iff, exists_prop, and_assoc]]
        exact MeasurableSet.iUnion fun u ↦ (((ih u).1.inter (ih z).2.compl)).inter
          (hI_meas u (MeasurableSet.of_discrete (s := Set.Ici (Int.natAbs (z - u) : ℕ∞))))
      have haw : MeasurableSet {ω | z ∈ bfwAware (I ω) (n + 1)} := by
        rw [show {ω | z ∈ bfwAware (I ω) (n + 1)} =
            {ω | z ∈ bfwAware (I ω) n} ∪ {ω | z ∈ bfwNewAware (I ω) (n + 1)} by
          ext ω
          simp [bfwAware_succ]]
        exact (ih z).2.union hnew
      exact ⟨hnew, haw⟩

/-- Measurability of the bi-directional firework percolation event `{ω | BfwPercolates (I ω)}`. -/
theorem measurableSet_bfwPercolates {Ω : Type*} [MeasurableSpace Ω] {I : Ω → ℤ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z)) :
    MeasurableSet {ω | BfwPercolates (I ω)} := by
  rw [show {ω | BfwPercolates (I ω)} =
      ⋂ N : ℕ, ⋃ z : ℤ, ⋃ (_ : N ≤ Int.natAbs z), ⋃ n : ℕ, {ω | z ∈ bfwAware (I ω) n} by
    ext ω
    simp only [bfwPercolates_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hinf N
      by_contra! hall
      refine hinf ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun z hz ↦ ?_)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      have hlt := hall z
      have hnot : ¬ N ≤ Int.natAbs z := fun hN ↦ hlt hN n hn
      simp only [Set.mem_Icc]
      omega
    · intro hbig hfin
      obtain ⟨z, hzN, n, hn⟩ := hbig (hfin.toFinset.sup Int.natAbs + 1)
      have hle := Finset.le_sup (f := Int.natAbs)
        (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨n, hn⟩))
      omega]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun z ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun n ↦
      (measurableSet_bfwNewAware_and_bfwAware hI_meas n z).2

private lemma bfwAware_segment (I : ℤ → ℕ∞) :
    ∀ (n : ℕ) {z w : ℤ}, z ∈ bfwAware I n → ((0 ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ 0)) →
      w ∈ bfwAware I n := by
  intro n
  induction n with
  | zero =>
      intro z w hz hw
      rw [bfwAware_zero, Set.mem_singleton_iff] at hz
      subst hz
      rcases hw with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [show w = 0 by omega]
  | succ n ih =>
      intro z w hz hw
      rw [bfwAware_succ] at hz
      rcases hz with hz | hz
      · exact bfwAware_mono I (Nat.le_succ n) (ih hz hw)
      · rw [bfwNewAware_succ, Set.mem_iUnion₂] at hz
        obtain ⟨u, hu, _, hdist⟩ := hz
        by_cases hwu : (0 ≤ w ∧ w ≤ u) ∨ (u ≤ w ∧ w ≤ 0)
        · exact bfwAware_mono I (Nat.le_succ n) (ih (bfwNewAware_subset_bfwAware I n hu) hwu)
        · by_cases hwn : w ∈ bfwAware I n
          · exact bfwAware_mono I (Nat.le_succ n) hwn
          · refine (bfwAware_succ I n).symm ▸ Or.inr ?_
            rw [bfwNewAware_succ, Set.mem_iUnion₂]
            have hle : Int.natAbs (w - u) ≤ Int.natAbs (z - u) := by omega
            exact ⟨u, hu, hwn, (ENat.natCast_le_natCast.mpr hle).trans hdist⟩

private lemma bfwPercolates_forall_pos_or_neg_aware {I : ℤ → ℕ∞} (hperc : BfwPercolates I) :
    (∀ x : ℕ, (x : ℤ) ∈ ⋃ n : ℕ, bfwAware I n) ∨
      (∀ x : ℕ, -(x : ℤ) ∈ ⋃ n : ℕ, bfwAware I n) := by
  rw [bfwPercolates_iff] at hperc
  by_contra hnot
  rw [not_or, not_forall, not_forall] at hnot
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hnot
  simp only [Set.mem_iUnion, not_exists] at hx₁ hx₂
  refine hperc ((Set.finite_Icc (-(x₂ : ℤ)) (x₁ : ℤ)).subset fun z hz ↦ ?_)
  obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp hz
  simp only [Set.mem_Icc]
  exact ⟨by
      by_contra! hlt
      exact hx₂ n (bfwAware_segment I n hzn (Or.inr ⟨hlt.le, by omega⟩)),
    by
      by_contra! hgt
      exact hx₁ n (bfwAware_segment I n hzn (Or.inl ⟨by omega, hgt.le⟩))⟩

private lemma one_sub_sum_le_prod_one_sub {r : ℕ → ℝ} (s : Finset ℕ)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    1 - ∑ i ∈ s, r i ≤ ∏ i ∈ s, (1 - r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hrs : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1 := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
      have hra := hr a (Finset.mem_insert_self a s)
      have hih := ih hrs
      have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - r i) :=
        Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hrs i hi).2
      have hsum_nn : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i hi ↦ (hrs i hi).1
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith

private lemma not_summable_tail_of_prod_sq_summable {q r : ℕ → ℝ} {q₀ : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_le : ∀ i : ℕ, q₀ ≤ q i)
    (hq_eq : ∀ i : ℕ, q i = 1 - r i) (hr_nn : ∀ i : ℕ, 0 ≤ r i) (hr_le1 : ∀ i : ℕ, r i ≤ 1)
    (hsum_sq : Summable fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), (q i) ^ 2) :
    ¬ Summable r := by
  have htend_sq : Tendsto (fun n : ℕ ↦ (∏ i ∈ Finset.range (n + 1), q i) ^ 2)
      atTop (nhds 0) := by
    simpa only [Finset.prod_pow] using hsum_sq.tendsto_atTop_zero
  have htend : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ (hq₀_pos.trans_le (hq₀_le i)).le)
  intro hr_sum
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hr_sum.tendsto_sum_tsum_nat.eventually
      (eventually_gt_nhds (sub_lt_self _ (by norm_num : (0 : ℝ) < 1 / 2))))
  have hprod_N_pos : 0 < ∏ i ∈ Finset.range N, q i :=
    Finset.prod_pos fun i _ ↦ hq₀_pos.trans_le (hq₀_le i)
  have hc_pos : 0 < (∏ i ∈ Finset.range N, q i) * (1 / 2) := by positivity
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_lt_nhds hc_pos))
  let n : ℕ := max N n₀
  have hNn : N ≤ n + 1 := by omega
  have hsum_Ico_lt : ∑ i ∈ Finset.Ico N (n + 1), r i < 1 / 2 := by
    have hadd := Finset.sum_range_add_sum_Ico r hNn
    have hle_tsum : ∑ i ∈ Finset.range (n + 1), r i ≤ ∑' i : ℕ, r i :=
      hr_sum.sum_le_tsum _ fun _ _ ↦ hr_nn _
    have hN_gt : (∑' i : ℕ, r i) - 1 / 2 < ∑ i ∈ Finset.range N, r i := hN N le_rfl
    linarith
  have hprod_tail : 1 / 2 ≤ ∏ i ∈ Finset.Ico N (n + 1), q i := by
    have h1 : 1 - ∑ i ∈ Finset.Ico N (n + 1), r i ≤
        ∏ i ∈ Finset.Ico N (n + 1), (1 - r i) :=
      one_sub_sum_le_prod_one_sub _ fun i _ ↦ ⟨hr_nn i, hr_le1 i⟩
    simp_rw [← hq_eq] at h1
    linarith
  have hprod_low : (∏ i ∈ Finset.range N, q i) * (1 / 2) ≤
      ∏ i ∈ Finset.range (n + 1), q i := by
    rw [← Finset.prod_range_mul_prod_Ico q hNn]
    exact mul_le_mul_of_nonneg_left hprod_tail hprod_N_pos.le
  linarith [hn₀ n (le_max_right N n₀)]

private lemma bfw_atom_zero_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℤ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_ge : ¬ P.real {ω | I ω 0 = 0} < 1) :
    P {ω | BfwPercolates (I ω)} = 0 := by
  have hq0_eq1 : P {ω | I ω 0 = 0} = 1 :=
    le_antisymm prob_le_one
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr
        (not_lt.mp h0_ge))
  have hnull_z : ∀ z : ℤ, P {ω | I ω z ≠ 0} = 0 := fun z ↦ by
    have hid := (hI_ident z).measure_mem_eq (MeasurableSet.of_discrete (s := ({0} : Set ℕ∞)))
    change P ((fun ω ↦ I ω z) ⁻¹' {0}) = P {ω | I ω 0 = 0} at hid
    rw [show {ω | I ω z ≠ 0} = ((fun ω ↦ I ω z) ⁻¹' {0})ᶜ from rfl,
      prob_compl_eq_one_sub (hI_meas z MeasurableSet.of_discrete), hid, hq0_eq1, tsub_self]
  refine le_antisymm
    ((measure_mono fun ω hperc ↦ ?_).trans (measure_iUnion_null hnull_z).le) bot_le
  change BfwPercolates (I ω) at hperc
  rw [bfwPercolates_iff] at hperc
  by_contra hall
  simp only [Set.mem_iUnion, ne_eq, not_exists] at hall
  refine hperc ((Set.finite_singleton 0).subset (Set.iUnion_subset fun n ↦ ?_))
  induction n with
  | zero => simp
  | succ n ih =>
      rw [bfwAware_succ]
      refine Set.union_subset ih ?_
      rw [bfwNewAware_succ]
      refine Set.iUnion₂_subset fun u hu z ⟨_, hle⟩ ↦ ?_
      have hu0 := Set.mem_singleton_iff.mp (ih (bfwNewAware_subset_bfwAware _ n hu))
      rw [hu0, not_ne_iff.mp (hall 0)] at hle
      simp only [nonpos_iff_eq_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at hle
      simp [show z = 0 by omega]

private lemma bfw_tail_iIndepSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Ω → ℤ → ℕ∞} (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    {g : ℕ → ℤ} (hg : Function.Injective g) :
    let E : ℕ → Set Ω := fun x ↦ {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω (g x)}
    (∀ x : ℕ, MeasurableSet (E x)) ∧ iIndepSet E P := by
  intro E
  have hE_meas : ∀ x : ℕ, MeasurableSet (E x) := fun x ↦
    (hI_meas (g x)) (MeasurableSet.of_discrete (s := Set.Ici ((x + 1 : ℕ) : ℕ∞)))
  refine ⟨hE_meas, (iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦ ?_⟩
  exact (hI_indep.precomp hg).measure_inter_preimage_eq_mul s fun x _ ↦
    MeasurableSet.of_discrete (s := Set.Ici ((x + 1 : ℕ) : ℕ∞))

/-- Almost surely under an i.i.d. bi-directional firework process with `P(I_0 = 0) > 0`,
percolation implies infinitely many vertices `x` are aware and satisfy `|x| ≤ I_x`. -/
theorem bfw_rootVisits_ae_of_percolates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Ω → ℤ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_pos : 0 < P.real {ω | I ω 0 = 0}) :
    ∀ᵐ ω ∂P, BfwPercolates (I ω) →
      {x : ℤ | x ∈ (⋃ n : ℕ, bfwAware (I ω) n) ∧ (Int.natAbs x : ℕ∞) ≤ I ω x}.Infinite := by
  let _ : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  by_cases h0_lt : P.real {ω | I ω 0 = 0} < 1
  · by_cases hperc0 : P {ω | BfwPercolates (I ω)} = 0
    · have hae_not : ∀ᵐ ω ∂P, ¬ BfwPercolates (I ω) := by
        rw [ae_iff]
        simpa [not_not] using hperc0
      exact hae_not.mono fun _ hnot hperc ↦ False.elim (hnot hperc)
    · have hsum_sq : Summable fun n : ℕ ↦
          ∏ i ∈ Finset.range (n + 1), (P.real {ω | I ω 0 ≤ (i : ℕ∞)}) ^ 2 := by
        by_contra hnsum
        exact hperc0 (bfw_percolates_zero_of_not_summable_sq P hI_meas hI_indep hI_ident
          h0_pos h0_lt hnsum)
      let q (i : ℕ) : ℝ := P.real {ω | I ω 0 ≤ (i : ℕ∞)}
      let r (i : ℕ) : ℝ := P.real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I ω 0}
      have hq_eq : ∀ i : ℕ, q i = 1 - r i := fun i ↦ by
        have hmeas_s : MeasurableSet {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I ω 0} :=
          (hI_meas 0) (MeasurableSet.of_discrete (s := Set.Ici ((i + 1 : ℕ) : ℕ∞)))
        dsimp [q, r]
        rw [Measure.real, Measure.real,
          show {ω | I ω 0 ≤ (i : ℕ∞)} = ({ω | ((i + 1 : ℕ) : ℕ∞) ≤ I ω 0})ᶜ by
            ext ω; simp [ENat.add_one_le_iff (ENat.natCast_ne_top i)],
          prob_compl_eq_one_sub hmeas_s,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      have hq₀_le : ∀ i : ℕ, P.real {ω | I ω 0 = 0} ≤ q i := fun i ↦
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω (h : I ω 0 = 0) ↦ by
          simp only [Set.mem_ofPred_eq]; rw [h]; exact bot_le)
      have hnsum_r : ¬ Summable r :=
        not_summable_tail_of_prod_sq_summable h0_pos hq₀_le hq_eq
          (fun _ ↦ ENNReal.toReal_nonneg)
          (fun _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
          hsum_sq
      have htsum_0 : (∑' i : ℕ, P {ω | ((i + 1 : ℕ) : ℕ∞) ≤ I ω 0}) = ⊤ := by
        by_contra hne_top
        exact hnsum_r (ENNReal.summable_toReal hne_top)
      have hpos_bundle := bfw_tail_iIndepSet hI_meas hI_indep
        (g := fun x : ℕ ↦ ((x + 1 : ℕ) : ℤ))
        ((Nat.cast_injective (R := ℤ)).comp Nat.succ_injective)
      have hneg_bundle := bfw_tail_iIndepSet hI_meas hI_indep
        (g := fun x : ℕ ↦ -((x + 1 : ℕ) : ℤ))
        (neg_injective.comp ((Nat.cast_injective (R := ℤ)).comp Nat.succ_injective))
      have htsum_pos :
          (∑' x : ℕ, P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω ((x + 1 : ℕ) : ℤ)}) = ⊤ := by
        have heq : ∀ x : ℕ, P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω ((x + 1 : ℕ) : ℤ)} =
            P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω 0} := fun x ↦
          (hI_ident ((x + 1 : ℕ) : ℤ)).measure_mem_eq
            (MeasurableSet.of_discrete (s := Set.Ici ((x + 1 : ℕ) : ℕ∞)))
        simp_rw [heq]
        exact htsum_0
      have htsum_neg :
          (∑' x : ℕ, P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω (-((x + 1 : ℕ) : ℤ))}) = ⊤ := by
        have heq : ∀ x : ℕ, P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω (-((x + 1 : ℕ) : ℤ))} =
            P {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω 0} := fun x ↦
          (hI_ident (-((x + 1 : ℕ) : ℤ))).measure_mem_eq
            (MeasurableSet.of_discrete (s := Set.Ici ((x + 1 : ℕ) : ℕ∞)))
        simp_rw [heq]
        exact htsum_0
      have hae_pos : ∀ᵐ ω ∂P,
          ω ∈ Filter.limsup (fun x : ℕ ↦ {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω ((x + 1 : ℕ) : ℤ)})
            Filter.atTop :=
        ae_mem_limsup_of_eq_one hpos_bundle.1
          (ProbabilityTheory.measure_limsup_eq_one hpos_bundle.1 hpos_bundle.2 htsum_pos)
      have hae_neg : ∀ᵐ ω ∂P,
          ω ∈ Filter.limsup (fun x : ℕ ↦ {ω | ((x + 1 : ℕ) : ℕ∞) ≤ I ω (-((x + 1 : ℕ) : ℤ))})
            Filter.atTop :=
        ae_mem_limsup_of_eq_one hneg_bundle.1
          (ProbabilityTheory.measure_limsup_eq_one hneg_bundle.1 hneg_bundle.2 htsum_neg)
      filter_upwards [hae_pos, hae_neg] with ω hpos hneg hperc
      rcases bfwPercolates_forall_pos_or_neg_aware hperc with hpos_aw | hneg_aw
      · rw [Filter.limsup_eq_iInf_iSup_of_nat] at hpos
        have hnat_inf : Set.Infinite {x : ℕ | 1 ≤ x ∧ (x : ℕ∞) ≤ I ω (x : ℤ)} := by
          refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
          obtain ⟨m, hmN, hm⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hpos N)
          exact ⟨m + 1, ⟨by omega, hm⟩, by omega⟩
        refine (hnat_inf.image (Nat.cast_injective (R := ℤ)).injOn).mono ?_
        rintro _ ⟨x, ⟨_, hIx⟩, rfl⟩
        exact ⟨hpos_aw x, by simpa [Int.natAbs_natCast] using hIx⟩
      · rw [Filter.limsup_eq_iInf_iSup_of_nat] at hneg
        have hnat_inf : Set.Infinite {x : ℕ | 1 ≤ x ∧ (x : ℕ∞) ≤ I ω (-(x : ℤ))} := by
          refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
          obtain ⟨m, hmN, hm⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hneg N)
          exact ⟨m + 1, ⟨by omega, hm⟩, by omega⟩
        refine (hnat_inf.image (neg_injective.comp (Nat.cast_injective (R := ℤ))).injOn).mono ?_
        rintro _ ⟨x, ⟨_, hIx⟩, rfl⟩
        exact ⟨hneg_aw x, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hIx⟩
  · have hae_not : ∀ᵐ ω ∂P, ¬ BfwPercolates (I ω) := by
      rw [ae_iff]
      simpa [not_not] using bfw_atom_zero_null hI_meas hI_ident h0_lt
    exact hae_not.mono fun _ hnot hperc ↦ False.elim (hnot hperc)

/-- Conditioned on percolation of an i.i.d. bi-directional firework process with `P(I_0 = 0) > 0`,
infinitely many aware vertices `x` satisfy `|x| ≤ I_x` almost surely. -/
theorem bfw_cond_rootVisits_of_percolates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {I : Ω → ℤ → ℕ∞}
    (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_pos : 0 < P.real {ω | I ω 0 = 0})
    (hperc_pos : 0 < P {ω | BfwPercolates (I ω)}) :
    (ProbabilityTheory.cond P {ω | BfwPercolates (I ω)})
      {ω | {x : ℤ | x ∈ (⋃ n : ℕ, bfwAware (I ω) n) ∧ (Int.natAbs x : ℕ∞) ≤ I ω x}.Infinite} =
      1 := by
  let _ : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  let A : Set Ω := {ω | BfwPercolates (I ω)}
  let B : Set Ω :=
    {ω | {x : ℤ | x ∈ (⋃ n : ℕ, bfwAware (I ω) n) ∧ (Int.natAbs x : ℕ∞) ≤ I ω x}.Infinite}
  have hA_meas : MeasurableSet A := measurableSet_bfwPercolates hI_meas
  have hae := bfw_rootVisits_ae_of_percolates hI_meas hI_indep hI_ident h0_pos
  have hinter_eq : P (A ∩ B) = P A := le_antisymm (measure_mono Set.inter_subset_left)
    (measure_mono_ae (hae.mono fun ω hω hA ↦ ⟨hA, hω hA⟩))
  rw [ProbabilityTheory.cond_apply hA_meas P B, hinter_eq,
    ENNReal.inv_mul_cancel hperc_pos.ne' (measure_ne_top P A)]

end Papers.arxiv_2503_09766
