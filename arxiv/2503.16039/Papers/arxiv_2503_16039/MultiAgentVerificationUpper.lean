module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MultiAgentVerification

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Multi-Agent Verification Upper Bound and Best-Response Attainment

First two parts of the multi-agent verification theorem (`Theorem 2.9`, `main.tex` L431–527) in
arXiv:2503.16039v4 (Bank & Sedrakjan):

* `multiAgentObjective_integrable_and_le_valueFn`: integrability and upper bound
  `E[u_i(X^φ_T, X̄^{-i}_T)] ≤ v^i(x₀^i, x̄₀^{-i}, T)` for every `φ_hat ∈ 𝒜^i`.
* `multiAgentObjective_bestResponse_eq_valueFn`: admissibility and exact attainment by the
  signal-driven best response `multiAgentBestResponse ν ty barPhi f_off π i`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

section Helpers

private lemma measurable_piecewise_finset_pv_thm {X E : Type*} [MeasurableSpace E]
    [MeasurableSpace X] {S : Finset ℝ} {ζ : E → ℝ} (hζ : Measurable ζ)
    (hζS : ∀ e, ζ e ∈ S) (proj : X → E) (hp : Measurable proj)
    {F : ℝ → X → ℝ} (hF : ∀ z ∈ S, Measurable (F z)) : Measurable fun x ↦ F (ζ (proj x)) x := by
  classical
  rw [show (fun x ↦ F (ζ (proj x)) x) = fun x ↦ ∑ z : ↥S,
      ({x' : X | ζ (proj x') = z.1}.indicator (F z.1) x) from funext fun x ↦ by
    rw [Finset.sum_eq_single ⟨ζ (proj x), hζS (proj x)⟩]
    · simp
    · exact fun z _ hz ↦ Set.indicator_of_notMem (s := {x' : X | ζ (proj x') = z.1})
        (fun h ↦ hz (Subtype.ext h.symm)) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h]
  exact Finset.measurable_sum Finset.univ fun z _ ↦
    (hF z.1 z.2).indicator ((hζ.comp hp) (measurableSet_singleton z.1))

theorem measurable_jump_kernel_comp_thm {E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {G : ℝ → ℝ → E → ℝ}
    (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z))) (ψ : ℝ → ℝ) :
    Measurable fun e ↦ G (ζ e) (ψ (ζ e)) e :=
  measurable_piecewise_finset_pv_thm hζ_meas hζS id measurable_id
    (F := fun z e ↦ G z (ψ z) e) fun z hz ↦
      (hG_meas z hz).comp (measurable_const.prodMk measurable_id)

theorem measurable_jump_kernel_pred_omega_thm {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} {ζ : E → ℝ} (hζ_meas : Measurable ζ)
    {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {G : ℝ → ℝ → E → ℝ}
    (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (ω : Ω) :
    Measurable fun p : ℝ≥0 × E ↦ G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2 := by
  have hφ_amb : Measurable φ_hat :=
    hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  exact measurable_piecewise_finset_pv_thm hζ_meas hζS Prod.snd measurable_snd
    (F := fun z (p : ℝ≥0 × E) ↦ G z (φ_hat ((p.1, ω), z)) p.2) fun z hz ↦
      (hG_meas z hz).comp (((hφ_amb.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_const))).prodMk measurable_snd)

theorem log_abs_le_of_rpow_bounds_thm {c_lo q_lo f m x : ℝ} (hc_lo : 0 < c_lo)
    (hq_lo : 0 ≤ q_lo) (hf1 : 1 ≤ f) (hm1 : 1 ≤ m) (hlo : c_lo * f ^ (-q_lo) ≤ x) (hhi : x ≤ m) :
    |Real.log x| ≤ |Real.log c_lo| + q_lo * f + m := by
  have hx_pos : 0 < x :=
    (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _)).trans_le hlo
  have hlog_f : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf1)).trans
    (by linarith)
  have hlog_m : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans
    (by linarith)
  by_cases h1 : x < 1
  · rw [abs_of_neg (Real.log_neg hx_pos h1)]
    have hlog_lo : Real.log (c_lo * f ^ (-q_lo)) ≤ Real.log x :=
      Real.log_le_log (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _)) hlo
    rw [Real.log_mul hc_lo.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _).ne',
      Real.log_rpow (zero_lt_one.trans_le hf1)] at hlog_lo
    have h1' : -Real.log c_lo ≤ |Real.log c_lo| := neg_le_abs _
    have h2' : q_lo * Real.log f ≤ q_lo * f := mul_le_mul_of_nonneg_left hlog_f hq_lo
    linarith [zero_le_one.trans hm1]
  · rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]
    have hlog_hi : Real.log x ≤ Real.log m := Real.log_le_log hx_pos hhi
    have h0 : 0 ≤ |Real.log c_lo| + q_lo * f :=
      add_nonneg (abs_nonneg _) (mul_nonneg hq_lo (zero_le_one.trans hf1))
    linarith

theorem measurable_multiAgentVerifyKernel_thm {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} (hfin : ∀ j, (Set.range (ty j).ζ).Finite)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z : ℝ) :
    Measurable (Function.uncurry (multiAgentVerifyKernel ty π i z)) := by
  change Measurable fun q : ℝ × E ↦ multiAgentVerifyKernel ty π i z q.1 q.2
  simp_rw [multiAgentVerifyKernel_apply]
  have hζ_eq : MeasurableSet {q : ℝ × E | (ty i).ζ q.2 = z} :=
    ((ty i).ζ_meas (measurableSet_singleton z)).preimage measurable_snd
  have hm_peer : Measurable fun q : ℝ × E ↦ peerMeanJumpFactor ty π i q.2 :=
    (measurable_peerMeanJumpFactor_of_finite hfin π i).comp measurable_snd
  have hm_val : Measurable fun q : ℝ × E ↦
      (1 + q.1 * (ty i).η q.2) ^ (1 - (ty i).α) *
        (peerMeanJumpFactor ty π i q.2) ^ (-(ty i).θ * (1 - (ty i).α)) :=
    ((measurable_const.add (measurable_fst.mul ((ty i).η_meas.comp measurable_snd))).pow_const
      _).mul (hm_peer.pow_const _)
  exact Measurable.ite hζ_eq hm_val measurable_const

theorem continuousOn_multiAgentVerifyDrift0 {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (s : Set ℝ) :
    ContinuousOn (multiAgentVerifyDrift0 ν ty barPhi π i) s := by
  rw [multiAgentVerifyDrift0_def]
  exact (continuous_const.mul ((((continuous_const.mul continuous_id).sub
    (continuous_const.mul (continuous_id.pow 2))).sub ((continuous_const.mul
    continuous_id).mul continuous_const)).sub continuous_const |>.sub
    continuous_const)).continuousOn

theorem barPhi_endpoints_on_finset {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : InvestorType E}
    (hfin : (Set.range ty.ζ).Finite) {barPhi : ℝ → Set ℝ}
    (hPhi : IsAdmissiblePosIntervals ν ty.η ty.ζ
      (signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas) barPhi) :
    ∃ l u : ℝ → ℝ, (∀ z ∈ (Set.Finite.insert 0 hfin).toFinset, l z ≤ u z) ∧
      ∀ z ∈ (Set.Finite.insert 0 hfin).toFinset, barPhi z = Set.Icc (l z) (u z) := by
  classical
  let S := (Set.Finite.insert 0 hfin).toFinset
  have hS_iff {z : ℝ} : z ∈ S ↔ z ∈ insert 0 (Set.range ty.ζ) := Set.Finite.mem_toFinset _
  choose lz uz hluz hbarz using fun z : {z // z ∈ S} ↦ barPhi_Icc hPhi (hS_iff.mp z.2)
  refine ⟨fun z ↦ if hz : z ∈ S then lz ⟨z, hz⟩ else 0,
    fun z ↦ if hz : z ∈ S then uz ⟨z, hz⟩ else 0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hzS : z ∈ S
    · dsimp only; simp only [hzS, ↓reduceDIte]; exact hluz ⟨z, hzS⟩
    · exact absurd (hz : z ∈ S) hzS
  · by_cases hzS : z ∈ S
    · dsimp only; simp only [hzS, ↓reduceDIte]; exact hbarz ⟨z, hzS⟩
    · exact absurd (hz : z ∈ S) hzS

theorem multiAgentVerifyKernel_bounds {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    let hfin := ((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i
    let S := (Set.Finite.insert 0 hfin).toFinset
    ∃ (δ_p c_lo : ℝ) (f_maj M_maj : E → ℝ) (l u : ℝ → ℝ) (Bad : Set E),
      0 < δ_p ∧ δ_p ≤ 1 ∧ 0 < c_lo ∧ c_lo ≤ 1 ∧ Measurable f_maj ∧ (∀ e, 1 ≤ f_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (f_maj e) ^ p) ν) ∧
      Measurable M_maj ∧ (∀ e, 1 ≤ M_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (M_maj e) ^ p) ν) ∧
      (∀ z ∈ S, l z ≤ u z) ∧ (∀ z ∈ S, barPhi i z = Set.Icc (l z) (u z)) ∧
      MeasurableSet Bad ∧ ν Bad = 0 ∧
      (∀ e ∉ Bad, ∀ z ∈ insert 0 (Set.range (ty i).ζ),
        (∀ φ ∈ barPhi i z,
          c_lo * (f_maj e) ^ (-|1 - (ty i).α|) ≤ multiAgentVerifyKernel ty π i z φ e ∧
          multiAgentVerifyKernel ty π i z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ multiAgentVerifyKernel ty π i z φ e) (barPhi i z)) ∧
      (∀ z ∈ S, ∀ᵐ e ∂ν,
        (∀ φ ∈ Set.Icc (l z) (u z),
          c_lo * (f_maj e) ^ (-|1 - (ty i).α|) ≤ multiAgentVerifyKernel ty π i z φ e ∧
          multiAgentVerifyKernel ty π i z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ multiAgentVerifyKernel ty π i z φ e) (Set.Icc (l z) (u z))) := by
  classical
  intro hfin S
  obtain ⟨l, u, hlu, hbar⟩ := barPhi_endpoints_on_finset hfin (hPhi i)
  obtain ⟨δ_p, hδp_pos, hδp_le1, hδp_ae⟩ := jump_lower_bound_all_types hTy hPhi
  obtain ⟨f_maj, hf_m, hf1, hf_int, h1_maj, h2_maj⟩ := exists_uniform_jump_majorant hTy hPhi
  let α := (ty i).α; let θ := (ty i).θ; let q_lo : ℝ := |1 - α|
  let c_lo : ℝ := min 1 (min (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let C_hi : ℝ := max 1 (max (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let M_maj : E → ℝ := fun e ↦ C_hi * (f_maj e) ^ q_lo
  have hq_nn : 0 ≤ q_lo := abs_nonneg _
  have hc_pos : 0 < c_lo := lt_min one_pos (lt_min (Real.rpow_pos_of_pos hδp_pos _)
    (Real.rpow_pos_of_pos hδp_pos _))
  have hC_ge1 : 1 ≤ C_hi := le_max_left _ _
  have hM_m : Measurable M_maj := measurable_const.mul (hf_m.pow_const q_lo)
  have hM_ge1 (e : E) : 1 ≤ M_maj e := by
    have hrp1 : 1 ≤ (f_maj e) ^ q_lo := Real.one_le_rpow (hf1 e) hq_nn; nlinarith
  have hM_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (M_maj e) ^ p) ν := by
    have hq_pos : 0 < q_lo := abs_pos.mpr (sub_ne_zero.mpr (ty i).α_ne_one.symm)
    refine ((hf_int (q_lo * p) (mul_pos hq_pos hp)).const_mul (C_hi ^ p)).congr
      (.of_forall fun e ↦ ?_)
    dsimp only [M_maj]
    rw [Real.mul_rpow (zero_le_one.trans hC_ge1) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _),
      ← Real.rpow_mul (zero_le_one.trans (hf1 e))]
  let Good (e : E) : Prop :=
    (∀ j ∈ Finset.univ.erase i, δ_p ≤ 1 + π j ((ty j).ζ e) * (ty j).η e) ∧
    peerMeanJumpFactor ty π i e ≤ f_maj e ∧
    (∀ x ∈ barPhi i ((ty i).ζ e), δ_p ≤ 1 + x * (ty i).η e) ∧
    (∀ z ∈ insert 0 (Set.range (ty i).ζ), ∀ φ ∈ barPhi i z, 1 + φ * (ty i).η e ≤ f_maj e)
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hGood_ae : ∀ᵐ e ∂ν, Good e := by
    filter_upwards [ae_all_iff.mpr hδp_ae, h2_maj i π hπ, h1_maj] with e heδ he2 he1
    exact ⟨fun j hj ↦ heδ j _ (hπ j (Finset.ne_of_mem_erase hj) _ (Or.inr ⟨e, rfl⟩)), he2,
      heδ i, fun z hz φ hφ ↦ he1 i z hz φ hφ⟩
  have hBad0 : ν Bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hGood_ae)
  have hpt : ∀ e ∉ Bad, ∀ z ∈ insert 0 (Set.range (ty i).ζ),
      (∀ φ ∈ barPhi i z,
        c_lo * (f_maj e) ^ (-|1 - (ty i).α|) ≤ multiAgentVerifyKernel ty π i z φ e ∧
        multiAgentVerifyKernel ty π i z φ e ≤ M_maj e) ∧
      ContinuousOn (fun φ ↦ multiAgentVerifyKernel ty π i z φ e) (barPhi i z) := by
    intro e he z hz
    obtain ⟨he_peer, he_pmax, he_self, he_1max⟩ :=
      (by_contra fun h ↦ he (subset_toMeasurable ν _ h) : Good e)
    have hb_ge : δ_p ≤ peerMeanJumpFactor ty π i e := by
      rw [peerMeanJumpFactor_apply]; by_cases hn0 : n = 0
      · subst hn0; have hemp : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
          ext j; simp [Subsingleton.elim j i]
        rw [hemp, Finset.prod_empty]; exact hδp_le1
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        refine le_trans ?_ (Finset.prod_le_prod₀ (s := Finset.univ.erase i)
          (fun _ _ ↦ Real.rpow_nonneg hδp_pos.le _) fun j hj ↦
            Real.rpow_le_rpow hδp_pos.le (he_peer j hj) (by positivity))
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hδp_pos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
    have hb_pos : 0 < peerMeanJumpFactor ty π i e := hδp_pos.trans_le hb_ge
    refine ⟨fun φ hφ ↦ ?_, ?_⟩
    · by_cases hze : (ty i).ζ e = z
      · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
        have ha_lo := he_self φ (hze ▸ hφ); have ha_hi := he_1max z hz φ hφ
        have ha_pos := hδp_pos.trans_le ha_lo
        have hf_nn : 0 ≤ (f_maj e) ^ (-q_lo) := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
        have hfq_nn : 0 ≤ (f_maj e) ^ q_lo := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
        rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
        · have h1α : 0 < 1 - α := sub_pos.mpr hlt; have hq_eq : q_lo = 1 - α := abs_of_pos h1α
          have ha_r := Real.rpow_le_rpow hδp_pos.le ha_lo h1α.le
          have ha_u : (1 + φ * (ty i).η e) ^ (1 - α) ≤ (f_maj e) ^ q_lo := by
            rw [hq_eq]; exact Real.rpow_le_rpow ha_pos.le ha_hi h1α.le
          have hb_r : (f_maj e) ^ (-q_lo) ≤ (peerMeanJumpFactor ty π i e) ^ (-θ * (1 - α)) :=
            (Real.rpow_le_rpow_of_exponent_le (hf1 e)
                (by rw [hq_eq]; nlinarith [(ty i).θ_le_one])).trans
              (Real.rpow_le_rpow_of_nonpos hb_pos he_pmax
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le))
          have hb_u := Real.rpow_le_rpow_of_nonpos hδp_pos hb_ge
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)
          refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
              hf_nn).trans (mul_le_mul ha_r hb_r hf_nn (Real.rpow_nonneg ha_pos.le _)),
            (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le hfq_nn).trans ?_⟩
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hfq_nn
        · have h1α : 1 - α < 0 := sub_neg.mpr hgt
          have hq_eq : q_lo = -(1 - α) := abs_of_neg h1α
          have ha_r : (f_maj e) ^ (-q_lo) ≤ (1 + φ * (ty i).η e) ^ (1 - α) := by
            rw [hq_eq, neg_neg]; exact Real.rpow_le_rpow_of_nonpos ha_pos ha_hi h1α.le
          have ha_u := Real.rpow_le_rpow_of_nonpos hδp_pos ha_lo h1α.le
          have hb_r := Real.rpow_le_rpow hδp_pos.le hb_ge
            (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)
          have hb_u : (peerMeanJumpFactor ty π i e) ^ (-θ * (1 - α)) ≤ (f_maj e) ^ q_lo :=
            (Real.rpow_le_rpow hb_pos.le he_pmax
              (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)).trans
              (Real.rpow_le_rpow_of_exponent_le (hf1 e)
                (by rw [hq_eq]; nlinarith [(ty i).θ_le_one]))
          refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
              hf_nn).trans ?_, (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le
              (Real.rpow_pos_of_pos hδp_pos _).le).trans (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) hfq_nn)⟩
          rw [mul_comm]; exact mul_le_mul ha_r hb_r (Real.rpow_pos_of_pos hδp_pos _).le
            (Real.rpow_nonneg ha_pos.le _)
      · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
        exact ⟨(mul_le_mul (min_le_left _ _) (Real.rpow_le_one_of_one_le_of_nonpos (hf1 e)
            (neg_nonpos.mpr hq_nn)) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _)
            zero_le_one).trans_eq (one_mul 1), hM_ge1 e⟩
    · by_cases hze : (ty i).ζ e = z
      · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
        exact (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.mul
          continuousOn_const)) fun φ hφ ↦ Or.inl (hδp_pos.trans_le (he_self φ (hze ▸ hφ))).ne').mul
          continuousOn_const
      · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]; exact continuousOn_const
  exact ⟨δ_p, c_lo, f_maj, M_maj, l, u, Bad, hδp_pos, hδp_le1, hc_pos, min_le_left _ _, hf_m, hf1,
    hf_int, hM_m, hM_ge1, hM_int, hlu, hbar, measurableSet_toMeasurable ν _, hBad0, hpt,
    fun z hz ↦ (ae_iff.mpr (by simpa using hBad0) : ∀ᵐ e ∂ν, e ∉ Bad).mono fun e he ↦
      hbar z hz ▸ hpt e he z ((Set.Finite.mem_toFinset _).mp hz)⟩

theorem multiAgentHJB_gap_nonneg {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {ψ : ℝ → ℝ} (hψ : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z) :
    0 ≤ sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
        multiAgentHJBZeroTarget ν ty π i (ψ 0) ∧
      ∀ z ∈ activeAtomsFinset ν (ty i).ζ (((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i),
        0 ≤ sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
          multiAgentHJBJumpTarget ν ty π i z (ψ z) := by
  refine ⟨sub_nonneg.mpr (le_csSup (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ)
      ⟨ψ 0, hψ 0 (Set.mem_insert 0 _), rfl⟩), fun z hz ↦ ?_⟩
  obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
  exact sub_nonneg.mpr (le_csSup (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz_rg hz0 hzpos hπ)
    ⟨ψ z, hψ z (Set.mem_insert_of_mem _ hz_rg), rfl⟩)

theorem multiAgentHJB_drift_bounds {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    let hfin := ((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i
    let S := (Set.Finite.insert 0 hfin).toFinset
    ∃ K_drift ≥ 0, ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ barPhi i z) →
      ((ty i).α < 1 → multiAgentVerifyDrift0 ν ty barPhi π i (ψ 0) +
        ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν ≤ 0) ∧
      (1 < (ty i).α → multiAgentVerifyDrift0 ν ty barPhi π i (ψ 0) +
        ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν ∈
          Set.Icc 0 K_drift) := by
  classical
  intro hfin S
  have hS_iff {z : ℝ} : z ∈ S ↔ z ∈ insert 0 (Set.range (ty i).ζ) := Set.Finite.mem_toFinset _
  obtain ⟨l0, u0, hlu0, hbar0⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  obtain ⟨φ0_min, hφ0_mem, hφ0_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu0)
    (hbar0 ▸ continuousOn_multiAgentHJBZeroTarget_slice hTy hPhi i hπ)
  let M0 : ℝ := sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
    multiAgentHJBZeroTarget ν ty π i φ0_min
  have hM0_nn : 0 ≤ M0 := sub_nonneg.mpr (le_csSup
    (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ) ⟨φ0_min, hbar0 ▸ hφ0_mem, rfl⟩)
  let act := activeAtomsFinset ν (ty i).ζ hfin
  have hMz_ex : ∀ z : {z // z ∈ act}, ∃ Mz : ℝ, 0 ≤ Mz ∧ ∀ φ ∈ barPhi i z.1,
      sSup (multiAgentHJBJumpTarget ν ty π i z.1 '' barPhi i z.1) -
        multiAgentHJBJumpTarget ν ty π i z.1 φ ≤ Mz := by
    rintro ⟨z, hz⟩
    obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    obtain ⟨lz, uz, hluz, hbarz⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz_rg)
    obtain ⟨φz_min, hφz_mem, hφz_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hluz)
      (hbarz ▸ continuousOn_multiAgentHJBJumpTarget_slice hTy hPhi i hz_rg hz0 hzpos hπ)
    refine ⟨sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
        multiAgentHJBJumpTarget ν ty π i z φz_min, sub_nonneg.mpr (le_csSup
        (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz_rg hz0 hzpos hπ)
        ⟨φz_min, hbarz ▸ hφz_mem, rfl⟩), fun φ hφ ↦ sub_le_sub_left (hφz_min (hbarz ▸ hφ)) _⟩
  choose Mz hMz_nn hMz_le using hMz_ex
  let K_drift : ℝ := |(1 - (ty i).α)| * (M0 + ∑ z : {z // z ∈ act},
    ν.real {e | (ty i).ζ e = z.1} * Mz z)
  have hK_nn : 0 ≤ K_drift := mul_nonneg (abs_nonneg _)
    (add_nonneg hM0_nn (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hMz_nn z)))
  refine ⟨K_drift, hK_nn, fun ψ hψ ↦ ?_⟩
  have hψ' : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z :=
    fun z hz ↦ hψ z (hS_iff.mpr hz)
  have heq := multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ hψ'
  obtain ⟨hgap0, hgapz⟩ := multiAgentHJB_gap_nonneg hTy hPhi i hπ hψ'
  have hsum_nn : 0 ≤ ∑ z ∈ act, ν.real {e | (ty i).ζ e = z} *
      (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
        multiAgentHJBJumpTarget ν ty π i z (ψ z)) :=
    Finset.sum_nonneg fun z hz ↦ mul_nonneg ENNReal.toReal_nonneg (hgapz z hz)
  have hgap_tot_nn : 0 ≤ (sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
      multiAgentHJBZeroTarget ν ty π i (ψ 0)) + ∑ z ∈ act, ν.real {e | (ty i).ζ e = z} *
      (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
        multiAgentHJBJumpTarget ν ty π i z (ψ z)) := add_nonneg hgap0 hsum_nn
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
  · rw [heq]; refine mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα).le ?_
    have h0_le : multiAgentHJBZeroTarget ν ty π i (ψ 0) -
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) ≤ 0 := by linarith
    have hs_le : ∑ z ∈ act, ν.real {e | (ty i).ζ e = z} *
        (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
          sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)) ≤ 0 :=
      Finset.sum_nonpos fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (by linarith [hgapz z hz])
    linarith
  · have heq' : multiAgentVerifyDrift0 ν ty barPhi π i (ψ 0) +
        ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
        ((ty i).α - 1) * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
            multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
          ∑ z ∈ act, ν.real {e | (ty i).ζ e = z} *
            (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
              multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
      rw [heq, ← neg_neg (1 - (ty i).α), neg_mul, ← mul_neg]; congr 1
      · ring
      · rw [neg_add, ← Finset.sum_neg_distrib]; congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq']; refine ⟨mul_nonneg (sub_pos.mpr hα).le hgap_tot_nn, ?_⟩
    dsimp only [K_drift]; rw [abs_of_neg (sub_neg.mpr hα), neg_sub]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sub_pos.mpr hα).le
    · exact sub_le_sub_left (hφ0_min (hbar0 ▸ hψ' 0 (Set.mem_insert 0 _))) _
    · rw [← Finset.sum_attach act]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (hMz_le z _ (hψ' z.1 (Set.mem_insert_of_mem _ (mem_activeAtomsFinset.mp z.2).1)))
        ENNReal.toReal_nonneg

theorem multiAgentValueFn_nonneg_of_lt_one {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (hα : (ty i).α < 1) (T : ℝ≥0) :
    0 ≤ multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T := by
  rw [multiAgentValueFn_apply, relUtilityReal_apply]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_pos (ty i).x₀_pos
    (Real.rpow_pos_of_pos (peerInitialGeomMean_pos ty i) _)).le _) (sub_pos.mpr hα).le)
    (Real.exp_pos _).le

theorem multiAgentValueFn_nonpos_of_one_lt {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (hα : 1 < (ty i).α) (T : ℝ≥0) :
    multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T ≤ 0 := by
  rw [multiAgentValueFn_apply, relUtilityReal_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg (mul_pos (ty i).x₀_pos (Real.rpow_pos_of_pos
      (peerInitialGeomMean_pos ty i) _)).le _) (sub_neg.mpr hα).le) (Real.exp_pos _).le

theorem multiAgentValueFn_ne_zero {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (T : ℝ≥0) :
    multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T ≠ 0 := by
  rw [multiAgentValueFn_apply, relUtilityReal_apply]
  exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos (mul_pos (ty i).x₀_pos
    (Real.rpow_pos_of_pos (peerInitialGeomMean_pos ty i) _)) _).ne'
    (sub_ne_zero.mpr (ty i).α_ne_one.symm)) (Real.exp_pos _).ne'

theorem multiAgentObjective_update_eq {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (N : Ω → Measure (ℝ≥0 × E)) (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (i : Fin (n + 1)) (π : Fin (n + 1) → ℝ → ℝ) (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) :
    multiAgentObjective hB N ty T i (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) =
      ∫ ω, relUtilityReal (ty i).α (ty i).θ
        (multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some i))
          (hB.coord_isFilteredPreBrownianReal none) N (ty i) φ_hat T ω)
        (peerGeometricMeanWealth i (fun j ↦ multiAgentWealth
          (hB.coord_isFilteredPreBrownianReal (some j))
          (hB.coord_isFilteredPreBrownianReal none) N (ty j)
          (signalDrivenLift Ω (π j))) T ω) ∂P := by
  rw [multiAgentObjective_def]; congr 1; ext ω; rw [Function.update_self]; congr 1
  simp only [peerGeometricMeanWealth_def]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end Helpers

/-! ### 1. Multi-Agent Verification Upper Bound -/

section VerificationUpperBound

/-- For every admissible predictable strategy `φ_hat ∈ 𝒜^i` and signal-driven peer profile
`π^{-i}`, investor `i`'s relative CRRA terminal utility is `P`-integrable and bounded above by the
value function `v^i(x₀^i, x̄₀^{-i}, T)`. -/
theorem multiAgentObjective_integrable_and_le_valueFn {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat) :
    Integrable (fun ω ↦ relUtilityReal (ty i).α (ty i).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
        (some i)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
        N (ty i) φ_hat T ω)
      (peerGeometricMeanWealth i
        (fun j ↦ multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
          (some j)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
          N (ty j) (signalDrivenLift Ω (π j))) T ω)) P ∧
    multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
      (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) ≤
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hfin := hTy'.2.2.2.1 i
  let S := (Set.Finite.insert 0 hfin).toFinset
  have h0S : (0 : ℝ) ∈ S := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert 0 _)
  have hζS (e : E) : (ty i).ζ e ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨e, rfl⟩)
  obtain ⟨_, c_lo, f_maj, M_maj, l, u, Bad, _, _, hc_lo, _, hf_m, hf1, hf_int, hM_m, hM_ge1,
    hM_int, hlu, hbar, _, _, _, hG_props⟩ := multiAgentVerifyKernel_bounds hTy hPhi i hπ
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T (barPhi i) φ_hat).mp
    hφ_adm
  have hφ_mem' : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z) :=
    fun s hs ω z hz ↦ hbar z hz ▸ hφ_mem s hs ω z
  have hφ0_all' : ∀ s ω, φ_hat ((s, ω), 0) ∈ Set.Icc (l 0) (u 0) :=
    fun s ω ↦ hbar 0 h0S ▸ hφ0_all s ω
  have hdrift0_cont : ContinuousOn (multiAgentVerifyDrift0 ν ty barPhi π i)
      (Set.Icc (l 0) (u 0)) :=
    continuousOn_multiAgentVerifyDrift0 ν ty barPhi π i _
  obtain ⟨K_drift, hK_nn, hdrift_bd⟩ := multiAgentHJB_drift_bounds hTy hPhi i hπ
  let V₀ := multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T
  have hmain : Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T,
        multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Option (Fin (n + 1)),
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) +
            multiAgentVerifyCConst ty π i k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
          (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T,
        multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Option (Fin (n + 1)),
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) +
            multiAgentVerifyCConst ty π i k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
          (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
    rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
    · exact integral_predictableExpLevy_le_of_nonneg_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0_cont
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) hc_lo
        (abs_nonneg _) hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 (hM_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _)) hG_props
        (multiAgentValueFn_nonneg_of_lt_one barPhi π i hlt T)
        fun ψ hψ ↦ (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).1 hlt
    · exact integral_predictableExpLevy_le_of_nonpos_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        hφ0_all' (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0_cont
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) hc_lo
        (abs_nonneg _) hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 hM_int hG_props (multiAgentValueFn_nonpos_of_one_lt barPhi π i hgt T) hK_nn
        fun ψ hψ ↦ (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).2 hgt
  have hae := multiAgentRelUtility_ae_eq_expLevy hDrv hTy hPhi i hπ hφ_adm
  refine ⟨hmain.1.congr hae.symm, ?_⟩
  rw [multiAgentObjective_update_eq, integral_congr_ae hae]; exact hmain.2

end VerificationUpperBound

/-! ### 2. Best-Response Attainment -/

section BestResponseAttainment

/-- The signal-driven best response `π_star = multiAgentBestResponse ν ty barPhi f_off π i` is
admissible and attains the verification upper bound `v^i(x₀^i, x̄₀^{-i}, T)` with zero drift. -/
theorem multiAgentObjective_bestResponse_eq_valueFn {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {f_off : ℝ → ℝ} (hf_off_meas : Measurable f_off)
    (hf_off_mem : ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off z ∈ barPhi i z)
    {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) (T : ℝ≥0) :
    let π_star := multiAgentBestResponse ν ty barPhi f_off π i
    IsAdmissibleTypeStrategy ℱ T (barPhi i) (signalDrivenLift Ω π_star) ∧
      multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
        (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i (signalDrivenLift Ω π_star)) =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T := by
  classical
  intro π_star
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hfin := hTy'.2.2.2.1 i
  have hm_πstar : Measurable π_star :=
    measurable_multiAgentBestResponse ν hTy barPhi hf_off_meas π i
  have hmem_πstar (z : ℝ) : π_star z ∈ barPhi i z :=
    multiAgentBestResponse_mem hTy hPhi i hf_off_mem hπ z
  have hadm : IsAdmissibleTypeStrategy ℱ T (barPhi i) (signalDrivenLift Ω π_star) :=
    (isAdmissibleTypeStrategy_iff ℱ T (barPhi i) _).mpr ⟨measurable_signalDrivenLift ℱ hm_πstar,
      fun _ _ _ z ↦ by simpa only [signalDrivenLift_apply] using hmem_πstar z,
      fun _ _ ↦ by simpa only [signalDrivenLift_apply] using hmem_πstar 0⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨_, c_lo, f_maj, M_maj, _, _, Bad, _, _, hc_lo, _, _, hf1, _, _, hM_ge1, hM_int, _, _,
    hBad_m, hBad0, hBad, _⟩ := multiAgentVerifyKernel_bounds hTy hPhi i hπ
  let h : ℝ≥0 → E → ℝ := fun _ e ↦
    if e ∈ Bad then 1 else multiAgentVerifyKernel ty π i ((ty i).ζ e) (π_star ((ty i).ζ e)) e
  have hh_meas : Measurable (Function.uncurry h) := by
    change Measurable fun q : ℝ≥0 × E ↦ if q.2 ∈ Bad then (1 : ℝ)
      else multiAgentVerifyKernel ty π i ((ty i).ζ q.2) (π_star ((ty i).ζ q.2)) q.2
    exact Measurable.ite (hBad_m.preimage measurable_snd) measurable_const
      ((measurable_jump_kernel_comp_thm (ty i).ζ_meas
        (fun e ↦ (Set.Finite.insert 0 hfin).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) π_star).comp
        measurable_snd)
  have hh_pos (s : ℝ≥0) (e : E) : 0 < h s e := by
    by_cases he : e ∈ Bad
    · simp only [h, he, ↓reduceIte]; exact one_pos
    · simp only [h, he, ↓reduceIte]
      have hz : (ty i).ζ e ∈ insert (0 : ℝ) (Set.range (ty i).ζ) := Or.inr ⟨e, rfl⟩
      have hlo := (hBad e he _ hz).1 _ (hmem_πstar _)
      exact (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).trans_le hlo.1
  have hdiff_int_nu : Integrable (fun e ↦ |h 0 e - 1|) ν := by
    have hM1 : Integrable M_maj ν := (hM_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)
    refine (hM1.add (integrable_const 1)).mono'
      ((hh_meas.comp ((measurable_const (a := (0 : ℝ≥0))).prodMk measurable_id)).sub
        measurable_const).norm.stronglyMeasurable.aestronglyMeasurable (.of_forall fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    by_cases he : e ∈ Bad
    · simp only [h, he, ↓reduceIte, sub_self]; dsimp only [Pi.add_apply]
      exact ⟨by linarith [hM_ge1 e], by linarith [hM_ge1 e]⟩
    · simp only [h, he, ↓reduceIte]
      have hz : (ty i).ζ e ∈ insert (0 : ℝ) (Set.range (ty i).ζ) := Or.inr ⟨e, rfl⟩
      obtain ⟨hlo, hhi⟩ := (hBad e he _ hz).1 _ (hmem_πstar _)
      have hnn :=
        (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo
      dsimp only [Pi.add_apply]; exact ⟨by linarith [hM_ge1 e], by linarith⟩
  have hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|) (Set.Ioc 0 T ×ˢ Set.univ)
      (nnvolume.prod ν) := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hdiff_int_nu
  have hdrift0_eq : multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) +
      ∫ e, (h 0 e - 1) ∂ν = 0 := by
    have hint_eq : ∫ e, (h 0 e - 1) ∂ν =
        ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (π_star ((ty i).ζ e)) e - 1) ∂ν :=
      integral_congr_ae ((ae_iff.mpr (by simpa using hBad0) : ∀ᵐ e ∂ν, e ∉ Bad).mono
        fun e he ↦ by simp [h, he])
    rw [hint_eq, multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ fun z _ ↦ hmem_πstar z]
    have h0_gap : multiAgentHJBZeroTarget ν ty π i (π_star 0) -
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) = 0 := by
      have hm := isMaxOn_multiAgentBestResponseZero hTy hPhi i hπ
      have hsup : multiAgentHJBZeroTarget ν ty π i (multiAgentBestResponseZero ν ty barPhi π i) =
          sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) :=
        le_antisymm (le_csSup (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ)
          ⟨_, multiAgentBestResponseZero_mem hTy hPhi i hπ, rfl⟩)
          (csSup_le (Set.Nonempty.image _ ⟨_, multiAgentBestResponseZero_mem hTy hPhi i hπ⟩)
            fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hm hφ)
      have hp0 : π_star 0 = multiAgentBestResponseZero ν ty barPhi π i :=
        multiAgentBestResponse_zero_eq ν ty barPhi f_off π i
      rw [hp0, hsup, sub_self]
    have hz_gap : ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
        (multiAgentHJBJumpTarget ν ty π i z (π_star z) -
          sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
      have hm := isMaxOn_multiAgentBestResponseNonzero hTy hPhi i hz_rg hz0 hzpos hπ
      have hsup : multiAgentHJBJumpTarget ν ty π i z
            (multiAgentBestResponseNonzero ν ty barPhi π i z) =
          sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) :=
        le_antisymm (le_csSup (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz_rg hz0 hzpos hπ)
          ⟨_, multiAgentBestResponseNonzero_mem hTy hPhi i hz_rg hπ, rfl⟩)
          (csSup_le (Set.Nonempty.image _
              ⟨_, multiAgentBestResponseNonzero_mem hTy hPhi i hz_rg hπ⟩)
            fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hm hφ)
      dsimp only [π_star]
      rw [multiAgentBestResponse_nonzero_eq ν ty barPhi f_off π i hz0 hz_rg, hsup, sub_self,
        mul_zero]
    rw [h0_gap, hz_gap, add_zero, mul_zero]
  let c_vec : Option (Fin (n + 1)) → ℝ := fun k ↦
    multiAgentVerifyCLin ty i k * π_star 0 + multiAgentVerifyCConst ty π i k
  let drift : ℝ≥0 → Ω → ℝ := fun _ _ ↦
    multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) + ∫ e, (h 0 e - 1) ∂ν
  let V₀ := multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T
  have hid := integral_expLevy_eq_of_drift_eq hDrv.isFilteredIndepPreBrownian hDrv.ae_continuous
    c_vec hDrv.isPoissonRandomMeasure hDrv.indepFun_BN hh_meas (fun s _ e ↦ hh_pos s e) hh_int V₀
    (drift := drift) fun _ _ _ ↦ hdrift0_eq
  have hae_rel := multiAgentRelUtility_ae_eq_expLevy hDrv hTy hPhi i hπ hadm
  have hae_Bad := ae_poisson_null_of_null hDrv.isPoissonRandomMeasure hDrv.indep_N_restrict T
    hBad_m hBad0
  have hae_eq : (fun ω ↦ relUtilityReal (ty i).α (ty i).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
          (some i)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
          N (ty i) (signalDrivenLift Ω π_star) T ω)
        (peerGeometricMeanWealth i (fun j ↦ multiAgentWealth
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal (some j))
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none) N (ty j)
          (signalDrivenLift Ω (π j))) T ω)) =ᵐ[P]
      fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
        multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω *
        poissonCompExp N ν h T ω := by
    filter_upwards [hae_rel, hae_Bad] with ω hrel hBadω
    rw [hrel]
    have hnotB : ∀ᵐ p : ℝ≥0 × E ∂(N ω), p ∉ Set.Ioc 0 T ×ˢ Bad := by
      rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
    have hpoi_eq : ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
          ((ty i).ζ p.2) (π_star ((ty i).ζ p.2)) p.2) ∂(N ω) =
        ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω) :=
      setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
        (hnotB.mono fun p hp hIoc ↦ by
          have hnb : p.2 ∉ Bad := fun hb ↦ hp ⟨hIoc.1, hb⟩
          simp [h, hnb])
    have hdr_eq : (∫ s in Set.Ioc 0 T,
          multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) ∂nnvolume) +
        ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω) =
        (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) +
          ((∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
            (T : ℝ) * ∫ e, (h 0 e - 1) ∂ν) := by
      have hT1 : ∫ _s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) ∂nnvolume =
          (T : ℝ) * multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
      have hT2 : ∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume =
          (T : ℝ) * (multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0) + ∫ e, (h 0 e - 1) ∂ν) := by
        dsimp only [drift]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
      rw [hT1, hT2]; ring
    rw [multiBrownianExp_apply, poissonCompExp_const_time_eq N ν (fun e ↦ h 0 e) T ω]
    dsimp only [V₀, c_vec]; simp only [signalDrivenLift_apply] at *
    rw [show (∏ k : Option (Fin (n + 1)),
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun _ _ ↦ multiAgentVerifyCLin ty i k * π_star 0 + multiAgentVerifyCConst ty π i k)
          T ω) = multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω from
        (multiBrownianExp_apply hDrv.isFilteredIndepPreBrownian c_vec T ω).symm]
    change V₀ * Real.exp (∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i
          (π_star 0) ∂nnvolume) * multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
          ((ty i).ζ p.2) (π_star ((ty i).ζ p.2)) p.2) ∂(N ω)) = _
    rw [hpoi_eq]
    calc V₀ * Real.exp (∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0)
            ∂nnvolume) * multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω *
          Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω))
        = V₀ * (Real.exp (∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0)
            ∂nnvolume) * Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω))) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω := by ring
      _ = V₀ * Real.exp ((∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (π_star 0)
            ∂nnvolume) + ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω := by rw [← Real.exp_add]
      _ = V₀ * Real.exp ((∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) +
            ((∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
              (T : ℝ) * ∫ e, (h 0 e - 1) ∂ν)) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω := by rw [hdr_eq]
      _ = V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
            multiBrownianExp hDrv.isFilteredIndepPreBrownian c_vec T ω *
            Real.exp ((∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (h 0 p.2) ∂(N ω)) -
              (T : ℝ) * ∫ e, (h 0 e - 1) ∂ν) := by
          rw [Real.exp_add]; dsimp only [h]; ring
  rw [multiAgentObjective_update_eq, integral_congr_ae hae_eq]; exact hid.2

end BestResponseAttainment

end Papers.arxiv_2503_16039

end
