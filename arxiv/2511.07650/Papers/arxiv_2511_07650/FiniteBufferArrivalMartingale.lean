module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferDecomposition
public import Papers.arxiv_2511_07650.FiniteBufferQueue

import Papers.arxiv_2511_07650.CountingMartingale
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.FiniteBufferAdaptedness
import Papers.arxiv_2511_07650.FiniteBufferArrivalIntegrals
import Papers.arxiv_2511_07650.FiniteBufferMeasurability
import Papers.arxiv_2511_07650.Volterra
import TauCeti.Probability.Cdf

/-!
# Finite-Buffer Queue Arrival Compensated Martingale Limits

Proves uniform almost-sure convergence to zero on `[0, T]` for all arrival-driven compensated
martingale errors of the finite-buffer FIFO $M_t/G/\text{cap}_n/(\text{cap}_n + \text{buf}_n)$
loss queue (`arXiv:2511.07650v2`, Section 4.3 & Corollary 4.9):

- Direct service admission (`fbDirectAdmCount`),
- Buffer admission (`fbBufAdmCount`),
- External blocking (`fbBlockedCount`, `\label{cor:accum-block-n}`),
- Direct-admission departure (`fbDirectDepCount`, `D_t^{n,A}`),
- Direct-admission in-service occupancy (`fbDirectActiveCount`, `S_t^{n,A}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section ArrivalMartingaleUniformConvergence

private lemma hasDensityOnPos_measure_Iic_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) : G (Iic 0) = 0 := by
  have hr : G.real (Iic 0) = 0 := by
    rw [hG.measureReal_Iic_eq 0]
    simp
  simp only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top G (Iic 0), or_false] at hr
  exact hr

private lemma ae_pos_of_hasLaw_hasDensityOnPos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {X : Ω → ℝ} (hX_m : Measurable X) (hX : HasLaw X G P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have h0 : P {ω | X ω ≤ 0} = 0 := by
    change P (X ⁻¹' Iic 0) = 0
    rw [← Measure.map_apply hX_m measurableSet_Iic, hX.map_eq]
    exact hasDensityOnPos_measure_Iic_zero hG
  rw [ae_iff]
  simpa [not_lt] using h0

private lemma fbDirectActive_eq_sub (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    (fbDirectActiveCount cap buf N0 V0srv V0buf μ V t : ℝ) =
      (fbDirectAdmCount cap buf N0 V0srv V0buf μ V t : ℝ) -
        (fbDirectDepCount cap buf N0 V0srv V0buf μ V t : ℝ) := by
  let l := (fbStateAt cap buf N0 V0srv V0buf μ V t).directAdm
  have hsplit : l.countP (fun p ↦ decide (t < p.2 + V p.1)) +
      l.countP (fun p ↦ decide (p.2 + V p.1 ≤ t)) = l.length := by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases hlt : t < p.2 + V p.1
      · have hnot : ¬ (p.2 + V p.1 ≤ t) := not_le.mpr hlt
        simp [hlt, hnot]
        omega
      · have hle : p.2 + V p.1 ≤ t := not_lt.mp hlt
        simp [hlt, hle]
        omega
  have hnat : (fbDirectActiveCount cap buf N0 V0srv V0buf μ V t : ℝ) +
      (fbDirectDepCount cap buf N0 V0srv V0buf μ V t : ℝ) =
      (fbDirectAdmCount cap buf N0 V0srv V0buf μ V t : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma monotoneOn_Icc_of_monotoneOn_Ici {f : ℝ → ℝ} {T : ℝ}
    (hf : MonotoneOn f (Ici 0)) : MonotoneOn f (Icc 0 T) :=
  hf.mono fun _ h ↦ h.1

/-- Uniform almost-sure convergence to zero on `[0, T]` of all five arrival-driven compensated
martingale processes for the finite-buffer $M_t/G/\text{cap}_n/(\text{cap}_n + \text{buf}_n)$
queue (`\label{eq:rhoA}`, `\label{eq:QA}`, `\label{eq:DA}`, `\label{cor:accum-block-n}`). -/
theorem finiteBuffer_arrival_compensated_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
    {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
    (hV0buf_meas : ∀ n r, Measurable (V0buf n r))
    (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInitA : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω)) (A n) P)
    (hInitA_V : ∀ n,
      IndepFun (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    let H₁ (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
      if fbSrvLeftCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) u < cap n
      then 1 else 0
    let H₃ (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
      if fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) u < buf n
      then 1 else 0
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbDirectAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * lam u)
      (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (fbBufAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (H₃ n u ω - H₁ n u ω) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (1 - H₃ n u ω) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H₁ n u ω * G.real (Iic (t - u)) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, TendstoUniformlyOn
        (fun n t ↦ (fbDirectActiveCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H₁ n u ω * (1 - G.real (Iic (t - u))) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T)) := by
  intro H₁ H₃
  have : NullSingletonClass G := hG.nullSingletonClass
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null (n : ℕ) : NullSingletonClass (Λ n) :=
    ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hΛ_fin (n : ℕ) : ∀ S ≥ 0, Λ n (Ioc 0 S) < ∞ := fun S hS ↦ by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint := (hlam_int S hS).const_mul (n : ℝ)
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    rw [heq]
    exact hint.2
  have hA_ord (n : ℕ) : IsOrderlyCountingMeasure (A n) P :=
    @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n) (Λ n) (hA_prm n)
      (hΛ_null n) (hΛ_fin n)
  have hA_ord_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
    ae_all_iff.mpr hA_ord
  have hV0buf_pos_all : ∀ᵐ ω ∂P, ∀ n r : ℕ, 0 < V0buf n r ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦
      ae_pos_of_hasLaw_hasDensityOnPos hG (hV0buf_meas n r) (hV0buf_law n r)
  have hV_pos_all : ∀ᵐ ω ∂P, ∀ n i : ℕ, 0 < V n i ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      ae_pos_of_hasLaw_hasDensityOnPos hG (hV_meas n i) (hV_law n i)
  let Λ_real_T : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ Λ_real_T := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
  let C : ℝ := discreteBdgConst 4 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T)
  have hC_nn : 0 ≤ C := mul_nonneg (discreteBdgConst_pos 4).le (by positivity)
  have hΛn_real (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (Λ n).real (Ioc 0 t) ≤ (n : ℝ) * Λ_real_T := by
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioc]
    have hint : IntegrableOn (fun u ↦ (n : ℝ) * lam u) (Ioc 0 t) volume :=
      ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).const_mul n
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun u _ ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    calc ∫ u in Ioc 0 t, (n : ℝ) * lam u
        = (n : ℝ) * ∫ u in Ioc 0 t, lam u := integral_const_mul _ _
      _ ≤ (n : ℝ) * Λ_real_T := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hlam_int T hT)
            (ae_of_all _ fun u ↦ hlam_nn u) (Ioc_subset_Ioc_right ht.2).eventuallySubset)
          (Nat.cast_nonneg n)
  let H₁_tr (n : ℕ) (T₀ u : ℝ) (ω : Ω) : ℝ :=
    if fbSrvLeftCountIic (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω)
        (A n ω) (fun i ↦ V n i ω) T₀ u < cap n
    then 1 else 0
  let H₃_tr (n : ℕ) (T₀ u : ℝ) (ω : Ω) : ℝ :=
    if fbBufLeftCountIic (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω)
        (A n ω) (fun i ↦ V n i ω) T₀ u < buf n
    then 1 else 0
  have hH₁_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ H₁ n u ω ∧ H₁ n u ω ≤ 1 := by
    dsimp only [H₁]; split_ifs <;> norm_num
  have hH₃_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ H₃ n u ω ∧ H₃ n u ω ≤ 1 := by
    dsimp only [H₃]; split_ifs <;> norm_num
  have hH₁_le_H₃ (n : ℕ) (u : ℝ) (ω : Ω) : H₁ n u ω ≤ H₃ n u ω := by
    dsimp only [H₁, H₃]
    by_cases hs : fbSrvLeftCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < cap n
    · have hinv := fbState_capacity_inv (hN0_le n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u
      have hq0 : fbBufLeftCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u = 0 := by
        rcases mul_eq_zero.mp hinv.2.2.2.2.2.1 with hz | hz
        · exact hz
        · omega
      have hbuf_lt := hq0 ▸ hbuf_pos n
      simp [hs, hbuf_lt]
    · simp only [hs, ↓reduceIte]
      split_ifs <;> norm_num
  have hH₁_ae_m (n : ℕ) : ∀ᵐ ω ∂P, Measurable (fun u ↦ H₁ n u ω) := by
    filter_upwards [hA_ord n] with ω hω
    have hm := (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω)).1
    exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have hH₃_ae_m (n : ℕ) : ∀ᵐ ω ∂P, Measurable (fun u ↦ H₃ n u ω) := by
    filter_upwards [hA_ord n] with ω hω
    have hm := (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω)).2.1
    exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have hH₁_left (n : ℕ) (t : ℝ) : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
      Tendsto (fun s ↦ H₁ n s ω) (𝓝[<] u) (𝓝 (H₁ n u ω)) := by
    filter_upwards [hA_ord n] with ω hω u hu
    exact (fbLeftCount_tendsto_nhdsWithin_lt (cap := cap n) (buf := buf n) (N0 := N0 n ω)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu.1).1
  have hH₃_left (n : ℕ) (t : ℝ) : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
      Tendsto (fun s ↦ H₃ n s ω) (𝓝[<] u) (𝓝 (H₃ n u ω)) := by
    filter_upwards [hA_ord n] with ω hω u hu
    exact (fbLeftCount_tendsto_nhdsWithin_lt (cap := cap n) (buf := buf n) (N0 := N0 n ω)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu.1).2
  have hH₁_adapt (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      ∃ H' : Ω → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
            (A n ω).restrict (Ioc 0 u),
            fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
          inferInstance)] H' ∧
        (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ H₁ n u =ᵐ[P] H' := by
    let φ : (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) → ℝ := fun q ↦
      if fbSrvLeftCount (cap n) (buf n) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 u < cap n
      then 1 else 0
    have hφ_m : Measurable φ := by
      have hcnt := (measurable_fbLeftCount_data (cap n) (buf n) u).1.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
          (measurable_fst.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
      exact Measurable.ite (measurableSet_lt hcnt measurable_const)
        measurable_const measurable_const
    let past : Ω → (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) := fun ω ↦
      ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
        (A n ω).restrict (Ioc 0 u),
        fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0)
    refine ⟨φ ∘ past, fun s hs ↦ ⟨φ ⁻¹' s, hφ_m hs, rfl⟩,
      fun ω ↦ by dsimp only [Function.comp_apply, φ]; split_ifs <;> norm_num, ?_⟩
    filter_upwards [hA_ord n] with ω hω
    dsimp only [H₁, Function.comp_apply, φ, past]
    change (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u).active.length < cap n
      then (1 : ℝ) else 0) =
      if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) ((A n ω).restrict (Ioc 0 u))
        (fun i ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0) u).active.length < cap n
      then 1 else 0
    rw [fbStateLt_eq_restrict (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
      (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu]
  have hH₃_adapt (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      ∃ H' : Ω → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
            (A n ω).restrict (Ioc 0 u),
            fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
          inferInstance)] H' ∧
        (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ H₃ n u =ᵐ[P] H' := by
    let φ : (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) → ℝ := fun q ↦
      if fbBufLeftCount (cap n) (buf n) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 u < buf n
      then 1 else 0
    have hφ_m : Measurable φ := by
      have hcnt := (measurable_fbLeftCount_data (cap n) (buf n) u).2.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
          (measurable_fst.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
      exact Measurable.ite (measurableSet_lt hcnt measurable_const)
        measurable_const measurable_const
    let past : Ω → (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) := fun ω ↦
      ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
        (A n ω).restrict (Ioc 0 u),
        fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0)
    refine ⟨φ ∘ past, fun s hs ↦ ⟨φ ⁻¹' s, hφ_m hs, rfl⟩,
      fun ω ↦ by dsimp only [Function.comp_apply, φ]; split_ifs <;> norm_num, ?_⟩
    filter_upwards [hA_ord n] with ω hω
    dsimp only [H₃, Function.comp_apply, φ, past]
    change (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u).waiting.length < buf n
      then (1 : ℝ) else 0) =
      if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) ((A n ω).restrict (Ioc 0 u))
        (fun i ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0) u).waiting.length < buf n
      then 1 else 0
    rw [fbStateLt_eq_restrict (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
      (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu]
  have hH₁_tr_m (n : ℕ) (T₀ : ℝ) : Measurable fun q : ℝ × Ω ↦ H₁_tr n T₀ q.1 q.2 := by
    have hm := (measurable_fbLeftCountIic_prod (cap n) (buf n) (hN0_meas n) (hV0srv_meas n)
      (hV0buf_meas n) (hA_prm n).measurable (hV_meas n) T₀).1
    exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have hH₃_tr_m (n : ℕ) (T₀ : ℝ) : Measurable fun q : ℝ × Ω ↦ H₃_tr n T₀ q.1 q.2 := by
    have hm := (measurable_fbLeftCountIic_prod (cap n) (buf n) (hN0_meas n) (hV0srv_meas n)
      (hV0buf_meas n) (hA_prm n).measurable (hV_meas n) T₀).2
    exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
  have hH₁_tr_ae (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t, H₁_tr n t u ω = H₁ n u ω := by
    filter_upwards [hA_ord n] with ω hω u hu
    dsimp only [H₁_tr, H₁]
    rw [fbSrvLeftCountIic_eq (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
      (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) ht hu.2]
  have hH₃_tr_ae (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t, H₃_tr n t u ω = H₃ n u ω := by
    filter_upwards [hA_ord n] with ω hω u hu
    dsimp only [H₃_tr, H₃]
    rw [fbBufLeftCountIic_eq (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
      (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) ht hu.2]
  have hfixed_comp {t : ℝ} (ht : t ∈ Icc 0 T) (out : ℕ → Ω → ℝ)
      (hout_m : ∀ n, Measurable (out n))
      (Hfn Hfn_tr : ℕ → ℝ → Ω → ℝ)
      (hHfn_bd : ∀ n u ω, 0 ≤ Hfn n u ω ∧ Hfn n u ω ≤ 1)
      (hHfn_ae_m : ∀ n, ∀ᵐ ω ∂P, Measurable (fun u ↦ Hfn n u ω))
      (hHfn_left : ∀ n, ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
        Tendsto (fun s ↦ Hfn n s ω) (𝓝[<] u) (𝓝 (Hfn n u ω)))
      (hHfn_adapt : ∀ n u, 0 ≤ u → ∃ H' : Ω → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
            (A n ω).restrict (Ioc 0 u),
            fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
          inferInstance)] H' ∧
        (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ Hfn n u =ᵐ[P] H')
      (hHfn_tr_m : ∀ n, Measurable fun q : ℝ × Ω ↦ Hfn_tr n q.1 q.2)
      (hHfn_tr_ae : ∀ n, ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t, Hfn_tr n u ω = Hfn n u ω)
      {ψ : ℝ → ℝ → ℝ} (hψ_meas : Measurable (Function.uncurry ψ))
      (hψ_bd : ∀ u x, 0 ≤ ψ u x ∧ ψ u x ≤ 1)
      {Ψ : ℝ → ℝ} (hΨ_meas : Measurable Ψ) (hΨ_def : ∀ u, Ψ u = ∫ x, ψ u x ∂G)
      (hout_int : ∀ n, ∀ᵐ ω ∂P, out n ω =
        ∫ p in Ioc 0 t ×ˢ univ, Hfn n p.1 ω * ψ p.1 p.2
          ∂(markedCountingMeasure (A n) (V n) ω)) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ out n ω / n -
        ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u) atTop (𝓝 0) := by
    let Z_tr (n : ℕ) (ω : Ω) : ℝ :=
      out n ω - (n : ℝ) * ∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u
    let X (n : ℕ) (ω : Ω) : ℝ := Z_tr n ω / (n : ℝ)
    have hZ_tr_m (n : ℕ) : Measurable (Z_tr n) := by
      have hint_m : Measurable fun ω ↦ ∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u := by
        have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
        have hprod_m : Measurable fun q : ℝ × Ω ↦ Hfn_tr n q.1 q.2 * Ψ q.1 * lam q.1 :=
          ((hHfn_tr_m n).mul (hΨ_meas.comp measurable_fst)).mul (hlam_meas.comp measurable_fst)
        exact hprod_m.stronglyMeasurable.integral_prod_left.measurable
      exact (hout_m n).sub (hint_m.const_mul (n : ℝ))
    have hX_m (n : ℕ) : Measurable (X n) := (hZ_tr_m n).div_const (n : ℝ)
    have hX_bd (n : ℕ) (hn : 1 ≤ n) :
        Integrable (fun ω ↦ |X n ω| ^ (4 : ℕ)) P ∧
          ∫ ω, |X n ω| ^ (4 : ℕ) ∂P ≤ C / (n : ℝ) ^ 2 := by
      have hZ_eq : Z_tr n =ᵐ[P] fun ω ↦
          ∫ p in Ioc 0 t ×ˢ univ, Hfn n p.1 ω * ψ p.1 p.2
            ∂(markedCountingMeasure (A n) (V n) ω) -
          ∫ u in Ioc 0 t, Hfn n u ω * (∫ x, ψ u x ∂G) ∂(Λ n) := by
        filter_upwards [hout_int n, hHfn_tr_ae n] with ω hω_out hω_tr
        have hint_sub : (∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u) =
            ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hω_tr u hu]
        have hΛ_eq : ∫ u in Ioc 0 t, Hfn n u ω * (∫ x, ψ u x ∂G) ∂(Λ n) =
            (n : ℝ) * ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u := by
          have hres : (Λ n).restrict (Ioc 0 t) =
              (volume.restrict (Ioc 0 t)).withDensity
                (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) :=
            restrict_withDensity measurableSet_Ioc _
          change ∫ u, Hfn n u ω * (∫ x, ψ u x ∂G) ∂((Λ n).restrict (Ioc 0 t)) = _
          rw [hres, integral_withDensity_eq_integral_toReal_smul₀
            (hlam_meas.const_mul (n : ℝ)).ennreal_ofReal.aemeasurable
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
            ← hΨ_def u]
          ring
        dsimp only [Z_tr]
        rw [hω_out, hint_sub, hΛ_eq]
      have hInit_m : Measurable fun ω ↦
          (N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω) :=
        (hN0_meas n).prodMk ((measurable_pi_iff.mpr (hV0srv_meas n)).prodMk
          (measurable_pi_iff.mpr (hV0buf_meas n)))
      have hbdg := @integral_pow_four_marked_sub_intensity_le Ω (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) _ _ P _
        (fun ω ↦ (N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω))
        hInit_m (A n) (Λ n) (hA_prm n) (hΛ_null n) (hΛ_fin n)
        (V n) (hV_meas n) (hV_indep n) G _ (hV_law n)
        (hInitA n) (hInitA_V n) t ht.1 (Hfn n) (hHfn_bd n)
        (hHfn_ae_m n) (hHfn_left n) (hHfn_adapt n) ψ hψ_meas hψ_bd (Z_tr n) hZ_eq (hZ_tr_m n)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpow4_eq (ω : Ω) : |X n ω| ^ (4 : ℕ) = ((n : ℝ) ^ 4)⁻¹ * |Z_tr n ω| ^ (4 : ℕ) := by
        dsimp only [X]
        rw [abs_div, abs_of_pos hn_pos, div_pow, div_eq_mul_inv, mul_comm]
      simp_rw [hpow4_eq]
      refine ⟨hbdg.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hΛn_bd := hΛn_real n ht
      have hΛn_nn : 0 ≤ (Λ n).real (Ioc 0 t) := ENNReal.toReal_nonneg
      have hquad : 40 * ((Λ n).real (Ioc 0 t)) ^ 2 + 120 * (Λ n).real (Ioc 0 t) ≤
          (n : ℝ) ^ 2 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T) := by
        have hsq : ((Λ n).real (Ioc 0 t)) ^ 2 ≤ ((n : ℝ) * Λ_real_T) ^ 2 :=
          pow_le_pow_left₀ hΛn_nn hΛn_bd 2
        have hlin : (Λ n).real (Ioc 0 t) ≤ (n : ℝ) ^ 2 * Λ_real_T := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact hΛn_bd.trans (mul_le_mul_of_nonneg_right (by nlinarith) hΛT_nn)
        nlinarith
      calc ((n : ℝ) ^ 4)⁻¹ * ∫ ω, |Z_tr n ω| ^ (4 : ℕ) ∂P
          ≤ ((n : ℝ) ^ 4)⁻¹ * (discreteBdgConst 4 *
              (40 * ((Λ n).real (Ioc 0 t)) ^ 2 + 120 * (Λ n).real (Ioc 0 t))) :=
            mul_le_mul_of_nonneg_left hbdg.2 (by positivity)
        _ ≤ ((n : ℝ) ^ 4)⁻¹ * (discreteBdgConst 4 *
              ((n : ℝ) ^ 2 * (40 * Λ_real_T ^ 2 + 120 * Λ_real_T))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hquad (discreteBdgConst_pos 4).le) (by positivity)
        _ = C / (n : ℝ) ^ 2 := by dsimp only [C]; field_simp
    have hX_ae := tendsto_zero_ae_of_integral_pow_four_le hX_m hX_bd
    have hHfn_tr_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ u ∈ Ioc 0 t, Hfn_tr n u ω = Hfn n u ω :=
      ae_all_iff.mpr hHfn_tr_ae
    filter_upwards [hX_ae, hHfn_tr_all] with ω hω_lim hω_tr
    refine hω_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hint_sub : (∫ u in Ioc 0 t, Hfn_tr n u ω * Ψ u * lam u) =
        ∫ u in Ioc 0 t, Hfn n u ω * Ψ u * lam u :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hω_tr n u hu]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [X, Z_tr]
    rw [hint_sub, sub_div, mul_div_cancel_left₀ _ hn0]
  have hfixed (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (fbDirectAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H₁ n u ω * lam u) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (fbBufAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (H₃ n u ω - H₁ n u ω) * lam u) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, (1 - H₃ n u ω) * lam u) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (fbDirectDepCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
          ∫ u in Ioc 0 t, H₁ n u ω * G.real (Iic (t - u)) * lam u) atTop (𝓝 0)) := by
    let ψB : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψC : ℝ → ℝ → ℝ := fun u x ↦ if x ≤ t - u then 1 else 0
    have hψB_m : Measurable (Function.uncurry ψB) := measurable_const
    have hψC_m : Measurable (Function.uncurry ψC) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
        measurable_const measurable_const
    have hψB_bd (u x : ℝ) : 0 ≤ ψB u x ∧ ψB u x ≤ 1 := ⟨zero_le_one, le_rfl⟩
    have hψC_bd (u x : ℝ) : 0 ≤ ψC u x ∧ ψC u x ≤ 1 := by
      dsimp only [ψC]; split_ifs <;> norm_num
    have hΨB (u : ℝ) : ∫ x, ψB u x ∂G = (1 : ℝ) := by simp [ψB]
    have hΨC (u : ℝ) : ∫ x, ψC u x ∂G = G.real (Iic (t - u)) := by
      have h_eq : ψC u = (Iic (t - u)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [ψC, Set.indicator_apply]
      rw [h_eq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    have hΨC_m : Measurable fun u ↦ G.real (Iic (t - u)) := by
      have heq : (fun u ↦ G.real (Iic (t - u))) = fun u ↦ (cdf G (t - u) : ℝ) := by
        ext u; exact (cdf_eq_measureReal_Iic G (t - u)).symm
      rw [heq]
      exact ((Measure.continuous_cdf_of_noAtoms G).comp
        (continuous_const.sub continuous_id)).measurable
    have hout_m (n : ℕ) := measurable_fbOutputs_at (cap n) (buf n) (hN0_meas n) (hV0srv_meas n)
      (hV0buf_meas n) (hA_prm n).measurable (hV_meas n) t
    have hH₃₁_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ H₃ n u ω - H₁ n u ω ∧ H₃ n u ω - H₁ n u ω ≤ 1 :=
      ⟨sub_nonneg.mpr (hH₁_le_H₃ n u ω),
        by linarith [(hH₃_bd n u ω).2, (hH₁_bd n u ω).1]⟩
    have h1H₃_bd (n : ℕ) (u : ℝ) (ω : Ω) : 0 ≤ 1 - H₃ n u ω ∧ 1 - H₃ n u ω ≤ 1 :=
      ⟨sub_nonneg.mpr (hH₃_bd n u ω).2, by linarith [(hH₃_bd n u ω).1]⟩
    have hH₃₁_ae_m (n : ℕ) : ∀ᵐ ω ∂P, Measurable (fun u ↦ H₃ n u ω - H₁ n u ω) := by
      filter_upwards [hH₃_ae_m n, hH₁_ae_m n] with ω h3 h1; exact h3.sub h1
    have h1H₃_ae_m (n : ℕ) : ∀ᵐ ω ∂P, Measurable (fun u ↦ 1 - H₃ n u ω) := by
      filter_upwards [hH₃_ae_m n] with ω h3; exact measurable_const.sub h3
    have hH₃₁_left (n : ℕ) : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
        Tendsto (fun s ↦ H₃ n s ω - H₁ n s ω) (𝓝[<] u) (𝓝 (H₃ n u ω - H₁ n u ω)) := by
      filter_upwards [hH₃_left n t, hH₁_left n t] with ω h3 h1 u hu
      exact (h3 u hu).sub (h1 u hu)
    have h1H₃_left (n : ℕ) : ∀ᵐ ω ∂P, ∀ u ∈ Ioc 0 t,
        Tendsto (fun s ↦ 1 - H₃ n s ω) (𝓝[<] u) (𝓝 (1 - H₃ n u ω)) := by
      filter_upwards [hH₃_left n t] with ω h3 u hu
      exact tendsto_const_nhds.sub (h3 u hu)
    have hH₃₁_adapt (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
        ∃ H' : Ω → ℝ,
          Measurable[(MeasurableSpace.comap
            (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
              (A n ω).restrict (Ioc 0 u),
              fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
            inferInstance)] H' ∧
          (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ (fun ω ↦ H₃ n u ω - H₁ n u ω) =ᵐ[P] H' := by
      let φ : (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) → ℝ := fun q ↦
        (if fbBufLeftCount (cap n) (buf n) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 u < buf n
          then (1 : ℝ) else 0) -
        (if fbSrvLeftCount (cap n) (buf n) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 u < cap n
          then (1 : ℝ) else 0)
      have hφ_m : Measurable φ := by
        have h1 := (measurable_fbLeftCount_data (cap n) (buf n) u).1.comp
          (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
            (measurable_fst.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
        have h3 := (measurable_fbLeftCount_data (cap n) (buf n) u).2.comp
          (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
            (measurable_fst.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
        exact (Measurable.ite (measurableSet_lt h3 measurable_const)
            measurable_const measurable_const).sub
          (Measurable.ite (measurableSet_lt h1 measurable_const)
            measurable_const measurable_const)
      let past : Ω → (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ × (ℕ → ℝ) := fun ω ↦
        ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
          (A n ω).restrict (Ioc 0 u),
          fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0)
      refine ⟨φ ∘ past, fun s hs ↦ ⟨φ ⁻¹' s, hφ_m hs, rfl⟩, fun ω ↦ ?_, ?_⟩
      · have hbd1 : 0 ≤ (if fbSrvLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
            (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u < cap n then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hbd3 : (if fbBufLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
            (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u < buf n then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        have hle : (if fbSrvLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
            (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u < cap n then (1 : ℝ) else 0) ≤
            (if fbBufLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
            (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u < buf n then (1 : ℝ) else 0) := by
          by_cases hs : fbSrvLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
              (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u < cap n
          · have hinv := fbState_capacity_inv (hN0_le n ω) (past ω).1.2.1 (past ω).1.2.2
              (past ω).2.1 (past ω).2.2 u
            have hq0 : fbBufLeftCount (cap n) (buf n) (past ω).1.1 (past ω).1.2.1
                (past ω).1.2.2 (past ω).2.1 (past ω).2.2 u = 0 := by
              rcases mul_eq_zero.mp hinv.2.2.2.2.2.1 with hz | hz
              · exact hz
              · dsimp only [past] at hs hz; omega
            simp [hs, hq0 ▸ hbuf_pos n]
          · simp only [hs, ↓reduceIte]; split_ifs <;> norm_num
        dsimp only [Function.comp_apply, φ] at *
        exact ⟨sub_nonneg.mpr hle, by linarith⟩
      · filter_upwards [hA_ord n] with ω hω
        dsimp only [H₃, H₁, Function.comp_apply, φ, past]
        change (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u).waiting.length < buf n
            then (1 : ℝ) else 0) -
          (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u).active.length < cap n
            then (1 : ℝ) else 0) =
          (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
              (fun r ↦ V0buf n r ω) ((A n ω).restrict (Ioc 0 u))
              (fun i ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0) u).waiting.length <
              buf n
            then (1 : ℝ) else 0) -
          (if (fbStateLt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
              (fun r ↦ V0buf n r ω) ((A n ω).restrict (Ioc 0 u))
              (fun i ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0) u).active.length <
              cap n
            then (1 : ℝ) else 0)
        rw [fbStateLt_eq_restrict (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) hω.1 hω.2.2 (fun i ↦ V n i ω) hu]
    have h1H₃_adapt (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
        ∃ H' : Ω → ℝ,
          Measurable[(MeasurableSpace.comap
            (fun ω ↦ ((N0 n ω, fun k ↦ V0srv n k ω, fun r ↦ V0buf n r ω),
              (A n ω).restrict (Ioc 0 u),
              fun i : ℕ ↦ if i < ⌊(A n ω).real (Ioc 0 u)⌋₊ then V n i ω else 0))
            inferInstance)] H' ∧
          (∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1) ∧ (fun ω ↦ 1 - H₃ n u ω) =ᵐ[P] H' := by
      obtain ⟨H', hH'm, hH'bd, hH'ae⟩ := hH₃_adapt n u hu
      exact ⟨fun ω ↦ 1 - H' ω, measurable_const.sub hH'm,
        fun ω ↦ ⟨by linarith [(hH'bd ω).2], by linarith [(hH'bd ω).1]⟩,
        hH'ae.mono fun ω hω ↦ by simp [hω]⟩
    have hDadm := hfixed_comp ht
      (fun n ω ↦ (fbDirectAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ))
      (fun n ↦ Measurable.of_discrete.comp (hout_m n).2.2.2.2.1)
      H₁ (fun n ↦ H₁_tr n t) hH₁_bd hH₁_ae_m (fun n ↦ hH₁_left n t) hH₁_adapt
      (fun n ↦ hH₁_tr_m n t) (fun n ↦ hH₁_tr_ae n ht.1)
      hψB_m hψB_bd (Ψ := fun _ ↦ 1) measurable_const (fun u ↦ (hΨB u).symm)
      fun n ↦ by
        filter_upwards [hA_ord n] with ω hω
        simpa [ψB] using (fb_eq_markedCountingIntegral (hN0_le n ω) (hbuf_pos n)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.1 hω.2.2 ht.1).1
    have hBadm := hfixed_comp ht
      (fun n ω ↦ (fbBufAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ))
      (fun n ↦ Measurable.of_discrete.comp (hout_m n).2.2.2.2.2.1)
      (fun n u ω ↦ H₃ n u ω - H₁ n u ω) (fun n u ω ↦ H₃_tr n t u ω - H₁_tr n t u ω)
      hH₃₁_bd hH₃₁_ae_m hH₃₁_left hH₃₁_adapt
      (fun n ↦ (hH₃_tr_m n t).sub (hH₁_tr_m n t))
      (fun n ↦ by
        filter_upwards [hH₃_tr_ae n ht.1, hH₁_tr_ae n ht.1] with ω h3 h1 u hu
        simp [h3 u hu, h1 u hu])
      hψB_m hψB_bd (Ψ := fun _ ↦ 1) measurable_const (fun u ↦ (hΨB u).symm)
      fun n ↦ by
        filter_upwards [hA_ord n] with ω hω
        simpa [ψB] using (fb_eq_markedCountingIntegral (hN0_le n ω) (hbuf_pos n)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.1 hω.2.2 ht.1).2.1
    have hBlk := hfixed_comp ht
      (fun n ω ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ))
      (fun n ↦ Measurable.of_discrete.comp (hout_m n).2.2.2.2.2.2)
      (fun n u ω ↦ 1 - H₃ n u ω) (fun n u ω ↦ 1 - H₃_tr n t u ω)
      h1H₃_bd h1H₃_ae_m h1H₃_left h1H₃_adapt
      (fun n ↦ measurable_const.sub (hH₃_tr_m n t))
      (fun n ↦ by
        filter_upwards [hH₃_tr_ae n ht.1] with ω h3 u hu
        simp [h3 u hu])
      hψB_m hψB_bd (Ψ := fun _ ↦ 1) measurable_const (fun u ↦ (hΨB u).symm)
      fun n ↦ by
        filter_upwards [hA_ord n] with ω hω
        simpa [ψB] using (fb_eq_markedCountingIntegral (hN0_le n ω) (hbuf_pos n)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.1 hω.2.2 ht.1).2.2.1
    have hDdep := hfixed_comp ht
      (fun n ω ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ))
      (fun n ↦ Measurable.of_discrete.comp (measurable_fbDirectDepCount_at (cap n) (buf n)
        (hN0_meas n) (hV0srv_meas n) (hV0buf_meas n) (hA_prm n).measurable (hV_meas n) t))
      H₁ (fun n ↦ H₁_tr n t) hH₁_bd hH₁_ae_m (fun n ↦ hH₁_left n t) hH₁_adapt
      (fun n ↦ hH₁_tr_m n t) (fun n ↦ hH₁_tr_ae n ht.1)
      hψC_m hψC_bd (Ψ := fun u ↦ G.real (Iic (t - u))) hΨC_m (fun u ↦ (hΨC u).symm)
      fun n ↦ by
        filter_upwards [hA_ord n] with ω hω
        simpa [ψC] using (fb_eq_markedCountingIntegral (hN0_le n ω) (hbuf_pos n)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) hω.1 hω.2.1 hω.2.2 ht.1).2.2.2.2
    refine ⟨?_, ?_, ?_, hDdep⟩
    · simpa only [mul_one] using hDadm
    · simpa only [mul_one] using hBadm
    · simpa only [mul_one] using hBlk
  let q (m j : ℕ) : ℝ := if j ≤ m + 1 then (j : ℝ) * T / ((m : ℝ) + 1) else T
  have hq_mem (m j : ℕ) : q m j ∈ Icc 0 T := by
    dsimp only [q]
    split_ifs with hjm
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have h1 : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hjm
      exact (mul_le_mul_of_nonneg_right h1 hT).trans_eq (mul_comm _ _)
    · exact ⟨hT, le_rfl⟩
  have hgrid_all : ∀ᵐ ω ∂P, ∀ m j : ℕ,
      Tendsto (fun n : ℕ ↦ (fbDirectAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        ∫ u in Ioc 0 (q m j), H₁ n u ω * lam u) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (fbBufAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        ∫ u in Ioc 0 (q m j), (H₃ n u ω - H₁ n u ω) * lam u) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        ∫ u in Ioc 0 (q m j), (1 - H₃ n u ω) * lam u) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        ∫ u in Ioc 0 (q m j), H₁ n u ω * G.real (Iic (q m j - u)) * lam u) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro j
    have hq := hfixed (q m j) (hq_mem m j)
    filter_upwards [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hΛ_uc : UniformContinuousOn (fun t ↦ ∫ u in Ioc 0 t, lam u) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_integral_Ioc hT (hlam_int T hT))
  have hG_uc : UniformContinuous (fun x : ℝ ↦ G.real (Iic x)) := by
    have heq : (fun x : ℝ ↦ G.real (Iic x)) = fun x : ℝ ↦ (cdf G x : ℝ) := by
      ext x; exact (cdf_eq_measureReal_Iic G x).symm
    rw [heq]
    exact uniformContinuous_cdf_of_nullSingleton G
  have hgood_grid (ε : ℝ) (hε : 0 < ε) :
      ∃ m : ℕ,
        (∀ j ∈ Finset.Icc 1 (m + 1),
          (∫ u in Ioc (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)) ((j : ℝ) * T / ((m : ℝ) + 1)),
            lam u) ≤ ε / 2) ∧
        (∀ x y : ℝ, |x - y| ≤ T / ((m : ℝ) + 1) → |G.real (Iic x) - G.real (Iic y)| ≤
          ε / (2 * (Λ_real_T + 1))) := by
    obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hΛ_uc (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuous_iff.mp hG_uc (ε / (2 * (Λ_real_T + 1)))
      (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (lt_min hδ₁ hδ₂) (add_pos_of_nonneg_of_pos hT
      zero_lt_one) : 0 < min δ₁ δ₂ / (T + 1))
    have hstep_lt : T / ((m : ℝ) + 1) < min δ₁ δ₂ := by
      calc T / ((m : ℝ) + 1) ≤ (T + 1) * (1 / ((m : ℝ) + 1)) := by
            rw [mul_one_div]; gcongr; linarith
        _ < (T + 1) * (min δ₁ δ₂ / (T + 1)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = min δ₁ δ₂ := by field_simp
    refine ⟨m, fun j hj ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hs_a : ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) ∈ Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hj1 : ((j - 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : j - 1 ≤ m + 1)
        exact (mul_le_mul_of_nonneg_right hj1 hT).trans_eq (mul_comm _ _)
      have hs_b : (j : ℝ) * T / ((m : ℝ) + 1) ∈ Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hj1 : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj_mem.2
        exact (mul_le_mul_of_nonneg_right hj1 hT).trans_eq (mul_comm _ _)
      have hdist : dist ((j : ℝ) * T / ((m : ℝ) + 1))
          (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)) < δ₁ := by
        have hsub : (j : ℝ) * T / ((m : ℝ) + 1) - ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) =
            T / ((m : ℝ) + 1) := by
          rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
        rw [Real.dist_eq, hsub, abs_of_nonneg (by positivity)]
        exact hstep_lt.trans_le (min_le_left _ _)
      have hint_sub : ∫ u in Ioc (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1))
          ((j : ℝ) * T / ((m : ℝ) + 1)), lam u =
          (∫ u in Ioc 0 ((j : ℝ) * T / ((m : ℝ) + 1)), lam u) -
            ∫ u in Ioc 0 (((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1)), lam u := by
        have hle : ((j - 1 : ℕ) : ℝ) * T / ((m : ℝ) + 1) ≤ (j : ℝ) * T / ((m : ℝ) + 1) := by
          gcongr; exact_mod_cast Nat.sub_le j 1
        have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right hs_a.2))
          ((hlam_int T hT).mono_set (Ioc_subset_Ioc_left hs_a.1 |>.trans
            (Ioc_subset_Ioc_right hs_b.2)))
        rw [Ioc_union_Ioc_eq_Ioc hs_a.1 hle] at hun
        linarith
      rw [hint_sub]
      have hd := huc₁ _ hs_b _ hs_a hdist
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans hd.le
    · have hdist : dist x y < δ₂ := by
        rw [Real.dist_eq]
        exact hxy.trans_lt (hstep_lt.trans_le (min_le_right _ _))
      exact (huc₂ hdist).le
  have hmain_ae : ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun n t ↦ (fbDirectAdmCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * lam u) (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbBufAdmCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, (H₃ n u ω - H₁ n u ω) * lam u) (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, (1 - H₃ n u ω) * lam u) (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * G.real (Iic (t - u)) * lam u) (fun _ ↦ 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n t ↦ (fbDirectActiveCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * (1 - G.real (Iic (t - u))) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) := by
    filter_upwards [hA_ord_all, hV0buf_pos_all, hV_pos_all, hgrid_all] with
        ω hω_ord hω_V0b hω_V hω_grid
    have hH₁_m (n : ℕ) : Measurable (fun u ↦ H₁ n u ω) := by
      have hm := (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)).1
      exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
    have hH₃_m (n : ℕ) : Measurable (fun u ↦ H₃ n u ω) := by
      have hm := (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)).2.1
      exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const
    have hK_int {K : ℕ → ℝ → ℝ} (hK_m : ∀ n, Measurable (K n))
        (hK_bd : ∀ n u, 0 ≤ K n u ∧ K n u ≤ 1) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
        IntegrableOn (fun u ↦ K n u * lam u) (Ioc 0 t) volume :=
      ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        ((hK_m n).mul hlam_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_bd n u).1, abs_of_nonneg (hlam_nn u)]
          exact mul_le_of_le_one_left (hlam_nn u) (hK_bd n u).2)
    have hunif_lam (out : ℕ → ℝ → ℝ) (K : ℕ → ℝ → ℝ)
        (hout_mono : ∀ n, MonotoneOn (out n) (Icc 0 T)) (hout_0 : ∀ n, out n 0 = 0)
        (hK_m : ∀ n, Measurable (K n)) (hK_bd : ∀ n u, 0 ≤ K n u ∧ K n u ≤ 1)
        (hpt : ∀ m j, Tendsto (fun n ↦ out n (q m j) - ∫ u in Ioc 0 (q m j), K n u * lam u)
          atTop (𝓝 0)) :
        TendstoUniformlyOn (fun n t ↦ out n t - ∫ u in Ioc 0 t, K n u * lam u)
          (fun _ ↦ 0) atTop (Icc 0 T) := by
      refine tendstoUniformlyOn_of_monotoneOn_grid hT hout_mono
        (fun n s _ t ht hst ↦ setIntegral_mono_set (hK_int hK_m hK_bd n ht)
          (ae_of_all _ fun u ↦ mul_nonneg (hK_bd n u).1 (hlam_nn u))
          (Ioc_subset_Ioc_right hst).eventuallySubset)
        (fun n ↦ by simp [hout_0 n]) fun ε hε ↦ ?_
      obtain ⟨m, hstep, _⟩ := hgood_grid ε hε
      let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
      refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
        by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
        fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
      · have hj_mem := Finset.mem_Icc.mp hj
        have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
            hT).trans_eq (mul_comm _ _)⟩
        have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
            (mul_comm _ _)⟩
        have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
        have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hK_int hK_m hK_bd n hsn_mem)
          ((hK_int hK_m hK_bd n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
        rw [Ioc_union_Ioc_eq_Ioc hsn_mem.1 hle] at hun
        have hdiff : (∫ u in Ioc 0 (s j), K n u * lam u) -
            ∫ u in Ioc 0 (s (j - 1)), K n u * lam u =
            ∫ u in Ioc (s (j - 1)) (s j), K n u * lam u := by linarith
        rw [hdiff]
        have hle_lam : ∫ u in Ioc (s (j - 1)) (s j), K n u * lam u ≤
            ∫ u in Ioc (s (j - 1)) (s j), lam u := by
          refine setIntegral_mono_on
            ((hK_int hK_m hK_bd n hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
            ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsn_mem.1 hsj_mem.2))
            measurableSet_Ioc fun u _ ↦ mul_le_of_le_one_left (hlam_nn u) (hK_bd n u).2
        exact hle_lam.trans ((hstep j hj).trans (by linarith))
      · have hsq : s j = q m j := by simp [s, q, hj]
        simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hpt m j).abs
    have hmono (n : ℕ) := fbStateAt_monotone (cap := cap n) (buf := buf n) (N0 := N0 n ω)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
      (fun i ↦ V n i ω) (hω_V0b n) (hω_V n)
    have h0_int (n : ℕ) := fb_eq_markedCountingIntegral (hN0_le n ω) (hbuf_pos n)
      (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (V := V n) (hω_ord n).1
      (hω_ord n).2.1 (hω_ord n).2.2 le_rfl
    have hH₃₁_bd' (n : ℕ) (u : ℝ) : 0 ≤ H₃ n u ω - H₁ n u ω ∧ H₃ n u ω - H₁ n u ω ≤ 1 :=
      ⟨sub_nonneg.mpr (hH₁_le_H₃ n u ω), by linarith [(hH₃_bd n u ω).2, (hH₁_bd n u ω).1]⟩
    have h1H₃_bd' (n : ℕ) (u : ℝ) : 0 ≤ 1 - H₃ n u ω ∧ 1 - H₃ n u ω ≤ 1 :=
      ⟨sub_nonneg.mpr (hH₃_bd n u ω).2, by linarith [(hH₃_bd n u ω).1]⟩
    have hDadm_u := hunif_lam
      (fun n t ↦ (fbDirectAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
      (fun n u ↦ H₁ n u ω)
      (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
        ((hmono n).2.2.1 hs.1 ht.1 hst) (Nat.cast_nonneg n))
      (fun n ↦ by
        have hz := (h0_int n).1
        simp only [Ioc_self, empty_prod, setIntegral_empty, Nat.cast_eq_zero] at hz
        simp [hz])
      hH₁_m (fun n u ↦ hH₁_bd n u ω) (fun m j ↦ (hω_grid m j).1)
    have hBadm_u := hunif_lam
      (fun n t ↦ (fbBufAdmCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
      (fun n u ↦ H₃ n u ω - H₁ n u ω)
      (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
        ((hmono n).2.2.2.1 hs.1 ht.1 hst) (Nat.cast_nonneg n))
      (fun n ↦ by
        have hz := (h0_int n).2.1
        simp only [Ioc_self, empty_prod, setIntegral_empty, Nat.cast_eq_zero] at hz
        simp [hz])
      (fun n ↦ (hH₃_m n).sub (hH₁_m n)) hH₃₁_bd' (fun m j ↦ (hω_grid m j).2.1)
    have hBlk_u := hunif_lam
      (fun n t ↦ (fbBlockedCount (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
        (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
      (fun n u ↦ 1 - H₃ n u ω)
      (fun n s hs t ht hst ↦ div_le_div_of_nonneg_right
        ((hmono n).2.2.2.2.1 hs.1 ht.1 hst) (Nat.cast_nonneg n))
      (fun n ↦ by
        have hz := (h0_int n).2.2.1
        simp only [Ioc_self, empty_prod, setIntegral_empty, Nat.cast_eq_zero] at hz
        simp [hz])
      (fun n ↦ measurable_const.sub (hH₃_m n)) h1H₃_bd' (fun m j ↦ (hω_grid m j).2.2.1)
    have hC_int (n : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
        IntegrableOn (fun u ↦ H₁ n u ω * G.real (Iic (s - u)) * lam u) (Ioc 0 t) volume := by
      have hm : Measurable fun u ↦ H₁ n u ω * G.real (Iic (s - u)) * lam u :=
        ((hH₁_m n).mul
          (hG_uc.continuous.comp (continuous_const.sub continuous_id)).measurable).mul hlam_meas
      refine ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      have h01 := hH₁_bd n u ω
      have hG01 : 0 ≤ G.real (Iic (s - u)) ∧ G.real (Iic (s - u)) ≤ 1 :=
        ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg hG01.1,
        abs_of_nonneg (hlam_nn u)]
      exact mul_le_of_le_one_left (hlam_nn u)
        ((mul_le_of_le_one_left hG01.1 h01.2).trans hG01.2)
    have hDdep_mono (n : ℕ) : MonotoneOn (fun t ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω)
        (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n)
        (Icc 0 T) := by
      intro s hs t ht hst
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast (by
        have hpref := (fbStateAt_prefix (cap := cap n) (buf := buf n) (N0 := N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
          (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) hs.1 hst).2.1
        change ((fbStateAt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) s).directAdm.countP
              (fun p ↦ decide (p.2 + V n p.1 ω ≤ s)) ≤
          (fbStateAt (cap n) (buf n) (N0 n ω) (fun k ↦ V0srv n k ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t).directAdm.countP
              (fun p ↦ decide (p.2 + V n p.1 ω ≤ t)))
        rw [hpref, List.countP_filter]
        exact List.countP_mono_left fun p _ ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact fun h ↦ h.1.trans hst)
    have hDdep_u : TendstoUniformlyOn (fun n t ↦ (fbDirectDepCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * G.real (Iic (t - u)) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) := by
      refine tendstoUniformlyOn_of_monotoneOn_grid hT hDdep_mono
        (fun n a ha b hb hab ↦ ?_)
        (fun n ↦ by
          have hz := (h0_int n).2.2.2.2
          simp only [Ioc_self, empty_prod, setIntegral_empty, Nat.cast_eq_zero] at hz
          simp [hz])
        fun ε hε ↦ ?_
      · have hsub1 := setIntegral_mono_set (hC_int n hb hb)
          (ae_of_all _ fun u ↦ mul_nonneg
            (mul_nonneg (hH₁_bd n u ω).1 ENNReal.toReal_nonneg) (hlam_nn u))
          (Ioc_subset_Ioc_right hab).eventuallySubset
        have hsub2 : (∫ u in Ioc 0 a, H₁ n u ω * G.real (Iic (a - u)) * lam u) ≤
            ∫ u in Ioc 0 a, H₁ n u ω * G.real (Iic (b - u)) * lam u := by
          refine setIntegral_mono (hC_int n ha ha) (hC_int n hb ha) fun u ↦ ?_
          have hGmono : G.real (Iic (a - u)) ≤ G.real (Iic (b - u)) :=
            measureReal_mono (Iic_subset_Iic.mpr (by linarith)) (measure_ne_top G _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGmono (hH₁_bd n u ω).1) (hlam_nn u)
        exact hsub2.trans hsub1
      · obtain ⟨m, hstep, hGstep⟩ := hgood_grid ε hε
        let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
        refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
          by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
          fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
        · have hj_mem := Finset.mem_Icc.mp hj
          have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
            dsimp only [s]; rw [div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
              hT).trans_eq (mul_comm _ _)⟩
          have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
            dsimp only [s]; rw [div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
              (mul_comm _ _)⟩
          have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
          have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hC_int n hsj_mem hsn_mem)
            ((hC_int n hsj_mem hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
          rw [Ioc_union_Ioc_eq_Ioc hsn_mem.1 hle] at hun
          have hsplit : (∫ u in Ioc 0 (s j), H₁ n u ω * G.real (Iic (s j - u)) * lam u) -
              ∫ u in Ioc 0 (s (j - 1)), H₁ n u ω * G.real (Iic (s (j - 1) - u)) * lam u =
              (∫ u in Ioc (s (j - 1)) (s j), H₁ n u ω * G.real (Iic (s j - u)) * lam u) +
                ∫ u in Ioc 0 (s (j - 1)),
                  (H₁ n u ω * G.real (Iic (s j - u)) * lam u -
                    H₁ n u ω * G.real (Iic (s (j - 1) - u)) * lam u) := by
            rw [integral_sub (hC_int n hsj_mem hsn_mem) (hC_int n hsn_mem hsn_mem)]
            linarith
          have hterm1 : ∫ u in Ioc (s (j - 1)) (s j),
              H₁ n u ω * G.real (Iic (s j - u)) * lam u ≤
              ∫ u in Ioc (s (j - 1)) (s j), lam u := by
            refine setIntegral_mono_on
              ((hC_int n hsj_mem hsj_mem).mono_set (Ioc_subset_Ioc_left hsn_mem.1))
              ((hlam_int T hT).mono_set (Ioc_subset_Ioc hsn_mem.1 hsj_mem.2))
              measurableSet_Ioc fun u _ ↦ ?_
            have h01 := hH₁_bd n u ω
            have hG01 : 0 ≤ G.real (Iic (s j - u)) ∧ G.real (Iic (s j - u)) ≤ 1 :=
              ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
            exact mul_le_of_le_one_left (hlam_nn u)
              ((mul_le_of_le_one_left hG01.1 h01.2).trans hG01.2)
          have hterm2 : ∫ u in Ioc 0 (s (j - 1)),
              (H₁ n u ω * G.real (Iic (s j - u)) * lam u -
                H₁ n u ω * G.real (Iic (s (j - 1) - u)) * lam u) ≤
              (ε / (2 * (Λ_real_T + 1))) * Λ_real_T := by
            have hconst_int : IntegrableOn (fun u ↦ (ε / (2 * (Λ_real_T + 1))) * lam u)
                (Ioc 0 (s (j - 1))) volume :=
              ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right hsn_mem.2)).const_mul _
            have hle_pt : ∫ u in Ioc 0 (s (j - 1)),
                (H₁ n u ω * G.real (Iic (s j - u)) * lam u -
                  H₁ n u ω * G.real (Iic (s (j - 1) - u)) * lam u) ≤
                ∫ u in Ioc 0 (s (j - 1)), (ε / (2 * (Λ_real_T + 1))) * lam u := by
              refine setIntegral_mono ((hC_int n hsj_mem hsn_mem).sub (hC_int n hsn_mem hsn_mem))
                hconst_int fun u ↦ ?_
              have hsub_u : |(s j - u) - (s (j - 1) - u)| ≤ T / ((m : ℝ) + 1) := by
                have heq : (s j - u) - (s (j - 1) - u) = T / ((m : ℝ) + 1) := by
                  dsimp only [s]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
                rw [heq, abs_of_nonneg (by positivity)]
              have hGdiff := (le_abs_self _).trans (hGstep (s j - u) (s (j - 1) - u) hsub_u)
              have hfac : H₁ n u ω * G.real (Iic (s j - u)) * lam u -
                  H₁ n u ω * G.real (Iic (s (j - 1) - u)) * lam u =
                  H₁ n u ω * (G.real (Iic (s j - u)) - G.real (Iic (s (j - 1) - u))) * lam u := by
                ring
              rw [hfac]
              refine mul_le_mul_of_nonneg_right ?_ (hlam_nn u)
              have hnn : 0 ≤ G.real (Iic (s j - u)) - G.real (Iic (s (j - 1) - u)) :=
                sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr (by linarith))
                  (measure_ne_top G _))
              exact (mul_le_of_le_one_left hnn (hH₁_bd n u ω).2).trans hGdiff
            calc _ ≤ ∫ u in Ioc 0 (s (j - 1)), (ε / (2 * (Λ_real_T + 1))) * lam u := hle_pt
              _ = (ε / (2 * (Λ_real_T + 1))) * ∫ u in Ioc 0 (s (j - 1)), lam u :=
                  integral_const_mul _ _
              _ ≤ (ε / (2 * (Λ_real_T + 1))) * Λ_real_T := mul_le_mul_of_nonneg_left
                  (setIntegral_mono_set (hlam_int T hT) (ae_of_all _ fun u ↦ hlam_nn u)
                    (Ioc_subset_Ioc_right hsn_mem.2).eventuallySubset) (by positivity)
          have hterm2' : (ε / (2 * (Λ_real_T + 1))) * Λ_real_T ≤ ε / 2 := by
            rw [show (ε / (2 * (Λ_real_T + 1))) * Λ_real_T =
                (ε / 2) * (Λ_real_T / (Λ_real_T + 1)) by field_simp]
            exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (by linarith)).mpr (by linarith))
          rw [hsplit]
          exact (add_le_add (hterm1.trans (hstep j hj)) (hterm2.trans hterm2')).trans (by linarith)
        · have hsq : s j = q m j := by simp [s, q, hj]
          simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hω_grid m j).2.2.2.abs
    have hDact_u : TendstoUniformlyOn (fun n t ↦ (fbDirectActiveCount (cap n) (buf n) (N0 n ω)
          (fun k ↦ V0srv n k ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
        ∫ u in Ioc 0 t, H₁ n u ω * (1 - G.real (Iic (t - u))) * lam u)
        (fun _ ↦ 0) atTop (Icc 0 T) := by
      have hsub := (hDadm_u.sub hDdep_u).congr_right fun _ _ ↦ sub_zero (0 : ℝ)
      refine hsub.congr (Eventually.of_forall fun n t ht ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [fbDirectActive_eq_sub, sub_div,
        show (fun u ↦ H₁ n u ω * (1 - G.real (Iic (t - u))) * lam u) =
          fun u ↦ H₁ n u ω * lam u - H₁ n u ω * G.real (Iic (t - u)) * lam u by
          ext u; ring,
        integral_sub (hK_int hH₁_m (fun k u ↦ hH₁_bd k u ω) n ht) (hC_int n ht ht)]
      ring
    exact ⟨hDadm_u, hBadm_u, hBlk_u, hDdep_u, hDact_u⟩
  exact ⟨hmain_ae.mono fun _ h ↦ h.1, hmain_ae.mono fun _ h ↦ h.2.1,
    hmain_ae.mono fun _ h ↦ h.2.2.1, hmain_ae.mono fun _ h ↦ h.2.2.2.1,
    hmain_ae.mono fun _ h ↦ h.2.2.2.2⟩

end ArrivalMartingaleUniformConvergence

end Papers.arxiv_2511_07650
