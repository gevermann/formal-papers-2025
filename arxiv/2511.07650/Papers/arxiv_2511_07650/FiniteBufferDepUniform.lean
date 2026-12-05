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

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferDecomposition
public import Papers.arxiv_2511_07650.FiniteBufferQueue
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.FiniteBufferDepMartingale
import Papers.arxiv_2511_07650.FiniteBufferMeasurability
import Papers.arxiv_2511_07650.FiniteBufferPrefix
import Papers.arxiv_2511_07650.Volterra
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Finite-Buffer Queue Uniform Convergence of Promotion Martingale Residuals

Proves the fourth-moment Burkholder–Davis–Gundy estimate, fixed-`t` almost-sure convergence,
equicontinuity of `Y_t^{n,D}`, and uniform almost-sure convergence on `[0, T]` for the
compensated buffer-promotion departure and active-service processes `X_t^{n,D}` and `X_t^{S,n,D}`
(`arXiv:2511.07650v2`, Section 4.3, `\label{eq:YnD-cont}`, `\label{eq:XDto0-fix-t}`,
`\label{eq:XDto0}`, `\label{eq:XsDto0}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section PromotionUniformConvergence

private lemma fbCmp_false_eqU (x b : ℝ) : fbCmp false x b = decide (x ≤ b) := rfl

private lemma promMartProc_zero_eqU (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (N0 : ℕ)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) :
    promMartProc cap buf G t N0 V0srv V0buf μ V 0 = 0 := rfl

private lemma promMartSum_eqU (G : Measure ℝ) (t : ℝ) (l : List FBDepRec) :
    promMartSum G t l =
      ((l.filter (·.prom)).map
        (fun e ↦ (if e.time + e.promSvc ≤ t then (1 : ℝ) else 0) -
          (cdf G (t - e.time) : ℝ))).sum := rfl

private lemma promMartProc_eqU (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (N0 : ℕ)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (k : ℕ) :
    promMartProc cap buf G t N0 V0srv V0buf μ V k =
      promMartSum G t (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).depLog := rfl

private lemma fbDoDeparture_nil_eqU (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (hw : st.waiting = []) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := rest
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoDeparture_cons_eqU (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (c : BufCust) (cs : List BufCust) (hw : st.waiting = c :: cs) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := (d + custSvc V0buf V c, .promoted) :: rest
        waiting := cs
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, true, some c, custSvc V0buf V c⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoArrival_eqU (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    fbDoArrival cap buf V st ta =
      if st.active.length < cap then
        { st with
          active := (ta + V st.nextArr, .direct) :: st.active, nextArr := st.nextArr + 1,
          directAdm := (st.nextArr, ta) :: st.directAdm }
      else if st.waiting.length < buf then
        { st with
          waiting := st.waiting ++ [.arr st.nextArr], nextArr := st.nextArr + 1,
          bufAdm := (st.nextArr, ta) :: st.bufAdm }
      else
        { st with nextArr := st.nextArr + 1, blocked := (st.nextArr, ta) :: st.blocked } := rfl

private lemma fbInitState_depLog_eqU (cap N0 : ℕ) (V0srv : ℕ → ℝ) :
    (fbInitState cap N0 V0srv).depLog = [] := rfl

private lemma fbPromCount_eqU (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.countP (·.prom) := rfl

private lemma fbDepCount_eqU (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbDepCount cap buf N0 V0srv V0buf μ V t =
      (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.length := rfl

private lemma fbPromDepCount_eqU (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromDepCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
        (fun e ↦ decide (e.time + e.promSvc ≤ t)) := rfl

private lemma fbPromActiveCount_eqU (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromActiveCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
        (fun e ↦ decide (t < e.time + e.promSvc)) := rfl

private lemma ae_pos_of_hasLaw_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {X : Ω → ℝ} (hX_m : Measurable X) (hX : HasLaw X G P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have hr : G.real (Iic 0) = 0 := by rw [hG.measureReal_Iic_eq 0]; simp
  have hG0 : G (Iic 0) = 0 := by
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top G (Iic 0)] using hr
  have h0 : P {ω | X ω ≤ 0} = 0 := by
    change P (X ⁻¹' Iic 0) = 0
    rw [← Measure.map_apply hX_m measurableSet_Iic, hX.map_eq]
    exact hG0
  rw [ae_iff]
  simpa [not_lt] using h0

private lemma fbPromActive_add_dep (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    (fbPromActiveCount cap buf N0 V0srv V0buf μ V t : ℝ) +
      (fbPromDepCount cap buf N0 V0srv V0buf μ V t : ℝ) =
      (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) := by
  rw [fbPromActiveCount_eqU, fbPromDepCount_eqU, fbPromCount_eqU]
  have hlen_p : (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.countP (·.prom) =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).length :=
    List.countP_eq_length_filter ..
  rw [hlen_p]
  set l := (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)
  have hnat : l.countP (fun e ↦ decide (t < e.time + e.promSvc)) +
      l.countP (fun e ↦ decide (e.time + e.promSvc ≤ t)) = l.length := by
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.countP_cons, List.length_cons]
      by_cases hlt : t < e.time + e.promSvc
      · have hnot : ¬ (e.time + e.promSvc ≤ t) := not_le.mpr hlt
        simp [hlt, hnot]; omega
      · have hle : e.time + e.promSvc ≤ t := not_lt.mp hlt
        simp [hlt, hle]; omega
  exact_mod_cast hnat

private lemma fbProm_cdf_sum_prefix_eq {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ)
    (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i)
    (G : Measure ℝ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).map
        (fun e ↦ (cdf G (t - e.time) : ℝ))).sum =
      (((fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time t)).map
        (fun e ↦ (cdf G (t - e.time) : ℝ))).sum := by
  have hpref := (fbStateAt_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
    hV0buf_pos hV_pos ht htT).1
  rw [hpref, List.filter_filter]

private lemma filter_map_sum_eq_ite {α : Type*} (p : α → Bool) (f : α → ℝ) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun e ↦ if p e then f e else 0).sum
  | [] => rfl
  | e :: es => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons, ← filter_map_sum_eq_ite p f es]
    cases p e <;> simp

private lemma countP_sub_eq_sum_ite {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ e ∈ l, q e = true → p e = true) →
      (l.countP p : ℝ) - (l.countP q : ℝ) =
        (l.map fun e ↦ if !q e && p e then (1 : ℝ) else 0).sum
  | [], _ => by simp
  | e :: es, h => by
    have hes := countP_sub_eq_sum_ite p q es fun x hx ↦ h x (List.mem_cons_of_mem e hx)
    have he := h e List.mem_cons_self
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases hq : q e
    · cases hp : p e <;> simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Bool.not_false,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have hp : p e = true := he hq
      simp only [hp, ↓reduceIte, Nat.cast_add, Nat.cast_one, Bool.not_true, Bool.false_and,
        Bool.false_eq_true]
      linarith

/-- Pathwise monotonicity and equicontinuity bound for `Y_t^{n,D}` (`\label{eq:YnD-cont}`). -/
theorem fbProm_cdf_sum_monotone_and_oscillation {cap buf N0 : ℕ} (V0srv V0buf : ℕ → ℝ)
    {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ)
    (hV0buf_pos : ∀ r, 0 < V0buf r) (hV_pos : ∀ i, 0 < V i) (G : Measure ℝ) {T : ℝ} :
    let Y : ℝ → ℝ := fun t ↦
      (((fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time t)).map
        (fun e ↦ (cdf G (t - e.time) : ℝ))).sum
    MonotoneOn Y (Icc 0 T) ∧
      ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
        Y t - Y s ≤
          (cdf G (t - s) : ℝ) *
            ((fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) -
              (fbPromCount cap buf N0 V0srv V0buf μ V s : ℝ)) +
          (((fbStateAt cap buf N0 V0srv V0buf μ V T).depLog.filter
              (fun e ↦ e.prom && fbCmp false e.time s)).map
            (fun e ↦ (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ))).sum := by
  intro Y
  set l := (fbStateAt cap buf N0 V0srv V0buf μ V T).depLog with hl_def
  have hY_eq (t : ℝ) : Y t =
      (l.map fun e ↦ if e.prom && fbCmp false e.time t then (cdf G (t - e.time) : ℝ) else 0).sum :=
    filter_map_sum_eq_ite _ _ l
  refine ⟨fun s _ t _ hst ↦ ?_, fun {s t} hs ht hst ↦ ?_⟩
  · rw [hY_eq s, hY_eq t]
    clear hY_eq Y hl_def
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_le_add ?_ ih
      cases hp : e.prom
      · simp
      · simp only [Bool.true_and, fbCmp_false_eqU]
        by_cases hes : e.time ≤ s
        · have het : e.time ≤ t := hes.trans hst
          simp only [hes, het, decide_true, ↓reduceIte]
          exact monotone_cdf G (by linarith)
        · simp only [hes, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact cdf_nonneg G _
          · exact le_rfl
  · have hprom_diff :
        (fbPromCount cap buf N0 V0srv V0buf μ V t : ℝ) -
          (fbPromCount cap buf N0 V0srv V0buf μ V s : ℝ) =
        (l.map fun e ↦
          if !(e.prom && fbCmp false e.time s) && (e.prom && fbCmp false e.time t) then (1 : ℝ)
          else 0).sum := by
      have hp_t := (fbStateAt_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
        hV0buf_pos hV_pos ht.1 ht.2).1
      have hp_s := (fbStateAt_prefix (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
        hV0buf_pos hV_pos hs.1 hs.2).1
      rw [fbPromCount_eqU, fbPromCount_eqU, hp_t, hp_s, List.countP_filter, List.countP_filter,
        ← hl_def]
      refine countP_sub_eq_sum_ite _ _ l fun e _ he ↦ ?_
      simp only [Bool.and_eq_true, fbCmp_false_eqU, decide_eq_true_eq] at he ⊢
      exact ⟨he.1, he.2.trans hst⟩
    rw [hY_eq t, hY_eq s, hprom_diff, filter_map_sum_eq_ite]
    clear hprom_diff hY_eq Y hl_def
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hhead :
          (if e.prom && fbCmp false e.time t then (cdf G (t - e.time) : ℝ) else 0) -
            (if e.prom && fbCmp false e.time s then (cdf G (s - e.time) : ℝ) else 0) ≤
          (cdf G (t - s) : ℝ) *
            (if !(e.prom && fbCmp false e.time s) && (e.prom && fbCmp false e.time t) then (1 : ℝ)
              else 0) +
          if e.prom && fbCmp false e.time s then
            (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ) else 0 := by
        cases hp : e.prom
        · simp
        · simp only [Bool.true_and, fbCmp_false_eqU]
          by_cases hes : e.time ≤ s
          · have het : e.time ≤ t := hes.trans hst
            simp [hes, het]
          · by_cases het : e.time ≤ t
            · simp only [hes, het, decide_false, decide_true, Bool.not_false, Bool.and_self,
                Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one, add_zero]
              have hle_diff : t - e.time ≤ t - s := by linarith [not_le.mp hes]
              exact monotone_cdf G hle_diff
            · simp [hes, het]
      linarith

/-- Fourth-moment Burkholder–Davis–Gundy estimate for the scaled promotion residual `X_t^{n,D}`
(`\label{eq:XDto0-fix-t}`). -/
theorem fbPromMart_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {cap buf n : ℕ} (hn : 1 ≤ n)
    {N0 : Ω → ℕ} (hN0_m : Measurable N0) (hN0_le : ∀ ω, N0 ω ≤ cap + buf)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv_m : ∀ r, Measurable (V0srv r))
    (hV0buf_m : ∀ r, Measurable (V0buf r)) (hV0buf_ind : iIndepFun V0buf P)
    (hV0buf_law : ∀ r, HasLaw (V0buf r) G P)
    {A : Ω → Measure ℝ}
    (hA_prm : TauCeti.Probability.IsPoissonRandomMeasure P A
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → Ω → ℝ} (hV_m : ∀ i, Measurable (V i)) (hV_ind : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) G P)
    (hInit_V0buf : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) (fun ω r ↦ V0buf r ω) P)
    (hInitA : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω)) A P)
    (hInitA_V : IndepFun (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω))
      (fun ω i ↦ V i ω) P)
    {t T : ℝ} (ht : t ∈ Icc 0 T) :
    let X (ω : Ω) : ℝ :=
      ((fbPromDepCount cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
          (A ω) (fun i ↦ V i ω) t : ℝ) -
        (((fbStateAt cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
            (A ω) (fun i ↦ V i ω) T).depLog.filter
            (fun e ↦ e.prom && fbCmp false e.time t)).map
          (fun e ↦ (cdf G (t - e.time) : ℝ))).sum) / n
    Integrable (fun ω ↦ |X ω| ^ (4 : ℕ)) P ∧
      ∫ ω, |X ω| ^ (4 : ℕ) ∂P ≤
        discreteBdgConst 4 *
          (2 * ((cap + buf : ℕ) : ℝ) ^ 2 +
            2 * ((n : ℝ) ^ 2 * (∫ u in Ioc 0 T, lam u) ^ 2 +
              (n : ℝ) * ∫ u in Ioc 0 T, lam u)) / (n : ℝ) ^ 4 := by
  intro X
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Λ : Measure ℝ := volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null : NullSingletonClass Λ :=
    ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hΛ_fin (S : ℝ) (hS : 0 ≤ S) : Λ (Ioc 0 S) < ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint := (hlam_int S hS).const_mul (n : ℝ)
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    rw [heq]; exact hint.2
  have hA_ord : IsOrderlyCountingMeasure A P :=
    isOrderlyCountingMeasure_of_isPoissonRandomMeasure hA_prm hΛ_fin
  have hMG := fbDepStep_martingale cap buf G t hN0_m hV0srv_m hV0buf_m hV0buf_ind hV0buf_law
    hA_prm.measurable hV_m hV_ind hV_law hInit_V0buf hInitA hInitA_V
  let ℱ := fbDepFiltr cap buf t N0 hN0_m V0srv V0buf hV0srv_m hV0buf_m A hA_prm.measurable V hV_m
  let M : ℕ → Ω → ℝ := fun k ω ↦
    promMartProc cap buf G t (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) k
  have hM0 : M 0 =ᵐ[P] 0 := ae_of_all _ fun ω ↦ promMartProc_zero_eqU ..
  let ΛT : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ ΛT := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
  let r_t : ℝ≥0 := (Λ (Ioc 0 t)).toNNReal
  have hr_le : (r_t : ℝ) ≤ (n : ℝ) * ΛT := by
    change Λ.real (Ioc 0 t) ≤ (n : ℝ) * ΛT
    rw [measureReal_def, withDensity_apply _ measurableSet_Ioc]
    have hint : IntegrableOn (fun u ↦ (n : ℝ) * lam u) (Ioc 0 t) volume :=
      ((hlam_int T hT).mono_set (Ioc_subset_Ioc_right ht.2)).const_mul n
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun u _ ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hlam_int T hT) (ae_of_all _ fun u ↦ hlam_nn u)
        (Ioc_subset_Ioc_right ht.2).eventuallySubset) (Nat.cast_nonneg n)
  let Z_bd : Ω → ℝ := fun ω ↦
    2 * ((cap + buf : ℕ) : ℝ) ^ 2 + 2 * (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ) ^ 2
  have hlaw_cast : HasLaw (fun ω ↦ (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ)) Po(ℝ, r_t) P := by
    have hlaw0 : HasLaw (fun ω ↦ ⌊(A ω).real (Ioc 0 t)⌋₊) (poissonMeasure r_t) P := by
      convert hA_prm.hasLaw_natFloor measurableSet_Ioc (hΛ_fin t ht.1) using 2 with ω
      rw [measureReal_def, floor_toReal_eq_floor_toNNReal]
    exact (hasLaw_map (P := poissonMeasure r_t)
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp hlaw0
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) Po(ℝ, r_t) := by
    have h_nat : Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) (poissonMeasure r_t) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r_t (by norm_num : (0 : ℝ) ≤ 2)
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_nat
  have hA2_int : Integrable (fun ω ↦ (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ) ^ 2) P :=
    hlaw_cast.integrable_comp hsq_int
  have hZ_int : Integrable Z_bd P :=
    (integrable_const _).add (hA2_int.const_mul 2)
  have hZ_int_le :
      ∫ ω, Z_bd ω ∂P ≤
        2 * ((cap + buf : ℕ) : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ΛT ^ 2 + (n : ℝ) * ΛT) := by
    have hEA2 : ∫ ω, (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ) ^ 2 ∂P = (r_t : ℝ) ^ 2 + (r_t : ℝ) := by
      have hcomp := hlaw_cast.integral_comp
        (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
      simpa only [Function.comp_def, TauCeti.Probability.integral_sq_map_cast_poissonMeasure] using
        hcomp
    dsimp only [Z_bd]
    rw [integral_add (integrable_const _) (hA2_int.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, hEA2]
    have hr_nn : (0 : ℝ) ≤ r_t := NNReal.coe_nonneg r_t
    have hr2_le : (r_t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ΛT ^ 2 := by
      calc (r_t : ℝ) ^ 2 ≤ ((n : ℝ) * ΛT) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
        _ = (n : ℝ) ^ 2 * ΛT ^ 2 := mul_pow _ _ _
    linarith
  let B_top : ℝ :=
    discreteBdgConst 4 *
      (2 * ((cap + buf : ℕ) : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ΛT ^ 2 + (n : ℝ) * ΛT))
  have hB_nn : 0 ≤ B_top := mul_nonneg (discreteBdgConst_pos 4).le (by positivity)
  have hK_bd (K : ℕ) :
      Measurable (M K) ∧ Integrable (fun ω ↦ |M K ω| ^ (4 : ℕ)) P ∧
        ∫ ω, |M K ω| ^ (4 : ℕ) ∂P ≤ B_top := by
    have hMK_m : Measurable (M K) := ((hMG.1 K).mono (ℱ.le K)).measurable
    have hqv_ae : ∀ᵐ ω ∂P, quadraticVariation M K ω ≤
        (N0 ω + ⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ) := by
      filter_upwards [hA_ord] with ω hω
      rw [quadraticVariation_def]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (fbDepStep_quadVar_le_and_terminal cap buf G ht.1 (N0 ω) (fun r ↦ V0srv r ω)
          (fun r ↦ V0buf r ω) hω.1 hω.2.2 (fun i ↦ V i ω)).1 K
    have hqv2_ae : ∀ᵐ ω ∂P, quadraticVariation M K ω ^ ((4 : ℝ) / 2) ≤ Z_bd ω := by
      filter_upwards [hqv_ae] with ω hω
      have hp : quadraticVariation M K ω ^ ((4 : ℝ) / 2) = quadraticVariation M K ω ^ 2 := by
        rw [show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, ← Real.rpow_natCast]; norm_num
      rw [hp]
      have hN_le : (N0 ω : ℝ) ≤ ((cap + buf : ℕ) : ℝ) := by exact_mod_cast hN0_le ω
      have h1 : quadraticVariation M K ω ^ 2 ≤
          (((cap + buf : ℕ) : ℝ) + (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (quadraticVariation_nonneg M K ω) (by linarith) 2
      dsimp only [Z_bd]
      nlinarith [sq_nonneg (((cap + buf : ℕ) : ℝ) - (⌊(A ω).real (Ioc 0 t)⌋₊ : ℝ))]
    have hqv_m : Measurable (quadraticVariation M K) :=
      ((hMG.1.quadraticVariation K).mono (ℱ.le K)).measurable
    have hqv_int : Integrable (fun ω ↦ quadraticVariation M K ω ^ ((4 : ℝ) / 2)) P :=
      hZ_int.mono' (hqv_m.pow_const ((4 : ℝ) / 2)).aestronglyMeasurable
        (hqv2_ae.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M K ω) _)]
          exact hω)
    have hbdg := hMG.integral_abs_rpow_le_quadraticVariation hM0 (by norm_num : (1 : ℝ) ≤ 4) K
      hqv_int
    have hMK_bound : ∀ k ω, |M k ω| ≤ k := by
      intro k
      induction k with
      | zero => intro ω; simp [M, promMartProc_zero_eqU]
      | succ k ih =>
        intro ω
        have hstep : |M (k + 1) ω - M k ω| ≤ 1 := by
          have hqv1 : (M (k + 1) ω - M k ω) ^ 2 ≤ 1 := by
            dsimp only [M]
            rcases fbUsedSteps_step_cases cap buf (N0 ω) (fun r ↦ V0srv r ω)
                (fun r ↦ V0buf r ω) (A ω) (fun i ↦ V i ω) false t k with
              ⟨hst, _, _⟩ | ⟨m, rest, _, _, hst, _, _⟩ | ⟨ta, _, _, _, hst, _, _⟩
            · rw [promMartProc_eqU, promMartProc_eqU, hst, sub_self]; norm_num
            · set st := fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
                (A ω) (fun i ↦ V i ω) false t k
              cases hw : st.waiting with
              | nil =>
                have hdl : ((fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
                    (A ω) (fun i ↦ V i ω) false t (k + 1)).depLog.filter (·.prom)) =
                    st.depLog.filter (·.prom) := by
                  rw [hst, fbDoDeparture_nil_eqU _ _ _ _ _ _ hw]; simp
                rw [promMartProc_eqU, promMartProc_eqU, promMartSum_eqU, promMartSum_eqU, hdl,
                  sub_self]
                norm_num
              | cons c cs =>
                have hdl : ((fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
                    (A ω) (fun i ↦ V i ω) false t (k + 1)).depLog.filter (·.prom)) =
                    ⟨m.1, m.2, true, some c,
                      custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) c⟩ ::
                    st.depLog.filter (·.prom) := by
                  rw [hst, fbDoDeparture_cons_eqU _ _ _ _ _ _ c cs hw]; simp
                rw [promMartProc_eqU, promMartProc_eqU, promMartSum_eqU, promMartSum_eqU, hdl,
                  List.map_cons, List.sum_cons]
                dsimp only
                have h1 : 0 ≤ (if m.1 + custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) c ≤ t then
                    (1 : ℝ) else 0) ∧
                  (if m.1 + custSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) c ≤ t then (1 : ℝ)
                    else 0) ≤ 1 := by split_ifs <;> norm_num
                have h2 : 0 ≤ (cdf G (t - m.1) : ℝ) ∧ (cdf G (t - m.1) : ℝ) ≤ 1 :=
                  ⟨cdf_nonneg G _, cdf_le_one G _⟩
                nlinarith
            · have hdl : ((fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
                  (A ω) (fun i ↦ V i ω) false t (k + 1)).depLog.filter (·.prom)) =
                  ((fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
                    (A ω) (fun i ↦ V i ω) false t k).depLog.filter (·.prom)) := by
                rw [hst, fbDoArrival_eqU]; split_ifs <;> rfl
              rw [promMartProc_eqU, promMartProc_eqU, promMartSum_eqU, promMartSum_eqU, hdl,
                sub_self]
              norm_num
          nlinarith [abs_nonneg (M (k + 1) ω - M k ω), sq_abs (M (k + 1) ω - M k ω)]
        have htri : |M (k + 1) ω| ≤ |M k ω| + |M (k + 1) ω - M k ω| := by
          simpa using abs_add_le (M k ω) (M (k + 1) ω - M k ω)
        push_cast
        linarith [ih ω]
    have hMK4_int : Integrable (fun ω ↦ |M K ω| ^ (4 : ℕ)) P :=
      Integrable.of_bound ((continuous_abs.measurable.comp hMK_m).pow_const 4).aestronglyMeasurable
        ((K : ℝ) ^ 4) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMK_bound K ω) 4)
    refine ⟨hMK_m, hMK4_int, ?_⟩
    calc ∫ ω, |M K ω| ^ (4 : ℕ) ∂P
        = ∫ ω, |M K ω| ^ (4 : ℝ) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp_rw [← Real.rpow_natCast]; norm_num
      _ ≤ discreteBdgConst 4 * ∫ ω, quadraticVariation M K ω ^ ((4 : ℝ) / 2) ∂P := hbdg
      _ ≤ discreteBdgConst 4 * ∫ ω, Z_bd ω ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hqv_int hZ_int hqv2_ae)
            (discreteBdgConst_pos 4).le
      _ ≤ B_top := mul_le_mul_of_nonneg_left hZ_int_le (discreteBdgConst_pos 4).le
  have hX_meas : Measurable X := by
    obtain ⟨hm1, hm2⟩ := measurable_fbProm_cdf_sum_at cap buf hN0_m hV0srv_m hV0buf_m
      hA_prm.measurable hV_m G T t
    exact (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hm1).sub hm2).div_const
      (n : ℝ)
  have hV0buf_pos : ∀ᵐ ω ∂P, ∀ r : ℕ, 0 < V0buf r ω :=
    ae_all_iff.mpr fun r ↦ ae_pos_of_hasLaw_density hG (hV0buf_m r) (hV0buf_law r)
  have hV_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < V i ω :=
    ae_all_iff.mpr fun i ↦ ae_pos_of_hasLaw_density hG (hV_m i) (hV_law i)
  have hM_tendsto : ∀ᵐ ω ∂P, Tendsto (fun K ↦ M K ω / (n : ℝ)) atTop (𝓝 (X ω)) := by
    filter_upwards [hA_ord, hV0buf_pos, hV_pos] with ω hω hV0b hV'
    have hterm := (fbDepStep_quadVar_le_and_terminal cap buf G ht.1 (N0 ω) (fun r ↦ V0srv r ω)
      (fun r ↦ V0buf r ω) hω.1 hω.2.2 (fun i ↦ V i ω)).2
    have hpref := fbProm_cdf_sum_prefix_eq (cap := cap) (buf := buf) (N0 := N0 ω)
      (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω) hω.1 hω.2.2 (fun i ↦ V i ω) hV0b hV' G ht.1 ht.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (fbFuel (N0 ω) (A ω) t)] with K hK
    dsimp only [M, X]
    rw [hterm K hK, hpref]
  have hX4_meas : Measurable fun ω ↦ |X ω| ^ (4 : ℕ) :=
    (continuous_abs.measurable.comp hX_meas).pow_const 4
  have hMK_div4_meas (K : ℕ) : Measurable fun ω ↦ |M K ω / (n : ℝ)| ^ (4 : ℕ) :=
    (continuous_abs.measurable.comp ((hK_bd K).1.div_const (n : ℝ))).pow_const 4
  have hlim_enorm : ∀ᵐ ω ∂P, ENNReal.ofReal (|X ω| ^ (4 : ℕ)) ≤
      liminf (fun K ↦ ENNReal.ofReal (|M K ω / (n : ℝ)| ^ (4 : ℕ))) atTop := by
    filter_upwards [hM_tendsto] with ω hω
    have htend : Tendsto (fun K ↦ ENNReal.ofReal (|M K ω / (n : ℝ)| ^ (4 : ℕ))) atTop
        (𝓝 (ENNReal.ofReal (|X ω| ^ (4 : ℕ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_abs.continuousAt.tendsto.comp hω).pow 4)
    rw [htend.liminf_eq]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (4 : ℕ)) ∂P ≤
      ENNReal.ofReal (B_top / (n : ℝ) ^ 4) := by
    calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (4 : ℕ)) ∂P
        ≤ ∫⁻ ω, liminf (fun K ↦ ENNReal.ofReal (|M K ω / (n : ℝ)| ^ (4 : ℕ))) atTop ∂P :=
          lintegral_mono_ae hlim_enorm
      _ ≤ liminf (fun K ↦ ∫⁻ ω, ENNReal.ofReal (|M K ω / (n : ℝ)| ^ (4 : ℕ)) ∂P) atTop :=
          lintegral_liminf_le fun K ↦ ENNReal.measurable_ofReal.comp (hMK_div4_meas K)
      _ ≤ ENNReal.ofReal (B_top / (n : ℝ) ^ 4) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun K ↦ ?_).frequently
          have hdiv_eq : (fun ω ↦ |M K ω / (n : ℝ)| ^ (4 : ℕ)) =
              fun ω ↦ (|M K ω| ^ (4 : ℕ)) / (n : ℝ) ^ 4 := by
            ext ω; rw [abs_div, abs_of_pos hn_pos, div_pow]
          have hdiv_int : Integrable (fun ω ↦ |M K ω / (n : ℝ)| ^ (4 : ℕ)) P := by
            rw [hdiv_eq]; exact (hK_bd K).2.1.div_const _
          rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int
            (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hdiv_eq, integral_div]
          exact div_le_div_of_nonneg_right (hK_bd K).2.2 (by positivity)
  have hX4_int : Integrable (fun ω ↦ |X ω| ^ (4 : ℕ)) P := by
    refine ⟨hX4_meas.aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖|X ω| ^ (4 : ℕ)‖ₑ) = fun ω ↦ ENNReal.ofReal (|X ω| ^ (4 : ℕ)) := by
      ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    rw [HasFiniteIntegral, heq]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hX4_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg hB_nn (by positivity)),
    ofReal_integral_eq_lintegral_ofReal hX4_int
      (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  exact hlin_le

/-- Uniform almost-sure convergence to zero on `[0, T]` of both `X_t^{n,D}` and `X_t^{S,n,D}`
(`\label{eq:XDto0}`, `\label{eq:XsDto0}`). -/
theorem finiteBuffer_prom_compensated_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {cap buf : ℕ → ℕ} {c β : ℝ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {N0 : ℕ → Ω → ℕ} (hN0_m : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
    {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_m : ∀ n r, Measurable (V0srv n r))
    (hV0buf_m : ∀ n r, Measurable (V0buf n r))
    (hV0buf_ind : ∀ n, iIndepFun (V0buf n) P)
    (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
    (hV0srv_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_m : ∀ n i, Measurable (V n i))
    (hV_ind : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInit_V0buf : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
    (hInitA : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
    (hInitA_V : ∀ n,
      IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    let Y_D (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
      (((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time t)).map
        (fun e ↦ (cdf G (t - e.time) : ℝ))).sum / n
    let Y_SD (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
      (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - Y_D n t ω
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - Y_D n t ω)
      (fun _ ↦ 0) atTop (Icc 0 T)) ∧
    (∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbPromActiveCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - Y_SD n t ω)
      (fun _ ↦ 0) atTop (Icc 0 T)) := by
  intro Y_D Y_SD
  have : NullSingletonClass G := hG.nullSingletonClass
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null (n : ℕ) : NullSingletonClass (Λ n) :=
    ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hΛ_fin (n : ℕ) (S : ℝ) (hS : 0 ≤ S) : Λ n (Ioc 0 S) < ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have hint := (hlam_int S hS).const_mul (n : ℝ)
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    rw [heq]; exact hint.2
  have hA_ord_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
    ae_all_iff.mpr fun n ↦
      @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n) (Λ n) (hA_prm n)
        (hΛ_null n) (hΛ_fin n)
  have hV0buf_pos_all : ∀ᵐ ω ∂P, ∀ n r : ℕ, 0 < V0buf n r ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦
      ae_pos_of_hasLaw_density hG (hV0buf_m n r) (hV0buf_law n r)
  have hV_pos_all : ∀ᵐ ω ∂P, ∀ n i : ℕ, 0 < V n i ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      ae_pos_of_hasLaw_density hG (hV_m n i) (hV_law n i)
  -- Uniform bound on `(cap n + buf n) / n`
  have hcb_lim : Tendsto (fun n : ℕ ↦ ((cap n + buf n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (c + β)) := by
    simpa [Nat.cast_add, add_div] using hcap_lim.add hbuf_lim
  obtain ⟨N_cb, hN_cb⟩ := (Metric.tendsto_atTop.mp hcb_lim) 1 zero_lt_one
  let M_cb : ℝ := max (|c + β| + 1)
    (((Finset.range (N_cb + 1)).image (fun k ↦ ((cap k + buf k : ℕ) : ℝ))).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))⟩)
  have hM_cb_pos : 0 ≤ M_cb := (by positivity : 0 ≤ |c + β| + 1).trans (le_max_left _ _)
  have hcb_le (n : ℕ) (hn : 1 ≤ n) : ((cap n + buf n : ℕ) : ℝ) ≤ M_cb * (n : ℝ) := by
    by_cases hge : N_cb ≤ n
    · have hd := hN_cb n hge
      rw [Real.dist_eq, abs_lt] at hd
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlt : ((cap n + buf n : ℕ) : ℝ) / (n : ℝ) ≤ |c + β| + 1 := by
        linarith [le_abs_self (c + β), hd.2]
      exact ((div_le_iff₀ hn_pos).mp hlt).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le)
    · have hmem : n ∈ Finset.range (N_cb + 1) := Finset.mem_range.mpr (by omega)
      have hle_max : ((cap n + buf n : ℕ) : ℝ) ≤ M_cb :=
        (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k ↦ ((cap k + buf k : ℕ) : ℝ))
          hmem)).trans (le_max_right _ _)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  let ΛT : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ ΛT := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
  -- Fixed-`t` a.s. convergence on the rational-mesh grid `q m j`
  let q (m j : ℕ) : ℝ := if j ≤ m + 1 then (j : ℝ) * T / ((m : ℝ) + 1) else T
  have hq_mem (m j : ℕ) : q m j ∈ Icc 0 T := by
    dsimp only [q]
    split_ifs with hj
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT).trans_eq (mul_comm _ _)
    · exact ⟨hT, le_rfl⟩
  let C_grid : ℝ :=
    discreteBdgConst 4 * (2 * M_cb ^ 2 + 2 * (ΛT ^ 2 + ΛT))
  have hgrid_pt (m j : ℕ) : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        Y_D n (q m j) ω) atTop (𝓝 0) := by
    refine tendsto_zero_ae_of_integral_pow_four_le (C := C_grid) (fun n ↦ ?_) fun n hn ↦ ?_
    · obtain ⟨hm1, hm2⟩ := measurable_fbProm_cdf_sum_at (cap n) (buf n) (hN0_m n) (hV0srv_m n)
        (hV0buf_m n) (hA_prm n).measurable (hV_m n) G T (q m j)
      exact (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hm1).div_const
        (n : ℝ)).sub (hm2.div_const (n : ℝ))
    · have hbd := fbPromMart_pow_four_le hlam_nn hlam_int hG hn (hN0_m n) (hN0_le n) (hV0srv_m n)
        (hV0buf_m n) (hV0buf_ind n) (hV0buf_law n) (hA_prm n) (hV_m n) (hV_ind n) (hV_law n)
        (hInit_V0buf n) (hInitA n) (hInitA_V n) (hq_mem m j)
      have heq_X : (fun ω ↦ |((fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
          Y_D n (q m j) ω)| ^ (4 : ℕ)) =
          fun ω ↦ |((fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) -
            (((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
                (A n ω) (fun i ↦ V n i ω) T).depLog.filter
                (fun e ↦ e.prom && fbCmp false e.time (q m j))).map
              (fun e ↦ (cdf G (q m j - e.time) : ℝ))).sum) / n| ^ (4 : ℕ) := by
        ext ω; dsimp only [Y_D]; rw [sub_div]
      rw [heq_X]
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hcb2 : ((cap n + buf n : ℕ) : ℝ) ^ 2 ≤ M_cb ^ 2 * (n : ℝ) ^ 2 := by
        calc ((cap n + buf n : ℕ) : ℝ) ^ 2 ≤ (M_cb * (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hcb_le n hn) 2
          _ = M_cb ^ 2 * (n : ℝ) ^ 2 := mul_pow _ _ _
      have hn_le_n2 : (n : ℝ) * ΛT ≤ (n : ℝ) ^ 2 * ΛT :=
        mul_le_mul_of_nonneg_right (by nlinarith) hΛT_nn
      have hnum : 2 * ((cap n + buf n : ℕ) : ℝ) ^ 2 +
          2 * ((n : ℝ) ^ 2 * ΛT ^ 2 + (n : ℝ) * ΛT) ≤
          (2 * M_cb ^ 2 + 2 * (ΛT ^ 2 + ΛT)) * (n : ℝ) ^ 2 := by
        nlinarith
      calc discreteBdgConst 4 *
              (2 * ((cap n + buf n : ℕ) : ℝ) ^ 2 +
                2 * ((n : ℝ) ^ 2 * ΛT ^ 2 + (n : ℝ) * ΛT)) / (n : ℝ) ^ 4
          ≤ discreteBdgConst 4 *
              ((2 * M_cb ^ 2 + 2 * (ΛT ^ 2 + ΛT)) * (n : ℝ) ^ 2) / (n : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum (discreteBdgConst_pos 4).le) (by positivity)
        _ = C_grid / (n : ℝ) ^ 2 := by
            dsimp only [C_grid]; field_simp
  have hgrid_all : ∀ᵐ ω ∂P, ∀ m j : ℕ, Tendsto
      (fun n ↦ (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (q m j) : ℝ) / n -
        Y_D n (q m j) ω) atTop (𝓝 0) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun j ↦ hgrid_pt m j
  -- Also a.s. boundedness of `A n (Ioc 0 T) / n` via Poisson SLLN (`E[(A_T^n/n - ΛT)^4] ≤ C/n^2`)
  have hAT_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT)
      atTop (𝓝 0) := by
    refine tendsto_zero_ae_of_integral_pow_four_le (C := 3 * ΛT ^ 2 + ΛT)
      (fun n ↦ (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        (Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp
          (hA_prm n).measurable))).div_const (n : ℝ)).sub_const ΛT)
      fun n hn ↦ ?_
    let r_n : ℝ≥0 := (Λ n (Ioc 0 T)).toNNReal
    have hr_eq : (r_n : ℝ) = (n : ℝ) * ΛT := by
      change (Λ n).real (Ioc 0 T) = (n : ℝ) * ΛT
      rw [measureReal_def, withDensity_apply _ measurableSet_Ioc]
      have hint : IntegrableOn (fun u ↦ (n : ℝ) * lam u) (Ioc 0 T) volume :=
        (hlam_int T hT).const_mul n
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun u ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
          fun u _ ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
        integral_const_mul]
    have hlaw_cast : HasLaw (fun ω ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ)) Po(ℝ, r_n) P := by
      have hlaw0 : HasLaw (fun ω ↦ ⌊(A n ω).real (Ioc 0 T)⌋₊) (poissonMeasure r_n) P := by
        convert (hA_prm n).hasLaw_natFloor measurableSet_Ioc (hΛ_fin n T hT) using 2 with ω
        rw [measureReal_def, floor_toReal_eq_floor_toNNReal]
      exact (hasLaw_map (P := poissonMeasure r_n)
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp hlaw0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfun_eq : (fun ω ↦ |(⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT| ^ (4 : ℕ)) =
        (fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4) ∘
          fun ω ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) := by
      ext ω
      dsimp only [Function.comp_apply]
      have h1 : (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT =
          ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) / n := by
        rw [hr_eq]; field_simp
      have h4 : |((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ (4 : ℕ) =
          ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 4 := by
        have hsq := sq_abs ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)
        calc |((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ (4 : ℕ)
            = (|((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ 2) ^ 2 := by ring
          _ = (((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 2) ^ 2 := by rw [hsq]
          _ = ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 4 := by ring
      rw [h1, abs_div, abs_of_pos hn_pos, div_pow, h4]
    have hpo_int : Integrable (fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4) Po(ℝ, r_n) := by
      have hk (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) Po(ℝ, r_n) := by
        have h_nat : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (poissonMeasure r_n) := by
          simpa [Real.rpow_natCast] using
            TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r_n
              (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_nat
      have hp4 : Integrable (fun x : ℝ ↦ (x - r_n) ^ 4) Po(ℝ, r_n) := by
        have hex : (fun x : ℝ ↦ (x - r_n) ^ 4) =
            fun x ↦ ((x ^ 4 - 4 * (r_n : ℝ) * x ^ 3) + 6 * (r_n : ℝ) ^ 2 * x ^ 2) -
              4 * (r_n : ℝ) ^ 3 * x ^ 1 + (r_n : ℝ) ^ 4 := by ext x; ring
        rw [hex]
        exact ((((hk 4).sub ((hk 3).const_mul _)).add ((hk 2).const_mul _)).sub
          ((hk 1).const_mul _)).add (integrable_const _)
      exact hp4.div_const _
    rw [hfun_eq]
    refine ⟨hlaw_cast.integrable_comp hpo_int, ?_⟩
    have hcomp := hlaw_cast.integral_comp (f := fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4)
      (((measurable_id.sub_const _).pow_const 4).div_const _).aestronglyMeasurable
    rw [hcomp, integral_div, integral_sub_mean_pow_four_poissonMeasure, hr_eq]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle_num : 3 * ((n : ℝ) * ΛT) ^ 2 + (n : ℝ) * ΛT ≤
        (3 * ΛT ^ 2 + ΛT) * (n : ℝ) ^ 2 := by
      have : (n : ℝ) * ΛT ≤ (n : ℝ) ^ 2 * ΛT :=
        mul_le_mul_of_nonneg_right (by nlinarith) hΛT_nn
      nlinarith
    calc (3 * ((n : ℝ) * ΛT) ^ 2 + (n : ℝ) * ΛT) / (n : ℝ) ^ 4
        ≤ ((3 * ΛT ^ 2 + ΛT) * (n : ℝ) ^ 2) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hle_num (by positivity)
      _ = (3 * ΛT ^ 2 + ΛT) / (n : ℝ) ^ 2 := by field_simp
  have hG_uc : UniformContinuous (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    uniformContinuous_cdf_of_nullSingleton G
  have hG_zero : (cdf G 0 : ℝ) = 0 := by rw [hG.cdf_eq_integral le_rfl]; simp
  have hXD_unif : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n - Y_D n t ω)
      (fun _ ↦ 0) atTop (Icc 0 T) := by
    filter_upwards [hA_ord_all, hV0srv_pos, hV0buf_pos_all, hV_pos_all, hgrid_all, hAT_ae] with
        ω hω_ord hω_V0s hω_V0b hω_V hω_grid hω_AT
    -- Pathwise uniform bound `C_ω` on `fbPromCount ... T / n` for all `n ≥ 1`
    obtain ⟨N_A, hN_A⟩ := (Metric.tendsto_atTop.mp hω_AT) 1 zero_lt_one
    let C_ω : ℝ := max (M_cb + ΛT + 1)
      (((Finset.range (N_A + 1)).image (fun k ↦
        (fbPromCount (cap k) (buf k) (N0 k ω) (fun r ↦ V0srv k r ω) (fun r ↦ V0buf k r ω)
          (A k ω) (fun i ↦ V k i ω) T : ℝ) / k)).max'
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))⟩)
    have hCω_nn : 0 ≤ C_ω := (by positivity : 0 ≤ M_cb + ΛT + 1).trans (le_max_left _ _)
    have hprom_T_bd (n : ℕ) :
        (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) T : ℝ) / n ≤ C_ω := by
      by_cases hn0 : n = 0
      · subst hn0; simp [hCω_nn]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        by_cases hge : N_A ≤ n
        · have hd := hN_A n hge
          rw [Real.dist_eq, sub_zero, abs_lt] at hd
          have hqv := (fbDepStep_quadVar_le_and_terminal (cap n) (buf n) G hT (N0 n ω)
            (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
            (fun i ↦ V n i ω))
          have hlen_le :
              (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) ≤
              (N0 n ω : ℝ) + ⌊(A n ω).real (Ioc 0 T)⌋₊ := by
            have hinv := fbRunSteps_inv (cap := cap n) (buf := buf n) (hN0_le n ω)
              (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T
              (fbFuel (N0 n ω) (A n ω) T)
            have hp_le_d : fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T ≤
                fbDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T := by
              rw [fbPromCount_eqU, fbDepCount_eqU]; exact List.countP_le_length
            have hd_le_a : fbDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T ≤
                N0 n ω + (fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).nextArr := by
              have h1 := hinv.init_bal
              have h2 := hinv.direct_bal
              have h3 := hinv.prom_bal
              have h4 := hinv.wait_bal
              have h5 := hinv.dep_bal
              have h6 := hinv.arr_bal
              rw [fbDepCount_eqU]
              change (fbRunSteps (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T
                (fbFuel (N0 n ω) (A n ω) T)).depLog.length ≤
                N0 n ω + (fbRunSteps (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T
                  (fbFuel (N0 n ω) (A n ω) T)).nextArr
              omega
            have hshift := restrict_Ioc_shift_jumpTimes (hω_ord n).1 (hω_ord n).2.2 le_rfl hT
            have hq0 : ⌊(A n ω).real (Ioc 0 0)⌋₊ = 0 := by simp
            simp only [hq0, zero_add] at hshift
            have hnext_le :
                (fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).nextArr ≤
                ⌊(A n ω).real (Ioc 0 T)⌋₊ := by
              change (fbRunSteps (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T
                (fbFuel (N0 n ω) (A n ω) T)).nextArr ≤ _
              induction fbFuel (N0 n ω) (A n ω) T with
              | zero => exact Nat.zero_le _
              | succ k ih =>
                rcases fbUsedSteps_step_cases (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T k with
                  ⟨hst, _, _⟩ | ⟨m, rest, _, _, hst, _, _⟩ | ⟨ta, hfi, hta, hc, hst, _, _⟩
                · rw [hst]; exact ih
                · set st := fbRunSteps (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) false T k
                  cases hw : st.waiting with
                  | nil => rw [hst, fbDoDeparture_nil_eqU _ _ _ _ _ _ hw]; exact ih
                  | cons c cs => rw [hst, fbDoDeparture_cons_eqU _ _ _ _ _ _ c cs hw]; exact ih
                · rw [hst, fbDoArrival_eqU]
                  have hpos : 0 < ta :=
                    hta ▸ ENNReal.toReal_pos (countingJumpTime_pos (hω_ord n).2.2 _).ne' hfi
                  have hle_T : ta ≤ T := by
                    rw [fbCmp_false_eqU, decide_eq_true_eq] at hc; exact hc
                  have hlt_a := ((hshift.2 _).mp ⟨hfi, hta ▸ hpos, hta ▸ hle_T⟩).2
                  split_ifs <;> dsimp only <;> omega
            exact_mod_cast hp_le_d.trans (hd_le_a.trans (Nat.add_le_add_left hnext_le _))
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
          have hN_le : (N0 n ω : ℝ) / n ≤ M_cb := by
            rw [div_le_iff₀ hn_pos]
            exact (by exact_mod_cast hN0_le n ω : (N0 n ω : ℝ) ≤ (cap n + buf n : ℕ)).trans
              (hcb_le n hn1)
          have hdiv : ((N0 n ω : ℝ) + ⌊(A n ω).real (Ioc 0 T)⌋₊) / n ≤ M_cb + ΛT + 1 := by
            rw [add_div]; linarith [hd.2]
          exact ((div_le_div_of_nonneg_right hlen_le hn_pos.le).trans hdiv).trans
            (le_max_left _ _)
        · have hmem : n ∈ Finset.range (N_A + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.le_max' _ _ (Finset.mem_image_of_mem
            (fun k ↦ (fbPromCount (cap k) (buf k) (N0 k ω) (fun r ↦ V0srv k r ω)
              (fun r ↦ V0buf k r ω) (A k ω) (fun i ↦ V k i ω) T : ℝ) / k) hmem)).trans
            (le_max_right _ _)
    have hD_mono (n : ℕ) : MonotoneOn
        (fun t ↦ (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n) (Icc 0 T) := by
      intro s hs t ht hst
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast (by
        have hpref := (fbStateAt_prefix (cap := cap n) (buf := buf n) (N0 := N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
          (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) hs.1 hst).1
        rw [fbPromDepCount_eqU, fbPromDepCount_eqU, hpref, List.filter_filter,
          List.countP_filter, List.countP_filter]
        exact List.countP_mono_left fun e _ ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact fun h ↦ ⟨h.1.trans hst, h.2.1⟩)
    have hY_mono (n : ℕ) : MonotoneOn (fun t ↦ Y_D n t ω) (Icc 0 T) := by
      intro s hs t ht hst
      exact div_le_div_of_nonneg_right
        ((fbProm_cdf_sum_monotone_and_oscillation (cap := cap n) (buf := buf n) (N0 := N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
          (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) G (T := T)).1 hs ht hst)
        (Nat.cast_nonneg n)
    have h0_eq (n : ℕ) :
        (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) 0 : ℝ) / n = Y_D n 0 ω := by
      have hz0 := fbStateAt_zero (cap := cap n) (buf := buf n) (N0 := N0 n ω)
        (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_V0s n) (hω_ord n).2.2 (fun i ↦ V n i ω)
      have hpref0 := (fbStateAt_prefix (cap := cap n) (buf := buf n) (N0 := N0 n ω)
        (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
        (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) le_rfl hT).1
      have hdl_nil : ((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
          (fun e ↦ fbCmp false e.time 0)) = [] := by
        rw [← hpref0, hz0, fbInitState_depLog_eqU]
      have hfl_nil : ((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
          (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
          (fun e ↦ e.prom && fbCmp false e.time 0)) = [] := by
        have h1 : ((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
            (fun e ↦ e.prom && fbCmp false e.time 0)) =
          (((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
            (fun e ↦ fbCmp false e.time 0)).filter (·.prom)) := by
          rw [List.filter_filter]
        rw [h1, hdl_nil]; rfl
      dsimp only [Y_D]
      rw [fbPromDepCount_eqU, hz0, fbInitState_depLog_eqU, hfl_nil]
      simp
    refine tendstoUniformlyOn_of_monotoneOn_grid hT hD_mono hY_mono h0_eq fun ε hε ↦ ?_
    obtain ⟨δG, hδG, hucG⟩ := Metric.uniformContinuous_iff.mp hG_uc
      (ε / (2 * (C_ω + 1))) (by positivity)
    obtain ⟨m, hm_lt⟩ := exists_nat_gt (T / δG)
    have hstep_lt : T / ((m : ℝ) + 1) < δG := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : T < (m : ℝ) * δG := (div_lt_iff₀ hδG).mp hm_lt
      nlinarith
    let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
    refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr,
      by simp [s], by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
      fun j hj n ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hn0 : n = 0
      · subst hn0; dsimp only [Y_D]; simp [hε.le]
      · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hj_mem := Finset.mem_Icc.mp hj
        have hsn_mem : s (j - 1) ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - 1 ≤ m + 1))
            hT).trans_eq (mul_comm _ _)⟩
        have hsj_mem : s j ∈ Icc 0 T := ⟨by dsimp only [s]; positivity, by
          dsimp only [s]; rw [div_le_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hT).trans_eq
            (mul_comm _ _)⟩
        have hle : s (j - 1) ≤ s j := by dsimp only [s]; gcongr; exact_mod_cast Nat.sub_le j 1
        have hosc := (fbProm_cdf_sum_monotone_and_oscillation (cap := cap n) (buf := buf n)
          (N0 := N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
          (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) G (T := T)).2 hsn_mem hsj_mem hle
        have hmesh : s j - s (j - 1) = T / ((m : ℝ) + 1) := by
          dsimp only [s]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
        have hcdf_step : (cdf G (s j - s (j - 1)) : ℝ) ≤ ε / (2 * (C_ω + 1)) := by
          have hd := hucG (a := s j - s (j - 1)) (b := 0) (by
            rw [Real.dist_eq, sub_zero, hmesh, abs_of_nonneg (by positivity)]
            exact hstep_lt)
          rw [Real.dist_eq, hG_zero, sub_zero, abs_of_nonneg (cdf_nonneg G _)] at hd
          exact hd.le
        have hsum_step :
            (((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
                (fun e ↦ e.prom && fbCmp false e.time (s (j - 1)))).map
              (fun e ↦ (cdf G (s j - e.time) : ℝ) - (cdf G (s (j - 1) - e.time) : ℝ))).sum ≤
            (ε / (2 * (C_ω + 1))) *
              (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s (j - 1)) : ℝ) := by
          have hp_s := (fbStateAt_prefix (cap := cap n) (buf := buf n) (N0 := N0 n ω)
            (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
            (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) hsn_mem.1 hsn_mem.2).1
          have hlen_eq :
              (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s (j - 1)) : ℝ) =
              (((fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
                  (fun e ↦ e.prom && fbCmp false e.time (s (j - 1)))).length : ℝ) := by
            rw [fbPromCount_eqU, hp_s, List.countP_eq_length_filter, List.filter_filter]
          rw [hlen_eq]
          set lf := (fbStateAt (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
            (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T).depLog.filter
            (fun e ↦ e.prom && fbCmp false e.time (s (j - 1)))
          clear hlen_eq
          induction lf with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              mul_add, mul_one]
            have hterm : (cdf G (s j - e.time) : ℝ) - (cdf G (s (j - 1) - e.time) : ℝ) ≤
                ε / (2 * (C_ω + 1)) := by
              have hd := hucG (a := s j - e.time) (b := s (j - 1) - e.time) (by
                rw [Real.dist_eq, show (s j - e.time) - (s (j - 1) - e.time) = s j - s (j - 1)
                    by ring, hmesh, abs_of_nonneg (by positivity)]
                exact hstep_lt)
              rw [Real.dist_eq] at hd
              exact (le_abs_self _).trans hd.le
            exact (add_le_add hterm ih).trans_eq (by ring)
        have hmono_p := (fbStateAt_monotone (cap := cap n) (buf := buf n) (N0 := N0 n ω)
          (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
          (fun i ↦ V n i ω) (hω_V0b n) (hω_V n)).2.1
        have hp_diff_nn : 0 ≤
            (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s j) : ℝ) -
            (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s (j - 1)) : ℝ) :=
          sub_nonneg.mpr (hmono_p hsn_mem.1 hsj_mem.1 hle)
        have hp_le_T :
            (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s j) : ℝ) ≤
            (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
              (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) :=
          hmono_p hsj_mem.1 hT hsj_mem.2
        have hcomb : Y_D n (s j) ω - Y_D n (s (j - 1)) ω ≤
            (ε / (2 * (C_ω + 1))) *
              ((fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) / n) := by
          dsimp only [Y_D]
          rw [← sub_div, div_le_iff₀ hn_pos]
          have h1 := mul_le_mul_of_nonneg_right hcdf_step hp_diff_nn
          have h2 : (ε / (2 * (C_ω + 1))) *
              (((fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s j) : ℝ) -
                (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s (j - 1)) : ℝ)) +
                (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) (s (j - 1)) : ℝ)) ≤
              (ε / (2 * (C_ω + 1))) *
                (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) := by
            ring_nf
            exact mul_le_mul_of_nonneg_left hp_le_T (by positivity)
          have h3 : (ε / (2 * (C_ω + 1))) *
              ((fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) / n) * n =
              (ε / (2 * (C_ω + 1))) *
                (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
                  (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) T : ℝ) := by
            field_simp
          rw [h3]
          linarith [hosc, h1, hsum_step]
        have hfin_le : (ε / (2 * (C_ω + 1))) * C_ω ≤ ε := by
          have hle1 : C_ω / (C_ω + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc (ε / (2 * (C_ω + 1))) * C_ω = (ε / 2) * (C_ω / (C_ω + 1)) := by field_simp
            _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ ≤ ε := by linarith
        exact hcomb.trans ((mul_le_mul_of_nonneg_left (hprom_T_bd n) (by positivity)).trans hfin_le)
    · have hsq : s j = q m j := by simp [s, q, hj]
      simpa only [hsq, Real.norm_eq_abs, abs_zero] using (hω_grid m j).abs
  refine ⟨hXD_unif, hXD_unif.mono fun ω hω ↦ ?_⟩
  have hneg := hω.neg.congr_right fun _ _ ↦ neg_zero
  refine hneg.congr (Eventually.of_forall fun n t _ ↦ ?_)
  dsimp only [Pi.neg_apply, Y_SD]
  have hadd := fbPromActive_add_dep (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
    (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t
  have hdiv : (fbPromActiveCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
      (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) t : ℝ) / n =
      (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
        (A n ω) (fun i ↦ V n i ω) t : ℝ) / n -
      (fbPromDepCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
        (A n ω) (fun i ↦ V n i ω) t : ℝ) / n := by
    rw [← hadd, add_div, add_sub_cancel_right]
  rw [hdiv]
  ring

end PromotionUniformConvergence

end Papers.arxiv_2511_07650
