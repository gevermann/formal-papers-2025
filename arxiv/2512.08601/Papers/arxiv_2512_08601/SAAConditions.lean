module

public import PaperLib.Probability.Concentration.BoundedMomentsMGF
public import PaperLib.Probability.LargeDeviations.Cramer
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2512_08601.BiasVarianceAndFVI
public import Papers.arxiv_2512_08601.ProjectedValueIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# SAA Regularity Conditions, Angle Inequality, and Uniform FVI Constants

Formalization of Section 4.7 (`L1213–1273`, `L1316–1344`) and Appendix A.2 (`L1948–2034`,
`L2110–2124`) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Statewise Lipschitz approximation schemes `IsStateLipschitz` (`eq:L`, `L1217–1224`) and FVI SAA
  losses `fviLossSample`, `fviLossExp`, `fviLossEmp`, optimal set `fviOptSet`, and `ε`-optimal
  compact set `fviEpsOptSet` (`L1229–1265`).
- Lemma `lem:Shapiro_cond` (`L1247–1256`, `L1948–2004`): finiteness and integrability of
  `fviLossSample`, centered-difference sub-Gaussian MGF bound (`HasSubgaussianMGF`) with
  `ω_t = 2 ω̃_t`, statewise loss Lipschitz constant `κ_t` with finite exponential MGF, and
  non-asymptotic Cramér large-deviation tail bounds (plus the zero-probability regime `β_t = ∞`
  above `κ_t^*`).
- Lemma `lem:projection_angle` (`L1268–1271`, `L2007–2034`): Pythagorean `σ`-norm lower bound
  `‖V_θ - V_{θ_t^*}‖_σ^2 ≤ f_t(θ) - f_t^*` for convex `V_Θ`.
- Repaired Lemma `lem:Vtheta_state_bound` (`L1326–1329`, `L2110–2124`, using the corrected
  `1 / (1 - γ)` factor in place of `γ / (1 - γ)`) and iteration-independent uniform constants
  `zetaKappa`, `kappaUniform`, `kappaUniformStar`, `omegaUniform` (`rem:fvi_consts`, `L1316–1343`).

## Formalization Notes

- In `lem:Vtheta_state_bound` (`L1328`, `L2121`), `ArXivMain.tex` writes `γ / (1 - γ)` for the
  factor on `‖V* - Π^σ_Θ V*‖_{τ, ∞}` when bounding `‖Ṽ* - V*‖_{τ, ∞}`; the triangle inequality
  gives `γ / (1 - γ) + 1 = 1 / (1 - γ)`, which is formalized in `lem_Vtheta_state_bound` and
  `fviStateBoundConst`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### Private Helpers -/

private lemma tauFn_eq {S : Type*} {d : ℕ} (layer : S → Fin (d + 2))
    (τ_seq : Fin (d + 2) → ℝ) (s : S) : tauFn layer τ_seq s = τ_seq (layer s) := rfl

private lemma measurable_of_finite {S α : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace α] (f : S → α) : Measurable f :=
  fun A _ ↦ (Set.toFinite (f ⁻¹' A)).measurableSet

private lemma measurableSet_of_finite_pi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {n : ℕ} (A : Set (Fin n → S)) : MeasurableSet A := by
  have hsing : ∀ x : Fin n → S, MeasurableSet ({x} : Set (Fin n → S)) := fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)
  rw [show A = ⋃ x ∈ (Set.toFinite A).toFinset, ({x} : Set (Fin n → S)) by ext x; simp]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ hsing x

private def restrictFin {S : Type*} (n : ℕ) (ω : ℕ → S) (i : Fin n) : S := ω i.1

private lemma measurable_restrictFin {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (restrictFin n : (ℕ → S) → Fin n → S) :=
  measurable_pi_iff.mpr fun (i : Fin n) ↦ measurable_pi_apply i.1

private lemma map_restrictFin_infinitePi {S : Type*} [MeasurableSpace S] (σ : PMF S) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)).map (restrictFin n) =
      Measure.pi (fun _ : Fin n ↦ σ.toMeasure) := by
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply (measurable_restrictFin n) (MeasurableSet.univ_pi ht)]
  let u : ℕ → Set S := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else Set.univ
  have hpre : (restrictFin n : (ℕ → S) → Fin n → S) ⁻¹' Set.univ.pi t =
      (Finset.range n : Set ℕ).pi u := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range, restrictFin]
    exact ⟨fun h k hk ↦ by simp only [u, dite_eq_left hk]; exact h ⟨k, hk⟩,
      fun h i ↦ by simpa only [u, dite_eq_left i.2] using h i.1 i.2⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
      have hk' : k < n := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      simpa only [u, dite_eq_left hk'] using ht ⟨k, hk'⟩]
  exact Finset.prod_bij (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
    fun k hk ↦ by simp only [u, dite_eq_left (Finset.mem_range.mp hk)]

private lemma ereal_exp_neg_mul_top {n : ℕ} (hn : 1 ≤ n) :
    EReal.exp (-(((n : ℝ) : EReal) * ((⊤ : ℝ≥0∞) : EReal))) = 0 := by
  rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (Nat.cast_pos.mpr hn)]
  simp [EReal.exp_bot]

private lemma ereal_exp_neg_mul_eq_ofReal {n : ℕ} (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    EReal.exp (-(((n : ℝ) : EReal) * (r : EReal))) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) * r.toReal))) := by
  lift r to ℝ≥0 using hr with r0
  have heq : -(((n : ℝ) : EReal) * ((r0 : ℝ≥0∞) : EReal)) =
      (((-((n : ℝ) * (r0 : ℝ))) : ℝ) : EReal) := by norm_cast
  rw [heq, EReal.exp_coe, ENNReal.coe_toReal]

private lemma nnreal_half_norm_sub_neg_sq {ω : ℝ} (hω : 0 ≤ ω) :
    (‖ω - -ω‖₊ / 2) ^ 2 = Real.toNNReal ω ^ 2 := by
  apply NNReal.coe_injective
  push_cast [Real.coe_toNNReal ω hω, NNReal.coe_div]
  rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]
  ring

/-- Positivity of `cramerRatePos κ σ.toMeasure κ_hat` for any finite-state random variable
whenever `E_σ[κ] < κ_hat`. -/
theorem cramerRatePos_pos_of_integral_lt {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (σ : PMF S) (κ : S → ℝ) {κ_hat : ℝ}
    (hκ_gt : ∫ s, κ s ∂σ.toMeasure < κ_hat) :
    0 < cramerRatePos κ σ.toMeasure κ_hat := by
  have huniv : integrableExpSet κ σ.toMeasure = Set.univ := by
    ext ζ; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Integrable.of_finite
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet κ σ.toMeasure) := by
    rw [huniv, interior_univ]; trivial
  have hpos := cramerRate_pos_of_ne_integral h0_int (ne_of_gt hκ_gt)
  rwa [cramerRate_eq_cramerRatePos_of_ge Integrable.of_finite hκ_gt.le] at hpos

private lemma prob_empiricalMean_ge_le_ereal_infinitePi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (σ : PMF S) (κ : S → ℝ) {n : ℕ} (hn : 1 ≤ n) (κ_hat : ℝ) :
    Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
        {ω : ℕ → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, κ (ω i)} ≤
      EReal.exp (-(((n : ℝ) : EReal) * (cramerRatePos κ σ.toMeasure κ_hat : EReal))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
  let X : ℕ → (ℕ → S) → ℝ := fun k ω ↦ κ (ω k)
  have hκ_meas : Measurable κ := measurable_of_finite κ
  have hcomp : ∀ k : ℕ, X k = κ ∘ (fun ω : ℕ → S ↦ ω k) := fun _ ↦ rfl
  have hmap : ∀ k : ℕ, P.map (X k) = σ.toMeasure.map κ := fun k ↦ by
    rw [hcomp k, ← Measure.map_map hκ_meas (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hident0 : IdentDistrib (X 0) κ P σ.toMeasure :=
    ⟨(hκ_meas.comp (measurable_pi_apply 0)).aemeasurable, hκ_meas.aemeasurable, hmap 0⟩
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hκ_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hκ_meas.comp (measurable_pi_apply 0)).aemeasurable, (hmap k).trans (hmap 0).symm⟩
  have hbd := prob_empiricalMean_ge_le_exp_cramerRatePos
    (iIndepFun_infinitePi fun _ ↦ hκ_meas) hident m κ_hat
  rw [hident0.cramerRatePos_eq] at hbd
  simpa only [X, Nat.cast_add, Nat.cast_one] using hbd

/-- Cramér upper tail bound on `Measure.pi (fun _ : Fin n ↦ σ.toMeasure)` for the empirical mean
of `κ : S → ℝ` over a finite state space `S`. -/
theorem prob_empiricalMean_ge_le_ereal_pi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (σ : PMF S) (κ : S → ℝ) {n : ℕ} (hn : 1 ≤ n) (κ_hat : ℝ) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, κ (samples i)} ≤
      EReal.exp (-(((n : ℝ) : EReal) * (cramerRatePos κ σ.toMeasure κ_hat : EReal))) := by
  let A : Set (Fin n → S) :=
    {samples : Fin n → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, κ (samples i)}
  have hpre : (restrictFin n : (ℕ → S) → Fin n → S) ⁻¹' A =
      {ω : ℕ → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, κ (ω i)} := by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, restrictFin]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ κ (ω k)) n]
  rw [← map_restrictFin_infinitePi σ n,
    Measure.map_apply (measurable_restrictFin n) (measurableSet_of_finite_pi A), hpre]
  exact prob_empiricalMean_ge_le_ereal_infinitePi σ κ hn κ_hat

/-- When `κ s ≤ κ_sup < κ_hat` pointwise on a finite space `S`, `cramerRatePos κ σ.toMeasure κ_hat`
is infinite (`⊤`). -/
theorem cramerRatePos_eq_top_of_forall_le {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (σ : PMF S) (κ : S → ℝ) {κ_sup κ_hat : ℝ}
    (hle : ∀ s : S, κ s ≤ κ_sup) (hgt : κ_sup < κ_hat) :
    cramerRatePos κ σ.toMeasure κ_hat = ⊤ := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  lift b to ℝ≥0 using hb.ne_top
  have hδ : 0 < κ_hat - κ_sup := sub_pos.mpr hgt
  let t : ℝ := ((b : ℝ) + 1) / (κ_hat - κ_sup)
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hδ.le
  have ht_mem : t ∈ integrableExpSet κ σ.toMeasure := by
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    exact Integrable.of_finite
  have hmgf : mgf κ σ.toMeasure t ≤ Real.exp (t * κ_sup) := by
    rw [mgf, PMF.integral_eq_sum]; simp only [smul_eq_mul]
    calc
      ∑ s : S, (σ s).toReal * Real.exp (t * κ s)
          ≤ ∑ s : S, (σ s).toReal * Real.exp (t * κ_sup) := Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle s) ht0)) ENNReal.toReal_nonneg
      _ = Real.exp (t * κ_sup) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hcgf : cgf κ σ.toMeasure t ≤ t * κ_sup := by
    rw [cgf]; exact (Real.log_le_log (mgf_pos ht_mem) hmgf).trans_eq (Real.log_exp _)
  have hval : (b : ℝ) + 1 ≤ t * κ_hat - cgf κ σ.toMeasure t := by
    linarith [div_mul_cancel₀ ((b : ℝ) + 1) hδ.ne']
  have hpos_val : 0 < t * κ_hat - cgf κ σ.toMeasure t := by linarith [NNReal.coe_nonneg b]
  have hlt : (b : ℝ≥0∞) < ENNReal.ofReal (t * κ_hat - cgf κ σ.toMeasure t) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_val).mpr (by linarith [NNReal.coe_nonneg b])
  exact hlt.trans_le (le_cramerRatePos_of_mem ht_mem ht0 κ_hat)

/-! ### 1. Lipschitz Approximation Schemes and SAA Losses (§4.7, `L1216–1265`) -/

section LipschitzAndLosses

/-- Statewise Lipschitz continuity of `scheme.val` on `scheme.paramSet` (`eq:L`, `L1217–1224`):
`0 ≤ L s`, `L s_∞ = 0`, and `|V_θ(s) - V_{θ'}(s)| ≤ L(s) dist(θ, θ')` for `θ, θ' ∈ Θ`. -/
structure IsStateLipschitz {S P : Type*} [DecidableEq S] [PseudoMetricSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) : Prop where
  /-- Nonnegativity of each statewise Lipschitz constant `L s`. -/
  nonneg : ∀ s : S, 0 ≤ L s
  /-- Vanishing at the absorbing state `L s_∞ = 0` (`L1224`). -/
  at_infty : L s_infty = 0
  /-- Statewise Lipschitz bound over `scheme.paramSet`. -/
  lip : ∀ s : S, ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
    |scheme.val θ s - scheme.val θ' s| ≤ L s * dist θ θ'

section BasicLoss

variable {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}

/-- Sample loss function `f_t(θ, s) = (BV_{\tilde{θ}_t}(s) - V_θ(s))^2` (`eq:sample_fn`,
`L1234`), written for an arbitrary Bellman target `Vtarget : S → ℝ`. -/
def fviLossSample (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) (θ : P)
    (s : S) : ℝ :=
  (Vtarget s - scheme.val θ s) ^ 2

theorem fviLossSample_def (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) (θ : P)
    (s : S) : fviLossSample scheme Vtarget θ s = (Vtarget s - scheme.val θ s) ^ 2 := rfl

@[simp, grind =]
theorem fviLossSample_apply (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) (θ : P)
    (s : S) : fviLossSample scheme Vtarget θ s = (Vtarget s - scheme.val θ s) ^ 2 := rfl

theorem fviLossSample_nonneg (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) (θ : P)
    (s : S) : 0 ≤ fviLossSample scheme Vtarget θ s := sq_nonneg _

theorem continuous_fviLossSample (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ)
    (s : S) : Continuous (fun θ : P ↦ fviLossSample scheme Vtarget θ s) := by
  rw [show (fun θ : P ↦ fviLossSample scheme Vtarget θ s) =
      fun θ : P ↦ (Vtarget s - scheme.val θ s) ^ 2 from
    funext fun θ ↦ fviLossSample_apply scheme Vtarget θ s]
  exact (continuous_const.sub ((continuous_apply s).comp scheme.continuous_val)).pow 2

/-- Bridge between `fviLossSample` and `BiasVarianceAndFVI.fviSampleLoss` under deterministic
transitions `detTrans step` and discount `δ = 1`. -/
theorem fviLossSample_eq_fviSampleLoss_of_det {A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (scheme : ApproxScheme S s_infty P K) (step : S → A → S) (r : S → A → ℝ)
    (Vtilde : S → ℝ) (θ : P) (s : S) :
    fviLossSample scheme (discBellman (detTrans step) r 1 Vtilde) θ s =
      fviSampleLoss r 1 Vtilde (scheme.val θ) s (step s) := by
  rw [fviLossSample_apply, fviSampleLoss_apply,
    discBellman_eq_fviTarget_of_det (detTrans_eq_pure step)]

/-- Empirical sample-average loss `f_{t, n}(θ) = (1/n) ∑_{i=1}^n f_t(θ, s_i)`
(`eq:loss_sample_average`, `L1243`). -/
noncomputable def fviLossEmp (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) (θ : P) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θ (samples i)

theorem fviLossEmp_def (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) (θ : P) :
    fviLossEmp scheme Vtarget samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θ (samples i) := rfl

@[simp, grind =]
theorem fviLossEmp_apply (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) (θ : P) :
    fviLossEmp scheme Vtarget samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θ (samples i) := rfl

theorem fviLossEmp_nonneg (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) (θ : P) : 0 ≤ fviLossEmp scheme Vtarget samples θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ fviLossSample_nonneg scheme Vtarget θ (samples i))

theorem continuous_fviLossEmp (scheme : ApproxScheme S s_infty P K) (Vtarget : S → ℝ) {n : ℕ}
    (samples : Fin n → S) : Continuous (fviLossEmp scheme Vtarget samples) := by
  rw [show fviLossEmp scheme Vtarget samples =
      fun θ : P ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θ (samples i) from
    funext fun θ ↦ fviLossEmp_apply scheme Vtarget samples θ]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_fviLossSample scheme Vtarget (samples i))

/-- Bridge between `fviLossEmp` and `BiasVarianceAndFVI.fviEmpiricalLoss` under deterministic
transitions `detTrans step`. -/
theorem fviLossEmp_eq_fviEmpiricalLoss_of_det {A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (scheme : ApproxScheme S s_infty P K) (step : S → A → S) (r : S → A → ℝ) (Vtilde : S → ℝ)
    {n : ℕ} (samples : Fin n → S) (θ : P) :
    fviLossEmp scheme (discBellman (detTrans step) r 1 Vtilde) samples θ =
      fviEmpiricalLoss step r 1 Vtilde (scheme.val θ) samples := by
  rw [fviEmpiricalLoss_eq_discBellman, fviLossEmp_apply]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [fviLossSample_apply])

end BasicLoss

section ExpectedLoss

variable {S P : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}

/-- Expected FVI objective `f_t(θ) = E_σ[f_t(θ, s)]` (`eq:dg_loss_fn`, `L1229`). -/
noncomputable def fviLossExp (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ : P) : ℝ :=
  ∑ s : S, (σ s).toReal * fviLossSample scheme Vtarget θ s

theorem fviLossExp_def (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ)
    (θ : P) :
    fviLossExp scheme σ Vtarget θ = ∑ s : S, (σ s).toReal * fviLossSample scheme Vtarget θ s := rfl

theorem fviLossExp_nonneg (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ)
    (θ : P) : 0 ≤ fviLossExp scheme σ Vtarget θ :=
  Finset.sum_nonneg fun s _ ↦
    mul_nonneg ENNReal.toReal_nonneg (fviLossSample_nonneg scheme Vtarget θ s)

/-- Exact identity `f_t(θ) = ‖Vtarget - V_θ‖_σ^2` (`eq:dg_loss_fn`, `L1229`). -/
theorem fviLossExp_eq_sigmaNorm_sq (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ : P) :
    fviLossExp scheme σ Vtarget θ =
      sigmaNorm (fun s ↦ (σ s).toReal) (Vtarget - scheme.val θ) ^ 2 := by
  rw [fviLossExp_def, sigmaNorm_sq (fun _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [fviLossSample_apply, Pi.sub_apply]

/-- Measure-theoretic integral identity `f_t(θ) = ∫ s, f_t(θ, s) ∂σ.toMeasure` (`L1229`). -/
theorem fviLossExp_eq_integral [MeasurableSpace S] [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) (θ : P) :
    fviLossExp scheme σ Vtarget θ = ∫ s, fviLossSample scheme Vtarget θ s ∂σ.toMeasure := by
  rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, fviLossExp_def]

theorem continuous_fviLossExp (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : Continuous (fviLossExp scheme σ Vtarget) := by
  rw [show fviLossExp scheme σ Vtarget =
      fun θ : P ↦ ∑ s : S, (σ s).toReal * fviLossSample scheme Vtarget θ s from
    funext fun θ ↦ fviLossExp_def scheme σ Vtarget θ]
  exact continuous_finsetSum Finset.univ fun s _ ↦
    continuous_const.mul (continuous_fviLossSample scheme Vtarget s)

/-- Unbiasedness of the empirical loss `E_{σ^n}[f_{t, n}(θ)] = f_t(θ)` for `n ≥ 1`. -/
theorem integral_fviLossEmp [MeasurableSpace S] [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (θ : P) :
    ∫ samples : Fin n → S, fviLossEmp scheme Vtarget samples θ
        ∂Measure.pi (fun _ : Fin n ↦ σ.toMeasure) = fviLossExp scheme σ Vtarget θ := by
  let μn : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
  rw [show (fun samples : Fin n → S ↦ fviLossEmp scheme Vtarget samples θ) =
      fun samples : Fin n → S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θ (samples i)
    from funext fun samples ↦ fviLossEmp_apply scheme Vtarget samples θ,
    integral_const_mul, integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  have hcoord : ∀ i : Fin n,
      ∫ samples : Fin n → S, fviLossSample scheme Vtarget θ (samples i) ∂μn =
        fviLossExp scheme σ Vtarget θ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ σ.toMeasure) i
    change ∫ samples : Fin n → S,
        (fun s ↦ fviLossSample scheme Vtarget θ s) (Function.eval i samples) ∂μn = _
    rw [← (integral_map hmp.measurable.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable), hmp.map_eq, ← fviLossExp_eq_integral]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn0, one_mul]

/-- Optimal expected loss value `f_t^* = inf_{θ ∈ Θ} f_t(θ)` (`L1259`). -/
noncomputable def fviOptVal (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : ℝ :=
  sInf (fviLossExp scheme σ Vtarget '' scheme.paramSet)

/-- Optimal parameter set `Θ_t^* = argmin_{θ ∈ Θ} f_t(θ)` (`L1259`). -/
def fviOptSet (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) : Set P :=
  {θ ∈ scheme.paramSet | IsMinOn (fviLossExp scheme σ Vtarget) scheme.paramSet θ}

theorem mem_fviOptSet_iff (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ)
    (θ : P) :
    θ ∈ fviOptSet scheme σ Vtarget ↔
      θ ∈ scheme.paramSet ∧ IsMinOn (fviLossExp scheme σ Vtarget) scheme.paramSet θ := Iff.rfl

theorem fviOptSet_nonempty (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) :
    (fviOptSet scheme σ Vtarget).Nonempty := by
  obtain ⟨θStar, hmem, hmin⟩ := scheme.isCompact_paramSet.exists_isMinOn scheme.paramSet_nonempty
    (continuous_fviLossExp scheme σ Vtarget).continuousOn
  exact ⟨θStar, hmem, hmin⟩

theorem fviLossExp_eq_fviOptVal_of_mem_fviOptSet (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) {θStar : P} (hθStar : θStar ∈ fviOptSet scheme σ Vtarget) :
    fviLossExp scheme σ Vtarget θStar = fviOptVal scheme σ Vtarget := by
  rw [fviOptVal]
  refine le_antisymm ?_ (csInf_le (scheme.isCompact_paramSet.image
    (continuous_fviLossExp scheme σ Vtarget)).bddBelow ⟨θStar, hθStar.1, rfl⟩)
  exact le_csInf (scheme.paramSet_nonempty.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hθStar.2 hθ)

theorem fviOptVal_le_fviLossExp (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) {θ : P} (hθ : θ ∈ scheme.paramSet) :
    fviOptVal scheme σ Vtarget ≤ fviLossExp scheme σ Vtarget θ :=
  csInf_le (scheme.isCompact_paramSet.image (continuous_fviLossExp scheme σ Vtarget)).bddBelow
    ⟨θ, hθ, rfl⟩

theorem fviOptVal_nonneg (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) :
    0 ≤ fviOptVal scheme σ Vtarget := by
  obtain ⟨θStar, hθStar⟩ := fviOptSet_nonempty scheme σ Vtarget
  rw [← fviLossExp_eq_fviOptVal_of_mem_fviOptSet scheme σ Vtarget hθStar]
  exact fviLossExp_nonneg scheme σ Vtarget θStar

/-- `ε`-optimal solution set `Θ_{t, ε}^* = {θ ∈ Θ | f_t(θ) ≤ f_t^* + ε}` (`L1264`). -/
def fviEpsOptSet (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ)
    (ε : ℝ) : Set P :=
  {θ ∈ scheme.paramSet | fviLossExp scheme σ Vtarget θ ≤ fviOptVal scheme σ Vtarget + ε}

theorem mem_fviEpsOptSet_iff (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ)
    (ε : ℝ) (θ : P) :
    θ ∈ fviEpsOptSet scheme σ Vtarget ε ↔
      θ ∈ scheme.paramSet ∧ fviLossExp scheme σ Vtarget θ ≤ fviOptVal scheme σ Vtarget + ε :=
  Iff.rfl

/-- Compactness of `Θ_{t, ε}^*` (`L1262–1265`). -/
theorem isCompact_fviEpsOptSet (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (ε : ℝ) : IsCompact (fviEpsOptSet scheme σ Vtarget ε) :=
  scheme.isCompact_paramSet.inter_right
    (isClosed_le (continuous_fviLossExp scheme σ Vtarget) continuous_const)

end ExpectedLoss

end LipschitzAndLosses

/-! ### 2. Lemma `lem:Shapiro_cond` (`L1247–1256`, App. A.2 `L1948–2004`) -/

section ShapiroConditions

private lemma abs_fviLossSample_sub_le_of_bound {S P : Type*} [DecidableEq S]
    [PseudoMetricSpace P] {s_infty : S} {K : ℕ} {scheme : ApproxScheme S s_infty P K}
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) (Vtarget : S → ℝ) {M : ℝ} {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) (s : S)
    (h1 : |scheme.val θ s - Vtarget s| ≤ M) (h2 : |scheme.val θ' s - Vtarget s| ≤ M) :
    |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
      2 * M * L s * dist θ θ' := by
  have hfac : fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s =
      ((scheme.val θ s - Vtarget s) + (scheme.val θ' s - Vtarget s)) *
        (scheme.val θ s - scheme.val θ' s) := by
    rw [fviLossSample_apply, fviLossSample_apply]; ring
  rw [hfac, abs_mul]
  calc
    |(scheme.val θ s - Vtarget s) + (scheme.val θ' s - Vtarget s)| *
        |scheme.val θ s - scheme.val θ' s|
        ≤ (|scheme.val θ s - Vtarget s| + |scheme.val θ' s - Vtarget s|) * (L s * dist θ θ') :=
          mul_le_mul (abs_add_le _ _) (hL.lip s θ hθ θ' hθ') (abs_nonneg _)
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (2 * M) * (L s * dist θ θ') :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hL.nonneg s) dist_nonneg)
    _ = 2 * M * L s * dist θ θ' := by ring

/-- Pointwise sample-loss difference bound `B : S → ℝ` lifts to the expected FVI loss difference
`|f_t(θ) - f_t(θ')| ≤ ∑ s, σ(s) B(s)`. -/
theorem abs_fviLossExp_sub_le_of_sample_le {S P : Type*} [Fintype S] [DecidableEq S]
    [TopologicalSpace P] {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ θ' : P) (B : S → ℝ)
    (hB : ∀ s : S, |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤ B s) :
    |fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θ'| ≤
      ∑ s : S, (σ s).toReal * B s := by
  rw [fviLossExp_def, fviLossExp_def, ← Finset.sum_sub_distrib]
  calc
    |∑ s : S, ((σ s).toReal * fviLossSample scheme Vtarget θ s -
        (σ s).toReal * fviLossSample scheme Vtarget θ' s)|
        ≤ ∑ s : S, |(σ s).toReal * fviLossSample scheme Vtarget θ s -
            (σ s).toReal * fviLossSample scheme Vtarget θ' s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, (σ s).toReal *
          |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s : S, (σ s).toReal * B s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hB s) ENNReal.toReal_nonneg

section ShapiroFinite

variable {S P : Type*} [Finite S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [TopologicalSpace P] {s_infty : S} {K : ℕ}

/-- **Lemma `lem:Shapiro_cond`(i) (`L1251`, `L1980`)**: `f_t(θ, ·)` is `σ`-integrable on `S`. -/
theorem integrable_fviLossSample (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ : P) : Integrable (fviLossSample scheme Vtarget θ) σ.toMeasure :=
  Integrable.of_finite

/-- Extended-real Lebesgue integral finiteness for `fviLossSample` (`lem:Shapiro_cond`(i)). -/
theorem lintegral_fviLossSample_lt_top (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ : P) :
    ∫⁻ s, ENNReal.ofReal (fviLossSample scheme Vtarget θ s) ∂σ.toMeasure < ⊤ := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fviLossSample scheme σ Vtarget θ)
    (ae_of_all _ fun s ↦ fviLossSample_nonneg scheme Vtarget θ s)]
  exact ENNReal.ofReal_lt_top

end ShapiroFinite

section ShapiroFintype

variable {S P : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}

/-- Exact `ENNReal` expectation identity showing finiteness of `E_σ[f_t(θ, s)]` (`L1251`). -/
theorem lintegral_fviLossSample_eq_ofReal_fviLossExp [MeasurableSpace S]
    [MeasurableSingletonClass S] (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ : P) :
    ∫⁻ s, ENNReal.ofReal (fviLossSample scheme Vtarget θ s) ∂σ.toMeasure =
      ENNReal.ofReal (fviLossExp scheme σ Vtarget θ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fviLossSample scheme σ Vtarget θ)
    (ae_of_all _ fun s ↦ fviLossSample_nonneg scheme Vtarget θ s), fviLossExp_eq_integral]

/-- Centered difference random variable
`Y_t^{θ, θ'}(s) = (f_t(θ, s) - f_t(θ)) - (f_t(θ', s) - f_t(θ'))` (`L1252`, `L1956`). -/
noncomputable def shapiroCenteredDiff (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ θ' : P) (s : S) : ℝ :=
  (fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ) -
    (fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ')

theorem shapiroCenteredDiff_def (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ θ' : P) (s : S) :
    shapiroCenteredDiff scheme σ Vtarget θ θ' s =
      (fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ) -
        (fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ') := rfl

@[simp, grind =]
theorem shapiroCenteredDiff_apply (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (θ θ' : P) (s : S) :
    shapiroCenteredDiff scheme σ Vtarget θ θ' s =
      (fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ) -
        (fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ') := rfl

theorem integral_shapiroCenteredDiff_eq_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) (θ θ' : P) :
    ∫ s, shapiroCenteredDiff scheme σ Vtarget θ θ' s ∂σ.toMeasure = 0 := by
  simp_rw [shapiroCenteredDiff_apply]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub (integrable_fviLossSample scheme σ Vtarget θ) (integrable_const _),
    integral_sub (integrable_fviLossSample scheme σ Vtarget θ') (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← fviLossExp_eq_integral,
    sub_self]

/-- Envelope `ω̃_t = max_{s ∈ S} max_{θ ∈ Θ} |f_t(θ, s) - f_t(θ)|` (`L1982`). -/
noncomputable def shapiroOmegaTilde (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then
    Finset.univ.sup' h fun s : S ↦
      sSup ((fun θ : P ↦ |fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ|) ''
        scheme.paramSet)
  else 0

theorem abs_fviLossSample_sub_fviLossExp_le (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) {θ : P} (hθ : θ ∈ scheme.paramSet) (s : S) :
    |fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ| ≤
      shapiroOmegaTilde scheme σ Vtarget := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  have hcont : Continuous (fun η : P ↦
      |fviLossSample scheme Vtarget η s - fviLossExp scheme σ Vtarget η|) :=
    ((continuous_fviLossSample scheme Vtarget s).sub (continuous_fviLossExp scheme σ Vtarget)).abs
  simp only [shapiroOmegaTilde, hne, ↓reduceDIte]
  exact (le_csSup (scheme.isCompact_paramSet.image hcont).bddAbove ⟨θ, hθ, rfl⟩).trans
    (Finset.le_sup' (fun u : S ↦ sSup ((fun η : P ↦
      |fviLossSample scheme Vtarget η u - fviLossExp scheme σ Vtarget η|) '' scheme.paramSet))
      (Finset.mem_univ s))

theorem shapiroOmegaTilde_nonneg (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : 0 ≤ shapiroOmegaTilde scheme σ Vtarget := by
  obtain ⟨s₀, _⟩ := σ.support_nonempty; obtain ⟨θ₀, hθ₀⟩ := scheme.paramSet_nonempty
  exact (abs_nonneg _).trans (abs_fviLossSample_sub_fviLossExp_le scheme σ Vtarget hθ₀ s₀)

/-- Sub-Gaussian scale `ω_t = 2 ω̃_t` (`eq:subgaussian_omega`, `L1996`). -/
noncomputable def shapiroOmega (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : ℝ := 2 * shapiroOmegaTilde scheme σ Vtarget

theorem shapiroOmega_eq_two_mul (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) :
    shapiroOmega scheme σ Vtarget = 2 * shapiroOmegaTilde scheme σ Vtarget := rfl

theorem shapiroOmega_nonneg (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) : 0 ≤ shapiroOmega scheme σ Vtarget :=
  mul_nonneg (by norm_num) (shapiroOmegaTilde_nonneg scheme σ Vtarget)

theorem abs_shapiroCenteredDiff_le (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) {θ θ' : P} (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet)
    (s : S) : |shapiroCenteredDiff scheme σ Vtarget θ θ' s| ≤ shapiroOmega scheme σ Vtarget := by
  rw [shapiroCenteredDiff_apply, shapiroOmega_eq_two_mul]
  calc
    |(fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ) -
        (fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ')|
        ≤ |fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ| +
            |fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ'| := abs_sub _ _
    _ ≤ shapiroOmegaTilde scheme σ Vtarget + shapiroOmegaTilde scheme σ Vtarget :=
          add_le_add (abs_fviLossSample_sub_fviLossExp_le scheme σ Vtarget hθ s)
            (abs_fviLossSample_sub_fviLossExp_le scheme σ Vtarget hθ' s)
    _ = 2 * shapiroOmegaTilde scheme σ Vtarget := by ring

/-- **Lemma `lem:Shapiro_cond`(ii) (`L1252`, `L1980–1997`)**: `Y_t^{θ, θ'}` has sub-Gaussian
MGF with variance proxy `ω_t^2 = (2 ω̃_t)^2`. -/
theorem hasSubgaussianMGF_shapiroCenteredDiff [MeasurableSpace S] [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) :
    HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
      (Real.toNNReal (shapiroOmega scheme σ Vtarget) ^ 2) σ.toMeasure := by
  have hhoeff := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite (shapiroCenteredDiff scheme σ Vtarget θ θ')).aemeasurable
    (ae_of_all _ fun s ↦ abs_le.mp (abs_shapiroCenteredDiff_le scheme σ Vtarget hθ hθ' s))
    (integral_shapiroCenteredDiff_eq_zero scheme σ Vtarget θ θ')
  rwa [nnreal_half_norm_sub_neg_sq (shapiroOmega_nonneg scheme σ Vtarget)] at hhoeff

/-- MGF inequality form of `lem:Shapiro_cond`(ii) (`L1252`, `L1960`). -/
theorem mgf_shapiroCenteredDiff_le [MeasurableSpace S] [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) (ζ : ℝ) :
    mgf (shapiroCenteredDiff scheme σ Vtarget θ θ') σ.toMeasure ζ ≤
      Real.exp ((shapiroOmega scheme σ Vtarget ^ 2 * ζ ^ 2) / 2) := by
  refine ((hasSubgaussianMGF_shapiroCenteredDiff scheme σ Vtarget hθ hθ').mgf_le ζ).trans_eq ?_
  congr 1; push_cast [Real.coe_toNNReal _ (shapiroOmega_nonneg scheme σ Vtarget)]; ring

end ShapiroFintype

section ShapiroKappa

variable {S P : Type*} [DecidableEq S] {s_infty : S} {K : ℕ}

/-- Statewise loss Lipschitz constant `κ_t(s) = (2 sup_{η ∈ Θ} |V_η(s) - Vtarget(s)|) * L(s)`
(`lem:Shapiro_cond`(iii), `L1253`, `L1998`). -/
noncomputable def shapiroKappa [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (Vtarget : S → ℝ) (s : S) : ℝ :=
  2 * sSup ((fun η : P ↦ |scheme.val η s - Vtarget s|) '' scheme.paramSet) * L s

theorem shapiroKappa_def [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K) (L : S → ℝ)
    (Vtarget : S → ℝ) (s : S) :
    shapiroKappa scheme L Vtarget s =
      2 * sSup ((fun η : P ↦ |scheme.val η s - Vtarget s|) '' scheme.paramSet) * L s := rfl

theorem shapiroKappa_nonneg [PseudoMetricSpace P] {scheme : ApproxScheme S s_infty P K} {L : S → ℝ}
    (hL : IsStateLipschitz scheme L) (Vtarget : S → ℝ) (s : S) :
    0 ≤ shapiroKappa scheme L Vtarget s := by
  rw [shapiroKappa_def]
  have hcont : Continuous (fun η : P ↦ |scheme.val η s - Vtarget s|) :=
    (((continuous_apply s).comp scheme.continuous_val).sub continuous_const).abs
  obtain ⟨η₀, hη₀⟩ := scheme.paramSet_nonempty
  have hsup : 0 ≤ sSup ((fun η : P ↦ |scheme.val η s - Vtarget s|) '' scheme.paramSet) :=
    (abs_nonneg _).trans (le_csSup (scheme.isCompact_paramSet.image hcont).bddAbove ⟨η₀, hη₀, rfl⟩)
  exact mul_nonneg (mul_nonneg (by norm_num) hsup) (hL.nonneg s)

theorem shapiroKappa_at_infty [PseudoMetricSpace P] {scheme : ApproxScheme S s_infty P K}
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) (Vtarget : S → ℝ) :
    shapiroKappa scheme L Vtarget s_infty = 0 := by
  rw [shapiroKappa_def, hL.at_infty, mul_zero]

/-- **Lemma `lem:Shapiro_cond`(iii) (`L1253`, `L1998`)**: statewise Lipschitz continuity of
`f_t(·, s)` over `Θ` with Lipschitz constant `κ_t(s)`. -/
theorem abs_fviLossSample_sub_le [PseudoMetricSpace P] {scheme : ApproxScheme S s_infty P K}
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) (Vtarget : S → ℝ) {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) (s : S) :
    |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
      shapiroKappa scheme L Vtarget s * dist θ θ' := by
  have hcont : Continuous (fun η : P ↦ |scheme.val η s - Vtarget s|) :=
    (((continuous_apply s).comp scheme.continuous_val).sub continuous_const).abs
  have hbdd := (scheme.isCompact_paramSet.image hcont).bddAbove
  rw [shapiroKappa_def]
  exact abs_fviLossSample_sub_le_of_bound hL Vtarget hθ hθ' s
    (le_csSup hbdd ⟨θ, hθ, rfl⟩) (le_csSup hbdd ⟨θ', hθ', rfl⟩)

/-- Finite exponential MGF of `κ_t` for all `ζ : ℝ` (`lem:Shapiro_cond`(iii), `L1253`). -/
theorem integrable_exp_mul_shapiroKappa [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (σ : PMF S)
    (Vtarget : S → ℝ) (ζ : ℝ) :
    Integrable (fun s : S ↦ Real.exp (ζ * shapiroKappa scheme L Vtarget s)) σ.toMeasure :=
  Integrable.of_finite

theorem integrableExpSet_shapiroKappa_eq_univ [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (σ : PMF S) (Vtarget : S → ℝ) :
    integrableExpSet (shapiroKappa scheme L Vtarget) σ.toMeasure = Set.univ := by
  ext ζ; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact integrable_exp_mul_shapiroKappa scheme L σ Vtarget ζ

/-- Maximum statewise Lipschitz constant `κ_t^* = max_{s ∈ S} κ_t(s)` (`eq:kappa_max`,
`L2001`). -/
noncomputable def shapiroKappaStar [Fintype S] [TopologicalSpace P]
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (Vtarget : S → ℝ) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then Finset.univ.sup' h (shapiroKappa scheme L Vtarget)
  else 0

theorem shapiroKappaStar_def [Fintype S] [TopologicalSpace P]
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (Vtarget : S → ℝ) :
    shapiroKappaStar scheme L Vtarget =
      if h : (Finset.univ : Finset S).Nonempty then
        Finset.univ.sup' h (shapiroKappa scheme L Vtarget)
      else 0 :=
  rfl

theorem shapiroKappa_le_shapiroKappaStar [Fintype S] [TopologicalSpace P]
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (Vtarget : S → ℝ) (s : S) :
    shapiroKappa scheme L Vtarget s ≤ shapiroKappaStar scheme L Vtarget := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  simp only [shapiroKappaStar, hne, ↓reduceDIte]
  exact Finset.le_sup' (shapiroKappa scheme L Vtarget) (Finset.mem_univ s)

theorem shapiroKappaStar_nonneg [Fintype S] [PseudoMetricSpace P]
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    (Vtarget : S → ℝ) : 0 ≤ shapiroKappaStar scheme L Vtarget :=
  (shapiroKappa_nonneg hL Vtarget s_infty).trans
    (shapiroKappa_le_shapiroKappaStar scheme L Vtarget s_infty)

/-- **Lemma `lem:Shapiro_cond`(iv) (`L1254`, `L2003`)** — strict positivity of the Cramér rate
above `E_σ[κ_t]`. -/
theorem cramerRatePos_shapiroKappa_pos [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (σ : PMF S)
    (Vtarget : S → ℝ) {κ_hat : ℝ}
    (hκ_gt : ∫ s, shapiroKappa scheme L Vtarget s ∂σ.toMeasure < κ_hat) :
    0 < cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat :=
  cramerRatePos_pos_of_integral_lt σ (shapiroKappa scheme L Vtarget) hκ_gt

/-- **Lemma `lem:Shapiro_cond`(iv) (`L1254`)** — Cramér large-deviation bound on `ℕ → S`
(extended-real exponential form holding for all `κ_hat > E_σ[κ_t]`, including `rate = ⊤`). -/
theorem prob_empKappa_ge_le_ereal_infinitePi [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (σ : PMF S) (Vtarget : S → ℝ) {n : ℕ} (hn : 1 ≤ n) (κ_hat : ℝ) :
    Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
        {ω : ℕ → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          shapiroKappa scheme L Vtarget (ω i)} ≤
      EReal.exp (-(((n : ℝ) : EReal) *
        (cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat : EReal))) :=
  prob_empiricalMean_ge_le_ereal_infinitePi σ (shapiroKappa scheme L Vtarget) hn κ_hat

/-- **Lemma `lem:Shapiro_cond`(iv) (`L1254`)** — real-exponential Cramér bound on `ℕ → S`
with strictly positive rate `β_t = (cramerRatePos ...).toReal > 0` whenever the rate is finite. -/
theorem prob_empKappa_ge_le_exp_cramerRatePos [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (σ : PMF S) (Vtarget : S → ℝ) {n : ℕ} (hn : 1 ≤ n) {κ_hat : ℝ}
    (hκ_gt : ∫ s, shapiroKappa scheme L Vtarget s ∂σ.toMeasure < κ_hat)
    (hfin : cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat ≠ ⊤) :
    0 < (cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat).toReal ∧
      Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
          {ω : ℕ → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            shapiroKappa scheme L Vtarget (ω i)} ≤
        ENNReal.ofReal (Real.exp (-((n : ℝ) *
          (cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat).toReal))) :=
  ⟨ENNReal.toReal_pos (cramerRatePos_shapiroKappa_pos scheme L σ Vtarget hκ_gt).ne' hfin,
    (prob_empKappa_ge_le_ereal_infinitePi scheme L σ Vtarget hn κ_hat).trans_eq
      (ereal_exp_neg_mul_eq_ofReal _ hfin)⟩

/-- Finite-sample `Measure.pi` specialization of `prob_empKappa_ge_le_ereal_infinitePi`. -/
theorem prob_empKappa_ge_le_exp_cramerRatePos_pi [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (σ : PMF S) (Vtarget : S → ℝ) {n : ℕ} (hn : 1 ≤ n) (κ_hat : ℝ) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          shapiroKappa scheme L Vtarget (samples i)} ≤
      EReal.exp (-(((n : ℝ) : EReal) *
        (cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure κ_hat : EReal))) :=
  prob_empiricalMean_ge_le_ereal_pi σ (shapiroKappa scheme L Vtarget) hn κ_hat

/-- **Lemma `lem:Shapiro_cond`(iv) (`L1254`, `L1974`)**: when `κ_hat = κ_t^* + δ` (`δ > 0`),
the Cramér rate equals `∞` and `Pr[κ̄_{t, n} ≥ κ_t^* + δ] = 0`. -/
theorem prob_empKappa_ge_eq_zero_of_gt_kappaStar [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace P] (scheme : ApproxScheme S s_infty P K)
    (L : S → ℝ) (σ : PMF S) (Vtarget : S → ℝ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    cramerRatePos (shapiroKappa scheme L Vtarget) σ.toMeasure
        (shapiroKappaStar scheme L Vtarget + δ) = ⊤ ∧
      Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
          {ω : ℕ → S | shapiroKappaStar scheme L Vtarget + δ ≤
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, shapiroKappa scheme L Vtarget (ω i)} = 0 := by
  have htop := cramerRatePos_eq_top_of_forall_le σ (shapiroKappa scheme L Vtarget)
    (κ_sup := shapiroKappaStar scheme L Vtarget)
    (κ_hat := shapiroKappaStar scheme L Vtarget + δ)
    (shapiroKappa_le_shapiroKappaStar scheme L Vtarget) (by linarith)
  have hle := prob_empKappa_ge_le_ereal_infinitePi scheme L σ Vtarget hn
    (shapiroKappaStar scheme L Vtarget + δ)
  rw [htop, ereal_exp_neg_mul_top hn, nonpos_iff_eq_zero] at hle
  exact ⟨htop, hle⟩

end ShapiroKappa

end ShapiroConditions

/-! ### 3. Lemma `lem:projection_angle` (`L1268–1271`, App. A.2 `L2007–2034`) -/

section ProjectionAngle

/-- **Lemma `lem:projection_angle` (`L1268–1271`, App. A.2 `L2007–2034`)**:
when `V_Θ` is convex and `θ_t^* ∈ Θ_t^* = argmin_{θ ∈ Θ} f_t(θ)`, every `θ ∈ Θ` satisfies
`‖V_θ - V_{θ_t^*}‖_σ^2 ≤ f_t(θ) - f_t^*`. -/
theorem lem_projection_angle {S P : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (hconv : Convex ℝ scheme.valSet) {θStar : P}
    (hθStar : θStar ∈ fviOptSet scheme σ Vtarget) {θ : P} (hθ : θ ∈ scheme.paramSet) :
    sigmaNorm (fun s ↦ (σ s).toReal) (scheme.val θ - scheme.val θStar) ^ 2 ≤
      fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θStar := by
  let σR : S → ℝ := fun s ↦ (σ s).toReal
  have hσR : ∀ s : S, 0 ≤ σR s := fun _ ↦ ENNReal.toReal_nonneg
  have hsq_sym : ∀ η : P, sigmaNorm σR (scheme.val η - Vtarget) ^ 2 =
      fviLossExp scheme σ Vtarget η := fun η ↦ by
    rw [fviLossExp_eq_sigmaNorm_sq, sigmaNorm_sq hσR, sigmaNorm_sq hσR]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.sub_apply]; ring
  have hmin_norm : IsMinOn (fun V : S → ℝ ↦ sigmaNorm σR (V - Vtarget)) scheme.valSet
      (scheme.val θStar) := by
    rintro V ⟨η, hη, rfl⟩
    refine (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp ?_
    rw [hsq_sym θStar, hsq_sym η]; exact hθStar.2 hη
  have hstat := (lem_projection_stationarity_condition hσR hconv ⟨θStar, hθStar.1, rfl⟩).mp
    hmin_norm (scheme.val θ) ⟨θ, hθ, rfl⟩
  have hvec : Vtarget - scheme.val θ =
      (Vtarget - scheme.val θStar) - (scheme.val θ - scheme.val θStar) := by
    ext s; simp only [Pi.sub_apply]; ring
  rw [fviLossExp_eq_sigmaNorm_sq, fviLossExp_eq_sigmaNorm_sq, hvec,
    sigmaNorm_sub_sq_eq σR hσR (Vtarget - scheme.val θStar) (scheme.val θ - scheme.val θStar)]
  linarith

/-- Optimal-value form of `lem_projection_angle`:
`‖V_θ - V_{θ_t^*}‖_σ^2 ≤ f_t(θ) - f_t^*` with `f_t^* = fviOptVal`. -/
theorem lem_projection_angle_optVal {S P : Type*} [Fintype S] [DecidableEq S] [TopologicalSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (σ : PMF S)
    (Vtarget : S → ℝ) (hconv : Convex ℝ scheme.valSet) {θStar : P}
    (hθStar : θStar ∈ fviOptSet scheme σ Vtarget) {θ : P} (hθ : θ ∈ scheme.paramSet) :
    sigmaNorm (fun s ↦ (σ s).toReal) (scheme.val θ - scheme.val θStar) ^ 2 ≤
      fviLossExp scheme σ Vtarget θ - fviOptVal scheme σ Vtarget := by
  rw [← fviLossExp_eq_fviOptVal_of_mem_fviOptSet scheme σ Vtarget hθStar]
  exact lem_projection_angle scheme σ Vtarget hconv hθStar hθ

end ProjectionAngle

/-! ### 4. Repaired Lemma `lem:Vtheta_state_bound` and `rem:fvi_consts` (`L1316–1343`) -/

section UniformFVIConstants

variable {S A P : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  [PseudoMetricSpace P] {s_infty : S} {P_mdp : S → A → PMF S} {r : S → A → ℝ} {d K : ℕ}

/-- Uniform state-difference half-bound constant from repaired `lem:Vtheta_state_bound`
(`L1328`, `L1333`). -/
noncomputable def fviStateBoundConst (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) : ℝ :=
  (1 + τ_seq 0 * modulusTau τ_seq / τ_seq (Fin.last d).castSucc) *
      ‖L‖ * Metric.diam scheme.paramSet +
    (τ_seq 0 * (1 + modulusTau τ_seq) / (1 - γ)) *
      tauNorm (tauFn L_layer.layer τ_seq)
        (undiscOptValue habs L_layer hτ_seq hanti -
          sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
            (undiscOptValue habs L_layer hτ_seq hanti))

theorem fviStateBoundConst_def (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) :
    fviStateBoundConst habs L_layer hτ_seq hanti σ scheme L γ =
      (1 + τ_seq 0 * modulusTau τ_seq / τ_seq (Fin.last d).castSucc) *
          ‖L‖ * Metric.diam scheme.paramSet +
        (τ_seq 0 * (1 + modulusTau τ_seq) / (1 - γ)) *
          tauNorm (tauFn L_layer.layer τ_seq)
            (undiscOptValue habs L_layer hτ_seq hanti -
              sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
                (undiscOptValue habs L_layer hτ_seq hanti)) :=
  rfl

/-- **Repaired Lemma `lem:Vtheta_state_bound` (`L1326–1329`, App. A.2 `L2110–2124`)**:
for any `θ ∈ Θ` and `Vtilde ∈ V_Θ`,
`|V_θ(s) - B Vtilde(s)| ≤ fviStateBoundConst ...`, i.e.,
`(1 + τ₀ γ^τ / τ_{d_Π}) ‖L‖_∞ D_Θ + (τ₀ (1 + γ^τ) / (1 - γ)) ‖V* - Π^σ_Θ V*‖_{τ, ∞}`
(repairing the `γ / (1 - γ)` factor in `L1328`/`L2121` to `1 / (1 - γ)`). -/
theorem lem_Vtheta_state_bound (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {θ : P} (hθ : θ ∈ scheme.paramSet) {Vtilde : S → ℝ} (hVtilde : Vtilde ∈ scheme.valSet)
    (s : S) :
    |scheme.val θ s - undiscBellman P_mdp r Vtilde s| ≤
      fviStateBoundConst habs L_layer hτ_seq hanti σ scheme L γ := by
  let σR : S → ℝ := fun s ↦ (σ s).toReal
  let τ : S → ℝ := tauFn L_layer.layer τ_seq
  let VStar : S → ℝ := undiscOptValue habs L_layer hτ_seq hanti
  let VtildeStar : S → ℝ := pviLimit hcontr
  have hτ_pos : ∀ u : S, 0 < τ u := tauFn_pos L_layer.layer hτ_seq
  have hVtildeStar_mem := pviLimit_mem scheme.valSet_nonempty scheme.isCompact_valSet hcontr
  obtain ⟨θ_lim, hθ_lim, hval_lim⟩ := (scheme.mem_valSet_iff VtildeStar).mp hVtildeStar_mem
  obtain ⟨θ_tilde, hθ_tilde, hval_tilde⟩ := (scheme.mem_valSet_iff Vtilde).mp hVtilde
  have hscheme_diam : ∀ η₁ ∈ scheme.paramSet, ∀ η₂ ∈ scheme.paramSet, ∀ u : S,
      |scheme.val η₁ u - scheme.val η₂ u| ≤ ‖L‖ * Metric.diam scheme.paramSet := by
    intro η₁ hη₁ η₂ hη₂ u
    have hLu : L u ≤ ‖L‖ := (le_abs_self (L u)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm L u)
    exact (hL.lip u η₁ hη₁ η₂ hη₂).trans (mul_le_mul hLu
      (Metric.dist_le_diam_of_mem scheme.isCompact_paramSet.isBounded hη₁ hη₂)
      dist_nonneg (norm_nonneg L))
  have hdiam_lim : |scheme.val θ s - VtildeStar s| ≤ ‖L‖ * Metric.diam scheme.paramSet := by
    rw [← hval_lim]; exact hscheme_diam θ hθ θ_lim hθ_lim s
  have h_tau0 : |VtildeStar s - VStar s| ≤ τ_seq 0 * tauNorm τ (VtildeStar - VStar) := calc
    |VtildeStar s - VStar s| ≤ tauNorm τ (VtildeStar - VStar) * τ s := by
        simpa only [Pi.sub_apply] using abs_apply_le_tauNorm_mul hτ_pos (VtildeStar - VStar) s
    _ ≤ tauNorm τ (VtildeStar - VStar) * τ_seq 0 :=
        mul_le_mul_of_nonneg_left (tauFn_le_tau0 L_layer.layer hτ_seq s) (tauNorm_nonneg hτ_pos _)
    _ = τ_seq 0 * tauNorm τ (VtildeStar - VStar) := by ring
  have hBVStar := undiscBellman_undiscOptValue habs L_layer hτ_seq hanti
  have hVStar_V0 := undiscOptValue_mem_V0Space habs L_layer hτ_seq hanti
  have hVtilde_V0 : Vtilde ∈ V0Space S s_infty := scheme.valSet_subset_V0Space hVtilde
  have hBV_bound : |VStar s - undiscBellman P_mdp r Vtilde s| ≤
      τ_seq 0 * modulusTau τ_seq * tauNorm τ (VtildeStar - VStar) +
        τ_seq 0 * modulusTau τ_seq * tauNorm τ (VtildeStar - Vtilde) := by
    have hcontr_B := prop_contraction habs L_layer hτ_seq hVStar_V0 hVtilde_V0
    have htri : tauNorm τ (VStar - Vtilde) ≤
        tauNorm τ (VtildeStar - VStar) + tauNorm τ (VtildeStar - Vtilde) := by
      have heq : VStar - Vtilde = (VStar - VtildeStar) + (VtildeStar - Vtilde) := by
        ext u; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq]; exact (tauNorm_add_le hτ_pos _ _).trans_eq (by rw [tauNorm_sub_comm])
    calc
      |VStar s - undiscBellman P_mdp r Vtilde s|
          = |(undiscBellman P_mdp r VStar - undiscBellman P_mdp r Vtilde) s| := by
            rw [hBVStar, Pi.sub_apply]
      _ ≤ tauNorm τ (undiscBellman P_mdp r VStar - undiscBellman P_mdp r Vtilde) * τ s :=
            abs_apply_le_tauNorm_mul hτ_pos _ s
      _ ≤ (modulusTau τ_seq * tauNorm τ (VStar - Vtilde)) * τ_seq 0 :=
            mul_le_mul hcontr_B (tauFn_le_tau0 L_layer.layer hτ_seq s) (hτ_pos s).le
              (mul_nonneg (modulusTau_pos hτ_seq).le (tauNorm_nonneg hτ_pos _))
      _ ≤ (modulusTau τ_seq *
            (tauNorm τ (VtildeStar - VStar) + tauNorm τ (VtildeStar - Vtilde))) * τ_seq 0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htri (modulusTau_pos hτ_seq).le) (hτ_seq.pos 0).le
      _ = _ := by ring
  have hτ_dPi_pos : 0 < τ_seq (Fin.last d).castSucc := hτ_seq.pos (Fin.last d).castSucc
  have hnorm_lim_tilde : tauNorm τ (VtildeStar - Vtilde) ≤
      ‖L‖ * Metric.diam scheme.paramSet / τ_seq (Fin.last d).castSucc := by
    refine (tauNorm_le_iff τ _ (div_nonneg (mul_nonneg (norm_nonneg L) Metric.diam_nonneg)
      hτ_dPi_pos.le)).mpr fun u ↦ ?_
    by_cases hu : u = s_infty
    · rw [hu, Pi.sub_apply, (mem_V0Space_iff s_infty VtildeStar).mp (pviLimit_mem_V0Space hcontr),
        (mem_V0Space_iff s_infty Vtilde).mp hVtilde_V0, sub_self, abs_zero, zero_div]
      exact div_nonneg (mul_nonneg (norm_nonneg L) Metric.diam_nonneg) hτ_dPi_pos.le
    · have hlt : (L_layer.layer u : ℕ) < (Fin.last (d + 1) : ℕ) :=
        Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last _)
          fun h ↦ hu ((L_layer.layer_eq_last_iff u).mp h))
      have hlayer_le : L_layer.layer u ≤ (Fin.last d).castSucc := by
        change (L_layer.layer u : ℕ) ≤ ((Fin.last d).castSucc : ℕ)
        simp only [Fin.val_castSucc, Fin.val_last] at hlt ⊢; omega
      have hτ_le : τ_seq (Fin.last d).castSucc ≤ τ u := by
        dsimp only [τ]; rw [tauFn_eq]; exact hτ_seq.2 hlayer_le
      have hval_diff : |(VtildeStar - Vtilde) u| ≤ ‖L‖ * Metric.diam scheme.paramSet := by
        rw [Pi.sub_apply, ← hval_lim, ← hval_tilde]
        exact hscheme_diam θ_lim hθ_lim θ_tilde hθ_tilde u
      exact div_le_div₀ (mul_nonneg (norm_nonneg L) Metric.diam_nonneg) hval_diff hτ_dPi_pos hτ_le
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hpvi : tauNorm τ (VtildeStar - sigmaProj σR scheme.valSet VStar) ≤
      (γ / (1 - γ)) * tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) :=
    (prop_pvi scheme.valSet_nonempty scheme.isCompact_valSet
      habs L_layer hτ_seq hanti hcontr).2.2.2.1
  have hproj_dist : tauNorm τ (VtildeStar - VStar) ≤
      (1 / (1 - γ)) * tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) := by
    have heq : VtildeStar - VStar =
        (VtildeStar - sigmaProj σR scheme.valSet VStar) +
          (sigmaProj σR scheme.valSet VStar - VStar) := by
      ext u; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have htri : tauNorm τ (VtildeStar - VStar) ≤
        tauNorm τ (VtildeStar - sigmaProj σR scheme.valSet VStar) +
          tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) := by
      rw [heq]
      exact (tauNorm_add_le hτ_pos _ _).trans_eq
        (congrArg (_ + ·) (tauNorm_sub_comm τ (sigmaProj σR scheme.valSet VStar) VStar))
    calc
      tauNorm τ (VtildeStar - VStar)
          ≤ (γ / (1 - γ)) * tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) +
              tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) :=
            htri.trans (add_le_add hpvi le_rfl)
      _ = (1 / (1 - γ)) * tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) := by
          field_simp [h1γ_pos.ne']; ring
  have htri_main : |scheme.val θ s - undiscBellman P_mdp r Vtilde s| ≤
      |scheme.val θ s - VtildeStar s| + |VtildeStar s - VStar s| +
        |VStar s - undiscBellman P_mdp r Vtilde s| := calc
    |scheme.val θ s - undiscBellman P_mdp r Vtilde s|
        = |(scheme.val θ s - VtildeStar s) + (VtildeStar s - VStar s) +
            (VStar s - undiscBellman P_mdp r Vtilde s)| := by ring_nf
    _ ≤ |(scheme.val θ s - VtildeStar s) + (VtildeStar s - VStar s)| +
            |VStar s - undiscBellman P_mdp r Vtilde s| := abs_add_le _ _
    _ ≤ |scheme.val θ s - VtildeStar s| + |VtildeStar s - VStar s| +
            |VStar s - undiscBellman P_mdp r Vtilde s| :=
          add_le_add (abs_add_le (scheme.val θ s - VtildeStar s) (VtildeStar s - VStar s)) le_rfl
  have hmul1 := mul_le_mul_of_nonneg_left hnorm_lim_tilde
    (mul_nonneg (hτ_seq.pos 0).le (modulusTau_pos hτ_seq).le)
  have hmul2 := mul_le_mul_of_nonneg_left hproj_dist
    (mul_nonneg (hτ_seq.pos 0).le (add_nonneg zero_le_one (modulusTau_pos hτ_seq).le))
  have hfact1 : (1 + τ_seq 0 * modulusTau τ_seq / τ_seq (Fin.last d).castSucc) *
      ‖L‖ * Metric.diam scheme.paramSet =
      ‖L‖ * Metric.diam scheme.paramSet +
        τ_seq 0 * modulusTau τ_seq *
          (‖L‖ * Metric.diam scheme.paramSet / τ_seq (Fin.last d).castSucc) := by ring
  have hfact2 : τ_seq 0 * (1 + modulusTau τ_seq) * tauNorm τ (VtildeStar - VStar) =
      τ_seq 0 * tauNorm τ (VtildeStar - VStar) +
        τ_seq 0 * modulusTau τ_seq * tauNorm τ (VtildeStar - VStar) := by ring
  have hfact3 : (τ_seq 0 * (1 + modulusTau τ_seq) / (1 - γ)) *
      tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) =
      τ_seq 0 * (1 + modulusTau τ_seq) *
        ((1 / (1 - γ)) * tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar)) := by ring
  rw [fviStateBoundConst]
  dsimp only [τ, σR, VStar] at hfact2 hfact3 hmul1 hmul2 h_tau0 hBV_bound
  linarith [htri_main, hdiam_lim, h_tau0, hBV_bound, hmul1, hmul2, hfact1, hfact2, hfact3]

theorem fviStateBoundConst_nonneg (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) {γ : ℝ} (hγ : γ < 1) :
    0 ≤ fviStateBoundConst habs L_layer hτ_seq hanti σ scheme L γ := by
  rw [fviStateBoundConst]
  have h0 := (hτ_seq.pos 0).le
  have hd := (hτ_seq.pos (Fin.last d).castSucc).le
  have hm := (modulusTau_pos hτ_seq).le
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ).le
  have hτ := tauNorm_nonneg (tauFn_pos L_layer.layer hτ_seq)
    (undiscOptValue habs L_layer hτ_seq hanti -
      sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
        (undiscOptValue habs L_layer hτ_seq hanti))
  exact add_nonneg
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg h0 hm) hd))
      (norm_nonneg L)) Metric.diam_nonneg)
    (mul_nonneg (div_nonneg (mul_nonneg h0 (add_nonneg zero_le_one hm)) h1γ) hτ)

/-- Iteration-independent factor `ζ_κ` (`rem:fvi_consts`, `L1333`, with repaired `1 / (1 - γ)`). -/
noncomputable def zetaKappa (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) : ℝ :=
  2 * fviStateBoundConst habs L_layer hτ_seq hanti σ scheme L γ

/-- Iteration-independent statewise loss Lipschitz function `κ(s) = ζ_κ L(s)`
(`rem:fvi_consts`, `L1331`). -/
noncomputable def kappaUniform (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  zetaKappa habs L_layer hτ_seq hanti σ scheme L γ * L s

/-- Iteration-independent maximum loss Lipschitz constant `κ^* = ζ_κ ‖L‖_∞`
(`rem:fvi_consts`, `L1335`). -/
noncomputable def kappaUniformStar (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) : ℝ :=
  zetaKappa habs L_layer hτ_seq hanti σ scheme L γ * ‖L‖

/-- Iteration-independent sub-Gaussian scale `ω = ζ_κ D_Θ (‖L‖_∞ + E_σ[L])`
(`rem:fvi_consts`, `L1335`). -/
noncomputable def omegaUniform (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) (γ : ℝ) : ℝ :=
  zetaKappa habs L_layer hτ_seq hanti σ scheme L γ * Metric.diam scheme.paramSet *
    (‖L‖ + ∑ s : S, (σ s).toReal * L s)

theorem zetaKappa_nonneg (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) {γ : ℝ} (hγ : γ < 1) :
    0 ≤ zetaKappa habs L_layer hτ_seq hanti σ scheme L γ :=
  mul_nonneg (by norm_num) (fviStateBoundConst_nonneg habs L_layer hτ_seq hanti σ scheme L hγ)

theorem kappaUniform_nonneg (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    {γ : ℝ} (hγ : γ < 1) (s : S) : 0 ≤ kappaUniform habs L_layer hτ_seq hanti σ scheme L γ s :=
  mul_nonneg (zetaKappa_nonneg habs L_layer hτ_seq hanti σ scheme L hγ) (hL.nonneg s)

theorem kappaUniform_le_kappaUniformStar (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) {γ : ℝ} (hγ : γ < 1) (s : S) :
    kappaUniform habs L_layer hτ_seq hanti σ scheme L γ s ≤
      kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ := by
  have hLs : L s ≤ ‖L‖ :=
    (le_abs_self (L s)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm L s)
  exact mul_le_mul_of_nonneg_left hLs (zetaKappa_nonneg habs L_layer hτ_seq hanti σ scheme L hγ)

theorem omegaUniform_nonneg (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    {γ : ℝ} (hγ : γ < 1) : 0 ≤ omegaUniform habs L_layer hτ_seq hanti σ scheme L γ :=
  mul_nonneg (mul_nonneg (zetaKappa_nonneg habs L_layer hτ_seq hanti σ scheme L hγ)
    Metric.diam_nonneg) (add_nonneg (norm_nonneg L)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hL.nonneg s)))

/-- **Remark `rem:fvi_consts` (`L1319–1335`) — uniform statewise Lipschitz bound** for every
target `B Vtilde` with `Vtilde ∈ V_Θ`. -/
theorem abs_fviLossSample_sub_le_kappaUniform (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {Vtilde : S → ℝ} (hVtilde : Vtilde ∈ scheme.valSet) {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) (s : S) :
    |fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ s -
        fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ' s| ≤
      kappaUniform habs L_layer hτ_seq hanti σ scheme L γ s * dist θ θ' := by
  rw [kappaUniform, zetaKappa]
  exact abs_fviLossSample_sub_le_of_bound hL (undiscBellman P_mdp r Vtilde) hθ hθ' s
    (lem_Vtheta_state_bound habs L_layer hτ_seq hanti σ hL hcontr hθ hVtilde s)
    (lem_Vtheta_state_bound habs L_layer hτ_seq hanti σ hL hcontr hθ' hVtilde s)

section MeasurableUniform

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Remark `rem:fvi_consts` (`L1335`) — uniform centered-difference bound `|Y_t^{θ, θ'}(s)| ≤ ω`
and sub-Gaussian MGF with parameter `ω^2`. -/
theorem hasSubgaussianMGF_shapiroCenteredDiff_uniform (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    {scheme : ApproxScheme S s_infty P K} {L : S → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {Vtilde : S → ℝ} (hVtilde : Vtilde ∈ scheme.valSet) {θ θ' : P}
    (hθ : θ ∈ scheme.paramSet) (hθ' : θ' ∈ scheme.paramSet) :
    (∀ s : S, |shapiroCenteredDiff scheme σ (undiscBellman P_mdp r Vtilde) θ θ' s| ≤
        omegaUniform habs L_layer hτ_seq hanti σ scheme L γ) ∧
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ (undiscBellman P_mdp r Vtilde) θ θ')
        (Real.toNNReal (omegaUniform habs L_layer hτ_seq hanti σ scheme L γ) ^ 2) σ.toMeasure := by
  let Vtarget := undiscBellman P_mdp r Vtilde
  let ζκ := zetaKappa habs L_layer hτ_seq hanti σ scheme L γ
  let ω := omegaUniform habs L_layer hτ_seq hanti σ scheme L γ
  have hζκ_nn := zetaKappa_nonneg habs L_layer hτ_seq hanti σ scheme L hcontr.γ_lt_one
  have hdist := Metric.dist_le_diam_of_mem scheme.isCompact_paramSet.isBounded hθ hθ'
  have hs_diff : ∀ u : S, |fviLossSample scheme Vtarget θ u - fviLossSample scheme Vtarget θ' u| ≤
      ζκ * L u * Metric.diam scheme.paramSet := fun u ↦
    (abs_fviLossSample_sub_le_kappaUniform habs L_layer hτ_seq hanti σ hL hcontr
      hVtilde hθ hθ' u).trans (mul_le_mul_of_nonneg_left hdist
        (kappaUniform_nonneg habs L_layer hτ_seq hanti σ hL hcontr.γ_lt_one u))
  have hexp_diff : |fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θ'| ≤
      ζκ * Metric.diam scheme.paramSet * ∑ u : S, (σ u).toReal * L u := by
    refine (abs_fviLossExp_sub_le_of_sample_le scheme σ Vtarget θ θ' _ hs_diff).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hbd : ∀ s : S, |shapiroCenteredDiff scheme σ Vtarget θ θ' s| ≤ ω := fun s ↦ by
    have hLs : L s ≤ ‖L‖ :=
      (le_abs_self (L s)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm L s)
    have h1 : ζκ * L s * Metric.diam scheme.paramSet ≤ ζκ * ‖L‖ * Metric.diam scheme.paramSet := by
      calc
        ζκ * L s * Metric.diam scheme.paramSet = ζκ * Metric.diam scheme.paramSet * L s := by ring
        _ ≤ ζκ * Metric.diam scheme.paramSet * ‖L‖ :=
              mul_le_mul_of_nonneg_left hLs (mul_nonneg hζκ_nn Metric.diam_nonneg)
        _ = ζκ * ‖L‖ * Metric.diam scheme.paramSet := by ring
    rw [shapiroCenteredDiff_apply]
    calc
      |(fviLossSample scheme Vtarget θ s - fviLossExp scheme σ Vtarget θ) -
          (fviLossSample scheme Vtarget θ' s - fviLossExp scheme σ Vtarget θ')|
          = |(fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s) -
              (fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θ')| := by ring_nf
      _ ≤ |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| +
            |fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θ'| := abs_sub _ _
      _ ≤ ζκ * ‖L‖ * Metric.diam scheme.paramSet +
            ζκ * Metric.diam scheme.paramSet * ∑ u : S, (σ u).toReal * L u :=
          add_le_add ((hs_diff s).trans h1) hexp_diff
      _ = ω := by dsimp only [ω]; rw [omegaUniform]; ring
  have hhoeff := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite (shapiroCenteredDiff scheme σ Vtarget θ θ')).aemeasurable
    (ae_of_all _ fun s ↦ abs_le.mp (hbd s))
    (integral_shapiroCenteredDiff_eq_zero scheme σ Vtarget θ θ')
  rw [nnreal_half_norm_sub_neg_sq
    (omegaUniform_nonneg habs L_layer hτ_seq hanti σ hL hcontr.γ_lt_one)] at hhoeff
  exact ⟨hbd, hhoeff⟩

/-- **Remark `rem:fvi_consts` (`L1335`)**: finite exponential MGF of `kappaUniform`, `β = ∞`
for `κ^* + δ`, and `Pr[κ̄_n ≥ κ^* + δ] = 0`. -/
theorem kappaUniform_cramer_properties (habs : IsAbsorbingState P_mdp r s_infty)
    (L_layer : LayeredStructure P_mdp s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) (σ : PMF S)
    (scheme : ApproxScheme S s_infty P K) (L : S → ℝ) {γ : ℝ} (hγ : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (∀ ζ : ℝ, Integrable (fun s : S ↦
        Real.exp (ζ * kappaUniform habs L_layer hτ_seq hanti σ scheme L γ s)) σ.toMeasure) ∧
      cramerRatePos (kappaUniform habs L_layer hτ_seq hanti σ scheme L γ) σ.toMeasure
        (kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ + δ) = ⊤ ∧
      Measure.infinitePi (fun _ : ℕ ↦ σ.toMeasure)
        {ω : ℕ → S | kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ + δ ≤
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            kappaUniform habs L_layer hτ_seq hanti σ scheme L γ (ω i)} = 0 := by
  let κ := kappaUniform habs L_layer hτ_seq hanti σ scheme L γ
  let κStar := kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ
  have htop := cramerRatePos_eq_top_of_forall_le σ κ
    (κ_sup := κStar) (κ_hat := κStar + δ)
    (kappaUniform_le_kappaUniformStar habs L_layer hτ_seq hanti σ scheme L hγ) (by linarith)
  have hle := prob_empiricalMean_ge_le_ereal_infinitePi σ κ hn (κStar + δ)
  rw [htop, ereal_exp_neg_mul_top hn, nonpos_iff_eq_zero] at hle
  exact ⟨fun _ ↦ Integrable.of_finite, htop, hle⟩

end MeasurableUniform

end UniformFVIConstants

end Papers.arxiv_2512_08601
