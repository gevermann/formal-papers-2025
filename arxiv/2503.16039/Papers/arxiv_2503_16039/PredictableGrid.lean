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

public import Papers.arxiv_2503_16039.JumpExpectation
public import Papers.arxiv_2503_16039.MeyerMarket
public import Papers.arxiv_2503_16039.PredictableCampbell
public import TauCeti.Probability.BrownianMotion.GridExponential

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Data.Finset.Sort
import TauCeti.Probability.Distributions.Gaussian.Conditional.Exponential
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Common-Grid Predictable Approximation and Discrete Verification Step Induction

Common-grid bounded simple-holding approximation (`exists_common_grid_simpleHolding_mem_Icc`) and
discrete step-by-step martingale/supermartingale induction (`grid_step_ind`) supporting the
predictable jump-diffusion verification bounds in `PredictableVerification.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Clamping, Common-Grid Simple-Holding Approximation, and Grid Helpers -/

section CommonGridApproximation

/-- Clamp a real value onto the closed interval `[lo, hi]`. -/
def clampIcc (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clampIcc_def (lo hi x : ℝ) : clampIcc lo hi x = max lo (min hi x) := by rfl

theorem clampIcc_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clampIcc lo hi x ∈ Set.Icc lo hi := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clampIcc_eq_self {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) : clampIcc lo hi x = x := by
  dsimp only [clampIcc]; rw [min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clampIcc (lo hi : ℝ) : Continuous (clampIcc lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampIcc_sub_le {lo hi x y : ℝ} (h : lo ≤ hi) (hy : y ∈ Set.Icc lo hi) :
    |clampIcc lo hi x - y| ≤ |x - y| := by
  dsimp only [clampIcc]; by_cases h1 : hi ≤ x
  · rw [min_eq_left h1, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr hy.2),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans h1))]; linarith
  · push Not at h1; rw [min_eq_right h1.le]; by_cases h2 : x ≤ lo
    · rw [max_eq_left h2, abs_of_nonpos (sub_nonpos.mpr hy.1),
        abs_of_nonpos (sub_nonpos.mpr (h2.trans hy.1))]; linarith
    · push Not at h2; rw [max_eq_right h2.le]

private lemma abs_le_max_abs_of_mem_Icc {lo hi y : ℝ} (hy : y ∈ Set.Icc lo hi) :
    |y| ≤ max |lo| |hi| := abs_le.mpr
  ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hy.1),
    hy.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem exists_mem_Ioc_grid {τ : ℕ → ℝ≥0} (hτ0 : τ 0 = 0) {N : ℕ} {s : ℝ≥0}
    (hs : s ∈ Set.Ioc 0 (τ N)) : ∃ j < N, s ∈ Set.Ioc (τ j) (τ (j + 1)) := by
  suffices h : ∀ M : ℕ, s ≤ τ M → ∃ j < M, s ∈ Set.Ioc (τ j) (τ (j + 1)) from h N hs.2
  intro M hsM; induction M with
  | zero => exact absurd ((hτ0.symm ▸ hs.1).trans_le hsM) (lt_irrefl _)
  | succ k ih =>
    by_cases hsk : s ≤ τ k
    · obtain ⟨j, hj, hmem⟩ := ih hsk; exact ⟨j, by omega, hmem⟩
    · exact ⟨k, Nat.lt_succ_self k, not_le.mp hsk, hsM⟩

/-- **Common-grid bounded simple-holding approximation**: given finitely many signal levels
`S : Finset ℝ`, compact bounds `[l z, u z]` (`z ∈ S`), and a `ℱ.predictable ⊗ ℬ(ℝ)`-measurable
field `φ_hat` bounded in `[l z, u z]` up to horizon `T`, constructs a sequence of common
refining partitions `(n m, τ m)` from `0` to `T` and predictable `[l z, u z]`-valued piecewise
heights `a m j ω z` converging in `L²((timeMeasure T).prod P)` to `φ_hat (·, z)` (`z ∈ S`). -/
theorem exists_common_grid_simpleHolding_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {S : Finset ℝ}
    {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z) {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z)) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ → ℝ),
      (∀ m, τ m 0 = 0) ∧
      (∀ m, τ m (n m) = T) ∧
      (∀ m, Monotone (τ m)) ∧
      (∀ m, StrictMonoOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → ∀ z ∈ S, StronglyMeasurable[ℱ (τ m j)] (fun ω ↦ a m j ω z)) ∧
      (∀ m j, j < n m → ∀ ω, ∀ z ∈ S, a m j ω z ∈ Set.Icc (l z) (u z)) ∧
      ∀ z ∈ S, Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
        simpleHolding (τ m) (n m) (fun j ω ↦ a m j ω z) p.1 p.2 - φ_hat (p, z)) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  classical
  let H_z (z : ↥S) (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ T then φ_hat ((s, ω), z.1) else l z.1
  have hH_pred (z : ↥S) : IsStronglyPredictable ℱ (H_z z) :=
    (@Measurable.piecewise (ℝ≥0 × Ω) ℝ {p : ℝ≥0 × Ω | p.1 ≤ T} (fun p ↦ φ_hat (p, z.1))
      (fun _ ↦ l z.1) ℱ.predictable inferInstance _
      ((measurableSet_Iic (a := T)).preimage ℱ.measurable_fst_predictable)
      (hφ_meas.comp (@Measurable.prodMk (ℝ≥0 × Ω) ℱ.predictable (ℝ≥0 × Ω) ℝ ℱ.predictable
        inferInstance _ _ (@measurable_id (ℝ≥0 × Ω) ℱ.predictable) measurable_const))
      measurable_const).stronglyMeasurable
  have hH_bdd (z : ↥S) (s : ℝ≥0) (ω : Ω) : |H_z z s ω| ≤ max |l z.1| |u z.1| := by
    dsimp only [H_z]; split_ifs with hs
    · exact abs_le_max_abs_of_mem_Icc (hφ_mem s hs ω z.1 z.2)
    · exact le_max_left |l z.1| |u z.1|
  choose n_z τ_z a_z hτz0 hτz_mono haz_sm _ hconv_z using fun z : ↥S ↦
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) (hH_pred z)
      (le_trans (abs_nonneg _) (le_max_left _ _)) (hH_bdd z)
  let d (m : ℕ) : Finset ℝ≥0 := insert 0 (insert T (Finset.univ.biUnion fun z : ↥S ↦
    (Finset.range (n_z z m + 1)).image fun k ↦ min (τ_z z m k) T))
  choose γ hγ_mono hγ_strict hγ_mem hγ_img hγ_min hγ_max using fun m ↦
    Finset.exists_strictMonoOn_Iic_surj (d m) ⟨0, Finset.mem_insert_self _ _⟩
  let n : ℕ → ℕ := fun m ↦ (d m).card - 1
  have hγ0 (m : ℕ) : γ m 0 = 0 :=
    (hγ_min m).trans (le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) bot_le)
  have hγT (m : ℕ) : γ m (n m) = T := by
    rw [hγ_max m]; refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    rcases Finset.mem_insert.mp hx with rfl | hx1; · exact bot_le
    rcases Finset.mem_insert.mp hx1 with rfl | hx2; · exact le_rfl
    rcases Finset.mem_biUnion.mp hx2 with ⟨z, _, hx3⟩
    rcases Finset.mem_image.mp hx3 with ⟨k, _, rfl⟩; exact min_le_right _ _
  let a : ℕ → ℕ → Ω → ℝ → ℝ := fun m j ω z ↦ if hz : z ∈ S then clampIcc (l z) (u z)
    (simpleHolding (τ_z ⟨z, hz⟩ m) (n_z ⟨z, hz⟩ m) (a_z ⟨z, hz⟩ m) (γ m (j + 1)) ω) else 0
  have hstep_le (m : ℕ) (z : ↥S) {j r : ℕ} (hj : j < n m) (hr : r ≤ n_z z m)
      (hlt : τ_z z m r < γ m (j + 1)) : τ_z z m r ≤ γ m j := by
    have hmem : min (τ_z z m r) T ∈ (d m : Set ℝ≥0) := by
      simp only [Finset.mem_coe, d, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range]
      exact Or.inr <| Or.inr ⟨z, Finset.mem_univ z, r, Nat.lt_succ_of_le hr, rfl⟩
    rw [← hγ_img m] at hmem; obtain ⟨i, _, hi⟩ := hmem
    have hltT : τ_z z m r < T := hlt.trans_le (hγT m ▸ hγ_mono m (by omega))
    have hij : i ≤ j :=
      Nat.lt_succ_iff.mp ((hγ_mono m).reflect_lt (by rwa [hi, min_eq_left hltT.le]))
    calc τ_z z m r = min (τ_z z m r) T := (min_eq_left hltT.le).symm
      _ = γ m i := hi.symm
      _ ≤ γ m j := hγ_mono m hij
  have hIoc_equiv (m : ℕ) (z : ↥S) {j : ℕ} (hj : j < n m) {s : ℝ≥0}
      (hs : s ∈ Set.Ioc (γ m j) (γ m (j + 1))) {k : ℕ} (hk : k < n_z z m) :
      s ∈ Set.Ioc (τ_z z m k) (τ_z z m (k + 1)) ↔
        γ m (j + 1) ∈ Set.Ioc (τ_z z m k) (τ_z z m (k + 1)) := by
    refine ⟨fun ⟨hks, hsk1⟩ ↦ ⟨hks.trans_le hs.2, by_contra fun hnot ↦ ?_⟩, fun ⟨hkγ, hγk1⟩ ↦
      ⟨(hstep_le m z hj hk.le hkγ).trans_lt hs.1, hs.2.trans hγk1⟩⟩
    push Not at hnot; exact hs.1.not_ge (hsk1.trans (hstep_le m z hj (by omega) hnot))
  have ha_sm (m j : ℕ) (hj : j < n m) (z : ℝ) (hz : z ∈ S) :
      StronglyMeasurable[ℱ (γ m j)] (fun ω ↦ a m j ω z) := by
    rw [show (fun ω ↦ a m j ω z) = fun ω ↦ clampIcc (l z) (u z) (∑ k ∈ Finset.range
        (n_z ⟨z, hz⟩ m), (Set.Ioc (τ_z ⟨z, hz⟩ m k) (τ_z ⟨z, hz⟩ m (k + 1))).indicator
        (fun _ ↦ a_z ⟨z, hz⟩ m k ω) (γ m (j + 1))) from
      funext fun ω ↦ by simp only [a, hz, ↓reduceDIte, simpleHolding_def]]
    refine (Measurable.sup measurable_const (Measurable.inf measurable_const
      (Finset.measurable_sum _ fun k hk ↦ ?_))).stronglyMeasurable
    by_cases hmem : γ m (j + 1) ∈ Set.Ioc (τ_z ⟨z, hz⟩ m k) (τ_z ⟨z, hz⟩ m (k + 1))
    · simp only [Set.indicator_of_mem hmem]
      exact (haz_sm ⟨z, hz⟩ m k (Finset.mem_range.mp hk)).measurable.mono
        (ℱ.mono (hstep_le m ⟨z, hz⟩ hj (Finset.mem_range.mp hk).le hmem.1)) le_rfl
    · simp only [Set.indicator_of_notMem hmem, measurable_const]
  refine ⟨n, γ, a, hγ0, hγT, hγ_mono, hγ_strict, ha_sm, fun m j _ ω z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [a, hz, ↓reduceDIte]; exact clampIcc_mem (hlu z hz) _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv_z ⟨z, hz⟩ T)
      (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_ae (((((isStronglyPredictable_simpleHolding
      fun j hj ↦ ha_sm m j hj z hz).mono ℱ.predictable_le_prod).sub
      (((hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod
        (le_refl (inferInstance : MeasurableSpace ℝ))) le_rfl).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable)).aestronglyMeasurable)) ?_
    have hae_Ioc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae
        (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_Ioc] with ⟨s, ω⟩ hs
    obtain ⟨j, hj, hsj⟩ := exists_mem_Ioc_grid (hτ0 := hγ0 m) ((hγT m).symm ▸ hs)
    rw [simpleHolding_of_mem_Ioc ((hγ_mono m).monotoneOn _) hj hsj ω]
    have hhold_eq :
        simpleHolding (τ_z ⟨z, hz⟩ m) (n_z ⟨z, hz⟩ m) (a_z ⟨z, hz⟩ m) (γ m (j + 1)) ω =
        simpleHolding (τ_z ⟨z, hz⟩ m) (n_z ⟨z, hz⟩ m) (a_z ⟨z, hz⟩ m) s ω := by
      simp only [simpleHolding_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have heq_iff := hIoc_equiv m ⟨z, hz⟩ hj hsj (Finset.mem_range.mp hk)
      by_cases hs_in : s ∈ Set.Ioc (τ_z ⟨z, hz⟩ m k) (τ_z ⟨z, hz⟩ m (k + 1))
      · rw [Set.indicator_of_mem (heq_iff.mp hs_in), Set.indicator_of_mem hs_in]
      · rw [Set.indicator_of_notMem (mt heq_iff.mpr hs_in), Set.indicator_of_notMem hs_in]
    simp only [a, hz, ↓reduceDIte, hhold_eq, Real.norm_eq_abs,
      show H_z ⟨z, hz⟩ s ω = φ_hat ((s, ω), z) from by simp [H_z, hs.2]]
    exact abs_clampIcc_sub_le (hlu z hz) (hφ_mem s hs.2 ω z hz)

end CommonGridApproximation

/-! ### 2. Predictable Grid Helpers and Step Induction -/

section GridStepInduction

theorem abs_lin_phi_le {c1 c0 lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    |c1 * x + c0| ≤ |c1| * max |lo| |hi| + |c0| :=
  (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact abs_le_max_abs_of_mem_Icc hx)

theorem isStronglyPredictable_lin_phi0 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat) (c1 c0 : ℝ) :
    IsStronglyPredictable ℱ (fun s ω ↦ c1 * φ_hat ((s, ω), 0) + c0) :=
  ((measurable_const.mul (hφ_meas.comp ((@measurable_id (ℝ≥0 × Ω) ℱ.predictable).prodMk
    measurable_const))).add_const _).stronglyMeasurable

theorem isStronglyPredictable_lin_phi0_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat) (c1 c0 : ℝ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then c1 * φ_hat ((s, ω), 0) + c0 else 0) :=
  (@Measurable.piecewise (ℝ≥0 × Ω) ℝ {p : ℝ≥0 × Ω | p.1 ≤ T} (fun p ↦ c1 * φ_hat (p, 0) + c0)
    (fun _ ↦ 0) ℱ.predictable inferInstance _
    ((measurableSet_Iic (a := T)).preimage ℱ.measurable_fst_predictable)
    (isStronglyPredictable_lin_phi0 hφ_meas c1 c0).measurable measurable_const).stronglyMeasurable

theorem measurable_simpleHolding_omega {Ω : Type*} (τ : ℕ → ℝ≥0) (n : ℕ)
    (b : ℕ → Ω → ℝ) (ω : Ω) : Measurable fun s : ℝ≥0 ↦ simpleHolding τ n b s ω := by
  simp_rw [simpleHolding_def]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

theorem integrableOn_Ioc_bound {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s, |f s| ≤ C) (a b : ℝ≥0) : IntegrableOn f (Set.Ioc a b) nnvolume :=
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C
    (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hC s)

theorem stoExp_stopped_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH_lbi : LocallyBrownianIntegrable ℱ P H) : ∀ᵐ ω ∂P,
    hW.stochasticExp H T ω = hW.stochasticExp (fun s ω' ↦ if s ≤ T then H s ω' else 0) T ω := by
  filter_upwards [hW.stoppedProcess_stochasticExp_indist hW_cont hH_lbi
    (isStoppingTime_const ℱ T)] with ω hω
  have hωT := hω T
  rw [stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (T : WithTop ℝ≥0)) (i := T) le_rfl] at hωT
  simpa only [WithTop.coe_le_coe] using hωT

private lemma measurableSet_integrable_real_pv {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : MeasurableSet {ξ : Measure X | Integrable f ξ} := by
  rw [show {ξ : Measure X | Integrable f ξ} = {ξ | ∫⁻ x, ‖f x‖ₑ ∂ξ < ∞} from
    Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hf.stronglyMeasurable.aestronglyMeasurable, h⟩⟩]
  exact measurableSet_lt (Measure.measurable_lintegral hf.eNorm) measurable_const

private lemma measurable_integral_real_pv {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun ξ : Measure X ↦ ∫ x, f x ∂ξ := by
  rw [show (fun ξ : Measure X ↦ ∫ x, f x ∂ξ) = {ξ : Measure X | Integrable f ξ}.indicator
      fun ξ ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂ξ).toReal from funext fun ξ ↦ by
    by_cases hξ : Integrable f ξ
    · rw [Set.indicator_of_mem hξ, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hξ]
    · rw [Set.indicator_of_notMem hξ, integral_undef hξ]]
  exact ((ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
    (ENNReal.measurable_ofReal.comp hf))).sub (ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg)))).indicator
    (measurableSet_integrable_real_pv hf)

private lemma measurable_restrict_set_pv {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable fun ξ : Measure X ↦ ξ.restrict s :=
  Measure.measurable_measure.mpr fun _ hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

theorem tendstoInMeasure_of_tendsto_integral_abs {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Integrable (fun x ↦ f n x - g x) μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  have heq : (fun n ↦ eLpNorm (f n - g) 1 μ) = fun n ↦ ENNReal.ofReal (∫ x, |f n x - g x| ∂μ) :=
    funext fun n ↦ by
      change eLpNorm (fun x ↦ f n x - g x) 1 μ = _
      rw [eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hf n)]; rfl
  simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hL1

theorem young_rpow_three_halves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) ^ (3 / 2 : ℝ) ≤ a ^ 3 + b ^ 3 := by
  rw [Real.mul_rpow ha hb]
  have h2 := two_mul_le_add_sq (a ^ (3 / 2 : ℝ)) (b ^ (3 / 2 : ℝ))
  have ha3 : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
    rw [← Real.rpow_natCast (a ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ha]; norm_num
  have hb3 : (b ^ (3 / 2 : ℝ)) ^ 2 = b ^ 3 := by
    rw [← Real.rpow_natCast (b ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hb]; norm_num
  nlinarith [mul_nonneg (Real.rpow_nonneg ha (3 / 2 : ℝ)) (Real.rpow_nonneg hb (3 / 2 : ℝ))]

theorem pow_three_prod_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) :
    (∏ k : ι, x k) ^ 3 ≤ 1 + ∑ k : ι, (x k) ^ (3 * Fintype.card ι) := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ x hne
    have hpow : (∏ k : ι, x k) ^ 3 ≤ (x k₀) ^ (3 * Fintype.card ι) :=
      (pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦ hx k)
        ((Finset.prod_le_prod₀ (fun k _ ↦ hx k) fun k _ ↦ hk₀ k (Finset.mem_univ k)).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ])) 3).trans_eq (by rw [← pow_mul, mul_comm])
    exact hpow.trans <| (Finset.single_le_sum (fun k _ ↦ pow_nonneg (hx k) _)
      (Finset.mem_univ k₀)).trans (le_add_of_nonneg_left zero_le_one)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

theorem gridExponential_pow_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0}
    {θ : ℕ → Ω → ℝ} {K : ℝ} (hτ : Monotone τ) (n M : ℕ) (ω : Ω)
    (hθK : ∀ j ∈ range n, |θ j ω| ≤ K) :
    gridExponential τ θ W n ω ^ M ≤ gridExponential τ (fun j ω' ↦ (M : ℝ) * θ j ω') W n ω *
      Real.exp (((M : ℝ) ^ 2 - M) / 2 * K ^ 2 * ((τ n : ℝ) - τ 0)) := by
  have hpow : gridExponential τ θ W n ω ^ M =
      gridExponential τ (fun j ω' ↦ (M : ℝ) * θ j ω') W n ω *
      Real.exp (∑ j ∈ range n, ((M : ℝ) ^ 2 - M) / 2 * θ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)) := by
    rw [gridExponential_def, gridExponential_def, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (gridExponential_pos _ _ _ _ _).le
  have hM2 : (0 : ℝ) ≤ ((M : ℝ) ^ 2 - M) / 2 := by
    rcases M with _ | k; · norm_num
    · have : (1 : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
      nlinarith
  calc ∑ j ∈ range n, ((M : ℝ) ^ 2 - M) / 2 * θ j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)
      ≤ ∑ j ∈ range n, ((M : ℝ) ^ 2 - M) / 2 * K ^ 2 * ((τ (j + 1) : ℝ) - τ j) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((hθK j hj).trans (le_abs_self K))) hM2)
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ j))))
    _ = ((M : ℝ) ^ 2 - M) / 2 * K ^ 2 * ((τ n : ℝ) - τ 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ (τ i : ℝ))]

theorem exists_subseq_ae_tendsto_finset {α κ E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [PseudoEMetricSpace E] (s : Finset κ) {f : κ → ℕ → α → E} {g : κ → α → E}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (g i)) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ i ∈ s, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f i (ψ m) x) atTop (𝓝 (g i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨ψ₀, hψ₀, hs_ae⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨φ, hφ, ha_ae⟩ :=
      ((hf a (Finset.mem_insert_self a s)).comp hψ₀.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ψ₀ ∘ φ, hψ₀.comp hφ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_ae
    · exact (hs_ae i his).mono fun x hx ↦ hx.comp hφ.tendsto_atTop

private lemma measurable_piecewise_finset {X E : Type*} [MeasurableSpace E]
    [mX : MeasurableSpace X] {S : Finset ℝ} {ζ : E → ℝ} (hζ : Measurable ζ)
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

theorem measurable_log_g_comp {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ}
    (hζS : ∀ e, ζ e ∈ S) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z)))
    {f : ℝ → (ℝ≥0 × Ω) → ℝ} (hf : ∀ z ∈ S, Measurable[ℱ.predictable] (f z)) :
    Measurable[ℱ.predictable.prod inferInstance] fun q : (ℝ≥0 × Ω) × E ↦
      Real.log (g_pt (ζ q.2) (f (ζ q.2) q.1) q.2) :=
  @Measurable.comp _ _ _ (ℱ.predictable.prod inferInstance) _ _ _ _ Real.measurable_log <|
    measurable_piecewise_finset (mX := ℱ.predictable.prod inferInstance) hζ_meas hζS Prod.snd
      (@measurable_snd (ℝ≥0 × Ω) E ℱ.predictable inferInstance)
      (F := fun z (q' : (ℝ≥0 × Ω) × E) ↦ g_pt z (f z q'.1) q'.2) fun z hz ↦
      @Measurable.comp _ _ _ (ℱ.predictable.prod inferInstance) _ _ _ _ (hg_meas z hz)
        (@Measurable.prodMk ((ℝ≥0 × Ω) × E) (ℱ.predictable.prod inferInstance) ℝ E _ _ _ _
          (@Measurable.comp ((ℝ≥0 × Ω) × E) (ℝ≥0 × Ω) ℝ (ℱ.predictable.prod inferInstance)
            ℱ.predictable _ _ _ (hf z hz)
            (@measurable_fst (ℝ≥0 × Ω) E ℱ.predictable inferInstance))
          (@measurable_snd (ℝ≥0 × Ω) E ℱ.predictable inferInstance))

theorem measurable_log_g_sh_omega {Ω E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) {n : ℕ} {τ : ℕ → ℝ≥0}
    (a : ℕ → Ω → ℝ → ℝ) (ω : Ω) : Measurable fun p : ℝ≥0 × E ↦
      Real.log (g_pt (ζ p.2) (simpleHolding τ n (fun j ω' ↦ a j ω' (ζ p.2)) p.1 ω) p.2) :=
  Real.measurable_log.comp <| measurable_piecewise_finset hζ_meas hζS Prod.snd measurable_snd
    (F := fun z (p : ℝ≥0 × E) ↦ g_pt z (simpleHolding τ n (fun j ω' ↦ a j ω' z) p.1 ω) p.2)
    fun z hz ↦ (hg_meas z hz).comp
      ((measurable_simpleHolding_omega τ n _ ω).comp measurable_fst |>.prodMk measurable_snd)

/-- Evaluate `g_pt (ζ e) (v (ζ e)) e` on signal-vector inputs `v : ↥S → ℝ`. -/
def jumpEval {E : Type*} (ζ : E → ℝ) (S : Finset ℝ) (hζS : ∀ e, ζ e ∈ S)
    (g_pt : ℝ → ℝ → E → ℝ) (v : ↥S → ℝ) (e : E) : ℝ := g_pt (ζ e) (v ⟨ζ e, hζS e⟩) e

@[simp]
theorem jumpEval_apply {E : Type*} (ζ : E → ℝ) (S : Finset ℝ) (hζS : ∀ e, ζ e ∈ S)
    (g_pt : ℝ → ℝ → E → ℝ) (v : ↥S → ℝ) (e : E) :
    jumpEval ζ S hζS g_pt v e = g_pt (ζ e) (v ⟨ζ e, hζS e⟩) e := by rfl

private lemma measurable_jumpEval {E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) :
    Measurable (Function.uncurry (jumpEval ζ S hζS g_pt)) := by
  rw [show Function.uncurry (jumpEval ζ S hζS g_pt) = fun q ↦ (fun z (p : (↥S → ℝ) × E) ↦
      if hz : z ∈ S then g_pt z (p.1 ⟨z, hz⟩) p.2 else 0) (ζ q.2) q from by
    ext ⟨v, e⟩; simp [jumpEval, hζS e]]
  exact measurable_piecewise_finset hζ_meas hζS Prod.snd measurable_snd
    (F := fun z (p : (↥S → ℝ) × E) ↦ if hz : z ∈ S then g_pt z (p.1 ⟨z, hz⟩) p.2 else 0)
    fun z hz ↦ by
      simp only [hz, ↓reduceDIte]
      exact (hg_meas z hz).comp (f := fun p : (↥S → ℝ) × E ↦ (p.1 ⟨z, hz⟩, p.2))
        (((measurable_pi_apply (⟨z, hz⟩ : ↥S)).comp measurable_fst).prodMk measurable_snd)

/-- Measurable Poisson jump-log integral evaluated over a measure `ξ` whenever `L_bound` is
`ξ`-integrable. -/
def poissonLogMap {E : Type*} [MeasurableSpace E] (ζ : E → ℝ) (S : Finset ℝ)
    (hζS : ∀ e, ζ e ∈ S) (g_pt : ℝ → ℝ → E → ℝ) (L_bound : E → ℝ)
    (v : ↥S → ℝ) (ξ : Measure (ℝ≥0 × E)) : ℝ := by
  classical
  exact if ξ ∈ {ξ : Measure (ℝ≥0 × E) | Integrable (fun p : ℝ≥0 × E ↦ L_bound p.2) ξ}
    then ∫ p, Real.log (jumpEval ζ S hζS g_pt v p.2) ∂ξ else 0

private lemma poissonLogMap_of_mem {E : Type*} [MeasurableSpace E] {ζ : E → ℝ} {S : Finset ℝ}
    {hζS : ∀ e, ζ e ∈ S} {g_pt : ℝ → ℝ → E → ℝ} {L_bound : E → ℝ} {v : ↥S → ℝ}
    {ξ : Measure (ℝ≥0 × E)} (h : Integrable (fun p : ℝ≥0 × E ↦ L_bound p.2) ξ) :
    poissonLogMap ζ S hζS g_pt L_bound v ξ = ∫ p, Real.log (jumpEval ζ S hζS g_pt v p.2) ∂ξ := by
  classical
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h (by simpa using h')

private lemma measurable_poissonLogMap_apply {E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) {L_bound : E → ℝ}
    (hL_meas : Measurable L_bound) (v : ↥S → ℝ) :
    Measurable (poissonLogMap ζ S hζS g_pt L_bound v) := by
  classical
  exact (measurable_integral_real_pv (Real.measurable_log.comp
    ((measurable_jumpEval hζ_meas hζS hg_meas).comp
      (measurable_const.prodMk measurable_snd)))).ite
    (measurableSet_integrable_real_pv (hL_meas.comp measurable_snd)) measurable_const

private lemma measurable_poissonLogMap {E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) {δ' : ℝ} (hδ' : 0 < δ')
    {L_bound : E → ℝ} (hL_meas : Measurable L_bound)
    (hg_bd : ∀ e, ∀ z ∈ S, ∀ φ, δ' ≤ g_pt z φ e ∧ |Real.log (g_pt z φ e)| ≤ L_bound e)
    (hg_cont : ∀ e, ∀ z ∈ S, Continuous (fun φ ↦ g_pt z φ e)) :
    Measurable (Function.uncurry (poissonLogMap ζ S hζS g_pt L_bound)) := by
  classical
  let q_n (n : ℕ) (v : ↥S → ℝ) : ↥S → ℤ := fun z ↦ Int.floor ((2 : ℝ) ^ n * v z)
  let r_n (n : ℕ) (k : ↥S → ℤ) : ↥S → ℝ := fun z ↦ (k z : ℝ) / (2 : ℝ) ^ n
  let F_n (n : ℕ) (q : (↥S → ℝ) × Measure (ℝ≥0 × E)) : ℝ :=
    poissonLogMap ζ S hζS g_pt L_bound (r_n n (q_n n q.1)) q.2
  have hF_disc (n : ℕ) : Measurable
      (Function.uncurry fun k : ↥S → ℤ ↦ poissonLogMap ζ S hζS g_pt L_bound (r_n n k)) := by
    intro A hA
    rw [show Function.uncurry (fun k ↦ poissonLogMap ζ S hζS g_pt L_bound (r_n n k)) ⁻¹' A =
        ⋃ k : ↥S → ℤ, ({k} ×ˢ (poissonLogMap ζ S hζS g_pt L_bound (r_n n k) ⁻¹' A)) from
      by ext ⟨k, ξ⟩; simp]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_singleton k).prod
      ((measurable_poissonLogMap_apply hζ_meas hζS hg_meas hL_meas (r_n n k)) hA)
  have hqn (n : ℕ) : Measurable (q_n n) := measurable_pi_iff.mpr fun z ↦
    Int.floor_mono.measurable.comp
      ((measurable_const.mul (measurable_pi_apply z)) :
        Measurable fun v : ↥S → ℝ ↦ (2 : ℝ) ^ n * v z)
  refine measurable_of_tendsto_metrizable (f := F_n) (fun n ↦ (hF_disc n).comp
    (((hqn n).comp measurable_fst).prodMk measurable_snd)) (tendsto_pi_nhds.mpr fun ⟨v, ξ⟩ ↦ ?_)
  by_cases hξ : Integrable (fun p : ℝ≥0 × E ↦ L_bound p.2) ξ
  · have hrn_tend (z : ↥S) : Tendsto (fun n ↦ r_n n (q_n n v) z) atTop (𝓝 (v z)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
          Tendsto (fun n ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl1 := Int.floor_le ((2 : ℝ) ^ n * v z)
      have hfl2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * v z)
      have hhi : r_n n (q_n n v) z ≤ v z := (div_le_iff₀ h2pos).mpr (by linarith)
      have hlo : v z - (2⁻¹ : ℝ) ^ n ≤ r_n n (q_n n v) z := by
        dsimp only [r_n]; rw [le_div_iff₀ h2pos, sub_mul, inv_pow, inv_mul_cancel₀ h2pos.ne']
        linarith
      rw [Real.norm_eq_abs, abs_sub_le_iff]; constructor <;> linarith
    simpa only [F_n, Function.uncurry, poissonLogMap_of_mem hξ, jumpEval] using
      tendsto_integral_of_dominated_convergence (fun p : ℝ≥0 × E ↦ L_bound p.2)
        (F := fun n (p : ℝ≥0 × E) ↦ Real.log (jumpEval ζ S hζS g_pt (r_n n (q_n n v)) p.2))
        (fun n ↦ (Real.measurable_log.comp ((measurable_jumpEval hζ_meas hζS hg_meas).comp
          ((measurable_const : Measurable fun _ : ℝ≥0 × E ↦ r_n n (q_n n v)).prodMk
            measurable_snd))).stronglyMeasurable.aestronglyMeasurable)
        hξ (fun _ ↦ .of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact (hg_bd p.2 (ζ p.2) (hζS p.2) _).2)
        (.of_forall fun p ↦ (Real.continuousAt_log (hδ'.trans_le
            (hg_bd p.2 (ζ p.2) (hζS p.2) _).1).ne').tendsto.comp
          ((hg_cont p.2 (ζ p.2) (hζS p.2)).tendsto _ |>.comp (hrn_tend ⟨ζ p.2, hζS p.2⟩)))
  · simpa only [F_n, Function.uncurry, poissonLogMap, Set.mem_ofPred_eq,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hξ] using tendsto_const_nhds

private lemma continuous_drift_excess {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ}
    (h0S : (0 : ℝ) ∈ S) (hζS : ∀ e, ζ e ∈ S) {drift0_c : ℝ → ℝ}
    (hdrift0_cont : Continuous drift0_c) {g_pt : ℝ → ℝ → E → ℝ}
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) {M_maj : E → ℝ}
    (hM_int : Integrable M_maj ν)
    (hg_bd : ∀ e, ∀ z ∈ S, ∀ φ, 0 ≤ g_pt z φ e ∧ g_pt z φ e ≤ M_maj e)
    (hg_cont : ∀ e, ∀ z ∈ S, Continuous (fun φ ↦ g_pt z φ e)) :
    Continuous fun v : ↥S → ℝ ↦
      drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν :=
  (hdrift0_cont.comp (continuous_apply (⟨0, h0S⟩ : ↥S))).add <|
    continuous_of_dominated (bound := fun e ↦ M_maj e + 1)
      (fun _ ↦ (((measurable_jumpEval hζ_meas hζS hg_meas).comp
        (measurable_const.prodMk measurable_id)).sub measurable_const).stronglyMeasurable
        |>.aestronglyMeasurable)
      (fun v ↦ .of_forall fun e ↦ by
        obtain ⟨h0, hM⟩ := hg_bd e (ζ e) (hζS e) (v ⟨ζ e, hζS e⟩)
        dsimp only [jumpEval] at h0 hM ⊢
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩)
      (hM_int.add (integrable_const 1)) (.of_forall fun e ↦ Continuous.sub
        ((hg_cont e (ζ e) (hζS e)).comp (continuous_apply (⟨ζ e, hζS e⟩ : ↥S))) continuous_const)

theorem setIntegral_simpleHolding_comp {Ω : Type*} {n : ℕ} {τ : ℕ → ℝ≥0}
    (hτ0 : τ 0 = 0) (hτ_mono : Monotone τ) (b : ℕ → Ω → ℝ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (ω : Ω) :
    ∀ k ≤ n, ∫ s in Set.Ioc 0 (τ k), f (simpleHolding τ n b s ω) ∂nnvolume =
      ∑ j ∈ range k, ((τ (j + 1) : ℝ) - τ j) * f (b j ω) := by
  intro k hk; induction k with
  | zero => simp [hτ0]
  | succ k ih =>
    have hint (u : ℝ≥0) : IntegrableOn (fun s ↦ f (simpleHolding τ n b s ω)) (Set.Ioc 0 u)
        nnvolume := integrableOn_Ioc_bound (hf_meas.comp (measurable_simpleHolding_omega τ n b ω))
      (fun _ ↦ hC _) 0 u
    rw [← Set.Ioc_union_Ioc_eq_Ioc (hτ0 ▸ hτ_mono (Nat.zero_le k)) (hτ_mono (Nat.le_succ k)),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint (τ k)) ((hint (τ (k + 1))).mono_set
          (Set.Ioc_subset_Ioc_left (hτ0 ▸ hτ_mono (Nat.zero_le k)))),
      ih (Nat.le_of_lt hk), Finset.sum_range_succ, setIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ by rw [simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) hk hs ω]),
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (hτ_mono (Nat.le_succ k))]

theorem setIntegral_poisson_log_simpleHolding {Ω E : Type*} [MeasurableSpace E]
    (N : Ω → Measure (ℝ≥0 × E)) {ζ : E → ℝ} {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S)
    {g_pt : ℝ → ℝ → E → ℝ} {L_bound : E → ℝ}
    (hg_bd : ∀ e, ∀ z ∈ S, ∀ φ, |Real.log (g_pt z φ e)| ≤ L_bound e)
    (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z))) (hζ_meas : Measurable ζ)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ0 : τ 0 = 0) (hτ_mono : Monotone τ) (a : ℕ → Ω → ℝ → ℝ)
    {ω : Ω} (hN_int : IntegrableOn (fun p : ℝ≥0 × E ↦ L_bound p.2)
      (Set.Ioc 0 (τ n) ×ˢ Set.univ) (N ω)) :
    ∀ k ≤ n, (∑ j ∈ range k, poissonLogMap ζ S hζS g_pt L_bound (fun z : ↥S ↦ a j ω z.1)
        ((N ω).restrict (Set.Ioc (τ j) (τ (j + 1)) ×ˢ Set.univ))) =
      ∫ p in Set.Ioc 0 (τ k) ×ˢ Set.univ, Real.log
        (g_pt (ζ p.2) (simpleHolding τ n (fun j ω' ↦ a j ω' (ζ p.2)) p.1 ω) p.2) ∂(N ω) := by
  have hmem {u v : ℝ≥0} (h0u : 0 ≤ u) (hvn : v ≤ τ n) :=
    hN_int.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc h0u hvn) Set.Subset.rfl)
  have hm_sh := measurable_log_g_sh_omega hζ_meas hζS hg_meas (n := n) (τ := τ) a ω
  intro k hk; induction k with
  | zero => simp [hτ0]
  | succ k ih =>
    have hint_sub {u v : ℝ≥0} (h0u : 0 ≤ u) (hvn : v ≤ τ n) :=
      (hmem h0u hvn).mono' hm_sh.stronglyMeasurable.aestronglyMeasurable.restrict
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bd p.2 (ζ p.2) (hζS p.2) _)
    rw [Finset.sum_range_succ, ih (Nat.le_of_lt hk),
      ← show (Set.Ioc 0 (τ k) ×ˢ (Set.univ : Set E)) ∪ (Set.Ioc (τ k) (τ (k + 1)) ×ˢ Set.univ) =
        Set.Ioc 0 (τ (k + 1)) ×ˢ Set.univ from by
          rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (hτ0 ▸ hτ_mono (Nat.zero_le k))
            (hτ_mono (Nat.le_succ k))],
      setIntegral_union (Set.disjoint_prod.mpr (.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl)))
        (measurableSet_Ioc.prod MeasurableSet.univ)
        (hint_sub bot_le (hτ_mono (Nat.le_of_lt hk))) (hint_sub bot_le (hτ_mono hk))]
    congr 1; rw [poissonLogMap_of_mem (hmem bot_le (hτ_mono hk))]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
    dsimp only [jumpEval]; rw [simpleHolding_of_mem_Ioc (hτ_mono.monotoneOn _) hk hp.1 ω]

private lemma step_expectation_unit {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P) {s t : ℝ≥0} (hst : s ≤ t) {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S) (hζS : ∀ e, ζ e ∈ S)
    {g_pt : ℝ → ℝ → E → ℝ} (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z)))
    {δ' : ℝ} (hδ' : 0 < δ') {M_maj L_bound : E → ℝ} (hM_int : Integrable M_maj ν)
    (hL_meas : Measurable L_bound) (hL_int : Integrable L_bound ν)
    (hg_bd : ∀ e, ∀ z ∈ S, ∀ φ, δ' ≤ g_pt z φ e ∧ g_pt z φ e ≤ M_maj e ∧
      |Real.log (g_pt z φ e)| ≤ L_bound e) (c_lin c_const : ι → ℝ) (v : ↥S → ℝ) :
    let θ : ι → ℝ := fun k ↦ c_lin k * v ⟨0, h0S⟩ + c_const k
    let fB : Ω → ℝ := fun ω ↦ ∏ k : ι, Real.exp
      (θ k * (B k t ω - B k s ω) - (θ k) ^ 2 * ((t : ℝ) - s) / 2)
    let fN : Ω → ℝ := fun ω ↦ Real.exp
      (poissonLogMap ζ S hζS g_pt L_bound v ((N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) -
        ((t : ℝ) - s) * ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν)
    Integrable (fun ω ↦ fB ω * fN ω) P ∧ ∫ ω, fB ω * fN ω ∂P = 1 := by
  intro θ fB fN; have := hB.isProbabilityMeasure
  let τ₂ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then s else t
  have hτ₂ : Monotone τ₂ := monotone_nat_of_le_succ fun i ↦ by cases i <;> simp [τ₂, hst]
  have hW_coord (k : ι) : Integrable (fun ω ↦ Real.exp
      (θ k * (B k t ω - B k s ω) - (θ k) ^ 2 * ((t : ℝ) - s) / 2)) P ∧
      ∫ ω, Real.exp (θ k * (B k t ω - B k s ω) - (θ k) ^ 2 * ((t : ℝ) - s) / 2) ∂P = 1 := by
    rw [show (fun ω ↦ Real.exp (θ k * (B k t ω - B k s ω) - (θ k) ^ 2 * ((t : ℝ) - s) / 2)) =
        gridExponential τ₂ (fun _ _ ↦ θ k) (B k) 1 from funext fun ω ↦ by
      rw [gridExponential_def, Finset.sum_range_one]; rfl]
    exact ⟨(hB.coord_isFilteredPreBrownianReal k).integrable_gridExponential hτ₂
        (fun _ ↦ measurable_const) (fun _ ↦ .of_forall fun _ ↦ le_rfl) 1,
      (hB.coord_isFilteredPreBrownianReal k).integral_gridExponential hτ₂
        (fun _ ↦ measurable_const) (fun _ ↦ .of_forall fun _ ↦ le_rfl) 1⟩
  have hB_meas (k : ι) :
      Measurable fun ω ↦ θ k * (B k t ω - B k s ω) - (θ k) ^ 2 * ((t : ℝ) - s) / 2 :=
    (measurable_const.mul ((((hB.coord_isFilteredPreBrownianReal k).adapted t).mono (ℱ.le t)
      le_rfl).sub (((hB.coord_isFilteredPreBrownianReal k).adapted s).mono (ℱ.le s)
      le_rfl))).sub_const _
  have h_ind_sub := ((isFilteredIndepPreBrownian_iff.mp hB).2.2.2 hst).1
  have hfB_int : Integrable fB P := by
    rw [show fB = fun ω ↦ Real.exp ((1 : ℝ) * (∑ k ∈ Finset.univ, ((fun x ↦ θ k * x -
        (θ k) ^ 2 * ((t : ℝ) - s) / 2) ∘ fun ω' ↦ B k t ω' - B k s ω')) ω) from funext fun ω ↦ by
      simp only [fB, one_mul, Finset.sum_apply, Function.comp_apply, Real.exp_sum]]
    exact (h_ind_sub.comp (fun k x ↦ θ k * x - (θ k) ^ 2 * ((t : ℝ) - s) / 2)
      (fun k ↦ (measurable_const.mul measurable_id).sub_const _)).integrable_exp_mul_sum
      (t := (1 : ℝ)) (s := Finset.univ) hB_meas fun k _ ↦ by simpa using (hW_coord k).1
  have hfB_eq : ∫ ω, fB ω ∂P = 1 := by
    have h_ind_exp : iIndepFun (fun k ω ↦ Real.exp (θ k * (B k t ω - B k s ω) -
        (θ k) ^ 2 * ((t : ℝ) - s) / 2)) P := h_ind_sub.comp (fun k x ↦
      Real.exp (θ k * x - (θ k) ^ 2 * ((t : ℝ) - s) / 2)) fun k ↦
        Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).sub_const _)
    change ∫ ω, ∏ k : ι, _ ∂P = 1
    rw [h_ind_exp.integral_fun_prod_eq_prod_integral fun k ↦
      (Real.continuous_exp.measurable.comp (hB_meas k)).stronglyMeasurable.aestronglyMeasurable]
    exact Finset.prod_eq_one fun k _ ↦ (hW_coord k).2
  let Bst : Set (ℝ≥0 × E) := Set.Ioc s t ×ˢ Set.univ
  have hBst : MeasurableSet Bst := measurableSet_Ioc.prod MeasurableSet.univ
  have hBst_fin : (nnvolume.prod ν) Bst < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)
  let gv : E → ℝ := jumpEval ζ S hζS g_pt v
  have hgv_meas : Measurable gv :=
    (measurable_jumpEval hζ_meas hζS hg_meas).comp (measurable_const.prodMk measurable_id)
  have hgv_int : Integrable (fun e ↦ gv e - 1) ν := (hM_int.add (integrable_const 1)).mono'
    (hgv_meas.sub measurable_const).stronglyMeasurable.aestronglyMeasurable (.of_forall fun e ↦ by
      obtain ⟨h0, hM, _⟩ := hg_bd e (ζ e) (hζS e) (v ⟨ζ e, hζS e⟩)
      dsimp only [gv, jumpEval, Pi.add_apply] at h0 hM ⊢
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩)
  have hgv_int_on : IntegrableOn (fun p : ℝ≥0 × E ↦ gv p.2 - 1) Bst (nnvolume.prod ν) := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hgv_int
  have hcomp_eq : ∫ p in Bst, (gv p.2 - 1) ∂(nnvolume.prod ν) =
      ((t : ℝ) - s) * ∫ e, (gv e - 1) ∂ν := by
    have hprod := setIntegral_prod_mul (μ := nnvolume) (ν := ν) (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (fun e ↦ gv e - 1) (Set.Ioc s t) Set.univ
    simp only [one_mul, Measure.restrict_univ] at hprod
    rw [hprod, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hst]
  obtain ⟨_, hPexp_int, hPexp_eq⟩ := integral_exp_setIntegral_log_poisson hN hBst hBst_fin
    (hgv_meas.comp measurable_snd) (fun p _ ↦ hδ'.trans_le (hg_bd p.2 (ζ p.2) (hζS p.2) _).1)
    hgv_int_on
  let Ccomp : ℝ := ((t : ℝ) - s) * ∫ e, (gv e - 1) ∂ν
  have hfN_eq : fN =ᵐ[P] fun ω ↦
      Real.exp (-Ccomp) * Real.exp (∫ p in Bst, Real.log (gv p.2) ∂(N ω)) := by
    filter_upwards [ae_integrableOn_L_bound_poisson hN hN_indep (s := s) (t := t) hL_meas hL_int]
      with ω hω
    dsimp only [fN, Ccomp]; rw [poissonLogMap_of_mem hω, sub_eq_add_neg, Real.exp_add, mul_comm]
  have hfN_int := (hPexp_int.const_mul (Real.exp (-Ccomp))).congr hfN_eq.symm
  have hfN_mean : ∫ ω, fN ω ∂P = 1 := by
    dsimp only [Function.comp_def] at hPexp_eq
    rw [integral_congr_ae hfN_eq, integral_const_mul, hPexp_eq, hcomp_eq, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero]
  have hmB : Measurable fun w : ι → ℝ≥0 → ℝ ↦
      ∏ k : ι, Real.exp (θ k * (w k t - w k s) - (θ k) ^ 2 * ((t : ℝ) - s) / 2) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ Real.continuous_exp.measurable.comp
      (((((measurable_pi_apply t).comp (measurable_pi_apply k :
        Measurable fun w : ι → ℝ≥0 → ℝ ↦ w k)).sub ((measurable_pi_apply s).comp
        (measurable_pi_apply k : Measurable fun w : ι → ℝ≥0 → ℝ ↦ w k))).const_mul (θ k)).sub_const
        _)
  have hind_BN : IndepFun fB fN P := h_indep_BN.comp hmB (Real.continuous_exp.measurable.comp
    (((measurable_poissonLogMap_apply hζ_meas hζS hg_meas hL_meas v).comp
      (measurable_restrict_set_pv hBst)).sub_const Ccomp))
  exact ⟨hind_BN.integrable_mul hfB_int hfN_int, by
    rw [hind_BN.integral_fun_mul_eq_mul_integral hfB_int.aestronglyMeasurable
      hfN_int.aestronglyMeasurable, hfB_eq, hfN_mean, mul_one]⟩

/-- Discrete induction on a finite partition proving `E[gridV m] ≤ V₀` along predictable bounded
simple-holding strategies. -/
theorem grid_step_ind {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P) (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep
      ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance))
      (ℱ s) P) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} {drift0_c : ℝ → ℝ} (hdrift0_cont : Continuous drift0_c)
    {g_pt : ℝ → ℝ → E → ℝ} (hg_meas : ∀ z ∈ S, Measurable (Function.uncurry (g_pt z)))
    {δ' : ℝ} (hδ' : 0 < δ') {M_maj L_bound : E → ℝ} (hM_int : Integrable M_maj ν)
    (hL_meas : Measurable L_bound) (hL_int : Integrable L_bound ν)
    (hg_bd : ∀ e, ∀ z ∈ S, ∀ φ, δ' ≤ g_pt z φ e ∧ g_pt z φ e ≤ M_maj e ∧
      |Real.log (g_pt z φ e)| ≤ L_bound e)
    (hg_cont : ∀ e, ∀ z ∈ S, Continuous (fun φ ↦ g_pt z φ e))
    (c_lin c_const : ι → ℝ) {N_len : ℕ} {γ : ℕ → ℝ≥0} (hγ_mono : Monotone γ) {a : ℕ → Ω → ℝ → ℝ}
    (ha_sm : ∀ j < N_len, ∀ z ∈ S, StronglyMeasurable[ℱ (γ j)] (fun ω ↦ a j ω z))
    (ha_mem : ∀ j < N_len, ∀ ω, ∀ z ∈ S, a j ω z ∈ Set.Icc (l z) (u z)) {V₀ K_drift : ℝ}
    (hSign : (0 ≤ V₀ ∧ ∀ v : ↥S → ℝ, (∀ z, v z ∈ Set.Icc (l z.1) (u z.1)) →
        drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν ≤ 0) ∨
      (V₀ ≤ 0 ∧ 0 ≤ K_drift ∧ ∀ v : ↥S → ℝ, (∀ z, v z ∈ Set.Icc (l z.1) (u z.1)) →
        drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν ∈ Set.Icc 0 K_drift)) :
    let drift_ex (v : ↥S → ℝ) : ℝ :=
      drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν
    let M_step (j : ℕ) (ω : Ω) : ℝ :=
      (∏ k : ι, Real.exp ((c_lin k * a j ω 0 + c_const k) * (B k (γ (j + 1)) ω - B k (γ j) ω) -
        (c_lin k * a j ω 0 + c_const k) ^ 2 * ((γ (j + 1) : ℝ) - γ j) / 2)) *
      Real.exp (poissonLogMap ζ S hζS g_pt L_bound (fun z : ↥S ↦ a j ω z.1)
          ((N ω).restrict (Set.Ioc (γ j) (γ (j + 1)) ×ˢ Set.univ)) -
        ((γ (j + 1) : ℝ) - γ j) * ∫ e, (jumpEval ζ S hζS g_pt (fun z : ↥S ↦ a j ω z.1) e - 1) ∂ν)
    let gridV (m : ℕ) (ω : Ω) : ℝ := V₀ * ∏ j ∈ range m,
      Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex (fun z : ↥S ↦ a j ω z.1)) * M_step j ω
    ∀ m ≤ N_len, Measurable[ℱ (γ m)] (gridV m) ∧
      ((0 ≤ V₀ → ∀ ω, 0 ≤ gridV m ω) ∧ (V₀ ≤ 0 → ∀ ω, gridV m ω ≤ 0)) ∧
      Integrable (gridV m) P ∧ ∫ ω, gridV m ω ∂P ≤ V₀ := by
  intro drift_ex M_step gridV m hm; have := hB.isProbabilityMeasure
  have hdrift_cont := continuous_drift_excess hζ_meas h0S hζS hdrift0_cont hg_meas hM_int
    (fun e z hz φ ↦ ⟨hδ'.le.trans (hg_bd e z hz φ).1, (hg_bd e z hz φ).2.1⟩) hg_cont
  have hjmp_cont : Continuous fun v : ↥S → ℝ ↦ ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν :=
    (show (fun v : ↥S → ℝ ↦ ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν) = fun v ↦
        drift_ex v - drift0_c (v ⟨0, h0S⟩) from by ext v; dsimp [drift_ex]; ring) ▸
      hdrift_cont.sub (hdrift0_cont.comp (continuous_apply (⟨0, h0S⟩ : ↥S)))
  have hm_log_poi := measurable_poissonLogMap hζ_meas hζS hg_meas hδ' hL_meas
    (fun e z hz φ ↦ ⟨(hg_bd e z hz φ).1, (hg_bd e z hz φ).2.2⟩) hg_cont
  induction m with
  | zero =>
    rw [show gridV 0 = fun _ ↦ V₀ from funext fun _ ↦ by simp [gridV]]
    exact ⟨@measurable_const ℝ Ω _ (ℱ (γ 0)) V₀, ⟨fun h _ ↦ h, fun h _ ↦ h⟩, integrable_const V₀,
      by rw [integral_const, probReal_univ, one_smul]⟩
  | succ j ih =>
    have hj : j < N_len := Nat.lt_of_succ_le hm
    obtain ⟨ih_meas, ⟨ih_pos, ih_neg⟩, ih_int, ih_le⟩ := ih (Nat.le_of_lt hj)
    have hdt_nn : 0 ≤ (γ (j + 1) : ℝ) - γ j :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hγ_mono (Nat.le_succ j)))
    let v_j (ω : Ω) : ↥S → ℝ := fun z ↦ a j ω z.1
    have hvj_meas : Measurable[ℱ (γ j)] v_j := @measurable_pi_iff Ω (↥S) (fun _ ↦ ℝ) (ℱ (γ j)) _
      v_j |>.mpr fun z ↦ (ha_sm j hj z.1 z.2).measurable
    let X : Ω → ℝ × (↥S → ℝ) := fun ω ↦ (gridV j ω, v_j ω)
    have hX_meas : Measurable[ℱ (γ j)] X := @Measurable.prodMk Ω (ℱ (γ j)) ℝ (↥S → ℝ)
      inferInstance inferInstance _ _ ih_meas hvj_meas
    let B_inc (ω : Ω) (k : ι) : ℝ := B k (γ (j + 1)) ω - B k (γ j) ω
    let N_inc (ω : Ω) := (N ω).restrict (Set.Ioc (γ j) (γ (j + 1)) ×ˢ Set.univ)
    let Y : Ω → (ι → ℝ) × Measure (ℝ≥0 × E) := fun ω ↦ (B_inc ω, N_inc ω)
    have hYB1 : Measurable[ℱ (γ (j + 1))] B_inc :=
      @measurable_pi_iff Ω ι (fun _ ↦ ℝ) (ℱ (γ (j + 1))) _ B_inc |>.mpr fun k ↦
        ((hB.coord_isFilteredPreBrownianReal k).adapted (γ (j + 1))).sub
          (((hB.coord_isFilteredPreBrownianReal k).adapted (γ j)).mono
            (ℱ.mono (hγ_mono (Nat.le_succ j))) le_rfl)
    have hYN1 : Measurable[ℱ (γ (j + 1))] N_inc :=
      @Measure.measurable_measure Ω (ℝ≥0 × E) (ℱ (γ (j + 1))) _ N_inc |>.mpr fun A hA ↦ by
        simp_rw [N_inc, Measure.restrict_apply hA]
        exact hN_adap (γ (j + 1)) _ (hA.inter (measurableSet_Ioc.prod MeasurableSet.univ))
          (Set.inter_subset_right.trans (Set.prod_mono (Set.Ioc_subset_Ioc_left bot_le) .rfl))
    have hY_meas : Measurable Y := (hYB1.mono (ℱ.le _) le_rfl).prodMk (hYN1.mono (ℱ.le _) le_rfl)
    have hBN_j : Indep (MeasurableSpace.comap Y inferInstance) (ℱ (γ j)) P := by
      rw [show MeasurableSpace.comap Y inferInstance = MeasurableSpace.comap B_inc inferInstance ⊔
          MeasurableSpace.comap N_inc inferInstance from MeasurableSpace.comap_prodMk _ _]
      exact hBN_joint (hγ_mono (Nat.le_succ j))
    let Φ_fut : (↥S → ℝ) × ((ι → ℝ) × Measure (ℝ≥0 × E)) → ℝ := fun q ↦
      Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex q.1) *
      (∏ k : ι, Real.exp ((c_lin k * q.1 ⟨0, h0S⟩ + c_const k) * q.2.1 k -
        (c_lin k * q.1 ⟨0, h0S⟩ + c_const k) ^ 2 * ((γ (j + 1) : ℝ) - γ j) / 2)) *
      Real.exp (poissonLogMap ζ S hζS g_pt L_bound q.1 q.2.2 -
        ((γ (j + 1) : ℝ) - γ j) * ∫ e, (jumpEval ζ S hζS g_pt q.1 e - 1) ∂ν)
    have hΦ_meas : Measurable Φ_fut := by
      have hθ (k : ι) : Measurable fun q : (↥S → ℝ) × ((ι → ℝ) × Measure (ℝ≥0 × E)) ↦
          c_lin k * q.1 ⟨0, h0S⟩ + c_const k := (measurable_const.mul ((measurable_pi_apply
        (⟨0, h0S⟩ : ↥S) : Measurable fun v : ↥S → ℝ ↦ v ⟨0, h0S⟩).comp measurable_fst)).add_const _
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (hdrift_cont.measurable.comp measurable_fst))).mul (Finset.measurable_prod Finset.univ
          fun k _ ↦ Real.continuous_exp.measurable.comp (((hθ k).mul ((measurable_pi_apply k).comp
            (measurable_fst.comp measurable_snd))).sub
            ((((hθ k).pow_const 2).mul_const _).div_const 2)))).mul
        (Real.continuous_exp.measurable.comp <| (hm_log_poi.comp (measurable_fst.prodMk
          (measurable_snd.comp measurable_snd))).sub
          (measurable_const.mul (hjmp_cont.measurable.comp measurable_fst)))
    have hΦ_pos (q) : 0 < Φ_fut q := mul_pos
      (mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)) (Real.exp_pos _)
    have hsucc_eq : gridV (j + 1) = fun ω ↦ (X ω).1 * Φ_fut ((X ω).2, Y ω) := by
      ext ω; dsimp only [gridV, M_step, X, Y, B_inc, N_inc, v_j, Φ_fut]
      rw [Finset.prod_range_succ]; simp only [mul_assoc]
    have h_next_meas : Measurable[ℱ (γ (j + 1))] (gridV (j + 1)) := by
      have hX1 := hX_meas.mono (ℱ.mono (hγ_mono (Nat.le_succ j))) le_rfl
      rw [hsucc_eq]; exact (measurable_fst.comp hX1).mul
        (hΦ_meas.comp ((measurable_snd.comp hX1).prodMk (hYB1.prodMk hYN1)))
    have h_map_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) := by
      simpa only [Measure.restrict_univ] using map_restrict_prodMk_eq_prod_of_indep
        (ℱ.le (γ j)) hX_meas hY_meas hBN_j (@MeasurableSet.univ Ω (ℱ (γ j)))
    have hΦ_y_int (v : ↥S → ℝ) : Integrable (fun y ↦ Φ_fut (v, y)) (P.map Y) ∧
        ∫ y, Φ_fut (v, y) ∂(P.map Y) = Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex v) := by
      have hunit := step_expectation_unit hB hN hN_indep h_indep_BN (hγ_mono (Nat.le_succ j))
        hζ_meas h0S hζS hg_meas hδ' hM_int hL_meas hL_int hg_bd c_lin c_const v
      have hcomp : (fun ω ↦ Φ_fut (v, Y ω)) = fun ω ↦
          Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex v) *
          ((∏ k : ι, Real.exp ((c_lin k * v ⟨0, h0S⟩ + c_const k) * (B k (γ (j + 1)) ω -
              B k (γ j) ω) - (c_lin k * v ⟨0, h0S⟩ + c_const k) ^ 2 *
              ((γ (j + 1) : ℝ) - γ j) / 2)) * Real.exp (poissonLogMap ζ S hζS g_pt L_bound v
              ((N ω).restrict (Set.Ioc (γ j) (γ (j + 1)) ×ˢ Set.univ)) -
            ((γ (j + 1) : ℝ) - γ j) * ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν)) := by
        ext ω; dsimp only [Φ_fut, Y, B_inc, N_inc]; ring
      have hΦv_m : AEStronglyMeasurable (fun z ↦ Φ_fut (v, z)) (P.map Y) :=
        (hΦ_meas.comp (measurable_const.prodMk
          measurable_id)).stronglyMeasurable.aestronglyMeasurable
      refine ⟨(integrable_map_measure hΦv_m hY_meas.aemeasurable).mpr
        (by simpa only [Function.comp_def, hcomp] using hunit.1.const_mul _), ?_⟩
      rw [integral_map hY_meas.aemeasurable hΦv_m]
      simp only [hcomp, integral_const_mul, hunit.2, mul_one]
    have : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff
      (hX_meas.mono (ℱ.le _) le_rfl).aemeasurable).mpr inferInstance
    let f_pair (p : (ℝ × (↥S → ℝ)) × ((ι → ℝ) × Measure (ℝ≥0 × E))) := p.1.1 * Φ_fut (p.1.2, p.2)
    have hf_pair_meas : Measurable f_pair := (measurable_fst.comp measurable_fst).mul
      (hΦ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    let Box : Set (↥S → ℝ) := {v | ∀ z : ↥S, v z ∈ Set.Icc (l z.1) (u z.1)}
    have hae_Box : ∀ᵐ x ∂(P.map X), x.2 ∈ Box := (ae_map_iff
      (hX_meas.mono (ℱ.le _) le_rfl).aemeasurable ((show {x : ℝ × (↥S → ℝ) | x.2 ∈ Box} =
        ⋂ z : ↥S, (fun x : ℝ × (↥S → ℝ) ↦ x.2 z) ⁻¹' Set.Icc (l z.1) (u z.1) from by
          ext x; simp [Box]) ▸ MeasurableSet.iInter fun z ↦ measurableSet_Icc.preimage
            ((measurable_pi_apply z : Measurable fun v : ↥S → ℝ ↦ v z).comp measurable_snd))).mpr
        (.of_forall fun ω z ↦ ha_mem j hj ω z.1 z.2)
    let C_step : ℝ := max 1 (Real.exp (((γ (j + 1) : ℝ) - γ j) * K_drift))
    have hbd_step (v : ↥S → ℝ) (hv : v ∈ Box) :
        Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex v) ≤ C_step := by
      rcases hSign with ⟨_, hle0⟩ | ⟨_, _, hmemK⟩
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hdt_nn (hle0 v hv))).trans
          (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmemK v hv).2 hdt_nn)).trans
          (le_max_right _ _)
    have hf_pair_int : Integrable f_pair ((P.map X).prod (P.map Y)) := by
      refine (integrable_prod_iff hf_pair_meas.stronglyMeasurable.aestronglyMeasurable).mpr
        ⟨.of_forall fun x ↦ (hΦ_y_int x.2).1.const_mul x.1, ?_⟩
      refine (((integrable_map_measure measurable_fst.norm.stronglyMeasurable.aestronglyMeasurable
          (hX_meas.mono (ℱ.le _) le_rfl).aemeasurable).mpr ih_int.abs).const_mul C_step).mono'
        hf_pair_meas.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
      filter_upwards [hae_Box] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), show ∫ y,
          ‖x.1 * Φ_fut (x.2, y)‖ ∂(P.map Y) = |x.1| * ∫ y, Φ_fut (x.2, y) ∂(P.map Y) from by
            simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hΦ_pos _), integral_const_mul],
        (hΦ_y_int x.2).2, mul_comm C_step]
      exact mul_le_mul_of_nonneg_left (hbd_step x.2 hx) (abs_nonneg _)
    have h_eq_succ : ∫ ω, gridV (j + 1) ω ∂P =
        ∫ ω, gridV j ω * Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex (v_j ω)) ∂P := by
      rw [hsucc_eq, ← integral_map ((hX_meas.mono (ℱ.le _) le_rfl).prodMk hY_meas).aemeasurable
          hf_pair_meas.stronglyMeasurable.aestronglyMeasurable, h_map_prod,
        integral_prod _ hf_pair_int]
      simp_rw [show ∀ x : ℝ × (↥S → ℝ), ∫ y, f_pair (x, y) ∂(P.map Y) =
        x.1 * Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex x.2) from
        fun x ↦ by simp only [f_pair, integral_const_mul, (hΦ_y_int x.2).2]]
      exact integral_map (hX_meas.mono (ℱ.le _) le_rfl).aemeasurable ((measurable_fst.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (hdrift_cont.measurable.comp measurable_snd)))).stronglyMeasurable.aestronglyMeasurable)
    have h_rhs_int : Integrable (fun ω ↦
        gridV j ω * Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex (v_j ω))) P :=
      (ih_int.abs.const_mul C_step).mono' (((ih_meas.mono (ℱ.le _) le_rfl).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (hdrift_cont.measurable.comp (hvj_meas.mono (ℱ.le _) le_rfl))))).stronglyMeasurable
        |>.aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            mul_comm C_step]
          exact mul_le_mul_of_nonneg_left (hbd_step (v_j ω) fun z ↦ ha_mem j hj ω z.1 z.2)
            (abs_nonneg _))
    refine ⟨h_next_meas, ⟨fun h ω ↦ hsucc_eq ▸ mul_nonneg (ih_pos h ω) (hΦ_pos _).le,
      fun h ω ↦ hsucc_eq ▸ mul_nonpos_of_nonpos_of_nonneg (ih_neg h ω) (hΦ_pos _).le⟩,
      hsucc_eq ▸ (integrable_map_measure hf_pair_meas.stronglyMeasurable.aestronglyMeasurable
        ((hX_meas.mono (ℱ.le _) le_rfl).prodMk hY_meas).aemeasurable).mp
          (h_map_prod ▸ hf_pair_int), ?_⟩
    rw [h_eq_succ]; refine (integral_mono h_rhs_int ih_int fun ω ↦ ?_).trans ih_le
    have hbox : ∀ z, v_j ω z ∈ Set.Icc (l z.1) (u z.1) := fun z ↦ ha_mem j hj ω z.1 z.2
    rcases hSign with ⟨hV0, hle0⟩ | ⟨hV0, _, hmemK⟩
    · exact mul_le_of_le_one_right (ih_pos hV0 ω)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hdt_nn (hle0 (v_j ω) hbox)))
    · have hexp1 : 1 ≤ Real.exp (((γ (j + 1) : ℝ) - γ j) * drift_ex (v_j ω)) :=
        Real.one_le_exp (mul_nonneg hdt_nn (hmemK (v_j ω) hbox).1)
      nlinarith [ih_neg hV0 ω]

end GridStepInduction

end Papers.arxiv_2503_16039

end
