module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2503_07687.Defs
public import Papers.arxiv_2503_07687.TimeWarping

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Structural Assumptions for Time Warping (Lemma 1, Lemma 3, and Circling Back)

Formalizes Section 2.5 (`\label{lemma:assumptions}`) and Appendix A.2
(`\label{lemma:app:assumptions}`, `Circling Back`, Eq. (27)) of `arXiv:2503.07687v1`:
1. Integrability, `(L : ℝ) * (1 + 2 * |κ|) ^ 2` bound, and $\sigma \to 0^+$ dominated convergence.
2. `Circling Back` (Eq. (27)): cell events, repaired chain (`ε ≤ 1 / 2`), ball positivity, and
   the `L ≥ 2` counterexample to Eq. (27)'s first inequality.
3. Strict positive-definiteness of the limit Gram matrix for `0 < L`, `0 ≤ κ ≤ L`, `0 < S_l`.
4. Lemma 3 and Lemma 1 for unlifted and `· ⊗ₖ 1`-lifted operators (`κ = 1` and `κ = L`),
   repairing the line 780 typo `σ > σ₀` to `σ ∈ Set.Ioo 0 σ₀`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix InnerProductSpace ENNReal Kronecker

namespace Papers.arxiv_2503_07687

/-! ### 1. Limit Interpolation Bounds, Integrability, and Dominated Convergence -/

lemma limitInterpWeight_nonneg {L : ℕ} (hL : 0 < L) (t : ℝ) (l : Fin L) :
    0 ≤ limitInterpWeight L t l :=
  ge_of_tendsto (tendsto_interpWeight_everywhere hL t l)
    (eventually_nhdsWithin_of_forall fun σ _ ↦ interpWeight_nonneg L σ t l)

lemma limitInterpWeight_le_one {L : ℕ} (hL : 0 < L) (t : ℝ) (l : Fin L) :
    limitInterpWeight L t l ≤ 1 :=
  le_of_tendsto (tendsto_interpWeight_everywhere hL t l)
    (eventually_nhdsWithin_of_forall fun σ _ ↦ interpWeight_le_one L σ t l)

lemma sum_limitInterpWeight {L : ℕ} (hL : 0 < L) (t : ℝ) :
    ∑ l : Fin L, limitInterpWeight L t l = 1 :=
  tendsto_nhds_unique
    (tendsto_finsetSum Finset.univ fun l _ ↦ tendsto_interpWeight_everywhere hL t l)
    (tendsto_const_nhds.congr fun σ ↦ (sum_interpWeight hL σ t).symm)

lemma abs_limitWarpMatrix_apply_le_of_mem_Icc {L : ℕ} (hL : 0 < L) {g : ℝ → ℝ} (κ : ℝ)
    {i j : Fin L} (hg : g (gridTime L i) ∈ Set.Icc (0 : ℝ) 1) :
    |limitWarpMatrix L g κ i j| ≤ 1 + 2 * |κ| :=
  le_of_tendsto (tendsto_warpMatrix hL g κ i j).abs
    (eventually_nhdsWithin_of_forall fun σ _ ↦ abs_warpMatrix_apply_le_of_mem_Icc hL σ κ hg)

private lemma abs_sum_mul_le_of_entry_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ k j : Fin L, |M k j| ≤ B) (i j : Fin L) :
    |∑ k : Fin L, M k i * M k j| ≤ (L : ℝ) * B ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [abs_mul]
  exact (Finset.sum_le_sum fun k _ ↦
    mul_le_mul (hM k i) (hM k j) (abs_nonneg _) hB).trans_eq (by simp [sq])

private lemma continuous_warpFunc_gridTime {L D W : ℕ} (i : Fin L) :
    Continuous (fun a : Fin D → Fin W → ℝ ↦ warpFunc a (gridTime L i)) :=
  continuous_warpFunc_eval.comp (continuous_id.prodMk continuous_const)

private lemma continuous_warpMatrix_entry {L D W : ℕ} (hL : 0 < L) (σ κ : ℝ) (k m : Fin L) :
    Continuous (fun a : Fin D → Fin W → ℝ ↦ warpMatrix L (warpFunc a) σ κ k m) :=
  (continuous_apply m).comp ((continuous_apply k).comp (continuous_warpMatrix hL σ κ))

private lemma continuous_gramAt_warpMatrix {L D W : ℕ} (hL : 0 < L) (σ κ : ℝ) (i j : Fin L) :
    Continuous (fun a : Fin D → Fin W → ℝ ↦
      gramAt (fun a ↦ warpMatrix L (warpFunc a) σ κ) a i j) := by
  simp only [gramAt_apply]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_warpMatrix_entry hL σ κ k i).mul (continuous_warpMatrix_entry hL σ κ k j)

private lemma ae_abs_gramAt_le {L D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ))
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W)
    (F : (Fin D → Fin W → ℝ) → Matrix (Fin L) (Fin L) ℝ) (κ : ℝ)
    (hF : ∀ a, a ∈ thetaParamSet D W → ∀ k j : Fin L, |F a k j| ≤ 1 + 2 * |κ|) (i j : Fin L) :
    ∀ᵐ a ∂μ, |gramAt F a i j| ≤ (L : ℝ) * (1 + 2 * |κ|) ^ 2 := by
  filter_upwards [hμ] with a ha; rw [gramAt_apply]
  exact abs_sum_mul_le_of_entry_le (F a) (by positivity) (hF a ha) i j

lemma ae_abs_gramAt_warpMatrix_le {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W)
    (σ κ : ℝ) (i j : Fin L) :
    ∀ᵐ a ∂μ, |gramAt (fun a ↦ warpMatrix L (warpFunc a) σ κ) a i j| ≤
      (L : ℝ) * (1 + 2 * |κ|) ^ 2 :=
  ae_abs_gramAt_le μ hμ _ κ (fun _ ha k _ ↦ abs_warpMatrix_apply_le_of_mem_Icc hL σ κ
    (warpFunc_mapsTo_Icc_of_mem_thetaParamSet ha (gridTime_mem_Icc hL k))) i j

lemma integrable_gramAt_warpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (σ κ : ℝ) (i j : Fin L) :
    Integrable (fun a ↦ gramAt (fun a ↦ warpMatrix L (warpFunc a) σ κ) a i j) μ :=
  Integrable.of_bound (continuous_gramAt_warpMatrix hL σ κ i j).aestronglyMeasurable
    ((L : ℝ) * (1 + 2 * |κ|) ^ 2) ((ae_abs_gramAt_warpMatrix_le hL μ hμ σ κ i j).mono
      fun _ ha ↦ by simpa only [Real.norm_eq_abs] using ha)

private lemma tendsto_warpMatrix_seq {L : ℕ} (hL : 0 < L) (g : ℝ → ℝ) (κ : ℝ) (i j : Fin L) :
    Tendsto (fun n : ℕ ↦ warpMatrix L g (((n : ℝ) + 1)⁻¹) κ i j)
      atTop (𝓝 (limitWarpMatrix L g κ i j)) :=
  (tendsto_warpMatrix hL g κ i j).comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((tendsto_inv_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [Function.comp_def]; push_cast; rfl)
    (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))

lemma ae_abs_gramAt_limitWarpMatrix_le {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W)
    (κ : ℝ) (i j : Fin L) :
    ∀ᵐ a ∂μ, |gramAt (fun a ↦ limitWarpMatrix L (warpFunc a) κ) a i j| ≤
      (L : ℝ) * (1 + 2 * |κ|) ^ 2 :=
  ae_abs_gramAt_le μ hμ _ κ (fun _ ha k _ ↦ abs_limitWarpMatrix_apply_le_of_mem_Icc hL κ
    (warpFunc_mapsTo_Icc_of_mem_thetaParamSet ha (gridTime_mem_Icc hL k))) i j

lemma integrable_gramAt_limitWarpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (κ : ℝ) (i j : Fin L) :
    Integrable (fun a ↦ gramAt (fun a ↦ limitWarpMatrix L (warpFunc a) κ) a i j) μ :=
  Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n ↦ (continuous_gramAt_warpMatrix hL (((n : ℝ) + 1)⁻¹) κ i j).aestronglyMeasurable)
      (ae_of_all μ fun a ↦ by
        simp only [gramAt_apply]
        exact tendsto_finsetSum Finset.univ fun k _ ↦
          (tendsto_warpMatrix_seq hL _ κ k i).mul (tendsto_warpMatrix_seq hL _ κ k j)))
    ((L : ℝ) * (1 + 2 * |κ|) ^ 2) ((ae_abs_gramAt_limitWarpMatrix_le hL μ hμ κ i j).mono
      fun _ ha ↦ by simpa only [Real.norm_eq_abs] using ha)

theorem tendsto_expectedGram_warpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (κ : ℝ) (i j : Fin L) :
    Tendsto (fun σ ↦ expectedGram μ (fun a ↦ warpMatrix L (warpFunc a) σ κ) i j)
      (𝓝[>] 0) (𝓝 (expectedGram μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ) i j)) := by
  simp only [expectedGram_apply]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (L : ℝ) * (1 + 2 * |κ|) ^ 2)
    (Eventually.of_forall fun σ ↦ (continuous_gramAt_warpMatrix hL σ κ i j).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ (ae_abs_gramAt_warpMatrix_le hL μ hμ σ κ i j).mono
      fun _ ha ↦ by simpa only [Real.norm_eq_abs] using ha)
    (integrable_const _) (ae_of_all μ fun a ↦ ?_)
  simp only [gramAt_apply]
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    ((tendsto_warpMatrix hL (warpFunc a) κ k i).mono_left hle).mul
      ((tendsto_warpMatrix hL (warpFunc a) κ k j).mono_left hle)

/-! ### 2. `Circling Back` Cell Events, Repaired Eq. (27), and Counterexample -/

/-- Cell interval $C_{l+1} = (l + 1 - 1/2, l + 1 + 1/2)$ around $l + 1$ for 0-based `l : ℕ`. -/
noncomputable def warpCellInterval (l : ℕ) : Set ℝ :=
  Set.Ioo ((l : ℝ) + 1 - 1 / 2) ((l : ℝ) + 1 + 1 / 2)

lemma warpCellInterval_def (l : ℕ) :
    warpCellInterval l = Set.Ioo ((l : ℝ) + 1 - 1 / 2) ((l : ℝ) + 1 + 1 / 2) := by rfl

@[simp] lemma mem_warpCellInterval {l : ℕ} {t : ℝ} :
    t ∈ warpCellInterval l ↔ (l : ℝ) + 1 - 1 / 2 < t ∧ t < (l : ℝ) + 1 + 1 / 2 := by rfl

/-- Hitting event $\mathsf{T}_\psi^l = \{a : \exists i,\, L \psi_a(t_i) \in C_{l+1}\}$. -/
def hitIntervalEvent (L D W : ℕ) (l : Fin L) : Set (Fin D → Fin W → ℝ) :=
  {a | ∃ i : Fin L, (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1}

lemma hitIntervalEvent_def (L D W : ℕ) (l : Fin L) : hitIntervalEvent L D W l =
    {a | ∃ i : Fin L, (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1} := by rfl

@[simp] lemma mem_hitIntervalEvent {L D W : ℕ} {l : Fin L} {a : Fin D → Fin W → ℝ} :
    a ∈ hitIntervalEvent L D W l ↔
      ∃ i : Fin L, (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1 := by rfl

/-- Cell probability sum $S_l = \sum_i \mathbb{P}(L \psi_a(t_i) \in C_{l+1})$ (Eq. `eq:cond_S`). -/
noncomputable def cellProbSum {D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ)) (L : ℕ)
    (l : Fin L) : ℝ :=
  ∑ i : Fin L, μ.real {a | (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1}

lemma cellProbSum_def {D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ)) (L : ℕ) (l : Fin L) :
    cellProbSum μ L l = ∑ i : Fin L,
      μ.real {a | (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1} := by rfl

lemma cellProbSum_nonneg {D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ)) (L : ℕ) (l : Fin L) :
    0 ≤ cellProbSum μ L l := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Near-identity ball event $P_{\mathrm{Id}}^\epsilon$. -/
def warpBallEvent (L D W : ℕ) (ε : ℝ) : Set (Fin D → Fin W → ℝ) :=
  {a | ∀ i : Fin L,
    (L : ℝ) * warpFunc a (gridTime L i) ∈ Set.Ioo ((i.1 : ℝ) + 1 - ε) ((i.1 : ℝ) + 1 + ε)}

lemma warpBallEvent_def (L D W : ℕ) (ε : ℝ) : warpBallEvent L D W ε = {a | ∀ i : Fin L,
    (L : ℝ) * warpFunc a (gridTime L i) ∈
      Set.Ioo ((i.1 : ℝ) + 1 - ε) ((i.1 : ℝ) + 1 + ε)} := by rfl

@[simp] lemma mem_warpBallEvent {L D W : ℕ} {ε : ℝ} {a : Fin D → Fin W → ℝ} :
    a ∈ warpBallEvent L D W ε ↔ ∀ i : Fin L, (L : ℝ) * warpFunc a (gridTime L i) ∈
      Set.Ioo ((i.1 : ℝ) + 1 - ε) ((i.1 : ℝ) + 1 + ε) := by rfl

lemma isOpen_warpBallEvent (L D W : ℕ) (ε : ℝ) : IsOpen (warpBallEvent L D W ε) := by
  rw [show warpBallEvent L D W ε = ⋂ i : Fin L, {a | (L : ℝ) * warpFunc a (gridTime L i) ∈
      Set.Ioo ((i.1 : ℝ) + 1 - ε) ((i.1 : ℝ) + 1 + ε)} from by ext a; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_const.mul (continuous_warpFunc_gridTime i))

lemma zero_mem_warpBallEvent {L D W : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    (0 : Fin D → Fin W → ℝ) ∈ warpBallEvent L D W ε := fun i ↦ by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  simp only [warpFunc_zero_param, id_eq, gridTime_def, mul_div_cancel₀ _ hL0, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

theorem exists_ball_subset_warpBallEvent {L D W : ℕ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball (0 : Fin D → Fin W → ℝ) δ ⊆ warpBallEvent L D W ε :=
  Metric.isOpen_iff.mp (isOpen_warpBallEvent L D W ε) 0 (zero_mem_warpBallEvent hL hε)

theorem pos_warpBallEvent_of_nhds_zero_pos {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hnhds : ∀ δ > 0, 0 < μ.real (Metric.ball (0 : Fin D → Fin W → ℝ) δ)) :
    0 < μ.real (warpBallEvent L D W ε) :=
  let ⟨δ, hδ, hsub⟩ := exists_ball_subset_warpBallEvent (D := D) (W := W) hL hε
  (hnhds δ hδ).trans_le (measureReal_mono hsub)

lemma warpBallEvent_subset_hitIntervalEvent {L D W : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) :
    warpBallEvent L D W ε ⊆ ⋂ l : Fin L, hitIntervalEvent L D W l := fun _ ha ↦
  Set.mem_iInter.mpr fun l ↦ ⟨l, by
    have := ha l; rw [Set.mem_Ioo] at this; exact ⟨by linarith, by linarith⟩⟩

/-- Repaired Eq. (27) probability chain from `Circling Back` for `ε ≤ 1 / 2`. -/
theorem eq27_repaired_ineq {L D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : ε ≤ 1 / 2) :
    μ.real (warpBallEvent L D W ε) ≤ μ.real (⋂ l : Fin L, hitIntervalEvent L D W l) ∧
      (μ.real (warpBallEvent L D W ε)) ^ L ≤
        (μ.real (⋂ l : Fin L, hitIntervalEvent L D W l)) ^ L ∧
      (μ.real (⋂ l : Fin L, hitIntervalEvent L D W l)) ^ L ≤
        ∏ l : Fin L, μ.real (hitIntervalEvent L D W l) ∧
      ∏ l : Fin L, μ.real (hitIntervalEvent L D W l) ≤ ∏ l : Fin L, cellProbSum μ L l := by
  have h1 := measureReal_mono (μ := μ)
    (warpBallEvent_subset_hitIntervalEvent (L := L) (D := D) (W := W) hε)
  refine ⟨h1, pow_le_pow_left₀ measureReal_nonneg h1 L, ?_, ?_⟩
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ measureReal_nonneg) fun l _ ↦
        measureReal_mono (μ := μ) (Set.iInter_subset (fun m ↦ hitIntervalEvent L D W m) l)
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun l _ ↦ ?_
    rw [show hitIntervalEvent L D W l = ⋃ i : Fin L,
      {a | (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1} from by ext a; simp,
      cellProbSum_def]
    exact measureReal_iUnion_fintype_le _

theorem pos_cellProbSum_of_pos_ball {L D W : ℕ} (μ : Measure (Fin D → Fin W → ℝ))
    [IsFiniteMeasure μ] {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hpos : 0 < μ.real (warpBallEvent L D W ε)) (l : Fin L) : 0 < cellProbSum μ L l := by
  rw [cellProbSum_def]
  exact Finset.sum_pos' (fun _ _ ↦ measureReal_nonneg) ⟨l, Finset.mem_univ l,
    hpos.trans_le (measureReal_mono fun _ ha ↦ by
      have := ha l; rw [Set.mem_Ioo] at this; exact ⟨by linarith, by linarith⟩)⟩

/-- Abstract counterexample to Eq. (27)'s first inequality: for `0 < μ.real E < 1` and
`L ≥ 2`, `(μ.real E) ^ L < μ.real E`. -/
theorem exists_eq27_first_ineq_counterexample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ} (hL : 2 ≤ L) {E : Set Ω} (hpos : 0 < μ.real E) (hlt : μ.real E < 1) :
    (μ.real E) ^ L < μ.real E := pow_lt_self_of_lt_one₀ hpos hlt (by omega)

/-- Concrete time-warping counterexample to Eq. (27)'s first inequality (`L = 2, D = 1, W = 1`,
`ε = 1 / 4`) under a probability measure supported on the strict interior `thetaOpenSet 1 1`
(hence on `thetaParamSet 1 1` and a.e. strict time warps `IsTimeWarp (warpFunc a)`) with
`cellProbSum > 0`. -/
theorem warp_eq27_first_ineq_counterexample :
    let a₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (9 / 10 : ℝ)
    let μ : Measure (Fin 1 → Fin 1 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁
    IsProbabilityMeasure μ ∧ (∀ᵐ a ∂μ, a ∈ thetaParamSet 1 1) ∧
      (∀ l : Fin 2, 0 < cellProbSum μ 2 l) ∧ μ.real (warpBallEvent 2 1 1 (1 / 4)) = 1 / 2 ∧
      μ.real (⋂ l : Fin 2, hitIntervalEvent 2 1 1 l) = 1 / 2 ∧
      (μ.real (⋂ l : Fin 2, hitIntervalEvent 2 1 1 l)) ^ 2 <
        μ.real (warpBallEvent 2 1 1 (1 / 4)) ∧
      (∀ᵐ a ∂μ, a ∈ thetaOpenSet 1 1) ∧ (∀ᵐ a ∂μ, IsTimeWarp (warpFunc a)) := by
  dsimp only
  let a₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (9 / 10 : ℝ)
  let μ : Measure (Fin 1 → Fin 1 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hthetaOpen : ∀ᵐ a ∂μ, a ∈ thetaOpenSet 1 1 := by
    rw [ae_iff]; refine measure_mono_null (t := ({(0 : Fin 1 → Fin 1 → ℝ), a₁} : Set _)ᶜ)
      (fun a ha ↦ ?_) (by
        have hm : MeasurableSet (({(0 : Fin 1 → Fin 1 → ℝ), a₁} : Set _)ᶜ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
        simp [μ, add_apply, smul_apply, Measure.dirac_apply' _ hm])
    rintro (rfl | rfl)
    · exact ha (mem_thetaOpenSet.mpr fun _ ↦ by norm_num)
    · exact ha (mem_thetaOpenSet.mpr fun _ ↦ by simp [a₁]; norm_num)
  have htheta : ∀ᵐ a ∂μ, a ∈ thetaParamSet 1 1 :=
    hthetaOpen.mono fun _ ha ↦ thetaOpenSet_subset_thetaParamSet 1 1 ha
  have htw : ∀ᵐ a ∂μ, IsTimeWarp (warpFunc a) :=
    hthetaOpen.mono fun _ ha ↦ warpFunc_isTimeWarp_of_mem_thetaOpenSet ha
  have ha₁_not0 : a₁ ∉ hitIntervalEvent 2 1 1 0 := by
    rintro ⟨i, hi⟩; fin_cases i <;> dsimp at hi
    · have hev0 : (2 : ℝ) * warpFunc a₁ (gridTime 2 0) = 1 + 9 / (5 * Real.pi) := by
        rw [warpFunc_succ_last, Fin.last_zero, warpFunc_zero_depth, warpStep_def, gridTime_def]
        simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Nat.cast_ofNat, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, fourierWarpBasis_of_ne_zero one_ne_zero,
          Nat.cast_one, one_mul, a₁]
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
      rw [hev0, mem_warpCellInterval] at hi
      have hpi : (1 / 2 : ℝ) * (5 * Real.pi) < 9 := by linarith [Real.pi_lt_d2]
      have hgt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * Real.pi)).mpr hpi
      linarith
    · rw [show gridTime 2 (1 : Fin 2) = 1 by simp [gridTime_def], warpFunc_one,
        mem_warpCellInterval] at hi; norm_num at hi
  have ha₁_not_inter : a₁ ∉ ⋂ l : Fin 2, hitIntervalEvent 2 1 1 l :=
    fun h ↦ ha₁_not0 (Set.mem_iInter.mp h 0)
  have h0_ball : (0 : Fin 1 → Fin 1 → ℝ) ∈ warpBallEvent 2 1 1 (1 / 4) :=
    zero_mem_warpBallEvent (D := 1) (W := 1) Nat.zero_lt_two (by norm_num)
  have hμ_eval : ∀ S : Set (Fin 1 → Fin 1 → ℝ), MeasurableSet S →
      (0 : Fin 1 → Fin 1 → ℝ) ∈ S → a₁ ∉ S → μ.real S = 1 / 2 := fun S hS h0S ha1S ↦ by
    simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
      Set.indicator_of_mem h0S, Set.indicator_of_notMem ha1S, Pi.one_apply, mul_one, mul_zero,
      add_zero]; norm_num
  have hball_val : μ.real (warpBallEvent 2 1 1 (1 / 4)) = 1 / 2 := hμ_eval _
    (isOpen_warpBallEvent 2 1 1 (1 / 4)).measurableSet h0_ball
    fun h ↦ ha₁_not_inter (warpBallEvent_subset_hitIntervalEvent (by norm_num) h)
  have hinter_val : μ.real (⋂ l : Fin 2, hitIntervalEvent 2 1 1 l) = 1 / 2 := hμ_eval _
    (MeasurableSet.iInter fun l ↦ by
      rw [show hitIntervalEvent 2 1 1 l = ⋃ i : Fin 2,
        {a | (2 : ℝ) * warpFunc a (gridTime 2 i) ∈ warpCellInterval l.1} from by ext a; simp]
      exact MeasurableSet.iUnion fun i ↦ isOpen_Ioo.measurableSet.preimage
        (continuous_const.mul (continuous_warpFunc_gridTime i)).measurable)
    (warpBallEvent_subset_hitIntervalEvent (by norm_num) h0_ball) ha₁_not_inter
  refine ⟨hprob, htheta, pos_cellProbSum_of_pos_ball μ (ε := 1 / 4) (by norm_num)
    (by rw [hball_val]; norm_num), hball_val, hinter_val, ?_, hthetaOpen, htw⟩
  rw [hinter_val, hball_val]; norm_num

/-! ### 3. Positive-Definiteness of the $\sigma \to 0^+$ Limit Gram Matrix -/

private lemma limitWarpMatrix_mulVec_eq {L : ℕ} (hL : 0 < L) (g : ℝ → ℝ) (κ : ℝ)
    (x : Fin L → ℝ) (i : Fin L) :
    (limitWarpMatrix L g κ *ᵥ x) i = ∑ l : Fin L, limitInterpWeight L (g (gridTime L i)) l *
      (x l + κ * interpOffset L l (g (gridTime L i)) *
        ((if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0) - x l)) := by
  have hlhs : Tendsto (fun σ ↦ (warpMatrix L g σ κ *ᵥ x) i) (𝓝[≠] 0)
      (𝓝 ((limitWarpMatrix L g κ *ᵥ x) i)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (tendsto_warpMatrix hL g κ i j).mul_const (x j)
  rw [show (fun σ ↦ (warpMatrix L g σ κ *ᵥ x) i) = fun σ ↦ ∑ l : Fin L,
      interpWeight L σ (g (gridTime L i)) l * (x l + κ * interpOffset L l (g (gridTime L i)) *
        ((if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0) - x l)) from
    funext fun σ ↦ warpMatrix_mulVec_eq g σ κ x i] at hlhs
  exact tendsto_nhds_unique hlhs (tendsto_finsetSum Finset.univ fun l _ ↦
    (tendsto_interpWeight_everywhere hL (g (gridTime L i)) l).mul_const _)

private noncomputable def warpCellValue {L : ℕ} (κ t : ℝ) (x : Fin L → ℝ) (l : Fin L) : ℝ :=
  (1 - κ * interpOffset L l t) * x l +
    κ * interpOffset L l t * (if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0)

private lemma warpCellInterval_disjoint {L : ℕ} {l m : Fin L} (hm : m ≠ l) :
    Disjoint (warpCellInterval l.1) (warpCellInterval m.1) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
  rw [mem_warpCellInterval] at h1 h2
  rcases (by omega : m.1 + 1 ≤ l.1 ∨ l.1 + 1 ≤ m.1) with h | h <;>
    · have := Nat.cast_le (α := ℝ).mpr h; push_cast at this; linarith

private lemma pointwise_warpCellValue_sq_le {L : ℕ} (hL : 0 < L) (g : ℝ → ℝ) (κ : ℝ)
    (x : Fin L → ℝ) (i : Fin L) :
    ∑ l : Fin L, (warpCellInterval l.1).indicator
        (fun _ ↦ warpCellValue κ (g (gridTime L i)) x l ^ 2) ((L : ℝ) * g (gridTime L i)) ≤
      ((limitWarpMatrix L g κ *ᵥ x) i) ^ 2 := by
  by_cases hex : ∃ l : Fin L, (L : ℝ) * g (gridTime L i) ∈ warpCellInterval l.1
  · obtain ⟨l, hl⟩ := hex
    have hlhs : ∑ m : Fin L, (warpCellInterval m.1).indicator
          (fun _ ↦ warpCellValue κ (g (gridTime L i)) x m ^ 2) ((L : ℝ) * g (gridTime L i)) =
        warpCellValue κ (g (gridTime L i)) x l ^ 2 := by
      rw [Finset.sum_eq_single l (fun m _ hm ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (warpCellInterval_disjoint hm) hl) _) fun h ↦
        absurd (Finset.mem_univ l) h, Set.indicator_of_mem hl]
    have hmul : (limitWarpMatrix L g κ *ᵥ x) i = warpCellValue κ (g (gridTime L i)) x l := by
      rw [limitWarpMatrix_mulVec_eq hL]; rw [mem_warpCellInterval] at hl
      rw [Finset.sum_eq_single l (fun m _ hm ↦ by
        rw [limitInterpWeight_eq_zero_of_mem_Ioo_ne hl.1 hl.2 hm, zero_mul])
        fun h ↦ absurd (Finset.mem_univ l) h,
        limitInterpWeight_eq_one_of_mem_Ioo hl.1 hl.2, one_mul, warpCellValue]; ring
    rw [hlhs, hmul]
  · push Not at hex
    rw [Finset.sum_eq_zero fun l _ ↦ Set.indicator_of_notMem (hex l) _]; exact sq_nonneg _

private lemma abs_kappa_mul_interpOffset_lt_half {L : ℕ} (hL : 0 < L) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ)) {t : ℝ} {l : Fin L}
    (ht : (L : ℝ) * t ∈ warpCellInterval l.1) : |κ * interpOffset L l t| < 1 / 2 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL; rw [mem_warpCellInterval] at ht
  have hlt : |(L : ℝ) * interpOffset L l t| < 1 / 2 := by
    rw [show (L : ℝ) * interpOffset L l t = (L : ℝ) * t - ((l.1 : ℝ) + 1) from by
      simp [interpOffset_def, gridTime_def, mul_sub, mul_div_cancel₀ _ hLpos.ne'], abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hLpos] at hlt; rw [abs_mul, abs_of_nonneg hκ0]
  exact (mul_le_mul_of_nonneg_right hκL (abs_nonneg _)).trans_lt hlt

private lemma abs_setIntegral_lt_half_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (hE_pos : 0 < μ.real E) {α : Ω → ℝ} (hα_meas : AEStronglyMeasurable α (μ.restrict E))
    (hα_lt : ∀ a ∈ E, |α a| < 1 / 2) : |∫ a in E, α a ∂μ| < (1 / 2) * μ.real E := by
  have hα_int : IntegrableOn α E μ :=
    Integrable.of_bound hα_meas (1 / 2) (ae_restrict_of_forall_mem hE fun a ha ↦ (hα_lt a ha).le)
  have hpos_int : 0 < ∫ a in E, (1 / 2 - |α a|) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hE fun a ha ↦ (sub_pos.mpr (hα_lt a ha)).le)
        ((integrableOn_const (hs := measure_ne_top μ E)).sub hα_int.abs),
      show Function.support (fun a ↦ 1 / 2 - |α a|) ∩ E = E from
        Set.inter_eq_right.mpr fun a ha ↦ (sub_pos.mpr (hα_lt a ha)).ne']
    exact lt_of_le_of_ne bot_le fun h0 ↦ by simp [measureReal_def, h0.symm] at hE_pos
  rw [integral_sub (integrableOn_const (hs := measure_ne_top μ E)) hα_int.abs,
    setIntegral_const, smul_eq_mul, mul_comm (μ.real E) (1 / 2)] at hpos_int
  have hnorm : |∫ a in E, α a ∂μ| ≤ ∫ a in E, |α a| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm α
  linarith

private lemma quadForm_limitWarpMatrix_eq_sum {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (κ : ℝ) (x : Fin L → ℝ)
    (hint_sq : ∀ i : Fin L,
      Integrable (fun a ↦ ((limitWarpMatrix L (warpFunc a) κ *ᵥ x) i) ^ 2) μ) :
    star x ⬝ᵥ (expectedGram μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ) *ᵥ x) =
      ∑ i : Fin L, ∫ a, ((limitWarpMatrix L (warpFunc a) κ *ᵥ x) i) ^ 2 ∂μ := by
  let LOp := fun a : Fin D → Fin W → ℝ ↦ limitWarpMatrix L (warpFunc a) κ
  let vx : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 x
  have hlin : ∀ (M : Matrix (Fin L) (Fin L) ℝ) i, (M.toEuclideanLin vx) i = (M *ᵥ x) i :=
    fun M i ↦ by simpa only [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, vx] using
      Matrix.toEuclideanCLM_apply_apply M vx i
  have hinner : star x ⬝ᵥ (expectedGram μ LOp *ᵥ x) =
      ⟪vx, (expectedGram μ LOp).toEuclideanLin vx⟫_ℝ := by
    rw [PiLp.inner_apply]; simp only [RCLike.re_to_real, inner, star_trivial, hlin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]
  rw [hinner, inner_expectedGram_toEuclideanLin μ LOp
    (fun i j ↦ integrable_gramAt_limitWarpMatrix hL μ hμ κ i j) vx]
  simp_rw [show ∀ a, ‖(LOp a).toEuclideanLin vx‖ ^ 2 = ∑ i : Fin L, ((LOp a *ᵥ x) i) ^ 2 from
    fun a ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [hlin, Real.norm_eq_abs, sq_abs]]
  exact integral_finsetSum Finset.univ fun i _ ↦ hint_sq i

private lemma quadForm_limitWarpMatrix_pos {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ))
    (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) (x : Fin L → ℝ) (hx : x ≠ 0) :
    0 < star x ⬝ᵥ (expectedGram μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ) *ᵥ x) := by
  let LOp := fun a : Fin D → Fin W → ℝ ↦ limitWarpMatrix L (warpFunc a) κ
  have hint_sq : ∀ i : Fin L, Integrable (fun a ↦ ((LOp a *ᵥ x) i) ^ 2) μ := fun i ↦ by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n ↦ ((continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_warpMatrix_entry hL (((n : ℝ) + 1)⁻¹) κ i j).mul
          continuous_const).pow 2).aestronglyMeasurable)
      (ae_of_all μ fun a ↦ (tendsto_finsetSum Finset.univ fun j _ ↦
        (tendsto_warpMatrix_seq hL _ κ i j).mul_const (x j)).pow 2))
      ((∑ j : Fin L, (1 + 2 * |κ|) * |x j|) ^ 2) ?_
    filter_upwards [hμ] with a ha
    have habs : |(LOp a *ᵥ x) i| ≤ ∑ j : Fin L, (1 + 2 * |κ|) * |x j| := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_limitWarpMatrix_apply_le_of_mem_Icc hL κ
        (warpFunc_mapsTo_Icc_of_mem_thetaParamSet ha (gridTime_mem_Icc hL i))) (abs_nonneg _)
    simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  let E : Fin L → Fin L → Set (Fin D → Fin W → ℝ) :=
    fun i l ↦ {a | (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1}
  have hE_meas : ∀ i l : Fin L, MeasurableSet (E i l) := fun i l ↦
    isOpen_Ioo.measurableSet.preimage
      (continuous_const.mul (continuous_warpFunc_gridTime i)).measurable
  let f : Fin L → Fin L → (Fin D → Fin W → ℝ) → ℝ :=
    fun i l a ↦ warpCellValue κ (warpFunc a (gridTime L i)) x l
  have hf_cont : ∀ i l : Fin L, Continuous (f i l) := fun i l ↦ by
    simp_rw [f, warpCellValue, interpOffset_def]
    exact ((continuous_const.sub (continuous_const.mul ((continuous_warpFunc_gridTime i).sub
      continuous_const))).mul continuous_const).add ((continuous_const.mul
      ((continuous_warpFunc_gridTime i).sub continuous_const)).mul continuous_const)
  have hf2_int : ∀ i l : Fin L, Integrable (fun a ↦ f i l a ^ 2) (μ.restrict (E i l)) :=
    fun i l ↦ Integrable.of_bound ((hf_cont i l).pow 2).aestronglyMeasurable
      ((3 / 2 * |x l| + 1 / 2 * |if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0|) ^ 2)
      (ae_restrict_of_forall_mem (hE_meas i l) fun a ha ↦ by
        have h1 : |1 - κ * interpOffset L l (warpFunc a (gridTime L i))| ≤ 3 / 2 := by
          have := abs_sub (1 : ℝ) (κ * interpOffset L l (warpFunc a (gridTime L i)))
          rw [abs_one] at this; linarith [abs_kappa_mul_interpOffset_lt_half hL hκ0 hκL ha]
        have hbd : |f i l a| ≤
            3 / 2 * |x l| + 1 / 2 * |if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right
              (abs_kappa_mul_interpOffset_lt_half hL hκ0 hκL ha).le (abs_nonneg _))
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2)
  have hsum_cells : ∑ l : Fin L, ∑ i : Fin L, ∫ a in E i l, f i l a ^ 2 ∂μ ≤
      star x ⬝ᵥ (expectedGram μ LOp *ᵥ x) := by
    rw [quadForm_limitWarpMatrix_eq_sum hL μ hμ κ x hint_sq, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ∀ l : Fin L, Integrable ((E i l).indicator fun a ↦ f i l a ^ 2) μ :=
      fun l ↦ (integrable_indicator_iff (hE_meas i l)).mpr (hf2_int i l)
    simp_rw [fun l ↦ (integral_indicator (hE_meas i l) (f := fun a ↦ f i l a ^ 2)
      (μ := μ)).symm]
    rw [← integral_finsetSum Finset.univ fun l _ ↦ hi l]
    refine integral_mono (integrable_finsetSum Finset.univ fun l _ ↦ hi l) (hint_sq i) fun a ↦
      le_trans (Finset.sum_le_sum fun l _ ↦ le_of_eq ?_)
        (pointwise_warpCellValue_sq_le hL (warpFunc a) κ x i)
    by_cases h : (L : ℝ) * warpFunc a (gridTime L i) ∈ warpCellInterval l.1
    · rw [Set.indicator_of_mem (show a ∈ E i l from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show a ∉ E i l from h), Set.indicator_of_notMem h]
  let S_nz := Finset.univ.filter fun l : Fin L ↦ x l ≠ 0
  have hS_nz : S_nz.Nonempty := let ⟨l, hl⟩ := Function.ne_iff.mp hx
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
  let l₀ := S_nz.max' hS_nz
  have hl₀_ne : x l₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_nz)).2
  have hnext0 : (if h : l₀.1 + 1 < L then x ⟨l₀.1 + 1, h⟩ else 0) = 0 := by
    split_ifs with hlt <;> [by_contra hne; rfl]
    have hle := Finset.le_max' S_nz ⟨l₀.1 + 1, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    change l₀.1 + 1 ≤ l₀.1 at hle; omega
  let α : Fin L → (Fin D → Fin W → ℝ) → ℝ :=
    fun i a ↦ κ * interpOffset L l₀ (warpFunc a (gridTime L i))
  have hα_cont : ∀ i : Fin L, Continuous (α i) := fun i ↦ by
    simp_rw [α, interpOffset_def]
    exact continuous_const.mul ((continuous_warpFunc_gridTime i).sub continuous_const)
  have hα_int : ∀ i : Fin L, Integrable (α i) (μ.restrict (E i l₀)) := fun i ↦
    Integrable.of_bound (hα_cont i).aestronglyMeasurable (1 / 2)
      (ae_restrict_of_forall_mem (hE_meas i l₀) fun a ha ↦ by
        rw [Real.norm_eq_abs]; exact (abs_kappa_mul_interpOffset_lt_half hL hκ0 hκL ha).le)
  have hsum_l₀_eq : ∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ∂μ =
      (cellProbSum μ L l₀ - ∑ i : Fin L, ∫ a in E i l₀, α i a ∂μ) * x l₀ := by
    have hf_l₀ : ∀ i : Fin L, ∫ a in E i l₀, f i l₀ a ∂μ =
        (μ.real (E i l₀) - ∫ a in E i l₀, α i a ∂μ) * x l₀ := fun i ↦ by
      rw [show f i l₀ = fun a ↦ (1 - α i a) * x l₀ from funext fun a ↦ by
          dsimp [f, warpCellValue, α]; rw [hnext0]; ring,
        integral_mul_const, integral_sub (integrableOn_const (hs := measure_ne_top μ (E i l₀)))
          (hα_int i), setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hf_l₀, ← Finset.sum_mul, Finset.sum_sub_distrib, cellProbSum_def]; rfl
  have hbeta_lt : ∀ i : Fin L, 0 < μ.real (E i l₀) →
      |∫ a in E i l₀, α i a ∂μ| < (1 / 2) * μ.real (E i l₀) := fun i hi ↦
    abs_setIntegral_lt_half_measureReal μ (hE_meas i l₀) hi
      (hα_cont i).aestronglyMeasurable fun a ha ↦ abs_kappa_mul_interpOffset_lt_half hL hκ0 hκL ha
  have hbeta_le : ∀ i : Fin L, |∫ a in E i l₀, α i a ∂μ| ≤ (1 / 2) * μ.real (E i l₀) := fun i ↦ by
    by_cases hi : 0 < μ.real (E i l₀)
    · exact (hbeta_lt i hi).le
    · have h0 : μ.real (E i l₀) = 0 := le_antisymm (not_lt.mp hi) measureReal_nonneg
      simp [h0, Measure.restrict_eq_zero.mpr
        ((measureReal_eq_zero_iff (measure_ne_top μ (E i l₀))).mp h0)]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin L, 0 < μ.real (E i l₀) := by
    by_contra hnone; push Not at hnone
    linarith [hS l₀, show cellProbSum μ L l₀ ≤ 0 from by
      rw [cellProbSum_def]; exact Finset.sum_nonpos fun i _ ↦ hnone i]
  have hsum_beta : |∑ i : Fin L, ∫ a in E i l₀, α i a ∂μ| < (1 / 2) * cellProbSum μ L l₀ :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt (by
      have hlt := Finset.sum_lt_sum (fun i _ ↦ hbeta_le i) ⟨i₀, Finset.mem_univ i₀, hbeta_lt i₀ hi₀⟩
      rwa [← Finset.mul_sum, ← cellProbSum_def] at hlt)
  have hcs_l₀ : (∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ∂μ) ^ 2 ≤
      cellProbSum μ L l₀ * ∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ^ 2 ∂μ := by
    have hsq1 : (∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ∂μ) ^ 2 ≤ (∑ i : Fin L,
        Real.sqrt (μ.real (E i l₀)) * Real.sqrt (∫ a in E i l₀, f i l₀ a ^ 2 ∂μ)) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) 2
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul measureReal_nonneg]
      exact Real.sqrt_le_sqrt
        (TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
          (f i l₀) (E i l₀) (measure_ne_top μ _) (hf2_int i l₀))
    have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun i ↦ Real.sqrt (μ.real (E i l₀)))
      (fun i ↦ Real.sqrt (∫ a in E i l₀, f i l₀ a ^ 2 ∂μ))
    rw [show (∑ i : Fin L, Real.sqrt (μ.real (E i l₀)) ^ 2) = cellProbSum μ L l₀ from by
        rw [cellProbSum_def]; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt measureReal_nonneg,
      show (∑ i : Fin L, Real.sqrt (∫ a in E i l₀, f i l₀ a ^ 2 ∂μ) ^ 2) =
        ∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ^ 2 ∂μ from Finset.sum_congr rfl fun i _ ↦
          Real.sq_sqrt (setIntegral_nonneg (hE_meas i l₀) fun _ _ ↦ sq_nonneg _)] at hsq2
    exact hsq1.trans hsq2
  have hql₀_pos : 0 < ∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ^ 2 ∂μ := by
    have hcoeff : 0 < cellProbSum μ L l₀ - ∑ i : Fin L, ∫ a in E i l₀, α i a ∂μ := by
      linarith [(abs_lt.mp hsum_beta).2, hS l₀]
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos (hS l₀).le (not_lt.mp hle)
    linarith [hcs_l₀, show 0 < (∑ i : Fin L, ∫ a in E i l₀, f i l₀ a ∂μ) ^ 2 from by
      rw [hsum_l₀_eq]; exact sq_pos_of_ne_zero (mul_ne_zero hcoeff.ne' hl₀_ne)]
  exact (Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun i _ ↦
    setIntegral_nonneg (hE_meas i l) fun _ _ ↦ sq_nonneg _)
    ⟨l₀, Finset.mem_univ l₀, hql₀_pos⟩).trans_le hsum_cells

theorem posDef_expectedGram_limitWarpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ))
    (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    (expectedGram μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ)).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact expectedGram_isSymm μ _)
    (fun x hx ↦ quadForm_limitWarpMatrix_pos hL μ hμ hκ0 hκL hS x hx)

theorem isStructureLaw_limitWarpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ))
    (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    IsStructureLaw μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ) :=
  isStructureLaw_iff.mpr
    ⟨inferInstance, fun i j ↦ integrable_gramAt_limitWarpMatrix hL μ hμ κ i j,
      posDef_expectedGram_limitWarpMatrix hL μ hμ hκ0 hκL hS⟩

/-! ### 4. Lemma 3 (`lemma:app:assumptions`) and Lemma 1 (`lemma:assumptions`) -/

theorem isStructureLaw_kronecker_one {Θ : Type*} [MeasurableSpace Θ] {L : ℕ} (P : ℕ)
    (μ : Measure Θ) (LOp : Θ → Matrix (Fin L) (Fin L) ℝ) (h : IsStructureLaw μ LOp) :
    IsStructureLaw μ (fun a ↦ LOp a ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) := by
  obtain ⟨hprob, hint, hpd⟩ := isStructureLaw_iff.mp h
  have hgram : ∀ a, gramAt (fun a ↦ LOp a ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) a =
      gramAt LOp a ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ) := fun a ↦ by
    rw [gramAt_def, gramAt_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hint' : ∀ i j : Fin L × Fin P,
      Integrable (fun a ↦ gramAt (fun a ↦ LOp a ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) a i j) μ :=
    fun ⟨l₁, p₁⟩ ⟨l₂, p₂⟩ ↦ by
      simp_rw [hgram, Matrix.kronecker_apply, Matrix.one_apply]
      split_ifs
      · simpa only [mul_one] using hint l₁ l₂
      · simp only [mul_zero]; exact integrable_zero _ _ _
  have hexp : expectedGram μ (fun a ↦ LOp a ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) =
      expectedGram μ LOp ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ) := by
    ext ⟨l₁, p₁⟩ ⟨l₂, p₂⟩
    simp only [expectedGram_apply, hgram, Matrix.kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp
  exact isStructureLaw_iff.mpr ⟨hprob, hint', by rw [hexp]; exact hpd.kronecker Matrix.PosDef.one⟩

theorem exists_sigma0_posDef_warpMatrix {L D W : ℕ} (hL : 0 < L)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ))
    (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    ∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      (expectedGram μ (fun a ↦ warpMatrix L (warpFunc a) σ κ)).PosDef := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let M_star := expectedGram μ (fun a ↦ limitWarpMatrix L (warpFunc a) κ)
  have hM_star := posDef_expectedGram_limitWarpMatrix hL μ hμ hκ0 hκL hS
  let ρ := hM_star.isHermitian.minEigenvalue
  have hρ : 0 < ρ := hM_star.minEigenvalue_pos
  let ε := ρ / (2 * (L : ℝ))
  obtain ⟨σ₀, hσ₀_gt, hσ₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      Metric.tendsto_nhds.mp (tendsto_expectedGram_warpMatrix hL μ hμ κ i j) ε
        (div_pos hρ (mul_pos two_pos (Nat.cast_pos.mpr hL))))
  refine ⟨σ₀, hσ₀_gt, fun σ hσ ↦ ?_⟩
  have hM_σ_psd := expectedGram_posSemidef μ (fun a ↦ warpMatrix L (warpFunc a) σ κ)
    (fun i j ↦ integrable_gramAt_warpMatrix hL μ hμ σ κ i j)
  have heig_sub := hM_σ_psd.isHermitian.abs_minEigenvalue_sub_le_of_entry_le hM_star.isHermitian
    (fun i j ↦ by simpa only [Real.norm_eq_abs, ← Real.dist_eq] using (hσ₀_sub hσ i j).le)
  have hcard : (Fintype.card (Fin L) : ℝ) * ε = ρ / 2 := by
    simp only [Fintype.card_fin, ε]; field_simp [(Nat.cast_pos.mpr hL).ne']
  rw [hcard] at heig_sub
  exact hM_σ_psd.isHermitian.posDef_iff_minEigenvalue_pos.mpr (by linarith [(abs_le.mp heig_sub).1])

theorem exists_sigma0_isStructureLaw_timeWarp {L P D W : ℕ} (hL : 0 < L) (hP : 0 < P)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκL : κ ≤ (L : ℝ))
    (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    ∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ κ) ∧
      IsStructureLaw μ
        (fun a ↦ warpMatrix L (warpFunc a) σ κ ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) ∧
      0 < @Matrix.IsHermitian.minEigenvalue _ _ _ _ _ ⟨(⟨0, hL⟩, ⟨0, hP⟩)⟩
        (expectedGram μ fun a ↦ warpMatrix L (warpFunc a) σ κ ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ))
        (expectedGram_isHermitian μ _) := by
  have : Nonempty (Fin L × Fin P) := ⟨(⟨0, hL⟩, ⟨0, hP⟩)⟩
  obtain ⟨σ₀, hσ₀, hpd⟩ := exists_sigma0_posDef_warpMatrix hL μ hμ hκ0 hκL hS
  refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hlaw : IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ κ) := isStructureLaw_iff.mpr
    ⟨inferInstance, fun i j ↦ integrable_gramAt_warpMatrix hL μ hμ σ κ i j, hpd σ hσ⟩
  have hlift := isStructureLaw_kronecker_one P μ _ hlaw
  exact ⟨hlaw, hlift, (isStructureLaw_iff.mp hlift).2.2.minEigenvalue_pos⟩

/-- **Lemma 3 (`lemma:app:assumptions`, Eq. (4) scale `κ = 1`)**. -/
theorem lemma_app_assumptions_timeWarp_eq4 {L P D W : ℕ} (hL : 0 < L) (hP : 0 < P)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    ∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ 1) ∧
      IsStructureLaw μ
        (fun a ↦ warpMatrix L (warpFunc a) σ 1 ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) :=
  let ⟨σ₀, hσ₀, h⟩ :=
    exists_sigma0_isStructureLaw_timeWarp hL hP μ hμ zero_le_one (by exact_mod_cast hL) hS
  ⟨σ₀, hσ₀, fun σ hσ ↦ ⟨(h σ hσ).1, (h σ hσ).2.1⟩⟩

/-- **Lemma 3 (`lemma:app:assumptions`, proof line 726 scale `κ = L`)**. -/
theorem lemma_app_assumptions_timeWarp_line726 {L P D W : ℕ} (hL : 0 < L) (hP : 0 < P)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) (hS : ∀ l : Fin L, 0 < cellProbSum μ L l) :
    ∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ (L : ℝ)) ∧
      IsStructureLaw μ
        (fun a ↦ warpMatrix L (warpFunc a) σ (L : ℝ) ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)) :=
  let ⟨σ₀, hσ₀, h⟩ :=
    exists_sigma0_isStructureLaw_timeWarp hL hP μ hμ (Nat.cast_nonneg L) le_rfl hS
  ⟨σ₀, hσ₀, fun σ hσ ↦ ⟨(h σ hσ).1, (h σ hσ).2.1⟩⟩

/-- **Lemma 1 (`lemma:assumptions`, Time Warping case)** from positive ball probability. -/
theorem lemma_assumptions_timeWarp_of_pos_ball {L P D W : ℕ} (hL : 0 < L) (hP : 0 < P)
    (μ : Measure (Fin D → Fin W → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, a ∈ thetaParamSet D W) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hball : 0 < μ.real (warpBallEvent L D W ε)) :
    (∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ 1) ∧
      IsStructureLaw μ
        (fun a ↦ warpMatrix L (warpFunc a) σ 1 ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ))) ∧
    (∃ σ₀ > 0, ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      IsStructureLaw μ (fun a ↦ warpMatrix L (warpFunc a) σ (L : ℝ)) ∧
      IsStructureLaw μ
        (fun a ↦ warpMatrix L (warpFunc a) σ (L : ℝ) ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ))) :=
  let hS := pos_cellProbSum_of_pos_ball μ hε hball
  ⟨lemma_app_assumptions_timeWarp_eq4 hL hP μ hμ hS,
    lemma_app_assumptions_timeWarp_line726 hL hP μ hμ hS⟩

end Papers.arxiv_2503_07687
