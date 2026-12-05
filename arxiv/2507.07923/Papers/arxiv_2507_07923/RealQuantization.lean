module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization
public import Papers.arxiv_2507_07923.Basic

/-!
# One-Dimensional Unconstrained Quantization & Wasserstein Bridge (`arXiv:2507.07923v2`)

This module provides the unified one-dimensional unconstrained quantization API on `ℝ` shared by
both Section 5.2 (dyadic harmonic distribution) and Section 6 (geometric distribution) of
`arXiv:2507.07923v2`, reusing `Metric.openVoronoiCell` from
`PaperLib.Probability.StochasticGeometry.VoronoiTessellation` and bridging directly to
`TauCeti.wassersteinQuantizationError`.

## Main declarations

- `Papers.arxiv_2507_07923.realPointSqDistToSet`: infimal squared distance `inf_{b ∈ s} (x - b)^2`
  from `x ∈ ℝ` to `s ⊆ ℝ`.
- `Papers.arxiv_2507_07923.realDistortionError`: 1D distortion integral
  `∫ x, realPointSqDistToSet x s ∂μℝ`.
- `Papers.arxiv_2507_07923.unconstrainedQuantizationError`: `n`th unconstrained quantization
  error `Q_n^{(u)}(μℝ)` for a measure `μℝ` on `ℝ`.
- `Papers.arxiv_2507_07923.IsUnconstrainedOptimalSet`: unconstrained optimal set of `n`-means on
  `ℝ`, defined using canonical `Metric.openVoronoiCell`.
- `Papers.arxiv_2507_07923.unconstrainedQuantizationError_eq_wassersteinQuantizationError`:
  exact equality `unconstrainedQuantizationError μℝ n =
  (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2` for any probability measure `μℝ` with
  finite second moment and `1 ≤ n`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_07923

/-- Infimum squared distance `inf_{b ∈ s} (x - b)^2` from `x ∈ ℝ` to `s ⊆ ℝ`. -/
def realPointSqDistToSet (x : ℝ) (s : Set ℝ) : ℝ :=
  sInf {r : ℝ | ∃ b ∈ s, r = (x - b) ^ 2}

/-- Definitional equation for `realPointSqDistToSet`. -/
theorem realPointSqDistToSet_def (x : ℝ) (s : Set ℝ) :
    realPointSqDistToSet x s = sInf {r : ℝ | ∃ b ∈ s, r = (x - b) ^ 2} :=
  rfl

/-- Nonnegativity of `realPointSqDistToSet`. -/
theorem realPointSqDistToSet_nonneg (x : ℝ) (s : Set ℝ) :
    0 ≤ realPointSqDistToSet x s := by
  rw [realPointSqDistToSet_def]
  exact Real.sInf_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _

/-- Upper bound `realPointSqDistToSet x s ≤ (x - b)^2` for `b ∈ s`. -/
theorem realPointSqDistToSet_le_of_mem {x : ℝ} {s : Set ℝ} {b : ℝ} (hb : b ∈ s) :
    realPointSqDistToSet x s ≤ (x - b) ^ 2 := by
  rw [realPointSqDistToSet_def]
  exact csInf_le ⟨0, fun r ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨b, hb, rfl⟩

/-- Lower bound `c ≤ realPointSqDistToSet x s` when `s.Nonempty`. -/
theorem le_realPointSqDistToSet {x c : ℝ} {s : Set ℝ} (hs : s.Nonempty)
    (hc : ∀ b ∈ s, c ≤ (x - b) ^ 2) :
    c ≤ realPointSqDistToSet x s := by
  rw [realPointSqDistToSet_def]
  obtain ⟨b₀, hb₀⟩ := hs
  refine le_csInf ⟨(x - b₀) ^ 2, b₀, hb₀, rfl⟩ ?_
  rintro r ⟨b, hb, rfl⟩
  exact hc b hb

/-- Evaluation of `realPointSqDistToSet` on a nonempty finite set as `Finset.inf'`. -/
theorem realPointSqDistToSet_finset_eq_inf' (x : ℝ) {s : Finset ℝ} (hs : s.Nonempty) :
    realPointSqDistToSet x (s : Set ℝ) = s.inf' hs (fun b ↦ (x - b) ^ 2) := by
  refine le_antisymm ?_ (le_realPointSqDistToSet hs fun b hb ↦ Finset.inf'_le _ hb)
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun b ↦ (x - b) ^ 2) hs
  exact (realPointSqDistToSet_le_of_mem hb).trans (Finset.le_inf' hs _ hmin)

/-- Continuity of `x ↦ realPointSqDistToSet x s` for a nonempty finite set `s : Finset ℝ`. -/
theorem continuous_realPointSqDistToSet_finset {s : Finset ℝ} (hs : s.Nonempty) :
    Continuous (fun x : ℝ ↦ realPointSqDistToSet x (s : Set ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x : ℝ ↦ realPointSqDistToSet x ((insert b t : Finset ℝ) : Set ℝ)) =
          fun x : ℝ ↦ min ((x - b) ^ 2) (realPointSqDistToSet x (t : Set ℝ)) := funext fun x ↦ by
        rw [realPointSqDistToSet_finset_eq_inf' x (Finset.insert_nonempty b t),
          realPointSqDistToSet_finset_eq_inf' x ht, Finset.inf'_insert]
      rw [heq]
      exact ((continuous_id.sub continuous_const).pow 2).min (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty.1 ht]
      have heq : (fun x : ℝ ↦ realPointSqDistToSet x ((insert b ∅ : Finset ℝ) : Set ℝ)) =
          fun x : ℝ ↦ (x - b) ^ 2 := funext fun x ↦ by
        rw [realPointSqDistToSet_finset_eq_inf' x (Finset.insert_nonempty b ∅)]
        simp
      rw [heq]
      exact (continuous_id.sub continuous_const).pow 2

/-- Measurability of `x ↦ realPointSqDistToSet x s` for a nonempty finite set `s : Finset ℝ`. -/
@[fun_prop]
theorem measurable_realPointSqDistToSet_finset {s : Finset ℝ} (hs : s.Nonempty) :
    Measurable (fun x : ℝ ↦ realPointSqDistToSet x (s : Set ℝ)) :=
  (continuous_realPointSqDistToSet_finset hs).measurable

/-- Bridge between `realPointSqDistToSet x s` and planar `pointSqDistToSet (toPlane x)`. -/
theorem realPointSqDistToSet_eq_pointSqDistToSet (x : ℝ) (s : Finset ℝ) :
    realPointSqDistToSet x (s : Set ℝ) =
      pointSqDistToSet (toPlane x)
        ((s.image toPlane : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [realPointSqDistToSet_def, pointSqDistToSet_def]
  congr 1
  ext r
  simp only [Finset.mem_coe, Finset.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
  change r = (x - b) ^ 2 ↔ r = ‖toPlane x - toPlane b‖ ^ 2
  rw [← sqDist2D_def, ← sqDistReal_def, toPlane_def, sqDistReal_mkPlane]
  norm_num

/-- Unconstrained 1D distortion error `∫ x, inf_{b ∈ s} (x - b)^2 dμℝ(x)`. -/
def realDistortionError (μℝ : Measure ℝ) (s : Set ℝ) : ℝ :=
  ∫ x, realPointSqDistToSet x s ∂μℝ

/-- Definitional equation for `realDistortionError`. -/
theorem realDistortionError_def (μℝ : Measure ℝ) (s : Set ℝ) :
    realDistortionError μℝ s = ∫ x, realPointSqDistToSet x s ∂μℝ :=
  rfl

/-- Nonnegativity of `realDistortionError`. -/
theorem realDistortionError_nonneg (μℝ : Measure ℝ) (s : Set ℝ) :
    0 ≤ realDistortionError μℝ s :=
  integral_nonneg fun x ↦ realPointSqDistToSet_nonneg x s

/-- Integrability of `realPointSqDistToSet · s` for any finite measure `μℝ` with finite second
moment and nonempty finite `s : Finset ℝ`. -/
theorem integrable_realPointSqDistToSet_finset {μℝ : Measure ℝ} [IsFiniteMeasure μℝ]
    (hμ : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μℝ) {s : Finset ℝ} (hs : s.Nonempty) :
    Integrable (fun x : ℝ ↦ realPointSqDistToSet x (s : Set ℝ)) μℝ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ realPointSqDistToSet x (s : Set ℝ)) μℝ :=
    (measurable_realPointSqDistToSet_finset hs).aestronglyMeasurable
  obtain ⟨b₀, hb₀⟩ := hs
  refine ((hμ.const_mul 2).add (integrable_const (2 * b₀ ^ 2))).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (realPointSqDistToSet_nonneg _ _)]
  calc realPointSqDistToSet x (s : Set ℝ)
      ≤ (x - b₀) ^ 2 := realPointSqDistToSet_le_of_mem hb₀
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * b₀ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x + b₀)]

/-- `n`th unconstrained quantization error `Q_n^{(u)}(μℝ)` for a measure `μℝ` on `ℝ`. -/
def unconstrainedQuantizationError (μℝ : Measure ℝ) (n : ℕ) : ℝ :=
  sInf {q : ℝ | ∃ β : Finset ℝ, 1 ≤ β.card ∧ β.card ≤ n ∧
    q = realDistortionError μℝ (β : Set ℝ)}

/-- Definitional equation for `unconstrainedQuantizationError`. -/
theorem unconstrainedQuantizationError_def (μℝ : Measure ℝ) (n : ℕ) :
    unconstrainedQuantizationError μℝ n =
      sInf {q : ℝ | ∃ β : Finset ℝ, 1 ≤ β.card ∧ β.card ≤ n ∧
        q = realDistortionError μℝ (β : Set ℝ)} :=
  rfl

/-- Nonnegativity of `unconstrainedQuantizationError`. -/
theorem unconstrainedQuantizationError_nonneg (μℝ : Measure ℝ) (n : ℕ) :
    0 ≤ unconstrainedQuantizationError μℝ n := by
  rw [unconstrainedQuantizationError_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hq⟩ ↦ hq ▸ realDistortionError_nonneg _ _

/-- Upper bound `unconstrainedQuantizationError μℝ n ≤ realDistortionError μℝ β` for any nonempty
finite codebook `β : Finset ℝ` of size at most `n`. -/
theorem unconstrainedQuantizationError_le {μℝ : Measure ℝ} {n : ℕ} {β : Finset ℝ}
    (h1 : 1 ≤ β.card) (hn : β.card ≤ n) :
    unconstrainedQuantizationError μℝ n ≤ realDistortionError μℝ (β : Set ℝ) := by
  rw [unconstrainedQuantizationError_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hq⟩ ↦ hq ▸ realDistortionError_nonneg _ _⟩ ⟨β, h1, hn, rfl⟩

/-- Lower bound on `unconstrainedQuantizationError` for `1 ≤ n`. -/
theorem le_unconstrainedQuantizationError {μℝ : Measure ℝ} {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : ∀ β : Finset ℝ, 1 ≤ β.card → β.card ≤ n → c ≤ realDistortionError μℝ (β : Set ℝ)) :
    c ≤ unconstrainedQuantizationError μℝ n := by
  rw [unconstrainedQuantizationError_def]
  refine le_csInf ⟨realDistortionError μℝ (({(0 : ℝ)} : Finset ℝ) : Set ℝ),
    {0}, by simp, by simpa using hn, rfl⟩ ?_
  rintro q ⟨β, h1, hle, rfl⟩
  exact hc β h1 hle

/-- Squared-distance membership characterization of `Metric.openVoronoiCell` on `ℝ`. -/
theorem mem_openVoronoiCell_real_iff_sq {s : Set ℝ} {b x : ℝ} :
    x ∈ Metric.openVoronoiCell s b ↔ ∀ d ∈ s, d ≠ b → (x - b) ^ 2 < (x - d) ^ 2 := by
  simp only [Metric.mem_openVoronoiCell_iff, Real.dist_eq]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← sq_lt_sq]

/-- Unconstrained optimal set of `n`-means for a measure `μℝ` on `ℝ`, using canonical
`Metric.openVoronoiCell`. -/
def IsUnconstrainedOptimalSet (μℝ : Measure ℝ) (n : ℕ) (β : Finset ℝ) : Prop :=
  1 ≤ n ∧ β.card = n ∧
    realDistortionError μℝ (β : Set ℝ) = unconstrainedQuantizationError μℝ n ∧
    ∀ b ∈ β, 0 < μℝ (Metric.openVoronoiCell (β : Set ℝ) b)

/-- Definitional equation for `IsUnconstrainedOptimalSet`. -/
theorem isUnconstrainedOptimalSet_def (μℝ : Measure ℝ) (n : ℕ) (β : Finset ℝ) :
    IsUnconstrainedOptimalSet μℝ n β =
      (1 ≤ n ∧ β.card = n ∧
        realDistortionError μℝ (β : Set ℝ) = unconstrainedQuantizationError μℝ n ∧
        ∀ b ∈ β, 0 < μℝ (Metric.openVoronoiCell (β : Set ℝ) b)) :=
  rfl

/-- Characterization of `IsUnconstrainedOptimalSet`. -/
@[simp, grind =]
theorem isUnconstrainedOptimalSet_iff (μℝ : Measure ℝ) (n : ℕ) (β : Finset ℝ) :
    IsUnconstrainedOptimalSet μℝ n β ↔
      1 ≤ n ∧ β.card = n ∧
        realDistortionError μℝ (β : Set ℝ) = unconstrainedQuantizationError μℝ n ∧
        ∀ b ∈ β, 0 < μℝ (Metric.openVoronoiCell (β : Set ℝ) b) :=
  Iff.rfl

/-- Exact bridge between 1D `unconstrainedQuantizationError μℝ n` and
`TauCeti.wassersteinQuantizationError 2 n μℝ` for any probability measure `μℝ` on `ℝ` with finite
second moment and `1 ≤ n`. -/
theorem unconstrainedQuantizationError_eq_wassersteinQuantizationError
    {μℝ : Measure ℝ} [IsProbabilityMeasure μℝ]
    (hμ : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) μℝ) {n : ℕ} (hn : 1 ≤ n) :
    unconstrainedQuantizationError μℝ n =
      (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2 := by
  have hq : TauCeti.wassersteinQuantizationError 2 n μℝ =
      ⨅ (s : Finset ℝ) (_ : s.Nonempty) (_ : s.card ≤ n),
        eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ :=
    TauCeti.wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist measurable_edist 2 n
  have hterm : ∀ s : Finset ℝ, s.Nonempty →
      eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ =
        ENNReal.ofReal (Real.sqrt (realDistortionError μℝ (s : Set ℝ))) := by
    intro s hs
    have hmeas : AEMeasurable (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) μℝ :=
      Metric.continuous_infEDist.measurable.aemeasurable
    have hrpow : eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ ^ (2 : ℝ) =
        ∫⁻ x, Metric.infEDist x (s : Set ℝ) ^ (2 : ℝ) ∂μℝ :=
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hmeas
    have hfin_int : Integrable (fun x : ℝ ↦ realPointSqDistToSet x (s : Set ℝ)) μℝ :=
      integrable_realPointSqDistToSet_finset hμ hs
    have hae_eq : (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ) ^ (2 : ℝ)) =
        fun x : ℝ ↦ ENNReal.ofReal (realPointSqDistToSet x (s : Set ℝ)) := by
      ext x
      obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun y ↦ dist x y) hs
      have hinf_dist : Metric.infEDist x (s : Set ℝ) = ENNReal.ofReal (dist x b) := by
        refine le_antisymm ?_ (Metric.le_infEDist.2 fun y hy ↦ ?_)
        · exact (Metric.infEDist_le_edist_of_mem hb).trans_eq (edist_dist x b)
        · exact (edist_dist x y).symm ▸ ENNReal.ofReal_le_ofReal (hmin y hy)
      have hpt : realPointSqDistToSet x (s : Set ℝ) = dist x b ^ 2 := by
        refine le_antisymm ?_ (le_realPointSqDistToSet hs fun y hy ↦ ?_)
        · exact (realPointSqDistToSet_le_of_mem hb).trans_eq (by rw [Real.dist_eq, sq_abs])
        · rw [← sq_abs (x - y), ← Real.dist_eq]
          exact pow_le_pow_left₀ dist_nonneg (hmin y hy) 2
      rw [hinf_dist, hpt, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg 2]
    have hnonneg : 0 ≤ realDistortionError μℝ (s : Set ℝ) := realDistortionError_nonneg _ _
    have hsq_eq : eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ ^ (2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (realDistortionError μℝ (s : Set ℝ))) ^ (2 : ℝ) := by
      rw [hrpow, hae_eq, ← ofReal_integral_eq_lintegral_ofReal hfin_int
        (ae_of_all _ fun x ↦ realPointSqDistToSet_nonneg _ _), ← realDistortionError_def]
      simp only [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
        Real.sq_sqrt hnonneg]
    exact le_antisymm
      ((ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq_eq.le)
      ((ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq_eq.ge)
  have hterm_sq : ∀ s : Finset ℝ, s.Nonempty →
      (eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ).toReal ^ 2 =
        realDistortionError μℝ (s : Set ℝ) := fun s hs ↦ by
    rw [hterm s hs, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (realDistortionError_nonneg _ _)]
  have hle2 : (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2 ≤
      unconstrainedQuantizationError μℝ n := by
    refine le_unconstrainedQuantizationError hn
      (c := (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2) fun s hs1 hsn ↦ ?_
    have hs : s.Nonempty := Finset.card_pos.1 (by omega)
    rw [← hterm_sq s hs]
    have hle : TauCeti.wassersteinQuantizationError 2 n μℝ ≤
        eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ := by
      rw [hq]; exact iInf₂_le_of_le s hs (iInf_le _ hsn)
    have hne : eLpNorm (fun x : ℝ ↦ Metric.infEDist x (s : Set ℝ)) 2 μℝ ≠ ⊤ := by
      rw [hterm s hs]; exact ENNReal.ofReal_ne_top
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hne hle) 2
  have hle1 : unconstrainedQuantizationError μℝ n ≤
      (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2 := by
    have hne_w : TauCeti.wassersteinQuantizationError 2 n μℝ ≠ ⊤ := by
      have hle_top : TauCeti.wassersteinQuantizationError 2 n μℝ ≤
          eLpNorm (fun x : ℝ ↦ Metric.infEDist x (({(0 : ℝ)} : Finset ℝ) : Set ℝ)) 2 μℝ := by
        rw [hq]
        exact iInf₂_le_of_le ({(0 : ℝ)} : Finset ℝ) (Finset.singleton_nonempty 0)
          (iInf_le _ (by simpa using hn))
      refine ne_top_of_le_ne_top ?_ hle_top
      rw [hterm _ (Finset.singleton_nonempty 0)]
      exact ENNReal.ofReal_ne_top
    have hsqrt_le : Real.sqrt (unconstrainedQuantizationError μℝ n) ≤
        (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hne_w).1 ?_
      rw [hq]
      refine le_iInf fun s ↦ le_iInf fun hs ↦ le_iInf fun hsn ↦ ?_
      rw [hterm s hs]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
        (unconstrainedQuantizationError_le (Finset.card_pos.2 hs) hsn))
    calc unconstrainedQuantizationError μℝ n
        = Real.sqrt (unconstrainedQuantizationError μℝ n) ^ 2 :=
          (Real.sq_sqrt (unconstrainedQuantizationError_nonneg _ _)).symm
      _ ≤ (TauCeti.wassersteinQuantizationError 2 n μℝ).toReal ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  exact le_antisymm hle1 hle2

end Papers.arxiv_2507_07923

end
