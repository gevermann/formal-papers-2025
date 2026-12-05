module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Foundations for Differentially Private Sequential Change Detection (`arXiv:2509.02768`)

Probability spaces, filtrations, log-likelihood sensitivity and privacy parameters, CUSUM and
DP-CUSUM statistics and stopping times, fixed-horizon and sequential differential privacy
predicates, average run length (ARL), conditional essential supremum, and Lorden's worst-case
average detection delay (WADD) for Liyan Xie and Ruizhi Zhang, *Sequential Change Detection with
Differential Privacy* (`TIT_final.tex`, `arXiv:2509.02768`).

## Main declarations

- **Measures and noise laws**:
  `Papers.arxiv_2509_02768.dpNoiseMeasure`, `Papers.arxiv_2509_02768.dataStreamLaw`,
  `Papers.arxiv_2509_02768.preChangeStreamLaw`, `Papers.arxiv_2509_02768.dpNoiseLaw`,
  `Papers.arxiv_2509_02768.ambientLaw`, `Papers.arxiv_2509_02768.preChangeAmbientLaw`.
- **Filtrations**:
  `Papers.arxiv_2509_02768.dataFiltration`,
  `Papers.arxiv_2509_02768.ambientDataFiltration`,
  `Papers.arxiv_2509_02768.ambientFullFiltration`.
- **Sensitivity and privacy parameters**:
  `Papers.arxiv_2509_02768.llrSensitivity`, `Papers.arxiv_2509_02768.privacyFactor`,
  `Papers.arxiv_2509_02768.tailQuantileLevel`.
- **Statistics and stopping times**:
  `Papers.arxiv_2509_02768.cusumStat`, `Papers.arxiv_2509_02768.cusumStop`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStat`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop`,
  `Papers.arxiv_2509_02768.dpCusumStat`, `Papers.arxiv_2509_02768.dpCusumStop`.
- **Differential privacy, ARL, and WADD**:
  `Papers.arxiv_2509_02768.IsFixedPureDP`, `Papers.arxiv_2509_02768.PrefixNeighbors`,
  `Papers.arxiv_2509_02768.IsSeqPureDP`, `Papers.arxiv_2509_02768.IsSeqPureDPFrom`,
  `Papers.arxiv_2509_02768.arl`, `Papers.arxiv_2509_02768.classicalArl`,
  `Papers.arxiv_2509_02768.condEssSup`, `Papers.arxiv_2509_02768.wadd`,
  `Papers.arxiv_2509_02768.classicalWadd`.

## Source correspondence

From `TIT_final.tex`:

- `\label{eq:data_model}`: `Papers.arxiv_2509_02768.dataStreamLaw`,
  `Papers.arxiv_2509_02768.preChangeStreamLaw`, `Papers.arxiv_2509_02768.dataFiltration`.
- `\label{eq:optCUSUM}`: `Papers.arxiv_2509_02768.arl`,
  `Papers.arxiv_2509_02768.classicalArl`, `Papers.arxiv_2509_02768.condEssSup`,
  `Papers.arxiv_2509_02768.wadd`, `Papers.arxiv_2509_02768.classicalWadd`.
- `\label{eq:1}` and `\label{eq:stCUSUM}`: `Papers.arxiv_2509_02768.cusumStat`,
  `Papers.arxiv_2509_02768.cusumStop`.
- Fixed-database $\epsilon$-DP definition (L221): `Papers.arxiv_2509_02768.IsFixedPureDP` and
  `Papers.arxiv_2509_02768.isFixedPureDP_iff_isSeedDifferentiallyPrivate`.
- `\label{dpdef}` and `\label{eq:dp_def}`: `Papers.arxiv_2509_02768.PrefixNeighbors`,
  `Papers.arxiv_2509_02768.IsSeqPureDP`.
- `\label{def:sensi}`: `Papers.arxiv_2509_02768.llrSensitivity`.
- `\label{eq:dp-cusum-stat}` and `\label{eq:dp-cusum-stop}`:
  `Papers.arxiv_2509_02768.dpNoiseMeasure`, `Papers.arxiv_2509_02768.dpNoiseLaw`,
  `Papers.arxiv_2509_02768.ambientLaw`, `Papers.arxiv_2509_02768.preChangeAmbientLaw`,
  `Papers.arxiv_2509_02768.ambientDataFiltration`,
  `Papers.arxiv_2509_02768.ambientFullFiltration`, `Papers.arxiv_2509_02768.dpCusumStat`,
  `Papers.arxiv_2509_02768.dpCusumStop`, `Papers.arxiv_2509_02768.relaxedDpCusumStat`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop`, `Papers.arxiv_2509_02768.IsSeqPureDPFrom`.
- `\label{eq:h}`: `Papers.arxiv_2509_02768.privacyFactor`.
- `\label{eq:Adelta}`: `Papers.arxiv_2509_02768.tailQuantileLevel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_02768

private lemma natCast_eq_some (m : ℕ) : (m : WithTop ℕ) = WithTop.some m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, ih]; rfl

private lemma sInf_image_coe_pos_eq_hittingAfter {Ω : Type*} (u : ℕ → Ω → ℝ) (B : ℝ)
    (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B ≤ u t ω}) =
      hittingAfter u (Set.Ici B) 1 ω := by
  classical
  rw [hittingAfter_def]
  simp only [mem_Ici]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hne : {i : ℕ | 1 ≤ i ∧ B ≤ u i ω}.Nonempty := ⟨j, hj⟩
    refine le_antisymm ?_ (le_sInf ?_)
    · exact sInf_le ⟨sInf {i : ℕ | 1 ≤ i ∧ B ≤ u i ω}, Nat.sInf_mem hne, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {t : ℕ | 0 < t ∧ B ≤ u t ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ h ⟨t, ht⟩
    simp [hemp]

private lemma sInf_image_coe_pos_le_iff {Ω : Type*} {u : ℕ → Ω → ℝ} {B : ℝ} {n : ℕ} {ω : Ω} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B ≤ u t ω}) ≤ (n : WithTop ℕ) ↔
      ∃ k, 0 < k ∧ k ≤ n ∧ B ≤ u k ω := by
  rw [sInf_image_coe_pos_eq_hittingAfter, natCast_eq_some, hittingAfter_le_iff]
  simp only [mem_Ici]
  exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hkB⟩ ↦ ⟨k, hk1, hkn, hkB⟩,
    fun ⟨k, hk0, hkn, hkB⟩ ↦ ⟨k, ⟨hk0, hkn⟩, hkB⟩⟩

private lemma sInf_image_coe_pos_eq_top_iff {Ω : Type*} {u : ℕ → Ω → ℝ} {B : ℝ} {ω : Ω} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B ≤ u t ω}) = ⊤ ↔
      ∀ t : ℕ, 0 < t → u t ω < B := by
  rw [sInf_image_coe_pos_eq_hittingAfter, hittingAfter_eq_top_iff]
  simp only [mem_Ici, not_le]
  exact Iff.rfl

private lemma one_le_sInf_image_coe_pos {Ω : Type*} (u : ℕ → Ω → ℝ) (B : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B ≤ u t ω}) := by
  rw [sInf_image_coe_pos_eq_hittingAfter]
  exact le_hittingAfter ω

private lemma sInf_image_coe_pos_mono_threshold {Ω : Type*} (u : ℕ → Ω → ℝ) {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (ω : Ω) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B₁ ≤ u t ω}) ≤
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ B₂ ≤ u t ω}) := by
  refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, hbt⟩, rfl⟩
  exact sInf_le ⟨t, ⟨ht, hB.trans hbt⟩, rfl⟩

/-! ### Noise laws, sequential stream measures, and ambient product spaces -/

section Measures

/-- Zero-mean Laplace noise measure $\mathrm{Lap}(\mathrm{scale})$ for $\mathrm{scale} > 0$,
degenerating cleanly to the point mass $\delta_0$ when $\mathrm{scale} \le 0$ so that noise
measures always remain probability laws. -/
noncomputable def dpNoiseMeasure (scale : ℝ) : Measure ℝ :=
  if 0 < scale then TauCeti.Probability.laplaceMeasure 0 scale else Measure.dirac 0

lemma dpNoiseMeasure_def (scale : ℝ) : dpNoiseMeasure scale =
    if 0 < scale then TauCeti.Probability.laplaceMeasure 0 scale else Measure.dirac 0 := rfl

@[simp, grind =] lemma dpNoiseMeasure_of_pos {scale : ℝ} (hs : 0 < scale) :
    dpNoiseMeasure scale = TauCeti.Probability.laplaceMeasure 0 scale := ite_eq_left hs

@[simp, grind =] lemma dpNoiseMeasure_of_nonpos {scale : ℝ} (hs : scale ≤ 0) :
    dpNoiseMeasure scale = Measure.dirac 0 := ite_eq_right hs.not_gt

/-- `dpNoiseMeasure scale` is a probability measure for every `scale : ℝ`. -/
instance instIsProbabilityMeasureDpNoiseMeasure (scale : ℝ) :
    IsProbabilityMeasure (dpNoiseMeasure scale) := by
  by_cases hs : 0 < scale
  · rw [dpNoiseMeasure_of_pos hs]
    exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  · rw [dpNoiseMeasure_of_nonpos (not_lt.mp hs)]; infer_instance

/-- Stream distribution $\mathbf{P}_\tau$ on $\mathbb{N} \to E$ under changepoint $\tau$:
coordinates $t < \tau$ follow the pre-change law $\mu_0$ and coordinates $t \ge \tau$ follow the
post-change law $\mu_1$ ($\tau = 0$ puts all coordinates in $\mu_1$). -/
noncomputable def dataStreamLaw {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (τ : ℕ) : Measure (ℕ → E) :=
  Measure.infinitePi fun t ↦ if t < τ then μ₀ else μ₁

lemma dataStreamLaw_def {E : Type*} [MeasurableSpace E] (μ₀ μ₁ : Measure E) (τ : ℕ) :
    dataStreamLaw μ₀ μ₁ τ = Measure.infinitePi fun t ↦ if t < τ then μ₀ else μ₁ := rfl

/-- Pre-change i.i.d. stream distribution $\mathbf{P}_\infty$ on $\mathbb{N} \to E$ where every
observation follows $\mu_0$. -/
noncomputable def preChangeStreamLaw {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) : Measure (ℕ → E) :=
  Measure.infinitePi fun _ ↦ μ₀

lemma preChangeStreamLaw_def {E : Type*} [MeasurableSpace E] (μ₀ : Measure E) :
    preChangeStreamLaw μ₀ = Measure.infinitePi fun _ ↦ μ₀ := rfl

/-- Under probability marginals, `dataStreamLaw μ₀ μ₁ τ` is a probability measure. -/
instance instIsProbabilityMeasureDataStreamLaw {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (τ : ℕ) :
    IsProbabilityMeasure (dataStreamLaw μ₀ μ₁ τ) := by
  rw [dataStreamLaw_def]
  have hprob : ∀ t : ℕ, IsProbabilityMeasure (if t < τ then μ₀ else μ₁) := fun t ↦ by
    split_ifs <;> infer_instance
  infer_instance

/-- Under a probability marginal, `preChangeStreamLaw μ₀` is a probability measure. -/
instance instIsProbabilityMeasurePreChangeStreamLaw {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (preChangeStreamLaw μ₀) := by
  rw [preChangeStreamLaw_def]; infer_instance

@[simp, grind =] lemma dataStreamLaw_zero {E : Type*} [MeasurableSpace E] (μ₀ μ₁ : Measure E) :
    dataStreamLaw μ₀ μ₁ 0 = preChangeStreamLaw μ₁ := by
  simp [dataStreamLaw_def, preChangeStreamLaw_def]

@[simp, grind =] lemma dataStreamLaw_self {E : Type*} [MeasurableSpace E] (μ₀ : Measure E) (τ : ℕ) :
    dataStreamLaw μ₀ μ₀ τ = preChangeStreamLaw μ₀ := by
  simp [dataStreamLaw_def, preChangeStreamLaw_def]

lemma dataStreamLaw_map_eval {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (τ k : ℕ) :
    (dataStreamLaw μ₀ μ₁ τ).map (fun x : ℕ → E ↦ x k) = if k < τ then μ₀ else μ₁ := by
  have hprob : ∀ t : ℕ, IsProbabilityMeasure (if t < τ then μ₀ else μ₁) := fun t ↦ by
    split_ifs <;> infer_instance
  rw [dataStreamLaw_def]; exact Measure.infinitePi_map_eval (fun t ↦ if t < τ then μ₀ else μ₁) k

lemma preChangeStreamLaw_map_eval {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (k : ℕ) :
    (preChangeStreamLaw μ₀).map (fun x : ℕ → E ↦ x k) = μ₀ := by
  rw [preChangeStreamLaw_def]; exact Measure.infinitePi_map_eval (fun _ ↦ μ₀) k

/-- Joint DP-CUSUM Laplace noise law over $(Z, W)$ where both $(Z_t)_{t \ge 1}$ and $W$ have
scale $\mathrm{scale}$. -/
noncomputable def dpNoiseLaw (scale : ℝ) : Measure ((ℕ → ℝ) × ℝ) :=
  (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale).prod (dpNoiseMeasure scale)

lemma dpNoiseLaw_def (scale : ℝ) : dpNoiseLaw scale =
    (Measure.infinitePi fun _ ↦ dpNoiseMeasure scale).prod (dpNoiseMeasure scale) := rfl

/-- `dpNoiseLaw scale` is a probability measure for every `scale : ℝ`. -/
instance instIsProbabilityMeasureDpNoiseLaw (scale : ℝ) :
    IsProbabilityMeasure (dpNoiseLaw scale) := by rw [dpNoiseLaw_def]; infer_instance

lemma dpNoiseLaw_map_fst (scale : ℝ) :
    (dpNoiseLaw scale).map Prod.fst = Measure.infinitePi fun _ ↦ dpNoiseMeasure scale := by
  rw [dpNoiseLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

lemma dpNoiseLaw_map_snd (scale : ℝ) :
    (dpNoiseLaw scale).map Prod.snd = dpNoiseMeasure scale := by
  rw [dpNoiseLaw_def, Measure.map_snd_prod, measure_univ, one_smul]

lemma dpNoiseLaw_map_eval (scale : ℝ) (k : ℕ) :
    (dpNoiseLaw scale).map (fun p : (ℕ → ℝ) × ℝ ↦ p.1 k) = dpNoiseMeasure scale := by
  rw [show (fun p : (ℕ → ℝ) × ℝ ↦ p.1 k) = (fun z : ℕ → ℝ ↦ z k) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst, dpNoiseLaw_map_fst,
    Measure.infinitePi_map_eval]

/-- Joint ambient probability measure $\mathbf{P}_\tau$ over $(X, (Z, W))$ for changepoint $\tau$
and DP Laplace noise scale $\mathrm{scale}$. -/
noncomputable def ambientLaw {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (τ : ℕ) (scale : ℝ) : Measure ((ℕ → E) × (ℕ → ℝ) × ℝ) :=
  (dataStreamLaw μ₀ μ₁ τ).prod (dpNoiseLaw scale)

lemma ambientLaw_def {E : Type*} [MeasurableSpace E] (μ₀ μ₁ : Measure E) (τ : ℕ) (scale : ℝ) :
    ambientLaw μ₀ μ₁ τ scale = (dataStreamLaw μ₀ μ₁ τ).prod (dpNoiseLaw scale) := rfl

/-- Joint pre-change ambient probability measure $\mathbf{P}_\infty$ over $(X, (Z, W))$ where all
observations follow $\mu_0$ and Laplace noise has scale $\mathrm{scale}$. -/
noncomputable def preChangeAmbientLaw {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) (scale : ℝ) : Measure ((ℕ → E) × (ℕ → ℝ) × ℝ) :=
  (preChangeStreamLaw μ₀).prod (dpNoiseLaw scale)

lemma preChangeAmbientLaw_def {E : Type*} [MeasurableSpace E] (μ₀ : Measure E) (scale : ℝ) :
    preChangeAmbientLaw μ₀ scale = (preChangeStreamLaw μ₀).prod (dpNoiseLaw scale) := rfl

/-- Under probability marginals, `ambientLaw μ₀ μ₁ τ scale` is a probability measure. -/
instance instIsProbabilityMeasureAmbientLaw {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (τ : ℕ)
    (scale : ℝ) : IsProbabilityMeasure (ambientLaw μ₀ μ₁ τ scale) := by
  rw [ambientLaw_def]; infer_instance

/-- Under a probability marginal, `preChangeAmbientLaw μ₀ scale` is a probability measure. -/
instance instIsProbabilityMeasurePreChangeAmbientLaw {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (scale : ℝ) :
    IsProbabilityMeasure (preChangeAmbientLaw μ₀ scale) := by
  rw [preChangeAmbientLaw_def]; infer_instance

@[simp, grind =] lemma ambientLaw_zero {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (scale : ℝ) :
    ambientLaw μ₀ μ₁ 0 scale = preChangeAmbientLaw μ₁ scale := by
  rw [ambientLaw_def, dataStreamLaw_zero, preChangeAmbientLaw_def]

@[simp, grind =] lemma ambientLaw_self {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) (τ : ℕ) (scale : ℝ) :
    ambientLaw μ₀ μ₀ τ scale = preChangeAmbientLaw μ₀ scale := by
  rw [ambientLaw_def, dataStreamLaw_self, preChangeAmbientLaw_def]

lemma ambientLaw_map_fst {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (τ : ℕ) (scale : ℝ) :
    (ambientLaw μ₀ μ₁ τ scale).map Prod.fst = dataStreamLaw μ₀ μ₁ τ := by
  rw [ambientLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

lemma ambientLaw_map_snd {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (τ : ℕ) (scale : ℝ) :
    (ambientLaw μ₀ μ₁ τ scale).map Prod.snd = dpNoiseLaw scale := by
  rw [ambientLaw_def, Measure.map_snd_prod, measure_univ, one_smul]

lemma ambientLaw_map_thresh {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (τ : ℕ) (scale : ℝ) :
    (ambientLaw μ₀ μ₁ τ scale).map (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.2) =
      dpNoiseMeasure scale := by
  rw [show (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, ambientLaw_map_snd, dpNoiseLaw_map_snd]

end Measures

/-! ### Data and full filtrations -/

section Filtrations

/-- Data filtration $\mathscr{F}_t = \sigma(X_1, \dots, X_t)$ on the stream space $\mathbb{N} \to E$
with trivial $\sigma$-algebra $\mathscr{F}_0 = \bot$ at time $0$. -/
def dataFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) :=
  prefixFiltration (fun k (x : ℕ → E) ↦ x k) (fun k ↦ measurable_pi_apply k)

lemma dataFiltration_def (E : Type*) [MeasurableSpace E] (n : ℕ) :
    dataFiltration E n =
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun x : ℕ → E ↦ x k) inferInstance :=
  rfl

@[simp, grind =]
lemma dataFiltration_zero (E : Type*) [MeasurableSpace E] : dataFiltration E 0 = ⊥ :=
  prefixFiltration_zero _ _

lemma measurable_dataFiltration_of_lt {E : Type*} [MeasurableSpace E] {k n : ℕ} (hk : k < n) :
    Measurable[dataFiltration E n] (fun x : ℕ → E ↦ x k) :=
  measurable_prefixFiltration_of_lt _ _ hk

lemma measurable_dataFiltration_succ (E : Type*) [MeasurableSpace E] (k : ℕ) :
    Measurable[dataFiltration E (k + 1)] (fun x : ℕ → E ↦ x k) :=
  measurable_prefixFiltration_succ _ _ k

/-- Data-only filtration $\mathscr{F}_t = \sigma(X_1, \dots, X_t)$ lifted to the ambient space
$(X, Z, W)$, remaining trivial at time $0$. -/
def ambientDataFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ)) :=
  prefixFiltration (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
    (fun k ↦ (measurable_pi_apply k).comp measurable_fst)

lemma ambientDataFiltration_def (E : Type*) [MeasurableSpace E] (n : ℕ) :
    ambientDataFiltration E n =
      ⨆ (k : ℕ) (_ : k < n),
        MeasurableSpace.comap (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.1 k) inferInstance :=
  rfl

@[simp, grind =]
lemma ambientDataFiltration_zero (E : Type*) [MeasurableSpace E] :
    ambientDataFiltration E 0 = ⊥ :=
  prefixFiltration_zero _ _

lemma measurable_ambientDataFiltration_of_lt {E : Type*} [MeasurableSpace E] {k n : ℕ}
    (hk : k < n) :
    Measurable[ambientDataFiltration E n] (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.1 k) :=
  measurable_prefixFiltration_of_lt _ _ hk

lemma measurable_ambientDataFiltration_succ (E : Type*) [MeasurableSpace E] (k : ℕ) :
    Measurable[ambientDataFiltration E (k + 1)] (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.1 k) :=
  measurable_prefixFiltration_succ _ _ k

/-- Full observable filtration at step $n$ on $(X, Z, W)$: includes the threshold noise $W$ from
time $0$ together with $(X_k, Z_k)$ for $k < n$. -/
def ambientFullFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ)) where
  seq n := MeasurableSpace.comap (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.2) inferInstance ⊔
    ⨆ (k : ℕ) (_ : k < n),
      MeasurableSpace.comap (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ (ω.1 k, ω.2.1 k)) inferInstance
  mono' _ _ hmn := sup_le_sup_left (biSup_mono fun _ hk ↦ hk.trans_le hmn) _
  le' _ := sup_le (measurable_snd.comp measurable_snd).comap_le
    (iSup₂_le fun k _ ↦ (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))).comap_le)

lemma ambientFullFiltration_def (E : Type*) [MeasurableSpace E] (n : ℕ) :
    ambientFullFiltration E n =
      MeasurableSpace.comap (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.2) inferInstance ⊔
        ⨆ (k : ℕ) (_ : k < n),
          MeasurableSpace.comap (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ (ω.1 k, ω.2.1 k)) inferInstance :=
  rfl

lemma ambientDataFiltration_le_ambientFullFiltration (E : Type*) [MeasurableSpace E] :
    ambientDataFiltration E ≤ ambientFullFiltration E := by
  intro n
  refine iSup₂_le fun k hk ↦ le_trans ?_ le_sup_right
  refine le_iSup₂_of_le k hk ?_
  change MeasurableSpace.comap (Prod.fst ∘ fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ (ω.1 k, ω.2.1 k))
      inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

lemma measurable_threshold_ambientFullFiltration (E : Type*) [MeasurableSpace E] (n : ℕ) :
    Measurable[ambientFullFiltration E n] (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.2) :=
  (comap_measurable _).mono le_sup_left le_rfl

lemma measurable_data_ambientFullFiltration_of_lt {E : Type*} [MeasurableSpace E] {k n : ℕ}
    (hk : k < n) :
    Measurable[ambientFullFiltration E n] (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.1 k) :=
  (measurable_ambientDataFiltration_of_lt hk).mono
    (ambientDataFiltration_le_ambientFullFiltration E n) le_rfl

lemma measurable_noise_ambientFullFiltration_of_lt {E : Type*} [MeasurableSpace E] {k n : ℕ}
    (hk : k < n) :
    Measurable[ambientFullFiltration E n] (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.1 k) := by
  have hm : Measurable[MeasurableSpace.comap
      (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ (ω.1 k, ω.2.1 k)) inferInstance]
      (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ ω.2.1 k) :=
    measurable_snd.comp (comap_measurable _)
  exact hm.mono (le_trans (le_iSup₂_of_le k hk le_rfl) le_sup_right) le_rfl

end Filtrations

/-! ### LLR sensitivity, privacy scaling factor, and tail quantile threshold -/

section Parameters

/-- Global sensitivity $\Delta(\ell) := \sup_{x, y} \lvert \ell(x) - \ell(y) \rvert$ of the
log-likelihood ratio function $\ell$. -/
noncomputable def llrSensitivity {E : Type*} (ℓ : E → ℝ) : ℝ :=
  sSup (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|)

lemma llrSensitivity_def {E : Type*} (ℓ : E → ℝ) :
    llrSensitivity ℓ = sSup (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|) := rfl

lemma llrSensitivity_nonneg {E : Type*} (ℓ : E → ℝ) : 0 ≤ llrSensitivity ℓ := by
  rw [llrSensitivity_def]
  exact Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact abs_nonneg _)

lemma abs_sub_le_llrSensitivity {E : Type*} {ℓ : E → ℝ}
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|)) (x y : E) :
    |ℓ x - ℓ y| ≤ llrSensitivity ℓ :=
  le_csSup hbdd ⟨(x, y), rfl⟩

lemma llrSensitivity_le {E : Type*} [Nonempty E] {ℓ : E → ℝ} {M : ℝ}
    (hle : ∀ x y : E, |ℓ x - ℓ y| ≤ M) : llrSensitivity ℓ ≤ M := by
  rw [llrSensitivity_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hle x y)

/-- Effective privacy scaling factor $h(\epsilon, \Delta) = \min(\epsilon / (2\Delta), 1)$ when
$\Delta > 0$, and $1$ when $\Delta \le 0$ (avoiding zero-division artifacts at $\Delta = 0$). -/
noncomputable def privacyFactor (ε Δ : ℝ) : ℝ :=
  if 0 < Δ then min (ε / (2 * Δ)) 1 else 1

lemma privacyFactor_def (ε Δ : ℝ) :
    privacyFactor ε Δ = if 0 < Δ then min (ε / (2 * Δ)) 1 else 1 := rfl

@[simp, grind =]
lemma privacyFactor_of_pos (ε : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    privacyFactor ε Δ = min (ε / (2 * Δ)) 1 :=
  ite_eq_left hΔ

@[simp, grind =]
lemma privacyFactor_of_nonpos (ε : ℝ) {Δ : ℝ} (hΔ : Δ ≤ 0) :
    privacyFactor ε Δ = 1 :=
  ite_eq_right hΔ.not_gt

lemma privacyFactor_le_one (ε Δ : ℝ) : privacyFactor ε Δ ≤ 1 := by
  by_cases hΔ : 0 < Δ
  · rw [privacyFactor_of_pos ε hΔ]; exact min_le_right _ _
  · rw [privacyFactor_of_nonpos ε (not_lt.mp hΔ)]

lemma privacyFactor_nonneg {ε : ℝ} (hε : 0 ≤ ε) (Δ : ℝ) : 0 ≤ privacyFactor ε Δ := by
  by_cases hΔ : 0 < Δ
  · rw [privacyFactor_of_pos ε hΔ]
    exact le_min (div_nonneg hε (mul_nonneg two_pos.le hΔ.le)) zero_le_one
  · rw [privacyFactor_of_nonpos ε (not_lt.mp hΔ)]
    exact zero_le_one

lemma privacyFactor_pos {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) : 0 < privacyFactor ε Δ := by
  by_cases hΔ : 0 < Δ
  · rw [privacyFactor_of_pos ε hΔ]
    exact lt_min (div_pos hε (mul_pos two_pos hΔ)) zero_lt_one
  · rw [privacyFactor_of_nonpos ε (not_lt.mp hΔ)]
    exact zero_lt_one

lemma privacyFactor_mul_le {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    privacyFactor ε Δ * (2 * Δ) ≤ ε := by
  rcases hΔ.eq_or_lt with rfl | hpos
  · simp [hε]
  · rw [privacyFactor_of_pos ε hpos]
    calc min (ε / (2 * Δ)) 1 * (2 * Δ)
        ≤ (ε / (2 * Δ)) * (2 * Δ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg two_pos.le hpos.le)
      _ = ε := div_mul_cancel₀ ε (mul_pos two_pos hpos).ne'

/-- Distribution-dependent threshold $A_\delta$ for $\delta$-DP-CUSUM:
$A_\delta = \inf\{t \ge 0 : \max_{i=0,1} \mathbf{P}_{X \sim \mu_i}(2 \lvert \ell(X) \rvert \ge t)
\le \delta / 2\}$. -/
noncomputable def tailQuantileLevel {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (ℓ : E → ℝ) (δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ μ₀ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
    μ₁ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)}

lemma tailQuantileLevel_def {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (ℓ : E → ℝ) (δ : ℝ) :
    tailQuantileLevel μ₀ μ₁ ℓ δ =
      sInf {t : ℝ | 0 ≤ t ∧ μ₀ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
        μ₁ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)} := rfl

lemma tailQuantileLevel_nonneg {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (ℓ : E → ℝ) (δ : ℝ) :
    0 ≤ tailQuantileLevel μ₀ μ₁ ℓ δ := by
  rw [tailQuantileLevel_def]
  exact Real.sInf_nonneg fun _ ht ↦ ht.1

lemma tailQuantileLevel_le_of_mem {E : Type*} [MeasurableSpace E]
    {μ₀ μ₁ : Measure E} {ℓ : E → ℝ} {δ t : ℝ} (ht0 : 0 ≤ t)
    (h0 : μ₀ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2))
    (h1 : μ₁ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)) :
    tailQuantileLevel μ₀ μ₁ ℓ δ ≤ t := by
  rw [tailQuantileLevel_def]
  exact csInf_le ⟨0, fun _ hu ↦ hu.1⟩ ⟨ht0, h0, h1⟩

end Parameters

/-! ### Statistics and stopping times for CUSUM and DP-CUSUM -/

section StatisticsAndStoppingTimes

/-- Classical recursive CUSUM statistic $S_0 = 0$, $S_t = \max(0, S_{t-1}) + \ell(X_t)$
with $0$-based stream indexing ($X_t = x(t-1)$), matching `\label{eq:1}` and Algorithm 1. -/
noncomputable def cusumStat {E : Type*} (ℓ : E → ℝ) : ℕ → (ℕ → E) → ℝ
  | 0, _ => 0
  | t + 1, x => max 0 (cusumStat ℓ t x) + ℓ (x t)

lemma cusumStat_def {E : Type*} (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) :
    cusumStat ℓ t x =
      match t with | 0 => 0 | k + 1 => max 0 (cusumStat ℓ k x) + ℓ (x k) := by
  cases t <;> rfl

@[simp, grind =]
lemma cusumStat_zero {E : Type*} (ℓ : E → ℝ) (x : ℕ → E) :
    cusumStat ℓ 0 x = 0 := rfl

@[simp, grind =]
lemma cusumStat_succ {E : Type*} (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) :
    cusumStat ℓ (t + 1) x = max 0 (cusumStat ℓ t x) + ℓ (x t) := rfl

lemma stronglyAdapted_cusumStat {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) :
    StronglyAdapted (dataFiltration E) (cusumStat ℓ) := by
  intro t
  induction t with
  | zero =>
    let _ : MeasurableSpace (ℕ → E) := dataFiltration E 0
    exact stronglyMeasurable_const
  | succ k ih =>
    have hprev : StronglyMeasurable[dataFiltration E (k + 1)]
        (fun x ↦ max 0 (cusumStat ℓ k x)) := by
      let _ : MeasurableSpace (ℕ → E) := dataFiltration E (k + 1)
      exact stronglyMeasurable_const.sup (ih.mono ((dataFiltration E).mono (Nat.le_succ k)))
    exact hprev.add (hℓ.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable

lemma stronglyAdapted_cusumStat_ambient {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) :
    StronglyAdapted (ambientDataFiltration E)
      (fun t (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ cusumStat ℓ t ω.1) := by
  intro t
  induction t with
  | zero =>
    let _ : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ) := ambientDataFiltration E 0
    exact stronglyMeasurable_const
  | succ k ih =>
    have hprev : StronglyMeasurable[ambientDataFiltration E (k + 1)]
        (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦ max 0 (cusumStat ℓ k ω.1)) := by
      let _ : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ) := ambientDataFiltration E (k + 1)
      exact stronglyMeasurable_const.sup (ih.mono ((ambientDataFiltration E).mono (Nat.le_succ k)))
    exact hprev.add (hℓ.comp (measurable_ambientDataFiltration_succ E k)).stronglyMeasurable

/-- Classical CUSUM stopping time $T(b) = \inf\{t > 0 : S_t \ge b\}$ in
$\mathrm{WithTop}\,\mathbb{N}$. -/
noncomputable def cusumStop {E : Type*} (ℓ : E → ℝ) (b : ℝ) (x : ℕ → E) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ b ≤ cusumStat ℓ t x})

lemma cusumStop_def {E : Type*} (ℓ : E → ℝ) (b : ℝ) (x : ℕ → E) :
    cusumStop ℓ b x =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 0 < t ∧ b ≤ cusumStat ℓ t x}) := rfl

lemma cusumStop_eq_hittingAfter {E : Type*} (ℓ : E → ℝ) (b : ℝ) :
    cusumStop ℓ b = hittingAfter (cusumStat ℓ) (Set.Ici b) 1 :=
  funext (sInf_image_coe_pos_eq_hittingAfter (cusumStat ℓ) b)

lemma cusumStop_le_iff {E : Type*} {ℓ : E → ℝ} {b : ℝ} {n : ℕ} {x : ℕ → E} :
    cusumStop ℓ b x ≤ (n : WithTop ℕ) ↔ ∃ k, 0 < k ∧ k ≤ n ∧ b ≤ cusumStat ℓ k x :=
  sInf_image_coe_pos_le_iff

lemma cusumStop_eq_top_iff {E : Type*} {ℓ : E → ℝ} {b : ℝ} {x : ℕ → E} :
    cusumStop ℓ b x = ⊤ ↔ ∀ t : ℕ, 0 < t → cusumStat ℓ t x < b :=
  sInf_image_coe_pos_eq_top_iff

lemma one_le_cusumStop {E : Type*} (ℓ : E → ℝ) (b : ℝ) (x : ℕ → E) :
    (1 : WithTop ℕ) ≤ cusumStop ℓ b x :=
  one_le_sInf_image_coe_pos (cusumStat ℓ) b x

lemma isStoppingTime_cusumStop {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (b : ℝ) :
    IsStoppingTime (dataFiltration E) (cusumStop ℓ b) :=
  cusumStop_eq_hittingAfter ℓ b ▸
    (stronglyAdapted_cusumStat hℓ).adapted.isStoppingTime_hittingAfter measurableSet_Ici

lemma cusumStop_mono {E : Type*} (ℓ : E → ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (x : ℕ → E) :
    cusumStop ℓ b₁ x ≤ cusumStop ℓ b₂ x :=
  sInf_image_coe_pos_mono_threshold (cusumStat ℓ) hb x

/-- Relaxed DP-CUSUM statistic with warm-start parameter $n_0$: adds Laplace noise $Z_t$ only
when $t > n_0$. -/
noncomputable def relaxedDpCusumStat {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) :
    ℕ → (ℕ → E) × (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | t + 1, (x, z) => cusumStat ℓ (t + 1) x + if n₀ < t + 1 then z t else 0

lemma relaxedDpCusumStat_def {E : Type*} (ℓ : E → ℝ) (n₀ t : ℕ) (p : (ℕ → E) × (ℕ → ℝ)) :
    relaxedDpCusumStat ℓ n₀ t p =
      match t with
      | 0 => 0
      | k + 1 => cusumStat ℓ (k + 1) p.1 + if n₀ < k + 1 then p.2 k else 0 := by
  cases t <;> rfl

@[simp, grind =] lemma relaxedDpCusumStat_zero {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ)
    (p : (ℕ → E) × (ℕ → ℝ)) : relaxedDpCusumStat ℓ n₀ 0 p = 0 := rfl

@[simp, grind =] lemma relaxedDpCusumStat_succ {E : Type*} (ℓ : E → ℝ) (n₀ t : ℕ)
    (x : ℕ → E) (z : ℕ → ℝ) :
    relaxedDpCusumStat ℓ n₀ (t + 1) (x, z) =
      cusumStat ℓ (t + 1) x + if n₀ < t + 1 then z t else 0 := rfl

lemma relaxedDpCusumStat_of_le {E : Type*} (ℓ : E → ℝ) {n₀ t : ℕ} (ht : t ≤ n₀)
    (x : ℕ → E) (z : ℕ → ℝ) :
    relaxedDpCusumStat ℓ n₀ t (x, z) = cusumStat ℓ t x := by
  cases t with
  | zero => simp
  | succ k => simp [Nat.not_lt_of_ge ht]

lemma relaxedDpCusumStat_of_lt {E : Type*} (ℓ : E → ℝ) {n₀ t : ℕ} (ht : n₀ < t)
    (x : ℕ → E) (z : ℕ → ℝ) :
    relaxedDpCusumStat ℓ n₀ t (x, z) = cusumStat ℓ t x + z (t - 1) := by
  cases t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ k => simp [ht]

/-- DP-CUSUM statistic $\tilde{S}_t = S_t + Z_t$ for $t \ge 1$ ($\tilde{S}_0 = 0$). -/
noncomputable def dpCusumStat {E : Type*} (ℓ : E → ℝ) : ℕ → (ℕ → E) × (ℕ → ℝ) → ℝ :=
  relaxedDpCusumStat ℓ 0

lemma dpCusumStat_def {E : Type*} (ℓ : E → ℝ) :
    dpCusumStat ℓ = relaxedDpCusumStat ℓ 0 := rfl

@[simp, grind =] lemma dpCusumStat_zero {E : Type*} (ℓ : E → ℝ) (p : (ℕ → E) × (ℕ → ℝ)) :
    dpCusumStat ℓ 0 p = 0 := rfl

@[simp, grind =] lemma dpCusumStat_succ {E : Type*} (ℓ : E → ℝ) (t : ℕ)
    (x : ℕ → E) (z : ℕ → ℝ) :
    dpCusumStat ℓ (t + 1) (x, z) = cusumStat ℓ (t + 1) x + z t := by
  rw [dpCusumStat_def, relaxedDpCusumStat_succ, ite_eq_left (Nat.zero_lt_succ t)]

lemma stronglyAdapted_relaxedDpCusumStat {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (n₀ : ℕ) :
    StronglyAdapted (ambientFullFiltration E)
      (fun t (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ relaxedDpCusumStat ℓ n₀ t (ω.1, ω.2.1)) := by
  intro t
  cases t with
  | zero =>
    let _ : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ) := ambientFullFiltration E 0
    exact stronglyMeasurable_const
  | succ k =>
    have hS := (stronglyAdapted_cusumStat_ambient hℓ (k + 1)).mono
      (ambientDataFiltration_le_ambientFullFiltration E (k + 1))
    refine hS.add ?_
    by_cases hk : n₀ < k + 1
    · simp only [ite_eq_left hk]
      exact (measurable_noise_ambientFullFiltration_of_lt (Nat.lt_succ_self k)).stronglyMeasurable
    · simp only [ite_eq_right hk]
      let _ : MeasurableSpace ((ℕ → E) × (ℕ → ℝ) × ℝ) := ambientFullFiltration E (k + 1)
      exact stronglyMeasurable_const

lemma stronglyAdapted_dpCusumStat {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) :
    StronglyAdapted (ambientFullFiltration E)
      (fun t (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ dpCusumStat ℓ t (ω.1, ω.2.1)) :=
  stronglyAdapted_relaxedDpCusumStat hℓ 0

/-- Relaxed DP-CUSUM stopping time $\inf\{t > 0 : \tilde{S}_t^{(n_0)} \ge b + W\}$ in
$\mathrm{WithTop}\,\mathbb{N}$. -/
noncomputable def relaxedDpCusumStop {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {t : ℕ | 0 < t ∧ b + ω.2.2 ≤ relaxedDpCusumStat ℓ n₀ t (ω.1, ω.2.1)})

lemma relaxedDpCusumStop_def {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    relaxedDpCusumStop ℓ n₀ b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {t : ℕ | 0 < t ∧ b + ω.2.2 ≤ relaxedDpCusumStat ℓ n₀ t (ω.1, ω.2.1)}) := rfl

/-- DP-CUSUM stopping time $\tilde{T}(b) = \inf\{t > 0 : \tilde{S}_t \ge b + W\}$ in
$\mathrm{WithTop}\,\mathbb{N}$. -/
noncomputable def dpCusumStop {E : Type*} (ℓ : E → ℝ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) : WithTop ℕ :=
  relaxedDpCusumStop ℓ 0 b ω

lemma dpCusumStop_def {E : Type*} (ℓ : E → ℝ) (b : ℝ) (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    dpCusumStop ℓ b ω = relaxedDpCusumStop ℓ 0 b ω := rfl

lemma relaxedDpCusumStop_eq_hittingAfter {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) (b : ℝ) :
    relaxedDpCusumStop ℓ n₀ b =
      hittingAfter
        (fun t (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ relaxedDpCusumStat ℓ n₀ t (ω.1, ω.2.1) - ω.2.2)
        (Set.Ici b) 1 := by
  funext ω
  rw [relaxedDpCusumStop_def]
  simp_rw [← le_sub_iff_add_le]
  exact sInf_image_coe_pos_eq_hittingAfter
    (fun t ω' ↦ relaxedDpCusumStat ℓ n₀ t (ω'.1, ω'.2.1) - ω'.2.2) b ω

lemma relaxedDpCusumStop_le_iff {E : Type*} {ℓ : E → ℝ} {n₀ n : ℕ} {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    relaxedDpCusumStop ℓ n₀ b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 0 < k ∧ k ≤ n ∧ b + ω.2.2 ≤ relaxedDpCusumStat ℓ n₀ k (ω.1, ω.2.1) :=
  sInf_image_coe_pos_le_iff

lemma dpCusumStop_le_iff {E : Type*} {ℓ : E → ℝ} {n : ℕ} {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    dpCusumStop ℓ b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 0 < k ∧ k ≤ n ∧ b + ω.2.2 ≤ dpCusumStat ℓ k (ω.1, ω.2.1) :=
  relaxedDpCusumStop_le_iff

lemma relaxedDpCusumStop_eq_top_iff {E : Type*} {ℓ : E → ℝ} {n₀ : ℕ} {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    relaxedDpCusumStop ℓ n₀ b ω = ⊤ ↔
      ∀ t : ℕ, 0 < t → relaxedDpCusumStat ℓ n₀ t (ω.1, ω.2.1) < b + ω.2.2 :=
  sInf_image_coe_pos_eq_top_iff

lemma dpCusumStop_eq_top_iff {E : Type*} {ℓ : E → ℝ} {b : ℝ} {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    dpCusumStop ℓ b ω = ⊤ ↔ ∀ t : ℕ, 0 < t → dpCusumStat ℓ t (ω.1, ω.2.1) < b + ω.2.2 :=
  relaxedDpCusumStop_eq_top_iff

lemma one_le_relaxedDpCusumStop {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    (1 : WithTop ℕ) ≤ relaxedDpCusumStop ℓ n₀ b ω :=
  one_le_sInf_image_coe_pos _ _ _

lemma one_le_dpCusumStop {E : Type*} (ℓ : E → ℝ) (b : ℝ) (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    (1 : WithTop ℕ) ≤ dpCusumStop ℓ b ω :=
  one_le_relaxedDpCusumStop ℓ 0 b ω

lemma isStoppingTime_relaxedDpCusumStop {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (n₀ : ℕ) (b : ℝ) :
    IsStoppingTime (ambientFullFiltration E) (relaxedDpCusumStop ℓ n₀ b) := by
  rw [relaxedDpCusumStop_eq_hittingAfter]
  refine ((stronglyAdapted_relaxedDpCusumStat hℓ n₀).sub ?_).adapted.isStoppingTime_hittingAfter
    measurableSet_Ici
  intro t
  exact (measurable_threshold_ambientFullFiltration E t).stronglyMeasurable

lemma isStoppingTime_dpCusumStop {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (b : ℝ) :
    IsStoppingTime (ambientFullFiltration E) (dpCusumStop ℓ b) :=
  isStoppingTime_relaxedDpCusumStop hℓ 0 b

lemma relaxedDpCusumStop_lt_iff {E : Type*} {ℓ : E → ℝ} {n₀ : ℕ} {b : ℝ} {k : ℕ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} (hk0 : 0 < k)
    (hk : (k : WithTop ℕ) < relaxedDpCusumStop ℓ n₀ b ω) :
    relaxedDpCusumStat ℓ n₀ k (ω.1, ω.2.1) < b + ω.2.2 := by
  rw [relaxedDpCusumStop_eq_hittingAfter, natCast_eq_some] at hk
  exact sub_lt_iff_lt_add.mp (not_le.mp (notMem_of_lt_hittingAfter hk hk0))

lemma dpCusumStop_lt_iff {E : Type*} {ℓ : E → ℝ} {b : ℝ} {k : ℕ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} (hk0 : 0 < k) (hk : (k : WithTop ℕ) < dpCusumStop ℓ b ω) :
    dpCusumStat ℓ k (ω.1, ω.2.1) < b + ω.2.2 :=
  relaxedDpCusumStop_lt_iff hk0 hk

lemma stoppedValue_relaxedDpCusumStat_ge_of_ne_top {E : Type*} {ℓ : E → ℝ} {n₀ : ℕ} {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} (hne : relaxedDpCusumStop ℓ n₀ b ω ≠ ⊤) :
    b + ω.2.2 ≤ stoppedValue (fun t ω' ↦ relaxedDpCusumStat ℓ n₀ t (ω'.1, ω'.2.1))
      (relaxedDpCusumStop ℓ n₀ b) ω := by
  rw [relaxedDpCusumStop_eq_hittingAfter] at hne
  have hm := hittingAfter_mem_set_of_ne_top hne
  change b ≤ stoppedValue
    (fun t (ω' : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ relaxedDpCusumStat ℓ n₀ t (ω'.1, ω'.2.1) - ω'.2.2)
    (hittingAfter _ (Set.Ici b) 1) ω at hm
  rw [← relaxedDpCusumStop_eq_hittingAfter] at hm
  simpa [stoppedValue, le_sub_iff_add_le] using hm

lemma relaxedDpCusumStop_eq_nat_iff {E : Type*} {ℓ : E → ℝ} {n₀ n : ℕ} (hn : 0 < n) {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    relaxedDpCusumStop ℓ n₀ b ω = (n : WithTop ℕ) ↔
      (∀ j, 0 < j → j < n → relaxedDpCusumStat ℓ n₀ j (ω.1, ω.2.1) < b + ω.2.2) ∧
        b + ω.2.2 ≤ relaxedDpCusumStat ℓ n₀ n (ω.1, ω.2.1) := by
  constructor
  · intro heq
    refine ⟨fun j hj0 hjn ↦ relaxedDpCusumStop_lt_iff hj0 ?_, ?_⟩
    · rw [heq]; exact WithTop.coe_lt_coe.mpr hjn
    · have hne : relaxedDpCusumStop ℓ n₀ b ω ≠ ⊤ := heq ▸ WithTop.coe_ne_top
      have hge := stoppedValue_relaxedDpCusumStat_ge_of_ne_top hne
      change b + ω.2.2 ≤
          relaxedDpCusumStat ℓ n₀ (relaxedDpCusumStop ℓ n₀ b ω).untopA (ω.1, ω.2.1) at hge
      rw [heq] at hge
      exact hge
  · rintro ⟨hlt, hge⟩
    refine le_antisymm (relaxedDpCusumStop_le_iff.mpr ⟨n, hn, le_rfl, hge⟩) (le_sInf ?_)
    rintro _ ⟨k, ⟨hk0, hkb⟩, rfl⟩
    refine WithTop.coe_le_coe.mpr (Nat.le_of_not_lt fun hkn ↦ ?_)
    exact (hlt k hk0 hkn).not_ge hkb

lemma dpCusumStop_eq_nat_iff {E : Type*} {ℓ : E → ℝ} {n : ℕ} (hn : 0 < n) {b : ℝ}
    {ω : (ℕ → E) × (ℕ → ℝ) × ℝ} :
    dpCusumStop ℓ b ω = (n : WithTop ℕ) ↔
      (∀ j, 0 < j → j < n → dpCusumStat ℓ j (ω.1, ω.2.1) < b + ω.2.2) ∧
        b + ω.2.2 ≤ dpCusumStat ℓ n (ω.1, ω.2.1) :=
  relaxedDpCusumStop_eq_nat_iff hn

lemma relaxedDpCusumStop_mono {E : Type*} (ℓ : E → ℝ) (n₀ : ℕ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    relaxedDpCusumStop ℓ n₀ b₁ ω ≤ relaxedDpCusumStop ℓ n₀ b₂ ω := by
  refine le_sInf ?_
  rintro _ ⟨t, ⟨ht, hbt⟩, rfl⟩
  exact sInf_le ⟨t, ⟨ht, (add_le_add hb le_rfl).trans hbt⟩, rfl⟩

lemma dpCusumStop_mono {E : Type*} (ℓ : E → ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    dpCusumStop ℓ b₁ ω ≤ dpCusumStop ℓ b₂ ω :=
  relaxedDpCusumStop_mono ℓ 0 hb ω

end StatisticsAndStoppingTimes

/-! ### Sequential differential privacy, ARL, conditional essential supremum, and WADD -/

section PrivacyArlWadd

/-- Two data streams $x, x' : \mathbb{N} \to E$ are prefix-neighboring up to horizon $n$ when
their length-$n$ prefixes differ in at most one index $k < n$. -/
def PrefixNeighbors {E : Type*} (n : ℕ) (x x' : ℕ → E) : Prop :=
  ∃ k < n, ∀ j < n, j ≠ k → x j = x' j

lemma PrefixNeighbors_def {E : Type*} (n : ℕ) (x x' : ℕ → E) :
    PrefixNeighbors n x x' = ∃ k < n, ∀ j < n, j ≠ k → x j = x' j := rfl

lemma PrefixNeighbors.refl {E : Type*} {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    PrefixNeighbors n x x := ⟨0, hn, fun _ _ _ ↦ rfl⟩

lemma PrefixNeighbors.symm {E : Type*} {n : ℕ} {x x' : ℕ → E}
    (h : PrefixNeighbors n x x') : PrefixNeighbors n x' x := by
  rcases h with ⟨k, hk, hkj⟩
  exact ⟨k, hk, fun j hj hne ↦ (hkj j hj hne).symm⟩

/-- Sequential $\epsilon$-differential privacy for a randomized stopping time $T$ over noise law
$\nu$ starting after warm-up index $n_0$: for every $n > n_0$ and all prefix-neighboring streams
$x, x'$, $\mathbf{P}_\nu(T(x, \cdot) = n) \le e^\epsilon \mathbf{P}_\nu(T(x', \cdot) = n)$. -/
def IsSeqPureDPFrom {E Ωₙ : Type*} [MeasurableSpace Ωₙ] (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ < n → ∀ x x' : ℕ → E, PrefixNeighbors n x x' →
    ν {ω | T x ω = (n : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) * ν {ω | T x' ω = (n : WithTop ℕ)}

lemma IsSeqPureDPFrom_def {E Ωₙ : Type*} [MeasurableSpace Ωₙ] (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε : ℝ) (n₀ : ℕ) :
    IsSeqPureDPFrom ν T ε n₀ =
      ∀ n : ℕ, n₀ < n → ∀ x x' : ℕ → E, PrefixNeighbors n x x' →
        ν {ω | T x ω = (n : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) * ν {ω | T x' ω = (n : WithTop ℕ)} := rfl

/-- Sequential $\epsilon$-differential privacy for a randomized stopping time $T$
over noise law $\nu$: for all $n \ge 1$ and prefix-neighboring streams $x, x'$,
$\mathbf{P}_\nu(T(x, \cdot) = n) \le e^\epsilon \mathbf{P}_\nu(T(x', \cdot) = n)$. -/
def IsSeqPureDP {E Ωₙ : Type*} [MeasurableSpace Ωₙ] (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x x' : ℕ → E, PrefixNeighbors n x x' →
    ν {ω | T x ω = (n : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) * ν {ω | T x' ω = (n : WithTop ℕ)}

lemma IsSeqPureDP_def {E Ωₙ : Type*} [MeasurableSpace Ωₙ] (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε : ℝ) :
    IsSeqPureDP ν T ε =
      ∀ n : ℕ, 0 < n → ∀ x x' : ℕ → E, PrefixNeighbors n x x' →
        ν {ω | T x ω = (n : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) * ν {ω | T x' ω = (n : WithTop ℕ)} := rfl

lemma isSeqPureDP_iff_isSeqPureDPFrom_zero {E Ωₙ : Type*} [MeasurableSpace Ωₙ] (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε : ℝ) :
    IsSeqPureDP ν T ε ↔ IsSeqPureDPFrom ν T ε 0 := Iff.rfl

/-- Average run length to false alarm $\mathbf{E}_\infty[T]$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$
for a randomized stopping time $T$ under pre-change law $\mu_0$ and noise law $\nu$. -/
noncomputable def arl {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ₀ : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω : (ℕ → E) × Ωₙ, ENat.toENNReal (T ω.1 ω.2) ∂((preChangeStreamLaw μ₀).prod ν)

lemma arl_def {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ₀ : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) :
    arl μ₀ ν T =
      ∫⁻ ω : (ℕ → E) × Ωₙ, ENat.toENNReal (T ω.1 ω.2) ∂((preChangeStreamLaw μ₀).prod ν) := rfl

/-- Average run length to false alarm $\mathbf{E}_\infty[T]$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$
for a deterministic stopping time $T$ over $\mathbb{N} \to E$. -/
noncomputable def classicalArl {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) (T : (ℕ → E) → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ x : ℕ → E, ENat.toENNReal (T x) ∂(preChangeStreamLaw μ₀)

lemma classicalArl_def {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) (T : (ℕ → E) → WithTop ℕ) :
    classicalArl μ₀ T = ∫⁻ x : ℕ → E, ENat.toENNReal (T x) ∂(preChangeStreamLaw μ₀) := rfl

lemma arl_comp_fst {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ₀ : Measure E) (ν : Measure Ωₙ) [IsProbabilityMeasure ν]
    {T : (ℕ → E) → WithTop ℕ} (hT : Measurable T) :
    arl μ₀ ν (fun x _ ↦ T x) = classicalArl μ₀ T := by
  have hm : Measurable (fun x : ℕ → E ↦ ENat.toENNReal (T x)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hT
  rw [arl_def, classicalArl_def]
  change ∫⁻ ω : (ℕ → E) × Ωₙ, (fun x ↦ ENat.toENNReal (T x)) (Prod.fst ω)
      ∂((preChangeStreamLaw μ₀).prod ν) = _
  rw [← lintegral_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- Extended-nonnegative conditional essential supremum $\mathrm{ess\,sup}\,\mathbf{E}_P[f \mid m]$:
the least $c \in \mathbb{R}_{\ge 0} \cup \{\infty\}$ such that
$\int_s f\,dP \le c \cdot P(s)$ for every $m$-measurable event $s$. -/
noncomputable def condEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (P : @Measure Ω mΩ) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  let _ := mΩ
  sInf {c : ℝ≥0∞ | ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ c * P s}

lemma condEssSup_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (P : @Measure Ω mΩ) (f : Ω → ℝ≥0∞) :
    condEssSup m P f =
      let _ := mΩ
      sInf {c : ℝ≥0∞ | ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ c * P s} := rfl

lemma le_condEssSup {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {f : Ω → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : ∀ c : ℝ≥0∞,
      (let _ := mΩ; ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ c * P s) → a ≤ c) :
    a ≤ condEssSup m P f := le_sInf ha

lemma condEssSup_le_of_forall {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {f : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : let _ := mΩ; ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ c * P s) :
    condEssSup m P f ≤ c := sInf_le hc

lemma condEssSup_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [@IsFiniteMeasure Ω mΩ P] {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} :
    condEssSup m P f ≤ c ↔
      let _ := mΩ
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ c * P s := by
  let _ := mΩ
  refine ⟨fun h s hs ↦ ?_, condEssSup_le_of_forall⟩
  have hmem : ∫⁻ ω in s, f ω ∂P ≤ condEssSup m P f * P s := by
    rcases eq_or_ne (P s) 0 with hPs | hPs
    · simp [setLIntegral_measure_zero s f hPs]
    · rw [condEssSup_def, sInf_eq_iInf', ENNReal.iInf_mul_of_ne hPs (measure_ne_top P s)]
      exact le_iInf fun d ↦ d.2 s hs
  exact hmem.trans (by gcongr)

lemma condEssSup_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (P : @Measure Ω mΩ) {f g : Ω → ℝ≥0∞} (hfg : ∀ ω, f ω ≤ g ω) :
    condEssSup m P f ≤ condEssSup m P g := by
  let _ := mΩ
  exact sInf_le_sInf fun _ hc s hs ↦ (lintegral_mono hfg).trans (hc s hs)

lemma condEssSup_const_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (P : @Measure Ω mΩ) (c : ℝ≥0∞) :
    condEssSup m P (fun _ ↦ c) ≤ c := by
  let _ := mΩ
  exact condEssSup_le_of_forall fun s _ ↦ by rw [setLIntegral_const]

@[simp, grind =] lemma condEssSup_bot {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [@IsProbabilityMeasure Ω mΩ P] (f : Ω → ℝ≥0∞) :
    condEssSup ⊥ P f = @lintegral Ω mΩ P f := by
  let _ := mΩ
  refine le_antisymm (condEssSup_le_of_forall fun s hs ↦ ?_) ?_
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp
  · refine le_condEssSup fun c hc ↦ ?_
    simpa using hc Set.univ MeasurableSet.univ

/-- Lorden's worst-case average detection delay (WADD) in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ for
a randomized stopping time $T$ over noise law $\nu$:
$\sup_{\tau \ge 0} \mathrm{ess\,sup}\,\mathbf{E}_\tau[(T - \tau)^+ \mid X_1, \dots, X_\tau]$. -/
noncomputable def wadd {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ₀ μ₁ : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ τ : ℕ, condEssSup
    (prefixFiltration (mΩ := Prod.instMeasurableSpace)
      (fun k (ω : (ℕ → E) × Ωₙ) ↦ ω.1 k)
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ)
    ((dataStreamLaw μ₀ μ₁ τ).prod ν)
    (fun ω ↦ ENat.toENNReal (T ω.1 ω.2) - (τ : ℝ≥0∞))

lemma wadd_def {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ₀ μ₁ : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) :
    wadd μ₀ μ₁ ν T =
      ⨆ τ : ℕ, condEssSup
        (prefixFiltration (mΩ := Prod.instMeasurableSpace)
          (fun k (ω : (ℕ → E) × Ωₙ) ↦ ω.1 k)
          (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ)
        ((dataStreamLaw μ₀ μ₁ τ).prod ν)
        (fun ω ↦ ENat.toENNReal (T ω.1 ω.2) - (τ : ℝ≥0∞)) := rfl

/-- Lorden's worst-case average detection delay (WADD) in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ for
a deterministic stopping time $T$ over $\mathbb{N} \to E$:
$\sup_{\tau \ge 0} \mathrm{ess\,sup}\,\mathbf{E}_\tau[(T - \tau)^+ \mid X_1, \dots, X_\tau]$. -/
noncomputable def classicalWadd {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (T : (ℕ → E) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ τ : ℕ, condEssSup (dataFiltration E τ) (dataStreamLaw μ₀ μ₁ τ)
    (fun x ↦ ENat.toENNReal (T x) - (τ : ℝ≥0∞))

lemma classicalWadd_def {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) (T : (ℕ → E) → WithTop ℕ) :
    classicalWadd μ₀ μ₁ T =
      ⨆ τ : ℕ, condEssSup (dataFiltration E τ) (dataStreamLaw μ₀ μ₁ τ)
        (fun x ↦ ENat.toENNReal (T x) - (τ : ℝ≥0∞)) := rfl

/-- Classical fixed-database $\epsilon$-differential privacy (Definition 1) for a randomized
algorithm $\mathcal{A} : (\mathrm{Fin}\,n \to E) \to \Omega_n \to Y$ under noise measure $\nu$:
for all adjacent datasets $D, D'$ differing in at most one coordinate and measurable events $S$,
$\mathbf{P}_\nu(\mathcal{A}(D) \in S) \le e^\epsilon \mathbf{P}_\nu(\mathcal{A}(D') \in S)$. -/
def IsFixedPureDP {E Ωₙ Y : Type*} [MeasurableSpace Ωₙ] [MeasurableSpace Y] (ν : Measure Ωₙ)
    {n : ℕ} (A : (Fin n → E) → Ωₙ → Y) (ε : ℝ) : Prop :=
  ∀ D D' : Fin n → E, AdjacentDatasets D D' → ∀ S : Set Y, MeasurableSet S →
    ν {ω | A D ω ∈ S} ≤ ENNReal.ofReal (Real.exp ε) * ν {ω | A D' ω ∈ S}

lemma isFixedPureDP_def {E Ωₙ Y : Type*} [MeasurableSpace Ωₙ] [MeasurableSpace Y]
    (ν : Measure Ωₙ) {n : ℕ} (A : (Fin n → E) → Ωₙ → Y) (ε : ℝ) :
    IsFixedPureDP ν A ε =
      (∀ D D' : Fin n → E, AdjacentDatasets D D' → ∀ S : Set Y, MeasurableSet S →
        ν {ω | A D ω ∈ S} ≤ ENNReal.ofReal (Real.exp ε) * ν {ω | A D' ω ∈ S}) := rfl

lemma isFixedPureDP_iff_isSeedDifferentiallyPrivate {E Ωₙ Y : Type*} [MeasurableSpace Ωₙ]
    [MeasurableSpace Y] (ν : Measure Ωₙ) [IsFiniteMeasure ν] {n : ℕ}
    (A : (Fin n → E) → Ωₙ → Y) (hA : ∀ D, Measurable (A D)) (ε : ℝ) :
    IsFixedPureDP ν A ε ↔ IsSeedDifferentiallyPrivate A ν ε 0 := by
  rw [isSeedDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff]
  have hfin : ∀ D : Fin n → E, IsFiniteMeasure (ν.map (A D)) := fun D ↦ inferInstance
  have heq : ∀ D : Fin n → E, ∀ S : Set Y, MeasurableSet S →
      (ν.map (A D)).real S = ν.real {ω | A D ω ∈ S} := fun D S hS ↦ by
    rw [measureReal_def, measureReal_def, Measure.map_apply (hA D) hS]; rfl
  have hconv : ∀ D D' : Fin n → E, ∀ S : Set Y, MeasurableSet S →
      (ν.real {ω | A D ω ∈ S} ≤ Real.exp ε * ν.real {ω | A D' ω ∈ S} ↔
        ν {ω | A D ω ∈ S} ≤ ENNReal.ofReal (Real.exp ε) * ν {ω | A D' ω ∈ S}) := by
    intro D D' S _
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le measureReal_nonneg),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal, ofReal_measureReal]
  constructor
  · intro h D D' hAdj
    rw [isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [approxIndistinguishableReal_iff, heq D S hS, heq D' S hS, add_zero, add_zero]
    exact ⟨(hconv D D' S hS).mpr (h D D' hAdj S hS),
      (hconv D' D S hS).mpr (h D' D hAdj.symm S hS)⟩
  · intro h D D' hAdj S hS
    have h1 := ((isApproxIndistinguishable_iff_forall ε 0 (ν.map (A D)) (ν.map (A D'))).mp
      (h D D' hAdj) S hS).le_exp_mul_add_left
    rw [heq D S hS, heq D' S hS, add_zero] at h1
    exact (hconv D D' S hS).mp h1

lemma prefixNeighbors_iff_adjacentDatasets {E : Type*} (n : ℕ) (x x' : ℕ → E) :
    PrefixNeighbors n x x' ↔
      AdjacentDatasets (fun i : Fin n ↦ x i.1) (fun i : Fin n ↦ x' i.1) := by
  rw [adjacentDatasets_iff, PrefixNeighbors_def]
  constructor
  · rintro ⟨k, hk, hkj⟩
    exact ⟨⟨k, hk⟩, fun i hi ↦ hkj i.1 i.isLt (fun h ↦ hi (Fin.ext h))⟩
  · rintro ⟨k, hkj⟩
    exact ⟨k.1, k.isLt, fun j hj hne ↦ hkj ⟨j, hj⟩ (fun h ↦ hne (congrArg Fin.val h))⟩

end PrivacyArlWadd

end Papers.arxiv_2509_02768
