module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Multi-Stream Change-Point Model, Diagnosis Classes, and Lorden Delay

This module formalizes the density-induced probability measures, multi-stream change-point
family, canonical infinite-product realization, observation filtrations, sequential diagnosis
classes, and Lorden's worst-case detection delay from Sections II and III-B of Chen, Moushegian,
Tarokh, and Banerjee (`arXiv:2511.03967v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03967.densityMeasure`,
  `Papers.arxiv_2511_03967.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2511_03967.integrable_densityMeasure_iff`,
  `Papers.arxiv_2511_03967.integral_densityMeasure`.
- `Papers.arxiv_2511_03967.IsChangePointFamily`, `Papers.arxiv_2511_03967.postChangeMeasure`,
  `Papers.arxiv_2511_03967.canonicalObs`,
  `Papers.arxiv_2511_03967.canonicalPreChangeMeasure`,
  `Papers.arxiv_2511_03967.canonicalChangePointMeasure`,
  `Papers.arxiv_2511_03967.isChangePointFamily_canonical`,
  `Papers.arxiv_2511_03967.obsSlice`, `Papers.arxiv_2511_03967.obsFiltration`.
- `Papers.arxiv_2511_03967.IsSequentialDiagnosis`, `Papers.arxiv_2511_03967.falseAlarmClass`,
  `Papers.arxiv_2511_03967.worstCaseFalseIsolationProb`,
  `Papers.arxiv_2511_03967.diagnosisClass`, `Papers.arxiv_2511_03967.lordenDelayAt`,
  `Papers.arxiv_2511_03967.lordenDelay`,
  `Papers.arxiv_2511_03967.lordenDelayAt_zero_eq_lintegral`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

/-! ### Density-induced probability measures on Euclidean space -/

section DensityMeasure
variable {m : ℕ}

/-- The measure on `EuclideanSpace ℝ (Fin m)` with Lebesgue density `q`. -/
noncomputable def densityMeasure (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (q x))

/-- Definitional formula for `densityMeasure`. -/
theorem densityMeasure_def (q : EuclideanSpace ℝ (Fin m) → ℝ) :
    densityMeasure q = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) := by rfl

/-- Integrability under `densityMeasure q` is equivalent to Lebesgue integrability against `q`. -/
theorem integrable_densityMeasure_iff {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) {g : EuclideanSpace ℝ (Fin m) → ℝ} :
    Integrable g (densityMeasure q) ↔ Integrable (fun x ↦ g x * q x) volume := by
  rw [densityMeasure_def, integrable_withDensity_iff hq_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal (hq_nn x)])

/-- Bochner expectation under `densityMeasure q` equals the Lebesgue integral against `q`. -/
theorem integral_densityMeasure {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ x, g x ∂(densityMeasure q) = ∫ x, g x * q x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (hq_nn x), mul_comm])

/-- A measurable nonnegative unit-integral density induces a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : ∫ x, q x = 1) :
    IsProbabilityMeasure (densityMeasure q) := by
  have hreal : ((densityMeasure q) Set.univ).toReal = 1 := by
    have h1 := integral_densityMeasure hq_meas hq_nn (fun _ ↦ (1 : ℝ))
    simpa [measureReal_def, hq_int] using h1
  have hne_top : (densityMeasure q) Set.univ ≠ ⊤ := fun htop ↦ by simp [htop] at hreal
  exact ⟨by rw [← ENNReal.ofReal_toReal hne_top, hreal, ENNReal.ofReal_one]⟩

end DensityMeasure

/-! ### Multi-stream change-point model and canonical product realization -/

/-- Multi-stream change-point family over channel set `ι` with `m`-dimensional Euclidean
observations `X i t` (the `(t + 1)`-th sample in stream `i`), pre-change measure `P_inf`, and
change-point measures `P_cp ν j` under which stream `j` switches from `f j` to `g j` at step `ν`
while streams `i ≠ j` stay at `f i`, with mutual independence across all channel-time pairs. -/
structure IsChangePointFamily {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (P_inf : Measure Ω) (P_cp : ℕ → ι → Measure Ω) : Prop where
  /-- `P_inf` is a probability measure. -/
  prob_inf : IsProbabilityMeasure P_inf
  /-- Each `P_cp ν j` is a probability measure. -/
  prob_cp : ∀ (ν : ℕ) (j : ι), IsProbabilityMeasure (P_cp ν j)
  /-- Every observation `X i t` is measurable. -/
  measurable_obs : ∀ (i : ι) (t : ℕ), Measurable (X i t)
  /-- Mutual independence of all observations across streams and times under `P_inf`. -/
  indep_inf : iIndepFun (fun p : ι × ℕ ↦ X p.1 p.2) P_inf
  /-- Marginal law of `X i t` under `P_inf` has density `f i`. -/
  map_inf : ∀ (i : ι) (t : ℕ), P_inf.map (X i t) = densityMeasure (f i)
  /-- Mutual independence of all observations across streams and times under `P_cp ν j`. -/
  indep_cp : ∀ (ν : ℕ) (j : ι), iIndepFun (fun p : ι × ℕ ↦ X p.1 p.2) (P_cp ν j)
  /-- Unaffected channels `i ≠ j` follow density `f i` at all steps `t` under `P_cp ν j`. -/
  map_cp_of_ne : ∀ (ν : ℕ) (j i : ι) (t : ℕ), i ≠ j →
    (P_cp ν j).map (X i t) = densityMeasure (f i)
  /-- Affected channel `j` follows pre-change density `f j` for `t < ν` under `P_cp ν j`. -/
  map_cp_of_lt : ∀ (ν : ℕ) (j : ι) (t : ℕ), t < ν →
    (P_cp ν j).map (X j t) = densityMeasure (f j)
  /-- Affected channel `j` follows post-change density `g j` for `ν ≤ t` under `P_cp ν j`. -/
  map_cp_of_ge : ∀ (ν : ℕ) (j : ι) (t : ℕ), ν ≤ t →
    (P_cp ν j).map (X j t) = densityMeasure (g j)

/-- Post-change probability measure `P_j = P_{0, j}` where stream `j` follows `g j`
from step `0`. -/
noncomputable def postChangeMeasure {ι Ω : Type*} [MeasurableSpace Ω]
    (P_cp : ℕ → ι → Measure Ω) (j : ι) : Measure Ω := P_cp 0 j

/-- Definitional unfolding of `postChangeMeasure`. -/
theorem postChangeMeasure_def {ι Ω : Type*} [MeasurableSpace Ω]
    (P_cp : ℕ → ι → Measure Ω) (j : ι) : postChangeMeasure P_cp j = P_cp 0 j := by rfl

section CanonicalModel
variable {ι : Type*} {m : ℕ}

/-- Coordinate observation process on `ℕ → ι → EuclideanSpace ℝ (Fin m)`. -/
def canonicalObs (i : ι) (t : ℕ) (ω : ℕ → ι → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := ω t i
/-- Definitional formula for `canonicalObs`. -/
theorem canonicalObs_def (i : ι) (t : ℕ) : canonicalObs (m := m) i t = fun ω ↦ ω t i := by rfl
/-- Pointwise evaluation of `canonicalObs`. -/
@[simp] theorem canonicalObs_apply (i : ι) (t : ℕ) (ω : ℕ → ι → EuclideanSpace ℝ (Fin m)) :
    canonicalObs i t ω = ω t i := by rfl

/-- Canonical pre-change infinite-product measure on `ℕ → ι → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def canonicalPreChangeMeasure [Fintype ι]
    (f : ι → EuclideanSpace ℝ (Fin m) → ℝ) : Measure (ℕ → ι → EuclideanSpace ℝ (Fin m)) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun i : ι ↦ densityMeasure (f i)))
/-- Definitional formula for `canonicalPreChangeMeasure`. -/
theorem canonicalPreChangeMeasure_def [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin m) → ℝ) :
    canonicalPreChangeMeasure f =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun i : ι ↦ densityMeasure (f i))) := by rfl

/-- Canonical change-point infinite-product measure for change time `ν` and stream `j`. -/
noncomputable def canonicalChangePointMeasure [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (ν : ℕ) (j : ι) :
    Measure (ℕ → ι → EuclideanSpace ℝ (Fin m)) := by
  classical
  exact Measure.infinitePi (fun t : ℕ ↦
    Measure.pi (fun i : ι ↦ densityMeasure (if i = j ∧ ν ≤ t then g j else f i)))

/-- Explicit product-measure formula for `canonicalChangePointMeasure` when `[DecidableEq ι]`. -/
theorem canonicalChangePointMeasure_def [Fintype ι] [DecidableEq ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (ν : ℕ) (j : ι) :
    canonicalChangePointMeasure f g ν j = Measure.infinitePi (fun t : ℕ ↦
      Measure.pi (fun i : ι ↦ densityMeasure (if i = j ∧ ν ≤ t then g j else f i))) := by
  classical
  unfold canonicalChangePointMeasure
  refine congrArg Measure.infinitePi (funext fun t ↦ congrArg Measure.pi (funext fun i ↦ ?_))
  split_ifs <;> rfl

private lemma canonical_infinitePi_props [Fintype ι]
    (μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin m))) [∀ t i, IsProbabilityMeasure (μ t i)] :
    IsProbabilityMeasure (Measure.infinitePi (fun t ↦ Measure.pi (μ t))) ∧
      iIndepFun (fun p : ι × ℕ ↦ canonicalObs p.1 p.2)
        (Measure.infinitePi (fun t ↦ Measure.pi (μ t))) ∧
      ∀ (i : ι) (t : ℕ),
        (Measure.infinitePi (fun s ↦ Measure.pi (μ s))).map (canonicalObs i t) = μ t i := by
  have hfun : (fun t ↦ Measure.pi (μ t)) = fun t ↦ Measure.infinitePi (μ t) :=
    funext fun t ↦ (Measure.infinitePi_eq_pi (μ := μ t)).symm
  refine ⟨inferInstance, ?_, fun i t ↦ ?_⟩
  · rw [hfun]
    exact (iIndepFun_uncurry_infinitePi' μ (fun _ _ ↦ measurable_id)).precomp
      (Equiv.prodComm ι ℕ).injective
  · have hcomp : canonicalObs (m := m) i t =
        (fun u : ι → EuclideanSpace ℝ (Fin m) ↦ u i) ∘
          (fun ω : ℕ → ι → EuclideanSpace ℝ (Fin m) ↦ ω t) := by ext ω; simp
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t),
      Measure.infinitePi_map_eval, (MeasureTheory.measurePreserving_eval (μ t) i).map_eq]

/-- Any measurable nonnegative unit-integral density families `f` and `g` realize
`IsChangePointFamily` on the canonical infinite-product trajectory space. -/
theorem isChangePointFamily_canonical [Fintype ι] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x) (hf_int : ∀ i, ∫ x, f i x = 1)
    (hg_meas : ∀ i, Measurable (g i)) (hg_nn : ∀ i x, 0 ≤ g i x) (hg_int : ∀ i, ∫ x, g i x = 1) :
    IsChangePointFamily f g canonicalObs
      (canonicalPreChangeMeasure f) (canonicalChangePointMeasure f g) := by
  classical
  have hpf : ∀ i, IsProbabilityMeasure (densityMeasure (f i)) :=
    fun i ↦ isProbabilityMeasure_densityMeasure (hf_meas i) (hf_nn i) (hf_int i)
  have hpg : ∀ i, IsProbabilityMeasure (densityMeasure (g i)) :=
    fun i ↦ isProbabilityMeasure_densityMeasure (hg_meas i) (hg_nn i) (hg_int i)
  have hpcell : ∀ (ν : ℕ) (j : ι) (t : ℕ) (i : ι),
      IsProbabilityMeasure (densityMeasure (if i = j ∧ ν ≤ t then g j else f i)) := by
    intro ν j t i; split_ifs <;> [exact hpg j; exact hpf i]
  obtain ⟨hp_inf, hi_inf, hm_inf⟩ :=
    canonical_infinitePi_props (fun _ : ℕ ↦ fun i : ι ↦ densityMeasure (f i))
  have hcp_eq : ∀ ν j, canonicalChangePointMeasure f g ν j =
      Measure.infinitePi (fun t ↦ Measure.pi fun i ↦
        densityMeasure (if i = j ∧ ν ≤ t then g j else f i)) := by
    intro ν j; unfold canonicalChangePointMeasure
    refine congrArg Measure.infinitePi (funext fun t ↦ congrArg Measure.pi (funext fun i ↦ ?_))
    split_ifs <;> rfl
  refine
    { prob_inf := hp_inf
      prob_cp := fun ν j ↦ hcp_eq ν j ▸ (canonical_infinitePi_props _).1
      measurable_obs := fun i t ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)
      indep_inf := hi_inf, map_inf := hm_inf
      indep_cp := fun ν j ↦ hcp_eq ν j ▸ (canonical_infinitePi_props _).2.1
      map_cp_of_ne := fun ν j i t hij ↦ by
        rw [hcp_eq ν j, (canonical_infinitePi_props _).2.2 i t,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 hij]
      map_cp_of_lt := fun ν j t hlt ↦ by
        rw [hcp_eq ν j, (canonical_infinitePi_props _).2.2 j t,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hlt)]
      map_cp_of_ge := fun ν j t hge ↦ by
        rw [hcp_eq ν j, (canonical_infinitePi_props _).2.2 j t,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hge⟩ h] }

end CanonicalModel

/-! ### Structural properties of `IsChangePointFamily` and observation filtrations -/

section FiltrationAndStructure
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}

/-- Simultaneous multi-channel observation slice `X_t(ω) = (X_{i, t}(ω))_{i ∈ ι}` at step `t`. -/
def obsSlice (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℕ) (ω : Ω) (i : ι) :
    EuclideanSpace ℝ (Fin m) := X i t ω
/-- Definitional formula for `obsSlice`. -/
theorem obsSlice_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    obsSlice X t = fun ω i ↦ X i t ω := by rfl
/-- Coordinate evaluation of `obsSlice`. -/
@[simp] theorem obsSlice_apply (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℕ) (ω : Ω)
    (i : ι) : obsSlice X t ω i = X i t ω := by rfl

/-- Measurability of the multi-channel observation slice `obsSlice X t`. -/
theorem measurable_obsSlice (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (t : ℕ) : Measurable (obsSlice X t) :=
  measurable_pi_iff.mpr fun i ↦ by simpa only [obsSlice_apply] using hX i t

/-- Observation filtration `ℱ_n` generated by multi-stream slices `(obsSlice X t)_{t < n}`. -/
def obsFiltration (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) : Filtration ℕ mΩ :=
  ProbabilityTheory.prefixFiltration (obsSlice X) (measurable_obsSlice X hX)
/-- Definitional unfolding of `obsFiltration`. -/
theorem obsFiltration_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) : obsFiltration X hX =
      ProbabilityTheory.prefixFiltration (obsSlice X) (measurable_obsSlice X hX) := by rfl
/-- At time `0`, `obsFiltration X hX 0` is `⊥`. -/
@[simp] theorem obsFiltration_zero (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) : obsFiltration X hX 0 = ⊥ :=
  ProbabilityTheory.prefixFiltration_zero _ _

/-- Whenever `t < n`, `X i t` is measurable with respect to `obsFiltration X hX n`. -/
theorem measurable_obsFiltration_of_lt (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) {t n : ℕ} (ht : t < n) :
    Measurable[obsFiltration X hX n] (X i t) :=
  (measurable_pi_apply i).comp (ProbabilityTheory.measurable_prefixFiltration_of_lt
    (obsSlice X) (measurable_obsSlice X hX) ht)

/-- Observation `X i t` is measurable with respect to `obsFiltration X hX (t + 1)`. -/
theorem measurable_obsFiltration_succ (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) (t : ℕ) :
    Measurable[obsFiltration X hX (t + 1)] (X i t) :=
  measurable_obsFiltration_of_lt X hX i (Nat.lt_succ_self t)

private lemma iIndepFun_traj_of_prod {α β E : Type*} [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : α → β → Ω → E} (hY : ∀ a b, Measurable (Y a b))
    (hind : iIndepFun (fun p : α × β ↦ Y p.1 p.2) P) :
    iIndepFun (fun a ω (b : β) ↦ Y a b ω) P := by
  have hch_ind : ∀ a : α, iIndepFun (Y a) P := fun a ↦
    hind.precomp (g := fun b : β ↦ (a, b)) (Prod.mk_right_injective a)
  have hch_meas : ∀ a : α, Measurable (fun ω (b : β) ↦ Y a b ω) :=
    fun a ↦ measurable_pi_iff.mpr (hY a)
  have hpair_meas : ∀ p : α × β, Measurable (Y p.1 p.2) := fun p ↦ hY p.1 p.2
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hpair_meas).mp hind
  have hcurry : (MeasurableEquiv.curry α β E) ∘ (fun ω (p : α × β) ↦ Y p.1 p.2 ω) =
      fun ω (a : α) (b : β) ↦ Y a b ω := rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hch_meas, ← hcurry,
    ← Measure.map_map (MeasurableEquiv.curry α β E).measurable (measurable_pi_iff.mpr hpair_meas),
    h1, Measure.infinitePi_map_curry (fun a b ↦ P.map (Y a b))]
  refine congrArg Measure.infinitePi (funext fun a ↦ ?_)
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hY a)).mp (hch_ind a)).symm

private lemma iIndepFun_obsSlice_of_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i t, Measurable (X i t))
    (hind : iIndepFun (fun p : ι × ℕ ↦ X p.1 p.2) P) : iIndepFun (obsSlice X) P := by
  have hswap : iIndepFun (fun q : ℕ × ι ↦ X q.2 q.1) P :=
    hind.precomp (Equiv.prodComm ℕ ι).injective
  have htr := iIndepFun_traj_of_prod (Y := fun t i ↦ X i t) (fun t i ↦ hX i t) hswap
  simpa only [funext (obsSlice_def X)] using htr

private lemma obsFiltration_eq_comap_prefix (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (ν : ℕ) :
    obsFiltration X hX ν =
      MeasurableSpace.comap (fun ω (p : Fin ν × ι) ↦ X p.2 p.1.1 ω) inferInstance := by
  apply le_antisymm
  · refine iSup₂_le fun k hk ↦ ?_
    have hslice : obsSlice X k =
        (fun (u : Fin ν × ι → EuclideanSpace ℝ (Fin m)) (i : ι) ↦ u (⟨k, hk⟩, i)) ∘
          (fun ω (p : Fin ν × ι) ↦ X p.2 p.1.1 ω) := by ext ω i; simp
    rw [hslice, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono (Measurable.comap_le (measurable_pi_iff.mpr fun i ↦ ?_))
    exact measurable_pi_apply ((⟨k, hk⟩, i) : Fin ν × ι)
  · let mν : MeasurableSpace Ω := obsFiltration X hX ν
    exact @Measurable.comap_le _ _ mν _ _
      ((@measurable_pi_iff _ _ _ mν _ _).mpr fun (p : Fin ν × ι) ↦
        measurable_obsFiltration_of_lt X hX p.2 p.1.2)

end FiltrationAndStructure

namespace IsChangePointFamily
variable {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

/-- `postChangeMeasure P_cp j` is a probability measure. -/
theorem prob_postChange (h : IsChangePointFamily f g X P_inf P_cp) (j : ι) :
    IsProbabilityMeasure (postChangeMeasure P_cp j) := h.prob_cp 0 j

/-- Mutual independence of all observations under `postChangeMeasure P_cp j`. -/
theorem indep_postChange (h : IsChangePointFamily f g X P_inf P_cp) (j : ι) :
    iIndepFun (fun p : ι × ℕ ↦ X p.1 p.2) (postChangeMeasure P_cp j) := h.indep_cp 0 j

/-- Combined `if`-formula for `(P_cp ν j).map (X i t)` when `[DecidableEq ι]`. -/
theorem map_cp [DecidableEq ι] (h : IsChangePointFamily f g X P_inf P_cp)
    (ν : ℕ) (j i : ι) (t : ℕ) :
    (P_cp ν j).map (X i t) = densityMeasure (if i = j ∧ ν ≤ t then g j else f i) := by
  by_cases hij : i = j
  · subst hij
    by_cases hν : ν ≤ t
    · simp [hν, h.map_cp_of_ge ν i t hν]
    · simp [hν, h.map_cp_of_lt ν i t (not_le.mp hν)]
  · simp [hij, h.map_cp_of_ne ν j i t hij]

/-- Under `postChangeMeasure P_cp j`, observations in channel `j` have density `g j`. -/
theorem map_postChange_self (h : IsChangePointFamily f g X P_inf P_cp) (j : ι) (t : ℕ) :
    (postChangeMeasure P_cp j).map (X j t) = densityMeasure (g j) :=
  h.map_cp_of_ge 0 j t (Nat.zero_le t)

/-- Under `postChangeMeasure P_cp j`, observations in channel `i ≠ j` have density `f i`. -/
theorem map_postChange_of_ne (h : IsChangePointFamily f g X P_inf P_cp) {i j : ι}
    (hij : i ≠ j) (t : ℕ) :
    (postChangeMeasure P_cp j).map (X i t) = densityMeasure (f i) :=
  h.map_cp_of_ne 0 j i t hij

/-- Single-channel independence of `(X i t)_{t ∈ ℕ}` under `P_inf`. -/
theorem iIndepFun_channel_inf (h : IsChangePointFamily f g X P_inf P_cp) (i : ι) :
    iIndepFun (X i) P_inf := h.indep_inf.precomp (g := fun t : ℕ ↦ (i, t))
  (Prod.mk_right_injective i)

/-- Single-channel identical distribution of `X i t` and `X i 0` under `P_inf`. -/
theorem identDistrib_channel_inf (h : IsChangePointFamily f g X P_inf P_cp) (i : ι) (t : ℕ) :
    IdentDistrib (X i t) (X i 0) P_inf P_inf :=
  ⟨(h.measurable_obs i t).aemeasurable, (h.measurable_obs i 0).aemeasurable,
    (h.map_inf i t).trans (h.map_inf i 0).symm⟩

/-- Single-channel independence of `(X i t)_{t ∈ ℕ}` under `P_cp ν j`. -/
theorem iIndepFun_channel_cp (h : IsChangePointFamily f g X P_inf P_cp) (ν : ℕ) (j i : ι) :
    iIndepFun (X i) (P_cp ν j) :=
  (h.indep_cp ν j).precomp (g := fun t : ℕ ↦ (i, t)) (Prod.mk_right_injective i)

/-- Single-channel independence of `(X i t)_{t ∈ ℕ}` under `postChangeMeasure P_cp j`. -/
theorem iIndepFun_channel_postChange (h : IsChangePointFamily f g X P_inf P_cp) (j i : ι) :
    iIndepFun (X i) (postChangeMeasure P_cp j) := h.iIndepFun_channel_cp 0 j i

/-- Single-channel identical distribution of `X i t` and `X i 0` under `postChangeMeasure`. -/
theorem identDistrib_channel_postChange (h : IsChangePointFamily f g X P_inf P_cp)
    (j i : ι) (t : ℕ) :
    IdentDistrib (X i t) (X i 0) (postChangeMeasure P_cp j) (postChangeMeasure P_cp j) :=
  ⟨(h.measurable_obs i t).aemeasurable, (h.measurable_obs i 0).aemeasurable, by
    by_cases hij : i = j
    · subst hij; exact (h.map_postChange_self i t).trans (h.map_postChange_self i 0).symm
    · exact (h.map_postChange_of_ne hij t).trans (h.map_postChange_of_ne hij 0).symm⟩

/-- For `i ≠ j`, `X i t` has the same law under `postChangeMeasure P_cp j` and `P_inf`. -/
theorem identDistrib_postChange_inf_of_ne (h : IsChangePointFamily f g X P_inf P_cp)
    {i j : ι} (hij : i ≠ j) (t : ℕ) :
    IdentDistrib (X i t) (X i t) (postChangeMeasure P_cp j) P_inf :=
  ⟨(h.measurable_obs i t).aemeasurable, (h.measurable_obs i t).aemeasurable,
    (h.map_postChange_of_ne hij t).trans (h.map_inf i t).symm⟩

/-- Mutual independence of channel trajectories `i ↦ (t ↦ X i t ω)` under `P_inf`. -/
theorem iIndepFun_channelTraj_inf (h : IsChangePointFamily f g X P_inf P_cp) :
    iIndepFun (fun i ω (t : ℕ) ↦ X i t ω) P_inf := by
  have := h.prob_inf; exact iIndepFun_traj_of_prod h.measurable_obs h.indep_inf

/-- Mutual independence of channel trajectories `i ↦ (t ↦ X i t ω)` under `P_cp ν j`. -/
theorem iIndepFun_channelTraj_cp (h : IsChangePointFamily f g X P_inf P_cp) (ν : ℕ) (j : ι) :
    iIndepFun (fun i ω (t : ℕ) ↦ X i t ω) (P_cp ν j) := by
  have := h.prob_cp ν j; exact iIndepFun_traj_of_prod h.measurable_obs (h.indep_cp ν j)

/-- Mutual independence of channel trajectories under `postChangeMeasure P_cp j`. -/
theorem iIndepFun_channelTraj_postChange (h : IsChangePointFamily f g X P_inf P_cp) (j : ι) :
    iIndepFun (fun i ω (t : ℕ) ↦ X i t ω) (postChangeMeasure P_cp j) :=
  h.iIndepFun_channelTraj_cp 0 j

/-- Mutual independence of observation slices `obsSlice X t` under `P_inf`. -/
theorem iIndepFun_obsSlice_inf (h : IsChangePointFamily f g X P_inf P_cp) :
    iIndepFun (obsSlice X) P_inf := by
  have := h.prob_inf; exact iIndepFun_obsSlice_of_prod h.measurable_obs h.indep_inf

/-- Mutual independence of observation slices `obsSlice X t` under `P_cp ν j`. -/
theorem iIndepFun_obsSlice_cp (h : IsChangePointFamily f g X P_inf P_cp) (ν : ℕ) (j : ι) :
    iIndepFun (obsSlice X) (P_cp ν j) := by
  have := h.prob_cp ν j; exact iIndepFun_obsSlice_of_prod h.measurable_obs (h.indep_cp ν j)

/-- Pre-change law agreement: every `obsFiltration X h.measurable_obs ν`-measurable event `E` has
identical probability under `P_cp ν j` and `P_inf`. -/
theorem measure_eq_on_obsFiltration (h : IsChangePointFamily f g X P_inf P_cp)
    (ν : ℕ) (j : ι) {E : Set Ω} (hE : MeasurableSet[obsFiltration X h.measurable_obs ν] E) :
    P_cp ν j E = P_inf E := by
  have := h.prob_inf; have := h.prob_cp ν j
  rw [obsFiltration_eq_comap_prefix X h.measurable_obs ν] at hE
  rcases hE with ⟨B, hB, rfl⟩
  let Φ : Ω → (Fin ν × ι → EuclideanSpace ℝ (Fin m)) := fun ω p ↦ X p.2 p.1.1 ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun p ↦ h.measurable_obs p.2 p.1.1
  have hinj : Function.Injective (fun p : Fin ν × ι ↦ (p.2, p.1.1)) := by
    rintro ⟨⟨k₁, _⟩, i₁⟩ ⟨⟨k₂, _⟩, i₂⟩ heq
    simp only [Prod.mk.injEq] at heq; ext <;> simp [heq.1, heq.2]
  have hind_cp : iIndepFun (fun (p : Fin ν × ι) ω ↦ X p.2 p.1.1 ω) (P_cp ν j) :=
    (h.indep_cp ν j).precomp hinj
  have hind_inf : iIndepFun (fun (p : Fin ν × ι) ω ↦ X p.2 p.1.1 ω) P_inf :=
    h.indep_inf.precomp hinj
  have hmap_eq : (P_cp ν j).map Φ = P_inf.map Φ := by
    rw [hind_cp.map_fun_eq_infinitePi_map (fun p : Fin ν × ι ↦ h.measurable_obs p.2 p.1.1),
      hind_inf.map_fun_eq_infinitePi_map (fun p : Fin ν × ι ↦ h.measurable_obs p.2 p.1.1)]
    refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
    rw [h.map_inf p.2 p.1.1]
    by_cases hij : p.2 = j
    · subst hij; exact h.map_cp_of_lt ν p.2 p.1.1 p.1.2
    · exact h.map_cp_of_ne ν j p.2 p.1.1 hij
  change P_cp ν j (Φ ⁻¹' B) = P_inf (Φ ⁻¹' B)
  rw [← Measure.map_apply hΦ_meas hB, hmap_eq, Measure.map_apply hΦ_meas hB]

/-- Trimming `P_cp ν j` and `P_inf` to `obsFiltration X h.measurable_obs ν` yields equal
measures. -/
theorem trim_obsFiltration_eq (h : IsChangePointFamily f g X P_inf P_cp) (ν : ℕ) (j : ι) :
    (P_cp ν j).trim ((obsFiltration X h.measurable_obs).le ν) =
      P_inf.trim ((obsFiltration X h.measurable_obs).le ν) := by
  refine @Measure.ext _ (obsFiltration X h.measurable_obs ν) _ _ fun E hE ↦ ?_
  rw [trim_measurableSet_eq _ hE, trim_measurableSet_eq _ hE]
  exact h.measure_eq_on_obsFiltration ν j hE

/-- Under `P_cp ν j`, the post-change shifted trajectory `fun ω t k ↦ X k (ν + t) ω` is
independent of `obsFiltration X h.measurable_obs ν`. -/
theorem indep_obsFiltration_shiftedTrajectory (h : IsChangePointFamily f g X P_inf P_cp)
    (ν : ℕ) (j : ι) :
    Indep (obsFiltration X h.measurable_obs ν)
      (MeasurableSpace.comap (fun ω (t : ℕ) (k : ι) ↦ X k (ν + t) ω) inferInstance)
      (P_cp ν j) := by
  let S : Set (ι × ℕ) := {p | p.2 < ν}
  let U : Set (ι × ℕ) := {p | ν ≤ p.2}
  have hdisj : Disjoint S U :=
    Set.disjoint_left.mpr fun p (hpS : p.2 < ν) (hpU : ν ≤ p.2) ↦ not_le_of_gt hpS hpU
  have hind := indep_iSup_of_disjoint
    (fun p : ι × ℕ ↦ (h.measurable_obs p.1 p.2).comap_le) (h.indep_cp ν j) hdisj
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · let mU : MeasurableSpace Ω := ⨆ i ∈ U, MeasurableSpace.comap (X i.1 i.2) inferInstance
    refine @Measurable.comap_le _ _ mU _ _
      ((@measurable_pi_iff _ _ _ mU _ _).mpr fun t ↦
        (@measurable_pi_iff _ _ _ mU _ _).mpr fun k ↦ ?_)
    have hmem : ((k, ν + t) : ι × ℕ) ∈ U := Nat.le_add_right ν t
    exact (comap_measurable (X k (ν + t))).mono
      (le_biSup (fun p : ι × ℕ ↦ MeasurableSpace.comap (X p.1 p.2) inferInstance) hmem) le_rfl
  · rw [obsFiltration_eq_comap_prefix X h.measurable_obs ν]
    let mS : MeasurableSpace Ω := ⨆ i ∈ S, MeasurableSpace.comap (X i.1 i.2) inferInstance
    refine @Measurable.comap_le _ _ mS _ _
      ((@measurable_pi_iff _ _ _ mS _ _).mpr fun (p : Fin ν × ι) ↦ ?_)
    have hmem : ((p.2, p.1.1) : ι × ℕ) ∈ S := p.1.2
    exact (comap_measurable (X p.2 p.1.1)).mono
      (le_biSup (fun q : ι × ℕ ↦ MeasurableSpace.comap (X q.1 q.2) inferInstance) hmem) le_rfl

/-- The post-change shifted trajectory `fun ω t k ↦ X k (ν + t) ω` under `P_cp ν j` has the same
law as the unshifted trajectory `fun ω t k ↦ X k t ω` under `postChangeMeasure P_cp j`. -/
theorem identDistrib_shiftedTrajectory_postChange (h : IsChangePointFamily f g X P_inf P_cp)
    (ν : ℕ) (j : ι) :
    IdentDistrib (fun ω (t : ℕ) (k : ι) ↦ X k (ν + t) ω) (fun ω (t : ℕ) (k : ι) ↦ X k t ω)
      (P_cp ν j) (postChangeMeasure P_cp j) := by
  have := h.prob_cp ν j; have := h.prob_postChange j
  let E := EuclideanSpace ℝ (Fin m)
  have hinj_shift : Function.Injective (fun q : ℕ × ι ↦ (q.2, ν + q.1)) := by
    rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq
    simp only [Prod.mk.injEq, add_right_inj] at heq; exact Prod.ext heq.2 heq.1
  have hind_shift : iIndepFun (fun (q : ℕ × ι) ω ↦ X q.2 (ν + q.1) ω) (P_cp ν j) :=
    (h.indep_cp ν j).precomp hinj_shift
  have hind_zero : iIndepFun (fun (q : ℕ × ι) ω ↦ X q.2 q.1 ω) (postChangeMeasure P_cp j) :=
    (h.indep_postChange j).precomp (Equiv.prodComm ℕ ι).injective
  have hm_shift : Measurable (fun ω (q : ℕ × ι) ↦ X q.2 (ν + q.1) ω) :=
    measurable_pi_iff.mpr fun q ↦ h.measurable_obs q.2 (ν + q.1)
  have hm_zero : Measurable (fun ω (q : ℕ × ι) ↦ X q.2 q.1 ω) :=
    measurable_pi_iff.mpr fun q ↦ h.measurable_obs q.2 q.1
  refine ⟨(measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun k ↦
      h.measurable_obs k (ν + t)).aemeasurable,
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun k ↦
      h.measurable_obs k t).aemeasurable, ?_⟩
  have hc_shift : (fun ω (t : ℕ) (k : ι) ↦ X k (ν + t) ω) =
      (MeasurableEquiv.curry ℕ ι E) ∘ (fun ω (q : ℕ × ι) ↦ X q.2 (ν + q.1) ω) := rfl
  have hc_zero : (fun ω (t : ℕ) (k : ι) ↦ X k t ω) =
      (MeasurableEquiv.curry ℕ ι E) ∘ (fun ω (q : ℕ × ι) ↦ X q.2 q.1 ω) := rfl
  rw [hc_shift, hc_zero, ← Measure.map_map (MeasurableEquiv.curry ℕ ι E).measurable hm_shift,
    ← Measure.map_map (MeasurableEquiv.curry ℕ ι E).measurable hm_zero]
  congr 1
  rw [hind_shift.map_fun_eq_infinitePi_map (fun q : ℕ × ι ↦ h.measurable_obs q.2 (ν + q.1)),
    hind_zero.map_fun_eq_infinitePi_map (fun q : ℕ × ι ↦ h.measurable_obs q.2 q.1)]
  refine congrArg Measure.infinitePi (funext fun q ↦ ?_)
  by_cases hqj : q.2 = j
  · subst hqj
    exact (h.map_cp_of_ge ν q.2 (ν + q.1) (Nat.le_add_right ν q.1)).trans
      (h.map_postChange_self q.2 q.1).symm
  · exact (h.map_cp_of_ne ν j q.2 (ν + q.1) hqj).trans
      (h.map_postChange_of_ne hqj q.1).symm

end IsChangePointFamily

/-! ### Sequential diagnosis classes and Lorden's worst-case delay -/

section DiagnosisAndDelay
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}

/-- A pair `(T, D)` is an adapted sequential diagnosis procedure if `T` is a stopping time for
`obsFiltration X hX` and every `{T = n ∧ D = i}` is `obsFiltration X hX n`-measurable. -/
def IsSequentialDiagnosis (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (T : Ω → WithTop ℕ) (D : Ω → ι) : Prop :=
  IsStoppingTime (obsFiltration X hX) T ∧
    ∀ (n : ℕ) (i : ι), MeasurableSet[obsFiltration X hX n] {ω | T ω = (n : WithTop ℕ) ∧ D ω = i}
/-- Definitional unfolding of `IsSequentialDiagnosis`. -/
theorem isSequentialDiagnosis_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (T : Ω → WithTop ℕ) (D : Ω → ι) :
    IsSequentialDiagnosis X hX T D = (IsStoppingTime (obsFiltration X hX) T ∧
      ∀ (n : ℕ) (i : ι),
        MeasurableSet[obsFiltration X hX n] {ω | T ω = (n : WithTop ℕ) ∧ D ω = i}) := by rfl
/-- Characterization of `IsSequentialDiagnosis`. -/
@[simp] theorem isSequentialDiagnosis_iff (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (T : Ω → WithTop ℕ) (D : Ω → ι) :
    IsSequentialDiagnosis X hX T D ↔ IsStoppingTime (obsFiltration X hX) T ∧
      ∀ (n : ℕ) (i : ι),
        MeasurableSet[obsFiltration X hX n] {ω | T ω = (n : WithTop ℕ) ∧ D ω = i} := by rfl

/-- False-alarm-controlled class `𝒞(α)` of diagnosis procedures with `1 / α ≤ E_∞[T]`. -/
def falseAlarmClass (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (P_inf : Measure Ω) (α : ℝ) :
    Set ((Ω → WithTop ℕ) × (Ω → ι)) :=
  {p | IsSequentialDiagnosis X hX p.1 p.2 ∧
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (p.1 ω) ∂P_inf}
/-- Definitional formula for `falseAlarmClass`. -/
theorem falseAlarmClass_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (P_inf : Measure Ω) (α : ℝ) :
    falseAlarmClass X hX P_inf α = {p | IsSequentialDiagnosis X hX p.1 p.2 ∧
      ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (p.1 ω) ∂P_inf} := by rfl
/-- Membership characterization for `falseAlarmClass`. -/
@[simp] theorem mem_falseAlarmClass_iff {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)} {P_inf : Measure Ω} {α : ℝ}
    {p : (Ω → WithTop ℕ) × (Ω → ι)} :
    p ∈ falseAlarmClass X hX P_inf α ↔ IsSequentialDiagnosis X hX p.1 p.2 ∧
      ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (p.1 ω) ∂P_inf := by rfl

/-- Worst-case conditional probability of false isolation given no false alarm. -/
noncomputable def worstCaseFalseIsolationProb (P_cp : ℕ → ι → Measure Ω)
    (T : Ω → WithTop ℕ) (D : Ω → ι) : ℝ :=
  ⨆ (j : ι) (ν : ℕ), ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j}
/-- Definitional formula for `worstCaseFalseIsolationProb`. -/
theorem worstCaseFalseIsolationProb_def (P_cp : ℕ → ι → Measure Ω)
    (T : Ω → WithTop ℕ) (D : Ω → ι) : worstCaseFalseIsolationProb P_cp T D =
      ⨆ (j : ι) (ν : ℕ), ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j} := by rfl

private lemma cond_measureReal_le_one (μ : Measure Ω) (s t : Set Ω) : (μ[|s]).real t ≤ 1 := by
  rcases eq_zero_or_isProbabilityMeasure (μ[|s]) with h0 | hprob
  · simp [h0]
  · exact (measureReal_mono (Set.subset_univ t)).trans_eq probReal_univ

/-- Over `[Nonempty ι]`, `worstCaseFalseIsolationProb P_cp T D ≤ β` iff every
`((P_cp ν j)[|{T > ν}]).real {D ≠ j} ≤ β`. -/
theorem worstCaseFalseIsolationProb_le_iff [Nonempty ι] {P_cp : ℕ → ι → Measure Ω}
    {T : Ω → WithTop ℕ} {D : Ω → ι} {β : ℝ} :
    worstCaseFalseIsolationProb P_cp T D ≤ β ↔
      ∀ (j : ι) (ν : ℕ),
        ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j} ≤ β := by
  have hbdd_inner : ∀ j : ι, BddAbove (Set.range fun ν : ℕ ↦
      ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j}) :=
    fun j ↦ ⟨1, Set.forall_mem_range.mpr fun _ ↦ cond_measureReal_le_one _ _ _⟩
  have hbdd_outer : BddAbove (Set.range fun j : ι ↦ ⨆ ν : ℕ,
      ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j}) :=
    ⟨1, Set.forall_mem_range.mpr fun _ ↦ ciSup_le fun _ ↦ cond_measureReal_le_one _ _ _⟩
  rw [worstCaseFalseIsolationProb_def, ciSup_le_iff hbdd_outer]
  exact forall_congr' fun j ↦ ciSup_le_iff (hbdd_inner j)

/-- Diagnosis class `𝒞(α, β)` controlling both pre-change ARL and worst-case false isolation. -/
def diagnosisClass (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (α β : ℝ) : Set ((Ω → WithTop ℕ) × (Ω → ι)) :=
  {p | p ∈ falseAlarmClass X hX P_inf α ∧
    ∀ (j : ι) (ν : ℕ), ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < p.1 ω}]).real {ω | p.2 ω ≠ j} ≤ β}
/-- Definitional formula for `diagnosisClass`. -/
theorem diagnosisClass_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (α β : ℝ) : diagnosisClass X hX P_inf P_cp α β =
      {p | p ∈ falseAlarmClass X hX P_inf α ∧ ∀ (j : ι) (ν : ℕ),
        ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < p.1 ω}]).real {ω | p.2 ω ≠ j} ≤ β} := by rfl
/-- Membership characterization for `diagnosisClass`. -/
@[simp] theorem mem_diagnosisClass_iff {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)} {P_inf : Measure Ω}
    {P_cp : ℕ → ι → Measure Ω} {α β : ℝ} {p : (Ω → WithTop ℕ) × (Ω → ι)} :
    p ∈ diagnosisClass X hX P_inf P_cp α β ↔ p ∈ falseAlarmClass X hX P_inf α ∧
      ∀ (j : ι) (ν : ℕ), ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < p.1 ω}]).real {ω | p.2 ω ≠ j} ≤ β := by
  rfl

/-- Lorden's essential-supremum conditional expected detection delay at change point `ν` when
stream `i` changes, guarded to equal `⊤` when `T` is non-integrable on `{T > ν}`. -/
noncomputable def lordenDelayAt (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) (T : Ω → WithTop ℕ) (ν : ℕ) : ℝ≥0∞ :=
  let A : Set Ω := {ω | (ν : WithTop ℕ) < T ω}
  if ∫⁻ ω in A, ENat.toENNReal (T ω) ∂(P_cp ν i) = ⊤ then ⊤
  else essSup (fun ω ↦ ENNReal.ofReal
    ((P_cp ν i)[A.indicator (fun ω' ↦ (((T ω').untopA - ν : ℕ) : ℝ)) |
      obsFiltration X hX ν] ω)) ((P_cp ν i).restrict A)
/-- Definitional formula for `lordenDelayAt`. -/
theorem lordenDelayAt_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) (T : Ω → WithTop ℕ) (ν : ℕ) :
    lordenDelayAt X hX P_cp i T ν =
      let A : Set Ω := {ω | (ν : WithTop ℕ) < T ω}
      if ∫⁻ ω in A, ENat.toENNReal (T ω) ∂(P_cp ν i) = ⊤ then ⊤
      else essSup (fun ω ↦ ENNReal.ofReal
        ((P_cp ν i)[A.indicator (fun ω' ↦ (((T ω').untopA - ν : ℕ) : ℝ)) |
          obsFiltration X hX ν] ω)) ((P_cp ν i).restrict A) := by rfl

/-- Lorden's worst-case detection delay `𝒥_i[T] = sup_{ν ∈ ℕ} lordenDelayAt X hX P_cp i T ν`. -/
noncomputable def lordenDelay (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) (T : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ ν : ℕ, lordenDelayAt X hX P_cp i T ν
/-- Definitional formula for `lordenDelay`. -/
theorem lordenDelay_def (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) (T : Ω → WithTop ℕ) :
    lordenDelay X hX P_cp i T = ⨆ ν : ℕ, lordenDelayAt X hX P_cp i T ν := by rfl
/-- `lordenDelay` dominates `lordenDelayAt` at every change point `ν`. -/
theorem lordenDelayAt_le_lordenDelay (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) (T : Ω → WithTop ℕ) (ν : ℕ) :
    lordenDelayAt X hX P_cp i T ν ≤ lordenDelay X hX P_cp i T :=
  le_iSup (lordenDelayAt X hX P_cp i T) ν

private lemma ofReal_untopA_eq_toENNReal {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

/-- At `ν = 0`, for any stopping time `T ≥ 1` under probability measure `P_cp 0 i`,
`lordenDelayAt` equals the post-change expectation `∫⁻ ω, ENat.toENNReal (T ω) ∂(P_cp 0 i)`. -/
theorem lordenDelayAt_zero_eq_lintegral (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t))
    (P_cp : ℕ → ι → Measure Ω) (i : ι) [IsProbabilityMeasure (P_cp 0 i)]
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (obsFiltration X hX) T)
    (hT_pos : ∀ ω, (1 : WithTop ℕ) ≤ T ω) :
    lordenDelayAt X hX P_cp i T 0 = ∫⁻ ω, ENat.toENNReal (T ω) ∂(postChangeMeasure P_cp i) := by
  have hA : {ω | ((0 : ℕ) : WithTop ℕ) < T ω} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (hT_pos ω)
  rw [lordenDelayAt_def, postChangeMeasure_def]; dsimp only
  rw [hA, Measure.restrict_univ, Set.indicator_univ]
  split_ifs with htop
  · exact htop.symm
  · have hae_fin := hT.ae_ne_top_of_lintegral_toENNReal_ne_top htop
    have hae_eq : (fun ω ↦ ENNReal.ofReal (((T ω).untopA : ℝ))) =ᵐ[P_cp 0 i]
        fun ω ↦ ENat.toENNReal (T ω) := by
      filter_upwards [hae_fin] with ω hω using ofReal_untopA_eq_toENNReal hω
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (((T ω).untopA : ℝ)) ∂(P_cp 0 i) =
        ∫⁻ ω, ENat.toENNReal (T ω) ∂(P_cp 0 i) := lintegral_congr_ae hae_eq
    have hint_u : Integrable (fun ω ↦ ((T ω).untopA : ℝ)) (P_cp 0 i) := by
      refine ⟨(measurable_from_nat.comp hT.measurable'.untopA).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), hlint_eq]
      exact lt_top_iff_ne_top.mpr htop
    have hofReal : ENNReal.ofReal (∫ ω, ((T ω).untopA : ℝ) ∂(P_cp 0 i)) =
        ∫⁻ ω, ENat.toENNReal (T ω) ∂(P_cp 0 i) :=
      (ofReal_integral_eq_lintegral_ofReal hint_u
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).trans hlint_eq
    simp only [tsub_zero, obsFiltration_zero, condExp_bot, hofReal, essSup_const']

end DiagnosisAndDelay

end Papers.arxiv_2511_03967
