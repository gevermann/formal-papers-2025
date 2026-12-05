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

public import Papers.arxiv_2503_16039.MeanFieldHJBOpt
public import Papers.arxiv_2503_16039.MultiAgentPeerLevy

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_16039.MultiAgentVerificationUpper

/-!
# Mean-Field Verification Kernel, Drift, and Majorant Bounds

Helper bounds and HJB drift-gap identities for Section 3.2 (`Lemma 3.9`, `main.tex` L990–1015)
of arXiv:2503.16039v4 (Bank & Sedrakjan).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Mean-Field Verification Kernel, Drift, and Majorant Bounds -/

section MFVerifyDefs

theorem mfMeanX0_pos {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) : 0 < mfMeanX0 𝕋 τ := by
  rw [mfMeanX0_def]; exact Real.exp_pos _

/-- Mean-field jump kernel `G` in the predictable exponential-Lévy representation of type `t`'s
CRRA relative utility against `mfMeanJump`. -/
def mfVerifyKernel {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (π : T → ℝ → ℝ) (t : T) (z φ : ℝ) (e : Ec × Ei) : ℝ :=
  if (τ t).ζ e = z then
    (1 + φ * (τ t).η e) ^ (1 - (τ t).α) *
      (mfMeanJump 𝕋 νi τ π e.1) ^ (-(τ t).θ * (1 - (τ t).α))
  else 1

@[simp]
theorem mfVerifyKernel_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (π : T → ℝ → ℝ) (t : T) (z φ : ℝ) (e : Ec × Ei) :
    mfVerifyKernel 𝕋 νi τ π t z φ e =
      if (τ t).ζ e = z then
        (1 + φ * (τ t).η e) ^ (1 - (τ t).α) *
          (mfMeanJump 𝕋 νi τ π e.1) ^ (-(τ t).θ * (1 - (τ t).α))
      else 1 := by rfl

/-- Zero-signal drift `drift0` in the predictable exponential-Lévy decomposition for type `t`,
normalized by subtracting the zero-signal and nonzero-signal HJB suprema. -/
def mfVerifyDrift0 {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (φ : ℝ) : ℝ :=
  (1 - (τ t).α) * (((τ t).κ - (τ t).r) * φ -
    (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 -
    (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * φ * mfMeanCommonVol 𝕋 τ π -
    sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) -
    ∫ z in ({0}ᶜ : Set ℝ), sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)
      ∂(signalMeasure ν (τ t).ζ))

@[simp]
theorem mfVerifyDrift0_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (φ : ℝ) :
    mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t φ =
      (1 - (τ t).α) * (((τ t).κ - (τ t).r) * φ -
        (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * φ * mfMeanCommonVol 𝕋 τ π -
        sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) -
        ∫ z in ({0}ᶜ : Set ℝ), sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)
          ∂(signalMeasure ν (τ t).ζ)) := by rfl

/-- Linear Brownian coefficient `c_lin k` (`false` = idiosyncratic `W`, `true` = common `W⁰`). -/
def mfVerifyCLin {E : Type*} [MeasurableSpace E] (ty : InvestorType E) (k : Bool) : ℝ :=
  if k then (1 - ty.α) * ty.σ₀ else (1 - ty.α) * ty.σ

@[simp]
theorem mfVerifyCLin_false {E : Type*} [MeasurableSpace E] (ty : InvestorType E) :
    mfVerifyCLin ty false = (1 - ty.α) * ty.σ := by rfl

@[simp]
theorem mfVerifyCLin_true {E : Type*} [MeasurableSpace E] (ty : InvestorType E) :
    mfVerifyCLin ty true = (1 - ty.α) * ty.σ₀ := by rfl

/-- Constant Brownian shift `c_const k` induced by `mfMeanCommonVol 𝕋 τ π`. -/
def mfVerifyCConst {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) (t : T) (k : Bool) : ℝ :=
  if k then -(τ t).θ * (1 - (τ t).α) * mfMeanCommonVol 𝕋 τ π else 0

@[simp]
theorem mfVerifyCConst_false {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) (t : T) :
    mfVerifyCConst 𝕋 τ π t false = 0 := by rfl

@[simp]
theorem mfVerifyCConst_true {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] (𝕋 : Measure T)
    (τ : T → InvestorType E) (π : T → ℝ → ℝ) (t : T) :
    mfVerifyCConst 𝕋 τ π t true = -(τ t).θ * (1 - (τ t).α) * mfMeanCommonVol 𝕋 τ π := by rfl

end MFVerifyDefs

/-! ### 2. Kernel Majorants and HJB Drift-Gap Identity -/

section MFVerifyBounds

theorem continuous_mfVerifyDrift0 {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) :
    Continuous (mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t) := by
  unfold mfVerifyDrift0
  exact continuous_const.mul ((((continuous_const.mul continuous_id).sub
    (continuous_const.mul (continuous_id.pow 2))).sub
    ((continuous_const.mul continuous_id).mul continuous_const)).sub continuous_const |>.sub
    continuous_const)

theorem measurable_mfVerifyKernel {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (𝕋 : Measure T) [SFinite 𝕋] (νi : Measure Ei) [SFinite νi]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ)))
    {π : T → ℝ → ℝ} (hπ_m : Measurable (Function.uncurry π)) (t : T) (z : ℝ) :
    Measurable (Function.uncurry (mfVerifyKernel 𝕋 νi τ π t z)) := by
  change Measurable fun q : ℝ × (Ec × Ei) ↦ mfVerifyKernel 𝕋 νi τ π t z q.1 q.2
  simp_rw [mfVerifyKernel_apply]
  have hζ_eq : MeasurableSet {q : ℝ × (Ec × Ei) | (τ t).ζ q.2 = z} :=
    ((τ t).ζ_meas (measurableSet_singleton z)).preimage measurable_snd
  have hm_mean : Measurable fun q : ℝ × (Ec × Ei) ↦ mfMeanJump 𝕋 νi τ π q.2.1 :=
    (measurable_mfMeanJump 𝕋 νi τ hη hζ hπ_m).comp (measurable_fst.comp measurable_snd)
  have hm_val : Measurable fun q : ℝ × (Ec × Ei) ↦
      (1 + q.1 * (τ t).η q.2) ^ (1 - (τ t).α) *
        (mfMeanJump 𝕋 νi τ π q.2.1) ^ (-(τ t).θ * (1 - (τ t).α)) :=
    ((measurable_const.add (measurable_fst.mul ((τ t).η_meas.comp measurable_snd))).pow_const
      _).mul (hm_mean.pow_const _)
  exact Measurable.ite hζ_eq hm_val measurable_const

private lemma mfVerifyKernel_sub_one_eq_relUtility {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {𝕋 : Measure T} {νi : Measure Ei}
    {τ : T → InvestorType (Ec × Ei)} {π : T → ℝ → ℝ} {t : T} {φ : ℝ} {e : Ec × Ei}
    (ha : 0 < 1 + φ * (τ t).η e) (hb : 0 < mfMeanJump 𝕋 νi τ π e.1) :
    mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) φ e - 1 =
      (1 - (τ t).α) * (relUtilityReal (τ t).α (τ t).θ (1 + φ * (τ t).η e)
        (mfMeanJump 𝕋 νi τ π e.1) - relUtilityReal (τ t).α (τ t).θ 1 1) := by
  simp only [mfVerifyKernel_apply, ↓reduceIte]
  rw [mul_sub (1 - (τ t).α), one_sub_mul_relUtilityReal _ _ _ _ (τ t).α_ne_one,
    one_sub_mul_relUtilityReal _ _ _ _ (τ t).α_ne_one, Real.one_rpow, one_mul, Real.one_rpow,
    Real.mul_rpow ha.le (Real.rpow_pos_of_pos hb _).le, ← Real.rpow_mul hb.le,
    show -(τ t).θ * (1 - (τ t).α) = (1 - (τ t).α) * -(τ t).θ by ring]

private lemma integrable_nu_of_nuc_mf {Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]
    (lam : ℝ≥0) {νc : Measure Ec} {νi : Measure Ei} [IsProbabilityMeasure νi] {g : Ec → ℝ}
    (hg : Integrable g νc) : Integrable (fun e : Ec × Ei ↦ g e.1) (lam • νc.prod νi) :=
  (hg.comp_fst νi).smul_measure ENNReal.coe_ne_top

theorem mfVerifyKernel_bounds {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let hfin := ((isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht).2.2.2.1
    let S := (Set.Finite.insert 0 hfin).toFinset
    ∃ (δ_p c_lo : ℝ) (f_maj M_maj : Ec × Ei → ℝ) (l u : ℝ → ℝ) (Bad : Set (Ec × Ei)),
      0 < δ_p ∧ δ_p ≤ 1 ∧ 0 < c_lo ∧ c_lo ≤ 1 ∧ Measurable f_maj ∧ (∀ e, 1 ≤ f_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (f_maj e) ^ p) ν) ∧
      Measurable M_maj ∧ (∀ e, 1 ≤ M_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (M_maj e) ^ p) ν) ∧
      (∀ z ∈ S, l z ≤ u z) ∧ (∀ z ∈ S, barPhi t z = Set.Icc (l z) (u z)) ∧
      MeasurableSet Bad ∧ ν Bad = 0 ∧
      (∀ e ∉ Bad,
        δ_p ≤ mfMeanJump 𝕋 νi τ π e.1 ∧ mfMeanJump 𝕋 νi τ π e.1 ≤ f_maj e ∧
        (∀ z ∈ insert 0 (Set.range (τ t).ζ), ∀ φ ∈ barPhi t z,
          (z = (τ t).ζ e → δ_p ≤ 1 + φ * (τ t).η e ∧ 1 + φ * (τ t).η e ≤ f_maj e) ∧
          c_lo * (f_maj e) ^ (-|1 - (τ t).α|) ≤ mfVerifyKernel 𝕋 νi τ π t z φ e ∧
          mfVerifyKernel 𝕋 νi τ π t z φ e ≤ M_maj e) ∧
        (∀ z ∈ insert 0 (Set.range (τ t).ζ),
          ContinuousOn (fun φ ↦ mfVerifyKernel 𝕋 νi τ π t z φ e) (barPhi t z))) ∧
      (∀ z ∈ S, ∀ᵐ e ∂ν,
        (∀ φ ∈ Set.Icc (l z) (u z),
          c_lo * (f_maj e) ^ (-|1 - (τ t).α|) ≤ mfVerifyKernel 𝕋 νi τ π t z φ e ∧
          mfVerifyKernel 𝕋 νi τ π t z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ mfVerifyKernel 𝕋 νi τ π t z φ e) (Set.Icc (l z) (u z))) := by
  classical
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin := ht'.2.2.2.1
  let S := (Set.Finite.insert 0 hfin).toFinset
  let l : ℝ → ℝ := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t
  let u : ℝ → ℝ := mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t
  have hbar (z : ℝ) : barPhi t z = Set.Icc (l z) (u z) :=
    mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
  have hlu (z : ℝ) : l z ≤ u z := mfBarPhi_Icc_of_nonempty
    ⟨0, zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf hc₀
      (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_zero, hδ₀_nz⟩ :=
    mfBarPhi_jump_lower_bound (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
      haFin hbFin haInf hbInf t
  obtain ⟨c_bar, hc_bar_pos, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_c_m, hf_c_ge1, hf_c_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  let δ_p : ℝ := min 1 (min δ₀ c_bar)
  have hδp_pos : 0 < δ_p := lt_min one_pos (lt_min hδ₀_pos hc_bar_pos)
  have hδp_le1 : δ_p ≤ 1 := min_le_left _ _
  let f_t : Ec × Ei → ℝ := fun e ↦ 1 + c₀⁻¹ * (1 + max 0 (1 + (τ t).η e))
  have hf_t_m : Measurable f_t := measurable_const.add (measurable_const.mul
    (measurable_const.add (measurable_const.max (measurable_const.add (τ t).η_meas))))
  have hf_t_ge1 (e : Ec × Ei) : 1 ≤ f_t e := le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr hc₀.le) (by linarith [le_max_left (0 : ℝ) (1 + (τ t).η e)]))
  have hge_nu : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
    rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t).η).mp ht'.1
  have hf_t_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (f_t e) ^ p) ν := by
    have hdom := ((integrable_const (1 : ℝ)).add
      ((((integrable_const (1 : ℝ)).add (ht'.2.2.2.2.2.2 p hp)).const_mul
        (2 ^ p)).const_mul ((1 + c₀⁻¹) ^ p))).const_mul (2 ^ p)
    refine hdom.mono' (hf_t_m.pow_const p).stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hge_nu] with e he
    have h0 : 0 ≤ 1 + (τ t).η e := by linarith
    have hf0 : 0 ≤ f_t e := zero_le_one.trans (hf_t_ge1 e)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hf0 _)]
    have hle1 : f_t e ≤ 1 + (1 + c₀⁻¹) * (1 + (1 + (τ t).η e)) := by
      dsimp [f_t]; rw [max_eq_right h0]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) 1
    refine (Real.rpow_le_rpow hf0 hle1 hp.le).trans
      ((rpow_add_le_const_mul zero_le_one (mul_nonneg (by positivity) (by linarith)) hp).trans ?_)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by linarith)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((rpow_add_le_const_mul zero_le_one h0 hp).trans_eq (by rw [Real.one_rpow]; rfl))
      (Real.rpow_nonneg (by positivity) _))) (Real.rpow_nonneg (by norm_num) _)
  let f_maj : Ec × Ei → ℝ := fun e ↦ f_t e + f_c e.1
  have hf_m : Measurable f_maj := hf_t_m.add (hf_c_m.comp measurable_fst)
  have hf1 (e : Ec × Ei) : 1 ≤ f_maj e :=
    (hf_t_ge1 e).trans (le_add_of_nonneg_right (zero_le_one.trans (hf_c_ge1 e.1)))
  have hf_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (f_maj e) ^ p) ν := by
    have hdom := ((hf_t_int p hp).add (integrable_nu_of_nuc_mf lam (hf_c_int p hp))).const_mul
      (2 ^ p)
    refine hdom.mono' (hf_m.pow_const p).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun e ↦ ?_)
    have h1 : 0 ≤ f_t e := zero_le_one.trans (hf_t_ge1 e)
    have h2 : 0 ≤ f_c e.1 := zero_le_one.trans (hf_c_ge1 e.1)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg h1 h2) _)]
    exact rpow_add_le_const_mul h1 h2 hp
  let α := (τ t).α; let θ := (τ t).θ; let q_lo : ℝ := |1 - α|
  let c_lo : ℝ := min 1 (min (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let C_hi : ℝ := max 1 (max (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let M_maj : Ec × Ei → ℝ := fun e ↦ C_hi * (f_maj e) ^ q_lo
  have hq_nn : 0 ≤ q_lo := abs_nonneg _
  have hc_pos : 0 < c_lo := lt_min one_pos (lt_min (Real.rpow_pos_of_pos hδp_pos _)
    (Real.rpow_pos_of_pos hδp_pos _))
  have hC_ge1 : 1 ≤ C_hi := le_max_left _ _
  have hM_m : Measurable M_maj := measurable_const.mul (hf_m.pow_const q_lo)
  have hM_ge1 (e : Ec × Ei) : 1 ≤ M_maj e := by
    have hrp1 : 1 ≤ (f_maj e) ^ q_lo := Real.one_le_rpow (hf1 e) hq_nn; nlinarith
  have hM_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (M_maj e) ^ p) ν := by
    have hq_pos : 0 < q_lo := abs_pos.mpr (sub_ne_zero.mpr (τ t).α_ne_one.symm)
    refine ((hf_int (q_lo * p) (mul_pos hq_pos hp)).const_mul (C_hi ^ p)).congr
      (.of_forall fun e ↦ ?_)
    dsimp only [M_maj]
    rw [Real.mul_rpow (zero_le_one.trans hC_ge1) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _),
      ← Real.rpow_mul (zero_le_one.trans (hf1 e))]
  have hae_self : ∀ᵐ e ∂ν, ∀ φ ∈ barPhi t ((τ t).ζ e), δ₀ ≤ 1 + φ * (τ t).η e := by
    have hz0 : ∀ᵐ e ∂ν, (τ t).ζ e = 0 → ∀ φ ∈ barPhi t 0, δ₀ ≤ 1 + φ * (τ t).η e :=
      (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton 0))).mp hδ₀_zero
    let act := activeAtomsFinset ν (τ t).ζ hfin
    have hact_ae : ∀ z ∈ act, ∀ᵐ e ∂ν, (τ t).ζ e = z →
        ∀ φ ∈ barPhi t z, δ₀ ≤ 1 + φ * (τ t).η e := by
      intro z hz
      obtain ⟨_, hz_ne, hz_pos⟩ := mem_activeAtomsFinset.mp hz
      have hK := hδ₀_nz z hz_ne hz_pos
      rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz_ne hz_pos, ae_iff, smul_apply,
        smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)),
        ← ae_iff] at hK
      exact (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton z))).mp hK
    filter_upwards [hz0, (ae_ball_iff act.countable_toSet).mpr hact_ae,
      ae_mem_activeAtomsFinset_of_ne_zero ν hfin] with e he0 hez he_act φ hφ
    by_cases hze0 : (τ t).ζ e = 0
    · exact he0 hze0 φ (hze0 ▸ hφ)
    · exact hez _ (he_act hze0) rfl φ hφ
  have hae_1max : ∀ᵐ e ∂ν, ∀ z : ℝ, ∀ φ ∈ barPhi t z, 1 + φ * (τ t).η e ≤ f_maj e := by
    filter_upwards [hge_nu] with e he z φ hφ
    have hφ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀ ht'.2.2.2.2.2.1 hφ
    have hη_le : |(τ t).η e| ≤ 1 + max 0 (1 + (τ t).η e) := by
      rw [max_eq_right (by linarith : 0 ≤ 1 + (τ t).η e), abs_le]; constructor <;> linarith
    have hmul : φ * (τ t).η e ≤ c₀⁻¹ * (1 + max 0 (1 + (τ t).η e)) :=
      (le_abs_self _).trans ((abs_mul φ _).le.trans
        (mul_le_mul hφ_le hη_le (abs_nonneg _) (inv_nonneg.mpr hc₀.le)))
    dsimp [f_maj, f_t]; linarith [zero_le_one.trans (hf_c_ge1 e.1)]
  have hae_mc : ∀ᵐ e ∂ν, c_bar ≤ mfMeanJump 𝕋 νi τ π e.1 ∧ mfMeanJump 𝕋 νi τ π e.1 ≤ f_c e.1 := by
    have h_nuc := (hlow π hπ).2.and (hmaj π hπ)
    let B_c : Set Ec := toMeasurable νc {ec | ¬(c_bar ≤ mfMeanJump 𝕋 νi τ π ec ∧
      mfMeanJump 𝕋 νi τ π ec ≤ f_c ec)}
    have hnull : ν (B_c ×ˢ Set.univ) = 0 := by
      change (lam • νc.prod νi) (B_c ×ˢ Set.univ) = 0
      rw [smul_apply, Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp h_nuc),
        zero_mul, smul_zero]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun e he ↦
      by_contra fun hnot ↦ he ⟨subset_toMeasurable νc _ hnot, trivial⟩
  let Good (e : Ec × Ei) : Prop :=
    δ_p ≤ mfMeanJump 𝕋 νi τ π e.1 ∧ mfMeanJump 𝕋 νi τ π e.1 ≤ f_maj e ∧
    (∀ x ∈ barPhi t ((τ t).ζ e), δ_p ≤ 1 + x * (τ t).η e) ∧
    (∀ z ∈ insert 0 (Set.range (τ t).ζ), ∀ φ ∈ barPhi t z, 1 + φ * (τ t).η e ≤ f_maj e)
  let Bad : Set (Ec × Ei) := toMeasurable ν {e | ¬ Good e}
  have hGood_ae : ∀ᵐ e ∂ν, Good e := by
    filter_upwards [hae_mc, hae_self, hae_1max] with e ⟨hm1, hm2⟩ hs h1m
    refine ⟨((min_le_right _ _).trans (min_le_right _ _)).trans hm1,
      hm2.trans (le_add_of_nonneg_left (zero_le_one.trans (hf_t_ge1 e))),
      fun x hx ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans (hs x hx),
      fun z _ φ hφ ↦ h1m z φ hφ⟩
  have hBad0 : ν Bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hGood_ae)
  have hpt : ∀ e ∉ Bad,
      δ_p ≤ mfMeanJump 𝕋 νi τ π e.1 ∧ mfMeanJump 𝕋 νi τ π e.1 ≤ f_maj e ∧
      (∀ z ∈ insert 0 (Set.range (τ t).ζ), ∀ φ ∈ barPhi t z,
        (z = (τ t).ζ e → δ_p ≤ 1 + φ * (τ t).η e ∧ 1 + φ * (τ t).η e ≤ f_maj e) ∧
        c_lo * (f_maj e) ^ (-|1 - (τ t).α|) ≤ mfVerifyKernel 𝕋 νi τ π t z φ e ∧
        mfVerifyKernel 𝕋 νi τ π t z φ e ≤ M_maj e) ∧
      (∀ z ∈ insert 0 (Set.range (τ t).ζ),
        ContinuousOn (fun φ ↦ mfVerifyKernel 𝕋 νi τ π t z φ e) (barPhi t z)) := by
    intro e he
    obtain ⟨hb_ge, he_pmax, he_self, he_1max⟩ :=
      (by_contra fun h ↦ he (subset_toMeasurable ν _ h) : Good e)
    have hb_pos : 0 < mfMeanJump 𝕋 νi τ π e.1 := hδp_pos.trans_le hb_ge
    have hbd_all : ∀ z ∈ insert 0 (Set.range (τ t).ζ), ∀ φ ∈ barPhi t z,
        c_lo * (f_maj e) ^ (-q_lo) ≤ mfVerifyKernel 𝕋 νi τ π t z φ e ∧
          mfVerifyKernel 𝕋 νi τ π t z φ e ≤ M_maj e := by
      intro z hz φ hφ; by_cases hze : (τ t).ζ e = z
      · simp only [mfVerifyKernel_apply, hze, ↓reduceIte]
        have ha_lo := he_self φ (hze ▸ hφ); have ha_hi := he_1max z hz φ hφ
        have ha_pos := hδp_pos.trans_le ha_lo
        have hf_nn : 0 ≤ (f_maj e) ^ (-q_lo) := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
        have hfq_nn : 0 ≤ (f_maj e) ^ q_lo := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
        rcases lt_or_gt_of_ne (τ t).α_ne_one with hlt | hgt
        · have h1α : 0 < 1 - α := sub_pos.mpr hlt; have hq_eq : q_lo = 1 - α := abs_of_pos h1α
          have ha_r := Real.rpow_le_rpow hδp_pos.le ha_lo h1α.le
          have ha_u : (1 + φ * (τ t).η e) ^ (1 - α) ≤ (f_maj e) ^ q_lo := by
            rw [hq_eq]; exact Real.rpow_le_rpow ha_pos.le ha_hi h1α.le
          have hb_r : (f_maj e) ^ (-q_lo) ≤ (mfMeanJump 𝕋 νi τ π e.1) ^ (-θ * (1 - α)) :=
            (Real.rpow_le_rpow_of_exponent_le (hf1 e)
                (by rw [hq_eq]; nlinarith [(τ t).θ_le_one])).trans
              (Real.rpow_le_rpow_of_nonpos hb_pos he_pmax
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le))
          have hb_u := Real.rpow_le_rpow_of_nonpos hδp_pos hb_ge
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le)
          refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
              hf_nn).trans (mul_le_mul ha_r hb_r hf_nn (Real.rpow_nonneg ha_pos.le _)),
            (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le hfq_nn).trans ?_⟩
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hfq_nn
        · have h1α : 1 - α < 0 := sub_neg.mpr hgt; have hq_eq : q_lo = -(1 - α) := abs_of_neg h1α
          have ha_r : (f_maj e) ^ (-q_lo) ≤ (1 + φ * (τ t).η e) ^ (1 - α) := by
            rw [hq_eq, neg_neg]; exact Real.rpow_le_rpow_of_nonpos ha_pos ha_hi h1α.le
          have ha_u := Real.rpow_le_rpow_of_nonpos hδp_pos ha_lo h1α.le
          have hb_r := Real.rpow_le_rpow hδp_pos.le hb_ge
            (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le)
          have hb_u : (mfMeanJump 𝕋 νi τ π e.1) ^ (-θ * (1 - α)) ≤ (f_maj e) ^ q_lo :=
            (Real.rpow_le_rpow hb_pos.le he_pmax
              (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (τ t).θ_nonneg) h1α.le)).trans
              (Real.rpow_le_rpow_of_exponent_le (hf1 e)
                (by rw [hq_eq]; nlinarith [(τ t).θ_le_one]))
          refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
              hf_nn).trans ?_, (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le
              (Real.rpow_pos_of_pos hδp_pos _).le).trans (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) hfq_nn)⟩
          rw [mul_comm]; exact mul_le_mul ha_r hb_r (Real.rpow_pos_of_pos hδp_pos _).le
            (Real.rpow_nonneg ha_pos.le _)
      · simp only [mfVerifyKernel_apply, hze, ↓reduceIte]
        exact ⟨(mul_le_mul (min_le_left _ _) (Real.rpow_le_one_of_one_le_of_nonpos (hf1 e)
            (neg_nonpos.mpr hq_nn)) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _)
            zero_le_one).trans_eq (one_mul 1), hM_ge1 e⟩
    refine ⟨hb_ge, he_pmax, fun z hz φ hφ ↦ ⟨fun hze ↦ ⟨he_self φ (hze ▸ hφ), he_1max z hz φ hφ⟩,
      hbd_all z hz φ hφ⟩, fun z _ ↦ ?_⟩
    by_cases hze : (τ t).ζ e = z
    · simp only [mfVerifyKernel_apply, hze, ↓reduceIte]
      exact (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.mul
        continuousOn_const)) fun φ hφ ↦ Or.inl (hδp_pos.trans_le (he_self φ (hze ▸ hφ))).ne').mul
        continuousOn_const
    · simp only [mfVerifyKernel_apply, hze, ↓reduceIte]; exact continuousOn_const
  exact ⟨δ_p, c_lo, f_maj, M_maj, l, u, Bad, hδp_pos, hδp_le1, hc_pos, min_le_left _ _, hf_m, hf1,
    hf_int, hM_m, hM_ge1, hM_int, fun z _ ↦ hlu z, fun z _ ↦ hbar z, measurableSet_toMeasurable ν _,
    hBad0, hpt, fun z hz ↦ Filter.Eventually.mono (compl_mem_ae_iff.mpr hBad0) fun e he ↦
      hbar z ▸ ⟨fun φ hφ ↦ ((hpt e he).2.2.1 z ((Set.Finite.mem_toFinset _).mp hz) φ hφ).2,
        (hpt e he).2.2.2 z ((Set.Finite.mem_toFinset _).mp hz)⟩⟩

/-- Exact HJB-gap representation of `mfVerifyDrift0 (ψ 0) + ∫ (mfVerifyKernel - 1) ∂ν`. -/
theorem mfVerifyDrift0_add_integral_eq {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    {ψ : ℝ → ℝ} (hψ : ∀ z ∈ insert 0 (Set.range (τ t).ζ),
      ψ z ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let hfin := ((isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht).2.2.2.1
    mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) +
      ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν =
      (1 - (τ t).α) * ((mfHJBZeroTarget 𝕋 ν νi τ π t (ψ 0) -
          sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0)) +
        ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin,
          ν.real {e | (τ t).ζ e = z} * (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) -
            sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z))) := by
  dsimp only
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin := ht'.2.2.2.1
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  obtain ⟨δ_p, _, _, M_maj, _, _, Bad, hδp_pos, _, _, _, _, _, _, _, hM_ge1, hM_int, _, _, _,
    hBad0, hBad, _⟩ := mfVerifyKernel_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  have h1α : 1 - (τ t).α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  let g (e : Ec × Ei) : ℝ := relUtilityReal (τ t).α (τ t).θ (1 + ψ ((τ t).ζ e) * (τ t).η e)
    (mfMeanJump 𝕋 νi τ π e.1) - relUtilityReal (τ t).α (τ t).θ 1 1
  have hG_ae : ∀ᵐ e ∂ν,
      0 ≤ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e ∧
      mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e ≤ M_maj e ∧
      mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1 = (1 - (τ t).α) * g e := by
    filter_upwards [compl_mem_ae_iff.mpr hBad0] with e he
    obtain ⟨hb_ge, _, hz_all, _⟩ := hBad e he
    have hz_mem : (τ t).ζ e ∈ insert (0 : ℝ) (Set.range (τ t).ζ) := Or.inr ⟨e, rfl⟩
    obtain ⟨h_eq, _, hhi⟩ := hz_all _ hz_mem _ (hψ _ hz_mem)
    have ha_pos : 0 < 1 + ψ ((τ t).ζ e) * (τ t).η e := hδp_pos.trans_le (h_eq rfl).1
    have hb_pos : 0 < mfMeanJump 𝕋 νi τ π e.1 := hδp_pos.trans_le hb_ge
    have heq := mfVerifyKernel_sub_one_eq_relUtility (𝕋 := 𝕋) (νi := νi) (τ := τ) (π := π)
      (t := t) ha_pos hb_pos
    have h1 := one_sub_mul_relUtilityReal (τ t).α (τ t).θ (1 + ψ ((τ t).ζ e) * (τ t).η e)
      (mfMeanJump 𝕋 νi τ π e.1) (τ t).α_ne_one
    have h2 := one_sub_mul_relUtilityReal (τ t).α (τ t).θ 1 1 (τ t).α_ne_one
    have hp := Real.rpow_pos_of_pos (mul_pos ha_pos (Real.rpow_pos_of_pos hb_pos (-(τ t).θ)))
      (1 - (τ t).α)
    have hnn : 0 ≤ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e := by
      have h0 := heq; rw [mul_sub, h1, h2, Real.one_rpow, one_mul, Real.one_rpow] at h0; linarith
    exact ⟨hnn, hhi, heq⟩
  have hm_G : Measurable fun e ↦ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e :=
    measurable_jump_kernel_comp_thm (τ t).ζ_meas
      (fun e ↦ (Set.Finite.insert 0 hfin).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
      (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) ψ
  have hGsub_int : Integrable
      (fun e ↦ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ν :=
    (((hM_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)).add
      (integrable_const 1)).mono'
      (hm_G.sub measurable_const).stronglyMeasurable.aestronglyMeasurable
      (hG_ae.mono fun e ⟨_, hM, _⟩ ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
        exact ⟨by linarith [hM_ge1 e], by linarith⟩)
  have hg_int : Integrable g ν := by
    refine (hGsub_int.const_mul (1 - (τ t).α)⁻¹).congr' ?_ ?_
    · have hψζ := measurable_comp_of_finite_range (τ t).ζ_meas hfin ψ
      have hm_peer := (measurable_mfMeanJump 𝕋 νi τ hη hζ hπ_m).comp
        (measurable_fst : Measurable (Prod.fst : Ec × Ei → Ec))
      simp only [g, relUtilityReal_apply]
      exact (((((measurable_const.add (hψζ.mul (τ t).η_meas)).mul
        (hm_peer.pow_const _)).pow_const _).div_const _).sub
        measurable_const).stronglyMeasurable.aestronglyMeasurable
    · exact hG_ae.mono fun e ⟨_, _, heq⟩ ↦ by simp only [heq, inv_mul_cancel_left₀ h1α]
  have hint_eq : ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν =
      (1 - (τ t).α) * ∫ e, g e ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (hG_ae.mono fun e ⟨_, _, heq⟩ ↦ heq)
  have h0_eq : ∫ e in ((τ t).ζ ⁻¹' {0}), g e ∂ν = ∫ e in {e | (τ t).ζ e = 0},
      (relUtilityReal (τ t).α (τ t).θ (1 + ψ 0 * (τ t).η e) (mfMeanJump 𝕋 νi τ π e.1) -
        relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν :=
    setIntegral_congr_fun ((τ t).ζ_meas (measurableSet_singleton 0)) fun e (he : (τ t).ζ e = 0) ↦
      by simp [g, he]
  have hnz_eq : ∫ e in ((τ t).ζ ⁻¹' {0})ᶜ, g e ∂ν = ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin,
      ν.real {e | (τ t).ζ e = z} * mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) := by
    change ∫ e in {e | (τ t).ζ e ≠ 0}, g e ∂ν = _
    rw [setIntegral_zeta_ne_zero_eq_sum ν (τ t).η_meas (τ t).ζ_meas hfin hg_int]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨_, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    have hK_eq : signalKernel ν (τ t).η (τ t).ζ (τ t).η_meas (τ t).ζ_meas z =
        mfTypeKernel ν τ hη hζ (t, z) := by
      rw [signalKernel_eq_atom_of_pos ν (τ t).η (τ t).ζ (τ t).η_meas (τ t).ζ_meas hz0 hzpos,
        mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz0 hzpos]
    have hfib : mfTypeKernel ν τ hη hζ (t, z) {e | (τ t).ζ e = z}ᶜ = 0 := by
      have hu := mfTypeKernel_fiber_eq_one_of_pos ν τ hη hζ hz0 hzpos
      have hum : mfTypeKernel ν τ hη hζ (t, z) Set.univ = 1 := measure_univ
      rw [← Set.union_compl_self {e | (τ t).ζ e = z}, measure_union disjoint_compl_right
        (show MeasurableSet {e | (τ t).ζ e = z}ᶜ from
          ((τ t).ζ_meas (measurableSet_singleton z)).compl), hu] at hum
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (by simpa using hum.le))
    have hae_z : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), (τ t).ζ e = z := ae_iff.mpr hfib
    rw [hK_eq, mfHJBJumpTarget_apply, mfEnvHJBJumpTarget_apply]
    exact congrArg _ (integral_congr_ae (hae_z.mono fun e he ↦ by simp [g, he]))
  rw [hint_eq, ← integral_add_compl ((τ t).ζ_meas (measurableSet_singleton 0)) hg_int, h0_eq,
    hnz_eq, mfVerifyDrift0_apply, setIntegral_compl_zero_signalMeasure_eq_sum ν (τ t).ζ_meas hfin,
    mfHJBZeroTarget_apply, mfEnvHJBZeroTarget_apply]
  have hsum_eq : ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin,
      ν.real {e | (τ t).ζ e = z} * mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) -
      ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin, ν.real {e | (τ t).ζ e = z} *
        sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) =
      ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin, ν.real {e | (τ t).ζ e = z} *
        (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) -
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [← mul_add]; exact congrArg ((1 - (τ t).α) * ·) (by linarith [hsum_eq])

theorem mfHJB_drift_bounds {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let hfin := ((isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht).2.2.2.1
    let S := (Set.Finite.insert 0 hfin).toFinset
    ∃ K_drift ≥ 0, ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ barPhi t z) →
      ((τ t).α < 1 → mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) +
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν ≤ 0) ∧
      (1 < (τ t).α → mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) +
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν ∈
          Set.Icc 0 K_drift) := by
  classical
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin := ht'.2.2.2.1
  let S := (Set.Finite.insert 0 hfin).toFinset
  have hS_iff {z : ℝ} : z ∈ S ↔ z ∈ insert 0 (Set.range (τ t).ζ) := Set.Finite.mem_toFinset _
  obtain ⟨c_lo, hc_lo, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  have hmc_m : AEMeasurable (mfMeanJump 𝕋 νi τ π) νc :=
    (measurable_mfMeanJump 𝕋 νi τ hη hζ ((isSignalDrivenMFStrategy_iff _ π).mp hπ).1).aemeasurable
  have hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mfMeanJump 𝕋 νi τ π ec ∧ mfMeanJump 𝕋 νi τ π ec ≤ f_c ec :=
    (hlow π hπ).2.and (hmaj π hπ)
  have hbar (z : ℝ) : barPhi t z = Set.Icc (mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z)
      (mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z) :=
    mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
  have hlu (z : ℝ) : mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z ≤
      mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z :=
    mfBarPhi_Icc_of_nonempty ⟨0, zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf hc₀
      (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2⟩
  have hcont0 : ContinuousOn (mfHJBZeroTarget 𝕋 ν νi τ π t) (barPhi t 0) := by
    rw [mfHJBZeroTarget_def]
    exact continuousOn_mfEnvHJBZeroTarget_slice (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf
      hc_lo hf_m hf_ge1 hf_int (mfMeanCommonVol 𝕋 τ π) hmc_m hmc_bdd
  obtain ⟨φ0_min, hφ0_mem, hφ0_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hlu 0))
    (hbar 0 ▸ hcont0)
  let M0 : ℝ := sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) -
    mfHJBZeroTarget 𝕋 ν νi τ π t φ0_min
  have hbdd0 := bddAbove_mfHJBZeroTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  have hM0_nn : 0 ≤ M0 := sub_nonneg.mpr (le_csSup hbdd0 ⟨φ0_min, hbar 0 ▸ hφ0_mem, rfl⟩)
  let act := activeAtomsFinset ν (τ t).ζ hfin
  have hMz_ex : ∀ z : {z // z ∈ act}, ∃ Mz : ℝ, 0 ≤ Mz ∧ ∀ φ ∈ barPhi t z.1,
      sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z.1 '' barPhi t z.1) -
        mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z.1 φ ≤ Mz := by
    rintro ⟨z, hz⟩
    obtain ⟨_, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    have hcontz : ContinuousOn (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z) (barPhi t z) := by
      rw [mfHJBJumpTarget_def]
      exact continuousOn_mfEnvHJBJumpTarget_slice (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int hz0 hzpos hmc_m hmc_bdd
    obtain ⟨φz_min, hφz_mem, hφz_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hlu z))
      (hbar z ▸ hcontz)
    have hbddz := bddAbove_mfHJBJumpTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hz0 hzpos hπ
    refine ⟨sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) -
        mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z φz_min,
      sub_nonneg.mpr (le_csSup hbddz ⟨φz_min, hbar z ▸ hφz_mem, rfl⟩),
      fun φ hφ ↦ sub_le_sub_left (hφz_min (hbar z ▸ hφ)) _⟩
  choose Mz hMz_nn hMz_le using hMz_ex
  let K_drift : ℝ := |(1 - (τ t).α)| * (M0 + ∑ z : {z // z ∈ act},
    ν.real {e | (τ t).ζ e = z.1} * Mz z)
  have hK_nn : 0 ≤ K_drift := mul_nonneg (abs_nonneg _)
    (add_nonneg hM0_nn (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hMz_nn z)))
  refine ⟨K_drift, hK_nn, fun ψ hψ ↦ ?_⟩
  have hψ' : ∀ z ∈ insert 0 (Set.range (τ t).ζ), ψ z ∈ barPhi t z :=
    fun z hz ↦ hψ z (hS_iff.mpr hz)
  have heq := mfVerifyDrift0_add_integral_eq hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ hψ'
  have hgap0 : 0 ≤ sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) -
      mfHJBZeroTarget 𝕋 ν νi τ π t (ψ 0) :=
    sub_nonneg.mpr (le_csSup hbdd0 ⟨ψ 0, hψ' 0 (Set.mem_insert 0 _), rfl⟩)
  have hgapz : ∀ z ∈ act, 0 ≤ sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) -
      mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) := by
    intro z hz
    obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    exact sub_nonneg.mpr (le_csSup
      (bddAbove_mfHJBJumpTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hz0 hzpos hπ)
      ⟨ψ z, hψ' z (Set.mem_insert_of_mem _ hz_rg), rfl⟩)
  have hsum_nn : 0 ≤ ∑ z ∈ act, ν.real {e | (τ t).ζ e = z} *
      (sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) -
        mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z)) :=
    Finset.sum_nonneg fun z hz ↦ mul_nonneg ENNReal.toReal_nonneg (hgapz z hz)
  have hgap_tot_nn := add_nonneg hgap0 hsum_nn
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
  · rw [heq]; refine mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα).le ?_
    have hs_le : ∑ z ∈ act, ν.real {e | (τ t).ζ e = z} *
        (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z) -
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)) ≤ 0 :=
      Finset.sum_nonpos fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (by linarith [hgapz z hz])
    linarith
  · have heq' : mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) +
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν =
        ((τ t).α - 1) * ((sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) -
            mfHJBZeroTarget 𝕋 ν νi τ π t (ψ 0)) +
          ∑ z ∈ act, ν.real {e | (τ t).ζ e = z} *
            (sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) -
              mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ z))) := by
      rw [heq, ← neg_neg (1 - (τ t).α), neg_mul, ← mul_neg]; congr 1
      · ring
      · rw [neg_add, ← Finset.sum_neg_distrib]; congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq']; refine ⟨mul_nonneg (sub_pos.mpr hα).le hgap_tot_nn, ?_⟩
    dsimp only [K_drift]; rw [abs_of_neg (sub_neg.mpr hα), neg_sub]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sub_pos.mpr hα).le
    · exact sub_le_sub_left (hφ0_min (hbar 0 ▸ hψ' 0 (Set.mem_insert 0 _))) _
    · rw [← Finset.sum_attach act]
      exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        (hMz_le z _ (hψ' z.1 (Set.mem_insert_of_mem _ (mem_activeAtomsFinset.mp z.2).1)))
        ENNReal.toReal_nonneg

end MFVerifyBounds

end Papers.arxiv_2503_16039

end
