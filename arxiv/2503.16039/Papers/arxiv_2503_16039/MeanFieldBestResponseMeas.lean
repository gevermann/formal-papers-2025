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

public import Papers.arxiv_2503_16039.MeanFieldVerification
public import Papers.arxiv_2503_16039.MeanFieldWealthIdentity

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Representative Mean-Field Best Response

Section 3.2 (`Theorem 3.10`, `main.tex` L1021–1035) of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* Joint `(T × ℝ)`-measurability and signal-driven admissibility (`IsSignalDrivenMFStrategy`) of the
  good-type mean-field best-response operator `mfGoodEnvBestResponse` / `mfGoodBestResponse`
  (and `mfBestResponse` itself whenever every `t : T` satisfies `IsGoodMFType`).
* Slicing identity `mfWealth_ae_eq_multiAgentWealth` relating `mfWealth` on `T × Ω` to typewise
  `multiAgentWealth` on `Ω` for any predictable representative strategy `φ_hat ∈ \bar{\mathcal{A}}`.
* Representative optimality theorem `mfBestResponse_isOptimal` (`Theorem 3.10`, requiring
  `L¹(𝕋)` initial-utility integrability in the
  infinite-support regime, automatic when `HasFiniteMeasureSupport 𝕋`, and specialized
  unconditionally to `HasFiniteMeasureSupport 𝕋` in
  `mfBestResponse_isOptimal_of_hasFiniteMeasureSupport`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Joint `(T × ℝ)`-Measurability of the Mean-Field Best-Response Operator -/

section BestResponseMeasurability

private lemma isMaxOn_le_iff_of_strictConcaveOn_Icc {l u x_star : ℝ} {f : ℝ → ℝ}
    (hsc : StrictConcaveOn ℝ (Set.Icc l u) f) (hx_mem : x_star ∈ Set.Icc l u)
    (hmax : IsMaxOn f (Set.Icc l u) x_star) (c : ℝ) :
    x_star ≤ c ↔ l ≤ c ∧ (u ≤ c ∨ ∀ k : ℕ, f (min u (c + ((k : ℝ) + 1)⁻¹)) ≤ f c) := by
  refine ⟨fun hxc ↦ ⟨hx_mem.1.trans hxc, ?_⟩, fun ⟨hlc, hor⟩ ↦ ?_⟩
  · by_cases huc : u ≤ c
    · exact Or.inl huc
    · push Not at huc; refine Or.inr fun k ↦ ?_
      let y : ℝ := min u (c + ((k : ℝ) + 1)⁻¹)
      have hk_pos : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hcy : c < y := lt_min huc (lt_add_of_pos_right c hk_pos)
      have hy_mem : y ∈ Set.Icc l u := ⟨(hx_mem.1.trans hxc).trans hcy.le, min_le_left _ _⟩
      have hxy : 0 < y - x_star := sub_pos.mpr (hxc.trans_lt hcy)
      let a : ℝ := (y - c) / (y - x_star)
      let b : ℝ := (c - x_star) / (y - x_star)
      have ha : 0 ≤ a := div_nonneg (sub_pos.mpr hcy).le hxy.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxc) hxy.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hxy.ne']; ring
      have hcomb : a • x_star + b • y = c := by
        simp only [smul_eq_mul, a, b]; field_simp [hxy.ne']; ring
      have hconc := hsc.concaveOn.2 hx_mem hy_mem ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
      have hfy_le : f y ≤ f x_star := hmax hy_mem
      have h1 : f y = a * f y + b * f y := by rw [← add_mul, hab, one_mul]
      have h2 : a * f y ≤ a * f x_star := mul_le_mul_of_nonneg_left hfy_le ha
      dsimp only [y] at h1 h2 hconc ⊢
      linarith
  · rcases hor with huc | h_all
    · exact hx_mem.2.trans huc
    · by_contra hlt; push Not at hlt
      have hc_mem : c ∈ Set.Icc l u := ⟨hlc, hlt.le.trans hx_mem.2⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (x_star - c)⁻¹
      have hcx_pos : 0 < x_star - c := sub_pos.mpr hlt
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have hinv_lt : ((k : ℝ) + 1)⁻¹ < x_star - c :=
        (inv_lt_comm₀ hk_pos hcx_pos).mpr (hk.trans (lt_add_one (k : ℝ)))
      let y : ℝ := c + ((k : ℝ) + 1)⁻¹
      have hcy : c < y := lt_add_of_pos_right c (inv_pos.mpr hk_pos)
      have hyx : y < x_star := by dsimp only [y]; linarith
      have hy_eq : min u y = y := min_eq_right (hyx.le.trans hx_mem.2)
      have hfy_le_fc : f y ≤ f c := by simpa only [y, hy_eq] using h_all k
      let a : ℝ := (x_star - y) / (x_star - c)
      let b : ℝ := (y - c) / (x_star - c)
      have ha : 0 < a := div_pos (sub_pos.mpr hyx) hcx_pos
      have hb : 0 < b := div_pos (sub_pos.mpr hcy) hcx_pos
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hcx_pos.ne']; ring
      have hcomb : a • c + b • x_star = y := by
        simp only [smul_eq_mul, a, b]; field_simp [hcx_pos.ne']; ring
      have hstrict := hsc.2 hc_mem hx_mem hlt.ne ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hstrict
      have hfc_le : f c ≤ f x_star := hmax hc_mem
      have h1 : f c = a * f c + b * f c := by rw [← add_mul, hab, one_mul]
      have h2 : b * f c ≤ b * f x_star := mul_le_mul_of_nonneg_left hfc_le hb.le
      linarith

private lemma measurable_ite_isMaxOn_Icc {α : Type*} [MeasurableSpace α] {A : Set α}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {l u d x_star : α → ℝ}
    (hl : Measurable l) (hu : Measurable u) (hd : Measurable d)
    {F : α → ℝ → ℝ} (hF : ∀ g : α → ℝ, Measurable g → Measurable fun a ↦ F a (g a))
    (hsc : ∀ a ∈ A, StrictConcaveOn ℝ (Set.Icc (l a) (u a)) (F a))
    (hx_mem : ∀ a ∈ A, x_star a ∈ Set.Icc (l a) (u a))
    (hmax : ∀ a ∈ A, IsMaxOn (F a) (Set.Icc (l a) (u a)) (x_star a)) :
    Measurable (fun a ↦ if a ∈ A then x_star a else d a) := by
  refine measurable_of_Iic fun c ↦ ?_
  let c_cl (a : α) : ℝ := min (u a) (max (l a) c)
  let y_cl (k : ℕ) (a : α) : ℝ := min (u a) (max (l a) (c + ((k : ℝ) + 1)⁻¹))
  have hc_m : Measurable c_cl := hu.min (hl.max measurable_const)
  have hy_m (k : ℕ) : Measurable (y_cl k) := hu.min (hl.max measurable_const)
  let S_A : Set α := A ∩ ({a | l a ≤ c} ∩
    ({a | u a ≤ c} ∪ ⋂ k : ℕ, {a | F a (y_cl k a) ≤ F a (c_cl a)}))
  have hSA_m : MeasurableSet S_A := hA.inter ((measurableSet_le hl measurable_const).inter
    ((measurableSet_le hu measurable_const).union
      (MeasurableSet.iInter fun k ↦ measurableSet_le (hF _ (hy_m k)) (hF _ hc_m))))
  have heq : (fun a ↦ if a ∈ A then x_star a else d a) ⁻¹' Set.Iic c =
      S_A ∪ (Aᶜ ∩ {a | d a ≤ c}) := by
    ext a; by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte, Set.mem_preimage, Set.mem_Iic, Set.mem_union,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false, S_A, Set.mem_inter_iff,
        true_and, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [isMaxOn_le_iff_of_strictConcaveOn_Icc (hsc a ha) (hx_mem a ha) (hmax a ha) c]
      by_cases huc : u a ≤ c
      · simp [huc]
      · simp only [huc, false_or]
        refine and_congr_right fun hlc ↦ forall_congr' fun k ↦ ?_
        have h1 : y_cl k a = min (u a) (c + ((k : ℝ) + 1)⁻¹) := by
          dsimp only [y_cl]; rw [max_eq_right (hlc.trans (le_add_of_nonneg_right (by positivity)))]
        have h2 : c_cl a = c := by
          dsimp only [c_cl]; rw [max_eq_right hlc, min_eq_right (not_le.mp huc).le]
        rw [h1, h2]
    · simp [ha, S_A]
  rw [heq]; exact hSA_m.union (hA.compl.inter (measurableSet_le hd measurable_const))

private lemma measurable_nu_zeta_fiber {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] {τ : T → InvestorType E}
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) :
    Measurable (fun p : T × ℝ ↦ ν {e : E | (τ p.1).ζ e = p.2}) := by
  have hset : MeasurableSet {q : (T × ℝ) × E | (τ q.1.1).ζ q.2 = q.1.2} :=
    measurableSet_eq_fun (hζ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  have heq : (fun p : T × ℝ ↦ ν {e : E | (τ p.1).ζ e = p.2}) =
      fun p : T × ℝ ↦ ∫⁻ e : E,
        ({q : (T × ℝ) × E | (τ q.1.1).ζ q.2 = q.1.2}.indicator (fun _ ↦ 1)) (p, e) ∂ν := by
    ext p
    have hm : MeasurableSet {e : E | (τ p.1).ζ e = p.2} :=
      hset.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator_one hm]; rfl
  rw [heq]; exact (measurable_const.indicator hset).lintegral_prod_right'

private lemma mfEnvBestResponse_congr_ae {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) {mc₁ mc₂ : Ec → ℝ}
    (hmc : mc₁ =ᵐ[νc] mc₂) (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) :
    mfEnvBestResponse (lam • νc.prod νi) τ hη hζ m0 mc₁ barPhi f_off =
      mfEnvBestResponse (lam • νc.prod νi) τ hη hζ m0 mc₂ barPhi f_off := by
  classical
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let B_c : Set Ec := toMeasurable νc {ec | mc₁ ec ≠ mc₂ ec}
  have hnull : ν (B_c ×ˢ Set.univ) = 0 := by
    change (lam • νc.prod νi) (B_c ×ˢ Set.univ) = 0
    rw [smul_apply, Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp hmc),
      zero_mul, smul_zero]
  have hae_nu : ∀ᵐ e ∂ν, mc₁ e.1 = mc₂ e.1 :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun e he ↦
      by_contra fun hne ↦ he ⟨subset_toMeasurable νc _ hne, trivial⟩
  have h0_eq (t : T) : mfEnvHJBZeroTarget ν τ m0 mc₁ t = mfEnvHJBZeroTarget ν τ m0 mc₂ t := by
    ext φ; simp only [mfEnvHJBZeroTarget_apply]; congr 1
    exact setIntegral_congr_ae ((τ t).ζ_meas (measurableSet_singleton 0))
      (hae_nu.mono fun e he _ ↦ by rw [he])
  have hnz_eq (t : T) (z : ℝ) :
      mfEnvBestResponseNonzero ν τ hη hζ mc₁ barPhi t z =
        mfEnvBestResponseNonzero ν τ hη hζ mc₂ barPhi t z := by
    simp only [mfEnvBestResponseNonzero_def]
    split_ifs with hact
    · have hK_null : mfTypeKernel ν τ hη hζ (t, z) (B_c ×ˢ Set.univ) = 0 := by
        rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hact.1 hact.2, smul_apply,
          Measure.restrict_apply ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ),
          measure_mono_null Set.inter_subset_left hnull, smul_zero]
      have hae_K : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), mc₁ e.1 = mc₂ e.1 :=
        Filter.Eventually.mono (compl_mem_ae_iff.mpr hK_null) fun e he ↦
          by_contra fun hne ↦ he ⟨subset_toMeasurable νc _ hne, trivial⟩
      have hJ_eq : mfEnvHJBJumpTarget ν τ hη hζ mc₁ t z =
          mfEnvHJBJumpTarget ν τ hη hζ mc₂ t z := by
        ext φ; simp only [mfEnvHJBJumpTarget_apply]
        exact integral_congr_ae (hae_K.mono fun e he ↦ by dsimp only; rw [he])
      rw [hJ_eq]
    · rfl
  ext t z; simp only [mfEnvBestResponse_apply]
  split_ifs with hz0 _
  · rw [mfEnvBestResponseZero_def, mfEnvBestResponseZero_def,
      show lam • νc.prod νi = ν from rfl, h0_eq t]
  · exact hnz_eq t z
  · rfl

/-- Good-type environment-parameterized mean-field best-response operator: coincides with
`mfEnvBestResponse` on `goodT` and falls back to `f_off` on `goodTᶜ`. -/
def mfGoodEnvBestResponse {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (goodT : Set T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) (t : T) (z : ℝ) : ℝ := by
  classical
  exact if t ∈ goodT then mfEnvBestResponse ν τ hη hζ m0 mc barPhi f_off t z else f_off t z

@[simp]
theorem mfGoodEnvBestResponse_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (goodT : Set T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfGoodEnvBestResponse goodT ν τ hη hζ m0 mc barPhi f_off t z = by
      classical
      exact if t ∈ goodT then mfEnvBestResponse ν τ hη hζ m0 mc barPhi f_off t z
      else f_off t z := by rfl

theorem mfGoodEnvBestResponse_of_mem {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {goodT : Set T} {t : T} (ht : t ∈ goodT) (ν : Measure (Ec × Ei))
    [IsFiniteMeasure ν] (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) :
    mfGoodEnvBestResponse goodT ν τ hη hζ m0 mc barPhi f_off t =
      mfEnvBestResponse ν τ hη hζ m0 mc barPhi f_off t := by
  classical ext z; simp [ht]

/-- Good-type `π`-specialized mean-field best-response operator `\phi^\star_\pi` (`Theorem 3.10`,
`main.tex` L1022). -/
def mfGoodBestResponse {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (goodT : Set T) (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) (z : ℝ) : ℝ :=
  mfGoodEnvBestResponse goodT ν τ hη hζ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π)
    barPhi f_off t z

@[simp]
theorem mfGoodBestResponse_apply {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (goodT : Set T) (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfGoodBestResponse goodT 𝕋 ν νi τ hη hζ barPhi f_off π t z =
      mfGoodEnvBestResponse goodT ν τ hη hζ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π)
        barPhi f_off t z := by rfl

theorem mfGoodBestResponse_univ_eq {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) :
    mfGoodBestResponse Set.univ 𝕋 ν νi τ hη hζ barPhi f_off π =
      mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π := by
  classical ext t z; simp

/-- Joint `(T × ℝ)`-measurability and signal-driven admissibility (`IsSignalDrivenMFStrategy`)
of `mfGoodEnvBestResponse` using `mfBarPhiLeft` as off-range/bad-type selector. -/
theorem isSignalDrivenMFStrategy_mfGoodEnvBestResponse {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    (hτ : IsMeasurableTypeParam τ) {goodT : Set T} (hgood_m : MeasurableSet goodT)
    {M c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgood : ∀ t ∈ goodT,
      IsGoodMFType (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ M c₀ t)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (hne_all : ∀ t z,
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ
        aFin bFin aInf bInf t z).Nonempty)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin aInf
    IsSignalDrivenMFStrategy barPhi
      (mfGoodEnvBestResponse goodT ν τ hτ.measurable_η hτ.measurable_ζ m0 mc barPhi f_off) := by
  classical
  dsimp only
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let l := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  let u := mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf
  have hl_m : Measurable (Function.uncurry l) :=
    measurable_uncurry_mfBarPhiLeft 𝕋 ν τ hη hζ haFin_m aInf
  have hu_m : Measurable (Function.uncurry u) :=
    measurable_uncurry_mfBarPhiRight 𝕋 ν τ hη hζ hbFin_m bInf
  have hbar (t : T) (z : ℝ) : barPhi t z = Set.Icc (l t z) (u t z) :=
    mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
  have hbar' (t : T) (z : ℝ) :
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf t z =
        Set.Icc (l t z) (u t z) := hbar t z
  have hlu (t : T) (z : ℝ) : l t z ≤ u t z := mfBarPhi_Icc_of_nonempty (hne_all t z)
  let mc' : Ec → ℝ := hmc_m.mk mc
  have hmc'_m : Measurable mc' := hmc_m.measurable_mk
  have hmc_eq : mc =ᵐ[νc] mc' := hmc_m.ae_eq_mk
  have hmc'_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc' ec ∧ mc' ec ≤ f_c ec :=
    (hmc_bdd.and hmc_eq).mono fun _ ⟨hb, he⟩ ↦ he ▸ hb
  have hcongr : mfGoodEnvBestResponse goodT ν τ hη hζ m0 mc barPhi l =
      mfGoodEnvBestResponse goodT ν τ hη hζ m0 mc' barPhi l := by
    ext t z; simp only [mfGoodEnvBestResponse_apply]
    rw [mfEnvBestResponse_congr_ae τ hη hζ m0 hmc_eq barPhi l]
  refine (isSignalDrivenMFStrategy_iff _ _).mpr ⟨?_, ?_⟩
  · rw [hcongr]
    -- Zero-signal branch on `T`
    have hF0_m (g : T → ℝ) (hg : Measurable g) :
        Measurable fun t ↦ mfEnvHJBZeroTarget ν τ m0 mc' t (g t) := by
      have hint_m : Measurable fun t ↦ ∫ e in {e | (τ t).ζ e = 0},
          (relUtilityReal (τ t).α (τ t).θ (1 + g t * (τ t).η e) (mc' e.1) -
            relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν := by
        let G0 : T × (Ec × Ei) → ℝ :=
          {q : T × (Ec × Ei) | (τ q.1).ζ q.2 = 0}.indicator fun q ↦
            relUtilityReal (τ q.1).α (τ q.1).θ (1 + g q.1 * (τ q.1).η q.2) (mc' q.2.1) -
              relUtilityReal (τ q.1).α (τ q.1).θ 1 1
        have hG0_m : Measurable G0 := by
          refine Measurable.indicator ?_ (hζ (measurableSet_singleton 0))
          simp only [relUtilityReal_apply]
          have h1 : Measurable fun q : T × (Ec × Ei) ↦
              ((1 + g q.1 * (τ q.1).η q.2) * (mc' q.2.1) ^ (-(τ q.1).θ)) ^ (1 - (τ q.1).α) /
                (1 - (τ q.1).α) :=
            ((((measurable_const.add ((hg.comp measurable_fst).mul hη)).mul
              ((hmc'_m.comp (measurable_fst.comp measurable_snd)).pow
                (hτ.measurable_θ.neg.comp measurable_fst))).pow
                ((measurable_const.sub hτ.measurable_α).comp measurable_fst)).div
                ((measurable_const.sub hτ.measurable_α).comp measurable_fst))
          have h2 : Measurable fun q : T × (Ec × Ei) ↦
              ((1 : ℝ) * (1 : ℝ) ^ (-(τ q.1).θ)) ^ (1 - (τ q.1).α) / (1 - (τ q.1).α) :=
            ((((measurable_const.mul (measurable_const.pow
              (hτ.measurable_θ.neg.comp measurable_fst))).pow
              ((measurable_const.sub hτ.measurable_α).comp measurable_fst)).div
              ((measurable_const.sub hτ.measurable_α).comp measurable_fst)))
          exact h1.sub h2
        have heq : (fun t ↦ ∫ e in {e | (τ t).ζ e = 0},
            (relUtilityReal (τ t).α (τ t).θ (1 + g t * (τ t).η e) (mc' e.1) -
              relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν) = fun t ↦ ∫ e, G0 (t, e) ∂ν := by
          ext t
          change ∫ e in (τ t).ζ ⁻¹' {0}, _ ∂ν = _
          rw [← integral_indicator ((τ t).ζ_meas (measurableSet_singleton 0))]
          exact integral_congr_ae (.of_forall fun e ↦ by
            by_cases h0 : (τ t).ζ e = 0 <;> simp [G0, h0])
        rw [heq]; exact hG0_m.stronglyMeasurable.integral_prod_right'.measurable
      have heq0 : (fun t ↦ mfEnvHJBZeroTarget ν τ m0 mc' t (g t)) = fun t ↦
          (((τ t).κ - (τ t).r) * g t -
            (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * (g t) ^ 2 -
            (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * g t * m0) +
          ∫ e in {e | (τ t).ζ e = 0},
            (relUtilityReal (τ t).α (τ t).θ (1 + g t * (τ t).η e) (mc' e.1) -
              relUtilityReal (τ t).α (τ t).θ 1 1) ∂ν := by
        ext t; rw [mfEnvHJBZeroTarget_apply]
      rw [heq0]
      exact (((((hτ.measurable_κ.sub hτ.measurable_r).mul hg).sub
        (((measurable_const.mul hτ.measurable_α).mul
          ((hτ.measurable_σ.pow_const 2).add (hτ.measurable_σ₀.pow_const 2))).mul
          (hg.pow_const 2))).sub
        ((((hτ.measurable_θ.mul (measurable_const.sub hτ.measurable_α)).mul
          hτ.measurable_σ₀).mul hg).mul measurable_const)).add hint_m)
    have hm_zero : Measurable fun t ↦
        if t ∈ goodT then mfEnvBestResponseZero ν τ m0 mc' barPhi t else l t 0 :=
      measurable_ite_isMaxOn_Icc hgood_m (hl_m.comp (measurable_id.prodMk measurable_const))
        (hu_m.comp (measurable_id.prodMk measurable_const))
        (hl_m.comp (measurable_id.prodMk measurable_const)) hF0_m
        (fun t ht ↦ hbar' t 0 ▸ strictConcaveOn_mfEnvHJBZeroTarget (𝕋 := 𝕋) hc₀ (hgood t ht)
          haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int m0 hmc'_m.aemeasurable hmc'_bdd)
        (fun t ht ↦ hbar' t 0 ▸ mfEnvBestResponseZero_mem (𝕋 := 𝕋) hc₀ (hgood t ht)
          haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int m0 hmc'_m.aemeasurable hmc'_bdd)
        (fun t ht ↦ hbar' t 0 ▸ isMaxOn_mfEnvBestResponseZero (𝕋 := 𝕋) hc₀ (hgood t ht)
          haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int m0 hmc'_m.aemeasurable hmc'_bdd)
    -- Nonzero-signal branch on `T × ℝ`
    let A_nz : Set (T × ℝ) :=
      {p : T × ℝ | p.1 ∈ goodT ∧ p.2 ≠ 0 ∧ 0 < ν {e | (τ p.1).ζ e = p.2}}
    have hAnz_m : MeasurableSet A_nz :=
      (hgood_m.preimage measurable_fst).inter
        ((measurable_snd (measurableSet_singleton 0).compl).inter
          (measurableSet_lt measurable_const (measurable_nu_zeta_fiber ν hζ)))
    have hFnz_m (g : T × ℝ → ℝ) (hg : Measurable g) :
        Measurable fun p : T × ℝ ↦ mfEnvHJBJumpTarget ν τ hη hζ mc' p.1 p.2 (g p) := by
      let Gz (p : T × ℝ) (e : Ec × Ei) : ℝ :=
        relUtilityReal (τ p.1).α (τ p.1).θ (1 + g p * (τ p.1).η e) (mc' e.1) -
          relUtilityReal (τ p.1).α (τ p.1).θ 1 1
      have hGz_m : Measurable (Function.uncurry Gz) := by
        change Measurable fun q : (T × ℝ) × (Ec × Ei) ↦ Gz q.1 q.2
        simp only [Gz, relUtilityReal_apply]
        have hα1 : Measurable fun q : (T × ℝ) × (Ec × Ei) ↦ 1 - (τ q.1.1).α :=
          (measurable_const.sub hτ.measurable_α).comp (measurable_fst.comp measurable_fst)
        have hθ1 : Measurable fun q : (T × ℝ) × (Ec × Ei) ↦ -(τ q.1.1).θ :=
          (hτ.measurable_θ.neg).comp (measurable_fst.comp measurable_fst)
        have hη1 : Measurable fun q : (T × ℝ) × (Ec × Ei) ↦ (τ q.1.1).η q.2 :=
          hη.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        have h1 : Measurable fun q : (T × ℝ) × (Ec × Ei) ↦
            ((1 + g q.1 * (τ q.1.1).η q.2) * (mc' q.2.1) ^ (-(τ q.1.1).θ)) ^
              (1 - (τ q.1.1).α) / (1 - (τ q.1.1).α) :=
          ((((measurable_const.add ((hg.comp measurable_fst).mul hη1)).mul
            ((hmc'_m.comp (measurable_fst.comp measurable_snd)).pow hθ1)).pow hα1).div hα1)
        have h2 : Measurable fun q : (T × ℝ) × (Ec × Ei) ↦
            ((1 : ℝ) * (1 : ℝ) ^ (-(τ q.1.1).θ)) ^ (1 - (τ q.1.1).α) / (1 - (τ q.1.1).α) :=
          (((measurable_const.mul (measurable_const.pow hθ1)).pow hα1).div hα1)
        exact h1.sub h2
      have heq : (fun p : T × ℝ ↦ mfEnvHJBJumpTarget ν τ hη hζ mc' p.1 p.2 (g p)) =
          fun p : T × ℝ ↦ ∫ e, Gz p e ∂(mfTypeKernel ν τ hη hζ p) := by
        ext ⟨t, z⟩; rw [mfEnvHJBJumpTarget_apply]
      rw [heq]; exact (hGz_m.stronglyMeasurable.integral_kernel_prod_right
        (κ := mfTypeKernel ν τ hη hζ)).measurable
    have hm_nz : Measurable fun p : T × ℝ ↦
        if p ∈ A_nz then mfEnvBestResponseNonzero ν τ hη hζ mc' barPhi p.1 p.2
        else Function.uncurry l p :=
      measurable_ite_isMaxOn_Icc hAnz_m hl_m hu_m hl_m hFnz_m
        (fun p hp ↦ hbar' p.1 p.2 ▸ strictConcaveOn_mfEnvHJBJumpTarget (𝕋 := 𝕋) hc₀
          (hgood p.1 hp.1) haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int hp.2.1 hp.2.2
          hmc'_m.aemeasurable hmc'_bdd)
        (fun p hp ↦ hbar' p.1 p.2 ▸ mfEnvBestResponseNonzero_mem (𝕋 := 𝕋) hc₀ (hgood p.1 hp.1)
          haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int p.2 hmc'_m.aemeasurable hmc'_bdd)
        (fun p hp ↦ hbar' p.1 p.2 ▸ isMaxOn_mfEnvBestResponseNonzero (𝕋 := 𝕋) hc₀
          (hgood p.1 hp.1) haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int hp.2.1 hp.2.2
          hmc'_m.aemeasurable hmc'_bdd)
    have huncurry_eq : Function.uncurry
        (mfGoodEnvBestResponse goodT ν τ hη hζ m0 mc' barPhi l) = fun p : T × ℝ ↦
        if p.2 = 0 then
          (if p.1 ∈ goodT then mfEnvBestResponseZero ν τ m0 mc' barPhi p.1 else l p.1 0)
        else
          (if p ∈ A_nz then mfEnvBestResponseNonzero ν τ hη hζ mc' barPhi p.1 p.2
           else Function.uncurry l p) := by
      ext ⟨t, z⟩
      simp only [Function.uncurry_apply_pair, mfGoodEnvBestResponse_apply, mfEnvBestResponse_apply]
      by_cases hz0 : z = 0
      · subst hz0; by_cases ht : t ∈ goodT <;> simp [ht]
      · simp only [hz0, ↓reduceIte]
        by_cases ht : t ∈ goodT
        · by_cases hpos : 0 < ν {e | (τ t).ζ e = z}
          · have hrg : z ∈ Set.range (τ t).ζ := by
              by_contra hnot
              have hempty : {e | (τ t).ζ e = z} = ∅ :=
                Set.eq_empty_of_forall_notMem fun e he ↦ hnot ⟨e, he⟩
              rw [hempty, measure_empty] at hpos; exact lt_irrefl _ hpos
            have hmem : (t, z) ∈ A_nz := ⟨ht, hz0, hpos⟩
            simp [ht, hrg, hmem]
          · have hnmem : (t, z) ∉ A_nz := fun h ↦ hpos h.2.2
            simp only [ht, hnmem, ↓reduceIte]
            split_ifs with hrg
            · rw [mfEnvBestResponseNonzero_def,
                ite_eq_right_iff.mpr fun h ↦ absurd h.2 hpos, hbar t z, csInf_Icc (hlu t z)]
            · rfl
        · have hnmem : (t, z) ∉ A_nz := fun h ↦ ht h.1
          simp [ht, hnmem]
    rw [huncurry_eq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      (hm_zero.comp measurable_fst) hm_nz
  · intro t z
    simp only [mfGoodEnvBestResponse_apply]
    by_cases ht : t ∈ goodT
    · simp only [ht, ↓reduceIte, mfEnvBestResponse_apply]
      split_ifs with hz0 _
      · exact hz0 ▸ mfEnvBestResponseZero_mem (𝕋 := 𝕋) hc₀ (hgood t ht) haFin hbFin haInf hbInf
          hc_lo hf_m hf_ge1 hf_int m0 hmc_m hmc_bdd
      · exact mfEnvBestResponseNonzero_mem (𝕋 := 𝕋) hc₀ (hgood t ht) haFin hbFin haInf hbInf
          hc_lo hf_m hf_ge1 hf_int z hmc_m hmc_bdd
      · rw [hbar' t z]; exact ⟨le_rfl, hlu t z⟩
    · simp only [ht, ↓reduceIte]; rw [hbar' t z]; exact ⟨le_rfl, hlu t z⟩

/-- Signal-driven admissibility (`IsSignalDrivenMFStrategy`) of `mfGoodBestResponse` for any
`π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}`. -/
theorem isSignalDrivenMFStrategy_mfGoodBestResponse {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {goodT : Set T} (hgood_m : MeasurableSet goodT) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgood : ∀ t ∈ goodT,
      IsGoodMFType (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ M c₀ t)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin aInf
    IsSignalDrivenMFStrategy barPhi
      (mfGoodBestResponse goodT 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ barPhi f_off π) := by
  dsimp only
  obtain ⟨c_lo, hc_lo, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  have hπ' := (isSignalDrivenMFStrategy_iff _ π).mp hπ
  have hmc_m : AEMeasurable (mfMeanJump 𝕋 νi τ π) νc :=
    (measurable_mfMeanJump 𝕋 νi τ hτ.measurable_η hτ.measurable_ζ hπ'.1).aemeasurable
  exact isSignalDrivenMFStrategy_mfGoodEnvBestResponse hτ hgood_m hc₀ hgood haFin_m hbFin_m
    haFin hbFin haInf hbInf (fun t z ↦ ⟨π t z, hπ'.2 t z⟩) hc_lo hf_m hf_ge1 hf_int
    (mfMeanCommonVol 𝕋 τ π) hmc_m ((hlow π hπ).2.and (hmaj π hπ))

end BestResponseMeasurability

/-! ### 2. Slicing Representative Wealth (`T × Ω`) to Single-Type Wealth (`Ω`) -/

section WealthSlicing

/-- Type-`t₀` slice `((s, ω), z) ↦ φ_hat ((s, (t₀, ω)), z)` of a representative strategy `φ_hat`. -/
def mfSliceStrategy {T Ω : Type*} (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t₀ : T) :
    (ℝ≥0 × Ω) × ℝ → ℝ :=
  fun q ↦ φ_hat ((q.1.1, (t₀, q.1.2)), q.2)

@[simp]
theorem mfSliceStrategy_apply {T Ω : Type*} (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (t₀ : T)
    (q : (ℝ≥0 × Ω) × ℝ) :
    mfSliceStrategy φ_hat t₀ q = φ_hat ((q.1.1, (t₀, q.1.2)), q.2) := by rfl

private lemma measurable_predictable_prodMk_left {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (t₀ : T) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × (T × Ω)) ℱ.predictable (mfFullFiltration mT ℱ).predictable
      (fun u ↦ (u.1, (t₀, u.2))) := by
  rw [(mfFullFiltration mT ℱ).predictable_eq_generateFrom_elementarySets]
  refine @measurable_generateFrom (ℝ≥0 × Ω) (ℝ≥0 × (T × Ω)) ℱ.predictable _ _ ?_
  intro u hu
  rw [Filtration.mem_elementarySets_iff] at hu
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · have heq : (fun u : ℝ≥0 × Ω ↦ (u.1, (t₀, u.2))) ⁻¹' ({⊥} ×ˢ A) =
        {⊥} ×ˢ (Prod.mk t₀ ⁻¹' A) := by ext ⟨_, _⟩; simp
    rw [heq]
    change MeasurableSet[mfFullFiltration mT ℱ 0] A at hA
    rw [mfFullFiltration_apply] at hA
    exact measurableSet_predictable_singleton_bot_prod
      (@measurable_prodMk_left T Ω mT (ℱ 0) t₀ A hA)
  · have heq : (fun u : ℝ≥0 × Ω ↦ (u.1, (t₀, u.2))) ⁻¹' (Set.Ioc s t ×ˢ A) =
        Set.Ioc s t ×ˢ (Prod.mk t₀ ⁻¹' A) := by ext ⟨_, _⟩; simp
    rw [heq]
    rw [mfFullFiltration_apply] at hA
    exact measurableSet_predictable_Ioc_prod s t (@measurable_prodMk_left T Ω mT (ℱ s) t₀ A hA)

theorem isAdmissibleTypeStrategy_mfSliceStrategy {T Ω : Type*} [MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {T_hor : ℝ≥0} {barPhi : T → ℝ → Set ℝ}
    {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ} (hφ : IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat)
    (t₀ : T) :
    IsAdmissibleTypeStrategy ℱ T_hor (barPhi t₀) (mfSliceStrategy φ_hat t₀) := by
  obtain ⟨hφ_m, hφ_mem, hφ0⟩ := (isAdmissibleMFStrategy_iff ℱ T_hor barPhi φ_hat).mp hφ
  refine (isAdmissibleTypeStrategy_iff ℱ T_hor (barPhi t₀) _).mpr ⟨?_,
    fun s hs ω z ↦ hφ_mem s hs (t₀, ω) z, fun s ω ↦ hφ0 s (t₀, ω)⟩
  exact hφ_m.comp
    ((measurable_predictable_prodMk_left ℱ t₀).prodMap (@measurable_id ℝ inferInstance))

private lemma measurable_predictable_typeProj {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × (T × Ω)) T (mfFullFiltration mT ℱ).predictable mT (fun u ↦ u.2.1) := by
  intro A hA
  have heq : (fun u : ℝ≥0 × (T × Ω) ↦ u.2.1) ⁻¹' A =
      ({0} ×ˢ (A ×ˢ Set.univ)) ∪ ⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0) ×ˢ (A ×ˢ Set.univ) := by
    ext ⟨s, t, ω⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with ⟨_, ht⟩ | ⟨_, _, ht⟩ <;> exact ht⟩
    by_cases hs : s = 0
    · exact Or.inl ⟨hs, ht⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
      exact Or.inr ⟨n, ⟨pos_iff_ne_zero.mpr hs, by exact_mod_cast hn⟩, ht⟩
  have hb0 : @MeasurableSet (T × Ω) (mfFullFiltration mT ℱ ⊥) (A ×ˢ Set.univ) := by
    change @MeasurableSet (T × Ω) (mfFullFiltration mT ℱ 0) _
    rw [mfFullFiltration_apply]; exact hA.prod (@MeasurableSet.univ Ω (ℱ 0))
  rw [heq]; refine (measurableSet_predictable_singleton_bot_prod hb0).union
    (MeasurableSet.iUnion fun n ↦ ?_)
  have hb1 : @MeasurableSet (T × Ω) (mfFullFiltration mT ℱ 0) (A ×ˢ Set.univ) := by
    rw [mfFullFiltration_apply]; exact hA.prod (@MeasurableSet.univ Ω (ℱ 0))
  exact measurableSet_predictable_Ioc_prod 0 (n : ℝ≥0) hb1

private lemma localItoIntegral_lift_slice_ae {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω)) {goodT : Set T} (hgood_m : MeasurableSet goodT)
    (hgood_null : 𝕋 goodTᶜ = 0) {H : ℝ≥0 → T × Ω → ℝ}
    (hH_pred : IsStronglyPredictable (mfFullFiltration mT ℱ) H) {K : ℝ} (hK0 : 0 ≤ K)
    (hHb : ∀ t₀ ∈ goodT, ∀ s ω, |H s (t₀, ω)| ≤ K) (T_hor : ℝ≥0) :
    ∀ᵐ t₀ ∂𝕋, ∀ᵐ ω ∂P,
      (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).localItoIntegral H T_hor (t₀, ω) =
        hW.localItoIntegral (fun s ω' ↦ H s (t₀, ω')) T_hor ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hW_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW
  have hc_lift : ∀ᵐ p ∂(𝕋.prod P), Continuous (fun s ↦ mfLiftProcess T W s p) :=
    ((measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hc).mono fun _ h ↦ by
      simpa only [mfLiftProcess_apply] using h
  let G : ℝ≥0 → T × Ω → ℝ := fun s p ↦ if p.1 ∈ goodT then H s p else 0
  have hG_pred : IsStronglyPredictable (mfFullFiltration mT ℱ) G := by
    unfold IsStronglyPredictable at hH_pred ⊢
    have hset : MeasurableSet[(mfFullFiltration mT ℱ).predictable]
        {u : ℝ≥0 × (T × Ω) | u.2.1 ∈ goodT} :=
      (measurable_predictable_typeProj ℱ) hgood_m
    have heq : Function.uncurry G =
        {u : ℝ≥0 × (T × Ω) | u.2.1 ∈ goodT}.indicator (Function.uncurry H) := by
      ext ⟨s, t₀, ω⟩; by_cases ht₀ : t₀ ∈ goodT <;> simp [G, ht₀]
    rw [heq]; exact hH_pred.indicator hset
  have hGb (s : ℝ≥0) (p : T × Ω) : |G s p| ≤ K := by
    by_cases hp : p.1 ∈ goodT
    · simpa only [G, hp, ↓reduceIte] using hHb p.1 hp s p.2
    · simp [G, hp, hK0]
  have hG_bi : BrownianIntegrable (mfFullFiltration mT ℱ) (𝕋.prod P) G :=
    ⟨hG_pred, fun _ ↦ MemLp.of_bound
      (hG_pred.mono (mfFullFiltration mT ℱ).predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb u.1 u.2)⟩
  have hgood_prod : ∀ᵐ p : T × Ω ∂(𝕋.prod P), p.1 ∈ goodT := by
    have hnull_prod : (𝕋.prod P) (goodTᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hgood_null, zero_mul]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull_prod) fun p hp ↦
      by_contra fun hn ↦ hp ⟨hn, trivial⟩
  have hHG_ind : hW_lift.localItoIntegral G ≡ᵐ[𝕋.prod P] hW_lift.localItoIntegral H :=
    hW_lift.localItoIntegral_congr_indist hc_lift hG_bi.locallyBrownianIntegrable hH_pred
      fun _ ↦ hgood_prod.mono fun p hp ↦ .of_forall fun s ↦ by simp [G, hp]
  have hH_eq_itoG : hW_lift.localItoIntegral H T_hor =ᵐ[𝕋.prod P] hW_lift.itoIntegral G T_hor :=
    (hHG_ind.symm.trans (hW_lift.localItoIntegral_eq_itoIntegral_indist hc_lift hG_bi)).ae_eq_eval
      T_hor
  obtain ⟨n, τ_g, a, _, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := 𝕋.prod P) hG_pred hK0 hGb
  have ha_lp (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 (𝕋.prod P) :=
    MemLp.of_bound ((ha_sm m j hj).mono ((mfFullFiltration mT ℱ).le _)).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj p)
  have hsg_conv := (hW_lift.isBrownianItoIntegral_itoIntegral hc_lift hG_bi).tendsto_simpleGains
    T_hor n τ_g a hτ_mono ha_sm ha_lp (herr T_hor)
  -- Extract subsequence `ns₁` where `t₀`-slice `L²` holding error tends to `0` for `𝕋`-a.e. `t₀`.
  let μT := timeMeasure T_hor
  let errSq (m : ℕ) (u : ℝ≥0 × (T × Ω)) : ℝ≥0∞ :=
    ‖simpleHolding (τ_g m) (n m) (a m) u.1 u.2 - G u.1 u.2‖ₑ ^ (2 : ℝ)
  have hshG_m (m : ℕ) : Measurable fun u : ℝ≥0 × (T × Ω) ↦
      simpleHolding (τ_g m) (n m) (a m) u.1 u.2 - G u.1 u.2 := by
    have hsh_m : Measurable fun u : ℝ≥0 × (T × Ω) ↦ simpleHolding (τ_g m) (n m) (a m) u.1 u.2 := by
      simp_rw [simpleHolding_def]
      exact Finset.measurable_sum _ fun j hj ↦
        (((ha_sm m j (Finset.mem_range.mp hj)).mono
          ((mfFullFiltration mT ℱ).le _)).measurable.comp measurable_snd).indicator
          (measurableSet_Ioc.preimage measurable_fst)
    exact hsh_m.sub (hG_pred.mono (mfFullFiltration mT ℱ).predictable_le_prod).measurable
  have herr_m (m : ℕ) : Measurable (errSq m) := ((hshG_m m).eNorm).pow_const (2 : ℝ)
  let L_slice (m : ℕ) (t₀ : T) : ℝ≥0∞ :=
    ∫⁻ v : ℝ≥0 × Ω, errSq m (v.1, (t₀, v.2)) ∂(μT.prod P)
  have hL_meas (m : ℕ) : Measurable (L_slice m) := by
    have hm_reord : Measurable fun q : T × (ℝ≥0 × Ω) ↦ errSq m (q.2.1, (q.1, q.2.2)) :=
      (herr_m m).comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact hm_reord.lintegral_prod_right'
  have hL_le (m : ℕ) (t₀ : T) :
      L_slice m t₀ ≤ ENNReal.ofReal ((((n m : ℝ) + 1) * K) ^ 2) * μT Set.univ := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal ((((n m : ℝ) + 1) * K) ^ 2))
      fun v ↦ ?_).trans (by
      rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P),
        mul_one])
    have hsh_b : |simpleHolding (τ_g m) (n m) (a m) v.1 (t₀, v.2)| ≤ (n m : ℝ) * K := by
      rw [simpleHolding_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ K) fun j hj ↦ ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
      by_cases hmem : v.1 ∈ Set.Ioc (τ_g m j) (τ_g m (j + 1))
      · simpa [hmem] using ha_bdd m j (Finset.mem_range.mp hj) (t₀, v.2)
      · simp [hmem, hK0]
    have hdiff_le : |simpleHolding (τ_g m) (n m) (a m) v.1 (t₀, v.2) - G v.1 (t₀, v.2)| ≤
        ((n m : ℝ) + 1) * K := (abs_sub _ _).trans (by linarith [hGb v.1 (t₀, v.2)])
    dsimp only [errSq]
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Real.rpow_two] using pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have hμT_fin : μT Set.univ ≠ ∞ := measure_ne_top μT Set.univ
  have hL_ne_top (m : ℕ) (t₀ : T) : L_slice m t₀ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμT_fin) (hL_le m t₀)
  have hL_int_eq (m : ℕ) :
      ∫⁻ t₀, L_slice m t₀ ∂𝕋 = (eLpNorm (fun u : ℝ≥0 × (T × Ω) ↦
        simpleHolding (τ_g m) (n m) (a m) u.1 u.2 - G u.1 u.2) 2
          (μT.prod (𝕋.prod P))) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hshG_m m).aestronglyMeasurable, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    change (∫⁻ t₀, ∫⁻ v : ℝ≥0 × Ω, errSq m (v.1, (t₀, v.2)) ∂(μT.prod P) ∂𝕋) =
      ∫⁻ u : ℝ≥0 × (T × Ω), errSq m u ∂(μT.prod (𝕋.prod P))
    rw [lintegral_prod _ (herr_m m).aemeasurable]
    have h1 (s : ℝ≥0) : ∫⁻ p : T × Ω, errSq m (s, p) ∂(𝕋.prod P) =
        ∫⁻ t₀, ∫⁻ ω, errSq m (s, (t₀, ω)) ∂P ∂𝕋 :=
      lintegral_prod _ ((herr_m m).comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [h1]
    have hm_sw : Measurable (Function.uncurry fun (s : ℝ≥0) (t₀ : T) ↦
        ∫⁻ ω, errSq m (s, (t₀, ω)) ∂P) := by
      have hm2 : Measurable fun q : (ℝ≥0 × T) × Ω ↦ errSq m (q.1.1, (q.1.2, q.2)) :=
        (herr_m m).comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hm2.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_sw.aemeasurable]
    refine lintegral_congr fun t₀ ↦ lintegral_prod _ ?_
    exact ((herr_m m).comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).aemeasurable
  have heLp1_tendsto : Tendsto (fun m ↦ eLpNorm (fun t₀ ↦ (L_slice m t₀).toReal - (0 : ℝ)) 1 𝕋)
      atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun m ↦ (eLpNorm (fun u : ℝ≥0 × (T × Ω) ↦
        simpleHolding (τ_g m) (n m) (a m) u.1 u.2 - G u.1 u.2) 2
          (μT.prod (𝕋.prod P))) ^ (2 : ℝ)) atTop (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        (herr T_hor).ennrpow_const (2 : ℝ)
    refine hrpow0.congr fun m ↦ ?_
    rw [← hL_int_eq m, eLpNorm_one_eq_lintegral_eNorm]
    · refine lintegral_congr fun t₀ ↦ ?_
      rw [sub_zero, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hL_ne_top m t₀)]
    · exact ((hL_meas m).ennreal_toReal.sub measurable_const).aestronglyMeasurable
  obtain ⟨ns₁, hns₁, hae_L⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun m t₀ ↦ (L_slice m t₀).toReal) (g := 0)
      one_ne_zero heLp1_tendsto).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae_sg_prod⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (hsg_conv.comp hns₁.tendsto_atTop)).exists_seq_tendsto_ae
  let φ_s : ℕ → ℕ := ns₁ ∘ ns₂
  have hφ_s : StrictMono φ_s := hns₁.comp hns₂
  -- Convert `(𝕋.prod P)`-a.e. statements into `∀ᵐ t₀ ∂𝕋, ∀ᵐ ω ∂P`.
  have hm_eq_H_itoG : MeasurableSet {p : T × Ω |
      hW_lift.localItoIntegral H T_hor p = hW_lift.itoIntegral G T_hor p} := by
    have hm1 := ((hW_lift.isStronglyPredictable_localItoIntegral H).stronglyAdapted T_hor).mono
      ((mfFullFiltration mT ℱ).le T_hor) |>.measurable
    have hm2 := ((hW_lift.isStronglyPredictable_itoIntegral hc_lift hG_bi).stronglyAdapted
      T_hor).mono ((mfFullFiltration mT ℱ).le T_hor) |>.measurable
    exact measurableSet_eq_fun hm1 hm2
  have hm_sg_tendsto : MeasurableSet {p : T × Ω | Tendsto (fun k ↦
      simpleGains (τ_g (φ_s k)) (n (φ_s k)) (a (φ_s k)) (mfLiftProcess T W) T_hor p)
        atTop (𝓝 (hW_lift.itoIntegral G T_hor p))} := by
    refine measurableSet_tendsto_fun (fun k ↦ ?_) ?_
    · change Measurable fun p : T × Ω ↦
        simpleGains (τ_g (φ_s k)) (n (φ_s k)) (a (φ_s k)) (mfLiftProcess T W) T_hor p
      simp_rw [simpleGains_def, mfLiftProcess_apply]
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have ha_m := ((ha_sm (φ_s k) j hj').mono ((mfFullFiltration mT ℱ).le _)).measurable
      have hW1 : Measurable fun p : T × Ω ↦ W (τ_g (φ_s k) (j + 1) ⊓ T_hor) p.2 :=
        ((hW.adapted _).mono (ℱ.le _) le_rfl).comp measurable_snd
      have hW2 : Measurable fun p : T × Ω ↦ W (τ_g (φ_s k) j ⊓ T_hor) p.2 :=
        ((hW.adapted _).mono (ℱ.le _) le_rfl).comp measurable_snd
      exact ha_m.mul (hW1.sub hW2)
    · exact ((hW_lift.isStronglyPredictable_itoIntegral hc_lift hG_bi).stronglyAdapted
        T_hor).mono ((mfFullFiltration mT ℱ).le T_hor) |>.measurable
  have hae_eq_slice := (Measure.ae_prod_iff_ae_ae hm_eq_H_itoG).mp hH_eq_itoG
  have hae_sg_slice := (Measure.ae_prod_iff_ae_ae hm_sg_tendsto).mp hae_sg_prod
  have hgood_ae : ∀ᵐ t₀ ∂𝕋, t₀ ∈ goodT := by rw [ae_iff]; exact hgood_null
  filter_upwards [hgood_ae, hae_L, hae_eq_slice, hae_sg_slice] with
    t₀ ht₀ hL_t₀ heq_t₀ hsg_t₀
  let H_t₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ H s (t₀, ω)
  have hHt₀_pred : IsStronglyPredictable ℱ H_t₀ := by
    unfold IsStronglyPredictable at hH_pred ⊢
    exact hH_pred.comp_measurable (measurable_predictable_prodMk_left ℱ t₀)
  have hHt₀_bi : BrownianIntegrable ℱ P H_t₀ :=
    ⟨hHt₀_pred, fun _ ↦ MemLp.of_bound
      (hHt₀_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun v ↦ by
        simpa [Real.norm_eq_abs, Function.uncurry, H_t₀] using hHb t₀ ht₀ v.1 v.2)⟩
  have ha_t₀_sm (k j : ℕ) (hj : j < n (φ_s k)) :
      StronglyMeasurable[ℱ (τ_g (φ_s k) j)] (fun ω ↦ a (φ_s k) j (t₀, ω)) :=
    (ha_sm (φ_s k) j hj).comp_measurable (by
      intro A hA
      rw [mfFullFiltration_apply] at hA
      exact @measurable_prodMk_left T Ω mT (ℱ (τ_g (φ_s k) j)) t₀ A hA)
  have ha_t₀_lp (k j : ℕ) (hj : j < n (φ_s k)) :
      MemLp (fun ω ↦ a (φ_s k) j (t₀, ω)) 2 P :=
    MemLp.of_bound ((ha_t₀_sm k j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd (φ_s k) j hj (t₀, ω))
  have herr_t₀ : Tendsto (fun k ↦ eLpNorm (fun v : ℝ≥0 × Ω ↦
      simpleHolding (τ_g (φ_s k)) (n (φ_s k)) (fun j ω ↦ a (φ_s k) j (t₀, ω)) v.1 v.2 -
        H_t₀ v.1 v.2) 2 (μT.prod P)) atTop (𝓝 0) := by
    have hL0 : Tendsto (fun k ↦ L_slice (φ_s k) t₀) atTop (𝓝 0) := by
      have htr := hL_t₀.comp hns₂.tendsto_atTop
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp htr
      simpa only [ENNReal.ofReal_zero] using hof.congr fun k ↦
        ENNReal.ofReal_toReal (hL_ne_top (φ_s k) t₀)
    have hrpow : Tendsto (fun k ↦ (L_slice (φ_s k) t₀) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        hL0.ennrpow_const (1 / 2 : ℝ)
    refine hrpow.congr fun k ↦ ?_
    have hslice_m : Measurable fun v : ℝ≥0 × Ω ↦
        simpleHolding (τ_g (φ_s k)) (n (φ_s k)) (fun j ω ↦ a (φ_s k) j (t₀, ω)) v.1 v.2 -
          H_t₀ v.1 v.2 := by
      have heq_sl : (fun v : ℝ≥0 × Ω ↦
          simpleHolding (τ_g (φ_s k)) (n (φ_s k)) (fun j ω ↦ a (φ_s k) j (t₀, ω)) v.1 v.2 -
            H_t₀ v.1 v.2) =
          (fun u : ℝ≥0 × (T × Ω) ↦
            simpleHolding (τ_g (φ_s k)) (n (φ_s k)) (a (φ_s k)) u.1 u.2 - G u.1 u.2) ∘
            (fun v : ℝ≥0 × Ω ↦ (v.1, (t₀, v.2))) := by
        ext v; simp [G, ht₀, H_t₀, simpleHolding_def]
      rw [heq_sl]
      exact (hshG_m (φ_s k)).comp (measurable_fst.prodMk
        ((measurable_const : Measurable fun _ : ℝ≥0 × Ω ↦ t₀).prodMk measurable_snd))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hslice_m.aestronglyMeasurable, ENNReal.toReal_ofNat]
    congr 1; refine lintegral_congr fun v ↦ ?_
    simp only [errSq, G, ht₀, ↓reduceIte, H_t₀, simpleHolding_def]
  have hsg_W := (hW.isBrownianItoIntegral_itoIntegral hc hHt₀_bi).tendsto_simpleGains
    T_hor (n ∘ φ_s) (τ_g ∘ φ_s) (fun k j ω ↦ a (φ_s k) j (t₀, ω))
    (fun k ↦ hτ_mono (φ_s k)) ha_t₀_sm ha_t₀_lp herr_t₀
  obtain ⟨ns₃, hns₃, hae_sg_W⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hsg_W).exists_seq_tendsto_ae
  have hloc_t₀ := (hW.localItoIntegral_eq_itoIntegral_indist hc hHt₀_bi).ae_eq_eval T_hor
  filter_upwards [heq_t₀, hsg_t₀, hae_sg_W, hloc_t₀] with ω heq_ω hsg_lift_ω hsg_W_ω hloc_ω
  have hsg_eq (k : ℕ) :
      simpleGains (τ_g (φ_s k)) (n (φ_s k)) (a (φ_s k)) (mfLiftProcess T W) T_hor (t₀, ω) =
        simpleGains (τ_g (φ_s k)) (n (φ_s k)) (fun j ω' ↦ a (φ_s k) j (t₀, ω')) W T_hor ω := by
    simp [simpleGains_def, mfLiftProcess_apply]
  have hito_eq : hW_lift.itoIntegral G T_hor (t₀, ω) = hW.itoIntegral H_t₀ T_hor ω :=
    tendsto_nhds_unique ((hsg_lift_ω.comp hns₃.tendsto_atTop).congr fun k ↦ hsg_eq (ns₃ k))
      hsg_W_ω
  exact heq_ω.trans (hito_eq.trans hloc_ω.symm)

/-- **Representative-to-type wealth slicing identity**: for any admissible representative strategy
`φ_hat ∈ \bar{\mathcal{A}}`, `mfWealth` at `(t₀, ω)` agrees with `multiAgentWealth` of
`mfSliceStrategy φ_hat t₀` at `ω` for `𝕋`-a.e. `t₀` and `P`-a.e. `ω`. -/
theorem mfWealth_ae_eq_multiAgentWealth {T Ω Ec Ei : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    (hφ : IsAdmissibleMFStrategy ℱ T_hor
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf)
      φ_hat) :
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    ∀ᵐ t₀ ∂𝕋, ∀ᵐ ω ∂P,
      mfWealth 𝕋 hW hW0 N τ φ_hat T_hor (t₀, ω) =
        multiAgentWealth hW hW0 N (τ t₀) (mfSliceStrategy φ_hat t₀) T_hor ω := by
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  obtain ⟨goodT, M, c₀, hgood_m, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  obtain ⟨hφ_m, _, hφ0⟩ := (isAdmissibleMFStrategy_iff ℱ T_hor _ φ_hat).mp hφ
  have hphi0_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p ↦ φ_hat ((s, p), 0)) :=
    (hφ_m.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hσ_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p ↦ (τ p.1).σ * φ_hat ((s, p), 0)) :=
    ((hτ.measurable_σ.comp (measurable_predictable_typeProj ℱ)).stronglyMeasurable).mul hphi0_pred
  have hσ₀_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p ↦ (τ p.1).σ₀ * φ_hat ((s, p), 0)) :=
    ((hτ.measurable_σ₀.comp (measurable_predictable_typeProj ℱ)).stronglyMeasurable).mul hphi0_pred
  let K : ℝ := max 0 M * c₀⁻¹
  have hK0 : 0 ≤ K := mul_nonneg (le_max_left 0 M) (inv_nonneg.mpr hc₀_pos.le)
  have hbd (t₀ : T) (ht₀ : t₀ ∈ goodT) (s : ℝ≥0) (ω : Ω) :
      |(τ t₀).σ * φ_hat ((s, (t₀, ω)), 0)| ≤ K ∧
        |(τ t₀).σ₀ * φ_hat ((s, (t₀, ω)), 0)| ≤ K := by
    have hg := (isGoodMFType_iff ν τ hτ.measurable_η hτ.measurable_ζ M c₀ t₀).mp (hgood t₀ ht₀)
    have hφ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos hg.2.2.2.2.2.1 (hφ0 s (t₀, ω))
    have hσ_le : (τ t₀).σ ≤ max 0 M := le_max_of_le_right
      (by linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ₀_nonneg, (τ t₀).α_pos,
        hg.2.2.2.2.1])
    have hσ₀_le : (τ t₀).σ₀ ≤ max 0 M := le_max_of_le_right
      (by linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ_nonneg, (τ t₀).α_pos,
        hg.2.2.2.2.1])
    exact ⟨by rw [abs_mul, abs_of_nonneg (τ t₀).σ_nonneg]
              exact mul_le_mul hσ_le hφ_le (abs_nonneg _) (le_max_left 0 M),
           by rw [abs_mul, abs_of_nonneg (τ t₀).σ₀_nonneg]
              exact mul_le_mul hσ₀_le hφ_le (abs_nonneg _) (le_max_left 0 M)⟩
  have hW_slice := localItoIntegral_lift_slice_ae hW (hDrv.ae_continuous false) hgood_m hgood_null
    hσ_pred hK0 (fun t₀ ht₀ s ω ↦ (hbd t₀ ht₀ s ω).1) T_hor
  have hW0_slice := localItoIntegral_lift_slice_ae hW0 (hDrv.ae_continuous true) hgood_m hgood_null
    hσ₀_pred hK0 (fun t₀ ht₀ s ω ↦ (hbd t₀ ht₀ s ω).2) T_hor
  filter_upwards [hW_slice, hW0_slice] with t₀ h1 h2
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [mfWealth_def, multiAgentWealth_def]
  simp only [mfSliceStrategy_apply, IsFilteredPreBrownianReal.stochasticExp_apply, itoQuadVar_apply]
  rw [hω1, hω2]

private lemma measurable_restrict_set_br {α : Type*} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) : Measurable (fun ξ : Measure α ↦ ξ.restrict W) := by
  rw [Measure.measurable_measure]; intro B hB
  simp_rw [Measure.restrict_apply hB]; exact Measure.measurable_coe (hB.inter hW)

theorem aestronglyMeasurable_mfRelUtility {T Ω Ec Ei : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [MeasurableSpace Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    {barPhi : T → ℝ → Set ℝ} {π : T → ℝ → ℝ} (hπ_m : Measurable (Function.uncurry π))
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    (hφ : IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat) :
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    AEStronglyMeasurable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2)) (𝕋.prod P) := by
  have := hDrv.isProbabilityMeasure
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  obtain ⟨hφ_m_pred, _, _⟩ := (isAdmissibleMFStrategy_iff ℱ T_hor barPhi φ_hat).mp hφ
  have hφ_m : Measurable φ_hat :=
    hφ_m_pred.mono (MeasurableSpace.prod_mono (mfFullFiltration mT ℱ).predictable_le_prod le_rfl)
      le_rfl
  have hphi0_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p ↦ φ_hat ((s, p), 0)) :=
    (hφ_m_pred.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hσ_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p' ↦ (τ p'.1).σ * φ_hat ((s, p'), 0)) :=
    ((hτ.measurable_σ.comp (measurable_predictable_typeProj ℱ)).stronglyMeasurable).mul hphi0_pred
  have hσ₀_pred : IsStronglyPredictable (mfFullFiltration mT ℱ)
      (fun s p' ↦ (τ p'.1).σ₀ * φ_hat ((s, p'), 0)) :=
    ((hτ.measurable_σ₀.comp (measurable_predictable_typeProj ℱ)).stronglyMeasurable).mul hphi0_pred
  have hse_W : Measurable fun p : T × Ω ↦
      (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp
        (fun s p' ↦ (τ p'.1).σ * φ_hat ((s, p'), 0)) T_hor p :=
    ((((mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stronglyAdapted_stochasticExp
      hσ_pred) T_hor).mono ((mfFullFiltration mT ℱ).le T_hor)).measurable
  have hse_W0 : Measurable fun p : T × Ω ↦
      (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stochasticExp
        (fun s p' ↦ (τ p'.1).σ₀ * φ_hat ((s, p'), 0)) T_hor p :=
    ((((mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stronglyAdapted_stochasticExp
      hσ₀_pred) T_hor).mono ((mfFullFiltration mT ℱ).le T_hor)).measurable
  let f_dr (s : ℝ≥0) (p : T × Ω) : ℝ :=
    (τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)
  have hf_dr : StronglyMeasurable (Function.uncurry f_dr) :=
    ((hτ.measurable_r.comp (measurable_fst.comp measurable_snd)).add
      ((hφ_m.comp (measurable_id.prodMk measurable_const)).mul
        ((hτ.measurable_κ.sub hτ.measurable_r).comp
          (measurable_fst.comp measurable_snd)))).stronglyMeasurable
  have hdr_m : Measurable fun p : T × Ω ↦ ∫ s in Set.Ioc 0 T_hor, f_dr s p ∂nnvolume :=
    (hf_dr.integral_prod_left (μ := nnvolume.restrict (Set.Ioc 0 T_hor))).measurable
  let B_T : Set (ℝ≥0 × (Ec × Ei)) := Set.Ioc 0 T_hor ×ˢ Set.univ
  have hBT_m : MeasurableSet B_T := measurableSet_Ioc.prod MeasurableSet.univ
  have hBT_fin : ∀ᵐ ω ∂P, N ω B_T < ∞ := by
    refine hDrv.isPoissonRandomMeasure.ae_lt_top hBT_m ?_
    rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)
  have hjmp_asm : AEStronglyMeasurable (fun p : T × Ω ↦ ∫ q in B_T,
      Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) ∂(N p.2)) (𝕋.prod P) := by
    have hfn_m : Measurable (Function.uncurry fun (p : T × Ω) (q : ℝ≥0 × (Ec × Ei)) ↦
        Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2)) := by
      have hp1 : Measurable fun r : (T × Ω) × (ℝ≥0 × (Ec × Ei)) ↦ r.1.1 :=
        measurable_fst.comp measurable_fst
      have hq2 : Measurable fun r : (T × Ω) × (ℝ≥0 × (Ec × Ei)) ↦ r.2.2 :=
        measurable_snd.comp measurable_snd
      exact Real.measurable_log.comp (measurable_const.add
        ((hφ_m.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
          (hτ.measurable_ζ.comp (hp1.prodMk hq2)))).mul (hτ.measurable_η.comp (hp1.prodMk hq2))))
    refine hfn_m.stronglyMeasurable.aestronglyMeasurable_integral_measure
      (μ := fun p : T × Ω ↦ (N p.2).restrict B_T) (ν := 𝕋.prod P)
      ((measurable_restrict_set_br hBT_m).comp
        (hDrv.isPoissonRandomMeasure.measurable.comp measurable_snd)) ?_
    filter_upwards [(measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hBT_fin]
      with p hp
    simpa [Measure.restrict_apply_univ] using hp.ne
  have hX_asm : AEStronglyMeasurable (fun p : T × Ω ↦ mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
      (𝕋.prod P) := by
    have heq : (fun p : T × Ω ↦ mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p) = fun p ↦
        (τ p.1).x₀ * Real.exp (∫ s in Set.Ioc 0 T_hor,
          ((τ p.1).r + φ_hat ((s, p), 0) * ((τ p.1).κ - (τ p.1).r)) ∂nnvolume) *
        (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW).stochasticExp
          (fun s p' ↦ (τ p'.1).σ * φ_hat ((s, p'), 0)) T_hor p *
        (mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0).stochasticExp
          (fun s p' ↦ (τ p'.1).σ₀ * φ_hat ((s, p'), 0)) T_hor p *
        Real.exp (∫ q in B_T,
          Real.log (1 + φ_hat ((q.1, p), (τ p.1).ζ q.2) * (τ p.1).η q.2) ∂(N p.2)) := by
      ext p; rw [mfWealth_def]
    rw [heq]
    exact (((((hτ.measurable_x₀.comp measurable_fst).mul (Real.measurable_exp.comp hdr_m)).mul
      hse_W).mul hse_W0).aestronglyMeasurable).mul (Real.continuous_exp.comp_aestronglyMeasurable
        hjmp_asm)
  have hpeer_asm : AEStronglyMeasurable
      (fun p : T × Ω ↦ mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) (𝕋.prod P) := by
    have hp_jmp : AEStronglyMeasurable (fun ω : Ω ↦ ∫ q in B_T,
        Real.log (mfMeanJump 𝕋 νi τ π q.2.1) ∂(N ω)) P := by
      have hm_fn : StronglyMeasurable (Function.uncurry fun (_ : Ω) (q : ℝ≥0 × (Ec × Ei)) ↦
          Real.log (mfMeanJump 𝕋 νi τ π q.2.1)) :=
        (Real.measurable_log.comp ((measurable_mfMeanJump 𝕋 νi τ hτ.measurable_η hτ.measurable_ζ
          hπ_m).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).stronglyMeasurable
      refine hm_fn.aestronglyMeasurable_integral_measure
        (μ := fun ω : Ω ↦ (N ω).restrict B_T) (ν := P)
        ((measurable_restrict_set_br hBT_m).comp hDrv.isPoissonRandomMeasure.measurable) ?_
      exact hBT_fin.mono fun ω hω ↦ by simpa [Measure.restrict_apply_univ] using hω.ne
    have hB_m : Measurable (B true T_hor) :=
      (hDrv.isFilteredIndepPreBrownian.2.2.1 true T_hor).mono (ℱ.le T_hor) le_rfl
    have hpeer_ω : AEStronglyMeasurable
        (fun ω : Ω ↦ mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) P := by
      have heq : (fun ω : Ω ↦ mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) = fun ω ↦
          mfMeanX0 𝕋 τ * Real.exp (mfMeanDrift 𝕋 τ π * (T_hor : ℝ) +
            mfMeanCommonVol 𝕋 τ π * B true T_hor ω +
            ∫ q in B_T, Real.log (mfMeanJump 𝕋 νi τ π q.2.1) ∂(N ω)) := by
        ext ω; rw [mfGeometricMeanWealth_def]
        congr 3; exact setIntegral_mfCommonPoisson_log_eq 𝕋 νi hτ.measurable_η hτ.measurable_ζ
          hπ_m N T_hor ω
      rw [heq]
      exact (Real.continuous_exp.comp_aestronglyMeasurable
        (((measurable_const.add (measurable_const.mul hB_m)).aestronglyMeasurable).add
          hp_jmp)).const_mul _
    exact hpeer_ω.comp_snd
  have h1α : Measurable (fun p : T × Ω ↦ 1 - (τ p.1).α) :=
    (measurable_const.sub hτ.measurable_α).comp measurable_fst
  have hθ : Measurable (fun p : T × Ω ↦ -(τ p.1).θ) :=
    hτ.measurable_θ.neg.comp measurable_fst
  have hrp1 : AEStronglyMeasurable
      (fun p : T × Ω ↦ (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ))
      (𝕋.prod P) := by
    have heq : (fun p : T × Ω ↦
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ)) =
        fun p ↦ Real.exp (Real.log (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) *
          (-(τ p.1).θ)) := by
      ext p; exact Real.rpow_def_of_pos (mfGeometricMeanWealth_pos _ _ _ _ _ _ _ _) _
    rw [heq]
    exact Real.continuous_exp.comp_aestronglyMeasurable
      (((Real.measurable_log.comp_aemeasurable hpeer_asm.aemeasurable).aestronglyMeasurable).mul
        hθ.aestronglyMeasurable)
  have hprod_pos : ∀ p : T × Ω, 0 < mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p *
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ) := fun p ↦
    mul_pos (mfWealth_pos_of_pos_exp 𝕋 hW hW0 N τ φ_hat T_hor p)
      (Real.rpow_pos_of_pos (mfGeometricMeanWealth_pos _ _ _ _ _ _ _ _) _)
  have hrp2 : AEStronglyMeasurable (fun p : T × Ω ↦
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p *
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ)) ^ (1 - (τ p.1).α))
      (𝕋.prod P) := by
    have heq : (fun p : T × Ω ↦
        (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p *
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ)) ^
            (1 - (τ p.1).α)) =
        fun p ↦ Real.exp (Real.log (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p *
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ^ (-(τ p.1).θ)) *
            (1 - (τ p.1).α)) := by
      ext p; exact Real.rpow_def_of_pos (hprod_pos p) _
    rw [heq]
    exact Real.continuous_exp.comp_aestronglyMeasurable
      (((Real.measurable_log.comp_aemeasurable
        (hX_asm.mul hrp1).aemeasurable).aestronglyMeasurable).mul h1α.aestronglyMeasurable)
  simp only [relUtilityReal_apply, div_eq_mul_inv]
  exact hrp2.mul h1α.inv.aestronglyMeasurable

end WealthSlicing

end Papers.arxiv_2503_16039

end
