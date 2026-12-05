module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2501_10815.Defs
public import Papers.arxiv_2501_10815.BivariateGaussian

/-!
# Asymmetry of Predictive Dependence (PREDEP)

This module formalizes directional asymmetry ($\alpha_{Y \mid X} \neq \alpha_{X \mid Y}$) of
PREDEP from Assunção et al. (`arXiv:2501.10815v1`, Section 4, Property P4) via a closed-form
two-to-one block density (`twoToOneBlockPDF`, $\alpha_{Y \mid X} = 1 / 2 > 4 / 9 =
\alpha_{X \mid Y}$) and the quadratic-Gaussian model (`quadraticGaussianPDF`, $X \sim
\mathcal{U}(-1, 1)$, $Y \mid X = x \sim \mathcal{N}(x^2, \sigma^2)$), proving
$\alpha_{Y \mid X}(\sigma) < \alpha_{X \mid Y}(\sigma)$ for all sufficiently small $\sigma > 0$
(see `README.md#formalization-notes`). All results are proved under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2501.10815v1`, Section 4, Property P4, l. 282).
-/
public section
namespace Papers.arxiv_2501_10815
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

private lemma ite_pos {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_neg {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma meas_slice_left {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (y : ℝ) :
    Measurable (fun x ↦ f x y) := hf.comp (measurable_id.prodMk measurable_const)
private lemma volume_Ioo_ne_top (a b : ℝ) : volume (Ioo a b) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
private lemma integrable_indicator_Ioo (a b c : ℝ) :
    Integrable ((Ioo a b).indicator (fun _ ↦ c)) volume :=
  (integrableOn_const (volume_Ioo_ne_top a b)).integrable_indicator measurableSet_Ioo
private lemma integral_indicator_Ioo {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ t, (Ioo a b).indicator (fun _ ↦ c) t = (b - a) * c := by
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le hab, smul_eq_mul]
private lemma set_lower_bound_integral {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {d : ℝ} {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : ∀ t, 0 ≤ g t)
    (hlow : ∀ t ∈ s, d ≤ g t) : volume.real s * d ≤ ∫ t, g t :=
  calc volume.real s * d = ∫ _t in s, d := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in s, g t := setIntegral_mono_on (integrableOn_const hfin) hg_int.integrableOn hs hlow
    _ ≤ ∫ t, g t := setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)
private lemma icc_lower_bound_integral {a b d : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ t, 0 ≤ g t) (hlow : ∀ t ∈ Icc a b, d ≤ g t) :
    (b - a) * d ≤ ∫ t, g t := by
  simpa [Real.volume_real_Icc_of_le hab] using set_lower_bound_integral measurableSet_Icc
    (Real.volume_Icc ▸ ENNReal.ofReal_ne_top) hg_int hg_nn hlow
private lemma integral_pos_of_pos_on_Ioo {g : ℝ → ℝ} (hnn : 0 ≤ g) (hint : Integrable g volume)
    (hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < g t) : 0 < ∫ t, g t :=
  (integral_pos_iff_support_of_nonneg hnn hint).mpr <| lt_of_lt_of_le
    (by rw [Real.volume_Ioo]; positivity) (measure_mono fun t ht ↦ (hpos t ht).ne')

/-! ### 1. Closed-Form Continuous Two-to-One Block Model -/
section TwoToOneBlock
private lemma sq_add_indicator {A C : Set ℝ} (hAC : Disjoint A C) (c₁ c₂ t : ℝ) :
    (A.indicator (fun _ ↦ c₁) t + C.indicator (fun _ ↦ c₂) t) ^ 2 =
      A.indicator (fun _ ↦ c₁ ^ 2) t + C.indicator (fun _ ↦ c₂ ^ 2) t := by
  by_cases hA : t ∈ A
  · simp only [indicator_of_mem hA, indicator_of_notMem (Set.disjoint_left.mp hAC hA), add_zero]
  · by_cases hC : t ∈ C <;> simp [hA, hC]
private lemma integral_two_ind {A C : Set ℝ} (hA : MeasurableSet A) (hAf : volume A ≠ ⊤)
    (hC : MeasurableSet C) (hCf : volume C ≠ ⊤) (c₁ c₂ : ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, g t = A.indicator (fun _ ↦ c₁) t + C.indicator (fun _ ↦ c₂) t) :
    Integrable g volume ∧ ∫ t, g t = volume.real A * c₁ + volume.real C * c₂ := by
  have hi1 : Integrable (A.indicator fun _ ↦ c₁) volume :=
    (integrableOn_const hAf).integrable_indicator hA
  have hi2 : Integrable (C.indicator fun _ ↦ c₂) volume :=
    (integrableOn_const hCf).integrable_indicator hC
  rw [show g = A.indicator (fun _ ↦ c₁) + C.indicator (fun _ ↦ c₂) from funext hg]
  refine ⟨hi1.add hi2, ?_⟩; simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_indicator hA, integral_indicator hC, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul]
private lemma slice_indicator_stats {S : Set ℝ} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hpos : 0 < volume.real S) {g : ℝ → ℝ → ℝ} {u : ℝ} (hg : g u = S.indicator (fun _ ↦ (2 : ℝ))) :
    Integrable (g u) volume ∧ ∫ t, g u t = volume.real S * 2 ∧
      Integrable (fun t ↦ condPDF g u t ^ 2) volume ∧
      (∫ t, condPDF g u t ^ 2) * (∫ t, g u t) = 2 := by
  have hint : Integrable (g u) volume := hg ▸ (integrableOn_const hfin).integrable_indicator hS
  have hval : ∫ t, g u t = volume.real S * 2 := by
    rw [hg, integral_indicator hS, setIntegral_const, smul_eq_mul]
  have hcsq : (fun t ↦ condPDF g u t ^ 2) = S.indicator (fun _ ↦ (volume.real S)⁻¹ ^ 2) := by
    ext t; rw [condPDF_of_integrable_of_integral_ne_zero hint (by rw [hval]; positivity), hval, hg]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht]; field_simp [hpos.ne']
    · simp [ht]
  refine ⟨hint, hval, hcsq ▸ (integrableOn_const hfin).integrable_indicator hS, ?_⟩
  rw [hcsq, integral_indicator hS, setIntegral_const, smul_eq_mul, hval]; field_simp [hpos.ne']
private lemma rect_fiber_stats {A C B D : Set ℝ} (hAC : Disjoint A C)
    (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) (hBp : 0 < volume.real B)
    (hD : MeasurableSet D) (hDf : volume D ≠ ⊤) (hDp : 0 < volume.real D) {g : ℝ → ℝ → ℝ}
    (hg : ∀ u t, g u t = ((A ×ˢ B) ∪ (C ×ˢ D)).indicator (fun _ ↦ (2 : ℝ)) (u, t)) (u : ℝ) :
    marginalDensityX g u = A.indicator (fun _ ↦ volume.real B * 2) u +
        C.indicator (fun _ ↦ volume.real D * 2) u ∧
      Integrable (fun t ↦ condPDF g u t ^ 2) volume ∧
      (∫ t, condPDF g u t ^ 2) * marginalDensityX g u =
        A.indicator (fun _ ↦ (2 : ℝ)) u + C.indicator (fun _ ↦ (2 : ℝ)) u := by
  rw [marginalDensityX_apply]; by_cases huA : u ∈ A
  · have huC : u ∉ C := Set.disjoint_left.mp hAC huA
    have hgu : g u = B.indicator (fun _ ↦ (2 : ℝ)) := funext fun t ↦ by
      rw [hg]; by_cases ht : t ∈ B <;> simp [huA, huC, ht]
    obtain ⟨_, hval, hsq, hprod⟩ := slice_indicator_stats hB hBf hBp hgu
    rw [hprod, hval]; simp [huA, huC, hsq]
  · by_cases huC : u ∈ C
    · have hgu : g u = D.indicator (fun _ ↦ (2 : ℝ)) := funext fun t ↦ by
        rw [hg]; by_cases ht : t ∈ D <;> simp [huA, huC, ht]
      obtain ⟨_, hval, hsq, hprod⟩ := slice_indicator_stats hD hDf hDp hgu
      rw [hprod, hval]; simp [huA, huC, hsq]
    · have hz (t : ℝ) : g u t = 0 := by rw [hg]; simp [huA, huC]
      have hint0 : ∫ t, g u t = 0 := by simp_rw [hz]; exact integral_zero ℝ ℝ
      have hcsq0 : (fun t ↦ condPDF g u t ^ 2) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [condPDF_of_integral_eq_zero hint0, sq, mul_zero]
      rw [hint0, hcsq0, mul_zero]; simp only [indicator_of_notMem huA, indicator_of_notMem huC]
      exact ⟨by norm_num, integrable_zero _ _ _, by norm_num⟩
/-- Piecewise-constant continuous two-to-one block density on $(0, 1)^2$. -/
noncomputable def twoToOneBlockPDF (x y : ℝ) : ℝ := by
  classical exact if (x ∈ Ioo (0 : ℝ) (1 / 2) ∧ (y ∈ Ioo (0 : ℝ) (1 / 3) ∨
    y ∈ Ioo (2 / 3 : ℝ) 1)) ∨ (x ∈ Ioo (1 / 2 : ℝ) 1 ∧ y ∈ Ioo (1 / 3 : ℝ) (2 / 3)) then 2 else 0
/-- Function-level unfolding of `twoToOneBlockPDF`. -/
lemma twoToOneBlockPDF_def : twoToOneBlockPDF = fun x y ↦ by
    classical exact if (x ∈ Ioo (0 : ℝ) (1 / 2) ∧ (y ∈ Ioo (0 : ℝ) (1 / 3) ∨ y ∈ Ioo (2 / 3 : ℝ) 1))
      ∨ (x ∈ Ioo (1 / 2 : ℝ) 1 ∧ y ∈ Ioo (1 / 3 : ℝ) (2 / 3)) then 2 else 0 := by rfl
/-- Pointwise evaluation of `twoToOneBlockPDF`. -/
@[simp, grind =]
lemma twoToOneBlockPDF_apply (x y : ℝ) : twoToOneBlockPDF x y = by
    classical exact if (x ∈ Ioo (0 : ℝ) (1 / 2) ∧ (y ∈ Ioo (0 : ℝ) (1 / 3) ∨ y ∈ Ioo (2 / 3 : ℝ) 1))
      ∨ (x ∈ Ioo (1 / 2 : ℝ) 1 ∧ y ∈ Ioo (1 / 3 : ℝ) (2 / 3)) then 2 else 0 := by rfl
/-- Planar probability measure associated with `twoToOneBlockPDF`. -/
noncomputable def twoToOneBlockMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (twoToOneBlockPDF p.1 p.2))
/-- Definitional unfolding of `twoToOneBlockMeasure`. -/
lemma twoToOneBlockMeasure_def : twoToOneBlockMeasure =
    volume.withDensity (fun p ↦ ENNReal.ofReal (twoToOneBlockPDF p.1 p.2)) := by rfl
private noncomputable abbrev blockY₁ : Set ℝ := Ioo (0 : ℝ) (1 / 3) ∪ Ioo (2 / 3 : ℝ) 1
private noncomputable abbrev blockY₂ : Set ℝ := Ioo (1 / 3 : ℝ) (2 / 3)
private noncomputable def twoToOneSupport : Set (ℝ × ℝ) :=
  (Ioo (0 : ℝ) (1 / 2) ×ˢ blockY₁) ∪ (Ioo (1 / 2 : ℝ) 1 ×ˢ blockY₂)
private lemma twoToOneBlockPDF_eq_indicator (x y : ℝ) :
    twoToOneBlockPDF x y = twoToOneSupport.indicator (fun _ ↦ (2 : ℝ)) (x, y) := by
  classical rw [twoToOneBlockPDF_apply]; by_cases hp : (x, y) ∈ twoToOneSupport
  · rw [indicator_of_mem hp]; dsimp only [twoToOneSupport, blockY₁, blockY₂] at hp; exact ite_pos hp
  · rw [indicator_of_notMem hp]; dsimp only [twoToOneSupport, blockY₁, blockY₂] at hp
    exact ite_neg hp
private lemma measurableSet_blockY₁ : MeasurableSet blockY₁ :=
  measurableSet_Ioo.union measurableSet_Ioo
private lemma measurableSet_twoToOneSupport : MeasurableSet twoToOneSupport :=
  (measurableSet_Ioo.prod measurableSet_blockY₁).union (measurableSet_Ioo.prod measurableSet_Ioo)
private lemma disjoint_blockX : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
private lemma disjoint_blockY : Disjoint blockY₁ blockY₂ :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1 <;> linarith [h1.2, h1.1, h2.1, h2.2]
private lemma volume_blockY :
    volume blockY₁ = ENNReal.ofReal (2 / 3) ∧ volume.real blockY₁ = 2 / 3 ∧
      volume blockY₂ = ENNReal.ofReal (1 / 3) ∧ volume.real blockY₂ = 1 / 3 := by
  have hv1 : volume blockY₁ = ENNReal.ofReal (2 / 3) := by
    rw [measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
  have hv2 : volume blockY₂ = ENNReal.ofReal (1 / 3) := by rw [Real.volume_Ioo]; congr 1; norm_num
  exact ⟨hv1, by rw [Measure.real_def, hv1, ENNReal.toReal_ofReal (by norm_num)],
    hv2, by rw [Measure.real_def, hv2, ENNReal.toReal_ofReal (by norm_num)]⟩
private lemma measurable_uncurry_twoToOneBlockPDF :
    Measurable (Function.uncurry twoToOneBlockPDF) := by
  rw [show Function.uncurry twoToOneBlockPDF = twoToOneSupport.indicator (fun _ ↦ (2 : ℝ)) from
    funext fun ⟨x, y⟩ ↦ twoToOneBlockPDF_eq_indicator x y]
  exact measurable_const.indicator measurableSet_twoToOneSupport
private lemma twoToOneBlockPDF_nonneg (x y : ℝ) : 0 ≤ twoToOneBlockPDF x y := by
  rw [twoToOneBlockPDF_eq_indicator]; exact indicator_nonneg (fun _ _ ↦ by norm_num) _
/-- `twoToOneBlockMeasure` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_twoToOneBlockMeasure : IsProbabilityMeasure twoToOneBlockMeasure := by
  refine ⟨?_⟩; obtain ⟨hv1, _, hv2, _⟩ := volume_blockY
  have hvol : (volume : Measure (ℝ × ℝ)) twoToOneSupport = ENNReal.ofReal (1 / 2) := by
    rw [twoToOneSupport, measure_union (Set.disjoint_left.mpr fun p hpA hpB ↦ by
        linarith [hpA.1.2, hpB.1.1]) (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, hv1, hv2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hind : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (twoToOneBlockPDF p.1 p.2)) =
      twoToOneSupport.indicator (fun _ ↦ ENNReal.ofReal 2) := funext fun ⟨x, y⟩ ↦ by
    rw [twoToOneBlockPDF_eq_indicator]; by_cases hp : (x, y) ∈ twoToOneSupport <;> simp [hp]
  rw [twoToOneBlockMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    hind, lintegral_indicator measurableSet_twoToOneSupport, setLIntegral_const, hvol,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num
/-- Coordinate projections on `twoToOneBlockMeasure` have joint density `twoToOneBlockPDF`. -/
theorem hasBivariatePDF_twoToOneBlock :
    HasBivariatePDF Prod.fst Prod.snd twoToOneBlockMeasure twoToOneBlockPDF := by
  rw [hasBivariatePDF_iff, Measure.map_id', twoToOneBlockMeasure_def]
  exact ⟨measurable_fst, measurable_snd, measurable_uncurry_twoToOneBlockPDF,
    twoToOneBlockPDF_nonneg, rfl⟩
private lemma right_fiber_twoToOneBlockPDF (x : ℝ) :
    marginalDensityX twoToOneBlockPDF x =
        (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (4 / 3 : ℝ)) x +
          (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (2 / 3 : ℝ)) x ∧
      Integrable (fun y ↦ condPDF twoToOneBlockPDF x y ^ 2) volume ∧
      (∫ y, condPDF twoToOneBlockPDF x y ^ 2) * marginalDensityX twoToOneBlockPDF x =
        (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ)) x +
          (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) x := by
  obtain ⟨hv1, hvr1, hv2, hvr2⟩ := volume_blockY
  have h := rect_fiber_stats disjoint_blockX measurableSet_blockY₁ (hv1 ▸ ENNReal.ofReal_ne_top)
    (by rw [hvr1]; norm_num) measurableSet_Ioo (hv2 ▸ ENNReal.ofReal_ne_top)
    (by rw [hvr2]; norm_num) twoToOneBlockPDF_eq_indicator x
  rwa [hvr1, hvr2, show (2 / 3 : ℝ) * 2 = 4 / 3 by norm_num,
    show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num] at h
private lemma left_fiber_twoToOneBlockPDF (y : ℝ) :
    marginalDensityY twoToOneBlockPDF y =
        blockY₁.indicator (fun _ ↦ (1 : ℝ)) y + blockY₂.indicator (fun _ ↦ (1 : ℝ)) y ∧
      (∫ x, condPDF (fun y' x' ↦ twoToOneBlockPDF x' y') y x ^ 2) *
          marginalDensityX (fun y' x' ↦ twoToOneBlockPDF x' y') y =
        blockY₁.indicator (fun _ ↦ (2 : ℝ)) y + blockY₂.indicator (fun _ ↦ (2 : ℝ)) y := by
  have hvr : volume.real (Ioo (0 : ℝ) (1 / 2)) = 1 / 2 ∧
      volume.real (Ioo (1 / 2 : ℝ) 1) = 1 / 2 :=
    ⟨by rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num,
      by rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num⟩
  have h := rect_fiber_stats (B := Ioo (0 : ℝ) (1 / 2)) (D := Ioo (1 / 2 : ℝ) 1) disjoint_blockY
    measurableSet_Ioo (volume_Ioo_ne_top _ _) (by linarith [hvr.1]) measurableSet_Ioo
    (volume_Ioo_ne_top _ _) (by linarith [hvr.2]) (g := fun y' x' ↦ twoToOneBlockPDF x' y')
    (fun y' x' ↦ by
      rw [twoToOneBlockPDF_eq_indicator]; by_cases h1 : (x', y') ∈ twoToOneSupport
      · rw [indicator_of_mem h1, indicator_of_mem (h1.imp And.symm And.symm)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (by
          rintro (h2 | h2); exacts [h1 (Or.inl h2.symm), h1 (Or.inr h2.symm)])]) y
  rw [hvr.1, hvr.2, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at h
  rw [← marginalDensityX_swap]; exact ⟨h.1, h.2.2⟩
/-- First-coordinate marginal prediction rate `marginalPredRateX twoToOneBlockPDF = 10 / 9`. -/
theorem marginalPredRateX_twoToOneBlockPDF : marginalPredRateX twoToOneBlockPDF = 10 / 9 := by
  rw [marginalPredRateX_def]
  obtain ⟨_, hval⟩ := integral_two_ind (A := Ioo 0 (1 / 2)) (C := Ioo (1 / 2) 1) measurableSet_Ioo
    (volume_Ioo_ne_top _ _) measurableSet_Ioo (volume_Ioo_ne_top _ _) ((4 / 3) ^ 2) ((2 / 3) ^ 2)
    (fun x ↦ marginalDensityX twoToOneBlockPDF x ^ 2) fun x ↦ by
      rw [(right_fiber_twoToOneBlockPDF x).1]; exact sq_add_indicator disjoint_blockX _ _ x
  rw [hval, Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num
/-- Second-coordinate marginal prediction rate `marginalPredRateY twoToOneBlockPDF = 1`. -/
theorem marginalPredRateY_twoToOneBlockPDF : marginalPredRateY twoToOneBlockPDF = 1 := by
  obtain ⟨hv1, hvr1, hv2, hvr2⟩ := volume_blockY; rw [marginalPredRateY_def]
  rw [(integral_two_ind measurableSet_blockY₁ (hv1 ▸ ENNReal.ofReal_ne_top) measurableSet_Ioo
    (hv2 ▸ ENNReal.ofReal_ne_top) (1 ^ 2) (1 ^ 2)
    (fun y ↦ marginalDensityY twoToOneBlockPDF y ^ 2) fun y ↦ by
      rw [(left_fiber_twoToOneBlockPDF y).1]; exact sq_add_indicator disjoint_blockY 1 1 y).2,
    hvr1, hvr2]; norm_num
/-- Forward conditional prediction rate `condPredRate twoToOneBlockPDF = 2`. -/
theorem condPredRate_twoToOneBlockPDF : condPredRate twoToOneBlockPDF = 2 := by
  rw [condPredRate_def, (integral_two_ind (A := Ioo 0 (1 / 2)) (C := Ioo (1 / 2) 1)
    measurableSet_Ioo (volume_Ioo_ne_top _ _) measurableSet_Ioo (volume_Ioo_ne_top _ _) 2 2
    _ fun x ↦ (right_fiber_twoToOneBlockPDF x).2.2).2,
    Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
/-- Swapped conditional prediction rate `condPredRate (fun y x ↦ twoToOneBlockPDF x y) = 2`. -/
theorem condPredRate_swap_twoToOneBlockPDF :
    condPredRate (fun y x ↦ twoToOneBlockPDF x y) = 2 := by
  obtain ⟨hv1, hvr1, hv2, hvr2⟩ := volume_blockY; rw [condPredRate_def]
  rw [(integral_two_ind measurableSet_blockY₁ (hv1 ▸ ENNReal.ofReal_ne_top) measurableSet_Ioo
    (hv2 ▸ ENNReal.ofReal_ne_top) 2 2 _ fun y ↦ (left_fiber_twoToOneBlockPDF y).2).2,
    hvr1, hvr2]; norm_num
/-- Forward predictive dependence `predep twoToOneBlockPDF = 1 / 2`. -/
theorem predep_twoToOneBlockPDF : predep twoToOneBlockPDF = 1 / 2 := by
  rw [predep_def, condPredRate_twoToOneBlockPDF, marginalPredRateY_twoToOneBlockPDF]; norm_num
/-- Swapped predictive dependence `predepSwap twoToOneBlockPDF = 4 / 9`. -/
theorem predepSwap_twoToOneBlockPDF : predepSwap twoToOneBlockPDF = 4 / 9 := by
  rw [predepSwap_def, predep_def, condPredRate_swap_twoToOneBlockPDF,
    marginalPredRateY_swap twoToOneBlockPDF, marginalPredRateX_twoToOneBlockPDF]; norm_num
/-- Strict directional asymmetry `predepSwap < predep` on `twoToOneBlockPDF`. -/
theorem predepSwap_lt_predep_twoToOneBlockPDF :
    predepSwap twoToOneBlockPDF < predep twoToOneBlockPDF := by
  rw [predepSwap_twoToOneBlockPDF, predep_twoToOneBlockPDF]; norm_num
/-- Asymmetry `predep ≠ predepSwap` on `twoToOneBlockPDF`. -/
theorem predep_ne_predepSwap_twoToOneBlockPDF :
    predep twoToOneBlockPDF ≠ predepSwap twoToOneBlockPDF := by
  exact predepSwap_lt_predep_twoToOneBlockPDF.ne'
/-- Extended-real predictive dependence `predepENN twoToOneBlockPDF = ENNReal.ofReal (1 / 2)`. -/
theorem predepENN_twoToOneBlockPDF : predepENN twoToOneBlockPDF = ENNReal.ofReal (1 / 2) := by
  obtain ⟨hv1, _, hv2, _⟩ := volume_blockY
  rw [predepENN_eq_ofReal_predep twoToOneBlockPDF_nonneg
    (integral_two_ind measurableSet_blockY₁ (hv1 ▸ ENNReal.ofReal_ne_top) measurableSet_Ioo
      (hv2 ▸ ENNReal.ofReal_ne_top) (1 ^ 2) (1 ^ 2) _ fun y ↦ by
        rw [(left_fiber_twoToOneBlockPDF y).1]; exact sq_add_indicator disjoint_blockY 1 1 y).1
    (fun x ↦ (right_fiber_twoToOneBlockPDF x).2.1)
    (integral_two_ind (A := Ioo 0 (1 / 2)) (C := Ioo (1 / 2) 1) measurableSet_Ioo
      (volume_Ioo_ne_top _ _) measurableSet_Ioo (volume_Ioo_ne_top _ _) 2 2 _
      fun x ↦ (right_fiber_twoToOneBlockPDF x).2.2).1
    (by rw [condPredRate_twoToOneBlockPDF]; norm_num), predep_twoToOneBlockPDF]
end TwoToOneBlock

/-! ### 2. Quadratic-Gaussian Model -/
section QuadraticGaussian
/-- Joint PDF for $X \sim \mathcal{U}(-1, 1)$, $Y \mid X = x \sim \mathcal{N}(x^2, \sigma^2)$. -/
noncomputable def quadraticGaussianPDF (σ x y : ℝ) : ℝ := by
  classical exact
    if x ∈ Ioo (-1 : ℝ) 1 then (1 / 2 : ℝ) * gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y else 0
/-- Function-level unfolding of `quadraticGaussianPDF`. -/
lemma quadraticGaussianPDF_def (σ : ℝ) : quadraticGaussianPDF σ = fun x y ↦ by
    classical exact if x ∈ Ioo (-1 : ℝ) 1 then
      (1 / 2 : ℝ) * gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y else 0 := by rfl
/-- Pointwise evaluation of `quadraticGaussianPDF`. -/
@[simp, grind =]
lemma quadraticGaussianPDF_apply (σ x y : ℝ) : quadraticGaussianPDF σ x y = by
    classical exact if x ∈ Ioo (-1 : ℝ) 1 then
      (1 / 2 : ℝ) * gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y else 0 := by rfl
/-- Planar probability measure associated with `quadraticGaussianPDF σ`. -/
noncomputable def quadraticGaussianMeasure (σ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (quadraticGaussianPDF σ p.1 p.2))
/-- Definitional unfolding of `quadraticGaussianMeasure`. -/
lemma quadraticGaussianMeasure_def (σ : ℝ) : quadraticGaussianMeasure σ =
    volume.withDensity (fun p ↦ ENNReal.ofReal (quadraticGaussianPDF σ p.1 p.2)) := by rfl
private lemma quadraticGaussianPDF_of_mem {σ x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (y : ℝ) :
    quadraticGaussianPDF σ x y = (1 / 2 : ℝ) * gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y := by
  classical rw [quadraticGaussianPDF_apply]; exact ite_pos hx
private lemma quadraticGaussianPDF_of_notMem {σ x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) (y : ℝ) :
    quadraticGaussianPDF σ x y = 0 := by
  classical rw [quadraticGaussianPDF_apply]; exact ite_neg hx
private lemma toNNReal_sq_pos' {σ : ℝ} (hσ : 0 < σ) : 0 < (σ ^ 2).toNNReal :=
  Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)
private lemma sq_sq_le_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : (x ^ 2) ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg x, show x ^ 2 ≤ 1 by nlinarith [hx.1, hx.2]]
private lemma quadraticGaussianPDF_of_mem_eq {σ x : ℝ} (hσ : 0 < σ) (hx : x ∈ Ioo (-1 : ℝ) 1)
    (y : ℝ) : quadraticGaussianPDF σ x y =
      (2 * √(2 * π) * σ)⁻¹ * Real.exp (-(y - x ^ 2) ^ 2 / (2 * σ ^ 2)) := by
  rw [quadraticGaussianPDF_of_mem hx, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg σ),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, ← mul_assoc]; congr 1; field_simp [hσ.ne']
private lemma measurable_uncurry_quadraticGaussianPDF (σ : ℝ) :
    Measurable (Function.uncurry (quadraticGaussianPDF σ)) := by
  have hbase : Measurable fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * gaussianPDFReal (p.1 ^ 2) (σ ^ 2).toNNReal p.2 := by
    simp_rw [gaussianPDFReal_def]; fun_prop
  rw [show Function.uncurry (quadraticGaussianPDF σ) = (Prod.fst ⁻¹' Ioo (-1 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * gaussianPDFReal (p.1 ^ 2) (σ ^ 2).toNNReal p.2) from
    funext fun ⟨x, y⟩ ↦ by
      simp only [Function.uncurry_apply_pair]; by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · rw [quadraticGaussianPDF_of_mem hx, indicator_of_mem (s := Prod.fst ⁻¹' _) hx]
      · rw [quadraticGaussianPDF_of_notMem hx, indicator_of_notMem (s := Prod.fst ⁻¹' _) hx]]
  exact hbase.indicator (measurableSet_Ioo.preimage measurable_fst)
private lemma quadraticGaussianPDF_nonneg (σ x y : ℝ) : 0 ≤ quadraticGaussianPDF σ x y := by
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [quadraticGaussianPDF_of_mem hx]
    exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ y)
  · rw [quadraticGaussianPDF_of_notMem hx]
private lemma integrable_right_quadraticGaussianPDF (σ x : ℝ) :
    Integrable (quadraticGaussianPDF σ x) volume := by
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · exact (funext (quadraticGaussianPDF_of_mem hx)) ▸ (integrable_gaussianPDFReal _ _).const_mul _
  · exact (funext (quadraticGaussianPDF_of_notMem hx)) ▸ integrable_zero _ _ _
/-- For `0 < σ`, `quadraticGaussianMeasure σ` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_quadraticGaussianMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (quadraticGaussianMeasure σ) := by
  refine ⟨?_⟩; have hmeas := (measurable_uncurry_quadraticGaussianPDF σ).ennreal_ofReal
  rw [quadraticGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, lintegral_prod
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (quadraticGaussianPDF σ p.1 p.2)) hmeas.aemeasurable]
  have hinner : (fun x : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (quadraticGaussianPDF σ x y)) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) := funext fun x ↦ by
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hx]; simp_rw [quadraticGaussianPDF_of_mem hx]
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal _ _).const_mul _)
          (Filter.Eventually.of_forall fun y ↦
            mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ y)),
        integral_const_mul, integral_gaussianPDFReal_eq_one _ (toNNReal_sq_pos' hσ).ne', mul_one]
    · rw [indicator_of_notMem hx]; simp_rw [quadraticGaussianPDF_of_notMem hx, ENNReal.ofReal_zero]
      exact lintegral_zero
  rw [hinner, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num
/-- Projections under `quadraticGaussianMeasure σ` have joint density `quadraticGaussianPDF σ`. -/
theorem hasBivariatePDF_quadraticGaussian (σ : ℝ) :
    HasBivariatePDF Prod.fst Prod.snd (quadraticGaussianMeasure σ) (quadraticGaussianPDF σ) := by
  rw [hasBivariatePDF_iff, Measure.map_id', quadraticGaussianMeasure_def]
  exact ⟨measurable_fst, measurable_snd, measurable_uncurry_quadraticGaussianPDF σ,
    quadraticGaussianPDF_nonneg σ, rfl⟩
/-- For `0 < σ`, `marginalDensityX (quadraticGaussianPDF σ)` is `(Ioo (-1) 1).indicator (1 / 2)`. -/
theorem marginalDensityX_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    marginalDensityX (quadraticGaussianPDF σ) x =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
  rw [marginalDensityX_apply]; by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx]; simp_rw [quadraticGaussianPDF_of_mem hx]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (toNNReal_sq_pos' hσ).ne', mul_one]
  · rw [indicator_of_notMem hx]; simp_rw [quadraticGaussianPDF_of_notMem hx]
    exact integral_zero ℝ ℝ
/-- For `0 < σ`, `marginalPredRateX (quadraticGaussianPDF σ) = 1 / 2`. -/
theorem marginalPredRateX_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    marginalPredRateX (quadraticGaussianPDF σ) = 1 / 2 := by
  rw [marginalPredRateX_def, show (fun x ↦ marginalDensityX (quadraticGaussianPDF σ) x ^ 2) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) from funext fun x ↦ by
    rw [marginalDensityX_quadraticGaussianPDF hσ]
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1 <;> norm_num [hx],
    integral_indicator_Ioo (by norm_num)]; norm_num
/-- For `0 < σ`, `condPDF (quadraticGaussianPDF σ) x` is `gaussianPDFReal` on `(-1, 1)`. -/
theorem condPDF_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    condPDF (quadraticGaussianPDF σ) x y =
      (Ioo (-1 : ℝ) 1).indicator (fun x' ↦ gaussianPDFReal (x' ^ 2) (σ ^ 2).toNNReal y) x := by
  have hmx : ∫ t, quadraticGaussianPDF σ x t = (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) x :=
    by rw [← marginalDensityX_apply, marginalDensityX_quadraticGaussianPDF hσ]
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx] at hmx ⊢
    rw [condPDF_of_integrable_of_integral_ne_zero (integrable_right_quadraticGaussianPDF σ x)
      (by rw [hmx]; norm_num), hmx, quadraticGaussianPDF_of_mem hx]; ring
  · rw [indicator_of_notMem hx] at hmx ⊢; exact condPDF_of_integral_eq_zero hmx y
private lemma condPredRate_quadraticGaussianPDF_integrand_eq {σ : ℝ} (hσ : 0 < σ) :
    (fun x ↦ (∫ y, condPDF (quadraticGaussianPDF σ) x y ^ 2) *
      marginalDensityX (quadraticGaussianPDF σ) x) =
      (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ) * (2 * σ * √π)⁻¹) := funext fun x ↦ by
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx, marginalDensityX_quadraticGaussianPDF hσ, indicator_of_mem hx,
      show (fun y ↦ condPDF (quadraticGaussianPDF σ) x y ^ 2) =
        fun y ↦ gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y ^ 2 from
        funext fun y ↦ by rw [condPDF_quadraticGaussianPDF hσ, indicator_of_mem hx],
      integral_gaussianPDFReal_sq _ (toNNReal_sq_pos' hσ), Real.coe_toNNReal _ (sq_nonneg σ),
      Real.sqrt_mul pi_pos.le, Real.sqrt_sq hσ.le]; ring
  · rw [indicator_of_notMem hx, marginalDensityX_quadraticGaussianPDF hσ,
      indicator_of_notMem hx, mul_zero]
/-- For `0 < σ`, `condPredRate (quadraticGaussianPDF σ) = (2 * σ * √π)⁻¹`. -/
theorem condPredRate_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    condPredRate (quadraticGaussianPDF σ) = (2 * σ * √π)⁻¹ := by
  rw [condPredRate_def, condPredRate_quadraticGaussianPDF_integrand_eq hσ,
    integral_indicator_Ioo (by norm_num)]; ring

private lemma quadraticGaussianPDF_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    quadraticGaussianPDF σ x y ≤ (2 * √(2 * π) * σ)⁻¹ := by
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [quadraticGaussianPDF_of_mem_eq hσ hx]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  · rw [quadraticGaussianPDF_of_notMem hx]; positivity
private lemma quadraticGaussianPDF_ge_of_abs_le {σ x y : ℝ} (hσ : 0 < σ)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : |y - x ^ 2| ≤ σ) :
    (2 * √(2 * π) * σ)⁻¹ * Real.exp (-1 / 2) ≤ quadraticGaussianPDF σ x y := by
  rw [quadraticGaussianPDF_of_mem_eq hσ hx]
  have hsq : (y - x ^ 2) ^ 2 ≤ σ ^ 2 := sq_abs (y - x ^ 2) ▸ pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hexp : (-1 / 2 : ℝ) ≤ -(y - x ^ 2) ^ 2 / (2 * σ ^ 2) :=
    (show (-1 / 2 : ℝ) = -σ ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']).trans_le
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
  gcongr
private lemma integrable_left_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Integrable (fun x ↦ quadraticGaussianPDF σ x y) volume := by
  refine (integrable_indicator_Ioo (-1) 1 (2 * √(2 * π) * σ)⁻¹).mono'
    (meas_slice_left (measurable_uncurry_quadraticGaussianPDF σ) y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (quadraticGaussianPDF_nonneg σ x y)]; by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx]; exact quadraticGaussianPDF_le hσ x y
  · rw [indicator_of_notMem hx, quadraticGaussianPDF_of_notMem hx]
private lemma integrable_left_quadraticGaussianPDF_sq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Integrable (fun x ↦ quadraticGaussianPDF σ x y ^ 2) volume :=
  ((integrable_left_quadraticGaussianPDF hσ y).const_mul (2 * √(2 * π) * σ)⁻¹).mono'
    ((meas_slice_left (measurable_uncurry_quadraticGaussianPDF σ) y).pow_const
      2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (quadraticGaussianPDF_le hσ x y)
        (quadraticGaussianPDF_nonneg σ x y))
private lemma marginalDensityY_quadraticGaussianPDF_le {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    marginalDensityY (quadraticGaussianPDF σ) y ≤ (√(2 * π) * σ)⁻¹ := by
  rw [marginalDensityY_apply]
  refine (integral_mono (integrable_left_quadraticGaussianPDF hσ y)
    (integrable_indicator_Ioo (-1) 1 (2 * √(2 * π) * σ)⁻¹) fun x ↦ ?_).trans_eq
    (by rw [integral_indicator_Ioo (by norm_num)]; field_simp [hσ.ne']; ring)
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx]; exact quadraticGaussianPDF_le hσ x y
  · rw [indicator_of_notMem hx, quadraticGaussianPDF_of_notMem hx]
private lemma marginalDensityY_quadraticGaussianPDF_ge {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (√(2 * π) * σ)⁻¹ * Real.exp (-((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2)) ≤
      marginalDensityY (quadraticGaussianPDF σ) y := by
  let c : ℝ := (2 * √(2 * π) * σ)⁻¹ * Real.exp (-((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2))
  have hlow : ∀ x ∈ Ioo (-1 : ℝ) 1, c ≤ quadraticGaussianPDF σ x y := fun x hx ↦ by
    rw [quadraticGaussianPDF_of_mem_eq hσ hx]
    have hexp_le : -((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2) ≤ -(y - x ^ 2) ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (y / 2 + 2 * x ^ 2), sq_sq_le_one hx]) (by positivity)
    dsimp [c]; gcongr
  rw [marginalDensityY_apply]
  have hb := set_lower_bound_integral measurableSet_Ioo (volume_Ioo_ne_top _ _)
    (integrable_left_quadraticGaussianPDF hσ y) (fun x ↦ quadraticGaussianPDF_nonneg σ x y) hlow
  rw [Real.volume_real_Ioo_of_le (by norm_num)] at hb
  exact le_trans (by dsimp [c]; field_simp [hσ.ne']; ring_nf; exact le_rfl) hb

/-- For `0 < σ`, `marginalDensityY (quadraticGaussianPDF σ) y` is strictly positive for all `y`. -/
theorem marginalDensityY_quadraticGaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    0 < marginalDensityY (quadraticGaussianPDF σ) y := by
  exact lt_of_lt_of_le (by positivity) (marginalDensityY_quadraticGaussianPDF_ge hσ y)
/-- For `0 < σ`, `y ↦ marginalDensityY (quadraticGaussianPDF σ) y ^ 2` is Lebesgue integrable. -/
theorem integrable_marginalDensityY_quadraticGaussianPDF_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y ↦ marginalDensityY (quadraticGaussianPDF σ) y ^ 2) volume := by
  have _ := isProbabilityMeasure_quadraticGaussianMeasure hσ
  have hm_int := HasBivariatePDF.integrable_marginalDensityY (hasBivariatePDF_quadraticGaussian σ)
  refine (hm_int.const_mul (√(2 * π) * σ)⁻¹).mono' (hm_int.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (marginalDensityY_quadraticGaussianPDF_le hσ y)
    (marginalDensityY_nonneg (quadraticGaussianPDF_nonneg σ) y)
/-- For `0 < σ`, `marginalPredRateY (quadraticGaussianPDF σ)` is strictly positive. -/
theorem marginalPredRateY_quadraticGaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < marginalPredRateY (quadraticGaussianPDF σ) := by
  rw [marginalPredRateY_def]
  exact integral_pos_of_pos_on_Ioo (fun _ ↦ sq_nonneg _)
    (integrable_marginalDensityY_quadraticGaussianPDF_sq hσ)
    fun y _ ↦ sq_pos_of_pos (marginalDensityY_quadraticGaussianPDF_pos hσ y)
private lemma condPredRate_swap_integrand_eq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (∫ x, condPDF (fun y' x' ↦ quadraticGaussianPDF σ x' y') y x ^ 2) *
        marginalDensityX (fun y' x' ↦ quadraticGaussianPDF σ x' y') y =
      (∫ x, quadraticGaussianPDF σ x y ^ 2) / marginalDensityY (quadraticGaussianPDF σ) y := by
  have hpos := marginalDensityY_quadraticGaussianPDF_pos hσ y
  have hne : ∫ t, quadraticGaussianPDF σ t y ≠ 0 := by rw [← marginalDensityY_apply]; exact hpos.ne'
  rw [marginalDensityX_swap, show (fun x ↦
        condPDF (fun y' x' ↦ quadraticGaussianPDF σ x' y') y x ^ 2) =
      fun x ↦ (marginalDensityY (quadraticGaussianPDF σ) y ^ 2)⁻¹ *
        quadraticGaussianPDF σ x y ^ 2 from funext fun x ↦ by
      rw [condPDF_of_integrable_of_integral_ne_zero (integrable_left_quadraticGaussianPDF hσ y) hne,
        ← marginalDensityY_apply]; field_simp [hpos.ne'],
    integral_const_mul]; field_simp [hpos.ne']

/-- For `0 < σ`, the outer integrand of `condPredRate (fun y x ↦ quadraticGaussianPDF σ x y)` is
Lebesgue integrable. -/
theorem integrable_condPredRate_swap_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y ↦
      (∫ x, condPDF (fun y' x' ↦ quadraticGaussianPDF σ x' y') y x ^ 2) *
        marginalDensityX (fun y' x' ↦ quadraticGaussianPDF σ x' y') y) volume := by
  let M : ℝ := (2 * √(2 * π) * σ)⁻¹
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hm := measurable_uncurry_quadraticGaussianPDF σ
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (8 * σ ^ 2)⁻¹)).const_mul
    (M * Real.exp (11 / (2 * σ ^ 2)))).mono'
    (by rw [funext (condPredRate_swap_integrand_eq hσ), marginalDensityY_def]
        exact ((hm.pow_const 2).stronglyMeasurable.integral_prod_left.div
          hm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (marginalDensityX_nonneg (fun y' x' ↦ quadraticGaussianPDF_nonneg σ x' y') y)),
    condPredRate_swap_integrand_eq hσ, mul_assoc, ← Real.exp_add]
  let b : ℝ := M ^ 2 * Real.exp (-((3 / 4 : ℝ) * y ^ 2 - 3) / σ ^ 2)
  have hnum_le : (∫ x, quadraticGaussianPDF σ x y ^ 2) ≤ 2 * b := by
    refine (integral_mono (integrable_left_quadraticGaussianPDF_sq hσ y)
      (integrable_indicator_Ioo (-1) 1 b) fun x ↦ ?_).trans_eq
      (by rw [integral_indicator_Ioo (by norm_num)]; ring)
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hx, quadraticGaussianPDF_of_mem_eq hσ hx, mul_pow, ← Real.exp_nat_mul]
      push_cast
      have hexp : (2 : ℝ) * (-(y - x ^ 2) ^ 2 / (2 * σ ^ 2)) ≤
          -((3 / 4 : ℝ) * y ^ 2 - 3) / σ ^ 2 := by
        rw [show (2 : ℝ) * (-(y - x ^ 2) ^ 2 / (2 * σ ^ 2)) = -(y - x ^ 2) ^ 2 / σ ^ 2 by
          field_simp [hσ.ne']]
        exact div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (y / 2 - 2 * x ^ 2), sq_sq_le_one hx]) (sq_nonneg σ)
      dsimp [M, b]; gcongr
    · rw [indicator_of_notMem hx, quadraticGaussianPDF_of_notMem hx, sq, mul_zero]
  have hden_ge : 2 * M * Real.exp (-((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2)) ≤
      marginalDensityY (quadraticGaussianPDF σ) y :=
    (show 2 * M = (√(2 * π) * σ)⁻¹ by dsimp [M]; field_simp [hσ.ne']).symm ▸
      marginalDensityY_quadraticGaussianPDF_ge hσ y
  refine (div_le_div₀ (by dsimp [b]; positivity) hnum_le (by positivity) hden_ge).trans_eq ?_
  dsimp [b]
  rw [show 2 * (M ^ 2 * Real.exp (-((3 / 4 : ℝ) * y ^ 2 - 3) / σ ^ 2)) /
      (2 * M * Real.exp (-((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2))) =
      M * (Real.exp (-((3 / 4 : ℝ) * y ^ 2 - 3) / σ ^ 2) /
        Real.exp (-((5 / 4 : ℝ) * y ^ 2 + 5) / (2 * σ ^ 2))) by field_simp [hM_pos.ne'],
    ← Real.exp_sub]; congr 2; field_simp [hσ.ne']; ring
/-- For `0 < σ`, `condPredRate (fun y x ↦ quadraticGaussianPDF σ x y)` is strictly positive. -/
theorem condPredRate_swap_quadraticGaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < condPredRate (fun y x ↦ quadraticGaussianPDF σ x y) := by
  rw [condPredRate_def]
  refine integral_pos_of_pos_on_Ioo
    (fun y ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (marginalDensityX_nonneg (fun y' x' ↦ quadraticGaussianPDF_nonneg σ x' y') y))
    (integrable_condPredRate_swap_quadraticGaussianPDF hσ) fun y _ ↦ ?_
  rw [condPredRate_swap_integrand_eq hσ y]
  refine div_pos (integral_pos_of_pos_on_Ioo (fun _ ↦ sq_nonneg _)
    (integrable_left_quadraticGaussianPDF_sq hσ y) fun x hx ↦ sq_pos_of_pos ?_)
    (marginalDensityY_quadraticGaussianPDF_pos hσ y)
  rw [quadraticGaussianPDF_of_mem hx]
  exact mul_pos (by norm_num) (gaussianPDFReal_pos _ _ y (toNNReal_sq_pos' hσ).ne')

private lemma slice_band_ge {σ y : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hy : y ∈ Icc σ (1 / 2)) :
    σ / (3 * √y) ≤ √(y + σ) - √y ∧ ∀ x ∈ Icc (√y) (√(y + σ)),
      (2 * √(2 * π) * σ)⁻¹ * Real.exp (-1 / 2) ≤ quadraticGaussianPDF σ x y := by
  rcases hy with ⟨hy1, hy2⟩; have hy_pos : 0 < y := hσ.trans_le hy1
  refine ⟨?_, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  · have h4 : √(y + σ) ≤ 2 * √y := Real.sqrt_sq (by positivity : 0 ≤ 2 * √y) ▸
      Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hy_pos.le]; linarith)
    have hprod : (√(y + σ) - √y) * (√(y + σ) + √y) = σ := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y + σ), Real.sq_sqrt hy_pos.le]
    rw [div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hy_pos))]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : √(y + σ) + √y ≤ 3 * √y)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : y ≤ y + σ)))]
  · have hx_sq1 : y ≤ x ^ 2 := by
      simpa [Real.sq_sqrt hy_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg y) hx1 2
    have hx_sq2 : x ^ 2 ≤ y + σ := by
      simpa [Real.sq_sqrt (by positivity : 0 ≤ y + σ)] using
        pow_le_pow_left₀ ((Real.sqrt_nonneg y).trans hx1) hx2 2
    exact quadraticGaussianPDF_ge_of_abs_le hσ
      ⟨by linarith [Real.sqrt_nonneg y],
        hx2.trans_lt (Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith))⟩
      (abs_le.mpr ⟨by linarith, by linarith⟩)
private lemma marginalDensityY_le_two_of_ge {σ y : ℝ} (hσ : 0 < σ) (hy : 1 / 4 ≤ y) :
    marginalDensityY (quadraticGaussianPDF σ) y ≤ 2 := by
  have hy0 : 0 ≤ y := by linarith
  have hsy : 1 / 2 ≤ √y := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
    Real.sqrt_le_sqrt (by linarith : (1 / 2 : ℝ) ^ 2 ≤ y)
  let v : ℝ≥0 := (4 * σ ^ 2).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  have hg_eq (m x : ℝ) : gaussianPDFReal m v x =
      (2 * √(2 * π) * σ)⁻¹ * Real.exp (-(x - m) ^ 2 / (8 * σ ^ 2)) := by
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity),
      show 2 * π * (4 * σ ^ 2) = (2 * √(2 * π) * σ) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_sq (by positivity), show 2 * (4 * σ ^ 2) = 8 * σ ^ 2 by ring]
  have hi1 := integrable_gaussianPDFReal (√y) v; have hi2 := integrable_gaussianPDFReal (-√y) v
  rw [marginalDensityY_apply]
  refine (integral_mono (integrable_left_quadraticGaussianPDF hσ y)
    (hi1.add hi2) fun x ↦ ?_).trans_eq <| by
    simp only [Pi.add_apply]; rw [integral_add hi1 hi2, integral_gaussianPDFReal_eq_one _ hv.ne',
      integral_gaussianPDFReal_eq_one _ hv.ne']; norm_num
  simp only [Pi.add_apply]; by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [quadraticGaussianPDF_of_mem_eq hσ hx]
    have hsq : (|x| - √y) ^ 2 ≤ 4 * (y - x ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (|x| - √y), show 1 ≤ 4 * (√y + |x|) ^ 2 by nlinarith [abs_nonneg x],
        show (y - x ^ 2) ^ 2 = (|x| - √y) ^ 2 * (√y + |x|) ^ 2 by
          nlinarith [Real.sq_sqrt hy0, sq_abs x]]
    have hexp : -(y - x ^ 2) ^ 2 / (2 * σ ^ 2) ≤ -(|x| - √y) ^ 2 / (8 * σ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hle_abs : (2 * √(2 * π) * σ)⁻¹ * Real.exp (-(y - x ^ 2) ^ 2 / (2 * σ ^ 2)) ≤
        gaussianPDFReal (√y) v |x| := by rw [hg_eq]; gcongr
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hle_abs
      exact hle_abs.trans (le_add_of_nonneg_right (gaussianPDFReal_nonneg _ _ x))
    · rw [abs_of_neg (not_le.mp hx0), hg_eq, show (-x - √y) ^ 2 = (x - -√y) ^ 2 by ring,
        ← hg_eq (-√y)] at hle_abs
      exact hle_abs.trans (le_add_of_nonneg_left (gaussianPDFReal_nonneg _ _ x))
  · rw [quadraticGaussianPDF_of_notMem hx]
    exact add_nonneg (gaussianPDFReal_nonneg _ _ x) (gaussianPDFReal_nonneg _ _ x)

/-- Order-$\sigma^{-1}$ lower bound on `condPredRate (fun y x ↦ quadraticGaussianPDF σ x y)`. -/
theorem condPredRate_swap_quadraticGaussianPDF_ge {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) :
    Real.exp (-1 / 2) ^ 2 / (192 * π * σ) ≤
      condPredRate (fun y x ↦ quadraticGaussianPDF σ x y) := by
  have hlow : ∀ y ∈ Icc (1 / 4 : ℝ) (1 / 2), Real.exp (-1 / 2) ^ 2 / (48 * π * σ) ≤
      (∫ x, condPDF (fun y' x' ↦ quadraticGaussianPDF σ x' y') y x ^ 2) *
        marginalDensityX (fun y' x' ↦ quadraticGaussianPDF σ x' y') y := fun y ⟨hy1, hy2⟩ ↦ by
    obtain ⟨hlen, hpt⟩ := slice_band_ge hσ hσ4 ⟨hσ4.trans hy1, hy2⟩
    have hsy_le : √y ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    have hlen' : σ / 3 ≤ √(y + σ) - √y := (div_le_div_of_nonneg_left hσ.le
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) (by linarith)).trans hlen
    have hb := icc_lower_bound_integral (Real.sqrt_le_sqrt (by linarith))
      (integrable_left_quadraticGaussianPDF_sq hσ y) (fun _ ↦ sq_nonneg _) fun x hx ↦
        pow_le_pow_left₀ (by positivity) (hpt x hx) 2
    have hnum : Real.exp (-1 / 2) ^ 2 / (24 * π * σ) ≤ ∫ x, quadraticGaussianPDF σ x y ^ 2 :=
      (show Real.exp (-1 / 2) ^ 2 / (24 * π * σ) =
          (σ / 3) * ((2 * √(2 * π) * σ)⁻¹ * Real.exp (-1 / 2)) ^ 2 by
        rw [mul_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hσ.ne']; ring).trans_le
        ((mul_le_mul_of_nonneg_right hlen' (sq_nonneg _)).trans hb)
    rw [condPredRate_swap_integrand_eq hσ y]
    exact (by ring : Real.exp (-1 / 2) ^ 2 / (48 * π * σ) =
        (Real.exp (-1 / 2) ^ 2 / (24 * π * σ)) / 2).trans_le
      (div_le_div₀ (by positivity) hnum (marginalDensityY_quadraticGaussianPDF_pos hσ y)
        (marginalDensityY_le_two_of_ge hσ hy1))
  rw [condPredRate_def]
  exact (by ring_nf; exact le_rfl : Real.exp (-1 / 2) ^ 2 / (192 * π * σ) ≤
      (1 / 2 - 1 / 4) * (Real.exp (-1 / 2) ^ 2 / (48 * π * σ))).trans
    (icc_lower_bound_integral (by norm_num) (integrable_condPredRate_swap_quadraticGaussianPDF hσ)
      (fun y ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (marginalDensityX_nonneg (fun y' x' ↦ quadraticGaussianPDF_nonneg σ x' y') y)) hlow)
/-- Logarithmic lower bound on `marginalPredRateY (quadraticGaussianPDF σ)` for `0 < σ ≤ 1 / 4`. -/
theorem marginalPredRateY_quadraticGaussianPDF_ge_log {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) :
    (Real.exp (-1 / 2) / (6 * √(2 * π))) ^ 2 * Real.log (1 / (2 * σ)) ≤
      marginalPredRateY (quadraticGaussianPDF σ) := by
  let c₁ : ℝ := Real.exp (-1 / 2) / (6 * √(2 * π))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hsq_ge : ∀ y ∈ Icc σ (1 / 2 : ℝ),
      c₁ ^ 2 * y⁻¹ ≤ marginalDensityY (quadraticGaussianPDF σ) y ^ 2 := fun y hy ↦ by
    have hy_pos : 0 < y := hσ.trans_le hy.1
    obtain ⟨hlen, hpt⟩ := slice_band_ge hσ hσ4 hy
    have hb := icc_lower_bound_integral (Real.sqrt_le_sqrt (by linarith [hy.1]))
      (integrable_left_quadraticGaussianPDF hσ y) (fun x ↦ quadraticGaussianPDF_nonneg σ x y) hpt
    have hm_ge : c₁ / √y ≤ marginalDensityY (quadraticGaussianPDF σ) y := by
      rw [marginalDensityY_apply]
      exact (show c₁ / √y = σ / (3 * √y) * ((2 * √(2 * π) * σ)⁻¹ * Real.exp (-1 / 2)) by
        dsimp [c₁]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hy_pos).ne']; ring).trans_le
        ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans hb)
    have h1 := pow_le_pow_left₀ (div_nonneg hc₁_pos.le (Real.sqrt_nonneg y)) hm_ge 2
    rwa [div_pow, Real.sq_sqrt hy_pos.le, div_eq_mul_inv] at h1
  have hint_inv : IntegrableOn (fun y : ℝ ↦ c₁ ^ 2 * y⁻¹) (Icc σ (1 / 2)) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      (continuousOn_const.mul (continuousOn_id.inv₀ fun y hy ↦ (hσ.trans_le hy.1).ne'))
  have hint_sq := integrable_marginalDensityY_quadraticGaussianPDF_sq hσ
  rw [marginalPredRateY_def]
  calc c₁ ^ 2 * Real.log (1 / (2 * σ)) = ∫ y in Icc σ (1 / 2 : ℝ), c₁ ^ 2 * y⁻¹ := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
            integral_inv_of_pos hσ (by norm_num)]; congr 2; ring
    _ ≤ ∫ y in Icc σ (1 / 2 : ℝ), marginalDensityY (quadraticGaussianPDF σ) y ^ 2 :=
          setIntegral_mono_on hint_inv hint_sq.integrableOn measurableSet_Icc hsq_ge
    _ ≤ ∫ y, marginalDensityY (quadraticGaussianPDF σ) y ^ 2 :=
          setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
/-- Positive threshold below which `quadraticGaussianPDF σ` satisfies `predep < predepSwap`. -/
noncomputable def quadraticGaussianThreshold : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((96 * π / Real.exp (-1 / 2) ^ 2) /
    (2 * √π * (Real.exp (-1 / 2) / (6 * √(2 * π))) ^ 2) + 2))
/-- Definitional unfolding of `quadraticGaussianThreshold`. -/
lemma quadraticGaussianThreshold_def : quadraticGaussianThreshold =
    (1 / 2 : ℝ) * Real.exp (-((96 * π / Real.exp (-1 / 2) ^ 2) /
      (2 * √π * (Real.exp (-1 / 2) / (6 * √(2 * π))) ^ 2) + 2)) := by rfl
/-- `quadraticGaussianThreshold` is strictly positive. -/
theorem quadraticGaussianThreshold_pos : 0 < quadraticGaussianThreshold := by
  rw [quadraticGaussianThreshold_def]; positivity
/-- For `0 < σ < quadraticGaussianThreshold`, `predep < predepSwap` on `quadraticGaussianPDF σ`. -/
theorem predep_lt_predepSwap_quadraticGaussianPDF_of_lt {σ : ℝ} (hσ : 0 < σ)
    (hlt : σ < quadraticGaussianThreshold) :
    predep (quadraticGaussianPDF σ) < predepSwap (quadraticGaussianPDF σ) := by
  let e₂ : ℝ := Real.exp (-1 / 2) ^ 2; let c₁ : ℝ := Real.exp (-1 / 2) / (6 * √(2 * π))
  have he₂_pos : 0 < e₂ := by dsimp [e₂]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let K : ℝ := (96 * π / e₂) / (2 * √π * c₁ ^ 2) + 2
  have hK_gt2 : 2 < K := by
    dsimp [K]; linarith [show 0 < (96 * π / e₂) / (2 * √π * c₁ ^ 2) by positivity]
  have hlt_exp : 2 * σ < Real.exp (-K) := by
    rw [quadraticGaussianThreshold_def] at hlt; linarith [show σ < 1 / 2 * Real.exp (-K) from hlt]
  have hσ4 : σ ≤ 1 / 4 := by
    linarith [Real.exp_neg K ▸ inv_eq_one_div (Real.exp K) ▸ one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp K] : 2 ≤ Real.exp K)]
  have hcoef_lt : 96 * π / e₂ < 2 * √π * c₁ ^ 2 * Real.log (1 / (2 * σ)) := by
    have hk := (Real.log_exp K).symm.trans_lt <| Real.log_lt_log (Real.exp_pos K) <|
      (lt_div_iff₀ (by positivity)).mpr <| mul_comm (Real.exp K) (2 * σ) ▸
        (mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos K)).trans_eq
          (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hlog_gt : (96 * π / e₂) / (2 * √π * c₁ ^ 2) < Real.log (1 / (2 * σ)) := by
      dsimp [K] at hk; linarith
    rw [div_lt_iff₀ (by positivity : 0 < 2 * √π * c₁ ^ 2)] at hlog_gt; linarith
  have hrat_swap_le : marginalPredRateX (quadraticGaussianPDF σ) /
      condPredRate (fun y x ↦ quadraticGaussianPDF σ x y) ≤ 96 * π / e₂ * σ := by
    rw [marginalPredRateX_quadraticGaussianPDF hσ]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (condPredRate_swap_quadraticGaussianPDF_ge hσ hσ4)).trans_eq
      (by rw [div_div_eq_mul_div]; ring)
  have hrat_fwd_ge : 2 * √π * c₁ ^ 2 * Real.log (1 / (2 * σ)) * σ ≤
      marginalPredRateY (quadraticGaussianPDF σ) / condPredRate (quadraticGaussianPDF σ) := by
    rw [condPredRate_quadraticGaussianPDF hσ, div_inv_eq_mul]
    exact (by ring : 2 * √π * c₁ ^ 2 * Real.log (1 / (2 * σ)) * σ =
      c₁ ^ 2 * Real.log (1 / (2 * σ)) * (2 * σ * √π)).trans_le
      (mul_le_mul_of_nonneg_right
        (marginalPredRateY_quadraticGaussianPDF_ge_log hσ hσ4) (by positivity))
  have hrat_lt := hrat_swap_le.trans_lt ((mul_lt_mul_of_pos_right hcoef_lt hσ).trans_le hrat_fwd_ge)
  rw [predep_eq_one_sub (by rw [condPredRate_quadraticGaussianPDF hσ]; positivity), predepSwap_def,
    predep_eq_one_sub (condPredRate_swap_quadraticGaussianPDF_pos hσ).ne',
    marginalPredRateY_swap (quadraticGaussianPDF σ)]; linarith
/-- Eventually as `σ → 0⁺`, `predep < predepSwap` on `quadraticGaussianPDF σ`. -/
theorem eventually_predep_lt_predepSwap_quadraticGaussianPDF :
    ∀ᶠ σ in nhdsWithin (0 : ℝ) (Ioi 0),
      predep (quadraticGaussianPDF σ) < predepSwap (quadraticGaussianPDF σ) := by
  filter_upwards [Ioo_mem_nhdsGT quadraticGaussianThreshold_pos] with σ hσ
  exact predep_lt_predepSwap_quadraticGaussianPDF_of_lt hσ.1 hσ.2
/-- Explicit positive noise parameter `quadraticGaussianThreshold / 2`. -/
noncomputable def quadraticGaussianWitness : ℝ := quadraticGaussianThreshold / 2
/-- Definitional unfolding of `quadraticGaussianWitness`. -/
lemma quadraticGaussianWitness_def : quadraticGaussianWitness = quadraticGaussianThreshold / 2 := by
  rfl
/-- `quadraticGaussianWitness` is positive and exhibits `predep < predepSwap` (`predep ≠ ...`). -/
theorem predep_lt_predepSwap_quadraticGaussianWitness :
    0 < quadraticGaussianWitness ∧ predep (quadraticGaussianPDF quadraticGaussianWitness) <
        predepSwap (quadraticGaussianPDF quadraticGaussianWitness) ∧
      predep (quadraticGaussianPDF quadraticGaussianWitness) ≠
        predepSwap (quadraticGaussianPDF quadraticGaussianWitness) := by
  have hw : 0 < quadraticGaussianWitness ∧ quadraticGaussianWitness < quadraticGaussianThreshold :=
    ⟨by rw [quadraticGaussianWitness_def]; linarith [quadraticGaussianThreshold_pos],
      by rw [quadraticGaussianWitness_def]; linarith [quadraticGaussianThreshold_pos]⟩
  exact ⟨hw.1, predep_lt_predepSwap_quadraticGaussianPDF_of_lt hw.1 hw.2,
    (predep_lt_predepSwap_quadraticGaussianPDF_of_lt hw.1 hw.2).ne⟩
/-- Existence of `σ > 0` for which `quadraticGaussianPDF σ` satisfies `predep < predepSwap`. -/
theorem exists_pos_predep_lt_predepSwap_quadraticGaussianPDF :
    ∃ σ > 0, predep (quadraticGaussianPDF σ) < predepSwap (quadraticGaussianPDF σ) ∧
      predep (quadraticGaussianPDF σ) ≠ predepSwap (quadraticGaussianPDF σ) := by
  exact ⟨quadraticGaussianWitness, predep_lt_predepSwap_quadraticGaussianWitness.1,
    predep_lt_predepSwap_quadraticGaussianWitness.2⟩
/-- For `0 < σ`, `predepENN (quadraticGaussianPDF σ) = ENNReal.ofReal (predep ...)`. -/
theorem predepENN_quadraticGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    predepENN (quadraticGaussianPDF σ) = ENNReal.ofReal (predep (quadraticGaussianPDF σ)) := by
  refine predepENN_eq_ofReal_predep (quadraticGaussianPDF_nonneg σ)
    (integrable_marginalDensityY_quadraticGaussianPDF_sq hσ) (fun x ↦ ?_) ?_
    (by rw [condPredRate_quadraticGaussianPDF hσ]; positivity)
  · by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · exact (show (fun y ↦ condPDF (quadraticGaussianPDF σ) x y ^ 2) =
          fun y ↦ gaussianPDFReal (x ^ 2) (σ ^ 2).toNNReal y ^ 2 from
        funext fun y ↦ by rw [condPDF_quadraticGaussianPDF hσ, indicator_of_mem hx]) ▸
        integrable_gaussianPDFReal_sq _ (toNNReal_sq_pos' hσ)
    · exact (show (fun y ↦ condPDF (quadraticGaussianPDF σ) x y ^ 2) = fun _ ↦ 0 from
        funext fun y ↦ by
          rw [condPDF_quadraticGaussianPDF hσ, indicator_of_notMem hx, sq, mul_zero]) ▸
        integrable_zero _ _ _
  · rw [condPredRate_quadraticGaussianPDF_integrand_eq hσ]; exact integrable_indicator_Ioo (-1) 1 _
end QuadraticGaussian
end Papers.arxiv_2501_10815
end
