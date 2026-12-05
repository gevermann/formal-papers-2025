module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2508_00893.Defs

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Limiting Spectral Moments, Parseval Identity, and McDiarmid Concentration for SGBM

Formalization of Section 3 of *Multi-Community Spectral Clustering for
Geometric Graphs* (`arXiv:2508.00893v1`):

1. **Riemann–Lebesgue lemma on `UnitAddTorus (Fin d)`** (`main.tex:407, 761`): `L^2` Parseval
   summability and `cofinite` decay `realFourierCoeff f z → 0`.
2. **Torus convolution, Lemma 3.1, and Parseval moment identity**
   (`main.tex:527-530, 564-570`): cyclic torus integrals equal iterated convolutions at `0` and,
   for `m ≥ 2`, equal the Fourier product series without pointwise Fourier inversion.
3. **Trace-walk formula and Lemma 3.2** (`main.tex:496-505, 636-639`): `trace_pow_eq_sum_walk` and
   matrix / undirected-graph trace Lipschitz bounds in `hammingDist`.
4. **McDiarmid concentration and Borel–Cantelli**
   (`main.tex:598-754`): Statements 3.1 and 3.2, joint tail bounds, convergence in probability,
   and Borel–Cantelli summability.
-/

public section

namespace Papers.arxiv_2508_00893

open Filter MeasureTheory ProbabilityTheory Matrix UnitAddTorus
open scoped ComplexConjugate ENNReal NNReal

/-! ### 1. Riemann–Lebesgue Lemma on `UnitAddTorus (Fin d)` -/

section RiemannLebesgue

private lemma mFourierCoeff_toLp_haar {d : ℕ} {g : UnitAddTorus (Fin d) → ℂ}
    (hg : MemLp g 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle)) (z : Fin d → ℤ) :
    mFourierCoeff (hg.toLp g : UnitAddTorus (Fin d) → ℂ) z = mFourierCoeff g z := by
  simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact integral_congr_ae (by filter_upwards [hg.coeFn_toLp] with x hx; rw [hx])

private lemma hasSum_mFourierCoeff_mul_conj_vol {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hg : MemLp g 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun z : Fin d → ℤ ↦ mFourierCoeff f z * conj (mFourierCoeff g z))
      (∫ x, f x * conj (g x) ∂(volume : Measure (UnitAddTorus (Fin d)))) := by
  have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)
  have hfH : MemLp f 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) := hvol ▸ hf
  have hgH : MemLp g 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) := hvol ▸ hg
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (hgH.toLp g) (hfH.toLp f)
  have hL : (fun z ↦ conj (mFourierCoeff (hgH.toLp g : UnitAddTorus (Fin d) → ℂ) z) *
        mFourierCoeff (hfH.toLp f : UnitAddTorus (Fin d) → ℂ) z) =
      fun z ↦ mFourierCoeff f z * conj (mFourierCoeff g z) := by
    ext z; rw [mFourierCoeff_toLp_haar hfH, mFourierCoeff_toLp_haar hgH, mul_comm]
  have hrhs : (∫ t, conj ((hgH.toLp g : UnitAddTorus (Fin d) → ℂ) t) *
        (hfH.toLp f : UnitAddTorus (Fin d) → ℂ) t
        ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
      ∫ x, f x * conj (g x) ∂(volume : Measure (UnitAddTorus (Fin d))) := by
    rw [hvol]
    refine integral_congr_ae ?_
    filter_upwards [hgH.coeFn_toLp, hfH.coeFn_toLp] with x hgx hfx
    rw [hgx, hfx, mul_comm]
  rw [← hL, ← hrhs]
  exact h

private lemma memLp_ofReal_two_of_abs_le {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x)

/-- Any `[0, 1]`-valued measurable function on `UnitAddTorus (Fin d)` embeds into `L^2(ℂ)`. -/
theorem memLp_ofReal_two_of_mem_Icc {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun x ↦ (f x : ℂ)) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  memLp_ofReal_two_of_abs_le hm fun x ↦ by rw [abs_of_nonneg (hf x).1]; exact (hf x).2

/-- Squared norms of complex Fourier coefficients of `f ∈ L^2` are summable over `Fin d → ℤ`. -/
theorem summable_sq_norm_mFourierCoeff {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Summable (fun z : Fin d → ℤ ↦ ‖mFourierCoeff (fun x ↦ (f x : ℂ)) z‖ ^ 2) := by
  have hfH : MemLp (fun x ↦ (f x : ℂ)) 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d) ▸
      Complex.ofRealCLM.comp_memLp' hf
  simpa only [mFourierCoeff_toLp_haar hfH] using
    (UnitAddTorus.hasSum_sq_mFourierCoeff (hfH.toLp _)).summable

/-- Squared real Fourier coefficients of `f ∈ L^2` are summable over `Fin d → ℤ`. -/
theorem summable_sq_realFourierCoeff {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Summable (fun z : Fin d → ℤ ↦ realFourierCoeff f z ^ 2) := by
  refine (summable_sq_norm_mFourierCoeff hf).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun z ↦ ?_
  rw [realFourierCoeff_def, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Squared real Fourier coefficients of a `[0, 1]`-valued measurable function are summable. -/
theorem summable_sq_realFourierCoeff_of_mem_Icc {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun z : Fin d → ℤ ↦ realFourierCoeff f z ^ 2) :=
  summable_sq_realFourierCoeff <| MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)

/-- **Riemann–Lebesgue lemma (complex coefficients)**: for `f ∈ L^2(UnitAddTorus (Fin d))`,
`mFourierCoeff (fun x ↦ (f x : ℂ)) z → 0` along `Filter.cofinite`. -/
theorem tendsto_mFourierCoeff_cofinite_zero {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Tendsto (fun z : Fin d → ℤ ↦ mFourierCoeff (fun x ↦ (f x : ℂ)) z)
      Filter.cofinite (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (summable_sq_norm_mFourierCoeff hf).tendsto_cofinite_zero

/-- **Riemann–Lebesgue lemma (real coefficients)**: for `f ∈ L^2(UnitAddTorus (Fin d))`,
`realFourierCoeff f z → 0` along `Filter.cofinite`. -/
theorem tendsto_realFourierCoeff_cofinite_zero {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Tendsto (fun z : Fin d → ℤ ↦ realFourierCoeff f z) Filter.cofinite (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp (summable_sq_realFourierCoeff hf).tendsto_cofinite_zero

/-- **Riemann–Lebesgue lemma on `[0, 1]`**: for measurable `f : UnitAddTorus (Fin d) → [0, 1]`,
`realFourierCoeff f z → 0` along `Filter.cofinite`. -/
theorem tendsto_realFourierCoeff_cofinite_zero_of_mem_Icc {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun z : Fin d → ℤ ↦ realFourierCoeff f z) Filter.cofinite (nhds 0) :=
  tendsto_realFourierCoeff_cofinite_zero <| MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]; exact (hf x).2)

/-- Higher moments (`m ≥ 2`) of real Fourier coefficients of an `L^2` function are summable. -/
theorem summable_pow_realFourierCoeff {d m : ℕ} (hm : 2 ≤ m) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Summable (fun z : Fin d → ℤ ↦ realFourierCoeff f z ^ m) := by
  have hev : ∀ᶠ z : Fin d → ℤ in Filter.cofinite, |realFourierCoeff f z| ≤ 1 :=
    ((Metric.tendsto_nhds.mp (tendsto_realFourierCoeff_cofinite_zero hf)) 1 one_pos).mono
      fun z hz ↦ by simpa [Real.dist_eq] using hz.le
  refine (summable_sq_realFourierCoeff hf).of_norm_bounded_eventually (hev.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg _) hz hm

end RiemannLebesgue

/-! ### 2. Torus Convolution, Lemma 3.1, and Parseval Moment Identity -/

section ConvolutionAndParseval

/-- Convolution `(f *ₜ g) y = ∫ x, f x * g (y - x)` on `UnitAddTorus (Fin d)`. -/
noncomputable def torusConv {d : ℕ} (f g : UnitAddTorus (Fin d) → ℝ)
    (y : UnitAddTorus (Fin d)) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), f x * g (y - x)

theorem torusConv_def {d : ℕ} (f g : UnitAddTorus (Fin d) → ℝ) :
    torusConv f g = fun y ↦ ∫ x : UnitAddTorus (Fin d), f x * g (y - x) := by rfl

@[simp]
theorem torusConv_apply {d : ℕ} (f g : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    torusConv f g y = ∫ x : UnitAddTorus (Fin d), f x * g (y - x) := by rfl

/-- Scoped infix notation `f *ₜ g` for convolution on `UnitAddTorus (Fin d)`. -/
scoped infixl:70 " *ₜ " => torusConv

/-- Convolution of two measurable real functions on `UnitAddTorus (Fin d)` is measurable. -/
theorem measurable_torusConv {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (f *ₜ g) :=
  ((hf.comp measurable_snd).mul
    (hg.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right.measurable

/-- Pointwise bound on the convolution of bounded functions on `UnitAddTorus (Fin d)`. -/
theorem abs_torusConv_le {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (_ : 0 ≤ M₂) (hf : ∀ x, |f x| ≤ M₁) (hg : ∀ x, |g x| ≤ M₂)
    (y : UnitAddTorus (Fin d)) : |(f *ₜ g) y| ≤ M₁ * M₂ := by
  rw [torusConv_apply, ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), ‖f x * g (y - x)‖ ≤ M₁ * M₂ :=
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf x) (hg (y - x)) (abs_nonneg _) hM₁
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (C := M₁ * M₂) hb

/-- Left-associated iterated torus convolution `F 0 *ₜ F 1 *ₜ ... *ₜ F (m - 1)`. -/
noncomputable def iteratedTorusConv {d : ℕ} :
    ∀ {m : ℕ}, (Fin m → UnitAddTorus (Fin d) → ℝ) → UnitAddTorus (Fin d) → ℝ
  | 0, _ => fun _ ↦ 0
  | 1, F => F 0
  | _ + 2, F => iteratedTorusConv (Fin.init F) *ₜ F (Fin.last _)

@[simp]
theorem iteratedTorusConv_one {d : ℕ} (F : Fin 1 → UnitAddTorus (Fin d) → ℝ) :
    iteratedTorusConv F = F 0 := by rfl

@[simp]
theorem iteratedTorusConv_succ_succ {d n : ℕ} (F : Fin (n + 2) → UnitAddTorus (Fin d) → ℝ) :
    iteratedTorusConv F = iteratedTorusConv (Fin.init F) *ₜ F (Fin.last (n + 1)) := by rfl

/-- Iterated convolution of measurable functions is measurable. -/
theorem measurable_iteratedTorusConv {d : ℕ} :
    ∀ {m : ℕ} {F : Fin m → UnitAddTorus (Fin d) → ℝ},
      (∀ j, Measurable (F j)) → Measurable (iteratedTorusConv F)
  | 0, _, _ => measurable_const
  | 1, _, hF => hF 0
  | _ + 2, _, hF =>
      measurable_torusConv (measurable_iteratedTorusConv fun j ↦ hF j.castSucc) (hF (Fin.last _))

/-- Iterated convolution of bounded functions is bounded by `C ^ m`. -/
theorem abs_iteratedTorusConv_le {d : ℕ} :
    ∀ {m : ℕ} {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ},
      0 ≤ C → (∀ j x, |F j x| ≤ C) → ∀ y, |iteratedTorusConv F y| ≤ C ^ m
  | 0, _, _, _, _, _ => by simp [iteratedTorusConv]
  | 1, _, _, _, hb, y => by simpa [iteratedTorusConv] using hb 0 y
  | n + 2, F, C, hC, hb, y => by
      have ih := abs_iteratedTorusConv_le (m := n + 1) (F := Fin.init F) hC
        fun j x ↦ hb j.castSucc x
      simpa [iteratedTorusConv_succ_succ, pow_succ] using
        abs_torusConv_le (pow_nonneg hC (n + 1)) hC ih (fun x ↦ hb _ x) y

/-- Cyclic torus integral `∫ x, ∏ j : Fin m, F j (x j - x (finRotate m j))` over `(T^d)^m`. -/
noncomputable def cyclicTorusIntegral {d m : ℕ} (F : Fin m → UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x : Fin m → UnitAddTorus (Fin d),
    ∏ j : Fin m, F j (x j - x (finRotate m j)) ∂Measure.pi fun _ ↦ volume

theorem cyclicTorusIntegral_def {d m : ℕ} (F : Fin m → UnitAddTorus (Fin d) → ℝ) :
    cyclicTorusIntegral F =
      ∫ x : Fin m → UnitAddTorus (Fin d),
        ∏ j : Fin m, F j (x j - x (finRotate m j)) ∂Measure.pi fun _ ↦ volume := by rfl

theorem cyclicTorusIntegral_eq_add_one {d m : ℕ} [NeZero m]
    (F : Fin m → UnitAddTorus (Fin d) → ℝ) :
    cyclicTorusIntegral F =
      ∫ x : Fin m → UnitAddTorus (Fin d),
        ∏ j : Fin m, F j (x j - x (j + 1)) ∂Measure.pi fun _ ↦ volume := by
  simp [cyclicTorusIntegral]

private lemma iteratedTorusConv_eq_openChain {d : ℕ} :
    ∀ {n : ℕ} {F : Fin (n + 1) → UnitAddTorus (Fin d) → ℝ} {C : ℝ},
      0 ≤ C → (∀ j, Measurable (F j)) → (∀ j x, |F j x| ≤ C) → ∀ y : UnitAddTorus (Fin d),
      iteratedTorusConv F y =
        ∫ u : Fin n → UnitAddTorus (Fin d),
          ∏ j : Fin (n + 1), F j (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u y j -
            @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u j)
            ∂Measure.pi fun _ ↦ volume
  | 0, F, _, _, _, _, y => by
      have h0 : ∀ u : Fin 0 → UnitAddTorus (Fin d),
          (∏ j : Fin 1, F j (@Fin.snoc 0 (fun _ ↦ UnitAddTorus (Fin d)) u y j -
            @Fin.cons 0 (fun _ ↦ UnitAddTorus (Fin d)) 0 u j)) = F 0 y := fun u ↦ by
        rw [Fin.prod_univ_one, Fin.cons_zero, sub_zero]
        change F 0 (@Fin.snoc 0 (fun _ ↦ UnitAddTorus (Fin d)) u y (Fin.last 0)) = F 0 y
        rw [Fin.snoc_last]
      simp_rw [h0]; simp [iteratedTorusConv]
  | n + 1, F, C, hC, hm, hb, y => by
      have ih : ∀ a : UnitAddTorus (Fin d), iteratedTorusConv (Fin.init F) a =
          ∫ u' : Fin n → UnitAddTorus (Fin d),
            ∏ j : Fin (n + 1),
              F j.castSucc (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a j -
                @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u' j)
              ∂Measure.pi fun _ ↦ volume :=
        iteratedTorusConv_eq_openChain hC (fun j ↦ hm j.castSucc) (fun j x ↦ hb j.castSucc x)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddTorus (Fin d))
        (Fin.last n)
      have mp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ (volume : Measure (UnitAddTorus (Fin d)))) (Fin.last n)
      let Φ : (Fin (n + 1) → UnitAddTorus (Fin d)) → ℝ := fun u ↦
        ∏ j : Fin (n + 2), F j (@Fin.snoc (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) u y j -
          @Fin.cons (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) 0 u j)
      have hΦ_meas : Measurable Φ := Finset.measurable_prod _ fun j _ ↦ (hm j).comp <| by
        have hA : Measurable fun u : Fin (n + 1) → UnitAddTorus (Fin d) ↦
            @Fin.snoc (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) u y j := by
          rcases Fin.eq_or_lt_of_le j.le_last with rfl | hj
          · simpa only [Fin.snoc_last] using measurable_const
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj.ne
            simpa only [Fin.snoc_castSucc] using measurable_pi_apply k
        have hB : Measurable fun u : Fin (n + 1) → UnitAddTorus (Fin d) ↦
            @Fin.cons (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) 0 u j := by
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simpa only [Fin.cons_zero] using measurable_const
          · simpa only [Fin.cons_succ] using measurable_pi_apply k
        exact hA.sub hB
      have hΦ_int : Integrable (fun p ↦ Φ (e.symm p))
          ((volume : Measure (UnitAddTorus (Fin d))).prod (Measure.pi fun _ : Fin n ↦ volume)) :=
        (integrable_const (C ^ (n + 2))).mono' (hΦ_meas.comp e.symm.measurable).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            simpa only [Real.norm_eq_abs] using (Finset.abs_prod _ _).le.trans <|
              (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hb j _).trans_eq
                (by simp))
      have heq_prod : ∀ p : UnitAddTorus (Fin d) × (Fin n → UnitAddTorus (Fin d)),
          Φ (e.symm p) =
            (∏ j : Fin (n + 1),
              F j.castSucc (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) p.2 p.1 j -
                @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 p.2 j)) *
              F (Fin.last (n + 1)) (y - p.1) := by
        rintro ⟨a, u'⟩
        have hsymm : e.symm (a, u') = @Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a := by
          funext k
          change @Fin.insertNth n (fun _ ↦ UnitAddTorus (Fin d)) (Fin.last n) a u' k =
            @Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a k
          rcases Fin.eq_or_lt_of_le k.le_last with rfl | hk
          · simp [Fin.insertNth_apply_same]
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk.ne
            conv_lhs => rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
            rw [Fin.snoc_castSucc]
        dsimp only [Φ]
        rw [hsymm]
        conv_lhs => rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h1 : @Fin.snoc (n + 1) (fun _ ↦ UnitAddTorus (Fin d))
                (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a) y j.castSucc =
              @Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a j := by rw [Fin.snoc_castSucc]
          have h2 : @Fin.cons (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) 0
                (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a) j.castSucc =
              @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u' j :=
            Fin.cases rfl (fun k ↦ by
              rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]) j
          rw [h1, h2]
        · have hl : @Fin.cons (n + 1) (fun _ ↦ UnitAddTorus (Fin d)) 0
                (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u' a) (Fin.last (n + 1)) = a := by
            rw [show Fin.last (n + 1) = (Fin.last n).succ from Fin.ext rfl, Fin.cons_succ,
              Fin.snoc_last]
          rw [Fin.snoc_last, hl]
      rw [iteratedTorusConv_succ_succ, torusConv_apply, ← mp.symm.integral_comp' Φ,
        integral_prod _ hΦ_int]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      simp_rw [heq_prod (a, _), integral_mul_const, ih a]

private lemma measurePreserving_neg_unitAddTorus (d : ℕ) :
    MeasurePreserving (Neg.neg : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) volume volume := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact MeasureTheory.measurePreserving_pi (fun _ ↦ AddCircle.haarAddCircle)
    (fun _ ↦ AddCircle.haarAddCircle) fun _ ↦
      Measure.measurePreserving_neg AddCircle.haarAddCircle

/-- **Lemma 3.1** from `arXiv:2508.00893`: for `m ≥ 1` and bounded measurable
functions `F : Fin m → UnitAddTorus (Fin d) → ℝ`, the cyclic torus integral equals the iterated
convolution evaluated at `0`. -/
theorem cyclicTorusIntegral_eq_iteratedTorusConv_zero {d m : ℕ} (hm : 1 ≤ m)
    {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : ∀ j, Measurable (F j)) (hbdd : ∀ j x, |F j x| ≤ C) :
    cyclicTorusIntegral F = iteratedTorusConv F 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  let H : (Fin (n + 1) → UnitAddTorus (Fin d)) → ℝ :=
    fun x ↦ ∏ j : Fin (n + 1), F j (x j - x (finRotate (n + 1) j))
  have hH_meas : Measurable H := Finset.measurable_prod _ fun j _ ↦
    (hmeas j).comp ((measurable_pi_apply j).sub (measurable_pi_apply (finRotate (n + 1) j)))
  have hH_int : Integrable H (Measure.pi fun _ : Fin (n + 1) ↦
      (volume : Measure (UnitAddTorus (Fin d)))) :=
    (integrable_const (C ^ (n + 1))).mono' hH_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs] using (Finset.abs_prod _ _).le.trans <|
          (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hbdd j _).trans_eq (by simp))
  rw [cyclicTorusIntegral_def, TauCeti.integral_pi_succ _ H,
    integral_prod _ (TauCeti.integrable_pi_succ _ hH_int)]
  have hinner : ∀ z : UnitAddTorus (Fin d),
      (∫ x' : Fin n → UnitAddTorus (Fin d),
        H ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ UnitAddTorus (Fin d)) 0).symm (z, x'))
          ∂Measure.pi fun _ ↦ volume) = iteratedTorusConv F 0 := by
    intro z
    let eSub : (Fin n → UnitAddTorus (Fin d)) ≃ᵐ (Fin n → UnitAddTorus (Fin d)) :=
      { toFun := fun u j ↦ z - u j
        invFun := fun u j ↦ z - u j
        left_inv := fun u ↦ funext fun j ↦ sub_sub_cancel z (u j)
        right_inv := fun u ↦ funext fun j ↦ sub_sub_cancel z (u j)
        measurable_toFun := measurable_pi_iff.mpr fun j ↦
          (measurable_const (a := z)).sub (measurable_pi_apply j)
        measurable_invFun := measurable_pi_iff.mpr fun j ↦
          (measurable_const (a := z)).sub (measurable_pi_apply j) }
    have hSubFun : (⇑eSub) = fun (u : Fin n → UnitAddTorus (Fin d)) j ↦ z + -u j :=
      funext fun u ↦ funext fun j ↦ sub_eq_add_neg z (u j)
    have hmap : MeasurePreserving eSub (Measure.pi fun _ : Fin n ↦
          (volume : Measure (UnitAddTorus (Fin d))))
        (Measure.pi fun _ : Fin n ↦ volume) := by
      rw [hSubFun]
      exact MeasureTheory.measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun _ ↦
        (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) z).comp
          (measurePreserving_neg_unitAddTorus d)
    rw [← hmap.integral_comp']
    have heq : (fun u : Fin n → UnitAddTorus (Fin d) ↦
        H ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ UnitAddTorus (Fin d)) 0).symm (z, eSub u))) =
        fun u ↦ ∏ j : Fin (n + 1),
          F j (@Fin.snoc n (fun _ ↦ UnitAddTorus (Fin d)) u 0 j -
            @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u j) := by
      ext u
      have hsymm : (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) ↦ UnitAddTorus (Fin d)) 0).symm (z, eSub u) =
          fun k ↦ z - @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u k := by
        funext k
        change @Fin.insertNth n (fun _ ↦ UnitAddTorus (Fin d)) 0 z (fun j ↦ z - u j) k =
          z - @Fin.cons n (fun _ ↦ UnitAddTorus (Fin d)) 0 u k
        exact Fin.cases (by simp [Fin.insertNth_apply_same])
          (fun j ↦ by
            conv_lhs => rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
            rw [Fin.cons_succ]) k
      simp only [H, hsymm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sub_sub_sub_cancel_left,
        congr_fun (Fin.snoc_eq_cons_rotate u (0 : UnitAddTorus (Fin d))) j]
    rw [heq, ← iteratedTorusConv_eq_openChain hC hmeas hbdd 0]
  simp_rw [hinner]; simp

/-- Fourier transform turns torus convolution into pointwise multiplication:
`(f *ₜ g)^ (z) = f̂(z) * ĝ(z)`. -/
theorem mFourierCoeff_torusConv {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ M₁) (hg_bdd : ∀ x, |g x| ≤ M₂) (z : Fin d → ℤ) :
    mFourierCoeff (fun y ↦ ((f *ₜ g) y : ℂ)) z =
      mFourierCoeff (fun x ↦ (f x : ℂ)) z * mFourierCoeff (fun u ↦ (g u : ℂ)) z := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (f 0)).trans (hf_bdd 0)
  let F : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℂ :=
    fun p ↦ mFourier (-z) p.1 * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ))
  have hF_meas : Measurable F := ((mFourier (-z)).continuous.measurable.comp measurable_fst).mul
    ((Complex.continuous_ofReal.measurable.comp (hf_meas.comp measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp
        (hg_meas.comp (measurable_fst.sub measurable_snd))))
  have hF_int : Integrable F ((volume : Measure (UnitAddTorus (Fin d))).prod volume) :=
    (integrable_const (M₁ * M₂)).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hf_bdd p.2) (hg_bdd (p.1 - p.2)) (abs_nonneg _) hM₁)
  have hinner : ∀ y : UnitAddTorus (Fin d),
      mFourier (-z) y • ((f *ₜ g) y : ℂ) = ∫ x, F (y, x) := fun y ↦ by
    rw [torusConv_apply, ← integral_complex_ofReal, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [F])
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [hinner]
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hswap : ∀ x : UnitAddTorus (Fin d), (∫ y, F (y, x)) =
      (mFourier (-z) x * (f x : ℂ)) * mFourierCoeff (fun u ↦ (g u : ℂ)) z := fun x ↦ by
    rw [← integral_add_right_eq_self (fun u ↦ F (u, x)) x]
    have h2 : (fun u ↦ F (u + x, x)) =
        fun u ↦ (mFourier (-z) x * (f x : ℂ)) * (mFourier (-z) u * (g u : ℂ)) := by
      ext u; simp only [F, add_sub_cancel_right, UnitAddTorus.mFourier_apply_add]; ring
    rw [h2, integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [smul_eq_mul]
  simp_rw [hswap, integral_mul_const, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    smul_eq_mul]

/-- Fourier coefficients of iterated torus convolution equal the product of individual Fourier
coefficients. -/
theorem mFourierCoeff_iteratedTorusConv {d : ℕ} :
    ∀ {m : ℕ} (_ : 1 ≤ m) {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ},
      (∀ j, Measurable (F j)) → (∀ j x, |F j x| ≤ C) → ∀ z : Fin d → ℤ,
      mFourierCoeff (fun y ↦ (iteratedTorusConv F y : ℂ)) z =
        ∏ j : Fin m, mFourierCoeff (fun x ↦ (F j x : ℂ)) z
  | 0, hm, _, _, _, _, _ => absurd hm (by decide)
  | 1, _, _, _, _, _, _ => by simp [iteratedTorusConv]
  | n + 2, _, F, C, hmeas, hbdd, z => by
      have hC : 0 ≤ C := (abs_nonneg (F 0 0)).trans (hbdd 0 0)
      have hm_init := measurable_iteratedTorusConv (F := Fin.init F) fun j ↦ hmeas j.castSucc
      have hb_init := abs_iteratedTorusConv_le (F := Fin.init F) hC fun j x ↦ hbdd j.castSucc x
      have ih := mFourierCoeff_iteratedTorusConv (Nat.succ_le_succ (Nat.zero_le n))
        (fun j ↦ hmeas j.castSucc) (fun j x ↦ hbdd j.castSucc x) z
      rw [show (fun j ↦ F j.castSucc) = Fin.init F from rfl] at ih
      rw [iteratedTorusConv_succ_succ,
        mFourierCoeff_torusConv hm_init (hmeas (Fin.last (n + 1))) hb_init (hbdd _), ih]
      symm; exact Fin.prod_univ_castSucc (fun j ↦ mFourierCoeff (fun x ↦ (F j x : ℂ)) z)

private lemma mFourier_apply_neg {d : ℕ} (w : Fin d → ℤ) (u : UnitAddTorus (Fin d)) :
    mFourier w (-u) = mFourier (-w) u := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply,
    neg_smul, smul_neg]

/-- Two-function Parseval convolution-at-zero identity on `UnitAddTorus (Fin d)`:
`((∫ x, f x * g (-x) : ℝ) : ℂ) = ∑' z, f̂(z) * ĝ(z)` for bounded measurable `f, g`. -/
theorem hasSum_integral_mul_neg_mFourierCoeff {d : ℕ} {f g : UnitAddTorus (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ M₁) (hg_bdd : ∀ x, |g x| ≤ M₂) :
    HasSum (fun z : Fin d → ℤ ↦
        mFourierCoeff (fun x ↦ (f x : ℂ)) z * mFourierCoeff (fun x ↦ (g x : ℂ)) z)
      ((∫ x : UnitAddTorus (Fin d), f x * g (-x) : ℝ) : ℂ) := by
  have hf_lp := memLp_ofReal_two_of_abs_le hf_meas hf_bdd
  have hg_neg_lp := memLp_ofReal_two_of_abs_le
    (hg_meas.comp measurable_neg : Measurable fun x ↦ g (-x)) fun x ↦ hg_bdd (-x)
  have hpars := hasSum_mFourierCoeff_mul_conj_vol hf_lp hg_neg_lp
  let eNeg : UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) :=
    ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
  have mp : MeasurePreserving eNeg (volume : Measure (UnitAddTorus (Fin d))) volume :=
    measurePreserving_neg_unitAddTorus d
  have hLHS : ∀ z : Fin d → ℤ,
      mFourierCoeff (fun x ↦ (f x : ℂ)) z * conj (mFourierCoeff (fun x ↦ (g (-x) : ℂ)) z) =
        mFourierCoeff (fun x ↦ (f x : ℂ)) z * mFourierCoeff (fun x ↦ (g x : ℂ)) z := fun z ↦ by
    congr 1
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
    have hpt : ∀ x : UnitAddTorus (Fin d),
        conj (mFourier (-z) x • (g (-x) : ℂ)) = mFourier (-z) (-x) • (g (-x) : ℂ) := fun x ↦ by
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← mFourier_neg, neg_neg,
        mFourier_apply_neg]
    have hmp := mp.integral_comp' (fun u ↦ mFourier (-z) u • (g u : ℂ))
    have heNegFun : ∀ x : UnitAddTorus (Fin d), eNeg x = -x := fun _ ↦ rfl
    simp_rw [heNegFun] at hmp
    rw [integral_congr_ae (ae_of_all _ hpt), hmp,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hRHS : (∫ x : UnitAddTorus (Fin d), (f x : ℂ) * conj (g (-x) : ℂ)) =
      ((∫ x : UnitAddTorus (Fin d), f x * g (-x) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Complex.conj_ofReal])
  simpa only [Function.comp_apply, hLHS, hRHS] using hpars

/-- **Fourier–Parseval identity for cyclic torus integrals (`m ≥ 2`)**: for bounded measurable
real functions `F : Fin m → UnitAddTorus (Fin d) → ℝ`,
`((cyclicTorusIntegral F : ℝ) : ℂ) = ∑' z, ∏ j, mFourierCoeff (F j) z`. -/
theorem hasSum_cyclicTorusIntegral_mFourierCoeff {d m : ℕ} (hm : 2 ≤ m)
    {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hmeas : ∀ j, Measurable (F j)) (hbdd : ∀ j x, |F j x| ≤ C) :
    HasSum (fun z : Fin d → ℤ ↦ ∏ j : Fin m, mFourierCoeff (fun x ↦ (F j x : ℂ)) z)
      ((cyclicTorusIntegral F : ℝ) : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hC : 0 ≤ C := (abs_nonneg (F 0 0)).trans (hbdd 0 0)
  have hm_init := measurable_iteratedTorusConv (F := Fin.init F) fun j ↦ hmeas j.castSucc
  have hb_init := abs_iteratedTorusConv_le (F := Fin.init F) hC fun j x ↦ hbdd j.castSucc x
  have hpars := hasSum_integral_mul_neg_mFourierCoeff hm_init (hmeas (Fin.last (n + 1))) hb_init
    (hbdd (Fin.last (n + 1)))
  have hval : (∫ x : UnitAddTorus (Fin d),
        iteratedTorusConv (Fin.init F) x * F (Fin.last (n + 1)) (-x)) =
      cyclicTorusIntegral F := by
    rw [cyclicTorusIntegral_eq_iteratedTorusConv_zero (by omega) hC hmeas hbdd,
      iteratedTorusConv_succ_succ, torusConv_apply]
    simp only [zero_sub]
  have hprod : ∀ z : Fin d → ℤ,
      mFourierCoeff (fun x ↦ (iteratedTorusConv (Fin.init F) x : ℂ)) z *
          mFourierCoeff (fun x ↦ (F (Fin.last (n + 1)) x : ℂ)) z =
        ∏ j : Fin (n + 2), mFourierCoeff (fun x ↦ (F j x : ℂ)) z := fun z ↦ by
    have hmc := mFourierCoeff_iteratedTorusConv (Nat.succ_le_succ (Nat.zero_le n))
      (fun j ↦ hmeas j.castSucc) (fun j x ↦ hbdd j.castSucc x) z
    rw [show (fun j ↦ F j.castSucc) = Fin.init F from rfl] at hmc
    rw [hmc]; symm; exact Fin.prod_univ_castSucc (fun j ↦ mFourierCoeff (fun x ↦ (F j x : ℂ)) z)
  simpa only [hval, hprod] using hpars

/-- `tsum` form of the Fourier–Parseval identity for cyclic torus integrals (`m ≥ 2`). -/
theorem cyclicTorusIntegral_eq_tsum_mFourierCoeff {d m : ℕ} (hm : 2 ≤ m)
    {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hmeas : ∀ j, Measurable (F j)) (hbdd : ∀ j x, |F j x| ≤ C) :
    ((cyclicTorusIntegral F : ℝ) : ℂ) =
      ∑' z : Fin d → ℤ, ∏ j : Fin m, mFourierCoeff (fun x ↦ (F j x : ℂ)) z :=
  (hasSum_cyclicTorusIntegral_mFourierCoeff hm hmeas hbdd).tsum_eq.symm

/-- Real Fourier–Parseval identity for even bounded measurable functions (`m ≥ 2`), with no
pointwise Fourier inversion assumption on `F j`. -/
theorem hasSum_cyclicTorusIntegral_realFourierCoeff {d m : ℕ} (hm : 2 ≤ m)
    {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hmeas : ∀ j, Measurable (F j)) (hbdd : ∀ j x, |F j x| ≤ C)
    (heven : ∀ j x, F j (-x) = F j x) :
    HasSum (fun z : Fin d → ℤ ↦ ∏ j : Fin m, realFourierCoeff (F j) z)
      (cyclicTorusIntegral F) := by
  have hC := Complex.reCLM.hasSum (hasSum_cyclicTorusIntegral_mFourierCoeff hm hmeas hbdd)
  have hL : (fun z : Fin d → ℤ ↦ (∏ j : Fin m, mFourierCoeff (fun x ↦ (F j x : ℂ)) z).re) =
      fun z ↦ ∏ j : Fin m, realFourierCoeff (F j) z := by
    ext z
    simp_rw [mFourierCoeff_eq_realFourierCoeff_of_even (heven _), ← Complex.ofReal_prod,
      Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, hL] using hC

/-- `tsum` form of the real Fourier–Parseval identity for even bounded measurable functions
(`m ≥ 2`). -/
theorem cyclicTorusIntegral_eq_tsum_realFourierCoeff {d m : ℕ} (hm : 2 ≤ m)
    {F : Fin m → UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hmeas : ∀ j, Measurable (F j)) (hbdd : ∀ j x, |F j x| ≤ C)
    (heven : ∀ j x, F j (-x) = F j x) :
    cyclicTorusIntegral F = ∑' z : Fin d → ℤ, ∏ j : Fin m, realFourierCoeff (F j) z :=
  (hasSum_cyclicTorusIntegral_realFourierCoeff hm hmeas hbdd heven).tsum_eq.symm

end ConvolutionAndParseval

/-! ### 3. Trace-Walk Formula and Lemma 3.2 -/

section TraceAndWalks

/-- **Trace-walk expansion**: for `[NeZero m]`,
`(A ^ m).trace = ∑ α : Fin m → Fin n, ∏ t : Fin m, A (α t) (α (t + 1))`. -/
theorem trace_pow_eq_sum_walk {n m : ℕ} [NeZero m] {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    (A ^ m).trace = ∑ α : Fin m → Fin n, ∏ t : Fin m, A (α t) (α (t + 1)) := by
  simpa only [finRotate_apply] using Matrix.trace_pow_eq_sum_prod A (NeZero.ne m)

private lemma card_filter_eval_eq {m n : ℕ} (t : Fin m) (u : Fin n) :
    ((Finset.univ : Finset (Fin m → Fin n)).filter (fun α ↦ α t = u)).card = n ^ (m - 1) := by
  classical
  let e : {α : Fin m → Fin n // α t = u} ≃ ({s : Fin m // s ≠ t} → Fin n) :=
    { toFun := fun α s ↦ α.1 s.1
      invFun := fun β ↦ ⟨fun s ↦ if h : s = t then u else β ⟨s, h⟩, by simp⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun s ↦ by
        dsimp; split_ifs with h
        · subst h; exact α.2.symm
        · rfl
      right_inv := fun β ↦ funext fun s ↦ by simp [s.2] }
  have hc : Fintype.card {s : Fin m // s ≠ t} = m - 1 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Fin m ↦ s ≠ t) = Finset.univ.erase t
      from by ext s; simp [Finset.mem_erase], Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hc]

private lemma fin_ne_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (t : Fin m) : t ≠ t + 1 := by
  intro h
  have h01 : (0 : Fin m) = 1 := by simpa using congrArg (fun x : Fin m ↦ x - t) h
  have hv : ((0 : Fin m) : ℕ) = ((1 : Fin m) : ℕ) := congrArg Fin.val h01
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hm] at hv
  omega

private lemma card_filter_eval_pair_eq {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (t : Fin m)
    (u v : Fin n) :
    ((Finset.univ : Finset (Fin m → Fin n)).filter
        (fun α ↦ α t = u ∧ α (t + 1) = v)).card = n ^ (m - 2) := by
  classical
  have ht : t ≠ t + 1 := fin_ne_add_one hm t
  let e : {α : Fin m → Fin n // α t = u ∧ α (t + 1) = v} ≃
      ({s : Fin m // s ≠ t ∧ s ≠ t + 1} → Fin n) :=
    { toFun := fun α s ↦ α.1 s.1
      invFun := fun β ↦
        ⟨fun s ↦ if h1 : s = t then u else if h2 : s = t + 1 then v else β ⟨s, h1, h2⟩,
          by simp [ht.symm]⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun s ↦ by
        dsimp; split_ifs with h1 h2
        · subst h1; exact α.2.1.symm
        · rw [h2]; exact α.2.2.symm
        · rfl
      right_inv := fun β ↦ funext fun s ↦ by simp [s.2.1, s.2.2] }
  have hc : Fintype.card {s : Fin m // s ≠ t ∧ s ≠ t + 1} = m - 2 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Fin m ↦ s ≠ t ∧ s ≠ t + 1) =
        (Finset.univ.erase t).erase (t + 1) from by ext s; simp [Finset.mem_erase, and_comm],
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin, Nat.sub_sub]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hc]

/-- **Lemma 3.2 (matrix form)**: for `m ≥ 2` and matrices `A, B : Matrix (Fin n) (Fin n) ℝ` with
entries in `[0, 1]`, `|(A ^ m).trace - (B ^ m).trace|` is at most `m * n ^ (m - 2)` times the
number of differing matrix entries. -/
theorem abs_trace_pow_sub_le {n m : ℕ} (hm : 2 ≤ m) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) :
    |(A ^ m).trace - (B ^ m).trace| ≤
      (m : ℝ) * (n : ℝ) ^ (m - 2) *
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2).card : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  rw [trace_pow_eq_sum_walk A, trace_pow_eq_sum_walk B, ← Finset.sum_sub_distrib]
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2
  let W := Finset.univ.filter fun α : Fin m → Fin n ↦ ∃ t : Fin m, (α t, α (t + 1)) ∈ S
  have hsum_le : |∑ α : Fin m → Fin n,
        (∏ t : Fin m, A (α t) (α (t + 1)) - ∏ t : Fin m, B (α t) (α (t + 1)))| ≤
      (W.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Fin m → Fin n ↦ ∃ t : Fin m, (α t, α (t + 1)) ∈ S)]
    have hz : ∑ α ∈ Finset.univ.filter
        (fun α : Fin m → Fin n ↦ ¬ ∃ t : Fin m, (α t, α (t + 1)) ∈ S),
        |∏ t : Fin m, A (α t) (α (t + 1)) - ∏ t : Fin m, B (α t) (α (t + 1))| = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, S, ne_eq,
          not_not] at hα
        rw [Finset.prod_congr rfl (fun t _ ↦ hα t), sub_self, abs_zero]
    rw [hz, add_zero]
    refine (Finset.sum_le_sum fun α _ ↦ (?_ : |_| ≤ (1 : ℝ))).trans_eq (by simp [W])
    have hA1 : ∏ t : Fin m, A (α t) (α (t + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ ↦ (hA _ _).1,
        Finset.prod_le_one₀ (fun t _ ↦ (hA _ _).1) fun t _ ↦ (hA _ _).2⟩
    have hB1 : ∏ t : Fin m, B (α t) (α (t + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ ↦ (hB _ _).1,
        Finset.prod_le_one₀ (fun t _ ↦ (hB _ _).1) fun t _ ↦ (hB _ _).2⟩
    rw [abs_sub_le_iff]; constructor <;> linarith [hA1.1, hA1.2, hB1.1, hB1.2]
  have hW_sub : W ⊆ Finset.univ.biUnion fun t : Fin m ↦ S.biUnion fun p : Fin n × Fin n ↦
      Finset.univ.filter fun α : Fin m → Fin n ↦ α t = p.1 ∧ α (t + 1) = p.2 := fun α hα ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    obtain ⟨t, ht⟩ := hα
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      Finset.mem_biUnion.mpr ⟨(α t, α (t + 1)), ht, by simp⟩⟩
  have hW_card : W.card ≤ m * S.card * n ^ (m - 2) :=
    (Finset.card_le_card hW_sub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le).trans_eq <| by
        simp_rw [card_filter_eval_pair_eq hm]; simp [Finset.sum_const]; ring
  exact hsum_le.trans (by exact_mod_cast hW_card.trans_eq (by ring))

/-- **Lemma 3.2 (undirected graph form)**: for `m ≥ 1` and `ω, ω' : EdgeConfig n`,
`|(adjMatrixOfEdges ω ^ m).trace - (adjMatrixOfEdges ω' ^ m).trace| ≤
  2 * m * n ^ (m - 2) * hammingDist ω ω'`. -/
theorem abs_trace_pow_adjMatrixOfEdges_sub_le {n m : ℕ} (hm : 1 ≤ m) (ω ω' : EdgeConfig n) :
    |(adjMatrixOfEdges ω ^ m).trace - (adjMatrixOfEdges ω' ^ m).trace| ≤
      2 * (m : ℝ) * (n : ℝ) ^ (m - 2) * (hammingDist ω ω' : ℝ) := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have htr : ∀ η : EdgeConfig n, (adjMatrixOfEdges η ^ 1).trace = 0 := fun η ↦ by
      rw [pow_one, Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ adjMatrixOfEdges_diag η i
    rw [htr ω, htr ω', sub_self, abs_zero]; positivity
  · have hmat := abs_trace_pow_sub_le (Nat.succ_le_of_lt hm2)
      (adjMatrixOfEdges_mem_Icc ω) (adjMatrixOfEdges_mem_Icc ω')
    let E := Finset.univ.filter fun e : UpperPair n ↦ ω e ≠ ω' e
    let S := Finset.univ.filter fun p : Fin n × Fin n ↦
      adjMatrixOfEdges ω p.1 p.2 ≠ adjMatrixOfEdges ω' p.1 p.2
    have hS_sub : S ⊆
        E.image (fun e : UpperPair n ↦ (e.1.1, e.1.2)) ∪
          E.image (fun e : UpperPair n ↦ (e.1.2, e.1.1)) := by
      intro ⟨i, j⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        adjMatrixOfEdges_apply] at hp
      have hbit : edgeBit ω i j ≠ edgeBit ω' i j := fun heq ↦ hp (by simp [heq])
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨(i, j), hij⟩,
          by simpa [E, edgeBit_lt _ hij] using hbit, rfl⟩)
      · simp at hbit
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨(j, i), hji⟩,
          by simpa [E, edgeBit_gt _ hji] using hbit, rfl⟩)
    have hS_card : S.card ≤ 2 * hammingDist ω ω' := by
      have hE : E.card = hammingDist ω ω' := by simp [E, hammingDist]
      exact (Finset.card_le_card hS_sub).trans <| (Finset.card_union_le _ _).trans <|
        (add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by rw [hE, two_mul])
    have hS_cast : (S.card : ℝ) ≤ 2 * (hammingDist ω ω' : ℝ) := by exact_mod_cast hS_card
    calc |(adjMatrixOfEdges ω ^ m).trace - (adjMatrixOfEdges ω' ^ m).trace|
        ≤ (m : ℝ) * (n : ℝ) ^ (m - 2) * (S.card : ℝ) := hmat
      _ ≤ (m : ℝ) * (n : ℝ) ^ (m - 2) * (2 * (hammingDist ω ω' : ℝ)) := by gcongr
      _ = 2 * (m : ℝ) * (n : ℝ) ^ (m - 2) * (hammingDist ω ω' : ℝ) := by ring

end TraceAndWalks

/-! ### 4. McDiarmid Concentration: Statements 3.1 and 3.2
-/

section Concentration

/-- Rescaled trace `Q_m(ω) = n^{-(m - 1)} tr(A(ω)^m)` (`main.tex:632, 687`). -/
noncomputable def traceScaled {n : ℕ} (m : ℕ) (ω : EdgeConfig n) : ℝ :=
  (n : ℝ) ^ (-(m - 1 : ℤ)) * (adjMatrixOfEdges ω ^ m).trace

theorem traceScaled_def {n : ℕ} (m : ℕ) :
    traceScaled (n := n) m =
      fun ω ↦ (n : ℝ) ^ (-(m - 1 : ℤ)) * (adjMatrixOfEdges ω ^ m).trace := by rfl

@[simp]
theorem traceScaled_apply {n : ℕ} (m : ℕ) (ω : EdgeConfig n) :
    traceScaled m ω = (n : ℝ) ^ (-(m - 1 : ℤ)) * (adjMatrixOfEdges ω ^ m).trace := by rfl

/-- `m`-th moment `μ_n(P_m)(ω) = ∫ t, t^m dμ_n(ω)` of the normalized empirical spectral measure. -/
noncomputable def spectralMoment {n : ℕ} [NeZero n] (ω : EdgeConfig n) (m : ℕ) : ℝ :=
  ∫ t, t ^ m ∂spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω)

theorem spectralMoment_def {n : ℕ} [NeZero n] (ω : EdgeConfig n) (m : ℕ) :
    spectralMoment ω m =
      ∫ t, t ^ m ∂spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω) := by
  rfl

@[simp]
theorem spectralMoment_apply {n : ℕ} [NeZero n] (ω : EdgeConfig n) (m : ℕ) :
    spectralMoment ω m = ((n : ℝ) ^ m)⁻¹ * (adjMatrixOfEdges ω ^ m).trace :=
  integral_pow_spectralMeasureN (adjMatrixOfEdges ω) (isHermitian_adjMatrixOfEdges ω) m

theorem spectralMoment_eq_inv_mul_traceScaled {n m : ℕ} [NeZero n] (hm : 1 ≤ m)
    (ω : EdgeConfig n) : spectralMoment ω m = (n : ℝ)⁻¹ * traceScaled m ω := by
  rw [spectralMoment_apply, traceScaled_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
  field_simp [hn]; rw [Nat.succ_eq_add_one, pow_succ]; ring

theorem measurable_traceScaled {n : ℕ} (m : ℕ) :
    Measurable (traceScaled m : EdgeConfig n → ℝ) := measurable_of_finite _

theorem measurable_spectralMoment {n : ℕ} [NeZero n] (m : ℕ) :
    Measurable (fun ω : EdgeConfig n ↦ spectralMoment ω m) := measurable_of_finite _

theorem abs_spectralMoment_le_one {n m : ℕ} [NeZero n] (hm : 1 ≤ m) (ω : EdgeConfig n) :
    |spectralMoment ω m| ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [spectralMoment_apply, trace_pow_eq_sum_walk]
  have hsum : 0 ≤ ∑ α : Fin m → Fin n, ∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)) :=
    Finset.sum_nonneg fun α _ ↦ Finset.prod_nonneg fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1
  have hsum_le : ∑ α : Fin m → Fin n, ∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)) ≤
      (n : ℝ) ^ m :=
    (Finset.sum_le_sum fun α _ ↦ Finset.prod_le_one₀ (fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1)
      fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).2).trans_eq (by simp)
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) _)) hsum)]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn0.le)).trans_eq
    (inv_mul_cancel₀ hn0.ne')

/-- Quantitative Lipschitz bound for `traceScaled` in `hammingDist ω ω'`. -/
theorem abs_traceScaled_sub_le {n m : ℕ} [NeZero n] (hm : 1 ≤ m) (ω ω' : EdgeConfig n) :
    |traceScaled m ω - traceScaled m ω'| ≤ (2 * (m : ℝ) / (n : ℝ)) * (hammingDist ω ω' : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [traceScaled_apply, traceScaled_apply, ← mul_sub, abs_mul]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have htr : ∀ η : EdgeConfig n, (adjMatrixOfEdges η ^ 1).trace = 0 := fun η ↦ by
      rw [pow_one, Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ adjMatrixOfEdges_diag η i
    rw [htr ω, htr ω', sub_self, abs_zero, mul_zero]; positivity
  · have hm1 : ((m : ℕ) - 1 : ℤ) = ((m - 1 : ℕ) : ℤ) := by omega
    rw [hm1, _root_.zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
    have hpow : (n : ℝ) ^ (m - 1) = (n : ℝ) * (n : ℝ) ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    calc ((n : ℝ) ^ (m - 1))⁻¹ *
          |(adjMatrixOfEdges ω ^ m).trace - (adjMatrixOfEdges ω' ^ m).trace|
        ≤ ((n : ℝ) ^ (m - 1))⁻¹ * (2 * (m : ℝ) * (n : ℝ) ^ (m - 2) * (hammingDist ω ω' : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_trace_pow_adjMatrixOfEdges_sub_le hm ω ω') (by positivity)
      _ = (2 * (m : ℝ) / (n : ℝ)) * (hammingDist ω ω' : ℝ) := by
          rw [hpow]; have hpn : (n : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ hn; field_simp [hn, hpn]

/-- `traceScaled m` has bounded differences with coordinate bound `2 * m / n` on `EdgeConfig n`. -/
theorem hasBoundedDifferences_traceScaled {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    HasBoundedDifferences (traceScaled m : EdgeConfig n → ℝ)
      (fun _ : UpperPair n ↦ 2 * m / n) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro p ω ω' hω
  have hhd : hammingDist ω ω' ≤ 1 := by
    have hsub : Finset.univ.filter (fun q : UpperPair n ↦ ω q ≠ ω' q) ⊆ {p} := fun q hq ↦ by
      rw [Finset.mem_filter] at hq; rw [Finset.mem_singleton]
      by_contra hqp; exact hq.2 (hω q hqp)
    simpa [hammingDist] using (Finset.card_le_card hsub).trans (by simp)
  have hhdR : (hammingDist ω ω' : ℝ) ≤ 1 := by exact_mod_cast hhd
  simpa only [mul_one] using (abs_traceScaled_sub_le hm ω ω').trans
    (mul_le_mul_of_nonneg_left hhdR (by positivity))

/-- `spectralMoment · m` has bounded differences with constant `2 * m / n^2` on `EdgeConfig n`. -/
theorem hasBoundedDifferences_spectralMoment {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    HasBoundedDifferences (fun ω : EdgeConfig n ↦ spectralMoment ω m)
      (fun _ : UpperPair n ↦ 2 * (m : ℝ) / (n : ℝ) ^ 2) := by
  have h := (hasBoundedDifferences_traceScaled (n := n) hm).const_mul (n : ℝ)⁻¹
  have hfun : (fun ω : EdgeConfig n ↦ (n : ℝ)⁻¹ * traceScaled m ω) =
      fun ω ↦ spectralMoment ω m := funext fun ω ↦ (spectralMoment_eq_inv_mul_traceScaled hm ω).symm
  rw [hfun] at h
  refine h.mono fun _ ↦ ?_
  rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg n)]; ring_nf; rfl

/-- Cardinality bound `#{p : UpperPair n} ≤ n^2 / 2`. -/
theorem card_upperPair_le (n : ℕ) : (Fintype.card (UpperPair n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  let f : UpperPair n ⊕ UpperPair n → Fin n × Fin n :=
    Sum.elim (fun p ↦ (p.1.1, p.1.2)) (fun p ↦ (p.1.2, p.1.1))
  have hf : Function.Injective f := fun a b hab ↦ by
    rcases a with a | a <;> rcases b with b | b <;> dsimp [f] at hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exfalso; simp only [Prod.mk.injEq, Fin.ext_iff] at hab
      exact absurd a.2 (by have := b.2; rw [Fin.lt_def] at *; omega)
    · exfalso; simp only [Prod.mk.injEq, Fin.ext_iff] at hab
      exact absurd a.2 (by have := b.2; rw [Fin.lt_def] at *; omega)
    · exact congrArg Sum.inr
        (Subtype.ext (Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)))
  have hnat : 2 * Fintype.card (UpperPair n) ≤ n ^ 2 := by
    simpa [Fintype.card_sum, two_mul, sq] using Fintype.card_le_of_injective f hf
  linarith [show (2 : ℝ) * Fintype.card (UpperPair n) ≤ (n : ℝ) ^ 2 from by exact_mod_cast hnat]

private lemma tendsto_exp_neg_mul_succ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * c)) atTop (nhds 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hc))).congr
      fun n ↦ by dsimp [Function.comp_def]; exact congrArg Real.exp (by ring)

private lemma summable_exp_neg_mul_succ {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * c)) := by
  refine (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).of_nonneg_of_le
      (fun _ ↦ Real.exp_nonneg _) fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

/-- **Quantitative Statement 3.1**: conditional on any vertex embedding `X`,
`μ_n(P_m)` concentrates around `E[μ_n(P_m) | X]` with tail `2 * exp (-n^2 s^2 / m^2)`. -/
theorem sgbmEdgeMeasure_abs_spectralMoment_sub_integral_ge_le {d n k m : ℕ} [NeZero n]
    (hm : 1 ≤ m) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (X : Fin n → UnitAddTorus (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    (sgbmEdgeMeasure σ h_in h_out X).real
        {ω | s ≤ |spectralMoment ω m -
          ∫ ω', spectralMoment ω' m ∂sgbmEdgeMeasure σ h_in h_out X|} ≤
      2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (m : ℝ) ^ 2) := by
  have hbd := hasBoundedDifferences_spectralMoment (n := n) hm
  by_cases hn1 : n = 1
  · subst hn1
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
      exact (measureReal_le_one).trans (by norm_num)
    · have : IsEmpty (UpperPair 1) := ⟨fun p ↦ by omega⟩
      have hzero : (∑ _ : UpperPair 1, (2 * (m : ℝ) / (1 : ℝ) ^ 2) ^ 2) = 0 := by simp
      rw [sgbmEdgeMeasure_def, hbd.measureReal_abs_sub_integral_ge_eq_zero _ hzero hs_pos]
      positivity
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hcard_pos : 0 < Fintype.card (UpperPair n) :=
      Fintype.card_pos_iff.mpr ⟨⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩, by simp [Fin.lt_def]⟩⟩
    have htail := hbd.measureReal_abs_sub_integral_ge_le
      (fun p ↦ ProbabilityTheory.bernoulliMeasure true false (sgbmEdgeProb σ h_in h_out X p))
      (measurable_spectralMoment m) hs
    rw [← sgbmEdgeMeasure_def] at htail
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    set C : ℝ := ∑ _ : UpperPair n, (2 * (m : ℝ) / (n : ℝ) ^ 2) ^ 2
    have hC_eq : C = (Fintype.card (UpperPair n) : ℝ) * (4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 4) := by
      simp only [C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC_pos : 0 < C := by rw [hC_eq]; exact mul_pos (Nat.cast_pos.mpr hcard_pos) (by positivity)
    have hC_le : C ≤ 2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [hC_eq]
      calc (Fintype.card (UpperPair n) : ℝ) * (4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 4)
          ≤ ((n : ℝ) ^ 2 / 2) * (4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 4) := by
            gcongr; exact card_upperPair_le n
        _ = 2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; norm_num
    rw [div_le_div_iff₀ hC_pos (pow_pos hm_pos 2)]
    have hprod : (n : ℝ) ^ 2 * s ^ 2 * C ≤ 2 * s ^ 2 * (m : ℝ) ^ 2 := by
      calc (n : ℝ) ^ 2 * s ^ 2 * C
          ≤ (n : ℝ) ^ 2 * s ^ 2 * (2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by gcongr
        _ = 2 * s ^ 2 * (m : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    linarith

/-- **Statement 3.1**: uniformly over all `X` and `σ`, `μ_n(P_m)` concentrates
around `E[μ_n(P_m) | X]` as `n → ∞`. -/
theorem statement_3_1 {d k m : ℕ} (hm : 1 ≤ m) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {ε' ε : ℝ} (hε' : 0 < ε') (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ < n →
      ∀ (σ : Fin n → Fin k) (X : Fin n → UnitAddTorus (Fin d)),
        (sgbmEdgeMeasure σ h_in h_out X).real
            {ω | ε' ≤ |spectralMoment ω m -
              ∫ ω', spectralMoment ω' m ∂sgbmEdgeMeasure σ h_in h_out X|} < ε := by
  have hc : 0 < ε' ^ 2 / (m : ℝ) ^ 2 := by positivity
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (ε' ^ 2 / (m : ℝ) ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const hc
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) ^ 2 * ε' ^ 2 / (m : ℝ) ^ 2))
      atTop (nhds 0) := by
    have hexp := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul 2
    simpa only [mul_zero] using hexp.congr fun n ↦ by
      dsimp [Function.comp_def]; exact congrArg (fun u ↦ 2 * Real.exp u) (by ring)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨n₀, fun n _ hn σ X ↦ ?_⟩
  have hmem := hn₀ n hn.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  exact (sgbmEdgeMeasure_abs_spectralMoment_sub_integral_ge_le hm σ h_in h_out X hε'.le).trans_lt
    hmem

/-- Borel–Cantelli summability of the conditional concentration tail in Statement 3.1. -/
theorem summable_sgbmEdgeMeasure_abs_spectralMoment_sub_integral {d k m : ℕ} (hm : 1 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ n : ℕ, Fin n → Fin k) (X : ∀ n : ℕ, Fin n → UnitAddTorus (Fin d))
    {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ (sgbmEdgeMeasure (σ (n + 1)) h_in h_out (X (n + 1))).real
      {ω | s ≤ |spectralMoment ω m -
        ∫ ω', spectralMoment ω' m ∂sgbmEdgeMeasure (σ (n + 1)) h_in h_out (X (n + 1))|}) := by
  have hsum := (summable_exp_neg_mul_succ (by positivity : 0 < s ^ 2 / (m : ℝ) ^ 2)).mul_left 2
  refine hsum.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  refine (sgbmEdgeMeasure_abs_spectralMoment_sub_integral_ge_le hm _ h_in h_out _ hs.le).trans ?_
  gcongr
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  rw [show -((n + 1 : ℕ) : ℝ) ^ 2 * s ^ 2 / (m : ℝ) ^ 2 =
      -(((n + 1 : ℕ) : ℝ) ^ 2 * (s ^ 2 / (m : ℝ) ^ 2)) by ring,
    show -((n + 1 : ℕ) : ℝ) * (s ^ 2 / (m : ℝ) ^ 2) =
      -(((n + 1 : ℕ) : ℝ) * (s ^ 2 / (m : ℝ) ^ 2)) by ring]
  gcongr

/-- Conditional expected `m`-th moment `E[μ_n(P_m) | X]`. -/
noncomputable def condSpectralMoment {d n k : ℕ} [NeZero n] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (X : Fin n → UnitAddTorus (Fin d)) : ℝ :=
  ∫ ω, spectralMoment ω m ∂sgbmEdgeMeasure σ h_in h_out X

theorem condSpectralMoment_def {d n k : ℕ} [NeZero n] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) :
    condSpectralMoment σ h_in h_out m =
      fun X ↦ ∫ ω, spectralMoment ω m ∂sgbmEdgeMeasure σ h_in h_out X := by rfl

@[simp]
theorem condSpectralMoment_apply {d n k : ℕ} [NeZero n] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (X : Fin n → UnitAddTorus (Fin d)) :
    condSpectralMoment σ h_in h_out m X =
      ∫ ω, spectralMoment ω m ∂sgbmEdgeMeasure σ h_in h_out X := by rfl

theorem measurable_condSpectralMoment {d n k : ℕ} [NeZero n] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) : Measurable (condSpectralMoment σ h_in h_out m) := by
  have hsum : ∀ X, condSpectralMoment σ h_in h_out m X =
      ∑ ω : EdgeConfig n, (sgbmEdgeMeasure σ h_in h_out X).real {ω} * spectralMoment ω m := by
    intro X; rw [condSpectralMoment_apply, MeasureTheory.integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul]
  simp_rw [funext hsum]
  refine Finset.measurable_sum _ fun ω _ ↦ Measurable.mul_const ?_ _
  simp_rw [sgbmEdgeMeasure_singleton_real]
  refine Finset.measurable_prod _ fun p _ ↦ ?_
  have hsub := (@measurable_pi_apply (Fin n) (fun _ ↦ UnitAddTorus (Fin d)) _ p.1.1).sub
    (@measurable_pi_apply (Fin n) (fun _ ↦ UnitAddTorus (Fin d)) _ p.1.2)
  have hm : Measurable (fun X ↦ (sgbmEdgeProb σ h_in h_out X p : ℝ)) := by
    by_cases h : σ p.1.1 = σ p.1.2
    · simpa [sgbmEdgeProb_coe, h, Function.comp_def] using hm_in.comp hsub
    · simpa [sgbmEdgeProb_coe, h, Function.comp_def] using hm_out.comp hsub
  cases h : ω p
  · simpa [Pi.sub_def] using (measurable_const (a := (1 : ℝ))).sub hm
  · simpa using hm

private lemma integral_walkProd_eq_of_notMem_range {d n k m : ℕ} [NeZero m] (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {i : Fin n} {X X' : Fin n → UnitAddTorus (Fin d)} (hX : ∀ j, j ≠ i → X j = X' j)
    {α : Fin m → Fin n} (hi : i ∉ Set.range α) :
    (∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
        ∂sgbmEdgeMeasure σ h_in h_out X) =
      ∫ ω, (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1)))
        ∂sgbmEdgeMeasure σ h_in h_out X' := by
  classical
  by_cases hloop : ∃ t : Fin m, α t = α (t + 1)
  · obtain ⟨t, ht⟩ := hloop
    have hz : ∀ ω : EdgeConfig n, ∏ s : Fin m, adjMatrixOfEdges ω (α s) (α (s + 1)) = 0 :=
      fun ω ↦ Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht]; exact adjMatrixOfEdges_diag ω _)
    simp_rw [hz, integral_zero]
  · push Not at hloop
    let eStep (t : Fin m) : UpperPair n :=
      if h : α t < α (t + 1) then ⟨(α t, α (t + 1)), h⟩
      else ⟨(α (t + 1), α t), lt_of_le_of_ne (not_lt.mp h) (hloop t).symm⟩
    have heStep : ∀ ω t, edgeBit ω (α t) (α (t + 1)) = ω (eStep t) := fun ω t ↦ by
      dsimp [eStep]; split_ifs with h
      · exact edgeBit_lt ω h
      · exact edgeBit_gt ω (lt_of_le_of_ne (not_lt.mp h) (hloop t).symm)
    let E : Set (EdgeConfig n) := {ω | ∀ t : Fin m, edgeBit ω (α t) (α (t + 1)) = true}
    let s : UpperPair n → Set Bool := fun p ↦ if p ∈ Set.range eStep then {true} else Set.univ
    have hE_eq : E = Set.univ.pi s := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_univ_pi, heStep]
      refine ⟨fun h p ↦ ?_, fun h t ↦ by have ht := h (eStep t); simpa [s] using ht⟩
      dsimp [s]; split_ifs with hp
      · obtain ⟨t, rfl⟩ := hp; simp [h t]
      · simp
    have hind : ∀ ω : EdgeConfig n,
        (∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1))) = E.indicator (fun _ ↦ (1 : ℝ)) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω]
          exact Finset.prod_eq_one fun t _ ↦ by simp [hω t]
        · rw [Set.indicator_of_notMem hω]
          obtain ⟨t, ht⟩ : ∃ t : Fin m, edgeBit ω (α t) (α (t + 1)) ≠ true := by
            simpa [E] using hω
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
    simp_rw [hind, integral_indicator (MeasurableSet.of_discrete (s := E)), setIntegral_const,
      smul_eq_mul, mul_one, hE_eq, MeasureTheory.measureReal_def, sgbmEdgeMeasure_def,
      Measure.pi_pi]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp [s]; split_ifs with hp
    · obtain ⟨t, rfl⟩ := hp
      have hne1 : (eStep t).1.1 ≠ i := by dsimp [eStep]; split_ifs <;> exact fun heq ↦ hi ⟨_, heq⟩
      have hne2 : (eStep t).1.2 ≠ i := by dsimp [eStep]; split_ifs <;> exact fun heq ↦ hi ⟨_, heq⟩
      rw [show sgbmEdgeProb σ h_in h_out X (eStep t) = sgbmEdgeProb σ h_in h_out X' (eStep t) from
        Subtype.ext (by simp only [sgbmEdgeProb_coe, hX _ hne1, hX _ hne2])]
    · simp

/-- `condSpectralMoment` has bounded differences with coordinate bound `m / n` on `(T^d)^n`. -/
theorem hasBoundedDifferences_condSpectralMoment {d n k m : ℕ} [NeZero n] (hm : 1 ≤ m)
    (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    HasBoundedDifferences (condSpectralMoment σ h_in h_out m)
      (fun _ : Fin n ↦ (m : ℝ) / (n : ℝ)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  rw [hasBoundedDifferences_iff]
  intro i X X' hX
  let fWalk : (Fin m → Fin n) → EdgeConfig n → ℝ :=
    fun α ω ↦ ∏ t : Fin m, adjMatrixOfEdges ω (α t) (α (t + 1))
  have hexp : ∀ Y : Fin n → UnitAddTorus (Fin d), condSpectralMoment σ h_in h_out m Y =
      ((n : ℝ) ^ m)⁻¹ * ∑ α : Fin m → Fin n, ∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out Y :=
    fun Y ↦ by
      rw [condSpectralMoment_apply]
      simp_rw [spectralMoment_apply, trace_pow_eq_sum_walk]
      rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  rw [hexp X, hexp X', ← mul_sub, abs_mul, abs_inv, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n), ← Finset.sum_sub_distrib]
  let W := Finset.univ.filter fun α : Fin m → Fin n ↦ i ∈ Set.range α
  have hsum_le : |∑ α : Fin m → Fin n,
        ((∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X) -
          ∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X')| ≤ (W.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Fin m → Fin n ↦ i ∈ Set.range α)]
    have hz : ∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin n ↦ i ∉ Set.range α),
        |(∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X) -
          ∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X'| = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        rw [Finset.mem_filter] at hα
        rw [integral_walkProd_eq_of_notMem_range σ h_in h_out hX hα.2, sub_self, abs_zero]
    rw [hz, add_zero]
    have hbound : ∀ (Y : Fin n → UnitAddTorus (Fin d)) (α : Fin m → Fin n),
        (∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out Y) ∈ Set.Icc (0 : ℝ) 1 := fun Y α ↦
      ⟨integral_nonneg fun ω ↦ Finset.prod_nonneg fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1,
        (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦
          Finset.prod_le_one₀ (fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).1)
            (fun t _ ↦ (adjMatrixOfEdges_mem_Icc ω _ _).2)).trans_eq (by simp)⟩
    refine (Finset.sum_le_sum fun α _ ↦ (?_ : |_| ≤ (1 : ℝ))).trans_eq (by simp [W])
    rw [abs_sub_le_iff]
    constructor <;> linarith [(hbound X α).1, (hbound X α).2, (hbound X' α).1, (hbound X' α).2]
  have hW_sub : W ⊆ Finset.univ.biUnion fun t : Fin m ↦
      Finset.univ.filter fun α : Fin m → Fin n ↦ α t = i := fun α hα ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hα
    obtain ⟨t, ht⟩ := hα
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, by simp [ht]⟩
  have hW_card : W.card ≤ m * n ^ (m - 1) :=
    (Finset.card_le_card hW_sub).trans <| Finset.card_biUnion_le.trans_eq <| by
      simp [card_filter_eval_eq]
  have hW_cast : (W.card : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) := by exact_mod_cast hW_card
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  calc ((n : ℝ) ^ m)⁻¹ * |∑ α : Fin m → Fin n,
        ((∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X) -
          ∫ ω, fWalk α ω ∂sgbmEdgeMeasure σ h_in h_out X')|
      ≤ ((n : ℝ) ^ m)⁻¹ * (W.card : ℝ) := by gcongr
    _ ≤ ((n : ℝ) ^ m)⁻¹ * ((m : ℝ) * (n : ℝ) ^ (m - 1)) := by gcongr
    _ = (m : ℝ) / (n : ℝ) := by
        rw [hpow]; have hpn : (n : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hn0; field_simp [hn0, hpn]

theorem integrable_spectralMoment_joint {d n k m : ℕ} [NeZero n] (hm : 1 ≤ m)
    (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦ spectralMoment p.2 m)
      (sgbmJointMeasure σ hm_in hm_out h_in h_out) :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_spectralMoment m).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using abs_spectralMoment_le_one hm p.2)

theorem integral_condSpectralMoment_eq_joint {d n k m : ℕ} [NeZero n] (hm : 1 ≤ m)
    (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ X, condSpectralMoment σ h_in h_out m X ∂sgbmVertexMeasure d n =
      ∫ p, spectralMoment p.2 m ∂sgbmJointMeasure σ hm_in hm_out h_in h_out := by
  rw [integral_sgbmJointMeasure σ hm_in hm_out h_in h_out
    (integrable_spectralMoment_joint hm σ hm_in hm_out h_in h_out)]
  rfl

/-- **Quantitative Statement 3.2**: `E[μ_n(P_m) | X]` concentrates around
`E[μ_n(P_m)]` with exponential tail `2 * exp (-2 * n * s^2 / m^2)`. -/
theorem sgbmVertexMeasure_abs_condSpectralMoment_sub_integral_ge_le {d n k m : ℕ} [NeZero n]
    (hm : 1 ≤ m) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) :
    (sgbmVertexMeasure d n).real
        {X | s ≤ |condSpectralMoment σ h_in h_out m X -
          ∫ p, spectralMoment p.2 m ∂sgbmJointMeasure σ hm_in hm_out h_in h_out|} ≤
      2 * Real.exp (-2 * (n : ℝ) * s ^ 2 / (m : ℝ) ^ 2) := by
  rw [← integral_condSpectralMoment_eq_joint hm σ hm_in hm_out h_in h_out, sgbmVertexMeasure_def]
  have htail := (hasBoundedDifferences_condSpectralMoment hm σ h_in
    h_out).measureReal_abs_sub_integral_ge_le (fun _ ↦ volume)
      (measurable_condSpectralMoment σ hm_in hm_out h_in h_out m) hs
  refine htail.trans_eq ?_
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0, hm0]

/-- **Statement 3.2**: `P_X(|E[μ_n(P_m) | X] - E[μ_n(P_m)]| ≥ s) → 0`
as `n → ∞`. -/
theorem statement_3_2 {d k m : ℕ} (hm : 1 ≤ m) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ n : ℕ, Fin n → Fin k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (sgbmVertexMeasure d (n + 1)).real
        {X | s ≤ |condSpectralMoment (σ (n + 1)) h_in h_out m X -
          ∫ p, spectralMoment p.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|})
      atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s ^ 2 / (m : ℝ) ^ 2))
      atTop (nhds 0) := by
    have h :=
      (tendsto_exp_neg_mul_succ (by positivity : 0 < 2 * s ^ 2 / (m : ℝ) ^ 2)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n ↦ by congr 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ measureReal_nonneg) fun n ↦
    sgbmVertexMeasure_abs_condSpectralMoment_sub_integral_ge_le hm _ hm_in hm_out h_in h_out hs.le

/-- **Combined concentration under `sgbmJointMeasure`** (`main.tex:606-621`): combining
Statements 3.1 and 3.2 yields the two-term exponential deviation bound for `μ_n(P_m)`. -/
theorem sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le {d n k m : ℕ} [NeZero n]
    (hm : 1 ≤ m) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).real
        {p | s ≤ |spectralMoment p.2 m -
          ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure σ hm_in hm_out h_in h_out|} ≤
      2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * s ^ 2 / (2 * (m : ℝ) ^ 2)) := by
  set μ := ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure σ hm_in hm_out h_in h_out
  let E : Set ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
    {p | s ≤ |spectralMoment p.2 m - μ|}
  let E₁ : Set ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
    {p | s / 2 ≤ |spectralMoment p.2 m - condSpectralMoment σ h_in h_out m p.1|}
  let E₂ : Set ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
    {p | s / 2 ≤ |condSpectralMoment σ h_in h_out m p.1 - μ|}
  have hsub : E ⊆ E₁ ∪ E₂ := fun p hp ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [E, E₁, E₂, Set.mem_ofPred_eq, not_le] at hp hnot
    linarith [abs_sub_le (spectralMoment p.2 m) (condSpectralMoment σ h_in h_out m p.1) μ]
  have hmE₁ : MeasurableSet E₁ := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((measurable_spectralMoment m).comp measurable_snd).sub
      ((measurable_condSpectralMoment σ hm_in hm_out h_in h_out m).comp measurable_fst)))
  have hmE₂ : MeasurableSet {X : Fin n → UnitAddTorus (Fin d) |
      s / 2 ≤ |condSpectralMoment σ h_in h_out m X - μ|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_condSpectralMoment σ hm_in hm_out h_in h_out m).sub_const μ))
  have hs2 : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have h1_enn : sgbmJointMeasure σ hm_in hm_out h_in h_out E₁ ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2))) := by
    rw [sgbmJointMeasure_def, Measure.compProd_apply hmE₁]
    calc ∫⁻ X, sgbmEdgeKernel σ hm_in hm_out h_in h_out X (Prod.mk X ⁻¹' E₁) ∂sgbmVertexMeasure d n
        ≤ ∫⁻ _ : Fin n → UnitAddTorus (Fin d),
            ENNReal.ofReal (2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2)))
            ∂sgbmVertexMeasure d n := by
          refine lintegral_mono fun X ↦ ?_
          rw [sgbmEdgeKernel_apply]
          have hpre : Prod.mk X ⁻¹' E₁ = {ω | s / 2 ≤ |spectralMoment ω m -
              ∫ ω', spectralMoment ω' m ∂sgbmEdgeMeasure σ h_in h_out X|} := rfl
          rw [hpre, ← MeasureTheory.ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal
            ((sgbmEdgeMeasure_abs_spectralMoment_sub_integral_ge_le hm σ h_in h_out X
              hs2).trans_eq ?_)
          congr 2; ring
      _ = ENNReal.ofReal (2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2))) := by simp
  have h1 : (sgbmJointMeasure σ hm_in hm_out h_in h_out).real E₁ ≤
      2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2)) := by
    rw [MeasureTheory.measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1_enn
  have h2 : (sgbmJointMeasure σ hm_in hm_out h_in h_out).real E₂ ≤
      2 * Real.exp (-(n : ℝ) * s ^ 2 / (2 * (m : ℝ) ^ 2)) := by
    have hE₂ : E₂ = Prod.fst ⁻¹' {X | s / 2 ≤ |condSpectralMoment σ h_in h_out m X - μ|} := rfl
    rw [hE₂, MeasureTheory.measureReal_def, ← Measure.fst_apply hmE₂, sgbmJointMeasure_fst,
      ← MeasureTheory.measureReal_def]
    refine (sgbmVertexMeasure_abs_condSpectralMoment_sub_integral_ge_le hm σ hm_in hm_out h_in h_out
      hs2).trans_eq ?_
    congr 2; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le E₁ E₂).trans (add_le_add h1 h2))

/-- Single-exponential combined concentration tail bound under `sgbmJointMeasure`. -/
theorem sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le_exp {d n k m : ℕ} [NeZero n]
    (hm : 1 ≤ m) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 0 ≤ s) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).real
        {p | s ≤ |spectralMoment p.2 m -
          ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure σ hm_in hm_out h_in h_out|} ≤
      4 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2)) := by
  refine (sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le hm σ hm_in hm_out h_in h_out
    hs).trans ?_
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    nlinarith
  have hm_pos : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
  have he1 : -(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2) ≤
      -(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hm_pos hm_pos]
    have hsn := mul_le_mul_of_nonneg_right hn1 (sq_nonneg s)
    nlinarith [hm_pos]
  have he2 : -(n : ℝ) * s ^ 2 / (2 * (m : ℝ) ^ 2) ≤
      -(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hm2_pos hm_pos]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg s) (sq_nonneg (m : ℝ)))]
  calc 2 * Real.exp (-(n : ℝ) ^ 2 * s ^ 2 / (4 * (m : ℝ) ^ 2)) +
        2 * Real.exp (-(n : ℝ) * s ^ 2 / (2 * (m : ℝ) ^ 2))
      ≤ 2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2)) +
          2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2)) := by gcongr
    _ = 4 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2)) := by ring

/-- **Convergence in probability** (`\eqref{converge_in_prob}`): for `s > 0`,
`P(|μ_n(P_m) - E[μ_n(P_m)]| ≥ s) → 0` as `n → ∞`. -/
theorem tendsto_sgbmJointMeasure_abs_spectralMoment_sub_integral {d k m : ℕ} (hm : 1 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ n : ℕ, Fin n → Fin k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out).real
        {p | s ≤ |spectralMoment p.2 m -
          ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|})
      atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 4 * Real.exp (-((n + 1 : ℕ) : ℝ) * s ^ 2 / (4 * (m : ℝ) ^ 2)))
      atTop (nhds 0) := by
    have h := (tendsto_exp_neg_mul_succ
      (by positivity : 0 < s ^ 2 / (4 * (m : ℝ) ^ 2))).const_mul 4
    rw [mul_zero] at h
    refine h.congr fun n ↦ by congr 2; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ measureReal_nonneg) fun n ↦
    sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le_exp hm _ hm_in hm_out h_in h_out hs.le

/-- **Borel–Cantelli summability** under `sgbmJointMeasure`: for every `s > 0` and `m ≥ 1`,
the deviation tail probabilities are summable over `n`. -/
theorem summable_sgbmJointMeasure_abs_spectralMoment_sub_integral {d k m : ℕ} (hm : 1 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ n : ℕ, Fin n → Fin k) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ (sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out).real
      {p | s ≤ |spectralMoment p.2 m -
        ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|}) := by
  have hsum := (summable_exp_neg_mul_succ
    (by positivity : 0 < s ^ 2 / (4 * (m : ℝ) ^ 2))).mul_left 4
  refine hsum.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  refine (sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le_exp hm _ hm_in hm_out h_in h_out
    hs.le).trans_eq ?_
  congr 2; ring

/-- `ENNReal` finite-sum form of Borel–Cantelli summability under `sgbmJointMeasure`. -/
theorem tsum_sgbmJointMeasure_abs_spectralMoment_sub_integral_lt_top {d k m : ℕ} (hm : 1 ≤ m)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (σ : ∀ n : ℕ, Fin n → Fin k) {s : ℝ} (hs : 0 < s) :
    (∑' n : ℕ, (sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out)
      {p | s ≤ |spectralMoment p.2 m -
        ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|}) < ⊤ := by
  have hsum := summable_sgbmJointMeasure_abs_spectralMoment_sub_integral hm hm_in hm_out h_in h_out
    σ hs
  have hrew : ∀ n : ℕ, (sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out)
      {p | s ≤ |spectralMoment p.2 m -
        ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|} =
      ENNReal.ofReal ((sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out).real
        {p | s ≤ |spectralMoment p.2 m -
          ∫ q, spectralMoment q.2 m ∂sgbmJointMeasure (σ (n + 1)) hm_in hm_out h_in h_out|}) :=
    fun n ↦ (MeasureTheory.ofReal_measureReal (measure_ne_top _ _)).symm
  simp_rw [hrew]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_lt_top

end Concentration

end Papers.arxiv_2508_00893
