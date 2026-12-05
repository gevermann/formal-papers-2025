module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_10628.FourierEstimates
public import Papers.arxiv_2504_10628.FunctionSpaces
public import Papers.arxiv_2504_10628.WeakDerivatives1D

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Assumptions 1.1–1.2, Nemytskii $L^2(\mathbb{R})$ Estimates, and Real Plancherel Inversion

This module formalizes Assumptions 1.1 and 1.2 of Efendiev–Vougalter (`arXiv:2504.10628`),
the kernel quantity $q > 0$, the Nemytskii composition estimates, time-slice $L^2(\mathbb{R})$
extraction and Cauchy–Schwarz, and real Plancherel inversion for Hermitian-symmetric
$L^2(\mathbb{R}; \mathbb{C})$
functions.

## Main declarations

* `Assumption11`, `Assumption11.exists_ne_zero`, `kernelQ`, `kernelQ_pos`,
  `int_abs_le_kernelQ`, `int_abs_sixth_le_kernelQ` — kernel hypotheses (Assumption 1.1) and
  $q := \sqrt{\|G\|_{L^1(\mathbb{R})}^2 + \|G^{(6)}\|_{L^1(\mathbb{R})}^2} \in (0, \infty)$.
* `Assumption12`, `nemytskiiSlice`, `memLp_nemytskiiSlice`, `nemytskiiSliceLp`,
  `norm_nemytskiiSliceLp_le`, `norm_nemytskiiSliceLp_sub_le` — Carathéodory, linear-growth, and
  Lipschitz hypotheses (Assumption 1.2) together with the
  $L^2(\mathbb{R})$ bounds `\label{lubs}` and `\label{lipl2}`.
* `stripSlice`, `ae_memLp_stripSlice`, `stripSliceLp`, `integral_norm_sq_stripSlice`,
  `integral_norm_stripSlice_le_sqrt_mul_norm` — time-slice extraction and Cauchy–Schwarz.
* `IsHermitianLp`, `isHermitianLp_fourier1DRealLp`, `invFourierRealSlice`,
  `fourier1DRealLp_invFourierRealSlice_of_hermitian`, `norm_invFourierRealSlice_of_hermitian` —
  unitary real Plancherel inversion on Hermitian-symmetric $L^2(\mathbb{R}; \mathbb{C})$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`):
  * Assumption 1.1 & `\label{g}`: `Assumption11`, `kernelQ`, `kernelQ_pos`.
  * Assumption 1.2, `\label{lip}`: `Assumption12`.
  * `\label{lubs}`, `\label{lipl2}`: `norm_nemytskiiSliceLp_le`, `norm_nemytskiiSliceLp_sub_le`.
  * `\label{sch}`, `\label{sch2}`: `integral_norm_stripSlice_le_sqrt_mul_norm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Kernel Hypotheses (Assumption 1.1) and Technical Quantity $q$ -/

/-- Assumption 1.1 of `arXiv:2504.10628`: $G : \mathbb{R} \to \mathbb{R}$ does not vanish
identically on $\mathbb{R}$, and $G, \frac{d^6 G}{dx^6} \in L^1(\mathbb{R})$. -/
structure Assumption11 (G : ℝ → ℝ) : Prop where
  not_ae_zero : ¬(G =ᵐ[volume] 0)
  integrable : Integrable G volume
  hasWeakSixthDeriv : ∃ G6 : ℝ → ℝ, HasWeakIterDeriv1D 6 G G6 ∧ Integrable G6 volume

/-- Non-vanishing of $G$ at some point $x \in \mathbb{R}$ under Assumption 1.1. -/
theorem Assumption11.exists_ne_zero {G : ℝ → ℝ} (hG : Assumption11 G) :
    ∃ x : ℝ, G x ≠ 0 := by
  by_contra h
  push Not at h
  exact hG.not_ae_zero (.of_forall h)

/-- Technical kernel quantity:
$q := \sqrt{\|G\|_{L^1(\mathbb{R})}^2 + \|G^{(6)}\|_{L^1(\mathbb{R})}^2}$. -/
@[expose] def kernelQ (G G6 : ℝ → ℝ) : ℝ :=
  Real.sqrt ((∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2)

/-- Definitional unfolding of `kernelQ`. -/
theorem kernelQ_def (G G6 : ℝ → ℝ) :
    kernelQ G G6 = Real.sqrt ((∫ x : ℝ, |G x|) ^ 2 + (∫ x : ℝ, |G6 x|) ^ 2) :=
  rfl

lemma kernelQ_nonneg (G G6 : ℝ → ℝ) : 0 ≤ kernelQ G G6 :=
  Real.sqrt_nonneg _

/-- Positivity $0 < q < \infty$ when $G \in L^1(\mathbb{R})$ does not vanish identically. -/
theorem kernelQ_pos {G : ℝ → ℝ} (G6 : ℝ → ℝ) (hG_ne : ¬(G =ᵐ[volume] 0))
    (hG_int : Integrable G volume) : 0 < kernelQ G G6 := by
  have h1_nonneg : 0 ≤ ∫ x : ℝ, |G x| := integral_nonneg fun _ ↦ abs_nonneg _
  have h1_ne : (∫ x : ℝ, |G x|) ≠ 0 := by
    intro h0
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hG_int.norm] at h0
    refine hG_ne (h0.mono fun x hx ↦ ?_)
    exact abs_eq_zero.mp hx
  have h1_pos : 0 < ∫ x : ℝ, |G x| := lt_of_le_of_ne h1_nonneg (Ne.symm h1_ne)
  dsimp only [kernelQ]
  refine Real.sqrt_pos.mpr ?_
  have h2_nonneg : 0 ≤ (∫ x : ℝ, |G6 x|) ^ 2 := sq_nonneg _
  nlinarith

/-- Upper bound $\|G\|_{L^1(\mathbb{R})} \le q$. -/
theorem int_abs_le_kernelQ (G G6 : ℝ → ℝ) :
    ∫ x : ℝ, |G x| ≤ kernelQ G G6 := by
  have h1 : 0 ≤ ∫ x : ℝ, |G x| := integral_nonneg fun _ ↦ abs_nonneg _
  dsimp only [kernelQ]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg (∫ x : ℝ, |G6 x|)]

/-- Upper bound $\|G^{(6)}\|_{L^1(\mathbb{R})} \le q$. -/
theorem int_abs_sixth_le_kernelQ (G G6 : ℝ → ℝ) :
    ∫ x : ℝ, |G6 x| ≤ kernelQ G G6 := by
  have h2 : 0 ≤ ∫ x : ℝ, |G6 x| := integral_nonneg fun _ ↦ abs_nonneg _
  dsimp only [kernelQ]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [sq_nonneg (∫ x : ℝ, |G x|)]

/-! ### 2. Nonlinearity Hypotheses (Assumption 1.2) and Nemytskii $L^2(\mathbb{R})$ Estimates -/

/-- Assumption 1.2 of `arXiv:2504.10628`: $F(u, x) : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
satisfies the Carathéodory condition (`meas_right` + continuity in $u$ from `lipschitz`), the
linear growth bound $|F(u, x)| \le k |u| + h(x)$ with $k > 0$ and
$h \in L^2(\mathbb{R}; \mathbb{R}^+)$, and global Lipschitz continuity
$|F(u_1, x) - F(u_2, x)| \le l |u_1 - u_2|$ with $l > 0$. -/
structure Assumption12 (F : ℝ → ℝ → ℝ) where
  meas_right : ∀ u : ℝ, Measurable (F u)
  /-- Linear growth slope constant $k > 0$. -/
  k : ℝ
  k_pos : 0 < k
  /-- Nonnegative offset $h \in L^2(\mathbb{R}; \mathbb{R}^+)$. -/
  h : ℝ → ℝ
  h_nonneg : ∀ x : ℝ, 0 ≤ h x
  h_memLp : MemLp h 2 (volume : Measure ℝ)
  growth : ∀ u x : ℝ, |F u x| ≤ k * |u| + h x
  /-- Global Lipschitz constant $l > 0$. -/
  l : ℝ
  l_pos : 0 < l
  lipschitz : ∀ u₁ u₂ x : ℝ, |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|

/-- Spatial Nemytskii composition $x \mapsto F(v(x), x)$. -/
@[expose] def nemytskiiSlice (F : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  F (v x) x

/-- Definitional unfolding of `nemytskiiSlice`. -/
theorem nemytskiiSlice_def (F : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    nemytskiiSlice F v x = F (v x) x :=
  rfl

/-- Carathéodory measurability of $x \mapsto F(v(x), x)$ for `AEStronglyMeasurable` $v$. -/
theorem aestronglyMeasurable_nemytskiiSlice {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v : ℝ → ℝ} (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (nemytskiiSlice F v) volume := by
  let v₀ : ℝ → ℝ := hv.mk v
  have hv₀ : Measurable v₀ := hv.measurable_mk
  let s := SimpleFunc.approxOn v₀ hv₀ Set.univ 0 trivial
  have hmeas_approx : ∀ n : ℕ, Measurable (fun x : ℝ ↦ F (s n x) x) := by
    intro n
    have heq : (fun x : ℝ ↦ F (s n x) x) =
        fun x : ℝ ↦ ∑ y ∈ (s n).range, Set.indicator ((s n) ⁻¹' {y}) (F y) x := by
      ext x
      have hx_mem : s n x ∈ (s n).range := SimpleFunc.mem_range_self (s n) x
      rw [Finset.sum_eq_single (s n x)]
      · simp
      · intro y _ hy
        simp [Set.indicator_of_notMem, Ne.symm hy]
      · intro hnot
        exact False.elim (hnot hx_mem)
    rw [heq]
    refine Finset.measurable_sum _ fun y _ ↦ ?_
    exact (hF.meas_right y).indicator ((s n).measurableSet_fiber y)
  have htend : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ F (s n x) x) atTop (𝓝 (F (v₀ x) x)) := by
    intro x
    have hcont : Continuous (fun u : ℝ ↦ F u x) := by
      rw [Metric.continuous_iff]
      intro u ε hε
      refine ⟨ε / hF.l, div_pos hε hF.l_pos, fun u' hu' ↦ ?_⟩
      rw [Real.dist_eq] at hu' ⊢
      calc |F u' x - F u x|
          ≤ hF.l * |u' - u| := hF.lipschitz u' u x
        _ < hF.l * (ε / hF.l) := mul_lt_mul_of_pos_left hu' hF.l_pos
        _ = ε := mul_div_cancel₀ ε hF.l_pos.ne'
    have happrox : Tendsto (fun n : ℕ ↦ s n x) atTop (𝓝 (v₀ x)) :=
      SimpleFunc.tendsto_approxOn hv₀ trivial (by simp)
    exact (hcont.tendsto (v₀ x)).comp happrox
  have hmeas₀ : Measurable (fun x : ℝ ↦ F (v₀ x) x) :=
    measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr htend)
  refine hmeas₀.aestronglyMeasurable.congr ?_
  filter_upwards [hv.ae_eq_mk] with x hx
  simp [nemytskiiSlice, v₀, hx]

/-- Under Assumption 1.2, $v \in L^2(\mathbb{R})$ implies
$F(v(\cdot), \cdot) \in L^2(\mathbb{R})$. -/
theorem memLp_nemytskiiSlice {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v : ℝ → ℝ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    MemLp (nemytskiiSlice F v) 2 (volume : Measure ℝ) := by
  have hdom : MemLp (fun x : ℝ ↦ hF.k * |v x| + hF.h x) 2 (volume : Measure ℝ) :=
    (hv.norm.const_mul hF.k).add hF.h_memLp
  refine hdom.mono' (aestronglyMeasurable_nemytskiiSlice hF hv.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, nemytskiiSlice] using hF.growth (v x) x

/-- The $L^2(\mathbb{R})$ class of $x \mapsto F(v(x), x)$. -/
@[expose] def nemytskiiSliceLp {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v : ℝ → ℝ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_nemytskiiSlice hF hv).toLp (nemytskiiSlice F v)

/-- Definitional unfolding of `nemytskiiSliceLp`. -/
theorem nemytskiiSliceLp_def {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v : ℝ → ℝ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    nemytskiiSliceLp hF hv = (memLp_nemytskiiSlice hF hv).toLp (nemytskiiSlice F v) :=
  rfl

/-- Linear growth $L^2(\mathbb{R})$ bound:
$\|F(v(\cdot), \cdot)\|_{L^2(\mathbb{R})} \le
  k \|v\|_{L^2(\mathbb{R})} + \|h\|_{L^2(\mathbb{R})}$. -/
theorem norm_nemytskiiSliceLp_le {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v : ℝ → ℝ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    ‖nemytskiiSliceLp hF hv‖ ≤ hF.k * ‖hv.toLp v‖ + ‖hF.h_memLp.toLp hF.h‖ := by
  let g : ℝ → ℝ := fun x ↦ hF.k * |v x| + hF.h x
  have h1 : eLpNorm (nemytskiiSliceLp hF hv) 2 volume ≤ eLpNorm g 2 volume := by
    dsimp only [nemytskiiSliceLp]
    rw [eLpNorm_congr_ae (memLp_nemytskiiSlice hF hv).coeFn_toLp]
    exact eLpNorm_mono (aestronglyMeasurable_nemytskiiSlice hF hv.aestronglyMeasurable)
      fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg
          (mul_nonneg hF.k_pos.le (abs_nonneg _)) (hF.h_nonneg x))]
        exact hF.growth (v x) x
  have h2 : eLpNorm g 2 volume ≤
      ENNReal.ofReal hF.k * eLpNorm (hv.toLp v) 2 volume +
        eLpNorm (hF.h_memLp.toLp hF.h) 2 volume := by
    calc eLpNorm g 2 volume
        ≤ eLpNorm (fun x ↦ hF.k * |v x|) 2 volume + eLpNorm hF.h 2 volume :=
          eLpNorm_add_le one_le_two
      _ = ENNReal.ofReal hF.k * eLpNorm (hv.toLp v) 2 volume +
            eLpNorm (hF.h_memLp.toLp hF.h) 2 volume := by
          have hsmul : (fun x : ℝ ↦ hF.k * |v x|) = hF.k • fun x : ℝ ↦ ‖v x‖ := rfl
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hF.k_pos.le, eLpNorm_norm,
            ← eLpNorm_congr_ae hv.coeFn_toLp, ← eLpNorm_congr_ae hF.h_memLp.coeFn_toLp]
          exact hv.aestronglyMeasurable
  have h3 : eLpNorm (nemytskiiSliceLp hF hv) 2 volume ≤
      ENNReal.ofReal hF.k * eLpNorm (hv.toLp v) 2 volume +
        eLpNorm (hF.h_memLp.toLp hF.h) 2 volume := h1.trans h2
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  have hne : ENNReal.ofReal hF.k * eLpNorm (hv.toLp v) 2 volume +
      eLpNorm (hF.h_memLp.toLp hF.h) 2 volume ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _), Lp.eLpNorm_ne_top _⟩
  calc (eLpNorm (nemytskiiSliceLp hF hv) 2 volume).toReal
      ≤ (ENNReal.ofReal hF.k * eLpNorm (hv.toLp v) 2 volume +
          eLpNorm (hF.h_memLp.toLp hF.h) 2 volume).toReal :=
        ENNReal.toReal_mono hne h3
    _ = hF.k * (eLpNorm (hv.toLp v) 2 volume).toReal +
          (eLpNorm (hF.h_memLp.toLp hF.h) 2 volume).toReal := by
        rw [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
            (Lp.eLpNorm_ne_top _),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hF.k_pos.le]

/-- Lipschitz $L^2(\mathbb{R})$ bound:
$\|F(v_1(\cdot), \cdot) - F(v_2(\cdot), \cdot)\|_{L^2(\mathbb{R})} \le
  l \|v_1 - v_2\|_{L^2(\mathbb{R})}$. -/
theorem norm_nemytskiiSliceLp_sub_le {F : ℝ → ℝ → ℝ} (hF : Assumption12 F)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : MemLp v₁ 2 (volume : Measure ℝ))
    (hv₂ : MemLp v₂ 2 (volume : Measure ℝ)) :
    ‖nemytskiiSliceLp hF hv₁ - nemytskiiSliceLp hF hv₂‖ ≤
      hF.l * ‖hv₁.toLp v₁ - hv₂.toLp v₂‖ := by
  have hdiff_ae : (⇑(nemytskiiSliceLp hF hv₁ - nemytskiiSliceLp hF hv₂) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ F (v₁ x) x - F (v₂ x) x := by
    filter_upwards [Lp.coeFn_sub (nemytskiiSliceLp hF hv₁) (nemytskiiSliceLp hF hv₂),
      (memLp_nemytskiiSlice hF hv₁).coeFn_toLp,
      (memLp_nemytskiiSlice hF hv₂).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply]
    dsimp only [nemytskiiSliceLp]
    rw [h2, h3, nemytskiiSlice, nemytskiiSlice]
  have hvdiff_ae : (⇑(hv₁.toLp v₁ - hv₂.toLp v₂) : ℝ → ℝ) =ᵐ[volume] fun x ↦ v₁ x - v₂ x := by
    filter_upwards [Lp.coeFn_sub (hv₁.toLp v₁) (hv₂.toLp v₂), hv₁.coeFn_toLp, hv₂.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hle : eLpNorm (nemytskiiSliceLp hF hv₁ - nemytskiiSliceLp hF hv₂) 2 volume ≤
      ENNReal.ofReal hF.l * eLpNorm (hv₁.toLp v₁ - hv₂.toLp v₂) 2 volume := by
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_congr_ae hvdiff_ae]
    have hsmul : (fun x : ℝ ↦ hF.l * |v₁ x - v₂ x|) = hF.l • fun x : ℝ ↦ ‖v₁ x - v₂ x‖ := rfl
    calc eLpNorm (fun x ↦ F (v₁ x) x - F (v₂ x) x) 2 volume
        ≤ eLpNorm (fun x ↦ hF.l * |v₁ x - v₂ x|) 2 volume :=
          eLpNorm_mono
            ((aestronglyMeasurable_nemytskiiSlice hF hv₁.aestronglyMeasurable).sub
              (aestronglyMeasurable_nemytskiiSlice hF hv₂.aestronglyMeasurable))
            fun x ↦ by
              rw [Real.norm_eq_abs,
                Real.norm_of_nonneg (mul_nonneg hF.l_pos.le (abs_nonneg _))]
              exact hF.lipschitz (v₁ x) (v₂ x) x
      _ = ENNReal.ofReal hF.l * eLpNorm (fun x ↦ v₁ x - v₂ x) 2 volume := by
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hF.l_pos.le, eLpNorm_norm]
          exact (hv₁.sub hv₂).aestronglyMeasurable
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (nemytskiiSliceLp hF hv₁ - nemytskiiSliceLp hF hv₂) 2 volume).toReal
      ≤ (ENNReal.ofReal hF.l * eLpNorm (hv₁.toLp v₁ - hv₂.toLp v₂) 2 volume).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
    _ = hF.l * (eLpNorm (hv₁.toLp v₁ - hv₂.toLp v₂) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hF.l_pos.le]

/-! ### 3. Time-Slice Extraction and Cauchy–Schwarz on $[0, T]$ -/

/-- Spatial slice $x \mapsto f(x, t)$ of $f \in L^2(\mathbb{R} \times [0, T])$. -/
@[expose] def stripSlice (T : ℝ) (f : Lp ℝ 2 (μStrip T)) (t : ℝ) (x : ℝ) : ℝ :=
  f (x, t)

/-- Definitional unfolding of `stripSlice`. -/
theorem stripSlice_def (T : ℝ) (f : Lp ℝ 2 (μStrip T)) (t : ℝ) (x : ℝ) :
    stripSlice T f t x = f (x, t) :=
  rfl

/-- Almost every time slice $t \in (0, T]$ of $f \in L^2(\mathbb{R} \times [0, T])$ belongs to
$L^2(\mathbb{R})$. -/
theorem ae_memLp_stripSlice (T : ℝ) (f : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)), MemLp (stripSlice T f t) 2 volume := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p ^ 2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :=
    (Lp.memLp f).integrable_sq
  have hmeas : StronglyMeasurable (fun p : ℝ × ℝ ↦ f p) := Lp.stronglyMeasurable f
  have hleft : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      Integrable (fun x : ℝ ↦ f (x, t) ^ 2) volume := hprod.prod_left_ae
  filter_upwards [hleft] with t ht_int
  have hslice_sm : AEStronglyMeasurable (stripSlice T f t) volume :=
    (hmeas.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hslice_sm]
  simpa [stripSlice, Real.norm_eq_abs, sq_abs] using ht_int

/-- Canonical $L^2(\mathbb{R})$ slice element at time $t$ (equal to $0$ on the null set where the
slice is not in $L^2(\mathbb{R})$). -/
@[expose] noncomputable def stripSliceLp (T : ℝ) (f : Lp ℝ 2 (μStrip T)) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp (stripSlice T f t) 2 volume then h.toLp (stripSlice T f t) else 0

/-- Almost everywhere on $(0, T]$, `stripSliceLp T f t` represents `stripSlice T f t`. -/
theorem ae_coeFn_stripSliceLp (T : ℝ) (f : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (⇑(stripSliceLp T f t) : ℝ → ℝ) =ᵐ[volume] stripSlice T f t := by
  filter_upwards [ae_memLp_stripSlice T f] with t ht
  unfold stripSliceLp
  split_ifs with h
  · exact ht.coeFn_toLp
  · exact False.elim (h ht)

/-- Slicewise $L^2$ norm identity: $\int_0^T \|f(\cdot, t)\|_{L^2(\mathbb{R})}^2\,dt =
\|f\|_{L^2(\mathbb{R} \times [0, T])}^2$. -/
theorem integral_norm_sq_stripSlice {T : ℝ} (hT : 0 ≤ T) (f : Lp ℝ 2 (μStrip T)) :
    ∫ t in (0 : ℝ)..T, ‖stripSliceLp T f t‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_lp_strip_eq_intervalIntegral hT f, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_coeFn_stripSliceLp T f)]
    with t ht ht_mem
  rw [← Lp.integral_norm_sq_eq_norm_sq (stripSliceLp T f t)]
  refine integral_congr_ae ?_
  filter_upwards [ht ht_mem] with x hx
  simp [hx, Real.norm_eq_abs, stripSlice]

/-- Time-interval Cauchy–Schwarz inequality:
$\int_0^T \|f(\cdot, s)\|_{L^2(\mathbb{R})}\,ds \le
  \sqrt{T}\,\|f\|_{L^2(\mathbb{R} \times [0, T])}$. -/
theorem integral_norm_stripSlice_le_sqrt_mul_norm {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 2 (μStrip T)) :
    ∫ t in (0 : ℝ)..T, ‖stripSliceLp T f t‖ ≤ Real.sqrt T * ‖f‖ := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmem_slice : MemLp (fun t : ℝ ↦ ‖stripSliceLp T f t‖) 2 μ := by
    have hmeas_int : StronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, |f (x, t)| ^ 2) :=
      ((Lp.stronglyMeasurable f).norm.pow 2).integral_prod_left'
    have hae_eq : (fun t : ℝ ↦ ‖stripSliceLp T f t‖ ^ 2) =ᵐ[μ]
        fun t : ℝ ↦ ∫ x : ℝ, |f (x, t)| ^ 2 := by
      filter_upwards [ae_coeFn_stripSliceLp T f] with t ht
      rw [← Lp.integral_norm_sq_eq_norm_sq (stripSliceLp T f t)]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      simp [hx, Real.norm_eq_abs, stripSlice]
    have hsm : AEStronglyMeasurable (fun t : ℝ ↦ ‖stripSliceLp T f t‖) μ := by
      have hsq_sm : AEStronglyMeasurable (fun t : ℝ ↦ ‖stripSliceLp T f t‖ ^ 2) μ :=
        hmeas_int.aestronglyMeasurable.congr hae_eq.symm
      exact (Real.continuous_sqrt.comp_aestronglyMeasurable hsq_sm).congr
        (.of_forall fun t ↦ Real.sqrt_sq (norm_nonneg _))
    rw [memLp_two_iff_integrable_sq_norm hsm]
    have hint_f : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, |f (x, t)| ^ 2) (Set.Ioc 0 T) volume := by
      have hprod : Integrable (fun p : ℝ × ℝ ↦ |f p| ^ 2)
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))) :=
        (Lp.memLp f).integrable_sq.congr (.of_forall fun p ↦ by simp)
      exact hprod.integral_prod_right
    refine hint_f.congr ?_
    filter_upwards [hae_eq] with t ht
    simp [ht]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hmem_slice
  simp only [one_mul, one_pow, integral_const, Measure.real, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter, smul_eq_mul, mul_one, μ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hT] at hcs
  have heq_lhs : ∫ t : ℝ, ‖stripSliceLp T f t‖ ∂μ = ∫ t in (0 : ℝ)..T, ‖stripSliceLp T f t‖ :=
    (intervalIntegral.integral_of_le hT).symm
  have heq_rhs : ∫ t : ℝ, ‖stripSliceLp T f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le hT, integral_norm_sq_stripSlice hT f]
  rw [heq_lhs, heq_rhs] at hcs
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖stripSliceLp T f t‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hprod_nn : 0 ≤ Real.sqrt T * ‖f‖ := mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg f)
  have hsq : (∫ t in (0 : ℝ)..T, ‖stripSliceLp T f t‖) ^ 2 ≤ (Real.sqrt T * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT]
    exact hcs
  nlinarith

/-! ### 4. Hermitian Fourier Symmetry and Real Plancherel Inversion -/

/-- Hermitian symmetry $g(-p) = \overline{g(p)}$ almost everywhere on $\mathbb{R}$. -/
def IsHermitianLp (g : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ p : ℝ, g (-p) = star (g p)

theorem isHermitianLp_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IsHermitianLp g ↔ ∀ᵐ p : ℝ, g (-p) = star (g p) :=
  Iff.rfl

private def negLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun p : ℝ ↦ -p)
    (Measure.measurePreserving_neg (volume : Measure ℝ))).toContinuousLinearMap

private def conjLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

private lemma coeFn_negLpCLM (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(negLpCLM g) : ℝ → ℂ) =ᵐ[volume] fun p ↦ g (-p) :=
  Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma coeFn_conjLpCLM (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(conjLpCLM g) : ℝ → ℂ) =ᵐ[volume] fun p ↦ star (g p) :=
  (Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL g).mono fun _ hx ↦ by
    simpa [conjLpCLM, Complex.star_def] using hx

private lemma conjLpCLM_involutive (g : Lp ℂ 2 (volume : Measure ℝ)) :
    conjLpCLM (conjLpCLM g) = g := by
  apply Lp.ext
  filter_upwards [coeFn_conjLpCLM (conjLpCLM g), coeFn_conjLpCLM g] with x h1 h2
  rw [h1, h2, star_star]

private lemma negLpCLM_fourier1DLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    negLpCLM (fourier1DLp ψ) = conjLpCLM (fourier1DLp (conjLpCLM ψ)) := by
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    negLpCLM.comp (fourier1DLp.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
  let R : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    conjLpCLM.comp
      ((fourier1DLp.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp conjLpCLM)
  change L ψ = R ψ
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) ψ
    (isClosed_eq L.continuous R.continuous) fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  let φ_star : ℝ → ℂ := fun x ↦ star (φ x)
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_star_int : Integrable φ_star volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ_int
  have hφ_star_mem : MemLp φ_star 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (φ.memLp 2 volume)
  have h_toLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  have h_conj_toLp : conjLpCLM (φ.toLp 2 volume) = hφ_star_mem.toLp φ_star := by
    apply Lp.ext
    filter_upwards [coeFn_conjLpCLM (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hφ_star_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
  apply Lp.ext
  have hL_ae : (⇑(L (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ fourier1D (φ : ℝ → ℂ) (-p) := by
    change (⇑(negLpCLM (fourier1DLp (φ.toLp 2 volume))) : ℝ → ℂ) =ᵐ[volume] _
    rw [h_toLp, fourier1DLp_def, MeasureTheory.Lp.bochnerPlancherelEquivReal_def]
    have hf_ae := hφ_int.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)
    have hf_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hf_ae
    filter_upwards [coeFn_negLpCLM (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
      ((φ.memLp 2 volume).toLp (φ : ℝ → ℂ))), hf_neg] with p h1 h2
    rw [h1]
    exact h2
  have hR_ae : (⇑(R (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ star (fourier1D φ_star p) := by
    change (⇑(conjLpCLM (fourier1DLp (conjLpCLM (φ.toLp 2 volume)))) : ℝ → ℂ) =ᵐ[volume] _
    rw [h_conj_toLp, fourier1DLp_def, MeasureTheory.Lp.bochnerPlancherelEquivReal_def]
    have hf_star_ae := hφ_star_int.coeFn_bochnerPlancherelEquiv_toLp hφ_star_mem
    filter_upwards [coeFn_conjLpCLM (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
      (hφ_star_mem.toLp φ_star)), hf_star_ae] with p h1 h2
    rw [h1, h2]
    rfl
  filter_upwards [hL_ae, hR_ae] with p hL hR
  rw [hL, hR, fourier1D_def, fourier1D_def, Complex.real_smul, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [φ_star, Complex.star_def, smul_eq_mul, map_mul, starRingEnd_self_apply]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

/-- The Fourier transform of any real-valued $f \in L^2(\mathbb{R})$ satisfies Hermitian symmetry
$\widehat{f}(-p) = \overline{\widehat{f}(p)}$ almost everywhere. -/
theorem isHermitianLp_fourier1DRealLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    IsHermitianLp (fourier1DRealLp f) := by
  let ψ : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp f
  have hconj : conjLpCLM ψ = ψ := by
    apply Lp.ext
    filter_upwards [coeFn_conjLpCLM ψ, Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_ofReal]
  have hneg : negLpCLM (fourier1DRealLp f) = conjLpCLM (fourier1DRealLp f) := by
    rw [fourier1DRealLp_def]
    change negLpCLM (fourier1DLp ψ) = conjLpCLM (fourier1DLp ψ)
    rw [negLpCLM_fourier1DLp, hconj]
  filter_upwards [coeFn_negLpCLM (fourier1DRealLp f),
    coeFn_conjLpCLM (fourier1DRealLp f), Lp.ext_iff.mp hneg] with p h1 h2 h3
  rw [← h1, h3, h2]

/-- Inverse unitary Fourier transform taking the real part in physical space:
$\mathcal{F}^{-1}_{\mathbb{R}}(g) := \mathrm{Re}(\mathcal{F}^{-1}(g))$. -/
@[expose] def invFourierRealSlice (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.reCLM.compLp (fourier1DLp.symm g)

/-- Definitional unfolding of `invFourierRealSlice`. -/
theorem invFourierRealSlice_def (g : Lp ℂ 2 (volume : Measure ℝ)) :
    invFourierRealSlice g = Complex.reCLM.compLp (fourier1DLp.symm g) :=
  rfl

/-- On Hermitian-symmetric $g \in L^2(\mathbb{R}; \mathbb{C})$, `invFourierRealSlice g` is a
right inverse to `fourier1DRealLp`. -/
theorem fourier1DRealLp_invFourierRealSlice_of_hermitian
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    fourier1DRealLp (invFourierRealSlice g) = g := by
  let ψ : Lp ℂ 2 (volume : Measure ℝ) := fourier1DLp.symm g
  have hg_ae : (⇑g : ℝ → ℂ) ∘ (fun p : ℝ ↦ -p) =ᵐ[volume] fun p ↦ star (g p) := hg
  have hneg_g : negLpCLM g = conjLpCLM g :=
    Lp.ext ((coeFn_negLpCLM g).trans (hg_ae.trans (coeFn_conjLpCLM g).symm))
  have h1 : conjLpCLM (fourier1DLp (conjLpCLM ψ)) = conjLpCLM (fourier1DLp ψ) := by
    rw [← negLpCLM_fourier1DLp ψ]
    change negLpCLM (fourier1DLp (fourier1DLp.symm g)) =
      conjLpCLM (fourier1DLp (fourier1DLp.symm g))
    rw [LinearIsometryEquiv.apply_symm_apply, hneg_g]
  have h2 : fourier1DLp (conjLpCLM ψ) = fourier1DLp ψ := by
    simpa [conjLpCLM_involutive] using congrArg conjLpCLM h1
  have hconj_ψ : conjLpCLM ψ = ψ := fourier1DLp.injective h2
  have hofReal : Complex.ofRealCLM.compLp (invFourierRealSlice g) = ψ := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (invFourierRealSlice g),
      Complex.reCLM.coeFn_compLp ψ, coeFn_conjLpCLM ψ,
      Lp.ext_iff.mp hconj_ψ] with x h1 h2 h3 h4
    have hstar : star (ψ x) = ψ x := by rw [← h3, h4]
    have him : (ψ x).im = 0 := by
      have him_eq := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him_eq
      linarith
    rw [h1, Complex.ofRealCLM_apply]
    change ((Complex.reCLM.compLp ψ x : ℝ) : ℂ) = ψ x
    rw [h2, Complex.reCLM_apply]
    exact Complex.ext rfl him.symm
  rw [fourier1DRealLp_def, hofReal]
  exact LinearIsometryEquiv.apply_symm_apply fourier1DLp g

/-- Plancherel isometry on Hermitian-symmetric $g \in L^2(\mathbb{R}; \mathbb{C})$:
$\|\mathcal{F}^{-1}_{\mathbb{R}}(g)\|_{L^2(\mathbb{R})} = \|g\|_{L^2(\mathbb{R}; \mathbb{C})}$. -/
theorem norm_invFourierRealSlice_of_hermitian
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsHermitianLp g) :
    ‖invFourierRealSlice g‖ = ‖g‖ := by
  rw [← norm_fourier1DRealLp (invFourierRealSlice g),
    fourier1DRealLp_invFourierRealSlice_of_hermitian hg]

end Papers.arxiv_2504_10628

end
