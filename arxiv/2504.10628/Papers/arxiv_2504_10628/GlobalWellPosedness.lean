module

public import Papers.arxiv_2504_10628.LocalWellPosedness

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Terminal $H^6(\mathbb{R})$ Trace and Global Slab Setup on $\mathbb{R} \times \mathbb{R}^+$

This module prepares the time-slab concatenation infrastructure for **Corollary 1.4** of
Efendiev–Vougalter (`arXiv:2504.10628`) on $\mathbb{R} \times \mathbb{R}^+$:

1. **Terminal $H^6(\mathbb{R})$ trace (`existsUnique_spaceH6_of_fourier_pow_six`,
   `duhamelTerminalH6`)**: at the right endpoint $t = T$ of a time slab $[0, T]$, the Duhamel
   solution slice lies in $H^6(\mathbb{R})$ with $L^2(\mathbb{R})$ value `duhamelUSlice ... T` and
   sixth weak derivative `duhamelU6Slice ... T`.
2. **Time-slab concatenation on $\mathbb{R} \times \mathbb{R}^+$ (`slabState`, `slabSol`,
   `globalUSlice`, `globalU6Slice`, `globalUtSlice`, `globalSolVal`, `globalSolDx6`,
   `globalSolDt`, `IsGlobalSolution`)**: since the contraction constant
   $q l \sqrt{T^2 e^{2aT}(1 + 2(a + |b| + 1)^2) + 2} < 1$ is independent of the
   initial datum $u_0 \in H^6(\mathbb{R})$, iterating Theorem 1.3 across successive slabs
   $[nT, (n+1)T]$ ($n \in \mathbb{N}$) produces the global candidate solution in
   $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (proved to satisfy
   `IsGlobalSolution` in `GlobalExistence.lean`, and proved unique and non-vanishing in
   `Corollary14.lean`).

## Main declarations

* `existsUnique_spaceH6_of_fourier_pow_six` — Fourier reconstruction of $H^6(\mathbb{R})$ elements
  from $L^2(\mathbb{R})$ pairs $(f, f_6)$ satisfying $\widehat{f_6}(p) = -p^6 \widehat{f}(p)$.
* `duhamelTerminalH6` — terminal $H^6(\mathbb{R})$ state at $t = T$.
* `contractionConst_mono_T` — monotonicity of the contraction factor in $T \ge 0$.
* `IsGlobalSolution` — global solution predicate on $\mathbb{R} \times \mathbb{R}^+$ in
  $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$.
* `slabState`, `slabSol`, `globalSolVal`, `globalSolDx6`, `globalSolDt`, `slabShift` —
  slab-iterated global solution triple and shift operators.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`) slab iteration setup:
    `IsGlobalSolution`, `slabState`, `slabSol`, `globalSolVal`, `globalSolDx6`, `globalSolDt`.

## Formalization Notes

* Corollary 1.4 states that $w \in W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$ without the
  $\mathrm{loc}$ subscript, whereas the slab iteration on $[nT, (n+1)T]$ establishes membership in
  $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalW162Loc`); global
  $L^2(\mathbb{R} \times \mathbb{R}^+)$ integrability (`IsGlobalW162`) can fail even for $a = 0$
  and time-independent forcing (see `README.md#formalization-notes` and
  `erratum_corollary_1_4_not_global_L2` in `WitnessesAndErrata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Terminal $H^6(\mathbb{R})$ Trace at $t = T$ -/

private lemma fourier1DRealLp_eq_dilate (f : Lp ℝ 2 (volume : Measure ℝ)) :
    fourier1DRealLp f =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f)) := by
  rw [fourier1DRealLp_def, fourier1DLp_def, MeasureTheory.Lp.bochnerPlancherelEquivReal_def,
    MeasureTheory.Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]

private lemma dilate_symm_pow_six_ae {f f6 : Lp ℂ 2 (volume : Measure ℝ)}
    (hf6 : (⇑f6 : ℝ → ℂ) =ᵐ[volume] fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * f p) :
    (⇑((Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹
        (inv_ne_zero (by positivity))).symm f6) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 6 *
        ((Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹
          (inv_ne_zero (by positivity))).symm f) ξ := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hsymm : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc).symm g =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi) Real.two_pi_pos.ne' g := by
    intro g
    rw [MeasureTheory.Lp.dilateLinearIsometryEquiv_symm]
    simp only [inv_inv]
  rw [hsymm f6, hsymm f]
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) Real.two_pi_pos.ne' f6
  have h2 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) Real.two_pi_pos.ne' f
  have hcomp := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
    Real.two_pi_pos.ne').ae_eq_comp hf6
  filter_upwards [h1, h2, hcomp] with ξ ha hb hc_eq
  dsimp only [Function.comp_apply] at hc_eq
  rw [ha, hb, hc_eq]
  simp only [smul_eq_mul, Complex.real_smul]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hpow : ((-((2 * Real.pi * ξ) ^ 6) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 6 := by
    rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) =
      ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_pow _ Complex.I 6, hI6]
    push_cast; ring
  rw [hpow]
  generalize |2 * Real.pi| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = c
  generalize f (2 * Real.pi * ξ) = z
  ring

private lemma real_pow_two_mul_le_one_add_pow_twelve_loc (y : ℝ) {j : ℕ} (hj : j ≤ 6) :
    y ^ (2 * j) ≤ 1 + y ^ (2 * 6) := by
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  rw [pow_mul, pow_mul]
  rcases le_total (y ^ 2) 1 with hle | hgt
  · have hpow : (y ^ 2) ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ hy2 hle j
    rw [one_pow] at hpow
    linarith [pow_nonneg hy2 6]
  · have hpow : (y ^ 2) ^ j ≤ (y ^ 2) ^ 6 := pow_le_pow_right₀ hgt hj
    linarith

/-- Fourier reconstruction of $H^6(\mathbb{R})$ elements from $L^2(\mathbb{R})$ pairs $(f, f_6)$
satisfying $\widehat{f_6}(p) = -p^6 \widehat{f}(p)$ almost everywhere. -/
theorem existsUnique_spaceH6_of_fourier_pow_six {f f6 : Lp ℝ 2 (volume : Measure ℝ)}
    (hf6 : (⇑(fourier1DRealLp f6) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp f p) :
    ∃! u : SpaceH6, h6Value u = f ∧ h6Deriv6 u = f6 := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  let e := Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
  have hF_f : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) =
      e.symm (fourier1DRealLp f) := by
    rw [fourier1DRealLp_eq_dilate f, LinearIsometryEquiv.symm_apply_apply]
  have hF_f6 : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f6) =
      e.symm (fourier1DRealLp f6) := by
    rw [fourier1DRealLp_eq_dilate f6, LinearIsometryEquiv.symm_apply_apply]
  have hF_rel : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f6)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 6 *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ) := by
    rw [hF_f6, hF_f]
    exact dilate_symm_pow_six_ae hf6
  have hint0 : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi * ξ) ^ (2 * 0) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2) volume := by
    simpa [mul_zero, pow_zero, one_mul] using
      (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f))).norm.integrable_sq
  have hint6 : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi * ξ) ^ (2 * 6) *
        ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2) volume := by
    refine (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp f6))).norm.integrable_sq.congr ?_
    filter_upwards [hF_rel] with ξ hξ
    have hnorm : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
      rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hξ, norm_mul, norm_pow, hnorm, mul_pow, ← pow_mul, mul_comm 6 2, pow_mul, sq_abs,
      ← pow_mul]
  obtain ⟨u, hu_val, hu_uniq⟩ := TauCeti.existsUnique_wkp_of_forall_integrable_fourier 6 f
    fun j hj ↦ by
      have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦
          (2 * Real.pi * ξ) ^ (2 * j) *
            ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2) volume := by
        have h1 : Continuous (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j)) := by fun_prop
        have h2 := (Lp.aestronglyMeasurable
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f))).norm
        simp_rw [sq]
        exact h1.aestronglyMeasurable.mul (h2.mul h2)
      refine (hint0.add hint6).mono' hmeas (.of_forall fun ξ ↦ ?_)
      have hnonneg : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) *
          ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖ ^ 2 :=
        mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _)
      simp only [Pi.add_apply, mul_zero, pow_zero, one_mul, Real.norm_of_nonneg hnonneg]
      have hle := real_pow_two_mul_le_one_add_pow_twelve_loc (2 * Real.pi * ξ) hj
      nlinarith [sq_nonneg ‖Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) ξ‖]
  have hu_dx6 : h6Deriv6 u = f6 := by
    have hF_u : TauCeti.wkpFourier1D 6 u =
        Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) := by
      rw [TauCeti.wkpFourier1D_def, hu_val]
    have hF_d6 : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h6Deriv6 u))) : ℝ → ℂ)
        =ᵐ[volume]
        (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f6)) : ℝ → ℂ) := by
      filter_upwards [TauCeti.fourier_wkpIterDeriv1D_ae 6 6 le_rfl u, hF_rel] with ξ h1 h2
      rw [h1, hF_u, h2]
    have hcomp_eq : Complex.ofRealCLM.compLp (h6Deriv6 u) = Complex.ofRealCLM.compLp f6 :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext hF_d6)
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (h6Deriv6 u),
      Complex.ofRealCLM.coeFn_compLp f6,
      EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hcomp_eq)]
      with x hx1 hx2 hx12
    have hceq : Complex.ofRealCLM (h6Deriv6 u x) = Complex.ofRealCLM (f6 x) := by
      rw [← hx1, ← hx2, hx12]
    exact Complex.ofReal_injective hceq
  exact ⟨u, ⟨hu_val, hu_dx6⟩, fun v hv ↦ hu_uniq v hv.1⟩

/-- Terminal $H^6(\mathbb{R})$ state at $t = T$ of the Duhamel image `duhamelOp ... u₀ v`. -/
def duhamelTerminalH6 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) : SpaceH6 :=
  Classical.choose
    (existsUnique_spaceH6_of_fourier_pow_six
      (f := duhamelUSlice a b ha G hG_int hF T u₀ v T)
      (f6 := duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v T) (by
        rw [fourier1DRealLp_duhamelU6Slice ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v,
          fourier1DRealLp_duhamelUSlice ha hT le_rfl b G hG_int hF u₀ v]
        exact coeFn_duhamelU6Hat_ae ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v)).exists

/-- Spatial $L^2(\mathbb{R})$ value of the terminal $H^6(\mathbb{R})$ state at $t = T$. -/
lemma h6Value_duhamelTerminalH6 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    h6Value (duhamelTerminalH6 ha hT b G G6 hG_int hG6 hG6_int hF u₀ v) =
      duhamelUSlice a b ha G hG_int hF T u₀ v T := by
  dsimp only [duhamelTerminalH6]
  exact (Classical.choose_spec
    (existsUnique_spaceH6_of_fourier_pow_six
      (f := duhamelUSlice a b ha G hG_int hF T u₀ v T)
      (f6 := duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v T) (by
        rw [fourier1DRealLp_duhamelU6Slice ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v,
          fourier1DRealLp_duhamelUSlice ha hT le_rfl b G hG_int hF u₀ v]
        exact coeFn_duhamelU6Hat_ae ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v)).exists).1

/-- Sixth weak spatial derivative of the terminal $H^6(\mathbb{R})$ state at $t = T$. -/
lemma h6Deriv6_duhamelTerminalH6 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    h6Deriv6 (duhamelTerminalH6 ha hT b G G6 hG_int hG6 hG6_int hF u₀ v) =
      duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v T := by
  dsimp only [duhamelTerminalH6]
  exact (Classical.choose_spec
    (existsUnique_spaceH6_of_fourier_pow_six
      (f := duhamelUSlice a b ha G hG_int hF T u₀ v T)
      (f6 := duhamelU6Slice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v T) (by
        rw [fourier1DRealLp_duhamelU6Slice ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v,
          fourier1DRealLp_duhamelUSlice ha hT le_rfl b G hG_int hF u₀ v]
        exact coeFn_duhamelU6Hat_ae ha hT le_rfl b G G6 hG_int hG6 hG6_int hF u₀ v)).exists).2

/-! ### 2. Monotonicity of the Contraction Factor and Global Solution Predicate -/

/-- Monotonicity of the contraction constant with respect to the horizon $T \ge 0$
when $a \ge 0$, $q \ge 0$, and $l \ge 0$. -/
theorem contractionConst_mono_T {a b q l T₁ T₂ : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    contractionConst a b q l T₁ ≤ contractionConst a b q l T₂ := by
  rw [contractionConst_def, contractionConst_def]
  gcongr

/-- A triple $(u, u_6, u_t) : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a global solution
of in $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$
if it satisfies `IsGlobalW162Loc u u6 ut` and for every finite horizon $T' > 0$ its restriction
to $\mathbb{R} \times [0, T']$ solves in $W^{1,(6,2)}(\mathbb{R} \times
[0, T'])$. -/
@[expose] def IsGlobalSolution {a : ℝ} (b : ℝ) (G : ℝ → ℝ) (hG_int : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (u u6 ut : ℝ × ℝ → ℝ) : Prop :=
  IsGlobalW162Loc u u6 ut ∧
    ∀ (T' : ℝ) (_hT' : 0 < T'),
      ∃ (hu : MemLp u 2 (μStrip T')) (hu6 : MemLp u6 2 (μStrip T'))
        (hut : MemLp ut 2 (μStrip T'))
        (hw : IsWeakSpaceTimeDeriv6AndTime T' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut)),
        IsSolutionOnStrip (a := a) b G hG_int hF u₀
          (W162.mk' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut) hw)

/-- Definitional unfolding of `IsGlobalSolution`. -/
theorem isGlobalSolution_iff {a : ℝ} (b : ℝ) (G : ℝ → ℝ) (hG_int : Integrable G volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (u u6 ut : ℝ × ℝ → ℝ) :
    IsGlobalSolution (a := a) b G hG_int hF u₀ u u6 ut ↔
      IsGlobalW162Loc u u6 ut ∧
        ∀ (T' : ℝ) (_hT' : 0 < T'),
          ∃ (hu : MemLp u 2 (μStrip T')) (hu6 : MemLp u6 2 (μStrip T'))
            (hut : MemLp ut 2 (μStrip T'))
            (hw : IsWeakSpaceTimeDeriv6AndTime T' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut)),
            IsSolutionOnStrip (a := a) b G hG_int hF u₀
              (W162.mk' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut) hw) :=
  Iff.rfl

/-! ### 3. Time-Slab Iteration and Corollary 1.4 -/

/-- Unique local strip solution on $[0, T]$ from Theorem 1.3 for a given initial datum $v_0 \in
H^6(\mathbb{R})$. -/
def localStripSol {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (v₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) : W162 T :=
  Classical.choose (theorem_1_3 ha hT b hG hG6 hG6_int hF v₀ h_contr).1.exists

lemma localStripSol_fixedPoint {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (v₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    duhamelOp ha hT.le b G G6 hG.integrable hG6 hG6_int hF v₀
      (localStripSol ha hT b hG hG6 hG6_int hF v₀ h_contr) =
    localStripSol ha hT b hG hG6 hG6_int hF v₀ h_contr :=
  Classical.choose_spec (theorem_1_3 ha hT b hG hG6 hG6_int hF v₀ h_contr).1.exists

/-- Inductive sequence of $H^6(\mathbb{R})$ states at times $n T$ ($n \in \mathbb{N}$). -/
@[expose] def slabState {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) : ℕ → SpaceH6
  | 0 => u₀
  | n + 1 =>
      let u_n := slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n
      let w_n := localStripSol ha hT b hG hG6 hG6_int hF u_n h_contr
      duhamelTerminalH6 ha hT.le b G G6 hG.integrable hG6 hG6_int hF u_n w_n

/-- Sequence of local strip solutions $w_n \in W^{1,(6,2)}(\mathbb{R} \times [0, T])$ on each slab
$[nT, (n+1)T]$. -/
@[expose] def slabSol {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (n : ℕ) : W162 T :=
  localStripSol ha hT b hG hG6 hG6_int hF
    (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) h_contr

/-- Slab index $n \in \mathbb{N}$ such that $n T < t \le (n + 1) T$ for $t > 0$. -/
def slabIndex (T t : ℝ) : ℕ :=
  Int.toNat (Int.ceil (t / T) - 1)

lemma slabIndex_mem_Ioc {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    (slabIndex T t : ℝ) * T < t ∧ t ≤ ((slabIndex T t : ℝ) + 1) * T := by
  have hdiv_pos : 0 < t / T := div_pos ht hT
  have hceil_pos : (1 : ℤ) ≤ Int.ceil (t / T) := Int.ceil_pos.mpr hdiv_pos
  have hsub_nn : (0 : ℤ) ≤ Int.ceil (t / T) - 1 := by omega
  have hcast : ((slabIndex T t : ℕ) : ℝ) = ((Int.ceil (t / T) - 1 : ℤ) : ℝ) := by
    dsimp only [slabIndex]
    exact_mod_cast Int.toNat_of_nonneg hsub_nn
  have hceil_gt : (Int.ceil (t / T) : ℝ) - 1 < t / T := by
    linarith [Int.ceil_lt_add_one (t / T)]
  have hceil_le : t / T ≤ (Int.ceil (t / T) : ℝ) := Int.le_ceil (t / T)
  rw [hcast]
  push_cast
  constructor
  · exact (lt_div_iff₀ hT).mp hceil_gt
  · have hle' : t / T ≤ (Int.ceil (t / T) : ℝ) - 1 + 1 := by linarith
    exact (div_le_iff₀ hT).mp hle'

lemma slabIndex_eq_of_mem_Ioc {T t : ℝ} (hT : 0 < T) {k : ℕ}
    (hk1 : (k : ℝ) * T < t) (hk2 : t ≤ ((k : ℝ) + 1) * T) :
    slabIndex T t = k := by
  have h1 : (k : ℝ) < t / T := (lt_div_iff₀ hT).mpr hk1
  have h2 : t / T ≤ (k : ℝ) + 1 := (div_le_iff₀ hT).mpr hk2
  have hceil : Int.ceil (t / T) = (k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, h2⟩
  dsimp only [slabIndex]
  rw [hceil]
  omega

/-- Global $L^2(\mathbb{R})$ value curve $t \mapsto u(\cdot, t)$ obtained by concatenating the
Duhamel strip curves across $[nT, (n+1)T]$ ($n \in \mathbb{N}$). -/
@[expose] def globalUSlice {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  let k := slabIndex T t
  duhamelUSlice a b ha G hG.integrable hF T
    (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (t - (k : ℝ) * T)

/-- Definitional unfolding of `globalUSlice`. -/
theorem globalUSlice_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
      let k := slabIndex T t
      duhamelUSlice a b ha G hG.integrable hF T
        (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (t - (k : ℝ) * T) :=
  rfl

/-- Global $L^2(\mathbb{R})$ sixth-derivative curve $t \mapsto \partial_x^6 u(\cdot, t)$. -/
@[expose] def globalU6Slice {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  let k := slabIndex T t
  duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T
    (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (t - (k : ℝ) * T)

/-- Definitional unfolding of `globalU6Slice`. -/
theorem globalU6Slice_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
      let k := slabIndex T t
      duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T
        (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (t - (k : ℝ) * T) :=
  rfl

/-- Global $L^2(\mathbb{R})$ time-derivative curve $t \mapsto \partial_t u(\cdot, t)$. -/
@[expose] def globalUtSlice {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  let k := slabIndex T t
  duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
    (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
    (t - (k : ℝ) * T)

/-- Definitional unfolding of `globalUtSlice`. -/
theorem globalUtSlice_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (t : ℝ) :
    globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
      let k := slabIndex T t
      duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
        (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)
        (t - (k : ℝ) * T) :=
  rfl

/-- Global space-time solution $w(x, t)$ on $\mathbb{R} \times \mathbb{R}^+$ assembled from the
slab solutions `slabSol`. -/
@[expose] def globalSolVal {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then
    let k := slabIndex T p.2
    (W162.val (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
  else 0

/-- Definitional unfolding of `globalSolVal`. -/
theorem globalSolVal_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) :
    globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr p =
      if 0 < p.2 then
        let k := slabIndex T p.2
        (W162.val (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
      else 0 :=
  rfl

/-- Global weak sixth spatial derivative $\partial_x^6 w(x, t)$ on
$\mathbb{R} \times \mathbb{R}^+$. -/
@[expose] def globalSolDx6 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then
    let k := slabIndex T p.2
    (W162.dx6 (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
  else 0

/-- Definitional unfolding of `globalSolDx6`. -/
theorem globalSolDx6_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) :
    globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr p =
      if 0 < p.2 then
        let k := slabIndex T p.2
        (W162.dx6 (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
      else 0 :=
  rfl

/-- Global weak time derivative $\partial_t w(x, t)$ on $\mathbb{R} \times \mathbb{R}^+$. -/
@[expose] def globalSolDt {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then
    let k := slabIndex T p.2
    (W162.dt (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
  else 0

/-- Definitional unfolding of `globalSolDt`. -/
theorem globalSolDt_def {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (p : ℝ × ℝ) :
    globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr p =
      if 0 < p.2 then
        let k := slabIndex T p.2
        (W162.dt (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) (p.1, p.2 - (k : ℝ) * T)
      else 0 :=
  rfl

lemma h6Value_slabState_succ {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (n : ℕ) :
    h6Value (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr (n + 1)) =
      h6Value (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) +
        ∫ s in (0 : ℝ)..T,
          duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
            (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n)
            (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr n) s := by
  simp only [slabState, slabSol]
  rw [h6Value_duhamelTerminalH6]
  exact duhamelUSlice_eq_add_intervalIntegral ha hT.le le_rfl b G G6 hG.integrable hG6
    hG6_int hF _ _

private lemma intervalIntegrable_globalUtSlice_slab {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (n : ℕ) :
    IntervalIntegrable (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr) volume
      ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
  have hle : (n : ℝ) * T ≤ ((n + 1 : ℕ) : ℝ) * T := by
    push_cast; nlinarith
  have hshift : IntervalIntegrable
      (fun s : ℝ ↦ duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
        (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n)
        (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr n) (s - (n : ℝ) * T))
      volume ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
    have h0 := (intervalIntegrable_duhamelUtSlice ha hT.le le_rfl b G G6 hG.integrable hG6
      hG6_int hF (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n)
      (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr n)).comp_sub_right ((n : ℝ) * T)
    have ha0 : (0 : ℝ) + (n : ℝ) * T = (n : ℝ) * T := zero_add _
    have hb0 : T + (n : ℝ) * T = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rwa [ha0, hb0] at h0
  refine hshift.congr ?_
  rw [Set.uIoc_of_le hle]
  intro s hs
  have hidx : slabIndex T s = n := slabIndex_eq_of_mem_Ioc hT hs.1 (by simpa using hs.2)
  dsimp only [globalUtSlice]
  rw [hidx]

lemma intervalIntegrable_globalUtSlice {a T T' : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (hT' : 0 ≤ T')
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    IntervalIntegrable (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr) volume 0 T' := by
  have hnat : ∀ N : ℕ, IntervalIntegrable
      (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr) volume 0 ((N : ℝ) * T) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
        exact ih.trans
          (intervalIntegrable_globalUtSlice_slab ha hT b hG hG6 hG6_int hF u₀ h_contr n)
  let N : ℕ := Int.toNat (Int.ceil (T' / T))
  have hN_ge : T' ≤ (N : ℝ) * T := by
    have hdiv : T' / T ≤ (N : ℝ) := by
      have hceil : (Int.ceil (T' / T) : ℝ) ≤ (N : ℝ) := by
        dsimp only [N]
        by_cases h0 : 0 ≤ Int.ceil (T' / T)
        · exact_mod_cast (Int.toNat_of_nonneg h0).ge
        · push Not at h0
          have : (Int.ceil (T' / T) : ℝ) ≤ 0 := by exact_mod_cast h0.le
          exact this.trans (Nat.cast_nonneg _)
      exact (Int.le_ceil (T' / T)).trans hceil
    exact (div_le_iff₀ hT).mp hdiv
  have hsub : Set.uIcc 0 T' ⊆ Set.uIcc 0 ((N : ℝ) * T) := by
    rw [Set.uIcc_of_le hT', Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc_right hN_ge
  exact (hnat N).mono_set hsub

lemma h6Value_slabState_eq_add_integral {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) (n : ℕ) :
    h6Value (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) =
      h6Value u₀ + ∫ s in (0 : ℝ)..((n : ℝ) * T),
        globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr s := by
  induction n with
  | zero => simp [slabState]
  | succ m ih =>
      rw [h6Value_slabState_succ ha hT b hG hG6 hG6_int hF u₀ h_contr m, ih]
      have hslab_int :
          (∫ r in (0 : ℝ)..T,
            duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
              (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr m)
              (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr m) r) =
          ∫ s in ((m : ℝ) * T)..(((m + 1 : ℕ) : ℝ) * T),
            globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr s := by
        have hcomp := intervalIntegral.integral_comp_sub_right
          (a := ((m : ℝ) * T)) (b := (((m + 1 : ℕ) : ℝ) * T))
          (fun r : ℝ ↦ duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
            (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr m)
            (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr m) r) ((m : ℝ) * T)
        have ha0 : ((m : ℝ) * T) - (m : ℝ) * T = 0 := sub_self _
        have hb0 : (((m + 1 : ℕ) : ℝ) * T) - (m : ℝ) * T = T := by push_cast; ring
        rw [ha0, hb0] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr_ae ?_
        have hle : (m : ℝ) * T ≤ ((m + 1 : ℕ) : ℝ) * T := by push_cast; nlinarith
        rw [Set.uIoc_of_le hle]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hidx : slabIndex T s = m := slabIndex_eq_of_mem_Ioc hT hs.1 (by simpa using hs.2)
        dsimp only [globalUtSlice]
        rw [hidx]
      rw [hslab_int, add_assoc]
      congr 1
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_globalUtSlice ha hT (by positivity) b hG hG6 hG6_int hF u₀ h_contr)
        (intervalIntegrable_globalUtSlice_slab ha hT b hG hG6 hG6_int hF u₀ h_contr m)

lemma globalUSlice_eq_add_intervalIntegral {a T t : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (ht : 0 ≤ t)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
      h6Value u₀ + ∫ s in (0 : ℝ)..t, globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hidx0 : slabIndex T 0 = 0 := by simp [slabIndex]
    have h0 := duhamelUSlice_eq_add_intervalIntegral ha le_rfl hT.le b G G6 hG.integrable hG6
      hG6_int hF u₀ (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr 0)
    simp only [globalUSlice, hidx0, slabState, Nat.cast_zero, zero_mul, sub_zero, h0,
      intervalIntegral.integral_same, add_zero]
  · obtain ⟨hk1, hk2⟩ := slabIndex_mem_Ioc hT ht_pos
    let k := slabIndex T t
    have htau0 : 0 ≤ t - (k : ℝ) * T := by linarith
    have htauT : t - (k : ℝ) * T ≤ T := by linarith
    have hloc : globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
        h6Value (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k) +
          ∫ r in (0 : ℝ)..(t - (k : ℝ) * T),
            duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
              (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
              (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k) r := by
      dsimp only [globalUSlice]
      exact duhamelUSlice_eq_add_intervalIntegral ha htau0 htauT b G G6 hG.integrable hG6
        hG6_int hF _ _
    have hshift :
        (∫ r in (0 : ℝ)..(t - (k : ℝ) * T),
          duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
            (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
            (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k) r) =
        ∫ s in ((k : ℝ) * T)..t, globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr s := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (a := ((k : ℝ) * T)) (b := t)
        (fun r : ℝ ↦ duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T
          (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k)
          (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k) r) ((k : ℝ) * T)
      have ha0 : ((k : ℝ) * T) - (k : ℝ) * T = 0 := sub_self _
      rw [ha0] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hk1.le]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hidx : slabIndex T s = k := slabIndex_eq_of_mem_Ioc hT hs.1 (hs.2.trans hk2)
      dsimp only [globalUtSlice]
      rw [hidx]
    rw [hloc, h6Value_slabState_eq_add_integral ha hT b hG hG6 hG6_int hF u₀ h_contr k,
      hshift, add_assoc]
    congr 1
    have hint1 := intervalIntegrable_globalUtSlice (T' := (k : ℝ) * T)
      ha hT (by positivity) b hG hG6 hG6_int hF u₀ h_contr
    have hint2 : IntervalIntegrable
        (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr) volume ((k : ℝ) * T) t := by
      have hsub : Set.uIcc ((k : ℝ) * T) t ⊆ Set.uIcc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := by
        have hle : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T := by push_cast; nlinarith
        rw [Set.uIcc_of_le hk1.le, Set.uIcc_of_le hle]
        exact Set.Icc_subset_Icc_right (by simpa using hk2)
      exact (intervalIntegrable_globalUtSlice_slab ha hT b hG hG6 hG6_int hF u₀ h_contr k).mono_set
        hsub
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- Extension by zero of an $L^2(\mathbb{R} \times [0, T])$ function shifted onto the $k$-th
time slab $\mathbb{R} \times (kT, (k+1)T]$. -/
@[expose] def slabShift (T : ℝ) (k : ℕ) (f : Lp ℝ 2 (μStrip T)) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T) then f (p.1, p.2 - (k : ℝ) * T) else 0

/-- Definitional unfolding of `slabShift`. -/
theorem slabShift_def (T : ℝ) (k : ℕ) (f : Lp ℝ 2 (μStrip T)) (p : ℝ × ℝ) :
    slabShift T k f p =
      if p.2 ∈ Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T) then f (p.1, p.2 - (k : ℝ) * T) else 0 :=
  rfl

lemma memLp_slabShift (T T' : ℝ) (k : ℕ) (f : Lp ℝ 2 (μStrip T)) :
    MemLp (slabShift T k f) 2 (μStrip T') := by
  let S₀ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioc 0 T
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ.prod measurableSet_Ioc
  have hμ₀ : μStrip T = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict S₀ :=
    μStrip_eq_restrict T
  have hf_ext : MemLp (S₀.indicator (⇑f)) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [memLp_indicator_iff_restrict hS₀.nullMeasurableSet, ← hμ₀]
    exact Lp.memLp f
  let τ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - (k : ℝ) * T)
  have hmp : MeasurePreserving τ ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume ((k : ℝ) * T))
  have hcomp : MemLp ((S₀.indicator (⇑f)) ∘ τ) 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hf_ext.comp_measurePreserving hmp
  have heq : (S₀.indicator (⇑f)) ∘ τ = slabShift T k f := by
    ext ⟨x, t⟩
    simp only [Function.comp_apply, S₀, τ, slabShift, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_Ioc, Set.indicator]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      simp only [not_and_or, not_lt, not_le] at h2
      rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2]
    · exfalso
      simp only [not_and_or, not_lt, not_le] at h1
      rcases h1 with h1 | h1 <;> linarith [h3.1, h3.2]
    · rfl
  rw [heq] at hcomp
  rw [μStrip_eq_restrict T']
  exact hcomp.restrict _

end Papers.arxiv_2504_10628

end
