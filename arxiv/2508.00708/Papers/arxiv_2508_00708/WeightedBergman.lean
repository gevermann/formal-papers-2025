/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00708.MainTheorem

/-!
# Szegő-Type Limit Theorem for Weighted Bergman Spaces $A_\alpha^2(\mathbb{B}_d)$

This module formalizes the concluding weighted Bergman extension of Section 3 of Arya Gayathri
Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space* (`arXiv:2508.00708`), showing
that for $\alpha > -1$ the weighted Bergman shifts $S_i^\alpha$ on $A_\alpha^2(\mathbb{B}_d)$ are
unitarily equivalent to compact perturbations $S_i(I + K_i)$ of the Drury–Arveson shifts, so
that $\tau_d^\alpha = C^*(1, S^\alpha) \subseteq \mathcal{T}_d$ and the Szegő-type limit theorem
holds for $\tau_d^\alpha$.

## Main declarations

* `Papers.arxiv_2508_00708.WeightedBergmanSpace`, `Papers.arxiv_2508_00708.bergmanBasis`:
  sequence model of the weighted Bergman Hilbert space $A_\alpha^2(\mathbb{B}_d)$ ($\alpha > -1$)
  with orthonormal basis $e_m^\alpha$.
* `Papers.arxiv_2508_00708.bergmanShift`: the weighted Bergman shift operators $S_i^\alpha$
  acting by
  $S_i^\alpha e_m^\alpha = \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\,e_{m + \epsilon_i}^\alpha$.
* `Papers.arxiv_2508_00708.bergmanPerturbation`,
  `Papers.arxiv_2508_00708.bergmanPerturbation_mem_compactTwoSidedIdeal`,
  `Papers.arxiv_2508_00708.bergmanShift_eq_daShift_mul_one_add_compact`: compact perturbation
  factorization $S_i^\alpha = S_i(I + K_i)$ with $K_i \in \mathcal{K}(H_d^2)$.
* `Papers.arxiv_2508_00708.bergmanToeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra`: the Bergman
  Toeplitz $C^*$-algebra $\tau_d^\alpha = C^*(1, S^\alpha) \subseteq \mathcal{T}_d$.
* `Papers.arxiv_2508_00708.isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz`:
  Szegő-type limit theorem for the weighted Bergman Toeplitz algebra $\tau_d^\alpha$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 3, weighted Bergman spaces $A_\alpha^2(\mathbb{B}_d)$ ($\alpha > -1$), basis
    $e_m^\alpha$, and shift matrix entries $S_i^\alpha e_m^\alpha =
    \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\,e_{m'}^\alpha$:
    `WeightedBergmanSpace`, `bergmanBasis`, `bergmanShift`, `bergmanShift_apply_basis`.
  * Section 3, asymptotic coefficient ratio $\lim_{|m| \to \infty}
    \frac{\sqrt{(m_i + 1)/(|m| + 1)}}{\sqrt{(m_i + 1)/(d + |m| + \alpha + 1)}} = 1$ and
    compact perturbation $S_i^\alpha = S_i(I + K_i)$:
    `tendsto_bergman_shift_coeff_ratio`, `bergmanPerturbation`,
    `bergmanPerturbation_mem_compactTwoSidedIdeal`,
    `bergmanShift_eq_daShift_mul_one_add_compact`.
  * Section 3, Szegő-type limit theorem for $\tau_d^\alpha = C^*(1, S^\alpha)$:
    `bergmanToeplitzCStarAlgebra`, `bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra`,
    `isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra`,
    `tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz`.

## Formalization notes

In the orthonormal basis
$e_m^\alpha(z) = \sqrt{\frac{\Gamma(d + |m| + \alpha + 1)}{m!\,\Gamma(d + \alpha + 1)}}\,z^m$,
multiplication by $z_i$ yields the denominator $d + |m| + \alpha + 1$ (since
$\Gamma(d + |m| + \alpha + 2) = (d + |m| + \alpha + 1)\,\Gamma(d + |m| + \alpha + 1)$);
`main.tex` prints $d + |m| + \alpha + 2$, which corresponds to parameter $\alpha + 1$. See
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2508_00708

open scoped Papers.arxiv_2508_00708

/-! ### 1. Weighted Bergman Space $A_\alpha^2(\mathbb{B}_d)$ and Shift Operators $S_i^\alpha$ -/

/-- Sequence model of the weighted Bergman space $A_\alpha^2(\mathbb{B}_d)$ ($\alpha > -1$) in its
orthonormal basis
$e_m^\alpha(z) = \sqrt{\frac{\Gamma(d + |m| + \alpha + 1)}{m!\,\Gamma(d + \alpha + 1)}}\,z^m$. -/
abbrev WeightedBergmanSpace (d : ℕ) (_α : ℝ) : Type :=
  lp (fun _ : MultiIndex d => ℂ) 2

/-- Orthonormal basis vector $e_m^\alpha \in A_\alpha^2(\mathbb{B}_d)$ indexed by
$m \in \mathbb{N}^d$. -/
noncomputable def bergmanBasis (d : ℕ) (α : ℝ) (m : MultiIndex d) :
    WeightedBergmanSpace d α :=
  daBasis d m

/-- Canonical unitary identification $U_\alpha : A_\alpha^2(\mathbb{B}_d) \xrightarrow{\sim} H_d^2$
sending $e_m^\alpha \mapsto e_m$. -/
noncomputable def bergmanToDruryArveson (d : ℕ) (α : ℝ) :
    WeightedBergmanSpace d α ≃ₗᵢ[ℂ] DruryArvesonSpace d :=
  LinearIsometryEquiv.refl ℂ (DruryArvesonSpace d)

private noncomputable def bergmanShiftWeight (d : ℕ) (α : ℝ) (i : Fin d) (m : MultiIndex d) : ℝ :=
  Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1))

private theorem bergmanShiftWeight_nonneg (d : ℕ) (α : ℝ) (i : Fin d) (m : MultiIndex d) :
    0 ≤ bergmanShiftWeight d α i m :=
  Real.sqrt_nonneg _

private theorem bergmanShiftWeight_le_one {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (m : MultiIndex d) :
    bergmanShiftWeight d α i m ≤ 1 := by
  unfold bergmanShiftWeight
  rw [Real.sqrt_le_one]
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hmi : (m i : ℝ) ≤ (multiWeight m : ℝ) := by
    exact_mod_cast coord_le_multiWeight m i
  have hwt0 : (0 : ℝ) ≤ (multiWeight m : ℝ) := Nat.cast_nonneg _
  have hden_pos : 0 < (d : ℝ) + (multiWeight m : ℝ) + α + 1 := by linarith
  exact (div_le_one hden_pos).mpr (by linarith)

private noncomputable def bergmanShiftFun (d : ℕ) (α : ℝ) (i : Fin d)
    (f : DruryArvesonSpace d) (w : MultiIndex d) : ℂ :=
  if w i = 0 then 0
  else (bergmanShiftWeight d α i (w - basisIndex i) : ℂ) * f (w - basisIndex i)

private theorem sub_basisIndex_add_basisIndex' {d : ℕ} (w : MultiIndex d) (i : Fin d) :
    w + basisIndex i - basisIndex i = w := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [basisIndex_of_ne h]

private theorem add_basisIndex_sub_basisIndex' {d : ℕ} {w : MultiIndex d} {i : Fin d}
    (hw : w i ≠ 0) :
    w - basisIndex i + basisIndex i = w := by
  ext j
  by_cases h : j = i
  · subst h; simp only [Pi.add_apply, Pi.sub_apply, basisIndex_self]; omega
  · simp [basisIndex_of_ne h]

private theorem add_basisIndex_injective' {d : ℕ} (i : Fin d) :
    Function.Injective (fun m : MultiIndex d => m + basisIndex i) := by
  intro u v h
  have h' := congr_arg (fun z => z - basisIndex i) h
  simpa only [sub_basisIndex_add_basisIndex'] using h'

private noncomputable def bergmanShiftNormSq (d : ℕ) (i : Fin d)
    (f : DruryArvesonSpace d) (w : MultiIndex d) : ℝ :=
  if w i = 0 then 0 else ‖f (w - basisIndex i)‖ ^ 2

private theorem summable_bergmanShiftNormSq (d : ℕ) (i : Fin d) (f : DruryArvesonSpace d) :
    Summable (bergmanShiftNormSq d i f) := by
  have hcomp : Summable (fun m : MultiIndex d => ‖f m‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hcomp' : Summable ((bergmanShiftNormSq d i f) ∘
      (fun m : MultiIndex d => m + basisIndex i)) := by
    refine hcomp.congr fun m => ?_
    simp [bergmanShiftNormSq, sub_basisIndex_add_basisIndex']
  exact ((add_basisIndex_injective' i).summable_iff fun w hw => by
    have hwi : w i = 0 := by
      by_contra hne
      exact hw ⟨w - basisIndex i, add_basisIndex_sub_basisIndex' hne⟩
    simp [bergmanShiftNormSq, hwi]).mp hcomp'

private theorem bergmanShiftFun_norm_sq_le {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (f : DruryArvesonSpace d) (w : MultiIndex d) :
    ‖bergmanShiftFun d α i f w‖ ^ 2 ≤ bergmanShiftNormSq d i f w := by
  unfold bergmanShiftFun bergmanShiftNormSq
  split_ifs with hw
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bergmanShiftWeight_nonneg _ _ _ _),
      mul_pow]
    have h1 := bergmanShiftWeight_le_one hα i (w - basisIndex i)
    have h0 := bergmanShiftWeight_nonneg d α i (w - basisIndex i)
    have hsq : bergmanShiftWeight d α i (w - basisIndex i) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq

private theorem memℓp_bergmanShiftFun {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (f : DruryArvesonSpace d) :
    Memℓp (bergmanShiftFun d α i f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (bergmanShiftFun_norm_sq_le hα i f) (summable_bergmanShiftNormSq d i f)

/-- The $i$-th weighted Bergman shift operator $S_i^\alpha$ ($d \ge 1$, $\alpha > -1$), transferred
to $H_d^2$ via $U_\alpha : e_m^\alpha \mapsto e_m$. -/
noncomputable def bergmanShift {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (i : Fin d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨bergmanShiftFun d α i f, memℓp_bergmanShiftFun hα i f⟩
      map_add' := fun f g => by
        apply lp.ext
        funext w
        change bergmanShiftFun d α i (f + g) w =
          bergmanShiftFun d α i f w + bergmanShiftFun d α i g w
        unfold bergmanShiftFun
        split_ifs
        · simp
        · simp [mul_add]
      map_smul' := fun c f => by
        apply lp.ext
        funext w
        change bergmanShiftFun d α i (c • f) w = c * bergmanShiftFun d α i f w
        unfold bergmanShiftFun
        split_ifs
        · simp
        · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring }
    1
    (fun f => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2,
        lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hsum_s : Summable (fun w : MultiIndex d => ‖bergmanShiftFun d α i f w‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_bergmanShiftFun hα i f).summable h2
      change ∑' w : MultiIndex d, ‖bergmanShiftFun d α i f w‖ ^ 2 ≤
        ∑' m : MultiIndex d, ‖f m‖ ^ 2
      calc
        ∑' w : MultiIndex d, ‖bergmanShiftFun d α i f w‖ ^ 2
          ≤ ∑' w : MultiIndex d, bergmanShiftNormSq d i f w :=
            Summable.tsum_le_tsum (bergmanShiftFun_norm_sq_le hα i f) hsum_s
              (summable_bergmanShiftNormSq d i f)
        _ = ∑' m : MultiIndex d, bergmanShiftNormSq d i f (m + basisIndex i) :=
            ((add_basisIndex_injective' i).tsum_eq fun w hw => by
              by_contra hmem
              have hwi : w i = 0 := by
                by_contra hne
                exact hmem ⟨w - basisIndex i, add_basisIndex_sub_basisIndex' hne⟩
              have hzero : bergmanShiftNormSq d i f w = 0 := by
                simp [bergmanShiftNormSq, hwi]
              exact hw hzero).symm
        _ = ∑' m : MultiIndex d, ‖f m‖ ^ 2 := by
            refine tsum_congr fun m => ?_
            simp [bergmanShiftNormSq, sub_basisIndex_add_basisIndex'])

/-- Action of $S_i^\alpha$ on the orthonormal basis:
$$S_i^\alpha e_m^\alpha =
  \sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}\, e_{m + \epsilon_i}^\alpha.$$ -/
theorem bergmanShift_apply_basis {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) (m : MultiIndex d) :
    bergmanShift hα i (daBasis d m) =
      ((Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ)) •
        daBasis d (m + basisIndex i) := by
  apply lp.ext
  funext w
  change bergmanShiftFun d α i (daBasis d m) w = _
  unfold bergmanShiftFun bergmanShiftWeight
  by_cases hw : w = m + basisIndex i
  · subst hw
    have hne : (m + basisIndex i) i ≠ 0 := by simp
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, sub_basisIndex_add_basisIndex',
      lp.coeFn_smul, Pi.smul_apply, daBasis_apply, daBasis_apply]
    simp
  · have hrhs :
        ((Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) •
          daBasis d (m + basisIndex i)) w = 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, daBasis_apply, Pi.single_apply,
        ite_eq_right_iff.mpr fun h => absurd h hw, smul_eq_mul, mul_zero]
    rw [hrhs]
    split_ifs with hwi
    · rfl
    · have hne' : w - basisIndex i ≠ m := fun h =>
        hw (by rw [← h, add_basisIndex_sub_basisIndex' hwi])
      simp [daBasis_apply, hne']

/-! ### 2. Compact Perturbation Factorization $S_i^\alpha = S_i(I + K_i)$ -/

/-- Asymptotic ratio of the Drury–Arveson and weighted Bergman shift weights as $|m| \to \infty$
(Section 3, p. 11):
$$\lim_{|m| \to \infty} \frac{\sqrt{\frac{m_i + 1}{|m| + 1}}}
{\sqrt{\frac{m_i + 1}{d + |m| + \alpha + 1}}} = 1.$$ -/
theorem tendsto_bergman_shift_coeff_ratio (d : ℕ) {α : ℝ} (_hα : -1 < α) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1)))
      atTop (nhds 1) := by
  have hrew :
      ∀ n : ℕ,
        ((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1) =
          1 + ((d : ℝ) + α) / ((n : ℝ) + 1) := by
    intro n
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hinner :
      Tendsto (fun n : ℕ => ((d : ℝ) + (n : ℝ) + α + 1) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    simp_rw [hrew]
    have hinf : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hinf)
  have hsqrt := hinner.sqrt
  rwa [Real.sqrt_one] at hsqrt

/-- Diagonal perturbation coefficient $\delta_{m,\alpha} =
\sqrt{\frac{|m| + 1}{d + |m| + \alpha + 1}} - 1 \in [-1, 0]$. -/
private noncomputable def bergmanDiagDiff (d : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) - 1

private theorem abs_bergmanDiagDiff_le_one {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (n : ℕ) :
    |bergmanDiagDiff d α n| ≤ 1 := by
  unfold bergmanDiagDiff
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hnum_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) + (n : ℝ) + α + 1 := by linarith
  have hle : ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hs0 : 0 ≤ Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr hle
  rw [abs_le]
  constructor <;> linarith

private theorem tendsto_bergmanDiagDiff (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    Tendsto (bergmanDiagDiff d α) atTop (nhds 0) := by
  unfold bergmanDiagDiff
  have hrew :
      ∀ n : ℕ,
        ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1) =
          1 - ((d : ℝ) + α) / ((d : ℝ) + (n : ℝ) + α + 1) := by
    intro n
    have hd : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : ((d : ℝ) + (n : ℝ) + α + 1) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hinner :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((d : ℝ) + (n : ℝ) + α + 1)) atTop (nhds 1) := by
    simp_rw [hrew]
    have hinf : Tendsto (fun n : ℕ => ((d : ℝ) + (n : ℝ) + α + 1)) atTop atTop :=
      ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hinf)
  have hsqrt := hinner.sqrt
  rw [Real.sqrt_one] at hsqrt
  simpa using hsqrt.sub (tendsto_const_nhds (x := (1 : ℝ)))

private theorem memℓp_bergmanPerturbationFun {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (f : DruryArvesonSpace d) :
    Memℓp (fun w : MultiIndex d => (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hf : Summable (fun w : MultiIndex d => ‖f w‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun w => ?_) hf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have h1 := abs_bergmanDiagDiff_le_one (d := d) hα (multiWeight w)
  have h0 : 0 ≤ |bergmanDiagDiff d α (multiWeight w)| := abs_nonneg _
  have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ 1 := by nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- The diagonal compact perturbation operator $K_{i,\alpha} \in \mathcal{K}(H_d^2)$ satisfying
$S_i^\alpha = S_i(I + K_{i,\alpha})$ (Section 3, p. 11). -/
noncomputable def bergmanPerturbation {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (_i : Fin d) :
    DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun w => (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w,
          memℓp_bergmanPerturbationFun hα f⟩
      map_add' := fun f g => by
        apply lp.ext
        funext w
        simp only [lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun c f => by
        apply lp.ext
        funext w
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2,
        lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum_k :
          Summable (fun w : MultiIndex d =>
            ‖(bergmanDiagDiff d α (multiWeight w) : ℂ) * f w‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_bergmanPerturbationFun hα f).summable h2
      have hsum_f : Summable (fun w : MultiIndex d => ‖f w‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
      refine Summable.tsum_le_tsum (fun w => ?_) hsum_k hsum_f
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 := abs_bergmanDiagDiff_le_one (d := d) hα (multiWeight w)
      have h0 : 0 ≤ |bergmanDiagDiff d α (multiWeight w)| := abs_nonneg _
      have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq)

/-- Every perturbation operator $K_{i,\alpha}$ is compact on $H_d^2$. -/
theorem bergmanPerturbation_mem_compactTwoSidedIdeal {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (i : Fin d) :
    bergmanPerturbation hα i ∈
      ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
  rw [← SetLike.mem_coe,
    ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_bergmanDiagDiff d hα) (ε / 2) (by positivity)
  let R : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    ∑ w ∈ multiIndexLeFinset d N₀,
      (bergmanDiagDiff d α (multiWeight w) : ℂ) •
        InnerProductSpace.rankOne ℂ (daBasis d w) (daBasis d w)
  have hR_fin : (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d).HasFiniteRange := by
    have hle :
        LinearMap.range (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d) ≤
          degreeSubspace d N₀ := by
      rintro _ ⟨x, rfl⟩
      dsimp only [R]
      rw [ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
      refine sum_mem fun w hw => ?_
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (daBasis_mem_degreeSubspace (mem_multiIndexLeFinset.mp hw)))
    let _ : FiniteDimensional ℂ (degreeSubspace d N₀) := finiteDimensional_degreeSubspace d N₀
    exact Submodule.fg_iff_finiteDimensional _ |>.mpr (Submodule.finiteDimensional_of_le hle)
  refine ⟨R, hR_fin, ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖bergmanPerturbation hα i - R‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) h2,
      lp.norm_rpow_eq_tsum h2, Real.mul_rpow (by positivity) (norm_nonneg _),
      lp.norm_rpow_eq_tsum h2, ← tsum_mul_left]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum_diff :
        Summable (fun w : MultiIndex d => ‖((bergmanPerturbation hα i - R) f) w‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((bergmanPerturbation hα i - R) f)).summable h2
    have hf2 : Summable (fun w : MultiIndex d => ‖f w‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    have hsum_f : Summable (fun w : MultiIndex d => (ε / 2) ^ 2 * ‖f w‖ ^ 2) :=
      hf2.mul_left _
    refine Summable.tsum_le_tsum (fun w => ?_) hsum_diff hsum_f
    have hRw : (R f) w =
        if w ∈ multiIndexLeFinset d N₀ then
          (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w
        else 0 := by
      dsimp only [R]
      rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
      have hterm :
          ∀ u ∈ multiIndexLeFinset d N₀,
            (((bergmanDiagDiff d α (multiWeight u) : ℂ) •
              InnerProductSpace.rankOne ℂ (daBasis d u) (daBasis d u)) f) w =
            if w = u then (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w else 0 := by
        intro u _
        rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
          InnerProductSpace.rankOne_apply, inner_daBasis_left, lp.coeFn_smul, Pi.smul_apply,
          daBasis_apply]
        by_cases huw : w = u
        · subst huw; simp [mul_comm]
        · simp [huw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (multiIndexLeFinset d N₀) w]
    have hdiff_w : ((bergmanPerturbation hα i - R) f) w =
        if w ∈ multiIndexLeFinset d N₀ then 0
        else (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w := by
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hRw]
      change (bergmanDiagDiff d α (multiWeight w) : ℂ) * f w - _ = _
      split_ifs <;> simp
    rw [hdiff_w]
    split_ifs with hw
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hgt : N₀ ≤ multiWeight w := by
        rw [mem_multiIndexLeFinset] at hw
        omega
      have hbd := hN₀ (multiWeight w) hgt
      rw [Real.dist_eq, sub_zero] at hbd
      have hsq : |bergmanDiagDiff d α (multiWeight w)| ^ 2 ≤ (ε / 2) ^ 2 := by
        nlinarith [abs_nonneg (bergmanDiagDiff d α (multiWeight w))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- **Section 3 (Compact perturbation identity)**: For every $i \in \{1, \dots, d\}$ and
$\alpha > -1$,
$$S_i^\alpha = S_i(I + K_{i,\alpha}).$$ -/
theorem bergmanShift_eq_daShift_mul_one_add_compact {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (i : Fin d) :
    bergmanShift hα i = daShift i * (1 + bergmanPerturbation hα i) := by
  apply ext_daBasis
  intro m
  rw [bergmanShift_apply_basis hα i m]
  have hKm :
      bergmanPerturbation hα i (daBasis d m) =
        (bergmanDiagDiff d α (multiWeight m) : ℂ) • daBasis d m := by
    apply lp.ext
    funext w
    change (bergmanDiagDiff d α (multiWeight w) : ℂ) * (daBasis d m w) = _
    rw [lp.coeFn_smul, Pi.smul_apply, daBasis_apply]
    by_cases hwm : m = w
    · subst hwm; simp
    · simp [hwm]
  rw [mul_apply_eq_comp, add_apply, one_apply_eq_self, hKm,
    map_add, map_smul, daShift_apply_basis, smul_smul]
  have h1s :
      (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ) • daBasis d (m + basisIndex i) =
        (1 * (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ)) •
          daBasis d (m + basisIndex i) := by
    rw [one_mul]
  conv_rhs =>
    lhs
    rw [h1s]
  rw [← add_smul, ← add_mul]
  congr 1
  have hcoeff :
      ((1 + (bergmanDiagDiff d α (multiWeight m) : ℂ)) *
        (Real.sqrt ((m i + 1 : ℝ) / (multiWeight m + 1 : ℝ)) : ℂ)) =
      (Real.sqrt ((m i + 1 : ℝ) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) : ℂ) := by
    unfold bergmanDiagDiff
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    have hd : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hden1 : (0 : ℝ) < (multiWeight m : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < (d : ℝ) + (multiWeight m : ℝ) + α + 1 := by linarith
    have h1 :
        1 + (Real.sqrt (((multiWeight m : ℝ) + 1) /
          ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) - 1) =
        Real.sqrt (((multiWeight m : ℝ) + 1) / ((d : ℝ) + (multiWeight m : ℝ) + α + 1)) := by
      ring
    rw [h1, ← Real.sqrt_mul (div_nonneg hden1.le hden2.le)]
    congr 1
    field_simp [hden1.ne', hden2.ne']
  exact hcoeff.symm

/-! ### 3. Bergman Toeplitz Algebra $\tau_d^\alpha$ and Szegő Limit Theorem -/

/-- The weighted Bergman Toeplitz $C^*$-algebra
$\tau_d^\alpha = C^*(1, S_1^\alpha, \dots, S_d^\alpha)$ ($\alpha > -1$), transferred unitarily to
$\mathcal{B}(H_d^2)$. -/
noncomputable def bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) :
    StarSubalgebra ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα))).topologicalClosure

instance isClosed_bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) :
    IsClosed (bergmanToeplitzCStarAlgebra (d := d) hα :
      Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) :=
  (StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα))).isClosed_topologicalClosure

/-- Every weighted Bergman shift $S_i^\alpha$ belongs to the Drury–Arveson Toeplitz algebra
$\mathcal{T}_d$. -/
theorem bergmanShift_mem_toeplitzCStarAlgebra {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α)
    (i : Fin d) :
    bergmanShift (d := d) hα i ∈ toeplitzCStarAlgebra d := by
  rw [bergmanShift_eq_daShift_mul_one_add_compact hα i]
  exact mul_mem (daShift_mem_toeplitzCStarAlgebra i)
    (add_mem (one_mem _) (compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d
      (bergmanPerturbation_mem_compactTwoSidedIdeal hα i)))

/-- Consequently, $\tau_d^\alpha \subseteq \mathcal{T}_d$ for every $\alpha > -1$. -/
theorem bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    bergmanToeplitzCStarAlgebra (d := d) hα ≤ toeplitzCStarAlgebra d := by
  have hgen :
      Set.range (bergmanShift (d := d) hα) ⊆
        (toeplitzCStarAlgebra d : Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
    rintro _ ⟨i, rfl⟩
    exact bergmanShift_mem_toeplitzCStarAlgebra hα i
  have hadj :
      StarAlgebra.adjoin ℂ (Set.range (bergmanShift (d := d) hα)) ≤ toeplitzCStarAlgebra d :=
    (StarAlgebra.adjoin_le_iff (S := toeplitzCStarAlgebra d)).mpr hgen
  exact StarSubalgebra.topologicalClosure_minimal hadj (isClosed_toeplitzCStarAlgebra d)

/-- Each weighted Bergman shift $S_i^\alpha$ has continuous symbol $\pi(S_i^\alpha) = z_i$. -/
@[simp]
theorem continuousSymbol_bergmanShift {d : ℕ} [NeZero d] {α : ℝ} (hα : -1 < α) (i : Fin d) :
    continuousSymbol (bergmanShift (d := d) hα i) (bergmanShift_mem_toeplitzCStarAlgebra hα i) =
      sphereCoord i := by
  have h1 :
      (⟨bergmanShift (d := d) hα i, bergmanShift_mem_toeplitzCStarAlgebra hα i⟩ :
          toeplitzCStarAlgebra d) =
        ⟨daShift i, daShift_mem_toeplitzCStarAlgebra i⟩ *
          (1 + ⟨bergmanPerturbation hα i,
            compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d
              (bergmanPerturbation_mem_compactTwoSidedIdeal hα i)⟩) :=
    Subtype.ext (bergmanShift_eq_daShift_mul_one_add_compact hα i)
  simp only [continuousSymbol_def]
  rw [h1, map_mul, map_add, map_one, arvesonSymbolHom_daShift, ← continuousSymbol_def,
    continuousSymbol_of_mem_compactTwoSidedIdeal
      (bergmanPerturbation_mem_compactTwoSidedIdeal hα i),
    add_zero, mul_one]

/-- The weak$^*$ limit state $\chi_\alpha$ on the Bergman Toeplitz algebra $\tau_d^\alpha$,
obtained by restricting $\chi(T) = \int_{\partial\mathbb{B}_d} \pi(T)\,d\sigma$. -/
noncomputable def bergmanLimitState (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    bergmanToeplitzCStarAlgebra (d := d) hα →ₚ[ℂ] ℂ where
  toFun T :=
    toeplitzLimitState d
      ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩
  map_add' T₁ T₂ :=
    map_add (toeplitzLimitState d)
      ⟨T₁.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T₁.2⟩
      ⟨T₂.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T₂.2⟩
  map_smul' c T :=
    map_smul (toeplitzLimitState d) c
      ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩
  monotone' {T₁ T₂} hle := by
    change (T₁.1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) ≤ T₂.1 at hle
    exact (toeplitzLimitState d).monotone' hle

@[simp]
theorem bergmanLimitState_one (d : ℕ) [NeZero d] {α : ℝ} (hα : -1 < α) :
    bergmanLimitState d hα 1 = 1 :=
  toeplitzLimitState_one d

/-- $\{P_N\}_{N \ge 0}$ is a Følner sequence for the Bergman Toeplitz algebra $\tau_d^\alpha$. -/
theorem isFolnerSequence_degreeSubspace_bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    IsFolnerSequence (degreeSubspace d) (bergmanToeplitzCStarAlgebra (d := d) hα) := by
  have hDA : IsFolnerSequence (degreeSubspace d) (toeplitzCStarAlgebra d) :=
    isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra d
  rw [isFolnerSequence_iff_one_sub] at hDA ⊢
  intro A hA
  exact hDA A (bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hA)

/-- **Section 3 (Szegő pair for $A_\alpha^2$)**: For every $d \ge 1$ and $\alpha > -1$,
$(\{P_N\}_{N \ge 0}, \chi_\alpha)$ is a Szegő pair for $\tau_d^\alpha$. -/
theorem isSzegoPair_degreeSubspace_bergmanToeplitzCStarAlgebra {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) :
    IsSzegoPair (degreeSubspace d) (bergmanToeplitzCStarAlgebra (d := d) hα)
      (bergmanLimitState d hα) := by
  have hRank : ∀ᶠ N in atTop, 0 < subspaceRank (degreeSubspace d) N :=
    Eventually.of_forall fun N => by
      change 0 < Module.finrank ℂ (degreeSubspace d N)
      rw [finrank_degreeSubspace]
      exact Nat.choose_pos (Nat.le_add_left d N)
  have hDA := isSzegoPair_degreeSubspace_toeplitzCStarAlgebra d
  rw [isSzegoPair_iff (degreeSubspace d) hRank (toeplitzCStarAlgebra d)
    (toeplitzLimitState d) (toeplitzLimitState_one d)] at hDA
  rw [isSzegoPair_iff (degreeSubspace d) hRank (bergmanToeplitzCStarAlgebra (d := d) hα)
    (bergmanLimitState d hα) (bergmanLimitState_one d hα)]
  refine ⟨fun T => ?_, isFolnerSequence_degreeSubspace_bergmanToeplitzCStarAlgebra hα⟩
  exact hDA.1 ⟨T.1, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα T.2⟩

/-- **Section 3 (Szegő-type limit theorem on $A_\alpha^2$)**: For every $d \ge 1$, $\alpha > -1$,
positive operator $T \in \tau_d^\alpha$, and $g \in C(\mathbb{R}, \mathbb{R})$,
$$\lim_{N \to \infty} \int_{\mathbb{R}} g\, d\mu_T^N =
  \int_{\partial\mathbb{B}_d} (g \circ \pi(T))\, d\sigma.$$ -/
theorem tendsto_integral_empiricalSpectralMeasure_bergmanToeplitz {d : ℕ} [NeZero d]
    {α : ℝ} (hα : -1 < α) (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT_mem : T ∈ bergmanToeplitzCStarAlgebra (d := d) hα) (hT_pos : 0 ≤ T) (g : C(ℝ, ℝ)) :
    Tendsto
      (fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (degreeSubspace d) N
          ((isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
            (x := ⟨T, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem⟩)
            hT_pos).isSelfAdjoint)))
      atTop
      (nhds (∫ z : ComplexBallBoundary d,
        g ((continuousSymbol T
          (bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem) z).re)
          ∂(sphereMeasure d))) :=
  tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral d T
    ((isPositiveToeplitzLike_iff T).mpr
      ⟨bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem,
        isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d)
          (x := ⟨T, bergmanToeplitzCStarAlgebra_le_toeplitzCStarAlgebra hα hT_mem⟩)
          hT_pos⟩) g

end Papers.arxiv_2508_00708
