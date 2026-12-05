module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.MainAsymptotics
public import Papers.arxiv_2509_21604.FourWaveTorus

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Circle.AddCircle

/-!
# Applications to the Four-Wave Torus Model and Remark 1.2 Counterexample

Connects the intrinsic four-wave interaction model on `\mathbb{T}^n \times \mathbb{T}^n`
(`Papers/arxiv_2509_21604/FourWaveTorus.lean`, Sections 1.2 & 4) with **Theorem 1.1**
(`Papers/arxiv_2509_21604/MainAsymptotics.lean`), and establishes a concrete counterexample to the
literal wording of **Remark 1.2** (`integrals_en_7_.tex`, lines 100–102) when only joint continuity
of `(k, x) \mapsto F_k(x)` is assumed without uniform `C^2` derivative bounds:

* `Papers.arxiv_2509_21604.fourWave_satisfies_theorem_1_1`: for every `n \ge 4`,
  `k \in \mathbb{T}^n`, and `C^2` amplitude `F` on `FourWaveTorusSpace n`, `fourWaveOmegaTorus k`
  satisfies the hypotheses and conclusion of Theorem 1.1 with `q = 2` and `d = 2n \ge 8`.
* `Papers.arxiv_2509_21604.fourWave_degenerate_satisfies_theorem_1_1`: non-vacuous instantiation
  of Theorem 1.1 on `FourWaveTorusSpace n` (`n \ge 4`) at a parameter `k` whose zero set contains
  genuine degenerate (non-Morse) critical points.
* `Papers.arxiv_2509_21604.not_remark_1_2_of_joint_continuous_F_only`: explicit counterexample on
  the compact flat 6-torus `FourWaveTorusSpace 3` (`d = 6 \ge 4 \cdot 1`) with compact parameter
  space `K = \{0\} \cup \{1/(m+2) \mid m \in \mathbb{N}\}`, fixed `C^\infty` noncritical `\Omega`,
  and jointly continuous `C^\infty`-in-`x` family `F_k` for which no `k`-independent constant `C`
  exists in `\eqref{statement}`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

open scoped Papers.arxiv_2509_21604

/-- `FourWaveTorusSpace n` carries a `C^2` Riemannian tangent bundle structure (inherited from its
`C^\infty` flat product metric). -/
scoped instance instIsContMDiffRiemannianBundleTwoFourWaveTorusSpace (n : ℕ) :
    IsContMDiffRiemannianBundle (fourWaveModel n) 2 ((Fin n → ℝ) × (Fin n → ℝ))
      (fun p : FourWaveTorusSpace n ↦ TangentSpace (fourWaveModel n) p) :=
  (inferInstance :
    IsContMDiffRiemannianBundle (fourWaveModel n) ∞ ((Fin n → ℝ) × (Fin n → ℝ))
      (fun p : FourWaveTorusSpace n ↦ TangentSpace (fourWaveModel n) p)).of_le (by simp)

/-! ### Instantiation of Theorem 1.1 on the four-wave torus `FourWaveTorusSpace n` -/

section FourWaveApplication

/-- **Section 1.2 & Appendix (`integrals_en_7_.tex` lines 133–137, 512–589)**: for every
`n \ge 4`, every parameter `k \in \mathbb{T}^n`, and every `C^2` amplitude `F` on
`FourWaveTorusSpace n`, the four-wave interaction Hamiltonian `fourWaveOmegaTorus k` satisfies all
hypotheses of **Theorem 1.1** with `q = 2` and `d = 2n \ge 8`. -/
theorem fourWave_satisfies_theorem_1_1 {n : ℕ} (hn : 4 ≤ n) (k : Torus2Pi n)
    {F : FourWaveTorusSpace n → ℝ} (hF : ContMDiff (fourWaveModel n) 𝓘(ℝ) 2 F) :
    ∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegral (fourWaveModel n) (FourWaveTorusSpace n) F (fourWaveOmegaTorus k) ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) *
          asymptoticIntegral (fourWaveModel n) (FourWaveTorusSpace n)
            toContMDiffRiemannianMetric F (fourWaveOmegaTorus k)
            (contMDiff_fourWaveOmegaTorus k)| ≤
        C * chiFactor (2 * n : ℝ) 8 ν := by
  have hfinrank : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
  have hdq : 4 * (2 : ℝ) ≤ (Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) : ℝ) := by
    rw [hfinrank]
    have hn' : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    push_cast
    linarith
  obtain ⟨C_deg, hC_deg_pos, hdeg_all⟩ := fourWaveTorus_hasDegeneracyLowerBound n
  obtain ⟨C, hC_pos, hC⟩ := theorem_1_1 (I := fourWaveModel n) (M := FourWaveTorusSpace n)
    hF (contMDiff_fourWaveOmegaTorus k) (q := 2) (by norm_num) hC_deg_pos hdq (hdeg_all k)
  refine ⟨C, hC_pos, fun {ν ρ} hν0 hν_half ↦ ?_⟩
  have h := hC (ρ := ρ) hν0 hν_half
  rw [hfinrank] at h
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast, show (4 : ℝ) * 2 = 8 by norm_num] at h
  exact h

/-- Non-vacuous degenerate instantiation of **Theorem 1.1**: for `n \ge 4` and the parameter
`k = (\pi/2, \dots, \pi/2) \in \mathbb{T}^n`, `fourWaveOmegaTorus k` simultaneously fails the
non-degenerate `q = 1` Morse bound (possessing a degenerate critical zero) and satisfies Theorem 1.1
with `q = 2`. -/
theorem fourWave_degenerate_satisfies_theorem_1_1 {n : ℕ} (hn : 4 ≤ n)
    {F : FourWaveTorusSpace n → ℝ} (hF : ContMDiff (fourWaveModel n) 𝓘(ℝ) 2 F) :
    let k : Torus2Pi n := torus2PiCover n (fun _ ↦ Real.pi / 2)
    (∀ C > 0, ¬ HasDegeneracyLowerBound (I := fourWaveModel n) (fourWaveOmegaTorus k) C 1) ∧
    (∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegral (fourWaveModel n) (FourWaveTorusSpace n) F (fourWaveOmegaTorus k) ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) *
          asymptoticIntegral (fourWaveModel n) (FourWaveTorusSpace n)
            toContMDiffRiemannianMetric F (fourWaveOmegaTorus k)
            (contMDiff_fourWaveOmegaTorus k)| ≤
        C * chiFactor (2 * n : ℝ) 8 ν) := by
  let k : Torus2Pi n := torus2PiCover n (fun _ ↦ Real.pi / 2)
  have h0 : 0 < n := by omega
  have hpi : ∃ i : Fin n, ∃ j : ℤ,
      k i = (((Real.pi / 2 + Real.pi * (j : ℝ) : ℝ) : AddCircle (2 * Real.pi))) :=
    ⟨⟨0, h0⟩, 0, by simp [k, torus2PiCover_apply]⟩
  exact ⟨fun C hC ↦ fourWaveTorus_not_q_one_at_degenerate k hpi C hC,
    fourWave_satisfies_theorem_1_1 hn k hF⟩

end FourWaveApplication

/-! ### Counterexample to the literal wording of Remark 1.2 (joint continuity without `C^2` bounds)
-/

section Remark12Counterexample

/-- Compact parameter set `K = \{0\} \cup \{1 / (m + 2) \mid m \in \mathbb{N}\} \subset \mathbb{R}`
used in the Remark 1.2 counterexample. -/
private def remarkParamSet : Set ℝ :=
  insert (0 : ℝ) (Set.range fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2))

private lemma isCompact_remarkParamSet : IsCompact remarkParamSet := by
  have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  simpa [remarkParamSet] using htend.isCompact_insert_range

/-- Smooth noncritical test phase `\Omega(x, y) = \sin(x^0)` on `FourWaveTorusSpace 3`. -/
private def remarkOmega (p : FourWaveTorusSpace 3) : ℝ :=
  (AddCircle.toCircle (p.ofWithMetric.1 0) : ℂ).im

private lemma remarkOmega_comp_cover (x y : Fin 3 → ℝ) :
    remarkOmega (fourWaveCover 3 (x, y)) = Real.sin (x 0) := by
  simp only [remarkOmega, ofWithMetric_fourWaveCover, torus2PiCover_apply,
    AddCircle.im_toCircle_coe]
  have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  rw [hpi, one_mul]

private lemma contMDiff_remarkOmega : ContMDiff (fourWaveModel 3) 𝓘(ℝ) 5 remarkOmega := by
  have hcov_loc := isLocalDiffeomorph_fourWaveCover 3 5 (by norm_cast)
  rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover 3) le_rfl]
  have heq : remarkOmega ∘ fourWaveCover 3 = fun q ↦ Real.sin (q.1 0) := by
    ext q; exact remarkOmega_comp_cover q.1 q.2
  rw [heq, contMDiff_iff_contDiff]
  have hlin : ContDiff ℝ 5 (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ q.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).contDiff.of_le (by norm_cast)
  exact (Real.contDiff_sin.of_le (by norm_cast)).comp hlin

private lemma criticalZeroSet_remarkOmega_eq_empty :
    criticalZeroSet (fourWaveModel 3) remarkOmega = ∅ := by
  ext p
  simp only [mem_criticalZeroSet, mem_empty_iff_false, iff_false, not_and]
  intro hΩ0 hderiv0
  obtain ⟨q, rfl⟩ := surjective_fourWaveCover 3 p
  have hsin : Real.sin (q.1 0) = 0 := by rwa [remarkOmega_comp_cover] at hΩ0
  let L₀ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
  have hcomp_zero : mvfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
      (remarkOmega ∘ fourWaveCover 3) q = 0 := by
    rw [mvfderiv_comp q ((contMDiff_remarkOmega _).mdifferentiableAt (by decide))
      ((contMDiff_fourWaveCover 3 1 _).mdifferentiableAt one_ne_zero), hderiv0,
      ContinuousLinearMap.zero_comp]
  have heq : remarkOmega ∘ fourWaveCover 3 = fun r ↦ Real.sin (L₀ r) := by
    ext r; exact remarkOmega_comp_cover r.1 r.2
  rw [heq, mvfderiv_eq_fderiv] at hcomp_zero
  have hfd : HasFDerivAt (fun r ↦ Real.sin (L₀ r)) (Real.cos (L₀ q) • L₀) q :=
    (Real.hasDerivAt_sin (L₀ q)).comp_hasFDerivAt q L₀.hasFDerivAt
  rw [hfd.fderiv] at hcomp_zero
  have hcos0 : Real.cos (q.1 0) = 0 := by
    have hv := congrArg
      (fun T ↦ T ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (Pi.single (0 : Fin 3) (1 : ℝ), 0))) hcomp_zero
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      smul_apply, smul_eq_mul] at hv
    simpa [L₀] using hv
  have hsq := Real.sin_sq_add_cos_sq (q.1 0)
  rw [hsin, hcos0] at hsq
  norm_num at hsq

/-- High-frequency `C^\infty` amplitude indexed by `m : ℕ`:
`F_m(x, y) = (m + 2)^{-1/2} (1 - \cos(2 (m + 2) x^0))`. -/
private def remarkModeF (m : ℕ) (p : FourWaveTorusSpace 3) : ℝ :=
  ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) *
    (1 - (AddCircle.toCircle ((2 * (m + 2)) • p.ofWithMetric.1 0) : ℂ).re)

private lemma remarkModeF_comp_cover (m : ℕ) (x y : Fin 3 → ℝ) :
    remarkModeF m (fourWaveCover 3 (x, y)) =
      ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (2 * ((m : ℝ) + 2) * x 0)) := by
  simp only [remarkModeF, ofWithMetric_fourWaveCover, torus2PiCover_apply]
  have hsmul : (2 * (m + 2)) • ((x 0 : ℝ) : AddCircle (2 * Real.pi)) =
      (((2 * ((m : ℝ) + 2) * x 0 : ℝ) : AddCircle (2 * Real.pi))) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hsmul, AddCircle.re_toCircle_coe]
  have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  rw [hpi, one_mul]

private lemma remarkModeF_nonneg (m : ℕ) (p : FourWaveTorusSpace 3) :
    0 ≤ remarkModeF m p := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover 3 p
  rw [remarkModeF_comp_cover]
  have h1 : 0 ≤ 1 - Real.cos (2 * ((m : ℝ) + 2) * x 0) := by
    linarith [Real.cos_le_one (2 * ((m : ℝ) + 2) * x 0)]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) h1

private lemma remarkModeF_le (m : ℕ) (p : FourWaveTorusSpace 3) :
    remarkModeF m p ≤ 2 * ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover 3 p
  rw [remarkModeF_comp_cover]
  have h1 : 1 - Real.cos (2 * ((m : ℝ) + 2) * x 0) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * ((m : ℝ) + 2) * x 0)]
  have hpos : (0 : ℝ) ≤ ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have h2 := mul_le_mul_of_nonneg_left h1 hpos
  linarith

private lemma cos_two_mul_nat_eq_one_of_sin_eq_zero {t : ℝ} (ht : Real.sin t = 0) :
    ∀ k : ℕ, Real.cos (2 * (k : ℝ) * t) = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hcos2 : Real.cos (2 * t) = 1 := by
      have h1 := Real.cos_two_mul t
      have h2 := Real.sin_sq_add_cos_sq t
      rw [ht] at h2
      nlinarith
    have hsin2 : Real.sin (2 * t) = 0 := by
      rw [Real.sin_two_mul, ht]; ring
    have heq : 2 * ((k + 1 : ℕ) : ℝ) * t = 2 * (k : ℝ) * t + 2 * t := by push_cast; ring
    rw [heq, Real.cos_add, ih, hcos2, hsin2]
    ring

private lemma remarkModeF_eq_zero_of_omega_eq_zero (m : ℕ) {p : FourWaveTorusSpace 3}
    (hΩ0 : remarkOmega p = 0) : remarkModeF m p = 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover 3 p
  rw [remarkOmega_comp_cover] at hΩ0
  rw [remarkModeF_comp_cover]
  have hcos : Real.cos (2 * ((m : ℝ) + 2) * x 0) = 1 := by
    have h := cos_two_mul_nat_eq_one_of_sin_eq_zero hΩ0 (m + 2)
    simpa [Nat.cast_add] using h
  rw [hcos, sub_self, mul_zero]

private lemma contMDiff_remarkModeF (m : ℕ) :
    ContMDiff (fourWaveModel 3) 𝓘(ℝ) 2 (remarkModeF m) := by
  have hcov_loc := isLocalDiffeomorph_fourWaveCover 3 2 (by norm_cast)
  rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover 3) le_rfl]
  have heq : remarkModeF m ∘ fourWaveCover 3 = fun q ↦
      ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (2 * ((m : ℝ) + 2) * q.1 0)) := by
    ext q; exact remarkModeF_comp_cover m q.1 q.2
  rw [heq, contMDiff_iff_contDiff]
  have hlin : ContDiff ℝ 2 (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ q.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).contDiff.of_le (by norm_cast)
  exact contDiff_const.mul
    (contDiff_const.sub ((Real.contDiff_cos.of_le (by norm_cast)).comp (contDiff_const.mul hlin)))

/-- Parameter-dependent amplitude family `F : remarkParamSet → FourWaveTorusSpace 3 → ℝ` for the
Remark 1.2 counterexample (`0` at `k = 0`, `remarkModeF m` at `k = 1 / (m + 2)`). -/
private def remarkFamilyF (k : remarkParamSet) (p : FourWaveTorusSpace 3) : ℝ :=
  @dite _ (∃ m : ℕ, (k : ℝ) = 1 / ((m : ℝ) + 2)) (Classical.propDecidable _)
    (fun h ↦ remarkModeF h.choose p) (fun _ ↦ 0)

private lemma remarkFamilyF_at_zero (p : FourWaveTorusSpace 3) :
    remarkFamilyF ⟨0, mem_insert 0 _⟩ p = 0 := by
  classical
  unfold remarkFamilyF
  rw [dite_eq_right]
  rintro ⟨m, hm⟩
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  linarith

private lemma remarkFamilyF_at_mode (m : ℕ) (p : FourWaveTorusSpace 3) :
    remarkFamilyF ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ p = remarkModeF m p := by
  classical
  unfold remarkFamilyF
  have hex : ∃ m' : ℕ, (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((m' : ℝ) + 2) := ⟨m, rfl⟩
  rw [dite_eq_left hex]
  have hm_eq : hex.choose = m := by
    have hspec : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((hex.choose : ℝ) + 2) := hex.choose_spec
    have h1 : (m : ℝ) + 2 = (hex.choose : ℝ) + 2 :=
      inv_inj.mp (by rw [← one_div, ← one_div]; exact hspec)
    have h2 : (hex.choose : ℝ) = (m : ℝ) := by linarith
    exact Nat.cast_injective h2
  rw [hm_eq]

private lemma continuous_uncurry_remarkFamilyF :
    Continuous (Function.uncurry remarkFamilyF) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨k, p⟩
  by_cases hk0 : (k : ℝ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 / ε) ^ 2)
    refine ⟨1 / ((N : ℝ) + 2), by positivity, fun ⟨k', p'⟩ hdist ↦ ?_⟩
    have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hk_eq, remarkFamilyF_at_zero,
      Real.dist_eq, sub_zero]
    by_cases hk'0 : (k' : ℝ) = 0
    · have hk'_eq : k' = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk'0
      rw [hk'_eq, remarkFamilyF_at_zero, abs_zero]
      exact hε
    · have hmem : (k' : ℝ) ∈ Set.range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) := by
        rcases k'.2 with h0 | hr
        · exact absurd h0 hk'0
        · exact hr
      obtain ⟨m, hm⟩ := hmem
      have hk'_eq : k' = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [hk'_eq, remarkFamilyF_at_mode, abs_of_nonneg (remarkModeF_nonneg m p')]
      have hkd : dist k' k < 1 / ((N : ℝ) + 2) := (le_max_left _ _).trans_lt hdist
      rw [Subtype.dist_eq, hk0, ← hm, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))] at hkd
      have hmN : (N : ℝ) + 2 < (m : ℝ) + 2 := by
        rwa [one_div_lt_one_div (by positivity) (by positivity)] at hkd
      have hsqrt_gt : 2 / ε < Real.sqrt ((m : ℝ) + 2) := by
        have h1 : (2 / ε) ^ 2 < (m : ℝ) + 2 := by linarith
        have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hrpow_eq : ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((m : ℝ) + 2))⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hle := remarkModeF_le m p'
      rw [hrpow_eq] at hle
      have hlt : 2 * (Real.sqrt ((m : ℝ) + 2))⁻¹ < ε := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have := (div_lt_iff₀ hε).mp hsqrt_gt
        linarith
      exact hle.trans_lt hlt
  · have hmem : (k : ℝ) ∈ Set.range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) := by
      rcases k.2 with h0 | hr
      · exact absurd h0 hk0
      · exact hr
    obtain ⟨m, hm⟩ := hmem
    have hδ_pos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by positivity
    have hev : ∀ᶠ q : remarkParamSet × FourWaveTorusSpace 3 in 𝓝 (k, p),
        Function.uncurry remarkFamilyF q = remarkModeF m q.2 := by
      have hball : Metric.ball k (1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))) ∈ 𝓝 k :=
        Metric.ball_mem_nhds k hδ_pos
      have hnhds : (Metric.ball k (1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))) ×ˢ Set.univ) ∈
          𝓝 (k, p) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hball Filter.univ_mem
      filter_upwards [hnhds] with q hq
      have hqk : q.1 = k := by
        have hd : |(q.1 : ℝ) - (k : ℝ)| < 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hq.1
        rcases q.1.2 with hq0 | ⟨m', hm'⟩
        · rw [hq0, ← hm, zero_sub, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))] at hd
          have hbad : 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤ 1 / ((m : ℝ) + 2) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            nlinarith
          linarith
        · by_contra hne
          have hne_m : m' ≠ m := fun he ↦ hne (Subtype.ext (by rw [← hm', ← hm, he]))
          rw [← hm', ← hm] at hd
          have hgap : 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤
              |1 / ((m' : ℝ) + 2) - 1 / ((m : ℝ) + 2)| := by
            have ha : ((m' : ℝ) + 2) ≠ 0 := by positivity
            have hb : ((m : ℝ) + 2) ≠ 0 := by positivity
            have hsub : 1 / ((m' : ℝ) + 2) - 1 / ((m : ℝ) + 2) =
                ((m : ℝ) - (m' : ℝ)) / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) := by
              field_simp [ha, hb]; ring
            rw [hsub, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < ((m' : ℝ) + 2) * ((m : ℝ) + 2))]
            rcases lt_or_gt_of_ne hne_m with hlt | hgt
            · have hnat : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
              have hle1 : (1 : ℝ) ≤ |(m : ℝ) - (m' : ℝ)| := by
                rw [abs_of_pos (by linarith)]; linarith
              have hden : ((m' : ℝ) + 2) * ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
                nlinarith
              calc 1 / (2 * ((m : ℝ) + 2) * ((m : ℝ) + 3))
                  ≤ 1 / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) :=
                    one_div_le_one_div_of_le (by positivity) hden
                _ ≤ |(m : ℝ) - (m' : ℝ)| / (((m' : ℝ) + 2) * ((m : ℝ) + 2)) :=
                    div_le_div_of_nonneg_right hle1 (by positivity)
            · have hnat : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
              have hdiff : |(m : ℝ) - (m' : ℝ)| = (m' : ℝ) - (m : ℝ) := by
                rw [abs_of_neg (by linarith)]; ring
              rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
              have hstep : (m' : ℝ) + 2 ≤ ((m' : ℝ) - (m : ℝ)) * (2 * ((m : ℝ) + 3)) := by
                nlinarith
              nlinarith
          linarith
      have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [Function.uncurry_apply_pair, hqk, hk_eq, remarkFamilyF_at_mode]
    have hcont_m : ContinuousAt (fun q : remarkParamSet × FourWaveTorusSpace 3 ↦ remarkModeF m q.2)
        (k, p) :=
      ((contMDiff_remarkModeF m).continuous.comp continuous_snd).continuousAt
    exact hcont_m.congr (hev.mono fun _ h ↦ h.symm)

private lemma fourWaveCover3_injOn_cube {r : ℝ} (hr : r ≤ 1) :
    InjOn (fourWaveCover 3)
      ({q : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ i : Fin 3, q.1 i ∈ Ioo (-r) r) ∧ (∀ i : Fin 3, q.2 i ∈ Ioo (-r) r)}) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have hof := congrArg TauCeti.WithMetric.ofWithMetric heq
  simp only [ofWithMetric_fourWaveCover, Prod.mk.injEq] at hof
  have hcoord : ∀ a b : ℝ, a ∈ Ioo (-r) r → b ∈ Ioo (-r) r →
      (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) → a = b := by
    intro a b ha hb hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨z, hz⟩ := hab
    have hdiff : |b - a| < 2 * Real.pi := by
      have h1 : |b - a| < 2 * r := abs_lt.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      linarith [Real.pi_gt_three]
    have hz0 : z = 0 := by
      by_contra hzne
      have habs : (1 : ℝ) ≤ |(z : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
        exact_mod_cast h1
      have hba : b - a = (z : ℝ) * (2 * Real.pi) := by
        have h1 : -a + b = (z : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hz.symm
        linarith
      rw [hba, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
      nlinarith [Real.pi_gt_three]
    subst hz0
    simp only [zero_zsmul] at hz
    linarith [neg_add_eq_zero.mp hz.symm]
  refine Prod.ext (funext fun i ↦ hcoord _ _ (hq₁.1 i) (hq₂.1 i) ?_)
    (funext fun i ↦ hcoord _ _ (hq₁.2 i) (hq₂.2 i) ?_)
  · simpa only [torus2PiCover_apply] using congrFun hof.1 i
  · simpa only [torus2PiCover_apply] using congrFun hof.2 i

/-- **Counterexample to the literal wording of Remark 1.2 (`integrals_en_7_.tex` lines 100–102)**:
even on the compact flat 6-torus `FourWaveTorusSpace 3` (`d = 6 \ge 4 \cdot 1`,
`\chi_{6, 4}(\nu) = 1`) with a fixed `C^\infty` noncritical phase `\Omega` (`\Psi = \emptyset`),
joint continuity of `(k, x) \mapsto F_k(x)` on `K \times \mathcal{M}` together with pointwise `C^2`
smoothness in `x` does NOT yield a `k`-independent constant `C` in `\eqref{statement}` (even at
fixed `\rho = 0`) without uniform `C^2` derivative bounds on `F_k`. -/
theorem not_remark_1_2_of_joint_continuous_F_only :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (F : K → FourWaveTorusSpace 3 → ℝ) (Ω : FourWaveTorusSpace 3 → ℝ)
      (hΩ : ContMDiff (fourWaveModel 3) 𝓘(ℝ) 5 Ω),
      Continuous (Function.uncurry F) ∧
      (∀ k : K, ContMDiff (fourWaveModel 3) 𝓘(ℝ) 2 (F k)) ∧
      (zeroLevelSet Ω).Nonempty ∧
      HasUniformDegeneracyLowerBound (I := fourWaveModel 3) (fun _ : K ↦ Ω) 1 1 ∧
      ¬ ∃ C > 0, ∀ k : K, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |singularIntegral (fourWaveModel 3) (FourWaveTorusSpace 3) (F k) Ω 0 ν -
          ν⁻¹ * Real.exp (-|(0 : ℝ)|) *
            asymptoticIntegral (fourWaveModel 3) (FourWaveTorusSpace 3)
              toContMDiffRiemannianMetric (F k) Ω hΩ| ≤
          C * chiFactor (Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ) (4 * 1) ν := by
  have _ : CompactSpace (FourWaveTorusSpace 3) :=
    (TauCeti.WithMetric.homeomorph (fourWaveProdMetric 3)).symm.compactSpace
  have _ : CompactSpace remarkParamSet := isCompact_iff_compactSpace.mp isCompact_remarkParamSet
  refine ⟨remarkParamSet, inferInstance, inferInstance, remarkFamilyF, remarkOmega,
    contMDiff_remarkOmega, continuous_uncurry_remarkFamilyF, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk0 : (k : ℝ) = 0
    · have hk_eq : k = ⟨0, mem_insert 0 _⟩ := Subtype.ext hk0
      have hfn : remarkFamilyF k = fun _ ↦ 0 := funext fun p ↦ by rw [hk_eq, remarkFamilyF_at_zero]
      rw [hfn]
      exact contMDiff_const
    · have hmem : (k : ℝ) ∈ Set.range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) := by
        rcases k.2 with h0 | hr
        · exact absurd h0 hk0
        · exact hr
      obtain ⟨m, hm⟩ := hmem
      have hk_eq : k = ⟨1 / ((m : ℝ) + 2), mem_insert_of_mem 0 ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      have hfn : remarkFamilyF k = remarkModeF m :=
        funext fun p ↦ by rw [hk_eq, remarkFamilyF_at_mode]
      rw [hfn]
      exact contMDiff_remarkModeF m
  · refine ⟨fourWaveCover 3 (0, 0), ?_⟩
    simp [mem_zeroLevelSet, remarkOmega_comp_cover]
  · intro _ a ha
    rw [criticalZeroSet_remarkOmega_eq_empty] at ha
    exact ha.elim
  · rintro ⟨C, hC_pos, hC_all⟩
    let r : ℝ := 1 / 2
    have hr_pos : 0 < r := by norm_num
    have hr_le1 : r ≤ 1 := by norm_num
    let μ := TauCeti.riemannianVolume (fourWaveModel 3) (FourWaveTorusSpace 3)
    have _ : IsLocallyFiniteMeasure μ := TauCeti.isLocallyFiniteMeasure_riemannianVolume
    have _ : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
    let c₀ : ℝ := (Real.pi / 20) * (2 * r) ^ 5
    have hc₀_pos : 0 < c₀ := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (max (3 * Real.pi / (4 * r)) ((C / c₀) ^ 2))
    let m : ℕ := M + 2
    have hm_gt_r : 3 * Real.pi / (4 * ((m : ℝ) + 2)) < r := by
      have h1 : 3 * Real.pi / (4 * r) < (m : ℝ) + 2 := by
        have : (M : ℝ) < (m : ℝ) + 2 := by dsimp [m]; push_cast; linarith
        exact (le_max_left _ _).trans_lt (hM.trans this)
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * r)).mp h1
      linarith
    let ν : ℝ := 1 / ((m : ℝ) + 2)
    have hν_pos : 0 < ν := by positivity
    have hν_half : ν ≤ 1 / 2 := by
      dsimp only [ν]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ (m : ℝ) + 2)
    let k_m : remarkParamSet := ⟨ν, mem_insert_of_mem 0 ⟨m, rfl⟩⟩
    have hasymp0 : asymptoticIntegral (fourWaveModel 3) (FourWaveTorusSpace 3)
        toContMDiffRiemannianMetric (remarkFamilyF k_m) remarkOmega contMDiff_remarkOmega = 0 := by
      change Real.pi * ∫ y : regularZeroSet (fourWaveModel 3) remarkOmega,
        remarkFamilyF k_m y.1 / covectorNormGrad (I := fourWaveModel 3) remarkOmega y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric contMDiff_remarkOmega = 0
      have hzero : (fun y : regularZeroSet (fourWaveModel 3) remarkOmega ↦
          remarkFamilyF k_m y.1 / covectorNormGrad (I := fourWaveModel 3) remarkOmega y.1) =
          fun _ ↦ 0 := by
        ext y
        have hF0 : remarkFamilyF k_m y.1 = 0 := by
          rw [remarkFamilyF_at_mode]
          exact remarkModeF_eq_zero_of_omega_eq_zero m ((mem_regularZeroSet _).mp y.2).1
        rw [hF0, zero_div]
      rw [hzero, integral_zero, mul_zero]
    let a_m : ℝ := Real.pi / (4 * ((m : ℝ) + 2))
    let b_m : ℝ := 3 * Real.pi / (4 * ((m : ℝ) + 2))
    have hab : a_m < b_m := by
      dsimp only [a_m, b_m]
      exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
    let Q : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      (Set.pi Set.univ fun i : Fin 3 ↦ if i = 0 then Ioo a_m b_m else Ioo (-r) r) ×ˢ
        (Set.pi Set.univ fun _ : Fin 3 ↦ Ioo (-r) r)
    have hQ_sub_cube : Q ⊆ {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        (∀ i : Fin 3, q.1 i ∈ Ioo (-r) r) ∧ (∀ i : Fin 3, q.2 i ∈ Ioo (-r) r)} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      refine ⟨fun i ↦ ?_, fun i ↦ hy i (mem_univ i)⟩
      have hxi := hx i (mem_univ i)
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte] at hxi
        exact ⟨by linarith [hxi.1, show (0 : ℝ) < a_m by positivity], hxi.2.trans hm_gt_r⟩
      · simpa [hi] using hxi
    have hQ_open : IsOpen Q :=
      (isOpen_set_pi finite_univ fun i _ ↦ by split_ifs <;> exact isOpen_Ioo).prod
        (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
    have hS_open : IsOpen (fourWaveCover 3 '' Q) :=
      (isLocalDiffeomorph_fourWaveCover 3 1 le_rfl).isOpenMap Q hQ_open
    have hS_meas : MeasurableSet (fourWaveCover 3 '' Q) := hS_open.measurableSet
    let b_std := (Pi.basisFun ℝ (Fin 3)).prod (Pi.basisFun ℝ (Fin 3))
    have hvol_eq : μ (fourWaveCover 3 '' Q) = b_std.addHaar Q := by
      have h1 := b_std.setLIntegral_riemannianVolume_image_of_injOn
        (I := fourWaveModel 3) (M := FourWaveTorusSpace 3)
        rfl hQ_meas
        ((fourWaveCover3_injOn_cube hr_le1).mono hQ_sub_cube)
        (fun q _ ↦ ((contMDiff_fourWaveCover 3 1) q).mdifferentiableAt one_ne_zero)
        (fun _ ↦ (1 : ℝ≥0∞))
      simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at h1
      rw [h1]
      have hjac : ∀ q ∈ Q, ENNReal.ofReal
          (TauCeti.riemannianJacobian (I := fourWaveModel 3) b_std (fourWaveCover 3) q) = 1 := by
        intro q _
        rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
        have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
            (fourWaveModel 3) (fourWaveCover 3) q (b_std i)) = 1 := by
          have hid : ∀ i : Fin 3 ⊕ Fin 3, mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
              (fourWaveModel 3) (fourWaveCover 3) q (b_std i) =
              (b_std i : TangentSpace (fourWaveModel 3) (fourWaveCover 3 q)) := fun i ↦ by
            rw [mfderiv_fourWaveCover]; rfl
          ext i j
          rw [Matrix.gram_apply, inner_fourWaveTorusSpace, hid i, hid j, Matrix.one_apply]
          rcases i with i | i <;> rcases j with j | j <;>
            simp [b_std, Pi.basisFun_apply, Pi.single_apply, eq_comm]
        rw [hgram, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun hQ_meas hjac, setLIntegral_one]
    have haddHaar_eq : b_std.addHaar = (volume : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) := by
      have _ : (volume : Measure (Fin 3 → ℝ)).IsAddHaarMeasure :=
        MeasureTheory.isAddHaarMeasure_volume_pi (Fin 3)
      have _ : (volume : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]; infer_instance
      have hpar : volume (parallelepiped (⇑b_std : (Fin 3 ⊕ Fin 3) → _)) = 1 := by
        have heq : parallelepiped (⇑b_std : (Fin 3 ⊕ Fin 3) → _) =
            (Set.pi Set.univ fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) ×ˢ
              (Set.pi Set.univ fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) := by
          ext ⟨x, y⟩
          simp only [parallelepiped_basis_eq, Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc]
          constructor
          · intro h
            exact ⟨fun i ↦ by simpa [b_std] using h (Sum.inl i),
              fun i ↦ by simpa [b_std] using h (Sum.inr i)⟩
          · rintro ⟨hx, hy⟩ (i | i)
            · simpa [b_std] using hx i
            · simpa [b_std] using hy i
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi]
        simp [Real.volume_Icc]
      have hsmul := Measure.isAddLeftInvariant_eq_smul_of_innerRegular
        b_std.addHaar (volume : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
      have hval := congrArg (fun ν : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
        ν (parallelepiped (⇑b_std : (Fin 3 ⊕ Fin 3) → _))) hsmul
      rw [b_std.addHaar_self, smul_apply, hpar, ENNReal.smul_def, smul_eq_mul, mul_one] at hval
      have hc1 : b_std.addHaar.addHaarScalarFactor
          (volume : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) = 1 :=
        ENNReal.coe_eq_one.mp hval.symm
      rw [hsmul, hc1, one_smul]
    have hvol_Q : (b_std.addHaar Q).toReal = (b_m - a_m) * (2 * r) ^ 5 := by
      rw [haddHaar_eq]
      have hvol_prod : volume Q =
          volume (Set.pi Set.univ fun i : Fin 3 ↦ if i = 0 then Ioo a_m b_m else Ioo (-r) r) *
          volume (Set.pi Set.univ fun _ : Fin 3 ↦ Ioo (-r) r) := by
        dsimp only [Q]
        rw [Measure.volume_eq_prod, Measure.prod_prod]
      rw [hvol_prod, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_three,
        Fin.prod_univ_three]
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Real.volume_Ioo]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith)]
      ring
    let g_int : FourWaveTorusSpace 3 → ℝ :=
      fun p ↦ (remarkFamilyF k_m p * Real.cos (0 * ν⁻¹ * remarkOmega p)) /
        (remarkOmega p ^ 2 + ν ^ 2)
    have hg_nonneg : ∀ p, 0 ≤ g_int p := fun p ↦ by
      dsimp only [g_int]
      rw [zero_mul, zero_mul, Real.cos_zero, mul_one, remarkFamilyF_at_mode]
      exact div_nonneg (remarkModeF_nonneg m p) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hg_cont : Continuous g_int := by
      dsimp only [g_int]
      have hFm_cont : Continuous (remarkFamilyF k_m) := by
        have hfn : remarkFamilyF k_m = remarkModeF m :=
          funext fun p ↦ remarkFamilyF_at_mode m p
        rw [hfn]
        exact (contMDiff_remarkModeF m).continuous
      exact (hFm_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul contMDiff_remarkOmega.continuous))).div
        ((contMDiff_remarkOmega.continuous.pow 2).add continuous_const) fun p ↦
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hν_pos))
    have hg_int : Integrable g_int μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_lower : ∀ p ∈ fourWaveCover 3 '' Q,
        (1 / 10 : ℝ) * ((m : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ g_int p := by
      rintro _ ⟨⟨x, y⟩, hq, rfl⟩
      dsimp only [g_int]
      rw [zero_mul, zero_mul, Real.cos_zero, mul_one, remarkFamilyF_at_mode,
        remarkModeF_comp_cover, remarkOmega_comp_cover]
      have hx0 : x 0 ∈ Ioo a_m b_m := by simpa using hq.1 0 (mem_univ 0)
      have harg_lo : Real.pi / 2 ≤ 2 * ((m : ℝ) + 2) * x 0 := by
        have h1 : a_m ≤ x 0 := hx0.1.le
        have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        dsimp only [a_m] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 2) by positivity)
        have h3 : 2 * ((m : ℝ) + 2) * (Real.pi / (4 * ((m : ℝ) + 2))) = Real.pi / 2 := by
          field_simp [hmpos.ne']; ring
        linarith
      have harg_hi : 2 * ((m : ℝ) + 2) * x 0 ≤ 3 * Real.pi / 2 := by
        have h1 : x 0 ≤ b_m := hx0.2.le
        have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        dsimp only [b_m] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 2) by positivity)
        have h3 : 2 * ((m : ℝ) + 2) * (3 * Real.pi / (4 * ((m : ℝ) + 2))) = 3 * Real.pi / 2 := by
          field_simp [hmpos.ne']; ring
        linarith
      have hcos_nonpos : Real.cos (2 * ((m : ℝ) + 2) * x 0) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le harg_lo (by linarith)
      have hnum : ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) ≤
          ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (2 * ((m : ℝ) + 2) * x 0)) := by
        have h1 : (1 : ℝ) ≤ 1 - Real.cos (2 * ((m : ℝ) + 2) * x 0) := by linarith
        simpa using mul_le_mul_of_nonneg_left h1
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2) _)
      have hsin_le : |Real.sin (x 0)| ≤ 3 * ν := by
        have hx0_pos : 0 < x 0 := lt_trans (by positivity) hx0.1
        have h1 : |Real.sin (x 0)| ≤ |x 0| := Real.abs_sin_le_abs
        rw [abs_of_pos hx0_pos] at h1
        have h2 : b_m ≤ 3 * ν := by
          dsimp only [b_m, ν]
          rw [div_le_iff₀ (by positivity)]
          have : Real.pi < 4 := Real.pi_lt_four
          field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
          linarith
        linarith [hx0.2]
      have hden_le : Real.sin (x 0) ^ 2 + ν ^ 2 ≤ 10 * ν ^ 2 := by
        have hsq : Real.sin (x 0) ^ 2 ≤ (3 * ν) ^ 2 := by
          rw [← sq_abs (Real.sin (x 0))]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
        nlinarith
      have hden_pos : 0 < Real.sin (x 0) ^ 2 + ν ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hν_pos)
      calc (1 / 10 : ℝ) * ((m : ℝ) + 2) ^ (3 / 2 : ℝ)
          = ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) / (10 * ν ^ 2) := by
            have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hpow : ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) + 2) ^ (2 : ℝ) =
                ((m : ℝ) + 2) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hmpos]; norm_num
            dsimp only [ν]
            rw [div_pow, one_pow, mul_one_div, div_div_eq_mul_div, ← Real.rpow_two]
            rw [hpow]; ring
        _ ≤ ((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) / (Real.sin (x 0) ^ 2 + ν ^ 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hden_pos hden_le
        _ ≤ (((m : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * (1 - Real.cos (2 * ((m : ℝ) + 2) * x 0))) /
              (Real.sin (x 0) ^ 2 + ν ^ 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have hsing_ge : c₀ * Real.sqrt ((m : ℝ) + 2) ≤
        singularIntegral (fourWaveModel 3) (FourWaveTorusSpace 3)
          (remarkFamilyF k_m) remarkOmega 0 ν := by
      change c₀ * Real.sqrt ((m : ℝ) + 2) ≤ ∫ p, g_int p ∂μ
      have h1 : ∫ p in fourWaveCover 3 '' Q, g_int p ∂μ ≤ ∫ p, g_int p ∂μ :=
        setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg)
      have h2 : ∫ p in fourWaveCover 3 '' Q, ((1 / 10 : ℝ) * ((m : ℝ) + 2) ^ (3 / 2 : ℝ)) ∂μ ≤
          ∫ p in fourWaveCover 3 '' Q, g_int p ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_lt_top μ _).ne) hg_int.integrableOn
          hS_meas hg_lower
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_eq, hvol_Q] at h2
      have hba : b_m - a_m = Real.pi / (2 * ((m : ℝ) + 2)) := by
        dsimp only [a_m, b_m]
        field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
        ring
      have hrhs_eq : (b_m - a_m) * (2 * r) ^ 5 * ((1 / 10 : ℝ) * ((m : ℝ) + 2) ^ (3 / 2 : ℝ)) =
          c₀ * Real.sqrt ((m : ℝ) + 2) := by
        rw [hba, Real.sqrt_eq_rpow]
        have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hpow : ((m : ℝ) + 2) ^ (3 / 2 : ℝ) / ((m : ℝ) + 2) =
            ((m : ℝ) + 2) ^ (1 / 2 : ℝ) := by
          rw [div_eq_iff hmpos.ne', ← Real.rpow_add_one hmpos.ne']; norm_num
        dsimp only [c₀]
        calc Real.pi / (2 * ((m : ℝ) + 2)) * (2 * r) ^ 5 *
                ((1 / 10 : ℝ) * ((m : ℝ) + 2) ^ (3 / 2 : ℝ))
            = (Real.pi / 20) * (2 * r) ^ 5 * (((m : ℝ) + 2) ^ (3 / 2 : ℝ) / ((m : ℝ) + 2)) := by
              field_simp [hmpos.ne']; ring
          _ = (Real.pi / 20) * (2 * r) ^ 5 * ((m : ℝ) + 2) ^ (1 / 2 : ℝ) := by rw [hpow]
      linarith
    have hbd := hC_all k_m (ν := ν) hν_pos hν_half
    have hchi_m : chiFactor (Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ) (4 * 1) ν = 1 := by
      have hfin : Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) = 6 := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
      rw [hfin]
      exact chiFactor_of_ne (by norm_num) _
    have hsing_nonneg :
        0 ≤ singularIntegral (fourWaveModel 3) (FourWaveTorusSpace 3)
          (remarkFamilyF k_m) remarkOmega 0 ν :=
      integral_nonneg hg_nonneg
    rw [hasymp0, mul_zero, sub_zero, hchi_m, mul_one, abs_of_nonneg hsing_nonneg] at hbd
    have hC_lt : C < c₀ * Real.sqrt ((m : ℝ) + 2) := by
      have h1 : (C / c₀) ^ 2 < (m : ℝ) + 2 := by
        have : (M : ℝ) < (m : ℝ) + 2 := by dsimp [m]; push_cast; linarith
        exact (le_max_right _ _).trans_lt (hM.trans this)
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_lt_iff₀ hc₀_pos).mp h2
      linarith
    linarith

end Remark12Counterexample

end Papers.arxiv_2509_21604
