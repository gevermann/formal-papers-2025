module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Limit cycles
   appearing from the perturbation of a cubic isochronous center", arXiv:2503.09014,
   https://arxiv.org/abs/2503.09014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09014.Defs

import PaperLib.Analysis.ODE.ParametricFlow
import PaperLib.Dynamics.Flow.IsochronousAveraging.IterateIsolation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2503_09014.ZeroBound
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Poincaré Return Map, Melnikov Expansion, and Periodic-Orbit Reduction for $S_2^*$

Smooth first-return map, Melnikov first-order expansion, and periodic-orbit-to-zero-set reduction
for polynomial perturbations `(1.3)` of the cubic isochronous center $S_2^*$:

## Main declarations

1. **Smoothness and orthogonality**: `contDiff_evalTwo`, `contDiff_perturbedS2StarField`,
   `contDiffOn_firstIntegralH`, `hasFDerivAt_firstIntegralH`, `fderiv_firstIntegralH_apply`,
   `fderiv_firstIntegralH_s2StarField`, and `fderiv_firstIntegralH_s2StarOrbit`.
2. **Compact level bands**: `levelBand` and `isCompact_levelBand`.
3. **Parametric flow, Poincaré map, and Melnikov reduction**: `returnMap_zero_set_reduction`
   reducing periodic orbits of `(1.3)` in `levelBand a b` to zeros of a smooth perturbation
   `Ψ(·, ε)` of `-abelianIntegral f g` via `ODE.parametricFlow`, the implicit function theorem,
   parametric integration, polar angle lifting, and `Dynamics.iterate_eq_iff_fix_of_strictMonoOn`.

## Source correspondence

- `main.tex:69-81` (system `(1.3)`, first integral `(1.4)`, Abelian integral `(1.5)`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09014

open PaperLib

/-! ### 1. Smoothness of Vector Fields and `firstIntegralH`, and Orthogonality with `S₂*` -/

/-- Every bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` evaluates to a real-analytic function
on `ℝ × ℝ`. -/
theorem contDiff_evalTwo (f : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ ⊤ (evalTwo f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show evalTwo (MvPolynomial.C a) = fun _ : ℝ × ℝ ↦ a from
      funext fun p ↦ by rw [evalTwo_apply, MvPolynomial.eval_C]]
    exact contDiff_const
  | add p q hp hq =>
    rw [show evalTwo (p + q) = fun x : ℝ × ℝ ↦ evalTwo p x + evalTwo q x from
      funext fun x ↦ by simp only [evalTwo_apply, map_add]]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show evalTwo (p * MvPolynomial.X i) = fun x : ℝ × ℝ ↦ evalTwo p x * ![x.1, x.2] i from
      funext fun x ↦ by simp only [evalTwo_apply, map_mul, MvPolynomial.eval_X]]
    fin_cases i
    · simpa using hp.mul contDiff_fst
    · simpa using hp.mul contDiff_snd

/-- The unperturbed vector field `s2StarField` is real-analytic on `ℝ × ℝ`. -/
private theorem contDiff_s2StarField : ContDiff ℝ ⊤ s2StarField := by
  rw [s2StarField_def]
  exact ((contDiff_snd.neg.add (contDiff_fst.pow 3)).sub
    (contDiff_fst.mul (contDiff_snd.pow 2))).prodMk
    ((contDiff_fst.add ((contDiff_fst.pow 2).mul contDiff_snd)).sub (contDiff_snd.pow 3))

/-- The perturbed vector field `(p, ε) ↦ perturbedS2StarField f g ε p` is real-analytic on
`(ℝ × ℝ) × ℝ`. -/
theorem contDiff_perturbedS2StarField (f g : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × ℝ ↦ perturbedS2StarField f g z.2 z.1) := by
  rw [show (fun z : (ℝ × ℝ) × ℝ ↦ perturbedS2StarField f g z.2 z.1) =
      fun z : (ℝ × ℝ) × ℝ ↦
        ((s2StarField z.1).1 + z.2 * evalTwo f z.1, (s2StarField z.1).2 + z.2 * evalTwo g z.1)
      from funext fun z ↦ Prod.ext (by simp [perturbedS2StarField_apply])
        (by simp [perturbedS2StarField_apply])]
  have hs : ContDiff ℝ ⊤ (fun z : (ℝ × ℝ) × ℝ ↦ s2StarField z.1) :=
    contDiff_s2StarField.comp contDiff_fst
  exact (hs.fst.add (contDiff_snd.mul ((contDiff_evalTwo f).comp contDiff_fst))).prodMk
    (hs.snd.add (contDiff_snd.mul ((contDiff_evalTwo g).comp contDiff_fst)))

/-- `firstIntegralH` is real-analytic on `s2StarPuncturedAnnulus`. -/
theorem contDiffOn_firstIntegralH :
    ContDiffOn ℝ ⊤ firstIntegralH s2StarPuncturedAnnulus := by
  rw [firstIntegralH_def]
  exact (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn).div
    ((contDiff_const.add ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).contDiffOn)
    fun p hp ↦ (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp).1.ne'

private theorem contDiffOn_integratingFactorMu :
    ContDiffOn ℝ ⊤ integratingFactorMu s2StarPuncturedAnnulus := by
  rw [integratingFactorMu_def]
  refine contDiffOn_const.div (((contDiff_const.add
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).pow 2).contDiffOn) fun p hp ↦ ?_
  exact pow_ne_zero 2 (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp).1.ne'

/-- Explicit Fréchet derivative of `firstIntegralH` on `s2StarPuncturedAnnulus`:
`DH(p) = μ(p) • ((S₂*(p))₂ dx - (S₂*(p))₁ dy)`. -/
theorem hasFDerivAt_firstIntegralH {p : ℝ × ℝ} (hp : p ∈ s2StarPuncturedAnnulus) :
    HasFDerivAt firstIntegralH
      (integratingFactorMu p •
        ((s2StarField p).2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (s2StarField p).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hden_ne := (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp).1.ne'
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hnum := (hfst.pow 2).add (hsnd.pow 2)
  have hden := ((hfst.const_mul 2).mul hsnd).const_add 1
  rw [show firstIntegralH = fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) * (1 + 2 * q.1 * q.2)⁻¹ from
    funext fun q ↦ by rw [firstIntegralH_apply, div_eq_mul_inv]]
  refine (hnum.mul ((hasFDerivAt_inv hden_ne).comp p hden)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [integratingFactorMu_apply, s2StarField_apply, smul_eq_mul]
  field_simp [hden_ne]; ring

/-- Pointwise evaluation of `fderiv ℝ firstIntegralH p v` on `s2StarPuncturedAnnulus`. -/
theorem fderiv_firstIntegralH_apply {p : ℝ × ℝ} (hp : p ∈ s2StarPuncturedAnnulus) (v : ℝ × ℝ) :
    fderiv ℝ firstIntegralH p v =
      integratingFactorMu p * ((s2StarField p).2 * v.1 - (s2StarField p).1 * v.2) := by
  rw [(hasFDerivAt_firstIntegralH hp).fderiv]
  simp [smul_eq_mul, mul_sub]

/-- Orthogonality of `DH` with the unperturbed flow field `S₂*`. -/
theorem fderiv_firstIntegralH_s2StarField {p : ℝ × ℝ} (hp : p ∈ s2StarPuncturedAnnulus) :
    fderiv ℝ firstIntegralH p (s2StarField p) = 0 := by
  rw [fderiv_firstIntegralH_apply hp]; ring

/-- Expression of the directional derivative of `firstIntegralH` along `(f, g)` on
`s2StarOrbit h` matching the integrand of `abelianIntegral f g h`. -/
theorem fderiv_firstIntegralH_s2StarOrbit {f g : MvPolynomial (Fin 2) ℝ}
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    fderiv ℝ firstIntegralH (s2StarOrbit h θ)
        (evalTwo f (s2StarOrbit h θ), evalTwo g (s2StarOrbit h θ)) =
      -(integratingFactorMu (s2StarOrbit h θ) *
        (evalTwo g (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).1) θ -
          evalTwo f (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).2) θ)) := by
  have hγ := hasDerivAt_s2StarOrbit hh θ
  have hd1 : deriv (fun φ ↦ (s2StarOrbit h φ).1) θ = (s2StarField (s2StarOrbit h θ)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hγ).deriv
  have hd2 : deriv (fun φ ↦ (s2StarOrbit h φ).2) θ = (s2StarField (s2StarOrbit h θ)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hγ).deriv
  rw [fderiv_firstIntegralH_apply (s2StarOrbit_mem_puncturedAnnulus hh θ), hd1, hd2]
  ring

/-! ### 2. Compact Level Bands `levelBand a b` -/

/-- Closed level band `{p ∈ s2StarPuncturedAnnulus | a ≤ H(p) ≤ b}` between level curves
`H = a` and `H = b`. -/
def levelBand (a b : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ s2StarPuncturedAnnulus | a ≤ firstIntegralH p ∧ firstIntegralH p ≤ b}

/-- Defining equality for `levelBand`. -/
theorem levelBand_def (a b : ℝ) : levelBand a b =
    {p ∈ s2StarPuncturedAnnulus | a ≤ firstIntegralH p ∧ firstIntegralH p ≤ b} := by rfl

/-- Membership characterization for `levelBand`. -/
@[simp, grind =]
theorem mem_levelBand_iff {a b : ℝ} {p : ℝ × ℝ} : p ∈ levelBand a b ↔
    p ∈ s2StarPuncturedAnnulus ∧ a ≤ firstIntegralH p ∧ firstIntegralH p ≤ b := by exact Iff.rfl

private lemma levelBand_bounds {a b : ℝ} (ha : 0 < a) (hb : b < 1) {p : ℝ × ℝ}
    (hp : p ∈ levelBand a b) :
    a / (1 + a) ≤ p.1 ^ 2 + p.2 ^ 2 ∧
      p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) ∧
      (p.1 - p.2) ^ 2 ≤ 1 - (1 - b) * (a / (1 + a)) := by
  rw [mem_levelBand_iff] at hp
  have hden : 0 < 1 + 2 * p.1 * p.2 := (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp.1).1
  have ha_mul : a * (1 + 2 * p.1 * p.2) ≤ p.1 ^ 2 + p.2 ^ 2 :=
    (le_div_iff₀ hden).mp (firstIntegralH_apply p ▸ hp.2.1)
  have hb_mul : p.1 ^ 2 + p.2 ^ 2 ≤ b * (1 + 2 * p.1 * p.2) :=
    (div_le_iff₀ hden).mp (firstIntegralH_apply p ▸ hp.2.2)
  have hlow : a / (1 + a) ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (p.1 + p.2)]
  have hhigh : p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) := by
    rw [le_div_iff₀ (sub_pos.mpr hb)]; nlinarith [sq_nonneg (p.1 - p.2)]
  have hdiff : (p.1 - p.2) ^ 2 ≤ 1 - (1 - b) * (a / (1 + a)) := by
    have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 + 2 * p.1 * p.2 := by
      nlinarith [mul_le_mul_of_nonneg_right hb.le hden.le]
    have h2 : (1 - b) * (p.1 ^ 2 + p.2 ^ 2) ≤ (1 - b) * (1 + 2 * p.1 * p.2) :=
      mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hb).le
    have h3 : (1 - b) * (a / (1 + a)) ≤ (1 - b) * (p.1 ^ 2 + p.2 ^ 2) :=
      mul_le_mul_of_nonneg_left hlow (sub_pos.mpr hb).le
    linarith [show (p.1 - p.2) ^ 2 = 1 + (p.1 ^ 2 + p.2 ^ 2) - (1 + 2 * p.1 * p.2) by ring]
  exact ⟨hlow, hhigh, hdiff⟩

/-- Every level band `levelBand a b` with `0 < a` and `b < 1` is compact in `ℝ × ℝ`. -/
theorem isCompact_levelBand {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact (levelBand a b) := by
  by_cases hab : a ≤ b
  · let c : ℝ := 1 - (1 - b) * (a / (1 + a))
    have hc_lt : c < 1 := by
      have : 0 < (1 - b) * (a / (1 + a)) := mul_pos (sub_pos.mpr hb) (div_pos ha (by linarith))
      linarith
    let K : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | a / (1 + a) ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ b / (1 - b) ∧
        (p.1 - p.2) ^ 2 ≤ c ∧ a * (1 + 2 * p.1 * p.2) ≤ p.1 ^ 2 + p.2 ^ 2 ∧
        p.1 ^ 2 + p.2 ^ 2 ≤ b * (1 + 2 * p.1 * p.2)}
    have hK_eq : levelBand a b = K := by
      ext p; constructor
      · intro hp
        obtain ⟨h1, h2, h3⟩ := levelBand_bounds ha hb hp
        rw [mem_levelBand_iff] at hp
        have hden := (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp.1).1
        exact ⟨h1, h2, h3, (le_div_iff₀ hden).mp (firstIntegralH_apply p ▸ hp.2.1),
          (div_le_iff₀ hden).mp (firstIntegralH_apply p ▸ hp.2.2)⟩
      · rintro ⟨h1, _, h3, ha_mul, hb_mul⟩
        have hpos_sum : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (div_pos ha (by linarith)) h1
        have hne : p ≠ (0, 0) := fun hp0 ↦ by simp [hp0] at hpos_sum
        have habs : |p.1 - p.2| < 1 := by
          rw [← Real.sqrt_sq_eq_abs]
          simpa using Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt h3 hc_lt)
        have hp_ann := mem_s2StarPuncturedAnnulus_iff.mpr ⟨hne, habs⟩
        have hden := (mem_s2StarPuncturedAnnulus_iff_firstIntegralH.mp hp_ann).1
        exact ⟨hp_ann, by rw [firstIntegralH_apply, le_div_iff₀ hden]; exact ha_mul,
          by rw [firstIntegralH_apply, div_le_iff₀ hden]; exact hb_mul⟩
    have hK_closed : IsClosed K := by
      have hf1 : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
        (continuous_fst.pow 2).add (continuous_snd.pow 2)
      have hf2 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) :=
        (continuous_fst.sub continuous_snd).pow 2
      have hf3 : Continuous (fun p : ℝ × ℝ ↦ 1 + 2 * p.1 * p.2) :=
        continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd)
      exact (isClosed_le continuous_const hf1).inter ((isClosed_le hf1 continuous_const).inter
        ((isClosed_le hf2 continuous_const).inter ((isClosed_le (continuous_const.mul hf3) hf1
          ).inter (isClosed_le hf1 (continuous_const.mul hf3)))))
    have hK_bdd : IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0, 0)]
      refine ⟨Real.sqrt (b / (1 - b)), fun p hp ↦ ?_⟩
      have hp1 : |p.1| ≤ Real.sqrt (b / (1 - b)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2, hp.2.1])
      have hp2 : |p.2| ≤ Real.sqrt (b / (1 - b)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1, hp.2.1])
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_le hp1 hp2
    exact hK_eq ▸ Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  · exact (show levelBand a b = ∅ from Set.eq_empty_of_forall_notMem fun p hp ↦
      hab (le_trans hp.2.1 hp.2.2)) ▸ isCompact_empty

/-! ### 3. Tube Lemma and Trigonometric Orbit Sector Bounds -/

private lemma exists_delta_subset_of_isOpen {α : Type*} [TopologicalSpace α]
    {K : Set α} {S : Set (α × ℝ)} (hK : IsCompact K) (hS : IsOpen S)
    (hsub : K ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ S) : ∃ δ > 0, K ×ˢ Ioo (-δ) δ ⊆ S := by
  obtain ⟨u, v, _, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hS hsub
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  refine ⟨r, hr_pos, fun ⟨x, ε⟩ ⟨hx, hε⟩ ↦ huv ⟨hKu hx, hr ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hε

private lemma exists_delta_pos_of_compact {α : Type*} [TopologicalSpace α]
    {K U : Set α} {δ₀ : ℝ} {G : α × ℝ → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hδ₀ : 0 < δ₀) (hG : ContinuousOn G (U ×ˢ Ioo (-δ₀) δ₀)) (hpos : ∀ x ∈ K, 0 < G (x, 0)) :
    ∃ δ ∈ Ioo (0 : ℝ) δ₀, ∀ x ∈ K, ∀ ε ∈ Ioo (-δ) δ, 0 < G (x, ε) := by
  have hS : IsOpen ((U ×ˢ Ioo (-δ₀) δ₀) ∩ G ⁻¹' Ioi 0) :=
    hG.isOpen_inter_preimage (hU.prod isOpen_Ioo) isOpen_Ioi
  have hsub : K ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ (U ×ˢ Ioo (-δ₀) δ₀) ∩ G ⁻¹' Ioi 0 := by
    rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact ⟨⟨hKU hx, neg_lt_zero.mpr hδ₀, hδ₀⟩, hpos x hx⟩
  obtain ⟨r, hr_pos, hr⟩ := exists_delta_subset_of_isOpen hK hS hsub
  refine ⟨min (r / 2) (δ₀ / 2), ⟨lt_min (half_pos hr_pos) (half_pos hδ₀),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)⟩, fun x hx ε hε ↦ ?_⟩
  have h1 : min (r / 2) (δ₀ / 2) < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  exact (hr ⟨hx, ⟨lt_trans (neg_lt_neg h1) hε.1, lt_trans hε.2 h1⟩⟩).2

private lemma sin_ge_half_of_mem {t : ℝ} (ht : t ∈ Icc (Real.pi / 6) (5 * Real.pi / 6)) :
    1 / 2 ≤ Real.sin t := by
  rw [← Real.sin_pi_div_six]
  rcases le_total t (Real.pi / 2) with hle | hge
  · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, ht.1], hle⟩ ht.1
  · rw [← Real.sin_pi_sub t]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [ht.2, Real.pi_pos], by linarith⟩ (by linarith [ht.2])

private lemma cos_le_neg_sqrt_three_div_two_of_mem {t : ℝ}
    (ht : t ∈ Icc (5 * Real.pi / 6) (7 * Real.pi / 6)) : Real.cos t ≤ -(Real.sqrt 3 / 2) := by
  rw [← Real.cos_pi_div_six]
  rcases le_total t Real.pi with hle | hge
  · rw [show Real.cos t = -Real.cos (Real.pi - t) by rw [Real.cos_pi_sub, neg_neg],
      neg_le_neg_iff]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [ht.1, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [ht.1])
  · rw [show Real.cos t = -Real.cos (t - Real.pi) by
        have h := Real.cos_add_pi (t - Real.pi); rw [sub_add_cancel] at h; linarith,
      neg_le_neg_iff]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [ht.2])

private lemma sin_le_neg_half_of_mem {t : ℝ}
    (ht : t ∈ Icc (7 * Real.pi / 6) (11 * Real.pi / 6)) : Real.sin t ≤ -(1 / 2) := by
  rw [show Real.sin t = -Real.sin (t - Real.pi) by
      have := Real.sin_add_pi (t - Real.pi); rw [sub_add_cancel] at this; linarith,
    neg_le_neg_iff]
  exact sin_ge_half_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma s2StarOrbit_snd_pos_sector_one {h t : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (Real.pi / 6) (5 * Real.pi / 6)) : 0 < (s2StarOrbit h t).2 := by
  rw [s2StarOrbit_apply, Dynamics.polarCoord_def]; dsimp only
  exact mul_pos (s2StarRadius_pos hh t) (lt_of_lt_of_le (by norm_num) (sin_ge_half_of_mem ht))

private lemma s2StarOrbit_fst_neg_sector_two {h t : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (5 * Real.pi / 6) (7 * Real.pi / 6)) : (s2StarOrbit h t).1 < 0 := by
  rw [s2StarOrbit_apply, Dynamics.polarCoord_def]; dsimp only
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact mul_neg_of_pos_of_neg (s2StarRadius_pos hh t)
    (by linarith [cos_le_neg_sqrt_three_div_two_of_mem ht])

private lemma s2StarOrbit_snd_neg_sector_three {h t : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (7 * Real.pi / 6) (11 * Real.pi / 6)) : (s2StarOrbit h t).2 < 0 := by
  rw [s2StarOrbit_apply, Dynamics.polarCoord_def]; dsimp only
  exact mul_neg_of_pos_of_neg (s2StarRadius_pos hh t)
    (lt_of_le_of_lt (sin_le_neg_half_of_mem ht) (by norm_num))

private lemma cos_ge_sqrt_three_div_two_of_abs_le {u : ℝ} (hu : |u| ≤ Real.pi / 6) :
    Real.sqrt 3 / 2 ≤ Real.cos u := by
  rw [← Real.cos_abs u, ← Real.cos_pi_div_six]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, le_trans hu (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu

private lemma s2StarOrbit_fst_pos_of_abs_le {h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hu : |u| ≤ Real.pi / 6) : 0 < (s2StarOrbit h u).1 := by
  rw [s2StarOrbit_apply, Dynamics.polarCoord_def]; dsimp only
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact mul_pos (s2StarRadius_pos hh u) (by linarith [cos_ge_sqrt_three_div_two_of_abs_le hu])

private lemma s2StarField_s2StarOrbit_snd_pos_of_abs_le {h u : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hu : |u| ≤ Real.pi / 6) : 0 < (s2StarField (s2StarOrbit h u)).2 := by
  have hd : HasDerivAt (fun θ ↦ (s2StarOrbit h θ).2) (s2StarField (s2StarOrbit h u)).2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_s2StarOrbit hh u)
  have hdr := (hasDerivAt_s2StarRadius hh u).mul (Real.hasDerivAt_sin u)
  rw [show (fun θ ↦ (s2StarOrbit h θ).2) = fun θ ↦ s2StarRadius h θ * Real.sin θ from
      funext fun θ ↦ by simp [s2StarOrbit_apply]] at hd
  rw [show (s2StarField (s2StarOrbit h u)).2 =
      s2StarRadius h u * (s2StarRadius h u ^ 2 * Real.cos (2 * u) * Real.sin u + Real.cos u)
      from by linarith [hd.unique hdr]]
  refine mul_pos (s2StarRadius_pos hh u) ?_
  have hcos_u := cos_ge_sqrt_three_div_two_of_abs_le hu
  have hcos_2u : 1 / 2 ≤ Real.cos (2 * u) := by
    rw [← Real.cos_abs (2 * u), ← Real.cos_pi_div_three]
    have habs2 : |2 * u| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans habs2 (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs2
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rcases le_total 0 u with hu_nonneg | hu_nonpos
  · have hsin_nonneg :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu_nonneg (by linarith [abs_le.mp hu, Real.pi_pos])
    have hterm : 0 ≤ s2StarRadius h u ^ 2 * Real.cos (2 * u) * Real.sin u :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hsin_nonneg
    linarith
  · rw [abs_le] at hu
    have hsin_lo : -(1 / 2 : ℝ) ≤ Real.sin u := by
      simpa [Real.sin_neg, Real.sin_pi_div_six] using Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu.1
    have hsin2_nonpos : Real.sin (2 * u) ≤ 0 := by
      have hneg := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ -(2 * u)) (by linarith [Real.pi_pos] : -(2 * u) ≤ Real.pi)
      rw [Real.sin_neg] at hneg; linarith
    have hr_le : s2StarRadius h u ^ 2 ≤ 1 := by
      rw [sq_s2StarRadius hh u, div_le_one (one_sub_mul_sin_two_pos hh u)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.1.le hsin2_nonpos, hh.2]
    have hprod_le : s2StarRadius h u ^ 2 * Real.cos (2 * u) ≤ 1 := by
      have hcos_le1 := Real.cos_le_one (2 * u)
      nlinarith [sq_nonneg (s2StarRadius h u)]
    have hsin_nonpos : Real.sin u ≤ 0 := by
      have hneg := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ -u) (by linarith [Real.pi_pos] : -u ≤ Real.pi)
      rw [Real.sin_neg] at hneg; linarith
    have hmul_ge : Real.sin u ≤ s2StarRadius h u ^ 2 * Real.cos (2 * u) * Real.sin u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hprod_le) (neg_nonneg.mpr hsin_nonpos)]
    linarith

/-! ### 4. Parametric Flow, First-Return Time, Poincaré Map, and Melnikov Function -/

private def augField (f g : MvPolynomial (Fin 2) ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  perturbedS2StarField f g z.2 z.1

private lemma isOpen_s2StarDomain :
    IsOpen (s2StarPuncturedAnnulus ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_s2StarPuncturedAnnulus.prod isOpen_univ

private def s2Flow (f g : MvPolynomial (Fin 2) ℝ) (t h ε : ℝ) : ℝ × ℝ :=
  ODE.parametricFlow (augField f g) isOpen_s2StarDomain t (Real.sqrt h, 0) ε

private lemma contDiffOn_augField (f g : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (augField f g) (s2StarPuncturedAnnulus ×ˢ Set.univ) :=
  ((contDiff_perturbedS2StarField f g).of_le le_top).contDiffOn

private lemma contDiffOn1_augField (f g : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ 1 (augField f g) (s2StarPuncturedAnnulus ×ˢ Set.univ) :=
  (contDiffOn_augField f g).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma s2Flow_zero_mem_and_eq (f g : MvPolynomial (Fin 2) ℝ) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    (∀ t : ℝ, (t, (Real.sqrt h, (0 : ℝ)), (0 : ℝ)) ∈
        ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain) ∧
      ∀ t : ℝ, s2Flow f g t h 0 = s2StarOrbit h t := by
  have hsol := ODE.parametricFlow_eq_of_hasDerivAt_univ (F := augField f g)
    (Ω := s2StarPuncturedAnnulus ×ˢ Set.univ) (hΩ := isOpen_s2StarDomain)
    (x := (Real.sqrt h, 0)) (p := (0 : ℝ)) (γ := s2StarOrbit h) (s2StarOrbit_zero h) fun s ↦ by
      refine ⟨⟨s2StarOrbit_mem_puncturedAnnulus hh s, mem_univ _⟩, ?_⟩
      simpa [augField, perturbedS2StarField_zero] using hasDerivAt_s2StarOrbit hh s
  exact ⟨hsol.1, fun t ↦ hsol.2 (contDiffOn1_augField f g) t⟩

private noncomputable def s2ReturnTime (f g : MvPolynomial (Fin 2) ℝ) (h ε : ℝ) : ℝ := by
  classical
  exact if hex : ∃ t ∈ Ioo (2 * Real.pi - Real.pi / 6) (2 * Real.pi + Real.pi / 6),
      (s2Flow f g t h ε).2 = 0
    then Classical.choose hex else 2 * Real.pi

private noncomputable def s2Poincare (f g : MvPolynomial (Fin 2) ℝ) (h ε : ℝ) : ℝ :=
  firstIntegralH (s2Flow f g (s2ReturnTime f g h ε) h ε)

private noncomputable def s2Melnikov (f g : MvPolynomial (Fin 2) ℝ) (h ε : ℝ) : ℝ :=
  s2ReturnTime f g h ε *
    ∫ s in (0 : ℝ)..1,
      fderiv ℝ firstIntegralH (s2Flow f g (s * s2ReturnTime f g h ε) h ε)
        (evalTwo f (s2Flow f g (s * s2ReturnTime f g h ε) h ε),
          evalTwo g (s2Flow f g (s * s2ReturnTime f g h ε) h ε))

private lemma exists_flow_tube (f g : MvPolynomial (Fin 2) ℝ) {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : b₁ < 1) :
    ∃ δ₀ > 0,
      (∀ t ∈ Icc (-1 : ℝ) (3 * Real.pi), ∀ h ∈ Icc a₁ b₁, ∀ ε ∈ Ioo (-δ₀) δ₀,
        (t, (Real.sqrt h, (0 : ℝ)), ε) ∈
          ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ s2Flow f g q.1.1 q.1.2 q.2)
        ((Ioo (-1 : ℝ) (3 * Real.pi) ×ˢ Ioo a₁ b₁) ×ˢ Ioo (-δ₀) δ₀) := by
  let ψ : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) × ℝ := fun q ↦ (q.1.1, (Real.sqrt q.1.2, 0), q.2)
  have hψ_cont : Continuous ψ := continuous_fst.fst.prodMk
    (((Real.continuous_sqrt.comp continuous_fst.snd).prodMk continuous_const).prodMk
      continuous_snd)
  have hS_open : IsOpen (ψ ⁻¹' ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain) :=
    (ODE.isOpen_parametricFlowDomain (contDiffOn1_augField f g)).preimage hψ_cont
  have hsub : (Icc (-1 : ℝ) (3 * Real.pi) ×ˢ Icc a₁ b₁) ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
      ψ ⁻¹' ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain := by
    rintro ⟨⟨t, h⟩, _⟩ ⟨⟨_, hh⟩, rfl⟩
    exact (s2Flow_zero_mem_and_eq f g ⟨lt_of_lt_of_le ha₁ hh.1, lt_of_le_of_lt hh.2 hb₁⟩).1 t
  obtain ⟨δ₀, hδ₀, htube⟩ := exists_delta_subset_of_isOpen (isCompact_Icc.prod isCompact_Icc)
    hS_open hsub
  refine ⟨δ₀, hδ₀, fun t ht h hh ε hε ↦ @htube ((t, h), ε) ⟨⟨ht, hh⟩, hε⟩, ?_⟩
  let U : Set ((ℝ × ℝ) × ℝ) := (Ioo (-1 : ℝ) (3 * Real.pi) ×ˢ Ioo a₁ b₁) ×ˢ Ioo (-δ₀) δ₀
  have hsqrt : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ Real.sqrt q.1.2) U :=
    (contDiffOn_fst.snd).sqrt fun q hq ↦ (lt_trans ha₁ hq.1.2.1).ne'
  have hψ_cd : ContDiffOn ℝ ∞ ψ U :=
    contDiffOn_fst.fst.prodMk ((hsqrt.prodMk contDiffOn_const).prodMk contDiffOn_snd)
  have hflow_cd : ContDiffOn ℝ ∞
      (fun z : ℝ × (ℝ × ℝ) × ℝ ↦
        ODE.parametricFlow (augField f g) isOpen_s2StarDomain z.1 z.2.1 z.2.2)
      (ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain) :=
    ODE.contDiffOn_parametricFlow (r := (⊤ : ℕ∞)) le_top (contDiffOn_augField f g)
  exact hflow_cd.comp hψ_cd fun q hq ↦ htube ⟨⟨Ioo_subset_Icc_self hq.1.1,
    Ioo_subset_Icc_self hq.1.2⟩, hq.2⟩

private lemma isInvertible_of_comp_inr_ne_zero {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
    (hL : (L ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 ≠ 0) :
    (L ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let M : ℝ →L[ℝ] ℝ := L ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  let Minv : ℝ →L[ℝ] ℝ := (M 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := Minv)
    (ContinuousLinearMap.ext_ring <| by
      change M ((M 1)⁻¹ • 1) = 1; rw [M.map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hL)
    (ContinuousLinearMap.ext_ring <| by change (M 1)⁻¹ * M 1 = 1; exact inv_mul_cancel₀ hL)

private lemma returnMap_local_setup (f g : MvPolynomial (Fin 2) ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ (a₂ b₂ δ₂ : ℝ),
      0 < a₂ ∧ a₂ < a ∧ b < b₂ ∧ b₂ < 1 ∧ 0 < δ₂ ∧
      ContDiffOn ℝ ∞ (Function.uncurry (s2ReturnTime f g)) (Ioo a₂ b₂ ×ˢ Ioo (-δ₂) δ₂) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (s2Poincare f g)) (Ioo a₂ b₂ ×ˢ Ioo (-δ₂) δ₂) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (s2Melnikov f g)) (Ioo a₂ b₂ ×ˢ Ioo (-δ₂) δ₂) ∧
      (∀ h ∈ Ioo a₂ b₂, s2Melnikov f g h 0 = -abelianIntegral f g h) ∧
      (∀ h ∈ Ioo a₂ b₂, ∀ ε ∈ Ioo (-δ₂) δ₂,
        s2Poincare f g h ε - h = ε * s2Melnikov f g h ε) ∧
      (∀ ε ∈ Ioo (-δ₂) δ₂, StrictMonoOn (fun h ↦ s2Poincare f g h ε) (Icc a b)) ∧
      (∀ h ∈ Icc a b, ∀ ε ∈ Ioo (-δ₂) δ₂,
        s2ReturnTime f g h ε ∈ Ioo (2 * Real.pi - Real.pi / 6) (2 * Real.pi + Real.pi / 6) ∧
        (2 * Real.pi + Real.pi / 6, (Real.sqrt h, (0 : ℝ)), ε) ∈
          ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain ∧
        s2Flow f g (s2ReturnTime f g h ε) h ε = (Real.sqrt (s2Poincare f g h ε), 0) ∧
        0 < (s2Flow f g (s2ReturnTime f g h ε) h ε).1 ∧
        (s2Flow f g (s2ReturnTime f g h ε) h ε).2 = 0 ∧
        ∀ t ∈ Ioo 0 (s2ReturnTime f g h ε),
          ¬ (0 < (s2Flow f g t h ε).1 ∧ (s2Flow f g t h ε).2 = 0)) := by
  let a₁ : ℝ := a / 2; let b₁ : ℝ := (1 + b) / 2
  let a₂ : ℝ := (a₁ + a) / 2; let b₂ : ℝ := (b + b₁) / 2; let η : ℝ := Real.pi / 6
  have hpi : 0 < Real.pi := Real.pi_pos; have hη : η = Real.pi / 6 := rfl
  have ha₁ : 0 < a₁ := half_pos ha; have hb₁ : b₁ < 1 := by dsimp [b₁]; linarith
  have ha₁a₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have ha₂a : a₂ < a := by dsimp [a₁, a₂]; linarith
  have hbb₂ : b < b₂ := by dsimp [b₁, b₂]; linarith
  have hb₂b₁ : b₂ < b₁ := by dsimp [b₁, b₂]; linarith
  obtain ⟨δ₀, hδ₀, hdom₀, hflow_cd⟩ := exists_flow_tube f g ha₁ hb₁
  let U_flow : Set (ℝ × ℝ) := Ioo (-1 : ℝ) (3 * Real.pi) ×ˢ Ioo a₁ b₁
  have hU_flow : IsOpen U_flow := isOpen_Ioo.prod isOpen_Ioo
  have hflow_cont := hflow_cd.continuousOn
  have hvel_cont : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ ↦ (perturbedS2StarField f g q.2 (s2Flow f g q.1.1 q.1.2 q.2)).2)
      (U_flow ×ˢ Ioo (-δ₀) δ₀) := continuous_snd.comp_continuousOn
    ((contDiff_perturbedS2StarField f g).continuous.comp_continuousOn
      (hflow_cont.prodMk continuousOn_snd))
  have hfst_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (s2Flow f g q.1.1 q.1.2 q.2).1)
      (U_flow ×ˢ Ioo (-δ₀) δ₀) := continuous_fst.comp_continuousOn hflow_cont
  have hsnd_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (s2Flow f g q.1.1 q.1.2 q.2).2)
      (U_flow ×ˢ Ioo (-δ₀) δ₀) := continuous_snd.comp_continuousOn hflow_cont
  have hU_sub : ∀ s t : ℝ, 0 ≤ s → t ≤ 2 * Real.pi + η → Icc s t ×ˢ Icc a₂ b₂ ⊆ U_flow :=
    fun s t hs ht ⟨u, h⟩ ⟨⟨hu1, hu2⟩, hh⟩ ↦ ⟨⟨by linarith, by linarith⟩,
      ⟨lt_of_lt_of_le ha₁a₂ hh.1, lt_of_le_of_lt hh.2 hb₂b₁⟩⟩
  have hIoo_h : ∀ {h : ℝ}, h ∈ Icc a₂ b₂ → h ∈ Ioo (0 : ℝ) 1 := fun hh ↦
    ⟨lt_trans ha₁ (lt_of_lt_of_le ha₁a₂ hh.1), lt_trans (lt_of_le_of_lt hh.2 hb₂b₁) hb₁⟩
  have hsub_h : Icc a₂ b₂ ⊆ Ioo a₁ b₁ := fun _ hx ↦
    ⟨lt_of_lt_of_le ha₁a₂ hx.1, lt_of_le_of_lt hx.2 hb₂b₁⟩
  obtain ⟨d₁, hd₁, hG₁⟩ := exists_delta_pos_of_compact (isCompact_Icc.prod isCompact_Icc)
    hU_flow (hU_sub 0 η le_rfl (by linarith)) hδ₀ hvel_cont fun ⟨t, h⟩ ⟨ht, hh⟩ ↦ by
      rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 t, perturbedS2StarField_zero]
      exact s2StarField_s2StarOrbit_snd_pos_of_abs_le (hIoo_h hh)
        (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨d₂, hd₂, hG₂⟩ := exists_delta_pos_of_compact (isCompact_Icc.prod isCompact_Icc)
    hU_flow (hU_sub η (5 * η) (by linarith) (by linarith)) hδ₀ hsnd_cont
    fun ⟨t, h⟩ ⟨ht, hh⟩ ↦ by
      rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 t]
      exact s2StarOrbit_snd_pos_sector_one (hIoo_h hh) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d₃, hd₃, hG₃⟩ := exists_delta_pos_of_compact (isCompact_Icc.prod isCompact_Icc)
    hU_flow (hU_sub (5 * η) (7 * η) (by linarith) (by linarith)) hδ₀ hfst_cont.neg
    fun ⟨t, h⟩ ⟨ht, hh⟩ ↦ by
      change 0 < -(s2Flow f g t h 0).1
      rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 t, neg_pos]
      exact s2StarOrbit_fst_neg_sector_two (hIoo_h hh) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d₄, hd₄, hG₄⟩ := exists_delta_pos_of_compact (isCompact_Icc.prod isCompact_Icc)
    hU_flow (hU_sub (7 * η) (11 * η) (by linarith) (by linarith)) hδ₀ hsnd_cont.neg
    fun ⟨t, h⟩ ⟨ht, hh⟩ ↦ by
      change 0 < -(s2Flow f g t h 0).2
      rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 t, neg_pos]
      exact s2StarOrbit_snd_neg_sector_three (hIoo_h hh) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2m_cont : ContinuousOn (fun q : ℝ × ℝ ↦ -(s2Flow f g (2 * Real.pi - η) q.1 q.2).2)
      (Ioo a₁ b₁ ×ˢ Ioo (-δ₀) δ₀) :=
    (hsnd_cont.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      fun ⟨_, _⟩ hm ↦ ⟨⟨⟨by linarith, by linarith⟩, hm.1⟩, hm.2⟩).neg
  have h2p_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (s2Flow f g (2 * Real.pi + η) q.1 q.2).2)
      (Ioo a₁ b₁ ×ˢ Ioo (-δ₀) δ₀) :=
    hsnd_cont.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      fun ⟨_, _⟩ hm ↦ ⟨⟨⟨by linarith, by linarith⟩, hm.1⟩, hm.2⟩
  obtain ⟨d₅₆, hd₅₆, hG₅₆⟩ := exists_delta_pos_of_compact isCompact_Icc isOpen_Ioo hsub_h hδ₀
    ((continuous_fst.min continuous_snd).comp_continuousOn (h2m_cont.prodMk h2p_cont))
    fun h hh ↦ lt_min
      (by change 0 < -(s2Flow f g (2 * Real.pi - η) h 0).2
          rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 _, neg_pos]
          exact s2StarOrbit_snd_neg_sector_three (hIoo_h hh) ⟨by linarith, by linarith⟩)
      (by change 0 < (s2Flow f g (2 * Real.pi + η) h 0).2
          rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 _,
            show s2StarOrbit h (2 * Real.pi + η) = s2StarOrbit h η from
              by simpa [add_comm] using s2StarOrbit_periodic h η]
          exact s2StarOrbit_snd_pos_sector_one (hIoo_h hh) ⟨le_rfl, by linarith⟩)
  obtain ⟨d₇₈, hd₇₈, hG₇₈⟩ := exists_delta_pos_of_compact (isCompact_Icc.prod isCompact_Icc)
    hU_flow (hU_sub (2 * Real.pi - η) (2 * Real.pi + η) (by linarith) le_rfl) hδ₀
    ((continuous_fst.min continuous_snd).comp_continuousOn (hvel_cont.prodMk hfst_cont))
    fun ⟨t, h⟩ ⟨⟨ht1, ht2⟩, hh⟩ ↦ by
      have heq0 := (s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 t
      have hper : s2StarOrbit h t = s2StarOrbit h (t - 2 * Real.pi) := by
        simpa [sub_add_cancel] using s2StarOrbit_periodic h (t - 2 * Real.pi)
      have habs : |t - 2 * Real.pi| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine lt_min ?_ ?_
      · change 0 < (perturbedS2StarField f g 0 (s2Flow f g t h 0)).2
        rw [heq0, perturbedS2StarField_zero, hper]
        exact s2StarField_s2StarOrbit_snd_pos_of_abs_le (hIoo_h hh) habs
      · change 0 < (s2Flow f g t h 0).1
        rw [heq0, hper]; exact s2StarOrbit_fst_pos_of_abs_le (hIoo_h hh) habs
  let δ₁ : ℝ := min (min d₁ d₂) (min (min d₃ d₄) (min d₅₆ d₇₈))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (lt_min hd₁.1 hd₂.1) (lt_min (lt_min hd₃.1 hd₄.1) (lt_min hd₅₆.1 hd₇₈.1))
  have hδ₁_lt : δ₁ < δ₀ :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) hd₁.2)
  have hsub_Ioo : ∀ {d : ℝ}, δ₁ ≤ d → Ioo (-δ₁) δ₁ ⊆ Ioo (-d) d :=
    fun hle ↦ Ioo_subset_Ioo (neg_le_neg hle) hle
  have hdom_all : ∀ {t h ε : ℝ}, t ∈ Icc (-1 : ℝ) (3 * Real.pi) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → (t, (Real.sqrt h, (0 : ℝ)), ε) ∈
        ODE.parametricFlowDomain (augField f g) isOpen_s2StarDomain :=
    fun ht hh hε ↦ hdom₀ _ ht _ (Ioo_subset_Icc_self (hsub_h hh)) _ (hsub_Ioo hδ₁_lt.le hε)
  have hflow_deriv : ∀ {t h ε : ℝ}, t ∈ Icc (-1 : ℝ) (3 * Real.pi) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → HasDerivAt (fun s ↦ s2Flow f g s h ε)
        (perturbedS2StarField f g ε (s2Flow f g t h ε)) t :=
    fun ht hh hε ↦ ODE.hasDerivAt_parametricFlow (contDiffOn1_augField f g) (hdom_all ht hh hε)
  have hflow_snd_deriv : ∀ {t h ε : ℝ}, t ∈ Icc (-1 : ℝ) (3 * Real.pi) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → HasDerivAt (fun s ↦ (s2Flow f g s h ε).2)
        (perturbedS2StarField f g ε (s2Flow f g t h ε)).2 t := fun {t h ε} ht hh hε ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hflow_deriv ht hh hε)
  have hflow_mem_ann : ∀ {t h ε : ℝ}, t ∈ Icc (-1 : ℝ) (3 * Real.pi) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → s2Flow f g t h ε ∈ s2StarPuncturedAnnulus :=
    fun ht hh hε ↦ (ODE.mem_domain_of_mem_parametricFlowDomain (hdom_all ht hh hε)).1
  have hvel0 : ∀ {t h ε : ℝ}, t ∈ Icc 0 η → h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      0 < (perturbedS2StarField f g ε (s2Flow f g t h ε)).2 := fun {t h ε} ht hh hε ↦
    hG₁ (t, h) ⟨ht, hh⟩ ε (hsub_Ioo (le_trans (min_le_left _ _) (min_le_left _ _)) hε)
  have hsnd1 : ∀ {t h ε : ℝ}, t ∈ Icc η (5 * η) → h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      0 < (s2Flow f g t h ε).2 := fun {t h ε} ht hh hε ↦
    hG₂ (t, h) ⟨ht, hh⟩ ε (hsub_Ioo (le_trans (min_le_left _ _) (min_le_right _ _)) hε)
  have hfst2 : ∀ {t h ε : ℝ}, t ∈ Icc (5 * η) (7 * η) → h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      (s2Flow f g t h ε).1 < 0 := fun {t h ε} ht hh hε ↦ neg_pos.mp <| hG₃ (t, h) ⟨ht, hh⟩ ε
    (hsub_Ioo (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) hε)
  have hsnd3 : ∀ {t h ε : ℝ}, t ∈ Icc (7 * η) (11 * η) → h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      (s2Flow f g t h ε).2 < 0 := fun {t h ε} ht hh hε ↦ neg_pos.mp <| hG₄ (t, h) ⟨ht, hh⟩ ε
    (hsub_Ioo (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) hε)
  have h2m_neg : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      (s2Flow f g (2 * Real.pi - η) h ε).2 < 0 := fun hh hε ↦ neg_pos.mp (lt_min_iff.mp <|
    hG₅₆ _ hh _ (hsub_Ioo (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))) hε)).1
  have h2p_pos : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      0 < (s2Flow f g (2 * Real.pi + η) h ε).2 := fun hh hε ↦ (lt_min_iff.mp <|
    hG₅₆ _ hh _ (hsub_Ioo (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))) hε)).2
  have hvel_ret : ∀ {t h ε : ℝ}, t ∈ Icc (2 * Real.pi - η) (2 * Real.pi + η) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → 0 < (perturbedS2StarField f g ε (s2Flow f g t h ε)).2 :=
    fun {t h ε} ht hh hε ↦ (lt_min_iff.mp <| hG₇₈ (t, h) ⟨ht, hh⟩ ε (hsub_Ioo
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hε)).1
  have hfst_ret : ∀ {t h ε : ℝ}, t ∈ Icc (2 * Real.pi - η) (2 * Real.pi + η) → h ∈ Icc a₂ b₂ →
      ε ∈ Ioo (-δ₁) δ₁ → 0 < (s2Flow f g t h ε).1 := fun {t h ε} ht hh hε ↦ (lt_min_iff.mp <|
    hG₇₈ (t, h) ⟨ht, hh⟩ ε (hsub_Ioo
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hε)).2
  have hcont_ret : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      ContinuousOn (fun r ↦ (s2Flow f g r h ε).2) (Icc (2 * Real.pi - η) (2 * Real.pi + η)) :=
    fun hh hε s hs ↦ (hflow_snd_deriv ⟨by linarith [hs.1],
      by linarith [hs.2]⟩ hh hε).continuousAt.continuousWithinAt
  have hmono_ret : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      StrictMonoOn (fun r ↦ (s2Flow f g r h ε).2) (Icc (2 * Real.pi - η) (2 * Real.pi + η)) :=
    fun hh hε ↦ strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont_ret hh hε) fun s hs ↦ by
      have hs' := interior_subset hs
      rw [(hflow_snd_deriv ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hh hε).deriv]
      exact hvel_ret hs' hh hε
  have hτ_spec : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      s2ReturnTime f g h ε ∈ Ioo (2 * Real.pi - η) (2 * Real.pi + η) ∧
      (s2Flow f g (s2ReturnTime f g h ε) h ε).2 = 0 := fun {h ε} hh hε ↦ by
    have hex_Ioo : ∃ r ∈ Ioo (2 * Real.pi - η) (2 * Real.pi + η), (s2Flow f g r h ε).2 = 0 := by
      obtain ⟨r, hr, hr_eq⟩ := intermediate_value_Icc (by linarith) (hcont_ret hh hε)
        ⟨(h2m_neg hh hε).le, (h2p_pos hh hε).le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h1 ↦ by subst h1; linarith [h2m_neg hh hε],
        lt_of_le_of_ne hr.2 fun h2 ↦ by subst h2; linarith [h2p_pos hh hε]⟩, hr_eq⟩
    rw [s2ReturnTime, dite_eq_left hex_Ioo]; exact Classical.choose_spec hex_Ioo
  have hτ_unique : ∀ {h ε t : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      t ∈ Icc (2 * Real.pi - η) (2 * Real.pi + η) → (s2Flow f g t h ε).2 = 0 →
      t = s2ReturnTime f g h ε := fun hh hε ht hzero ↦
    (hmono_ret hh hε).injOn ht (Ioo_subset_Icc_self (hτ_spec hh hε).1)
      (hzero.trans (hτ_spec hh hε).2.symm)
  have hτ_props : ∀ {h ε : ℝ}, h ∈ Icc a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      s2ReturnTime f g h ε ∈ Ioo (2 * Real.pi - η) (2 * Real.pi + η) ∧
      (s2Flow f g (s2ReturnTime f g h ε) h ε).2 = 0 ∧
      0 < (s2Flow f g (s2ReturnTime f g h ε) h ε).1 ∧
      s2Flow f g (s2ReturnTime f g h ε) h ε = (Real.sqrt (s2Poincare f g h ε), 0) ∧
      ∀ t ∈ Ioo 0 (s2ReturnTime f g h ε),
        ¬ (0 < (s2Flow f g t h ε).1 ∧ (s2Flow f g t h ε).2 = 0) := fun {h ε} hh hε ↦ by
    obtain ⟨hτ_mem, hτ_eq⟩ := hτ_spec hh hε
    have hfst_pos := hfst_ret (Ioo_subset_Icc_self hτ_mem) hh hε
    have hflow_pt : s2Flow f g (s2ReturnTime f g h ε) h ε = (Real.sqrt (s2Poincare f g h ε), 0) :=
      Prod.ext (by
        rw [s2Poincare, firstIntegralH_apply, hτ_eq]; simp [Real.sqrt_sq hfst_pos.le]) hτ_eq
    refine ⟨hτ_mem, hτ_eq, hfst_pos, hflow_pt, fun t ht ⟨ht1, ht2⟩ ↦ ?_⟩
    rcases le_total t η with ht_η | ht_η
    · have hmono0 : StrictMonoOn (fun r ↦ (s2Flow f g r h ε).2) (Icc 0 η) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 η)
          (fun s hs ↦ (hflow_snd_deriv ⟨by linarith [hs.1], by linarith [hs.2]⟩
            hh hε).continuousAt.continuousWithinAt)
          fun s hs ↦ by
            have hs' := interior_subset hs
            rw [(hflow_snd_deriv ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hh hε).deriv]
            exact hvel0 hs' hh hε
      have h0 : (s2Flow f g 0 h ε).2 = 0 := by rw [s2Flow, ODE.parametricFlow_zero]
      linarith [hmono0 ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht_η⟩ ht.1]
    · rcases le_total t (5 * η) with ht_5 | ht_5
      · linarith [hsnd1 ⟨ht_η, ht_5⟩ hh hε]
      · rcases le_total t (7 * η) with ht_7 | ht_7
        · linarith [hfst2 ⟨ht_5, ht_7⟩ hh hε]
        · rcases le_total t (11 * η) with ht_11 | ht_11
          · linarith [hsnd3 ⟨ht_7, ht_11⟩ hh hε]
          · linarith [(hmono_ret hh hε) ⟨by linarith, by linarith [ht.2.le, hτ_mem.2]⟩
              (Ioo_subset_Icc_self hτ_mem) ht.2]
  let U₂ : Set (ℝ × ℝ) := Ioo a₂ b₂ ×ˢ Ioo (-δ₁) δ₁
  have hU₂_open : IsOpen U₂ := isOpen_Ioo.prod isOpen_Ioo
  have hτ_cd : ContDiffOn ℝ ∞ (Function.uncurry (s2ReturnTime f g)) U₂ := fun u₀ hu₀ ↦ by
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨hτ_mem₀, hτ_eq₀, _, _, _⟩ := hτ_props (Ioo_subset_Icc_self hu₀.1) hu₀.2
    let t₀ := s2ReturnTime f g u₀.1 u₀.2
    let W : Set ((ℝ × ℝ) × ℝ) := U₂ ×ˢ Ioo (2 * Real.pi - η) (2 * Real.pi + η)
    have hW_open : IsOpen W := hU₂_open.prod isOpen_Ioo
    let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ (s2Flow f g q.2 q.1.1 q.1.2).2
    have hG_cd : ContDiffOn ℝ ∞ G W :=
      hflow_cd.snd.comp ((contDiffOn_snd.prodMk contDiffOn_fst.fst).prodMk contDiffOn_fst.snd)
        fun ⟨⟨h, ε⟩, t⟩ ⟨⟨hh, hε⟩, ht⟩ ↦ ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          ⟨lt_trans ha₁a₂ hh.1, lt_trans hh.2 hb₂b₁⟩⟩, hsub_Ioo hδ₁_lt.le hε⟩
    have hG_at := hG_cd.contDiffAt (x := (u₀, t₀)) (hW_open.mem_nhds ⟨hu₀, hτ_mem₀⟩)
    have hG_deriv := hflow_snd_deriv (t := t₀) ⟨by linarith [hτ_mem₀.1],
      by linarith [hτ_mem₀.2]⟩ (Ioo_subset_Icc_self hu₀.1) hu₀.2
    have hinr : HasDerivAt (fun t ↦ G (u₀, t))
        ((fderiv ℝ G (u₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1) t₀ := by
      simpa [Function.comp_def] using
        (hG_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
          ((hasDerivAt_const t₀ u₀).prodMk (hasDerivAt_id t₀))
    have hi : (fderiv ℝ G (u₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
      refine isInvertible_of_comp_inr_ne_zero ?_; rw [hinr.unique hG_deriv]
      exact (hvel_ret (Ioo_subset_Icc_self hτ_mem₀) (Ioo_subset_Icc_self hu₀.1) hu₀.2).ne'
    obtain ⟨V, hV_open, hu₀V, hψ_cd⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
      hG_cd hW_open ⟨hu₀, hτ_mem₀⟩ (by simp) hi
    let ψ := hG_at.implicitFunction (by simp) hi
    have hψ_at := hψ_cd.contDiffAt (hV_open.mem_nhds hu₀V)
    have hψ_mem : ψ u₀ ∈ Ioo (2 * Real.pi - η) (2 * Real.pi + η) := by
      rw [show ψ u₀ = t₀ from ContDiffAt.implicitFunction_apply_self hG_at (by simp) hi]
      exact hτ_mem₀
    have hev : ψ =ᶠ[𝓝 u₀] Function.uncurry (s2ReturnTime f g) := by
      filter_upwards [hU₂_open.mem_nhds hu₀,
        hψ_at.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hψ_mem),
        ContDiffAt.eventually_apply_implicitFunction hG_at (by simp) hi] with u hu hψu hGu
      exact hτ_unique (Ioo_subset_Icc_self hu.1) hu.2 (Ioo_subset_Icc_self hψu)
        (by simpa [G, t₀] using hGu.trans hτ_eq₀)
    exact hψ_at.congr_of_eventuallyEq hev.symm
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry (s2Poincare f g)) U₂ :=
    (contDiffOn_firstIntegralH.of_le le_top).comp
      (hflow_cd.comp ((hτ_cd.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
        fun ⟨h, ε⟩ ⟨hh, hε⟩ ↦ by
          let hτm := (hτ_props (Ioo_subset_Icc_self hh) hε).1
          dsimp only [Function.uncurry]
          exact ⟨⟨⟨by linarith [hτm.1], by linarith [hτm.2]⟩,
            ⟨lt_trans ha₁a₂ hh.1, lt_trans hh.2 hb₂b₁⟩⟩, hsub_Ioo hδ₁_lt.le hε⟩)
      fun ⟨h, ε⟩ ⟨hh, hε⟩ ↦
        let hτm := (hτ_props (Ioo_subset_Icc_self hh) hε).1
        hflow_mem_ann ⟨by linarith [hτm.1], by linarith [hτm.2]⟩ (Ioo_subset_Icc_self hh) hε
  have hτ_zero : ∀ h ∈ Icc a₂ b₂, s2ReturnTime f g h 0 = 2 * Real.pi := fun h hh ↦ Eq.symm <|
    hτ_unique hh ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩ ⟨by linarith, by linarith⟩
      (by rw [(s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 (2 * Real.pi),
          show s2StarOrbit h (2 * Real.pi) = s2StarOrbit h 0 from
            by simpa using s2StarOrbit_periodic h 0, s2StarOrbit_zero])
  have hP_zero : ∀ h ∈ Icc a₂ b₂, s2Poincare f g h 0 = h := fun h hh ↦ by
    rw [s2Poincare, hτ_zero h hh, (s2Flow_zero_mem_and_eq f g (hIoo_h hh)).2 (2 * Real.pi),
      show s2StarOrbit h (2 * Real.pi) = s2StarOrbit h 0 from
        by simpa using s2StarOrbit_periodic h 0, firstIntegralH_s2StarOrbit (hIoo_h hh) 0]
  have hP_deriv_cont : ContinuousOn
      (fun u : ℝ × ℝ ↦ deriv (fun k ↦ s2Poincare f g k u.2) u.1) U₂ := by
    simpa only [iteratedDeriv_one] using continuousOn_iteratedDeriv_slice isOpen_Ioo isOpen_Ioo
      hP_cd (WithTop.coe_le_coe.mpr le_top : ((1 : ℕ) : ℕ∞ω) ≤ ∞)
  have hIcc_ab_sub : Icc a b ⊆ Ioo a₂ b₂ := fun _ hx ↦
    ⟨lt_of_lt_of_le ha₂a hx.1, lt_of_le_of_lt hx.2 hbb₂⟩
  obtain ⟨δ₂, hd₂_mem, hP_deriv_pos⟩ := exists_delta_pos_of_compact isCompact_Icc isOpen_Ioo
    hIcc_ab_sub hδ₁_pos hP_deriv_cont fun h hh ↦ by
      have hev : (fun k ↦ s2Poincare f g k 0) =ᶠ[𝓝 h] id := by
        filter_upwards [isOpen_Ioo.mem_nhds (hIcc_ab_sub hh)] with k hk
        exact hP_zero k (Ioo_subset_Icc_self hk)
      simp [hev.deriv_eq]
  have hsub_δ₂ : Ioo (-δ₂) δ₂ ⊆ Ioo (-δ₁) δ₁ :=
    Ioo_subset_Ioo (neg_le_neg hd₂_mem.2.le) hd₂_mem.2.le
  have hP_mono : ∀ ε ∈ Ioo (-δ₂) δ₂, StrictMonoOn (fun h ↦ s2Poincare f g h ε) (Icc a b) :=
    fun ε hε ↦ strictMonoOn_of_deriv_pos (convex_Icc a b)
      (hP_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun h hh ↦ ⟨hIcc_ab_sub hh, hsub_δ₂ hε⟩)
      fun h hh ↦ hP_deriv_pos h (interior_subset hh) ε hε
  let melInt : (ℝ × ℝ) → ℝ → ℝ := fun u s ↦
    integratingFactorMu (s2Flow f g (s * s2ReturnTime f g u.1 u.2) u.1 u.2) *
      ((s2StarField (s2Flow f g (s * s2ReturnTime f g u.1 u.2) u.1 u.2)).2 *
          evalTwo f (s2Flow f g (s * s2ReturnTime f g u.1 u.2) u.1 u.2) -
        (s2StarField (s2Flow f g (s * s2ReturnTime f g u.1 u.2) u.1 u.2)).1 *
          evalTwo g (s2Flow f g (s * s2ReturnTime f g u.1 u.2) u.1 u.2))
  have hmel_mem_ann : ∀ {h ε s : ℝ}, h ∈ Ioo a₂ b₂ → ε ∈ Ioo (-δ₁) δ₁ →
      s ∈ Icc (0 : ℝ) 1 → s2Flow f g (s * s2ReturnTime f g h ε) h ε ∈ s2StarPuncturedAnnulus :=
    fun {h ε s} hh hε hs ↦ by
      obtain ⟨hτm, _, _, _, _⟩ := hτ_props (Ioo_subset_Icc_self hh) hε
      have hτ_pos : 0 < s2ReturnTime f g h ε := by linarith [hτm.1]
      have hsτ := mul_le_of_le_one_left hτ_pos.le hs.2
      exact hflow_mem_ann ⟨by linarith [mul_nonneg hs.1 hτ_pos.le], by linarith [hsτ, hτm.2]⟩
        (Ioo_subset_Icc_self hh) hε
  have hmel_flow_cd : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × ℝ ↦ s2Flow f g (q.2 * s2ReturnTime f g q.1.1 q.1.2) q.1.1 q.1.2)
      (U₂ ×ˢ Icc (0 : ℝ) 1) := by
    refine hflow_cd.comp (((contDiffOn_snd.mul (hτ_cd.comp contDiffOn_fst
      fun (q : (ℝ × ℝ) × ℝ) (hq : q ∈ U₂ ×ˢ Icc (0 : ℝ) 1) ↦ hq.1)).prodMk
        contDiffOn_fst.fst).prodMk contDiffOn_fst.snd) ?_
    rintro ⟨⟨h, ε⟩, s⟩ ⟨⟨hh, hε⟩, hs⟩
    obtain ⟨hτm, _, _, _, _⟩ := hτ_props (Ioo_subset_Icc_self hh) hε
    have hτ_pos : 0 < s2ReturnTime f g h ε := by linarith [hτm.1]
    have hsτ := mul_le_of_le_one_left hτ_pos.le hs.2
    dsimp only [Function.uncurry, Function.comp_apply]
    exact ⟨⟨⟨by linarith [mul_nonneg hs.1 hτ_pos.le], by linarith [hsτ, hτm.2]⟩,
      ⟨lt_trans ha₁a₂ hh.1, lt_trans hh.2 hb₂b₁⟩⟩, hsub_Ioo hδ₁_lt.le hε⟩
  have hmelInt_cd : ContDiffOn ℝ ∞ melInt.uncurry (U₂ ×ˢ Icc (0 : ℝ) 1) := by
    have hmu := (contDiffOn_integratingFactorMu.of_le le_top).comp hmel_flow_cd
      fun ⟨⟨h, ε⟩, s⟩ ⟨⟨hh, hε⟩, hs⟩ ↦ hmel_mem_ann hh hε hs
    have hsf := (contDiff_s2StarField.of_le le_top).comp_contDiffOn hmel_flow_cd
    exact hmu.mul ((hsf.snd.mul (((contDiff_evalTwo f).of_le le_top).comp_contDiffOn
      hmel_flow_cd)).sub (hsf.fst.mul (((contDiff_evalTwo g).of_le le_top).comp_contDiffOn
        hmel_flow_cd)))
  have hmel_int_cd : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, melInt u s) U₂ :=
    ContDiffOn.parametric_integral hU₂_open isCompact_Icc (n := (⊤ : ℕ∞))
      Ioc_subset_Icc_self hmelInt_cd (by simp)
  have hΨ_cd : ContDiffOn ℝ ∞ (Function.uncurry (s2Melnikov f g)) U₂ := by
    refine (hτ_cd.mul hmel_int_cd).congr fun ⟨h, ε⟩ ⟨hh, hε⟩ ↦ ?_
    dsimp only [Function.uncurry]; rw [s2Melnikov]; congr 1
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [melInt]
      rw [fderiv_firstIntegralH_apply (hmel_mem_ann hh hε (Ioc_subset_Icc_self hs))]
  have hftc : ∀ h ∈ Ioo a₂ b₂, ∀ ε ∈ Ioo (-δ₁) δ₁,
      s2Poincare f g h ε - h = ε * s2Melnikov f g h ε := fun h hh ε hε ↦ by
    let T : ℝ := s2ReturnTime f g h ε
    obtain ⟨hτm, _, _, _, _⟩ := hτ_props (Ioo_subset_Icc_self hh) hε
    let α : ℝ → ℝ := fun s ↦ firstIntegralH (s2Flow f g (s * T) h ε)
    have hα_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt α
        (ε * (T * fderiv ℝ firstIntegralH (s2Flow f g (s * T) h ε)
          (evalTwo f (s2Flow f g (s * T) h ε), evalTwo g (s2Flow f g (s * T) h ε)))) s := by
      intro s hs; rw [uIcc_of_le zero_le_one] at hs
      have hT_pos : 0 < T := by dsimp [T]; linarith [hτm.1]
      have hsT := mul_le_of_le_one_left hT_pos.le hs.2
      have hst : s * T ∈ Icc (-1 : ℝ) (3 * Real.pi) :=
        ⟨by linarith [mul_nonneg hs.1 hT_pos.le], by dsimp [T] at hτm ⊢; linarith [hsT, hτm.2]⟩
      have hp_ann := hmel_mem_ann hh hε hs
      have hflow_s : HasDerivAt (fun r : ℝ ↦ s2Flow f g (r * T) h ε)
          (T • perturbedS2StarField f g ε (s2Flow f g (s * T) h ε)) s := by
        simpa only [Function.comp_def] using (hflow_deriv hst (Ioo_subset_Icc_self hh) hε).scomp s
          (((hasDerivAt_id' s).mul_const T).congr_deriv (one_mul T))
      refine ((hasFDerivAt_firstIntegralH hp_ann).comp_hasDerivAt s hflow_s).congr_deriv ?_
      rw [← (hasFDerivAt_firstIntegralH hp_ann).fderiv]
      let p := s2Flow f g (s * T) h ε
      have hsplit :
          perturbedS2StarField f g ε p = s2StarField p + ε • (evalTwo f p, evalTwo g p) := by
        ext <;> simp [perturbedS2StarField_apply, smul_eq_mul]
      rw [hsplit, map_smul, map_add, map_smul, fderiv_firstIntegralH_s2StarField hp_ann,
        zero_add, smul_eq_mul, smul_eq_mul]; ring
    have hint_cont : ContinuousOn (fun s ↦
        ε * (T * fderiv ℝ firstIntegralH (s2Flow f g (s * T) h ε)
          (evalTwo f (s2Flow f g (s * T) h ε), evalTwo g (s2Flow f g (s * T) h ε))))
        (Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul (continuousOn_const.mul
        (hmelInt_cd.continuousOn.comp ((continuousOn_const (c := (h, ε))).prodMk continuousOn_id)
          fun s hs ↦ ⟨⟨hh, hε⟩, hs⟩))).congr fun s hs ↦ by
        change ε * (T * fderiv ℝ firstIntegralH _ _) = ε * (T * melInt (h, ε) s)
        rw [fderiv_firstIntegralH_apply (hmel_mem_ann hh hε hs)]
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hα_deriv
      (hint_cont.intervalIntegrable_of_Icc zero_le_one)
    have hα0 : α 0 = h := by
      dsimp only [α]; rw [zero_mul, s2Flow, ODE.parametricFlow_zero, firstIntegralH_apply]
      simp [Real.sq_sqrt (lt_trans ha₁ (lt_trans ha₁a₂ hh.1)).le]
    rw [show α 1 = s2Poincare f g h ε by dsimp [α]; rw [one_mul, s2Poincare], hα0] at hsub
    rw [← hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      s2Melnikov]
  have hΨ_zero : ∀ h ∈ Ioo a₂ b₂, s2Melnikov f g h 0 = -abelianIntegral f g h := fun h hh ↦ by
    have hh_Ioo := hIoo_h (Ioo_subset_Icc_self hh)
    rw [s2Melnikov, hτ_zero h (Ioo_subset_Icc_self hh), abelianIntegral_def]
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
        fderiv ℝ firstIntegralH (s2Flow f g (s * (2 * Real.pi)) h 0)
            (evalTwo f (s2Flow f g (s * (2 * Real.pi)) h 0),
              evalTwo g (s2Flow f g (s * (2 * Real.pi)) h 0)) =
          -(integratingFactorMu (s2StarOrbit h (s * (2 * Real.pi))) *
            (evalTwo g (s2StarOrbit h (s * (2 * Real.pi))) *
                deriv (fun φ ↦ (s2StarOrbit h φ).1) (s * (2 * Real.pi)) -
              evalTwo f (s2StarOrbit h (s * (2 * Real.pi))) *
                deriv (fun φ ↦ (s2StarOrbit h φ).2) (s * (2 * Real.pi)))) := fun s _ ↦ by
      rw [(s2Flow_zero_mem_and_eq f g hh_Ioo).2 (s * (2 * Real.pi))]
      exact fderiv_firstIntegralH_s2StarOrbit hh_Ioo (s * (2 * Real.pi))
    have hmul_int := intervalIntegral.smul_integral_comp_mul_right
      (fun θ ↦ integratingFactorMu (s2StarOrbit h θ) *
        (evalTwo g (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).1) θ -
          evalTwo f (s2StarOrbit h θ) * deriv (fun φ ↦ (s2StarOrbit h φ).2) θ))
      (2 * Real.pi) (a := 0) (b := 1)
    rw [zero_mul, one_mul] at hmul_int
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, mul_neg,
      ← smul_eq_mul, hmul_int]
  refine ⟨a₂, b₂, δ₂, lt_trans ha₁ ha₁a₂, ha₂a, hbb₂, lt_trans hb₂b₁ hb₁, hd₂_mem.1,
    hτ_cd.mono (prod_mono Subset.rfl hsub_δ₂), hP_cd.mono (prod_mono Subset.rfl hsub_δ₂),
    hΨ_cd.mono (prod_mono Subset.rfl hsub_δ₂), hΨ_zero,
    fun h hh ε hε ↦ hftc h hh ε (hsub_δ₂ hε), hP_mono, fun h hh ε hε ↦ ?_⟩
  have hh₂ : h ∈ Icc a₂ b₂ := ⟨le_trans ha₂a.le hh.1, le_trans hh.2 hbb₂.le⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hτ_props hh₂ (hsub_δ₂ hε)
  exact ⟨h1, hdom_all ⟨by linarith, by linarith⟩ hh₂ (hsub_δ₂ hε), h4, h3, h2, h5⟩

/-! ### 5. Periodic-Orbit-to-Zero-Set Reduction -/

private lemma exists_angular_vel_lower_bound (f g : MvPolynomial (Fin 2) ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ δ_ang > 0, ∀ ε ∈ Ioo (-δ_ang) δ_ang, ∀ p ∈ levelBand a b,
      1 / 2 ≤ (-p.2 * (perturbedS2StarField f g ε p).1 +
        p.1 * (perturbedS2StarField f g ε p).2) / (p.1 ^ 2 + p.2 ^ 2) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ |-p.2 * evalTwo f p + p.1 * evalTwo g p|
  have hψ_cont : Continuous ψ := continuous_abs.comp
    ((continuous_snd.neg.mul (contDiff_evalTwo f).continuous).add
      (continuous_fst.mul (contDiff_evalTwo g).continuous))
  obtain ⟨M₀, hM₀⟩ := ((isCompact_levelBand ha hb).image hψ_cont).bddAbove
  let c₀ : ℝ := a / (1 + a); let M : ℝ := max M₀ 1
  have hc₀ : 0 < c₀ := div_pos ha (by linarith)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  refine ⟨c₀ / (2 * M), div_pos hc₀ (by positivity), fun ε hε p hp ↦ ?_⟩
  have hnorm_pos : 0 < p.1 ^ 2 + p.2 ^ 2 :=
    lt_of_lt_of_le hc₀ (levelBand_bounds ha hb hp).1
  have hpert_bd : |ε * (-p.2 * evalTwo f p + p.1 * evalTwo g p)| ≤ c₀ / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul (abs_lt.mpr hε).le (le_trans (hM₀ ⟨p, hp, rfl⟩) (le_max_left M₀ 1))
      (abs_nonneg _) (div_pos hc₀ (by positivity)).le
    rwa [show c₀ / (2 * M) * M = c₀ / 2 from by field_simp [hM.ne']] at h1
  have hsplit : -p.2 * (perturbedS2StarField f g ε p).1 +
      p.1 * (perturbedS2StarField f g ε p).2 =
      (p.1 ^ 2 + p.2 ^ 2) + ε * (-p.2 * evalTwo f p + p.1 * evalTwo g p) := by
    rw [perturbedS2StarField_apply, s2StarField_apply]; ring
  rw [le_div_iff₀ hnorm_pos, hsplit]
  linarith [(abs_le.mp hpert_bd).1, (levelBand_bounds ha hb hp).1]

private lemma exists_polar_lift_of_integral_curve {X : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {q : ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ} (ha : 0 < a) (hb : b < 1) (hX_cont : Continuous X)
    (hγ : Dynamics.IsPlanarIntegralCurveIn X Set.univ q γ) (hband : ∀ t, γ t ∈ levelBand a b)
    (hang : ∀ p ∈ levelBand a b,
      1 / 2 ≤ (-p.2 * (X p).1 + p.1 * (X p).2) / (p.1 ^ 2 + p.2 ^ 2)) :
    ∃ (r Θ angVel : ℝ → ℝ),
      (∀ t, 0 < r t) ∧ (∀ t, HasDerivAt Θ (angVel t) t) ∧ (∀ t, 1 / 2 ≤ angVel t) ∧
        ∀ t, γ t = Dynamics.polarCoord (r t) (Θ t) := by
  let r : ℝ → ℝ := fun t ↦ Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)
  have hnorm_pos : ∀ t, 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 := fun t ↦
    lt_of_lt_of_le (div_pos ha (by linarith)) (levelBand_bounds ha hb (hband t)).1
  have hr_pos : ∀ t, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (hnorm_pos t)
  have hr_sq : ∀ t, r t ^ 2 = (γ t).1 ^ 2 + (γ t).2 ^ 2 := fun t ↦ Real.sq_sqrt (hnorm_pos t).le
  let angVel : ℝ → ℝ := fun s ↦
    (-(γ s).2 * (X (γ s)).1 + (γ s).1 * (X (γ s)).2) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
  have hγ_cont := hγ.continuous
  have hangVel_cont : Continuous angVel :=
    (((hγ_cont.snd.neg.mul (hX_cont.comp hγ_cont).fst).add
      (hγ_cont.fst.mul (hX_cont.comp hγ_cont).snd))).div
      ((hγ_cont.fst.pow 2).add (hγ_cont.snd.pow 2)) fun s ↦ (hnorm_pos s).ne'
  let z₀ : ℂ := ⟨(γ 0).1, (γ 0).2⟩
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_pos 0; simp [z₀, Complex.ext_iff] at h0; simp [h0] at h1
  have hz₀_norm : ‖z₀‖ = r 0 := by simp [z₀, r, Complex.norm_def, Complex.normSq_apply, sq]
  let θ₀ : ℝ := Complex.arg z₀
  have hcos₀ : (γ 0).1 / r 0 = Real.cos θ₀ := by
    simpa [z₀, hz₀_norm] using (Complex.cos_arg hz₀_ne).symm
  have hsin₀ : (γ 0).2 / r 0 = Real.sin θ₀ := by
    simpa [z₀, hz₀_norm] using (Complex.sin_arg z₀).symm
  let Θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, angVel s
  have hΘ_deriv : ∀ t, HasDerivAt Θ (angVel t) t := fun t ↦
    ((hasDerivAt_const t θ₀).add (intervalIntegral.integral_hasDerivAt_right
      (hangVel_cont.intervalIntegrable 0 t) (hangVel_cont.stronglyMeasurableAtFilter _ _)
      hangVel_cont.continuousAt)).congr_deriv (by ring)
  have hd1 : ∀ t, HasDerivAt (fun x ↦ (γ x).1) (X (γ t)).1 t := fun t ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t)
  have hd2 : ∀ t, HasDerivAt (fun x ↦ (γ x).2) (X (γ t)).2 t := fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ.2.2 t)
  let c : ℝ → ℝ := fun t ↦ (γ t).1 / r t; let s : ℝ → ℝ := fun t ↦ (γ t).2 / r t
  have hr_deriv : ∀ t, HasDerivAt r
      (((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) / r t) t := fun t ↦
    (((hd1 t).pow 2 |>.add ((hd2 t).pow 2)).sqrt (hnorm_pos t).ne').congr_deriv
      (by dsimp [r]; ring)
  have hc_deriv : ∀ t, HasDerivAt c (-s t * angVel t) t := fun t ↦
    ((hd1 t).div (hr_deriv t) (hr_pos t).ne').congr_deriv <| by
      dsimp only [c, s, angVel]; field_simp [(hr_pos t).ne', (hnorm_pos t).ne']
      rw [hr_sq t]; ring
  have hs_deriv : ∀ t, HasDerivAt s (c t * angVel t) t := fun t ↦
    ((hd2 t).div (hr_deriv t) (hr_pos t).ne').congr_deriv <| by
      dsimp only [c, s, angVel]; field_simp [(hr_pos t).ne', (hnorm_pos t).ne']
      rw [hr_sq t]; ring
  let E : ℝ → ℝ := fun t ↦ (c t - Real.cos (Θ t)) ^ 2 + (s t - Real.sin (Θ t)) ^ 2
  have hE_deriv : ∀ t, HasDerivAt E 0 t := fun t ↦
    (((hc_deriv t).sub ((Real.hasDerivAt_cos (Θ t)).comp t (hΘ_deriv t))).pow 2 |>.add
      (((hs_deriv t).sub ((Real.hasDerivAt_sin (Θ t)).comp t (hΘ_deriv t))).pow 2)).congr_deriv
      (by dsimp [Pi.sub_apply, Function.comp_apply]; ring)
  have hE_zero : ∀ t, E t = 0 := fun t ↦
    (is_const_of_deriv_eq_zero (fun x ↦ (hE_deriv x).differentiableAt)
      (fun x ↦ (hE_deriv x).deriv) t 0).trans (by simp [E, c, s, Θ, hcos₀, hsin₀])
  refine ⟨r, Θ, angVel, hr_pos, hΘ_deriv, fun t ↦ hang (γ t) (hband t), fun t ↦ ?_⟩
  have hEt := hE_zero t
  have hc_eq : c t = Real.cos (Θ t) := by nlinarith [sq_nonneg (s t - Real.sin (Θ t))]
  have hs_eq : s t = Real.sin (Θ t) := by nlinarith [sq_nonneg (c t - Real.cos (Θ t))]
  rw [Dynamics.polarCoord_def]
  exact Prod.ext (by rw [← hc_eq]; dsimp [c]; field_simp [(hr_pos t).ne'])
    (by rw [← hs_eq]; dsimp [s]; field_simp [(hr_pos t).ne'])

private lemma eq_int_mul_two_pi_of_polarCoord {r θ : ℝ} (hr : 0 < r)
    (h1 : 0 < (Dynamics.polarCoord r θ).1) (h2 : (Dynamics.polarCoord r θ).2 = 0) :
    ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  rw [Dynamics.polarCoord_def] at h1 h2; dsimp only at h1 h2
  have hcos : 0 < Real.cos θ := pos_of_mul_pos_right h1 hr.le
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hr.ne')
  have hkeven : Even k := by
    by_contra hodd; rw [Int.not_even_iff_odd] at hodd; obtain ⟨j, hj⟩ := hodd
    have hcos_neg : Real.cos θ = -1 := by
      rw [← hk, hj]; push_cast
      rw [show (2 * (j : ℝ) + 1) * Real.pi = (j : ℝ) * (2 * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_int_mul_two_pi]
    linarith
  obtain ⟨m, rfl⟩ := hkeven
  exact ⟨m, by rw [← hk]; push_cast; ring⟩

/-- Reduction of periodic orbits in `levelBand a b` to zeros of a smooth perturbation
`Ψ(·, ε)` of `-abelianIntegral f g`. -/
theorem returnMap_zero_set_reduction (f g : MvPolynomial (Fin 2) ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ (a' b' δ : ℝ) (Ψ : ℝ → ℝ → ℝ),
      0 < a' ∧ a' < a ∧ b < b' ∧ b' < 1 ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioo a' b' ×ˢ Ioo (-δ) δ) ∧
      (∀ h ∈ Ioo a' b', Ψ h 0 = -abelianIntegral f g h) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        ∀ S : Finset (Set (ℝ × ℝ)),
          (∀ Γ ∈ S, Γ ⊆ levelBand a b ∧
            IsNonConstPeriodicOrbit (perturbedS2StarField f g ε) Set.univ Γ) →
          ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc a b ∧
            (∀ h ∈ T, Ψ h ε = 0) ∧ S.card ≤ T.card := by
  obtain ⟨a', b', δ₂, ha', ha'a, hbb', hb', hδ₂, _, _, hΨ_cd, hΨ_zero, hftc, hP_mono,
    hflow_props⟩ := returnMap_local_setup f g ha hab hb
  obtain ⟨δ_ang, hδ_ang, hang⟩ := exists_angular_vel_lower_bound f g ha hb
  let δ : ℝ := min δ₂ δ_ang
  have hδ_le₂ : δ ≤ δ₂ := min_le_left _ _; have hδ_le_ang : δ ≤ δ_ang := min_le_right _ _
  refine ⟨a', b', δ, s2Melnikov f g, ha', ha'a, hbb', hb', lt_min hδ₂ hδ_ang,
    hΨ_cd.mono (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hδ_le₂) hδ_le₂)), hΨ_zero, ?_⟩
  intro ε hε hε_ne S hS
  have hε₂ : ε ∈ Ioo (-δ₂) δ₂ := Ioo_subset_Ioo (neg_le_neg hδ_le₂) hδ_le₂ hε
  have hX_cont : Continuous (perturbedS2StarField f g ε) :=
    (contDiff_perturbedS2StarField f g).continuous.comp (continuous_id.prodMk continuous_const)
  have hX_cd1 : ContDiffOn ℝ 1 (perturbedS2StarField f g ε) Set.univ :=
    (((contDiff_perturbedS2StarField f g).comp
      (contDiff_id.prodMk contDiff_const)).of_le le_top).contDiffOn
  have h_orbit_zero : ∀ Γ ∈ S, ∃ h₀ ∈ Icc a b,
      (Real.sqrt h₀, (0 : ℝ)) ∈ Γ ∧ s2Melnikov f g h₀ ε = 0 := fun Γ hΓ ↦ by
    obtain ⟨hΓ_band, hΓ_orb⟩ := hS Γ hΓ
    obtain ⟨q, γ, hγ, ⟨T_per, hT_pos, hT_per⟩, _, rfl⟩ := isNonConstPeriodicOrbit_iff.mp hΓ_orb
    have hband : ∀ t, γ t ∈ levelBand a b := fun t ↦ hΓ_band ⟨t, rfl⟩
    obtain ⟨r, Θ, angVel, hr_pos, hΘ_deriv, hω_ge, hγ_polar⟩ :=
      exists_polar_lift_of_integral_curve ha hb hX_cont hγ hband
        (hang ε (Ioo_subset_Ioo (neg_le_neg hδ_le_ang) hδ_le_ang hε))
    have hΘ_mono : StrictMono Θ := strictMono_of_deriv_pos fun t ↦ by
      rw [(hΘ_deriv t).deriv]; linarith [hω_ge t]
    have hΘ_rate : ∀ s t : ℝ, s ≤ t → (t - s) / 2 ≤ Θ t - Θ s := fun s t hst ↦ by
      have hdm : Monotone (fun x ↦ Θ x - x / 2) := monotone_of_deriv_nonneg
        (fun x ↦ ((hΘ_deriv x).sub ((hasDerivAt_id' x).div_const 2)).differentiableAt) fun x ↦ by
          change 0 ≤ deriv (Θ - fun y ↦ y / 2) x
          rw [((hΘ_deriv x).sub ((hasDerivAt_id' x).div_const 2)).deriv]; linarith [hω_ge x]
      linarith [hdm hst]
    let m : ℤ := Int.ceil (Θ 0 / (2 * Real.pi)); let target : ℝ := (m : ℝ) * (2 * Real.pi)
    have ht₁_nonneg : 0 ≤ 2 * (target - Θ 0) + 1 := by
      linarith [(div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil (Θ 0 / (2 * Real.pi)))]
    have hΘ_cont : Continuous Θ :=
      continuous_iff_continuousAt.mpr fun x ↦ (hΘ_deriv x).continuousAt
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc ht₁_nonneg hΘ_cont.continuousOn
      ⟨(div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil _),
        (by linarith [hΘ_rate 0 (2 * (target - Θ 0) + 1) ht₁_nonneg] :
          target ≤ Θ (2 * (target - Θ 0) + 1))⟩
    have hγt₀_eq : γ t₀ = (r t₀, 0) := by
      rw [hγ_polar t₀, Dynamics.polarCoord_def, ht₀, Real.cos_int_mul_two_pi,
        show Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 from
          by simpa using Real.sin_add_int_mul_two_pi 0 m, mul_one, mul_zero]
    let h₀ : ℝ := firstIntegralH (γ t₀)
    have hh₀_mem : h₀ ∈ Icc a b := (mem_levelBand_iff.mp (hband t₀)).2
    have hr₀_eq : r t₀ = Real.sqrt h₀ := by
      have hH : h₀ = r t₀ ^ 2 := by dsimp [h₀]; rw [hγt₀_eq, firstIntegralH_apply]; ring
      rw [hH, Real.sqrt_sq (hr_pos t₀).le]
    let γ₀ : ℝ → ℝ × ℝ := fun t ↦ γ (t + t₀)
    let r₀ : ℝ → ℝ := fun t ↦ r (t + t₀); let Θ₀ : ℝ → ℝ := fun t ↦ Θ (t + t₀) - Θ t₀
    have hγ₀_ic : Dynamics.IsPlanarIntegralCurveIn (perturbedS2StarField f g ε) Set.univ
        (Real.sqrt h₀, 0) γ₀ := by
      have hs := hγ.shift t₀; rw [hγt₀_eq, hr₀_eq] at hs; exact hs
    have hγ₀_polar : ∀ t, γ₀ t = Dynamics.polarCoord (r₀ t) (Θ₀ t) := fun t ↦ by
      dsimp only [γ₀, r₀, Θ₀]
      rw [hγ_polar (t + t₀), ht₀, Dynamics.polarCoord_def, Dynamics.polarCoord_def]
      have hca := Real.cos_add_int_mul_two_pi (Θ (t + t₀)) (-m)
      have hsa := Real.sin_add_int_mul_two_pi (Θ (t + t₀)) (-m)
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hca hsa; rw [hca, hsa]
    have hΘ₀_mono : StrictMono Θ₀ := fun x y hxy ↦
      sub_lt_sub_right (hΘ_mono (add_lt_add_left hxy t₀)) (Θ t₀)
    have hΘ₀_cont : Continuous Θ₀ :=
      (hΘ_cont.comp (continuous_id.add continuous_const)).sub continuous_const
    have hγ₀_per : γ₀ T_per = γ₀ 0 := by dsimp [γ₀]; rw [zero_add, add_comm, hT_per]
    let P_ε : ℝ → ℝ := fun h ↦ s2Poincare f g h ε
    let tSeq : ℕ → ℝ := Nat.rec 0 fun j t_j ↦ t_j + s2ReturnTime f g (P_ε^[j] h₀) ε
    have hSeq_inv : ∀ j : ℕ, P_ε^[j] h₀ ∈ Icc a b ∧
        γ₀ (tSeq j) = (Real.sqrt (P_ε^[j] h₀), 0) ∧ Θ₀ (tSeq j) = (j : ℝ) * (2 * Real.pi) := by
      intro j; induction j with
      | zero =>
        exact ⟨hh₀_mem, by simpa [tSeq, γ₀] using hγ₀_ic.1, by simp [tSeq, Θ₀]⟩
      | succ j ih =>
        obtain ⟨hhj_mem, hγj_eq, hΘj_eq⟩ := ih
        obtain ⟨hτ_mem, _, hflow_eq, hfst_pos, _, hno_hit⟩ :=
          hflow_props (P_ε^[j] h₀) hhj_mem ε hε₂
        have hshift_eq : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi + Real.pi / 6),
            γ₀ (tSeq j + s) = s2Flow f g s (P_ε^[j] h₀) ε :=
          (ODE.eq_parametricFlow_of_hasDerivWithinAt (contDiffOn1_augField f g) (by positivity)
            (x := (Real.sqrt (P_ε^[j] h₀), (0 : ℝ))) (p := ε) (γ := fun s ↦ γ₀ (tSeq j + s))
            (by simpa using hγj_eq) fun s _ ↦
              ⟨⟨(mem_levelBand_iff.mp (hband (tSeq j + s + t₀))).1, mem_univ _⟩, by
                simpa [Function.comp_def, augField] using
                  ((hγ₀_ic.2.2 (tSeq j + s)).scomp s
                    ((hasDerivAt_id' s).const_add (tSeq j))).hasDerivWithinAt⟩).2
        have hτ_pos : 0 < s2ReturnTime f g (P_ε^[j] h₀) ε := by linarith [Real.pi_pos, hτ_mem.1]
        have hγ_succ : γ₀ (tSeq (j + 1)) = (Real.sqrt (P_ε^[j + 1] h₀), 0) := by
          rw [show tSeq (j + 1) = tSeq j + s2ReturnTime f g (P_ε^[j] h₀) ε from rfl,
            hshift_eq _ ⟨hτ_pos.le, hτ_mem.2.le⟩, hflow_eq, Function.iterate_succ_apply']
        have hP_pos : 0 ≤ P_ε^[j + 1] h₀ := by
          rw [Function.iterate_succ_apply']; rw [hflow_eq] at hfst_pos
          exact (Real.sqrt_pos.mp hfst_pos).le
        have hP_succ_mem : P_ε^[j + 1] h₀ ∈ Icc a b := by
          rw [← show firstIntegralH (γ₀ (tSeq (j + 1))) = P_ε^[j + 1] h₀ by
            rw [hγ_succ, firstIntegralH_apply]; dsimp only
            rw [zero_pow two_ne_zero, mul_zero, add_zero, add_zero, div_one, Real.sq_sqrt hP_pos]]
          exact (mem_levelBand_iff.mp (hband (tSeq (j + 1) + t₀))).2
        have hΘj_cont : Continuous (fun s ↦ Θ₀ (tSeq j + s)) := hΘ₀_cont.comp (by fun_prop)
        have hno_cross : ∀ s ∈ Ioo 0 (s2ReturnTime f g (P_ε^[j] h₀) ε),
            Θ₀ (tSeq j + s) < ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          intro s hs; by_contra hge; push Not at hge
          obtain ⟨s', hs'_mem, hs'_eq⟩ := intermediate_value_Icc hs.1.le hΘj_cont.continuousOn
            ⟨by rw [add_zero, hΘj_eq]; push_cast; linarith [Real.two_pi_pos], hge⟩
          dsimp only at hs'_eq
          have hs'_pos : 0 < s' := lt_of_le_of_ne hs'_mem.1 fun h0 ↦ by
            rw [← h0, add_zero, hΘj_eq] at hs'_eq; push_cast at hs'_eq; linarith [Real.two_pi_pos]
          have hshift' :=
            hshift_eq s' ⟨hs'_pos.le, (lt_of_le_of_lt hs'_mem.2 hs.2).le.trans hτ_mem.2.le⟩
          refine hno_hit s' ⟨hs'_pos, lt_of_le_of_lt hs'_mem.2 hs.2⟩ ⟨?_, ?_⟩
          · rw [← hshift', hγ₀_polar, hs'_eq, Dynamics.polarCoord_def,
              Real.cos_nat_mul_two_pi, mul_one]; exact hr_pos _
          · rw [← hshift', hγ₀_polar, hs'_eq, Dynamics.polarCoord_def,
              show Real.sin (((j + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 from
                by simpa using Real.sin_add_nat_mul_two_pi 0 (j + 1), mul_zero]
        have hΘ_succ_le : Θ₀ (tSeq (j + 1)) ≤ ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [show tSeq (j + 1) = tSeq j + s2ReturnTime f g (P_ε^[j] h₀) ε from rfl]
          refine le_of_tendsto (x := 𝓝[<] (s2ReturnTime f g (P_ε^[j] h₀) ε))
            ((hΘj_cont.continuousAt (x := _)).tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsLT hτ_pos] with s hs using (hno_cross s hs).le
        have hΘ_succ_gt : ((j : ℕ) : ℝ) * (2 * Real.pi) < Θ₀ (tSeq (j + 1)) := by
          rw [← hΘj_eq, show tSeq (j + 1) = tSeq j + s2ReturnTime f g (P_ε^[j] h₀) ε from rfl]
          exact hΘ₀_mono (by linarith)
        obtain ⟨k, hk⟩ := eq_int_mul_two_pi_of_polarCoord (hr_pos _)
          (by rw [← hγ₀_polar, hγ_succ]
              exact Real.sqrt_pos.mpr (lt_of_lt_of_le ha hP_succ_mem.1))
          (by rw [← hγ₀_polar, hγ_succ])
        rw [hk] at hΘ_succ_gt hΘ_succ_le
        have hk_int : k = (j + 1 : ℕ) := by
          have : (j : ℤ) < k := by exact_mod_cast (by nlinarith [Real.two_pi_pos] : (j : ℝ) < k)
          have : k ≤ ((j + 1 : ℕ) : ℤ) := by
            exact_mod_cast (by nlinarith [Real.two_pi_pos] : (k : ℝ) ≤ (j + 1 : ℕ))
          omega
        exact ⟨hP_succ_mem, hγ_succ, by rw [hk, hk_int]; push_cast; rfl⟩
    obtain ⟨k, hk⟩ := eq_int_mul_two_pi_of_polarCoord (hr_pos _)
      (by rw [← hγ₀_polar, hγ₀_per, hγ₀_ic.1]
          exact Real.sqrt_pos.mpr (lt_of_lt_of_le ha hh₀_mem.1))
      (by rw [← hγ₀_polar, hγ₀_per, hγ₀_ic.1])
    have hk_pos : 0 < k := by
      have hΘT_pos : 0 < Θ₀ T_per := by rw [← show Θ₀ 0 = 0 by simp [Θ₀]]; exact hΘ₀_mono hT_pos
      exact_mod_cast (by nlinarith [Real.two_pi_pos, hk ▸ hΘT_pos] : (0 : ℝ) < k)
    obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
    have htSeq_eq_T : tSeq n = T_per := hΘ₀_mono.injective <| by
      rw [(hSeq_inv n).2.2, hk, hn_eq]; push_cast; rfl
    have hper_h₀ : P_ε^[n] h₀ = h₀ := by
      have hsq := congrArg (· ^ 2) <| congrArg Prod.fst <|
        (hSeq_inv n).2.1.symm.trans (htSeq_eq_T ▸ hγ₀_per.trans hγ₀_ic.1)
      rwa [Real.sq_sqrt (le_trans ha.le (hSeq_inv n).1.1),
        Real.sq_sqrt (le_trans ha.le hh₀_mem.1)] at hsq
    have hfix : s2Poincare f g h₀ ε = h₀ :=
      (Dynamics.iterate_eq_iff_fix_of_strictMonoOn (hP_mono ε hε₂) (by omega : 1 ≤ n)
        fun j _ ↦ (hSeq_inv j).1).mp hper_h₀
    have hmel0 : s2Melnikov f g h₀ ε = 0 := by
      have h1 := hftc h₀ ⟨lt_of_lt_of_le ha'a hh₀_mem.1, lt_of_le_of_lt hh₀_mem.2 hbb'⟩ ε hε₂
      rw [hfix, sub_self] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left hε_ne
    exact ⟨h₀, hh₀_mem, ⟨t₀, by rw [hγt₀_eq, hr₀_eq]⟩, hmel0⟩
  choose hFun hhFun_mem hhFun_pt hhFun_zero using fun Γ (hΓ : Γ ∈ S) ↦ h_orbit_zero Γ hΓ
  have hFun_inj : ∀ Γ₁ Γ₂ (h₁ : Γ₁ ∈ S) (h₂ : Γ₂ ∈ S), hFun Γ₁ h₁ = hFun Γ₂ h₂ → Γ₁ = Γ₂ := by
    intro Γ₁ Γ₂ h₁ h₂ heq
    obtain ⟨_, γ₁, hγ₁, _, _, hΓ₁_eq⟩ := isNonConstPeriodicOrbit_iff.mp (hS Γ₁ h₁).2
    obtain ⟨_, γ₂, hγ₂, _, _, hΓ₂_eq⟩ := isNonConstPeriodicOrbit_iff.mp (hS Γ₂ h₂).2
    obtain ⟨t₁, ht₁⟩ : (Real.sqrt (hFun Γ₁ h₁), (0 : ℝ)) ∈ Set.range γ₁ := hΓ₁_eq ▸ hhFun_pt Γ₁ h₁
    obtain ⟨t₂, ht₂⟩ : (Real.sqrt (hFun Γ₂ h₂), (0 : ℝ)) ∈ Set.range γ₂ := hΓ₂_eq ▸ hhFun_pt Γ₂ h₂
    have heq_curve := (ht₁ ▸ hγ₁.shift t₁).eq_of_contDiffOn isOpen_univ hX_cd1
      ((ht₂.trans (congrArg (fun r ↦ (Real.sqrt r, (0 : ℝ))) heq.symm)) ▸ hγ₂.shift t₂)
    rw [hΓ₁_eq, hΓ₂_eq]; ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t - t₁ + t₂, by rw [← congrFun heq_curve (t - t₁), sub_add_cancel]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t - t₂ + t₁, by rw [congrFun heq_curve (t - t₂), sub_add_cancel]⟩
  classical
  refine ⟨S.attach.image fun x ↦ hFun x.1 x.2, fun h hh ↦ ?_, fun h hh ↦ ?_, ?_⟩
  · obtain ⟨⟨Γ, hΓ⟩, _, rfl⟩ := Finset.mem_image.mp hh; exact hhFun_mem Γ hΓ
  · obtain ⟨⟨Γ, hΓ⟩, _, rfl⟩ := Finset.mem_image.mp hh; exact hhFun_zero Γ hΓ
  · exact (Finset.card_attach.symm.trans (Finset.card_image_of_injective S.attach
      fun ⟨Γ₁, h₁⟩ ⟨Γ₂, h₂⟩ heq ↦ Subtype.ext (hFun_inj Γ₁ Γ₂ h₁ h₂ heq)).symm).le

end Papers.arxiv_2503_09014

end
