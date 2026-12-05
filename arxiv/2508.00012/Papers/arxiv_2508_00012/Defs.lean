module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.SubordinationMajorant
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.UnivalentFunctions.ConcaveUnivalent
public import PaperLib.Analysis.UnivalentFunctions.MaMindaMajorant

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Shared Definitions and Harmonic–Bohr Bridges for `arXiv:2508.00012`

Shared definitions, harmonic $K$-quasiconformal / $K$-quasiregular derivative-ratio bridges,
homeomorphism constructors for sharp extremal harmonic mappings, affine normalization boundary
distance identities, and concave Bohr / Bohr–Rogosinski equations and radii for
`Papers.arxiv_2508_00012` (all verified under standard Lean axioms).
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_00012

/-! ### Harmonic Bohr and Bohr–Rogosinski sums -/

section HarmonicBohrSums

/-- The harmonic Bohr sum $\sum_{n=1}^\infty (|a_n| + |b_n|) r^n$ for a harmonic mapping
$f = h + \overline{g}$ on a neighborhood of the origin. -/
noncomputable def harmonicBohrSum (h g : ℂ → ℂ) (r : ℝ) : ℝ :=
  bohrTailSum h 1 r + bohrTailSum g 1 r

/-- Explicit function-level formula for `harmonicBohrSum`. -/
theorem harmonicBohrSum_def (h g : ℂ → ℂ) :
    harmonicBohrSum h g = fun r : ℝ ↦ bohrTailSum h 1 r + bohrTailSum g 1 r := by
  rfl

/-- Pointwise evaluation of `harmonicBohrSum`. -/
@[simp]
theorem harmonicBohrSum_apply (h g : ℂ → ℂ) (r : ℝ) :
    harmonicBohrSum h g r = bohrTailSum h 1 r + bohrTailSum g 1 r := by
  rfl

/-- Nonnegativity of `harmonicBohrSum h g r` for `0 ≤ r`. -/
theorem harmonicBohrSum_nonneg (h g : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ harmonicBohrSum h g r :=
  add_nonneg (bohrTailSum_nonneg h 1 hr) (bohrTailSum_nonneg g 1 hr)

/-- Series identity rewriting `harmonicBohrSum h g r` as a single `tsum` over `n : ℕ` when `h` and
`g` are holomorphic on `Metric.ball 0 R` (`0 ≤ r < R`). -/
theorem harmonicBohrSum_eq_tsum_add {h g : ℂ → ℂ} {R r : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    harmonicBohrSum h g r =
      ∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ + ‖taylorCoeffZero g (n + 1)‖) * r ^ (n + 1) := by
  have hs_h := summable_bohrTailSum_of_ball hh 1 hr0 hrR
  have hs_g := summable_bohrTailSum_of_ball hg 1 hr0 hrR
  rw [harmonicBohrSum_apply, bohrTailSum_apply, bohrTailSum_apply, ← hs_h.tsum_add hs_g]
  refine tsum_congr fun n ↦ ?_
  ring

/-- The harmonic Bohr–Rogosinski sum $|h(z)| + \sum_{n=1}^\infty (|a_n| + |b_n|)|z|^n$. -/
noncomputable def harmonicBohrRogosinskiSum (h g : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖h z‖ + harmonicBohrSum h g ‖z‖

/-- Explicit function-level formula for `harmonicBohrRogosinskiSum`. -/
theorem harmonicBohrRogosinskiSum_def (h g : ℂ → ℂ) :
    harmonicBohrRogosinskiSum h g = fun z : ℂ ↦ ‖h z‖ + harmonicBohrSum h g ‖z‖ := by
  rfl

/-- Pointwise evaluation of `harmonicBohrRogosinskiSum`. -/
@[simp]
theorem harmonicBohrRogosinskiSum_apply (h g : ℂ → ℂ) (z : ℂ) :
    harmonicBohrRogosinskiSum h g z = ‖h z‖ + harmonicBohrSum h g ‖z‖ := by
  rfl

/-- Nonnegativity of `harmonicBohrRogosinskiSum`. -/
theorem harmonicBohrRogosinskiSum_nonneg (h g : ℂ → ℂ) (z : ℂ) :
    0 ≤ harmonicBohrRogosinskiSum h g z :=
  add_nonneg (norm_nonneg _) (harmonicBohrSum_nonneg h g (norm_nonneg z))

end HarmonicBohrSums

/-! ### Harmonic $K$-quasiconformal derivative and tail bounds -/

section HarmonicDilatation

/-- For a sense-preserving $K$-quasiregular harmonic mapping $f = h + \overline{g}$ on an open set
`Ω`, the analytic and co-analytic derivatives satisfy
`‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖` throughout `Ω`. -/
theorem norm_deriv_le_of_isQuasiregularHarmonicOn {K : ℝ} {h g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) Ω)
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω) :
    ∀ z ∈ Ω, ‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖ := by
  intro z hz
  have hel := hf.isEllipticHarmonicOn hΩ
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hJ : 0 ≤ complexJacobian (fun w ↦ h w + starRingEnd ℂ (g w)) z :=
    ((isSensePreservingOn_iff_complexJacobian_pos.mp
      ((isQuasiregularHarmonicOn_iff.mp hf).2.1)) z hz).le
  have hstretch := hel.maxDirectionalStretch_sq_le hΩ z hz
  rw [← norm_fderiv_eq_maxDirectionalStretch] at hstretch
  have hbar := norm_planarWirtingerDerivBar_le_of_norm_fderiv_sq_le hK hJ (K' := 0) hstretch
  have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (hΩ.mem_nhds hz)
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hΩ.mem_nhds hz)
  rw [planarWirtingerDeriv_add_conj hh_at hg_at, planarWirtingerDerivBar_add_conj hh_at hg_at,
    Complex.norm_conj] at hbar
  simpa using hbar

/-- Derivative dilatation bound for sense-preserving $K$-quasiconformal harmonic mappings
$f = h + \overline{g}$ on an open set `Ω`. -/
theorem norm_deriv_le_of_isQuasiconformalHarmonicOn {K : ℝ} {h g : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsQuasiconformalHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) Ω Ω')
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω) :
    ∀ z ∈ Ω, ‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖ :=
  norm_deriv_le_of_isQuasiregularHarmonicOn hΩ hf.1 hh hg

/-- Co-analytic Bohr tail majorization for sense-preserving $K$-quasiregular harmonic mappings on
`Metric.ball 0 R` (`0 < R`): for `0 ≤ r ≤ R / 3`,
`bohrTailSum g 1 r ≤ ((K - 1) / (K + 1)) * bohrTailSum h 1 r`. -/
theorem bohrTailSum_coanalytic_le_of_isQuasiregularHarmonicOn {K R : ℝ} (hR : 0 < R)
    {h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 R))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ R / 3) :
    bohrTailSum g 1 r ≤ ((K - 1) / (K + 1)) * bohrTailSum h 1 r := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  exact bohrTailSum_one_le_mul_of_norm_deriv_le hR hk_nn hh hg
    (norm_deriv_le_of_isQuasiregularHarmonicOn isOpen_ball hf hh hg) hr0 hr3

/-- Specialization of `bohrTailSum_coanalytic_le_of_isQuasiregularHarmonicOn` to `R = 1`. -/
theorem bohrTailSum_coanalytic_le_unit {K : ℝ} {h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum g 1 r ≤ ((K - 1) / (K + 1)) * bohrTailSum h 1 r :=
  bohrTailSum_coanalytic_le_of_isQuasiregularHarmonicOn one_pos hf hh hg hr.1 (by linarith [hr.2])

/-- Total harmonic Bohr sum majorization on `Metric.ball 0 R` for `0 ≤ r ≤ R / 3`:
`harmonicBohrSum h g r ≤ (2 * K / (K + 1)) * bohrTailSum h 1 r`. -/
theorem harmonicBohrSum_le_of_isQuasiregularHarmonicOn {K R : ℝ} (hR : 0 < R)
    {h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 R))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ R / 3) :
    harmonicBohrSum h g r ≤ (2 * K / (K + 1)) * bohrTailSum h 1 r := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hco := bohrTailSum_coanalytic_le_of_isQuasiregularHarmonicOn hR hf hh hg hr0 hr3
  have hcoeff : 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]
    ring
  rw [harmonicBohrSum_apply, ← hcoeff]
  linarith

end HarmonicDilatation

/-! ### Sharpness homeomorphism constructor and scaling helpers -/

section SharpnessConstructor

/-- Scaling identity for `taylorCoeffZero`: for `h` holomorphic on `Metric.ball 0 R` (`0 < R`),
`taylorCoeffZero (fun z ↦ c * h z) n = c * taylorCoeffZero h n`. -/
theorem taylorCoeffZero_const_mul {c : ℂ} {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * h z) n = c * taylorCoeffZero h n := by
  have _ := hR; have _ := hh
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Scaling identity: `bohrTailSum (fun z ↦ c * h z) N r = ‖c‖ * bohrTailSum h N r`
when `h` is holomorphic on `Metric.ball 0 R` (`0 < R`). -/
theorem bohrTailSum_const_mul {c : ℂ} {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (N : ℕ) (r : ℝ) :
    bohrTailSum (fun z ↦ c * h z) N r = ‖c‖ * bohrTailSum h N r := by
  rw [bohrTailSum_apply, bohrTailSum_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_const_mul hR hh (n + N), norm_mul, mul_assoc]

private noncomputable def conjShearHomeomorph (c : ℂ) (hc : ‖c‖ < 1) : ℂ ≃ₜ ℂ :=
  let den : ℝ := 1 - ‖c‖ ^ 2
  have hden : den ≠ 0 := by
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith
  have hmul : c * starRingEnd ℂ c = (‖c‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  let fwd : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ w + c * starRingEnd ℂ w
      map_add' := fun w₁ w₂ ↦ by simp only [map_add, mul_add]; ring
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
        ring }
  let bwd : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ ((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w)
      map_add' := fun w₁ w₂ ↦ by simp only [map_add, mul_add, mul_sub]; ring
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
        ring }
  let eqv : ℂ ≃ₗ[ℝ] ℂ :=
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun w ↦ by
        change ((den⁻¹ : ℝ) : ℂ) *
            ((w + c * starRingEnd ℂ w) - c * starRingEnd ℂ (w + c * starRingEnd ℂ w)) = w
        have hstep : (w + c * starRingEnd ℂ w) - c * starRingEnd ℂ (w + c * starRingEnd ℂ w) =
            (den : ℂ) * w := by
          simp only [map_add, map_mul, Complex.conj_conj]
          calc (w + c * starRingEnd ℂ w) - c * (starRingEnd ℂ w + starRingEnd ℂ c * w)
              = w - (c * starRingEnd ℂ c) * w := by ring
            _ = (den : ℂ) * w := by rw [hmul]; push_cast [den]; ring
        rw [hstep, ← mul_assoc]
        have hinv : ((den⁻¹ : ℝ) : ℂ) * (den : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hden
        rw [hinv, one_mul]
      right_inv := fun w ↦ by
        change ((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w) +
            c * starRingEnd ℂ (((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w)) = w
        have hstep : ((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w) +
            c * starRingEnd ℂ (((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w)) =
            ((den⁻¹ : ℝ) : ℂ) * ((den : ℂ) * w) := by
          simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
          calc ((den⁻¹ : ℝ) : ℂ) * (w - c * starRingEnd ℂ w) +
                c * (((den⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ w - starRingEnd ℂ c * w))
              = ((den⁻¹ : ℝ) : ℂ) * (w - (c * starRingEnd ℂ c) * w) := by ring
            _ = ((den⁻¹ : ℝ) : ℂ) * ((den : ℂ) * w) := by
                rw [hmul]; push_cast [den]; ring
        rw [hstep, ← mul_assoc]
        have hinv : ((den⁻¹ : ℝ) : ℂ) * (den : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hden
        rw [hinv, one_mul] }
  eqv.toContinuousLinearEquiv.toHomeomorph

/-- Universal sharpness constructor: for any open `Ω ⊆ ℂ`, holomorphic injective `h : ℂ → ℂ` on
`Ω`, `1 ≤ K`, and unit-modulus `lam : ℂ`, setting `k = (K - 1) / (K + 1)` and
`g z = k * lam * h z`, the harmonic mapping `F z = h z + conj (g z)` is a sense-preserving
$K$-quasiconformal harmonic homeomorphism from `Ω` onto `F '' Ω`. -/
theorem isQuasiconformalHarmonicOn_add_conj_smul {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ω) (hinj : Set.InjOn h Ω) {K : ℝ} (hK : 1 ≤ K)
    {lam : ℂ} (hlam : ‖lam‖ = 1) :
    IsQuasiconformalHarmonicOn K
      (fun z ↦ h z + starRingEnd ℂ (((((K - 1) / (K + 1) : ℝ) : ℂ) * lam) * h z))
      Ω
      ((fun z ↦ h z + starRingEnd ℂ (((((K - 1) / (K + 1) : ℝ) : ℂ) * lam) * h z)) '' Ω) := by
  let k : ℝ := (K - 1) / (K + 1)
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  let α : ℂ := (k : ℂ) * lam
  let g : ℂ → ℂ := fun z ↦ α * h z
  let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
  have hα_norm : ‖α‖ = k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0, hlam, mul_one]
  have hg : DifferentiableOn ℂ g Ω := (differentiableOn_const α).mul hh
  have hderiv_g : ∀ z ∈ Ω, deriv g z = α * deriv h z := fun z hz ↦ by
    have hhz := (hh.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
    exact (hhz.const_mul α).deriv
  have hderiv_h_ne : ∀ z ∈ Ω, deriv h z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hh hΩ hinj hz
  have hh_ana : AnalyticOnNhd ℂ h Ω := hh.analyticOnNhd hΩ
  have hg_ana : AnalyticOnNhd ℂ g Ω := hg.analyticOnNhd hΩ
  have hharm : InnerProductSpace.HarmonicOnNhd F Ω :=
    harmonicOnNhd_add_conj_of_analyticOnNhd hh_ana hg_ana
  have hsense : IsSensePreservingOn F Ω := by
    rw [isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hh.differentiableAt (hΩ.mem_nhds hz))
      (fun z hz ↦ hg.differentiableAt (hΩ.mem_nhds hz))]
    intro z hz
    rw [hderiv_g z hz, norm_mul, hα_norm]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hderiv_h_ne z hz)) hk1
  have hstretch : ∀ z ∈ Ω, maxDirectionalStretch F z ≤ K * minDirectionalStretch F z := by
    intro z hz
    have hhz := hh.differentiableAt (hΩ.mem_nhds hz)
    have hgz := hg.differentiableAt (hΩ.mem_nhds hz)
    rw [maxDirectionalStretch_add_conj hhz hgz, minDirectionalStretch_add_conj hhz hgz,
      hderiv_g z hz, norm_mul, hα_norm]
    have hle : k * ‖deriv h z‖ ≤ ‖deriv h z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hk1.le
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hK_eq : (1 + k) = K * (1 - k) := by
      have hK1 : K + 1 ≠ 0 := by linarith
      dsimp [k]
      field_simp [hK1]
      ring
    nlinarith [norm_nonneg (deriv h z)]
  have hqr : IsQuasiregularHarmonicOn K F Ω :=
    isQuasiregularHarmonicOn_iff.mpr ⟨hK, hsense, hharm, hstretch⟩
  let c : ℂ := starRingEnd ℂ α
  have hc_lt : ‖c‖ < 1 := by rw [Complex.norm_conj, hα_norm]; exact hk1
  let T : ℂ ≃ₜ ℂ := conjShearHomeomorph c hc_lt
  have hF_eq : ∀ z : ℂ, F z = T (h z) := fun z ↦ by
    change h z + starRingEnd ℂ (α * h z) = h z + c * starRingEnd ℂ (h z)
    rw [map_mul, mul_comm (starRingEnd ℂ α)]
  have hoe : Topology.IsOpenEmbedding (Ω.domRestrict h) :=
    TauCeti.isOpenEmbedding_domRestrict_of_differentiableOn_of_injOn hΩ hh hinj
  have hrange : Set.range (Ω.domRestrict h) = h '' Ω := by
    ext y
    simp
  let e₁ : Ω ≃ₜ (h '' Ω) := hoe.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have himg : T '' (h '' Ω) = F '' Ω := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, hF_eq z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h z, ⟨z, hz, rfl⟩, (hF_eq z).symm⟩
  let e₂ : (h '' Ω) ≃ₜ (F '' Ω) :=
    (T.image (h '' Ω)).trans (Homeomorph.setCongr himg)
  let e : Ω ≃ₜ (F '' Ω) := e₁.trans e₂
  refine isQuasiconformalHarmonicOn_iff.mpr ⟨hqr, e, fun z ↦ ?_⟩
  change T (h z.1) = F z.1
  exact (hF_eq z.1).symm

end SharpnessConstructor

/-! ### Affine normalization and frontier distance scaling -/

section AffineNormalization

/-- Affine normalization `(φ z - φ 0) / deriv φ 0` preserving univalence and subordination. -/
noncomputable def affineNormalize (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (φ z - φ 0) / deriv φ 0

/-- Function-level formula for `affineNormalize`. -/
theorem affineNormalize_def (φ : ℂ → ℂ) :
    affineNormalize φ = fun z ↦ (φ z - φ 0) / deriv φ 0 := by
  rfl

/-- Pointwise evaluation of `affineNormalize`. -/
@[simp]
theorem affineNormalize_apply (φ : ℂ → ℂ) (z : ℂ) :
    affineNormalize φ z = (φ z - φ 0) / deriv φ 0 := by
  rfl

/-- `affineNormalize φ 0 = 0`. -/
theorem affineNormalize_zero (φ : ℂ → ℂ) : affineNormalize φ 0 = 0 := by
  simp

/-- Derivative at `0` of `affineNormalize φ` is `1` when `deriv φ 0 ≠ 0`. -/
theorem deriv_affineNormalize_zero {φ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) (hd0 : deriv φ 0 ≠ 0) :
    deriv (affineNormalize φ) 0 = 1 := by
  have h0 : DifferentiableAt ℂ φ 0 := hφ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hd : HasDerivAt (affineNormalize φ) (deriv φ 0 / deriv φ 0) 0 := by
    change HasDerivAt (fun z ↦ (φ z - φ 0) / deriv φ 0) _ 0
    exact (h0.hasDerivAt.sub_const (φ 0)).div_const (deriv φ 0)
  rw [hd.deriv, div_self hd0]

/-- Frontier-distance scaling under complex affine transformation `w ↦ a + c * w` (`c ≠ 0`). -/
theorem infDist_frontier_const_add_mul {a c : ℂ} (hc : c ≠ 0) (U : Set ℂ) (x : ℂ) :
    Metric.infDist (a + c * x) (frontier ((fun w ↦ a + c * w) '' U)) =
      ‖c‖ * Metric.infDist x (frontier U) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun w ↦ a + c * w
      invFun := fun w ↦ (w - a) / c
      left_inv := fun w ↦ by field_simp [hc]; ring
      right_inv := fun w ↦ by field_simp [hc]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he_fr : frontier ((fun w ↦ a + c * w) '' U) = e '' frontier U := by
    change frontier (e '' U) = e '' frontier U
    exact (e.image_frontier U).symm
  rw [he_fr]
  have he_val : ∀ w : ℂ, e w = a + c * w := fun _ ↦ rfl
  rcases eq_empty_or_nonempty (frontier U) with hfr | hfr
  · simp [hfr]
  · refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' (norm_pos_iff.mpr hc)]
      refine (Metric.le_infDist hfr).mpr fun y hy ↦ ?_
      have hle := Metric.infDist_le_dist_of_mem (x := e x) (mem_image_of_mem e hy)
      have hsub : e x - e y = c * (x - y) := by rw [he_val x, he_val y]; ring
      rw [Complex.dist_eq, hsub, norm_mul, ← Complex.dist_eq] at hle
      change Metric.infDist (e x) (e '' frontier U) / ‖c‖ ≤ dist x y
      exact (div_le_iff₀' (norm_pos_iff.mpr hc)).mpr hle
    · refine (Metric.le_infDist (hfr.image e)).mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      have hsub : e x - e y = c * (x - y) := by rw [he_val x, he_val y]; ring
      change ‖c‖ * Metric.infDist x (frontier U) ≤ dist (e x) (e y)
      rw [Complex.dist_eq, hsub, norm_mul, ← Complex.dist_eq]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) (norm_nonneg c)

/-- Frontier distance of `φ` at `φ 0` equals `‖deriv φ 0‖` times the frontier distance of
`affineNormalize φ` at `0` when `deriv φ 0 ≠ 0`. -/
theorem infDist_frontier_eq_norm_deriv_mul_affineNormalize {φ : ℂ → ℂ} (hd0 : deriv φ 0 ≠ 0)
    (U : Set ℂ) :
    Metric.infDist (φ 0) (frontier (φ '' U)) =
      ‖deriv φ 0‖ * Metric.infDist 0 (frontier (affineNormalize φ '' U)) := by
  have himg : (fun w ↦ φ 0 + deriv φ 0 * w) '' (affineNormalize φ '' U) = φ '' U := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      simp only [affineNormalize_apply]
      field_simp [hd0]
      ring
    · rintro ⟨z, hz, rfl⟩
      refine ⟨affineNormalize φ z, ⟨z, hz, rfl⟩, ?_⟩
      simp only [affineNormalize_apply]
      field_simp [hd0]
      ring
  have h := infDist_frontier_const_add_mul (a := φ 0) hd0 (affineNormalize φ '' U) 0
  rw [mul_zero, add_zero, himg] at h
  exact h

/-- `IsConcaveUnivalent` is preserved by `affineNormalize`, upgrading to
`IsNormalizedConcaveUnivalent`. -/
theorem IsConcaveUnivalent.isNormalizedConcaveUnivalent_affineNormalize {p : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConcaveUnivalent p φ) :
    IsNormalizedConcaveUnivalent p (affineNormalize φ) := by
  have hd0 : deriv φ 0 ≠ 0 := hφ.deriv_zero_ne_zero
  have hconc : IsConcaveUnivalent p (affineNormalize φ) := by
    have h1 := (hφ.sub_const (φ 0)).const_mul (inv_ne_zero hd0)
    refine h1.congr fun z _ ↦ ?_
    simp [affineNormalize_apply, div_eq_inv_mul]
  exact isNormalizedConcaveUnivalent_iff.mpr
    ⟨hconc, affineNormalize_zero φ,
      deriv_affineNormalize_zero hφ.mem_Ioo.1 hφ.differentiableOn_ball_pole hd0⟩

end AffineNormalization

/-! ### Concave Bohr and Bohr–Rogosinski equations and radii -/

section ConcaveBohrRadii

/-- Concave Bohr equation
`(2K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p)^2 = 0` from Theorem 2.1. -/
noncomputable def concaveBohrEquation (K p r : ℝ) : ℝ :=
  (2 * K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2

/-- Function-level formula for `concaveBohrEquation`. -/
theorem concaveBohrEquation_def (K p r : ℝ) :
    concaveBohrEquation K p r =
      (2 * K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2 := by
  rfl

/-- Concave Bohr–Rogosinski equation
`((3K + 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p)^2 = 0`
from Theorem 2.2. -/
noncomputable def concaveBohrRogosinskiEquation (K p r : ℝ) : ℝ :=
  ((3 * K + 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2

/-- Function-level formula for `concaveBohrRogosinskiEquation`. -/
theorem concaveBohrRogosinskiEquation_def (K p r : ℝ) :
    concaveBohrRogosinskiEquation K p r =
      ((3 * K + 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2 := by
  rfl

private lemma strictMonoOn_concaveExtremal_ofReal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun r : ℝ ↦ r / ((1 - r / p) * (1 - p * r))) (Set.Ico (0 : ℝ) p) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd1 : 0 < (1 - r₁ / p) * (1 - p * r₁) := by
    have h1 : 0 < 1 - r₁ / p := sub_pos.mpr ((div_lt_one hp.1).mpr hr₁.2)
    have h2 : 0 < 1 - p * r₁ := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr₁.1, hr₁.2])
    exact mul_pos h1 h2
  have hd2 : 0 < (1 - r₂ / p) * (1 - p * r₂) := by
    have h1 : 0 < 1 - r₂ / p := sub_pos.mpr ((div_lt_one hp.1).mpr hr₂.2)
    have h2 : 0 < 1 - p * r₂ := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr₂.1, hr₂.2])
    exact mul_pos h1 h2
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      r₂ * ((1 - r₁ / p) * (1 - p * r₁)) - r₁ * ((1 - r₂ / p) * (1 - p * r₂)) =
        (r₂ - r₁) * (1 - r₁ * r₂) := by
    have hp0 : p ≠ 0 := hp.1.ne'
    field_simp [hp0]
    ring
  have h1r : 0 < 1 - r₁ * r₂ := by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2, hp.2]
  linarith [mul_pos (sub_pos.mpr hlt) h1r]

private lemma existsUnique_concave_root_aux {c p : ℝ} (hc : 1 ≤ c) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) p ∧
      c * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2 = 0 := by
  let g : ℝ → ℝ := fun r ↦ c * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2
  have hg_mono : StrictMonoOn g (Set.Ico (0 : ℝ) p) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    exact sub_lt_sub_right
      (mul_lt_mul_of_pos_left (strictMonoOn_concaveExtremal_ofReal hp hr₁ hr₂ hlt) (by linarith)) _
  have hg_cont : ContinuousOn g (Set.Ico (0 : ℝ) p) := by
    refine ((continuousOn_const.mul (continuousOn_id.div ?_ fun r hr ↦ ?_)).sub
      continuousOn_const)
    · exact ((continuousOn_const.sub (continuousOn_id.div_const p)).mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    · have h1 : 1 - r / p ≠ 0 := (sub_pos.mpr ((div_lt_one hp.1).mpr hr.2)).ne'
      have h2 : 1 - p * r ≠ 0 := (sub_pos.mpr (by nlinarith [hp.1, hp.2, hr.1, hr.2])).ne'
      exact mul_ne_zero h1 h2
  let M : ℝ := p / (1 + p) ^ 2
  have hM_pos : 0 < M := div_pos hp.1 (sq_pos_of_pos (by linarith [hp.1]))
  have htend : Tendsto (fun r : ℝ ↦ r / ((1 - r / p) * (1 - p * r))) (𝓝[<] p) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ r) (𝓝[<] p) (𝓝 p) :=
      continuousWithinAt_id.tendsto
    have hden_val : Tendsto (fun r : ℝ ↦ (1 - r / p) * (1 - p * r)) (𝓝[<] p) (𝓝 0) := by
      have hc0 : Continuous fun r : ℝ ↦ (1 - r / p) * (1 - p * r) := by fun_prop
      have h0 := (hc0.tendsto p).mono_left (nhdsWithin_le_nhds (s := Set.Iio p))
      simpa [div_self hp.1.ne'] using h0
    have hden_pos : ∀ᶠ r in 𝓝[<] p, 0 < (1 - r / p) * (1 - p * r) := by
      filter_upwards [Ioo_mem_nhdsLT hp.1] with r hr
      have h1 : 0 < 1 - r / p := sub_pos.mpr ((div_lt_one hp.1).mpr hr.2)
      have h2 : 0 < 1 - p * r := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr.1, hr.2])
      exact mul_pos h1 h2
    have hinv : Tendsto (fun r : ℝ ↦ ((1 - r / p) * (1 - p * r))⁻¹) (𝓝[<] p) atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hden_val hden_pos)
    simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop hp.1 hinv
  have htend_g : Tendsto g (𝓝[<] p) atTop :=
    ((htend.const_mul_atTop (r := c) (by linarith)).atTop_add
      (tendsto_const_nhds (x := -(p / (1 + p) ^ 2)))).congr fun r ↦ by
      dsimp only [g]
      ring
  obtain ⟨r₁, hr₁_mem, hr₁_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hp.1) (htend_g.eventually_gt_atTop 0)).exists
  have hg0 : g 0 < 0 := by
    simp only [g, zero_div, sub_zero, mul_zero, zero_sub, neg_lt_zero]
    exact hM_pos
  have hg_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g r₁) := ⟨hg0.le, hr₁_gt.le⟩
  obtain ⟨r, hr_Icc, hgr⟩ := intermediate_value_Icc hr₁_mem.1.le
    (hg_cont.mono (Set.Icc_subset_Ico_right hr₁_mem.2)) hg_mem
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 fun h0 ↦ by
    rw [← h0] at hgr; exact hg0.ne hgr
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) p := ⟨hr_pos, hr_Icc.2.trans_lt hr₁_mem.2⟩
  refine ⟨r, ⟨hr_mem, hgr⟩, fun r' ⟨hr'_mem, hgr'⟩ ↦ ?_⟩
  exact hg_mono.injOn ⟨hr'_mem.1.le, hr'_mem.2⟩ ⟨hr_mem.1.le, hr_mem.2⟩ (hgr'.trans hgr.symm)

private lemma concave_root_lt_one_third {c p r : ℝ} (hc : 1 ≤ c) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) p)
    (hroot : c * (r / ((1 - r / p) * (1 - p * r))) - p / (1 + p) ^ 2 = 0) :
    r < 1 / 3 := by
  by_cases hp3 : p ≤ 1 / 3
  · exact hr.2.trans_le hp3
  · push Not at hp3
    have hmono := strictMonoOn_concaveExtremal_ofReal hp
    have hlt_val : (1 / 3 : ℝ) / ((1 - (1 / 3) / p) * (1 - p * (1 / 3))) > p / (1 + p) ^ 2 := by
      have h1 : 0 < 1 - (1 / 3 : ℝ) / p := sub_pos.mpr ((div_lt_one hp.1).mpr hp3)
      have h2 : 0 < 1 - p * (1 / 3 : ℝ) := sub_pos.mpr (by nlinarith [hp.1, hp.2])
      have hden_lt : (1 - (1 / 3 : ℝ) / p) * (1 - p * (1 / 3 : ℝ)) < 4 / 9 := by
        have hsum : 2 < p + p⁻¹ := by
          have : 0 < (1 - p) ^ 2 / p := div_pos (sq_pos_of_pos (by linarith [hp.2])) hp.1
          have hid : p + p⁻¹ - 2 = (1 - p) ^ 2 / p := by field_simp [hp.1.ne']; ring
          linarith
        have hexp : (1 - (1 / 3 : ℝ) / p) * (1 - p * (1 / 3 : ℝ)) =
            1 - (p + p⁻¹) * (1 / 3) + 1 / 9 := by
          field_simp [hp.1.ne']; ring
        linarith
      have hM_le : p / (1 + p) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [hp.1])) (by norm_num)]
        nlinarith [sq_nonneg (1 - p)]
      have hdiv_gt : (3 / 4 : ℝ) < (1 / 3 : ℝ) / ((1 - (1 / 3) / p) * (1 - p * (1 / 3))) := by
        rw [lt_div_iff₀ (mul_pos h1 h2)]
        linarith
      linarith
    have hr_val : r / ((1 - r / p) * (1 - p * r)) ≤ p / (1 + p) ^ 2 := by
      have hpos : 0 ≤ r / ((1 - r / p) * (1 - p * r)) := by
        have h1 : 0 < 1 - r / p := sub_pos.mpr ((div_lt_one hp.1).mpr hr.2)
        have h2 : 0 < 1 - p * r := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr.1, hr.2])
        exact div_nonneg hr.1.le (mul_pos h1 h2).le
      have heq : c * (r / ((1 - r / p) * (1 - p * r))) = p / (1 + p) ^ 2 := sub_eq_zero.mp hroot
      nlinarith
    by_contra hge; push Not at hge
    have hle := hmono.monotoneOn ⟨by norm_num, hp3⟩ ⟨hr.1.le, hr.2⟩ hge
    linarith

/-- Sharp Bohr radius `r_{k, p} ∈ (0, p)` from Theorem 2.1 (`0` outside `1 ≤ K ∧ p ∈ (0, 1)`). -/
noncomputable def concaveBohrRadius (K p : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ p ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_concave_root_aux (c := 2 * K / (K + 1))
      (by rw [le_div_iff₀ (by linarith [h.1])]; linarith [h.1]) h.2)
  else 0

/-- Specification of `concaveBohrRadius K p` for `1 ≤ K` and `p ∈ (0, 1)`. -/
theorem concaveBohrRadius_spec {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    concaveBohrRadius K p ∈ Set.Ioo (0 : ℝ) p ∧
      concaveBohrEquation K p (concaveBohrRadius K p) = 0 := by
  have hc : 1 ≤ 2 * K / (K + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hspec := (Classical.choose_spec (existsUnique_concave_root_aux hc hp)).1
  simpa [concaveBohrRadius, hK, hp, concaveBohrEquation] using hspec

/-- Strict upper bound `concaveBohrRadius K p < 1 / 3` for `1 ≤ K` and `p ∈ (0, 1)`. -/
theorem concaveBohrRadius_lt_one_third {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    concaveBohrRadius K p < 1 / 3 := by
  obtain ⟨hmem, hroot⟩ := concaveBohrRadius_spec hK hp
  exact concave_root_lt_one_third (by rw [le_div_iff₀ (by linarith)]; linarith) hp hmem hroot

/-- Uniqueness of the root in `(0, p)` for `concaveBohrEquation K p`. -/
theorem concaveBohrRadius_unique {K p r : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) p) (hroot : concaveBohrEquation K p r = 0) :
    r = concaveBohrRadius K p := by
  have hc : 1 ≤ 2 * K / (K + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hu := (Classical.choose_spec (existsUnique_concave_root_aux hc hp)).2
  have heq : concaveBohrRadius K p =
      Classical.choose (existsUnique_concave_root_aux hc hp) := by
    simp [concaveBohrRadius, hK, hp]
  rw [heq]
  exact hu r ⟨hr, hroot⟩

/-- Monotonicity equivalence on `[0, p)`:
`concaveBohrEquation K p r ≤ 0 ↔ r ≤ concaveBohrRadius K p`. -/
theorem concaveBohrEquation_le_zero_iff {K p r : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) p) :
    concaveBohrEquation K p r ≤ 0 ↔ r ≤ concaveBohrRadius K p := by
  obtain ⟨hmem, hroot⟩ := concaveBohrRadius_spec hK hp
  have hmono : StrictMonoOn (concaveBohrEquation K p) (Set.Ico (0 : ℝ) p) := fun x hx y hy hxy ↦
    sub_lt_sub_right (mul_lt_mul_of_pos_left (strictMonoOn_concaveExtremal_ofReal hp hx hy hxy)
      (by rw [lt_div_iff₀ (by linarith)]; linarith)) _
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    have := hmono ⟨hmem.1.le, hmem.2⟩ hr hgt
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.le
    · exact (hmono hr ⟨hmem.1.le, hmem.2⟩ hlt).le.trans hroot.le

/-- Monotonicity equivalence on `[0, p)`:
`0 < concaveBohrEquation K p r ↔ concaveBohrRadius K p < r`. -/
theorem concaveBohrEquation_pos_iff {K p r : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) p) :
    0 < concaveBohrEquation K p r ↔ concaveBohrRadius K p < r := by
  rw [← not_le, concaveBohrEquation_le_zero_iff hK hp hr, not_le]

/-- Sharp Bohr–Rogosinski radius `r^*_{k, p} ∈ (0, p)` from Theorem 2.2
(`0` outside `1 ≤ K ∧ p ∈ (0, 1)`). -/
noncomputable def concaveBohrRogosinskiRadius (K p : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ p ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (existsUnique_concave_root_aux (c := (3 * K + 1) / (K + 1))
      (by rw [le_div_iff₀ (by linarith [h.1])]; linarith [h.1]) h.2)
  else 0

/-- Specification of `concaveBohrRogosinskiRadius K p` for `1 ≤ K` and `p ∈ (0, 1)`. -/
theorem concaveBohrRogosinskiRadius_spec {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    concaveBohrRogosinskiRadius K p ∈ Set.Ioo (0 : ℝ) p ∧
      concaveBohrRogosinskiEquation K p (concaveBohrRogosinskiRadius K p) = 0 := by
  have hc : 1 ≤ (3 * K + 1) / (K + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hspec := (Classical.choose_spec (existsUnique_concave_root_aux hc hp)).1
  simpa [concaveBohrRogosinskiRadius, hK, hp, concaveBohrRogosinskiEquation] using hspec

/-- Strict upper bound `concaveBohrRogosinskiRadius K p < 1 / 3` for `1 ≤ K` and `p ∈ (0, 1)`. -/
theorem concaveBohrRogosinskiRadius_lt_one_third {K p : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : concaveBohrRogosinskiRadius K p < 1 / 3 := by
  obtain ⟨hmem, hroot⟩ := concaveBohrRogosinskiRadius_spec hK hp
  exact concave_root_lt_one_third (by rw [le_div_iff₀ (by linarith)]; linarith) hp hmem hroot

/-- Uniqueness of the root in `(0, p)` for `concaveBohrRogosinskiEquation K p`. -/
theorem concaveBohrRogosinskiRadius_unique {K p r : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) p) (hroot : concaveBohrRogosinskiEquation K p r = 0) :
    r = concaveBohrRogosinskiRadius K p := by
  have hc : 1 ≤ (3 * K + 1) / (K + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hu := (Classical.choose_spec (existsUnique_concave_root_aux hc hp)).2
  have heq : concaveBohrRogosinskiRadius K p =
      Classical.choose (existsUnique_concave_root_aux hc hp) := by
    simp [concaveBohrRogosinskiRadius, hK, hp]
  rw [heq]
  exact hu r ⟨hr, hroot⟩

/-- Monotonicity equivalence on `[0, p)` for `concaveBohrRogosinskiEquation K p`. -/
theorem concaveBohrRogosinskiEquation_le_zero_iff {K p r : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) p) :
    concaveBohrRogosinskiEquation K p r ≤ 0 ↔ r ≤ concaveBohrRogosinskiRadius K p := by
  obtain ⟨hmem, hroot⟩ := concaveBohrRogosinskiRadius_spec hK hp
  have hmono : StrictMonoOn (concaveBohrRogosinskiEquation K p) (Set.Ico (0 : ℝ) p) :=
    fun x hx y hy hxy ↦ sub_lt_sub_right
      (mul_lt_mul_of_pos_left (strictMonoOn_concaveExtremal_ofReal hp hx hy hxy)
        (by rw [lt_div_iff₀ (by linarith)]; linarith)) _
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    have := hmono ⟨hmem.1.le, hmem.2⟩ hr hgt
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.le
    · exact (hmono hr ⟨hmem.1.le, hmem.2⟩ hlt).le.trans hroot.le

/-- Strict inequality equivalence on `[0, p)` for `concaveBohrRogosinskiEquation K p`. -/
theorem concaveBohrRogosinskiEquation_pos_iff {K p r : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) p) :
    0 < concaveBohrRogosinskiEquation K p r ↔ concaveBohrRogosinskiRadius K p < r := by
  rw [← not_le, concaveBohrRogosinskiEquation_le_zero_iff hK hp hr, not_le]

/-- Ordering `concaveBohrRogosinskiRadius K p < concaveBohrRadius K p`. -/
theorem concaveBohrRogosinskiRadius_lt_concaveBohrRadius {K p : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : concaveBohrRogosinskiRadius K p < concaveBohrRadius K p := by
  obtain ⟨hr1, hroot1⟩ := concaveBohrRadius_spec hK hp
  obtain ⟨hr2, hroot2⟩ := concaveBohrRogosinskiRadius_spec hK hp
  have heq : ((3 * K + 1) / (K + 1)) * (concaveBohrRogosinskiRadius K p /
      ((1 - concaveBohrRogosinskiRadius K p / p) * (1 - p * concaveBohrRogosinskiRadius K p))) =
      (2 * K / (K + 1)) * (concaveBohrRadius K p /
      ((1 - concaveBohrRadius K p / p) * (1 - p * concaveBohrRadius K p))) := by
    dsimp [concaveBohrRogosinskiEquation] at hroot2
    dsimp [concaveBohrEquation] at hroot1
    linarith
  have hratio_pos : 0 < concaveBohrRogosinskiRadius K p /
      ((1 - concaveBohrRogosinskiRadius K p / p) * (1 - p * concaveBohrRogosinskiRadius K p)) :=
    div_pos hr2.1 (mul_pos (sub_pos.mpr ((div_lt_one hp.1).mpr hr2.2))
      (sub_pos.mpr (by nlinarith [hp.1, hp.2, hr2.1, hr2.2])))
  have hc_lt : 2 * K / (K + 1) < (3 * K + 1) / (K + 1) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  have hval_lt : concaveBohrRogosinskiRadius K p /
      ((1 - concaveBohrRogosinskiRadius K p / p) * (1 - p * concaveBohrRogosinskiRadius K p)) <
      concaveBohrRadius K p /
      ((1 - concaveBohrRadius K p / p) * (1 - p * concaveBohrRadius K p)) := by
    have hK_pos : 0 < 2 * K / (K + 1) := div_pos (by linarith) (by linarith)
    nlinarith
  by_contra hge; push Not at hge
  have := (strictMonoOn_concaveExtremal_ofReal hp).monotoneOn ⟨hr1.1.le, hr1.2⟩
    ⟨hr2.1.le, hr2.2⟩ hge
  linarith

end ConcaveBohrRadii

end Papers.arxiv_2508_00012
