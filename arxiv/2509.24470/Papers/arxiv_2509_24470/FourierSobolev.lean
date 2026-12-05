module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Papers.arxiv_2509_24470.FourierMultiplier
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fractional Sobolev Spaces

This module develops the fractional Sobolev spaces `H^s(ℝ^d)` (bridged to Mathlib's
`TemperedDistribution.MemSobolev` and `BesselPotentialSpace`) on `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms for `arXiv:2509.24470v1`.

## Main declarations

* `esobolevNorm`, `MemSobolevHs`, `sobolevNorm`, `SobolevHs`: fractional Sobolev spaces `H^s(ℝ^d)`
  and their Hilbert space structure for `s ≥ 0`, bridged to `TemperedDistribution.MemSobolev` and
  `BesselPotentialSpace`.
* `memSobolevHs_toLp_schwartz`, `memSobolevHs_iff_exists_besselPotentialSpace`: Schwartz inclusion
  and `BesselPotentialSpace` equivalence.

## Source correspondence

Formalizes the fractional Sobolev space definitions and algebraic/metric properties from
`arXiv:2509.24470v1` (`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Fractional Sobolev spaces `H^s(ℝ^d)` (`s ≥ 0`): Section 1, lines 149–157; quadratic error split:
  Section 4, line 602.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Filter Module
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology SchwartzMap
open scoped ComplexInnerProductSpace Laplacian BesselPotentialSpace

private lemma memLp_comp_smul {d : ℕ} {p : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g p volume) :
    MemLp (fun ξ ↦ g (r • ξ)) p volume := by
  have hinv : (fun ξ ↦ g (r • ξ)) = fun ξ ↦ g ((r⁻¹)⁻¹ • ξ) := by simp [inv_inv]
  rw [MemLp, hinv, Measure.eLpNorm_comp_inv_smul volume g (inv_ne_zero hr)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

/-! ### 4. Fractional Sobolev spaces `H^s(ℝ^d)` -/

/-- Extended `H^s(ℝ^d)` norm of `f ∈ L²(ℝ^d)`: `‖(1 + ‖z‖ ^ 2) ^ (s / 2) • ℱ f‖₂`. -/
def esobolevNorm (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  eLpNorm (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
    (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume

/-- Membership predicate for `H^s(ℝ^d)` inside `L²(ℝ^d)`. -/
def MemSobolevHs (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  esobolevNorm d s f < ∞

/-- Real-valued `H^s(ℝ^d)` norm of `f ∈ L²(ℝ^d)`. -/
def sobolevNorm (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  (esobolevNorm d s f).toReal

/-- Definitional expansion of `esobolevNorm`. -/
theorem esobolevNorm_def (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    esobolevNorm d s f =
      eLpNorm (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume := by
  rw [esobolevNorm]

/-- Characterization of `MemSobolevHs` via finiteness of `esobolevNorm`. -/
theorem memSobolevHs_iff (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s f ↔ esobolevNorm d s f < ∞ :=
  Iff.rfl

/-- Definitional expansion of `sobolevNorm`. -/
theorem sobolevNorm_def (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    sobolevNorm d s f = (esobolevNorm d s f).toReal := by
  rw [sobolevNorm]

private lemma aestronglyMeasurable_weight_smul_unitaryFourier (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) volume := by
  have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ (s / 2) :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
      fun z ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  exact hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)

/-- Characterization of `MemSobolevHs` as `MemLp` of the weighted unitary Fourier transform. -/
theorem memSobolevHs_iff_memLp (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s f ↔
      MemLp (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume := by
  rw [memSobolevHs_iff, esobolevNorm_def, MemLp]

/-- At order `s = 0`, `esobolevNorm` equals the `L²` extended norm. -/
@[simp]
theorem esobolevNorm_zero (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    esobolevNorm d 0 f = ‖f‖ₑ := by
  rw [esobolevNorm_def]
  simp only [zero_div, Real.rpow_zero, one_smul]
  rw [← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, norm_unitaryFourier]

/-- Every function in `L²(ℝ^d; ℂ)` lies in `H^0(ℝ^d)`. -/
@[simp]
theorem memSobolevHs_zero (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d 0 f := by
  rw [memSobolevHs_iff, esobolevNorm_zero]; exact eNorm_lt_top

/-- At order `s = 0`, `sobolevNorm` equals the `L²` norm `‖f‖`. -/
@[simp]
theorem sobolevNorm_zero (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    sobolevNorm d 0 f = ‖f‖ := by
  rw [sobolevNorm_def, esobolevNorm_zero, toReal_eNorm]

/-- The extended `H^s` norm of the zero function is `0`. -/
@[simp]
theorem esobolevNorm_zero_fun (d : ℕ) (s : ℝ) : esobolevNorm d s 0 = 0 := by
  rw [esobolevNorm_def]
  have hae : (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d 0 : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume] 0 := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with z hz
    simp only [hz, Pi.zero_apply, smul_zero]
  rw [eLpNorm_congr_ae hae, eLpNorm_zero]

/-- The zero function lies in `H^s(ℝ^d)` for all `s : ℝ`. -/
@[simp]
theorem memSobolevHs_zero_fun (d : ℕ) (s : ℝ) : MemSobolevHs d s 0 := by
  rw [memSobolevHs_iff, esobolevNorm_zero_fun]; exact ENNReal.zero_lt_top

/-- The `H^s` norm of the zero function is `0`. -/
@[simp]
theorem sobolevNorm_zero_fun (d : ℕ) (s : ℝ) : sobolevNorm d s 0 = 0 := by
  rw [sobolevNorm_def, esobolevNorm_zero_fun, ENNReal.toReal_zero]

/-- Invariance of `esobolevNorm` under negation. -/
@[simp]
theorem esobolevNorm_neg (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    esobolevNorm d s (-f) = esobolevNorm d s f := by
  rw [esobolevNorm_def, esobolevNorm_def]
  have hae : (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d (-f) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
      -(fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (unitaryFourier d f)] with z hz
    simp only [hz, Pi.neg_apply, smul_neg]
  rw [eLpNorm_congr_ae hae, eLpNorm_neg]

/-- Invariance of `sobolevNorm` under negation. -/
@[simp]
theorem sobolevNorm_neg (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    sobolevNorm d s (-f) = sobolevNorm d s f := by
  rw [sobolevNorm_def, esobolevNorm_neg, ← sobolevNorm_def]

/-- Nonnegativity of `sobolevNorm`. -/
theorem sobolevNorm_nonneg (d : ℕ) (s : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ sobolevNorm d s f :=
  ENNReal.toReal_nonneg

/-- Scaling law for `esobolevNorm` under complex scalar multiplication. -/
theorem esobolevNorm_smul (d : ℕ) (s : ℝ) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    esobolevNorm d s (c • f) = ‖c‖ₑ * esobolevNorm d s f := by
  rw [esobolevNorm_def, esobolevNorm_def]
  have hae : (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d (c • f) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
      c • (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (unitaryFourier d f)] with z hz
    rw [hz, Pi.smul_apply, smul_comm]; rfl
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]

/-- Scaling law for `sobolevNorm` under complex scalar multiplication. -/
theorem sobolevNorm_smul (d : ℕ) (s : ℝ) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    sobolevNorm d s (c • f) = ‖c‖ * sobolevNorm d s f := by
  rw [sobolevNorm_def, esobolevNorm_smul, ENNReal.toReal_mul, toReal_eNorm, ← sobolevNorm_def]

private lemma ae_weight_smul_add {d : ℕ} (s : ℝ)
    (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d (a + b) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
      (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d a : EuclideanSpace ℝ (Fin d) → ℂ) z) +
      (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d b : EuclideanSpace ℝ (Fin d) → ℂ) z) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (unitaryFourier d a) (unitaryFourier d b)] with z hz
  simp only [hz, Pi.add_apply, smul_add]

/-- `H^s(ℝ^d)` is closed under addition. -/
theorem MemSobolevHs.add {d : ℕ} {s : ℝ}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemSobolevHs d s f) (hg : MemSobolevHs d s g) :
    MemSobolevHs d s (f + g) := by
  rw [memSobolevHs_iff_memLp] at hf hg ⊢
  exact (hf.add hg).ae_eq (ae_weight_smul_add s f g).symm

/-- `H^s(ℝ^d)` is closed under negation. -/
theorem MemSobolevHs.neg {d : ℕ} {s : ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f) :
    MemSobolevHs d s (-f) := by
  rw [memSobolevHs_iff, esobolevNorm_neg]; exact hf

/-- `H^s(ℝ^d)` is closed under subtraction. -/
theorem MemSobolevHs.sub {d : ℕ} {s : ℝ}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemSobolevHs d s f) (hg : MemSobolevHs d s g) :
    MemSobolevHs d s (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- `H^s(ℝ^d)` is closed under complex scalar multiplication. -/
theorem MemSobolevHs.smul {d : ℕ} {s : ℝ} (c : ℂ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f) :
    MemSobolevHs d s (c • f) := by
  rw [memSobolevHs_iff, esobolevNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf

private lemma norm_weight_smul_sq (s : ℝ) {E : Type*} [NormedAddCommGroup E] (z : E) (w : ℂ) :
    ‖((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) • w‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ s * ‖w‖ ^ 2 := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
    ← Real.rpow_natCast ((1 + ‖z‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul hpos.le]
  congr 2; ring

/-- For `f ∈ H^s(ℝ^d)`, `(1 + ‖z‖ ^ 2) ^ s * ‖unitaryFourier d f z‖ ^ 2` is integrable and
equals `(sobolevNorm d s f) ^ 2`. -/
theorem sobolevNorm_sq_eq_integral {d : ℕ} {s : ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f) :
    Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ s *
      ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) volume ∧
      (sobolevNorm d s f) ^ 2 =
        ∫ z, (1 + ‖z‖ ^ 2) ^ s *
          ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 := by
  have hmem := (memSobolevHs_iff_memLp d s f).1 hf
  have hint := hmem.integrable_norm_pow two_ne_zero
  simp_rw [norm_weight_smul_sq] at hint
  refine ⟨hint, ?_⟩
  have hnorm : sobolevNorm d s f = ‖hmem.toLp _‖ := by
    rw [sobolevNorm_def, Lp.norm_toLp, esobolevNorm_def]
  rw [hnorm, hmem.norm_toLp_sq]
  exact integral_congr_ae (ae_of_all _ fun z ↦ norm_weight_smul_sq s z _)

/-- Converse characterization of `MemSobolevHs` via integrability of
`(1 + ‖z‖ ^ 2) ^ s * ‖unitaryFourier d f z‖ ^ 2`. -/
theorem memSobolevHs_of_integrable {d : ℕ} {s : ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : Integrable (fun z ↦ (1 + ‖z‖ ^ 2) ^ s *
      ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) volume) :
    MemSobolevHs d s f := by
  rw [memSobolevHs_iff_memLp]
  refine (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_weight_smul_unitaryFourier d s f)).2 ?_
  simpa only [norm_weight_smul_sq] using h

/-- Triangle inequality for `sobolevNorm` on `H^s(ℝ^d)`. -/
theorem sobolevNorm_add_le {d : ℕ} {s : ℝ}
    {a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (ha : MemSobolevHs d s a) (hb : MemSobolevHs d s b) :
    sobolevNorm d s (a + b) ≤ sobolevNorm d s a + sobolevNorm d s b := by
  have htri : esobolevNorm d s (a + b) ≤ esobolevNorm d s a + esobolevNorm d s b := by
    rw [esobolevNorm_def, esobolevNorm_def, esobolevNorm_def,
      eLpNorm_congr_ae (ae_weight_smul_add s a b)]
    exact eLpNorm_add_le one_le_two
  rw [sobolevNorm_def, sobolevNorm_def, sobolevNorm_def, ← ENNReal.toReal_add ha.ne hb.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha.ne, hb.ne⟩) htri

/-- Parallelogram/Young quadratic bound for `sobolevNorm` on sums. -/
theorem sobolevNorm_add_sq_le {d : ℕ} {s : ℝ}
    {a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (ha : MemSobolevHs d s a) (hb : MemSobolevHs d s b) :
    (sobolevNorm d s (a + b)) ^ 2 ≤ 2 * (sobolevNorm d s a) ^ 2 + 2 * (sobolevNorm d s b) ^ 2 := by
  have hle := sobolevNorm_add_le ha hb
  have ha0 := sobolevNorm_nonneg d s a
  have hb0 := sobolevNorm_nonneg d s b
  have hab0 := sobolevNorm_nonneg d s (a + b)
  nlinarith [sq_nonneg (sobolevNorm d s a - sobolevNorm d s b)]

/-- Two-term error splitting bound `(sobolevNorm d s (a - c)) ^ 2 ≤ 2 * ... + 2 * ...`. -/
theorem sobolevNorm_sub_add_sub_sq_le {d : ℕ} {s : ℝ}
    {a b c : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hab : MemSobolevHs d s (a - b)) (hbc : MemSobolevHs d s (b - c)) :
    (sobolevNorm d s (a - c)) ^ 2 ≤
      2 * (sobolevNorm d s (a - b)) ^ 2 + 2 * (sobolevNorm d s (b - c)) ^ 2 := by
  have hsplit : a - c = (a - b) + (b - c) := by abel
  rw [hsplit]; exact sobolevNorm_add_sq_le hab hbc

/-- Monotonicity of `esobolevNorm` in the Sobolev order `s`. -/
theorem esobolevNorm_mono {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    esobolevNorm d s₁ f ≤ esobolevNorm d s₂ f := by
  rw [esobolevNorm_def, esobolevNorm_def]
  refine eLpNorm_mono_eNorm (aestronglyMeasurable_weight_smul_unitaryFourier d s₁ f) fun z ↦ ?_
  simp only [eNorm_smul, Real.eNorm_eq_ofReal_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Monotonicity of `MemSobolevHs`: `H^{s₂}(ℝ^d) ⊆ H^{s₁}(ℝ^d)` for `s₁ ≤ s₂`. -/
theorem MemSobolevHs.mono {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s₂ f) :
    MemSobolevHs d s₁ f :=
  (esobolevNorm_mono hs f).trans_lt hf

/-- Monotonicity of `sobolevNorm` in `s` on `H^{s₂}(ℝ^d)`. -/
theorem sobolevNorm_mono {d : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s₂ f) :
    sobolevNorm d s₁ f ≤ sobolevNorm d s₂ f :=
  ENNReal.toReal_mono hf.ne (esobolevNorm_mono hs f)

/-- For `0 ≤ s` and `f ∈ H^s(ℝ^d)`, `‖f‖ ≤ sobolevNorm d s f`. -/
theorem norm_le_sobolevNorm {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f) :
    ‖f‖ ≤ sobolevNorm d s f := by
  simpa only [sobolevNorm_zero] using sobolevNorm_mono hs hf

/-! #### Bundled Hilbert space `SobolevHs d s` -/

/-- The bundled fractional Sobolev space `H^s(ℝ^d)` of elements of `L²(ℝ^d; ℂ)` satisfying
`MemSobolevHs d s f`. For `s ≥ 0`, it is a complex Hilbert space isometric to `L²(ℝ^d; ℂ)`. -/
@[ext]
structure SobolevHs (d : ℕ) (s : ℝ) where
  /-- The underlying `L²` function. -/
  val : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Membership proof in `H^s(ℝ^d)`. -/
  mem : MemSobolevHs d s val

namespace SobolevHs

variable {d : ℕ} {s : ℝ}

/-- Extensionality via the underlying `L²` function. -/
theorem val_injective (d : ℕ) (s : ℝ) :
    Function.Injective (SobolevHs.val : SobolevHs d s →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  fun _ _ ↦ SobolevHs.ext

/-- Zero element of `SobolevHs d s`. -/
instance : Zero (SobolevHs d s) := ⟨⟨0, memSobolevHs_zero_fun d s⟩⟩

/-- Addition on `SobolevHs d s`. -/
instance : Add (SobolevHs d s) := ⟨fun u v ↦ ⟨u.1 + v.1, u.2.add v.2⟩⟩

/-- Subtraction on `SobolevHs d s`. -/
instance : Sub (SobolevHs d s) := ⟨fun u v ↦ ⟨u.1 - v.1, u.2.sub v.2⟩⟩

/-- Negation on `SobolevHs d s`. -/
instance : Neg (SobolevHs d s) := ⟨fun u ↦ ⟨-u.1, u.2.neg⟩⟩

section SMul

variable {R : Type*} [SMul R ℂ]
  [SMul R (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))]
  [IsScalarTower R ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))]

/-- Scalar multiplication on `SobolevHs d s` induced from `L²(ℝ^d; ℂ)`. -/
instance : SMul R (SobolevHs d s) where
  smul c u := ⟨c • u.1, by rw [← smul_one_smul ℂ c u.1]; exact u.2.smul (c • (1 : ℂ))⟩

/-- Underlying `L²` function of a scalar multiple in `SobolevHs d s`. -/
@[simp] theorem val_smul (c : R) (u : SobolevHs d s) : (c • u).1 = c • u.1 := rfl

end SMul

/-- Underlying `L²` function of `0 : SobolevHs d s`. -/
@[simp] theorem val_zero : (0 : SobolevHs d s).1 = 0 := rfl

/-- Underlying `L²` function of a sum in `SobolevHs d s`. -/
@[simp] theorem val_add (u v : SobolevHs d s) : (u + v).1 = u.1 + v.1 := rfl

/-- Underlying `L²` function of a difference in `SobolevHs d s`. -/
@[simp] theorem val_sub (u v : SobolevHs d s) : (u - v).1 = u.1 - v.1 := rfl

/-- Underlying `L²` function of a negation in `SobolevHs d s`. -/
@[simp] theorem val_neg (u : SobolevHs d s) : (-u).1 = -u.1 := rfl

/-- Additive commutative group structure on `SobolevHs d s`. -/
instance : AddCommGroup (SobolevHs d s) :=
  (val_injective d s).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `SobolevHs d s`. -/
instance : Module ℂ (SobolevHs d s) :=
  (val_injective d s).module ℂ ⟨⟨SobolevHs.val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- The canonical isometric linear embedding of `SobolevHs d s` into `L²(ℝ^d; ℂ)` via Fourier
multiplication by `(1 + ‖z‖ ^ 2) ^ (s / 2)`. -/
def toWeightedLpₗ (d : ℕ) (s : ℝ) :
    SobolevHs d s →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun u := ((memSobolevHs_iff_memLp d s u.1).1 u.2).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [((memSobolevHs_iff_memLp d s (u + v).1).1 (u + v).2).coeFn_toLp,
      Lp.coeFn_add (((memSobolevHs_iff_memLp d s u.1).1 u.2).toLp _)
        (((memSobolevHs_iff_memLp d s v.1).1 v.2).toLp _),
      ((memSobolevHs_iff_memLp d s u.1).1 u.2).coeFn_toLp,
      ((memSobolevHs_iff_memLp d s v.1).1 v.2).coeFn_toLp,
      Lp.coeFn_add (unitaryFourier d u.1) (unitaryFourier d v.1)] with z hz hadd h1 h2 hF
    rw [hz, hadd, Pi.add_apply, h1, h2, val_add, map_add, hF, Pi.add_apply, smul_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [((memSobolevHs_iff_memLp d s (c • u).1).1 (c • u).2).coeFn_toLp,
      Lp.coeFn_smul c (((memSobolevHs_iff_memLp d s u.1).1 u.2).toLp _),
      ((memSobolevHs_iff_memLp d s u.1).1 u.2).coeFn_toLp,
      Lp.coeFn_smul c (unitaryFourier d u.1)] with z hz hsmul h1 hF
    rw [RingHom.id_apply, hz, hsmul, Pi.smul_apply, h1, val_smul, map_smul, hF, Pi.smul_apply,
      smul_comm]

/-- Pointwise a.e. value of `toWeightedLpₗ`. -/
theorem coeFn_toWeightedLpₗ (d : ℕ) (s : ℝ) (u : SobolevHs d s) :
    ⇑(toWeightedLpₗ d s u) =ᵐ[volume]
      fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
        (unitaryFourier d u.1 : EuclideanSpace ℝ (Fin d) → ℂ) z := by
  rw [toWeightedLpₗ]; exact ((memSobolevHs_iff_memLp d s u.1).1 u.2).coeFn_toLp

/-- `toWeightedLpₗ` is injective for every `s : ℝ`. -/
theorem toWeightedLpₗ_injective (d : ℕ) (s : ℝ) : Function.Injective (toWeightedLpₗ d s) := by
  intro u v huv
  apply SobolevHs.ext; apply (unitaryFourier d).injective; apply Lp.ext
  filter_upwards [coeFn_toWeightedLpₗ d s u, coeFn_toWeightedLpₗ d s v] with z hu hv
  have heq : ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d u.1 : EuclideanSpace ℝ (Fin d) → ℂ) z =
      ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d v.1 : EuclideanSpace ℝ (Fin d) → ℂ) z := by rw [← hu, ← hv, huv]
  simp only [Complex.real_smul] at heq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne')
    heq

/-- Normed additive commutative group structure on `SobolevHs d s` induced from `toWeightedLpₗ`. -/
instance : NormedAddCommGroup (SobolevHs d s) :=
  NormedAddCommGroup.induced (SobolevHs d s)
    (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (toWeightedLpₗ d s) (toWeightedLpₗ_injective d s)

/-- The norm on `SobolevHs d s` equals `sobolevNorm d s u.1`. -/
theorem norm_eq_sobolevNorm (u : SobolevHs d s) : ‖u‖ = sobolevNorm d s u.1 := by
  change ‖toWeightedLpₗ d s u‖ = sobolevNorm d s u.1
  rw [toWeightedLpₗ, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, sobolevNorm_def,
    esobolevNorm_def]

/-- Complex inner product space structure on `SobolevHs d s` pulled back along `toWeightedLpₗ`. -/
instance : InnerProductSpace ℂ (SobolevHs d s) where
  inner u v := inner ℂ (toWeightedLpₗ d s u) (toWeightedLpₗ d s v)
  norm_smul_le c u := by
    change ‖toWeightedLpₗ d s (c • u)‖ ≤ ‖c‖ * ‖toWeightedLpₗ d s u‖
    rw [map_smul, norm_smul]
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner (toWeightedLpₗ d s u)
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm _ _
  add_left u v w := by simp [map_add, inner_add_left]
  smul_left u v c := by simp [map_smul, inner_smul_left]

/-- Inner product on `SobolevHs d s` in terms of `toWeightedLpₗ`. -/
theorem inner_eq_inner_toWeightedLpₗ (u v : SobolevHs d s) :
    inner ℂ u v = inner ℂ (toWeightedLpₗ d s u) (toWeightedLpₗ d s v) :=
  rfl

/-- For `0 ≤ s`, `SobolevHs d s` is linearly isometrically equivalent to `L²(ℝ^d; ℂ)`. -/
def toLpₗᵢ (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    SobolevHs d s ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have hw_le (z : EuclideanSpace ℝ (Fin d)) : (1 + ‖z‖ ^ 2) ^ (-s / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ (-s / 2) :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
      fun z ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  have hinv_mem (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      MemLp (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (-s / 2) : ℝ) •
        (g : EuclideanSpace ℝ (Fin d) → ℂ) z) 2 volume :=
    (Lp.memLp g).of_le (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw_le z))
  let invFun : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) → SobolevHs d s :=
    fun g ↦ ⟨unitaryFourierInv d ((hinv_mem g).toLp _), by
      rw [memSobolevHs_iff_memLp]
      refine (Lp.memLp g).ae_eq ?_
      filter_upwards [(hinv_mem g).coeFn_toLp] with z hz
      simp only [unitaryFourier_unitaryFourierInv, hz, smul_smul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)]
      ring_nf; simp⟩
  { toLinearMap := toWeightedLpₗ d s
    invFun := invFun
    left_inv u := by
      apply SobolevHs.ext; apply (unitaryFourier d).injective; apply Lp.ext
      simp only [invFun, unitaryFourier_unitaryFourierInv, LinearMap.toFun_eq_coe]
      filter_upwards [(hinv_mem (toWeightedLpₗ d s u)).coeFn_toLp,
        coeFn_toWeightedLpₗ d s u] with z h1 h2
      rw [h1, h2, smul_smul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)]
      ring_nf; simp
    right_inv g := by
      apply Lp.ext; simp only [LinearMap.toFun_eq_coe]
      filter_upwards [coeFn_toWeightedLpₗ d s (invFun g),
        (hinv_mem g).coeFn_toLp] with z h1 h2
      simp only [invFun, unitaryFourier_unitaryFourierInv] at h1
      rw [h1, h2, smul_smul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)]
      ring_nf; simp
    norm_map' _ := rfl }

/-- Completeness of `SobolevHs d s` for `0 ≤ s`. -/
theorem completeSpace_of_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : CompleteSpace (SobolevHs d s) :=
  (toLpₗᵢ d hs).toIsometryEquiv.completeSpace

/-- Completeness instance on `SobolevHs d s` when `[Fact (0 ≤ s)]` is available. -/
instance [Fact (0 ≤ s)] : CompleteSpace (SobolevHs d s) :=
  completeSpace_of_nonneg Fact.out

end SobolevHs

/-! #### Bridges to `TemperedDistribution.MemSobolev` and `SchwartzMap` -/

/-- For `0 ≤ s` and `f ∈ L²(ℝ^d; ℂ)`, `MemSobolevHs d s f` agrees with
`TemperedDistribution.MemSobolev s 2 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))`. -/
theorem memSobolevHs_iff_memSobolev {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s f ↔
      TemperedDistribution.MemSobolev s 2 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f
  have hgf : 𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = (g : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :=
    Lp.fourier_toTemperedDistribution_eq f
  have hw_cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  have hw_temp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier, hgf, memSobolevHs_iff_memLp]
  constructor
  · intro hfHs
    have hcomp := memLp_comp_smul Real.two_pi_pos.ne' hfHs
    have hqmp_pos := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) Real.two_pi_pos.ne'
    have hg_dil : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g ξ) =ᵐ[volume]
        fun ξ ↦ (Real.sqrt (2 * Real.pi)) ^ d •
          (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi) • ξ) := by
      filter_upwards [hqmp_pos.ae_eq_comp (coeFn_unitaryFourier d f)] with ξ hξ
      simp only [Function.comp_apply, inv_smul_smul₀ Real.two_pi_pos.ne'] at hξ
      rw [hξ, smul_smul, mul_inv_cancel₀
        (pow_ne_zero d (Real.sqrt_pos.2 Real.two_pi_pos).ne'), one_smul]
    have hg_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • g ξ) 2 volume := by
      refine (hcomp.const_smul ((Real.sqrt (2 * Real.pi)) ^ d : ℝ)).of_le
        (hw_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)) ?_
      filter_upwards [hg_dil] with ξ hξ
      rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), hξ, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hle : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (s / 2) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hs zero_le_two)
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
        have h1 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
        nlinarith [sq_nonneg ‖ξ‖]
      rw [mul_left_comm]
      gcongr
    refine ⟨hg_mem.toLp _, ?_⟩
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hg_mem.coeFn_toLp.symm.mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [← hξ, Complex.real_smul]
    rfl
  · rintro ⟨f', hf'⟩
    have hloc : LocallyIntegrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • g ξ) volume :=
      locallyIntegrable_iff.2 fun K hK ↦
        (((Lp.memLp g).locallyIntegrable one_le_two).integrableOn_isCompact hK).continuousOn_smul
          hw_cont.continuousOn hK
    have hae_g : (f' : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • g ξ := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ ?_
      rw [← hf', Lp.smulLeftCLM_toTemperedDistribution_apply hw_temp]; rfl
    have hg_mem : MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • g ξ) 2 volume :=
      (Lp.memLp f').ae_eq hae_g
    have hdil_mem := memLp_comp_smul (inv_ne_zero Real.two_pi_pos.ne') hg_mem
    have hqmp := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
    let c : ℝ := (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) * (2 * Real.pi) ^ s
    have hbound_mem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
        (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
          (((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) • g ((2 * Real.pi)⁻¹ • z))) 2 volume := by
      refine (hdil_mem.const_smul c).of_le
        ((hw_cont.aestronglyMeasurable.smul
          ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hqmp)).const_smul
          ((((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ)))
        (ae_of_all _ fun z ↦ ?_)
      rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hle : (1 + ‖z‖ ^ 2) ^ (s / 2) ≤
          (2 * Real.pi) ^ s * (1 + ‖(2 * Real.pi)⁻¹ • z‖ ^ 2) ^ (s / 2) := by
        have h2pi_sq : (2 * Real.pi) ^ s = ((2 * Real.pi) ^ 2) ^ (s / 2) := by
          rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul Real.two_pi_pos.le]
          congr 1; ring
        rw [h2pi_sq, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hs zero_le_two)
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 Real.two_pi_pos).le]
        have h1 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
        calc 1 + ‖z‖ ^ 2 ≤ (2 * Real.pi) ^ 2 + ‖z‖ ^ 2 := by linarith
          _ = (2 * Real.pi) ^ 2 * (1 + ((2 * Real.pi)⁻¹ * ‖z‖) ^ 2) := by
              field_simp [Real.two_pi_pos.ne']
      calc (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) *
            ((1 + ‖z‖ ^ 2) ^ (s / 2) * ‖g ((2 * Real.pi)⁻¹ • z)‖)
          ≤ (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) *
              (((2 * Real.pi) ^ s * (1 + ‖(2 * Real.pi)⁻¹ • z‖ ^ 2) ^ (s / 2)) *
                ‖g ((2 * Real.pi)⁻¹ • z)‖) := by gcongr
        _ = c * ((1 + ‖(2 * Real.pi)⁻¹ • z‖ ^ 2) ^ (s / 2) * ‖g ((2 * Real.pi)⁻¹ • z)‖) := by
            dsimp only [c]; ring
    refine hbound_mem.ae_eq ?_
    filter_upwards [coeFn_unitaryFourier d f] with z hz
    rw [hz, smul_comm]

/-- Every Schwartz function belongs to `H^s(ℝ^d)` for all `s : ℝ`. -/
theorem memSobolevHs_toLp_schwartz {d : ℕ} (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : MemSobolevHs d s (φ.toLp 2) := by
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  let Fφ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φ
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A Fφ
  have hw_temp : (fun z : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) • ψ z) 2 volume := by
    have hsmul := (SchwartzMap.smulLeftCLM ℂ
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ψ).memLp
      2 volume
    refine hsmul.ae_eq (ae_of_all _ fun z ↦ ?_)
    exact SchwartzMap.smulLeftCLM_apply_apply hw_temp ψ z
  have hae : (fun z ↦ ((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) •
      (unitaryFourier d (φ.toLp 2) : EuclideanSpace ℝ (Fin d) → ℂ) z) =ᵐ[volume]
      fun z ↦ (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ) •
        (((1 + ‖z‖ ^ 2) ^ (s / 2) : ℝ) • ψ z) := by
    have hF : MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (φ.toLp 2) =
        Fφ.toLp 2 := SchwartzMap.toLp_fourier_eq φ
    have hqmp := Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
    have hcoe : ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (φ.toLp 2)) =ᵐ[volume] ⇑Fφ := by rw [hF]; exact Fφ.coeFn_toLp 2 volume
    filter_upwards [coeFn_unitaryFourier d (φ.toLp 2), hqmp.ae_eq_comp hcoe] with z hz hfz
    simp only [Function.comp_apply] at hfz
    rw [hz, hfz, smul_comm]; congr 2
  rw [memSobolevHs_iff_memLp]
  exact (hmem.const_smul (((Real.sqrt (2 * Real.pi)) ^ d : ℝ)⁻¹ : ℝ)).ae_eq hae.symm

/-- Bridge to Mathlib's `BesselPotentialSpace`: for `0 ≤ s`, `f ∈ L²(ℝ^d)` belongs to `H^s(ℝ^d)`
iff `(f : 𝓢'(ℝ^d, ℂ))` arises from an element of `H^{s}(ℝ^d, ℂ)`. -/
theorem memSobolevHs_iff_exists_besselPotentialSpace {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s f ↔
      ∃ g : H^{s}(EuclideanSpace ℝ (Fin d), ℂ),
        g.toDistr = (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  rw [memSobolevHs_iff_memSobolev hs]
  exact ⟨fun hf ↦ ⟨hf.toBesselPotentialSpace, hf.toBesselPotentialSpace_toDistr⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ g.memSobolev_toDistr⟩

end Papers.arxiv_2509_24470

end
