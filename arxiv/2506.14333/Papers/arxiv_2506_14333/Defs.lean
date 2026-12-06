module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Hausdorff-type Operators with Two-variable Kernels: Definitions and Mixed Norms

Formalization of Section 1 definitions and Section 2 weak-agreement and mixed-norm preliminaries
from A. R. Mirotin, *Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue
spaces* (`arXiv:2506.14333v1`).

## Main declarations

* `Papers.arxiv_2506_14333.hausdorffOp` and `Papers.arxiv_2506_14333.hausdorffOneVarOp`:
  Hausdorff-type integral operators with two-variable and one-variable kernels.
* `Papers.arxiv_2506_14333.AgreesWeaklyWith`, `Papers.arxiv_2506_14333.AgreesWeakly`, and
  `Papers.arxiv_2506_14333.AgreesWeaklySelf`: weak agreement of a measurable-indexed family of
  maps `A : Ω → S → S'` with measures `ν` and `ν'` via a positive measurable density factor
  `m : Ω → ℝ`.
* `Papers.arxiv_2506_14333.hausdorffExponentR` and
  `Papers.arxiv_2506_14333.holderTriple_mul_hausdorffExponentR`: the conjugate exponent `r(p, q)`
  and the Hölder triple `(p * r(p, q), q, p)`.
* `Papers.arxiv_2506_14333.hausdorffMixedNorm` and
  `Papers.arxiv_2506_14333.hausdorffOneVarNorm`: mixed norms on two-variable and one-variable
  kernels, their regime evaluations, comparison
  (`Papers.arxiv_2506_14333.hausdorffMixedNorm_le_hausdorffOneVarNorm`), and measurability
  (`Papers.arxiv_2506_14333.measurable_eLpNorm_hausdorffKernel`,
  `Papers.arxiv_2506_14333.measurable_hausdorffMixedNorm_integrand`,
  `Papers.arxiv_2506_14333.aemeasurable_hausdorffMixedNorm_integrand`).
* `Papers.arxiv_2506_14333.agreesWeaklyWith_two_mul_volume` and
  `Papers.arxiv_2506_14333.agreesWeaklySelf_two_mul_volume`: concrete non-vacuity witnesses on
  `(ℝ, volume)`.

## Source correspondence

* Section 1, Definition 1 (`Bdd_Lq_Lp_arXiv.tex:88-95`, Eq. (1) at `Bdd_Lq_Lp_arXiv.tex:90`,
  Eq. (2) at `Bdd_Lq_Lp_arXiv.tex:106`): `hausdorffOp`, `hausdorffOneVarOp`, and linearity lemmas.
* Section 2, Definition 2 (`Bdd_Lq_Lp_arXiv.tex:128-138`, Eq. (3) at `Bdd_Lq_Lp_arXiv.tex:131`):
  `AgreesWeaklyWith`, `AgreesWeakly`, `AgreesWeaklySelf`, and preimage bounds.
* Section 2 (`Bdd_Lq_Lp_arXiv.tex:151-172`, Eq. (5) at `Bdd_Lq_Lp_arXiv.tex:152`):
  `hausdorffExponentR`, `holderTriple_mul_hausdorffExponentR`, `hausdorffMixedNorm`, and
  `hausdorffOneVarNorm`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal

section HausdorffOp

variable {Ω S S' V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A Hausdorff-type integral operator with a two-variable kernel `Φ : Ω → S → ℂ` and mapping
family `A : Ω → S → S'` over a measure space `(Ω, μ)`, acting on functions `f : S' → V` by
`x ↦ ∫ u, Φ u x • f (A u x) ∂μ`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOp (Φ : Ω → S → ℂ) (A : Ω → S → S')
    (μ : Measure Ω) (f : S' → V) (x : S) : V :=
  ∫ u, Φ u x • f (A u x) ∂μ

/-- Function-level defining equation for `hausdorffOp`. -/
theorem hausdorffOp_def (Φ : Ω → S → ℂ) (A : Ω → S → S') (μ : Measure Ω)
    (f : S' → V) :
    hausdorffOp Φ A μ f = fun x ↦ ∫ u, Φ u x • f (A u x) ∂μ := by
  rfl

/-- Pointwise evaluation of `hausdorffOp` as a Bochner integral. -/
@[simp]
theorem hausdorffOp_apply (Φ : Ω → S → ℂ) (A : Ω → S → S') (μ : Measure Ω)
    (f : S' → V) (x : S) :
    hausdorffOp Φ A μ f x = ∫ u, Φ u x • f (A u x) ∂μ := by
  rfl

/-- A Hausdorff-type integral operator with a one-variable kernel `Φ : Ω → ℂ` and mapping family
`A : Ω → S → S'` over `(Ω, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOneVarOp (Φ : Ω → ℂ) (A : Ω → S → S')
    (μ : Measure Ω) (f : S' → V) (x : S) : V :=
  hausdorffOp (fun u _ ↦ Φ u) A μ f x

/-- Function-level defining equation for `hausdorffOneVarOp`. -/
theorem hausdorffOneVarOp_def (Φ : Ω → ℂ) (A : Ω → S → S') (μ : Measure Ω)
    (f : S' → V) :
    hausdorffOneVarOp Φ A μ f = hausdorffOp (fun u _ ↦ Φ u) A μ f := by
  rfl

/-- Identification of `hausdorffOneVarOp` as a specialization of `hausdorffOp` at each point. -/
theorem hausdorffOneVarOp_eq_hausdorffOp (Φ : Ω → ℂ) (A : Ω → S → S')
    (μ : Measure Ω) (f : S' → V) (x : S) :
    hausdorffOneVarOp Φ A μ f x = hausdorffOp (fun u _ ↦ Φ u) A μ f x := by
  rfl

/-- Pointwise evaluation of `hausdorffOneVarOp` as a Bochner integral. -/
@[simp]
theorem hausdorffOneVarOp_apply (Φ : Ω → ℂ) (A : Ω → S → S') (μ : Measure Ω)
    (f : S' → V) (x : S) :
    hausdorffOneVarOp Φ A μ f x = ∫ u, Φ u • f (A u x) ∂μ := by
  rfl

/-- Homogeneity of `hausdorffOp` with respect to complex scalar multiplication on `f`. -/
theorem hausdorffOp_const_smul (Φ : Ω → S → ℂ) (A : Ω → S → S') (μ : Measure Ω)
    (c : ℂ) (f : S' → V) (x : S) :
    hausdorffOp Φ A μ (c • f) x = c • hausdorffOp Φ A μ f x := by
  simp only [hausdorffOp_apply, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Additivity of `hausdorffOp` on sums of functions whose weighted slices are integrable. -/
theorem hausdorffOp_add {Φ : Ω → S → ℂ} {A : Ω → S → S'} {μ : Measure Ω}
    {f g : S' → V} {x : S}
    (hf : Integrable (fun u ↦ Φ u x • f (A u x)) μ)
    (hg : Integrable (fun u ↦ Φ u x • g (A u x)) μ) :
    hausdorffOp Φ A μ (f + g) x = hausdorffOp Φ A μ f x + hausdorffOp Φ A μ g x := by
  simp only [hausdorffOp_apply, Pi.add_apply, smul_add, integral_add hf hg]

end HausdorffOp

section AgreesWeakly

variable {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']

/-- A family of maps `A : Ω → S → S'` agrees weakly with measures `ν` and `ν'` with density
function `m : Ω → ℝ` if `m` is measurable and everywhere positive, and for every `u : Ω` and every
measurable set `E : Set S'` of finite `ν'`-measure, `A u ⁻¹' E` is measurable and satisfies
`ν (A u ⁻¹' E) ≤ ENNReal.ofReal (m u)⁻¹ * ν' E`. -/
@[nolint defsWithUnderscore]
def AgreesWeaklyWith (A : Ω → S → S') (_μ : Measure Ω) (ν : Measure S) (ν' : Measure S')
    (m : Ω → ℝ) : Prop :=
  Measurable m ∧ (∀ u, 0 < m u) ∧
    ∀ (u : Ω) (E : Set S'), MeasurableSet E → ν' E < ⊤ →
      MeasurableSet (A u ⁻¹' E) ∧ ν (A u ⁻¹' E) ≤ ENNReal.ofReal (m u)⁻¹ * ν' E

/-- Defining equivalence for `AgreesWeaklyWith`. -/
@[grind =]
theorem agreesWeaklyWith_iff (A : Ω → S → S') (μ : Measure Ω) (ν : Measure S) (ν' : Measure S')
    (m : Ω → ℝ) :
    AgreesWeaklyWith A μ ν ν' m ↔
      Measurable m ∧ (∀ u, 0 < m u) ∧
        ∀ (u : Ω) (E : Set S'), MeasurableSet E → ν' E < ⊤ →
          MeasurableSet (A u ⁻¹' E) ∧ ν (A u ⁻¹' E) ≤ ENNReal.ofReal (m u)⁻¹ * ν' E := by
  exact Iff.rfl

/-- Equality form of the defining predicate for `AgreesWeaklyWith`. -/
theorem agreesWeaklyWith_def (A : Ω → S → S') (μ : Measure Ω) (ν : Measure S) (ν' : Measure S')
    (m : Ω → ℝ) :
    AgreesWeaklyWith A μ ν ν' m =
      (Measurable m ∧ (∀ u, 0 < m u) ∧
        ∀ (u : Ω) (E : Set S'), MeasurableSet E → ν' E < ⊤ →
          MeasurableSet (A u ⁻¹' E) ∧ ν (A u ⁻¹' E) ≤ ENNReal.ofReal (m u)⁻¹ * ν' E) := by
  rfl

/-- A family of maps `A : Ω → S → S'` agrees weakly with measures `ν` and `ν'` if there exists a
positive measurable function `m : Ω → ℝ` witnessing `AgreesWeaklyWith A μ ν ν' m`. -/
@[nolint defsWithUnderscore]
def AgreesWeakly (A : Ω → S → S') (μ : Measure Ω) (ν : Measure S) (ν' : Measure S') : Prop :=
  ∃ m, AgreesWeaklyWith A μ ν ν' m

/-- Defining equivalence for `AgreesWeakly`. -/
theorem agreesWeakly_def (A : Ω → S → S') (μ : Measure Ω) (ν : Measure S) (ν' : Measure S') :
    AgreesWeakly A μ ν ν' ↔ ∃ m, AgreesWeaklyWith A μ ν ν' m := by
  exact Iff.rfl

/-- A family of self-maps `A : Ω → S → S` agrees weakly with a single measure `ν` on `S`. -/
@[nolint defsWithUnderscore]
abbrev AgreesWeaklySelf (A : Ω → S → S) (μ : Measure Ω) (ν : Measure S) : Prop :=
  AgreesWeakly A μ ν ν

/-- Defining equivalence for `AgreesWeaklySelf`. -/
theorem agreesWeaklySelf_def (A : Ω → S → S) (μ : Measure Ω) (ν : Measure S) :
    AgreesWeaklySelf A μ ν ↔ AgreesWeakly A μ ν ν := by
  exact Iff.rfl

namespace AgreesWeaklyWith

variable {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ}

/-- The witnessing function `m` is measurable. -/
theorem measurable (h : AgreesWeaklyWith A μ ν ν' m) : Measurable m :=
  h.1

/-- The witnessing function `m` is everywhere strictly positive. -/
theorem pos (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) : 0 < m u :=
  h.2.1 u

/-- The preimage under `A u` of any measurable set of finite `ν'`-measure is measurable. -/
theorem measurable_preimage (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {E : Set S'}
    (hE : MeasurableSet E) (hE_fin : ν' E < ⊤) :
    MeasurableSet (A u ⁻¹' E) :=
  (h.2.2 u E hE hE_fin).1

/-- The `ν`-measure of the preimage under `A u` of a measurable set of finite `ν'`-measure is
bounded by `ENNReal.ofReal (m u)⁻¹ * ν' E`. -/
theorem measure_preimage_le (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {E : Set S'}
    (hE : MeasurableSet E) (hE_fin : ν' E < ⊤) :
    ν (A u ⁻¹' E) ≤ ENNReal.ofReal (m u)⁻¹ * ν' E :=
  (h.2.2 u E hE hE_fin).2

/-- Preimages under `A u` of `ν'`-null sets are `ν`-null, without requiring `E` to be
measurable. -/
theorem measure_preimage_eq_zero (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {E : Set S'}
    (hE : ν' E = 0) :
    ν (A u ⁻¹' E) = 0 := by
  obtain ⟨E', hE'_sub, hE'_meas, hE'_zero⟩ := exists_measurable_superset_of_null hE
  have hlt : ν' E' < ⊤ := by simp [hE'_zero]
  have hle : ν (A u ⁻¹' E) ≤ ν (A u ⁻¹' E') := measure_mono (Set.preimage_mono hE'_sub)
  have hle' : ν (A u ⁻¹' E') ≤ 0 := by
    simpa [hE'_zero] using h.measure_preimage_le u hE'_meas hlt
  exact le_antisymm (hle.trans hle') zero_le

/-- A weakly agreeing map `A u` that is measurable is quasi-measure-preserving from `ν` to `ν'`. -/
theorem quasiMeasurePreserving (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω)
    (hA : Measurable (A u)) :
    QuasiMeasurePreserving (A u) ν ν' :=
  ⟨hA.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ by
    rw [Measure.map_apply hA hE]
    exact h.measure_preimage_eq_zero u hE0⟩

/-- Witnessed weak agreement implies `AgreesWeakly`. -/
theorem agreesWeakly (h : AgreesWeaklyWith A μ ν ν' m) : AgreesWeakly A μ ν ν' :=
  ⟨m, h⟩

end AgreesWeaklyWith

end AgreesWeakly

section ExponentAndNorms

/-- The auxiliary exponent `r(p, q)` used in the mixed-norm bound: `1` if `q = ∞`, `∞` if
`p = q ≠ ∞`, and `ENNReal.ofReal (q.toReal / (q.toReal - p.toReal))` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffExponentR (p q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then 1
  else if p = q then ∞
  else ENNReal.ofReal (q.toReal / (q.toReal - p.toReal))

/-- Defining formula for `hausdorffExponentR`. -/
theorem hausdorffExponentR_def (p q : ℝ≥0∞) :
    hausdorffExponentR p q =
      if q = ∞ then 1
      else if p = q then ∞
      else ENNReal.ofReal (q.toReal / (q.toReal - p.toReal)) := by
  rfl

/-- Evaluation of `hausdorffExponentR` at `q = ∞`. -/
@[simp]
theorem hausdorffExponentR_top (p : ℝ≥0∞) : hausdorffExponentR p ∞ = 1 := by
  simp [hausdorffExponentR]

/-- Evaluation of `hausdorffExponentR` on the finite diagonal `p = q < ∞`. -/
@[simp]
theorem hausdorffExponentR_self {p : ℝ≥0∞} (hp : p ≠ ∞) : hausdorffExponentR p p = ∞ := by
  simp [hausdorffExponentR, hp]

/-- Evaluation of `hausdorffExponentR` in the strict finite regime `p < q < ∞`. -/
theorem hausdorffExponentR_of_lt {p q : ℝ≥0∞} (hpq : p < q) (hq : q ≠ ∞) :
    hausdorffExponentR p q = ENNReal.ofReal (q.toReal / (q.toReal - p.toReal)) := by
  simp [hausdorffExponentR, hq, hpq.ne]

/-- Whenever `p ≤ q`, the auxiliary exponent `hausdorffExponentR p q` is at least `1`. -/
theorem one_le_hausdorffExponentR {p q : ℝ≥0∞} (hpq : p ≤ q) :
    1 ≤ hausdorffExponentR p q := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simp
  rcases hpq.eq_or_lt with rfl | hlt
  · simp [hq]
  · rw [hausdorffExponentR_of_lt hlt hq, ← ENNReal.ofReal_one]
    have hp : p ≠ ∞ := (hlt.trans_le le_top).ne
    have hlt_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hlt
    have hdiff_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hlt_real
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hdiff_pos, one_mul]
    linarith [ENNReal.toReal_nonneg (a := p)]

/-- The exponents `(p * hausdorffExponentR p q, q, p)` form a Hölder triple whenever `1 ≤ p ≤ q`
and `p ≠ ∞`. -/
theorem holderTriple_mul_hausdorffExponentR {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hptop : p ≠ ∞) :
    ENNReal.HolderTriple (p * hausdorffExponentR p q) q p := by
  refine ⟨?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne q ∞ with rfl | hq
  · simp
  rcases hpq.eq_or_lt with rfl | hlt
  · simp [hptop, hp0]
  · rw [hausdorffExponentR_of_lt hlt hq]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' hq
    have hlt_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq hlt
    have hdiff_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hlt_real
    have hr_pos : 0 < q.toReal / (q.toReal - p.toReal) := div_pos hq_pos hdiff_pos
    have hpr_pos : 0 < p.toReal * (q.toReal / (q.toReal - p.toReal)) := mul_pos hp_pos hr_pos
    calc
      (p * ENNReal.ofReal (q.toReal / (q.toReal - p.toReal)))⁻¹ + q⁻¹
          = (ENNReal.ofReal p.toReal * ENNReal.ofReal (q.toReal / (q.toReal - p.toReal)))⁻¹ +
              (ENNReal.ofReal q.toReal)⁻¹ := by
            rw [ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hq]
      _ = (ENNReal.ofReal (p.toReal * (q.toReal / (q.toReal - p.toReal))))⁻¹ +
            (ENNReal.ofReal q.toReal)⁻¹ := by
            rw [ENNReal.ofReal_mul hp_pos.le]
      _ = ENNReal.ofReal ((p.toReal * (q.toReal / (q.toReal - p.toReal)))⁻¹ + q.toReal⁻¹) := by
            rw [← ENNReal.ofReal_inv_of_pos hpr_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
              ← ENNReal.ofReal_add (inv_nonneg.mpr hpr_pos.le) (inv_nonneg.mpr hq_pos.le)]
      _ = ENNReal.ofReal p.toReal⁻¹ := by
            congr 1
            field_simp [hp_pos.ne', hq_pos.ne', hdiff_pos.ne']
            ring
      _ = p⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hptop]

/-- Mixed norm `‖Φ‖_{μ, ν, m}^{(p, q)}` of a two-variable kernel `Φ : Ω → S → ℂ` with respect to
measures `μ`, `ν` and weight function `m : Ω → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffMixedNorm {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (Φ : Ω → S → ℂ) (μ : Measure Ω) (ν : Measure S) (m : Ω → ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ ∧ q = ∞ then eLpNormEssSup (fun x ↦ ∫⁻ u, ‖Φ u x‖ₑ ∂μ) ν
  else if q = ∞ then ∫⁻ u, eLpNorm (Φ u) p ν ∂μ
  else ∫⁻ u, eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
    ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ∂μ

section MixedNorm

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (Φ : Ω → S → ℂ) (μ : Measure Ω)
  (ν : Measure S) (m : Ω → ℝ)

/-- Defining formula for `hausdorffMixedNorm`. -/
theorem hausdorffMixedNorm_def (p q : ℝ≥0∞) :
    hausdorffMixedNorm Φ μ ν m p q =
      if p = ∞ ∧ q = ∞ then eLpNormEssSup (fun x ↦ ∫⁻ u, ‖Φ u x‖ₑ ∂μ) ν
      else if q = ∞ then ∫⁻ u, eLpNorm (Φ u) p ν ∂μ
      else ∫⁻ u, eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
        ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ∂μ := by
  rfl

/-- Evaluation of `hausdorffMixedNorm` for finite `q ≠ ∞`. -/
theorem hausdorffMixedNorm_of_ne_top {p q : ℝ≥0∞} (hq : q ≠ ∞) :
    hausdorffMixedNorm Φ μ ν m p q =
      ∫⁻ u, eLpNorm (Φ u) (p * hausdorffExponentR p q) ν *
        ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ∂μ := by
  simp [hausdorffMixedNorm, hq]

/-- Evaluation of `hausdorffMixedNorm` in the strict finite regime `p < q < ∞`. -/
theorem hausdorffMixedNorm_of_lt {p q : ℝ≥0∞} (hpq : p < q) (hq : q ≠ ∞) :
    hausdorffMixedNorm Φ μ ν m p q =
      ∫⁻ u, eLpNorm (Φ u) (p * ENNReal.ofReal (q.toReal / (q.toReal - p.toReal))) ν *
        ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ∂μ := by
  rw [hausdorffMixedNorm_of_ne_top Φ μ ν m hq, hausdorffExponentR_of_lt hpq hq]

/-- Evaluation of `hausdorffMixedNorm` on the positive finite diagonal `p = q` (`p ≠ 0`,
`p ≠ ∞`). -/
theorem hausdorffMixedNorm_self {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    hausdorffMixedNorm Φ μ ν m p p =
      ∫⁻ u, eLpNorm (Φ u) ∞ ν * ENNReal.ofReal (m u ^ (-(1 / p.toReal))) ∂μ := by
  rw [hausdorffMixedNorm_of_ne_top Φ μ ν m hp, hausdorffExponentR_self hp, ENNReal.mul_top hp0]

/-- Evaluation of `hausdorffMixedNorm` when `q = ∞` and `p ≠ ∞`. -/
theorem hausdorffMixedNorm_top_right {p : ℝ≥0∞} (hp : p ≠ ∞) :
    hausdorffMixedNorm Φ μ ν m p ∞ = ∫⁻ u, eLpNorm (Φ u) p ν ∂μ := by
  simp [hausdorffMixedNorm, hp]

/-- Evaluation of `hausdorffMixedNorm` at `(∞, ∞)`. -/
@[simp]
theorem hausdorffMixedNorm_top_top :
    hausdorffMixedNorm Φ μ ν m ∞ ∞ = eLpNormEssSup (fun x ↦ ∫⁻ u, ‖Φ u x‖ₑ ∂μ) ν := by
  simp [hausdorffMixedNorm]

end MixedNorm

/-- Weighted norm `‖φ‖_{m, μ}^{(p)}` of a one-variable kernel `φ : Ω → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffOneVarNorm {Ω : Type*} [MeasurableSpace Ω] (φ : Ω → ℂ)
    (μ : Measure Ω) (m : Ω → ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ∫⁻ u, ‖φ u‖ₑ ∂μ
  else ∫⁻ u, ‖φ u‖ₑ * ENNReal.ofReal (m u ^ (-(1 / p.toReal))) ∂μ

section OneVarNorm

variable {Ω : Type*} [MeasurableSpace Ω] (φ : Ω → ℂ) (μ : Measure Ω) (m : Ω → ℝ)

/-- Defining formula for `hausdorffOneVarNorm`. -/
theorem hausdorffOneVarNorm_def (p : ℝ≥0∞) :
    hausdorffOneVarNorm φ μ m p =
      if p = ∞ then ∫⁻ u, ‖φ u‖ₑ ∂μ
      else ∫⁻ u, ‖φ u‖ₑ * ENNReal.ofReal (m u ^ (-(1 / p.toReal))) ∂μ := by
  rfl

/-- Evaluation of `hausdorffOneVarNorm` at `p = ∞`. -/
@[simp]
theorem hausdorffOneVarNorm_top :
    hausdorffOneVarNorm φ μ m ∞ = ∫⁻ u, ‖φ u‖ₑ ∂μ := by
  simp [hausdorffOneVarNorm]

/-- Evaluation of `hausdorffOneVarNorm` for `p ≠ ∞`. -/
theorem hausdorffOneVarNorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) :
    hausdorffOneVarNorm φ μ m p =
      ∫⁻ u, ‖φ u‖ₑ * ENNReal.ofReal (m u ^ (-(1 / p.toReal))) ∂μ := by
  simp [hausdorffOneVarNorm, hp]

end OneVarNorm

/-- Pointwise dominance of a two-variable kernel `Φ` by a one-variable kernel `φ` (with
`μ`-a.e. strongly measurable sections) implies the mixed-norm bound
`hausdorffMixedNorm Φ μ ν m p p ≤ hausdorffOneVarNorm φ μ m p` for `1 ≤ p < ∞`. -/
theorem hausdorffMixedNorm_le_hausdorffOneVarNorm {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (Φ : Ω → S → ℂ) (φ : Ω → ℂ) (μ : Measure Ω) (ν : Measure S)
    (m : Ω → ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hΦ : ∀ᵐ u ∂μ, AEStronglyMeasurable (Φ u) ν)
    (hbound : ∀ᵐ u ∂μ, ∀ x, ‖Φ u x‖ ≤ ‖φ u‖) :
    hausdorffMixedNorm Φ μ ν m p p ≤ hausdorffOneVarNorm φ μ m p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [hausdorffMixedNorm_self Φ μ ν m hp0 hptop, hausdorffOneVarNorm_of_ne_top φ μ m hptop]
  refine lintegral_mono_ae ?_
  filter_upwards [hΦ, hbound] with u hΦu hbu
  gcongr
  rw [eLpNorm_exponent_top hΦu]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    coe_nnNorm, coe_nnNorm]
  exact hbu x

/-- Specialization of `hausdorffMixedNorm_le_hausdorffOneVarNorm` to a one-variable kernel. -/
theorem hausdorffMixedNorm_oneVar_le_hausdorffOneVarNorm {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (φ : Ω → ℂ) (μ : Measure Ω) (ν : Measure S) (m : Ω → ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
    hausdorffMixedNorm (fun u _ ↦ φ u) μ ν m p p ≤ hausdorffOneVarNorm φ μ m p :=
  hausdorffMixedNorm_le_hausdorffOneVarNorm (fun u _ ↦ φ u) φ μ ν m hp1 hptop
    (.of_forall fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ _ ↦ le_rfl)

/-- For a jointly measurable kernel `Φ : Ω → S → ℂ` and an s-finite measure `ν`, the map
`u ↦ eLpNorm (Φ u) p ν` is measurable for every exponent `p : ℝ≥0∞`. -/
theorem measurable_eLpNorm_hausdorffKernel {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ν : Measure S} [SFinite ν] {Φ : Ω → S → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    (p : ℝ≥0∞) :
    Measurable fun u ↦ eLpNorm (Φ u) p ν := by
  have hg : Measurable fun z : Ω × S ↦ ‖Φ z.1 z.2‖ₑ := hΦ.eNorm
  have hm := hg.eLpNorm_prod_right (p := p) (ν := ν)
  have heq : (fun u ↦ eLpNorm (Φ u) p ν) = fun u ↦ eLpNorm (fun x ↦ ‖Φ u x‖ₑ) p ν := by
    ext u
    have hΦu : AEStronglyMeasurable (Φ u) ν :=
      (hΦ.comp measurable_prodMk_left).aestronglyMeasurable
    exact (eLpNorm_eNorm (Φ u) hΦu).symm
  rwa [heq]

/-- For a jointly measurable kernel `Φ : Ω → S → ℂ`, a measurable function `m : Ω → ℝ`, and an
s-finite measure `ν`, the integrand defining `hausdorffMixedNorm` in the finite-`q` regime is
measurable. -/
theorem measurable_hausdorffMixedNorm_integrand {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {ν : Measure S} [SFinite ν] {Φ : Ω → S → ℂ}
    (hΦ : Measurable (Function.uncurry Φ)) {m : Ω → ℝ} (hm : Measurable m) (p q : ℝ≥0∞) :
    Measurable fun u ↦
      eLpNorm (Φ u) (p * hausdorffExponentR p q) ν * ENNReal.ofReal (m u ^ (-(1 / q.toReal))) :=
  (measurable_eLpNorm_hausdorffKernel hΦ (p * hausdorffExponentR p q)).mul
    (ENNReal.measurable_ofReal.comp (hm.pow_const _))

/-- For an almost-everywhere strongly measurable kernel `Φ : Ω × S → ℂ` on `μ ⊗ ν`, a measurable
function `m : Ω → ℝ`, and an s-finite measure `ν`, the integrand defining `hausdorffMixedNorm` in
the finite-`q` regime is `μ`-a.e. measurable. -/
theorem aemeasurable_hausdorffMixedNorm_integrand {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {ν : Measure S} [SFinite ν] {Φ : Ω → S → ℂ}
    (hΦ : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod ν)) {m : Ω → ℝ}
    (hm : Measurable m) (p q : ℝ≥0∞) :
    AEMeasurable (fun u ↦
      eLpNorm (Φ u) (p * hausdorffExponentR p q) ν * ENNReal.ofReal (m u ^ (-(1 / q.toReal)))) μ :=
  (hΦ.eLpNorm_prod_right (p := p * hausdorffExponentR p q) (ν := ν)).aemeasurable.mul
    (ENNReal.measurable_ofReal.comp (hm.pow_const _)).aemeasurable

end ExponentAndNorms

section Witness

/-- Non-vacuity witness for `AgreesWeaklyWith` on `(ℝ, volume)`: the dilation family
`A u x = 2 * x` agrees weakly with `volume` on `ℝ` with density factor `m u = 2`. -/
theorem agreesWeaklyWith_two_mul_volume :
    AgreesWeaklyWith (fun (_ : ℝ) (x : ℝ) ↦ 2 * x) volume volume volume (fun _ ↦ 2) := by
  refine ⟨measurable_const, fun _ ↦ by norm_num, fun _ E hE _ ↦ ?_⟩
  refine ⟨hE.preimage (measurable_const_mul 2), ?_⟩
  rw [Real.volume_preimage_mul_left (by norm_num) E,
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]

/-- Non-vacuity witness for `AgreesWeaklySelf` on `(ℝ, volume)`. -/
theorem agreesWeaklySelf_two_mul_volume :
    AgreesWeaklySelf (fun (_ : ℝ) (x : ℝ) ↦ 2 * x) volume volume :=
  agreesWeaklyWith_two_mul_volume.agreesWeakly

end Witness

end Papers.arxiv_2506_14333
