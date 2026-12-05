module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Core Definitions and Foundational Bridges for `arXiv:2505.19160`

Shared classes, operators, canonical harmonic decomposition bridges, Taylor coefficient relations,
and univalence prerequisites for Raju Biswas, *"On certain subclasses of analytic and harmonic
mappings"* (`arXiv:2505.19160`).

## Main declarations

* `IsNormalizedHarmonic`, `IsNormalizedHarmonicZero`, `harmonicAnalyticPart`,
  `harmonicCoAnalyticPart`: the normalized harmonic mapping classes $\mathcal{H}$ and
  $\mathcal{H}^0$ on `Metric.ball (0 : ℂ) 1` together with their unique canonical analytic and
  co-analytic parts $f = h + \overline{g}$ normalized by $g(0) = 0$.
* `alphaDiffOp`, `IsClassD`, `IsClassDH0`, `IsClassBH0`, `IsClassB`, `IsClassP`: the operator
  $(1 - \alpha)\phi'(z) + \alpha z \phi''(z)$ and the analytic/harmonic subclasses
  $\mathcal{D}(\alpha, M)$, $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$,
  $\mathcal{B}_{\mathcal{H}}^0(M)$, $\mathcal{B}(M)$, and $\mathcal{P}(M)$.
* `caratheodoryOfClassP`, `IsClassP.isNormalizedCaratheodory_caratheodoryOfClassP`,
  `IsClassP.isNoshiroWarschawski`, `IsClassP.isSchlicht`: the Carathéodory correspondence
  $p(z) = 1 + z f''(z)/M$, coefficient identities $a_2 = M c_1 / 2$, $a_3 = M c_2 / 6$,
  $a_4 = M c_3 / 12$, and the Ali–Ponnusamy–Singh univalence theorem $\mathcal{P}(M) \subset
  \mathcal{R} \subset \mathcal{S}$ for $0 < M \le 1 / \log 4$.
* Positive and negative non-vacuity witnesses for `IsClassDH0` and `IsClassP`.

## Source correspondence

Corresponds to Section 1 and early Section 2/5 setup of `Biswas.tex`
(`arXiv:2505.19160`, submitted 2025-05-25):
* Lines 85–90, (\ref{re1}): `IsNormalizedHarmonic`, `IsNormalizedHarmonicZero`,
  `harmonicAnalyticPart`, `harmonicCoAnalyticPart`.
* Lines 113–125, (\ref{k1}): `IsClassBH0`, `IsClassP`, `IsClassB`, `IsClassDH0`,
  `isClassDH0_one_iff_isClassBH0`, `IsClassP.isSchlicht`.
* Lines 148–149: `alphaDiffOp`, `IsClassD`, `isClassD_one_iff_isClassB`.
* Lines 357–363, (\ref{e1}), (\ref{e2}): `caratheodoryOfClassP`,
  `IsClassP.isNormalizedCaratheodory_caratheodoryOfClassP`, `IsClassP.taylorCoeffZero_two_eq`,
  `IsClassP.taylorCoeffZero_three_eq`, `IsClassP.taylorCoeffZero_four_eq`,
  `IsClassP.exists_rotateNormalized_taylorCoeffZero_one_nonneg`.

## Formalization Notes

None in this module (Section 1 Abstract line 73 writes `+` in place of `-` in the defining
inequality of $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$, whereas the body definition on line 124 and
all Section 2 statements and proofs use `-`).
-/

public section

namespace Papers.arxiv_2505_19160

open Complex Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Taylor coefficients of derivatives on the unit disk -/

section TaylorDerivatives

/-- Differentiating termwise: the `n`-th Taylor coefficient of `deriv f` at `0` equals
`(n + 1) * taylorCoeffZero f (n + 1)`. -/
theorem taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

/-- Second derivative Taylor coefficient: the `n`-th Taylor coefficient of `deriv (deriv f)` at
`0` equals `(n + 1) * (n + 2) * taylorCoeffZero f (n + 2)`. -/
theorem taylorCoeffZero_deriv_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv (deriv f)) n =
      ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) := by
  rw [taylorCoeffZero_deriv (deriv f) n, taylorCoeffZero_deriv f (n + 1)]
  ring

/-- Convergent Taylor series of `deriv f` on `Metric.ball (0 : ℂ) 1` in terms of
`taylorCoeffZero f`. -/
theorem hasSum_deriv_taylorCoeffZero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n) (deriv f z) :=
  (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_deriv f n]

/-- Convergent Taylor series of `deriv (deriv f)` on `Metric.ball (0 : ℂ) 1` in terms of
`taylorCoeffZero f`. -/
theorem hasSum_deriv_deriv_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ n)
      (deriv (deriv f) z) :=
  (hasSum_taylorCoeffZero_mul_pow ((hf.deriv isOpen_ball).deriv isOpen_ball) hz).congr_fun
    fun n ↦ by rw [taylorCoeffZero_deriv_deriv f n]

/-- Taylor coefficient of `z ↦ z * φ z` at `n + 1`. -/
theorem taylorCoeffZero_mul_id_succ {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * φ z) (n + 1) = taylorCoeffZero φ n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero φ m
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) (n + 1)
  have hsum := (hasSum_taylorCoeffZero_mul_pow hφ hz).mul_left z
  have hsum' : HasSum (fun m : ℕ ↦ a (m + 1) * z ^ (m + 1)) (z * φ z) :=
    hsum.congr_fun fun m ↦ by simp [a, pow_succ]; ring
  exact (hasSum_nat_add_iff' (f := fun k : ℕ ↦ a k * z ^ k) 1).mp (by simpa [a] using hsum')

end TaylorDerivatives

/-! ### Normalized harmonic classes $\mathcal{H}$ and $\mathcal{H}^0$ -/

section HarmonicClasses

/-- The normalized harmonic class $\mathcal{H}$ of planar harmonic functions on
`Metric.ball (0 : ℂ) 1` satisfying `f 0 = 0` and `planarWirtingerDeriv f 0 = 1`. -/
def IsNormalizedHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (Metric.ball 0 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1

/-- Definitional characterization of `IsNormalizedHarmonic`. -/
@[simp, grind =]
theorem isNormalizedHarmonic_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      HarmonicOnNhd f (Metric.ball 0 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := Iff.rfl

/-- The normalized harmonic subclass $\mathcal{H}^0$ of functions `f ∈ \mathcal{H}` with vanishing
co-analytic derivative at the origin (`planarWirtingerDerivBar f 0 = 0`, i.e., `g'(0) = 0`). -/
def IsNormalizedHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧ planarWirtingerDerivBar f 0 = 0

/-- Definitional characterization of `IsNormalizedHarmonicZero`. -/
@[simp, grind =]
theorem isNormalizedHarmonicZero_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔
      IsNormalizedHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

private noncomputable def chooseHarmonicParts (f : ℂ → ℂ)
    (hf : HarmonicOnNhd f (Metric.ball 0 1)) : (ℂ → ℂ) × (ℂ → ℂ) :=
  let h := Classical.choose (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf)
  let g := Classical.choose
    (Classical.choose_spec (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf))
  (h, g)

private lemma chooseHarmonicParts_spec {f : ℂ → ℂ} (hf : HarmonicOnNhd f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (chooseHarmonicParts f hf).1 (Metric.ball 0 1) ∧
      AnalyticOnNhd ℂ (chooseHarmonicParts f hf).2 (Metric.ball 0 1) ∧
      (chooseHarmonicParts f hf).2 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = (chooseHarmonicParts f hf).1 z + conj ((chooseHarmonicParts f hf).2 z) := by
  exact Classical.choose_spec
    (Classical.choose_spec (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf))

private noncomputable def canonicalDecompPair (f : ℂ → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) := by
  classical
  exact if hf : HarmonicOnNhd f (Metric.ball 0 1) then chooseHarmonicParts f hf else (0, 0)

/-- The canonical analytic part `h` in the decomposition `f = h + conj g` on `Metric.ball (0 : ℂ) 1`
normalized by `g 0 = 0`. Defaults to `0` when `f` is not harmonic on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicAnalyticPart (f : ℂ → ℂ) : ℂ → ℂ :=
  (canonicalDecompPair f).1

/-- The canonical co-analytic part `g` in the decomposition `f = h + conj g` on
`Metric.ball (0 : ℂ) 1` normalized by `g 0 = 0`. Defaults to `0` when `f` is not harmonic on
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicCoAnalyticPart (f : ℂ → ℂ) : ℂ → ℂ :=
  (canonicalDecompPair f).2

/-- Specification of the canonical analytic and co-analytic parts on `Metric.ball (0 : ℂ) 1` for
any harmonic mapping `f`. -/
theorem harmonicParts_spec {f : ℂ → ℂ} (hf : HarmonicOnNhd f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (harmonicAnalyticPart f) (Metric.ball 0 1) ∧
      AnalyticOnNhd ℂ (harmonicCoAnalyticPart f) (Metric.ball 0 1) ∧
      harmonicCoAnalyticPart f 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = harmonicAnalyticPart f z + conj (harmonicCoAnalyticPart f z) := by
  have heq : canonicalDecompPair f = chooseHarmonicParts f hf := by
    dsimp only [canonicalDecompPair]
    split_ifs
    rfl
  rw [harmonicAnalyticPart, harmonicCoAnalyticPart, heq]
  exact chooseHarmonicParts_spec hf

/-- Uniqueness of the canonical harmonic parts: any complex-differentiable `h, g` on
`Metric.ball (0 : ℂ) 1` with `g 0 = 0` and `f = h + conj g` on `Metric.ball (0 : ℂ) 1` agree with
`harmonicAnalyticPart f` and `harmonicCoAnalyticPart f` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_harmonicParts {f h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    Set.EqOn (harmonicAnalyticPart f) h (Metric.ball 0 1) ∧
      Set.EqOn (harmonicCoAnalyticPart f) g (Metric.ball 0 1) := by
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hf_harm : HarmonicOnNhd f (Metric.ball 0 1) := fun z hz ↦ by
    have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (heq w hw).symm
    exact (harmonicAt_congr_nhds hev).mp (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
  obtain ⟨h₀_an, g₀_an, hg₀0, h₀_eq⟩ := harmonicParts_spec hf_harm
  exact eqOn_of_add_conj_eqOn_ball one_pos h₀_an g₀_an hh_an hg_an (hg₀0.trans hg0.symm)
    fun z hz ↦ (h₀_eq z hz).symm.trans (heq z hz)

/-- The canonical analytic part of `f` agrees with `h` in Taylor coefficients at `0`. -/
theorem taylorCoeffZero_harmonicAnalyticPart_eq {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z)) (n : ℕ) :
    taylorCoeffZero (harmonicAnalyticPart f) n = taylorCoeffZero h n := by
  have hev := (eqOn_harmonicParts hh hg hg0 heq).1.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq]

/-- The canonical co-analytic part of `f` agrees with `g` in Taylor coefficients at `0`. -/
theorem taylorCoeffZero_harmonicCoAnalyticPart_eq {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z)) (n : ℕ) :
    taylorCoeffZero (harmonicCoAnalyticPart f) n = taylorCoeffZero g n := by
  have hev := (eqOn_harmonicParts hh hg hg0 heq).2.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq]

private lemma planarWirtingerDeriv_eq_of_eventuallyEq {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hev : f₁ =ᶠ[𝓝 z] f₂) : planarWirtingerDeriv f₁ z = planarWirtingerDeriv f₂ z := by
  rw [planarWirtingerDeriv_eq_fderiv, hev.fderiv_eq, ← planarWirtingerDeriv_eq_fderiv]

private lemma planarWirtingerDerivBar_eq_of_eventuallyEq {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hev : f₁ =ᶠ[𝓝 z] f₂) : planarWirtingerDerivBar f₁ z = planarWirtingerDerivBar f₂ z := by
  rw [planarWirtingerDerivBar_eq_fderiv, hev.fderiv_eq, ← planarWirtingerDerivBar_eq_fderiv]

/-- Holomorphic Wirtinger derivative of a harmonic map on `Metric.ball (0 : ℂ) 1` equals the
derivative of its canonical analytic part. -/
theorem planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    planarWirtingerDeriv f z = deriv (harmonicAnalyticPart f) z := by
  obtain ⟨hh, hg, _, heq⟩ := harmonicParts_spec hf
  have hev : (fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoAnalyticPart f w)) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (heq w hw).symm
  rw [← planarWirtingerDeriv_eq_of_eventuallyEq hev]
  exact planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt

/-- Antiholomorphic Wirtinger derivative of a harmonic map on `Metric.ball (0 : ℂ) 1` equals the
conjugate of the derivative of its canonical co-analytic part. -/
theorem planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    planarWirtingerDerivBar f z = conj (deriv (harmonicCoAnalyticPart f) z) := by
  obtain ⟨hh, hg, _, heq⟩ := harmonicParts_spec hf
  have hev : (fun w ↦ harmonicAnalyticPart f w + conj (harmonicCoAnalyticPart f w)) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (heq w hw).symm
  rw [← planarWirtingerDerivBar_eq_of_eventuallyEq hev]
  exact planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt

/-- Complex Jacobian of a harmonic map on `Metric.ball (0 : ℂ) 1` in terms of its canonical
analytic and co-analytic parts: `J_f(z) = ‖h'(z)‖^2 - ‖g'(z)‖^2`. -/
theorem complexJacobian_eq_harmonicParts {f : ℂ → ℂ} (hf : HarmonicOnNhd f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexJacobian f z =
      ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 - ‖deriv (harmonicCoAnalyticPart f) z‖ ^ 2 := by
  rw [complexJacobian_apply, planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hf hz,
    planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart hf hz, norm_conj]

/-- A function `f` belongs to `IsNormalizedHarmonic` if and only if it decomposes on
`Metric.ball (0 : ℂ) 1` as `h + conj g` with `IsNormalizedAnalytic h`, complex-differentiable `g`,
and `g 0 = 0`. -/
theorem isNormalizedHarmonic_iff_exists {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      ∃ h g : ℂ → ℂ, IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        g 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · intro ⟨hf, hf0, hpf0⟩
    obtain ⟨hh, hg, hg0, heq⟩ := harmonicParts_spec hf
    refine ⟨harmonicAnalyticPart f, harmonicCoAnalyticPart f,
      isNormalizedAnalytic_iff.mpr ⟨hh.differentiableOn, ?_, ?_⟩,
      hg.differentiableOn, hg0, heq⟩
    · have h0 := heq 0 (mem_ball_self one_pos)
      rw [hf0, hg0, map_zero, add_zero] at h0
      exact h0.symm
    · rw [← planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hf (mem_ball_self one_pos), hpf0]
  · rintro ⟨h, g, hh, hg, hg0, heq⟩
    have hh_an := hh.differentiableOn.analyticOnNhd isOpen_ball
    have hg_an := hg.analyticOnNhd isOpen_ball
    have hf_harm : HarmonicOnNhd f (Metric.ball 0 1) := fun z hz ↦ by
      have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (heq w hw).symm
      exact (harmonicAt_congr_nhds hev).mp
        (harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an z hz)
    refine ⟨hf_harm, ?_, ?_⟩
    · rw [heq 0 (mem_ball_self one_pos), hh.map_zero, hg0, map_zero, add_zero]
    · have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 (0 : ℂ)] f :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
          fun w hw ↦ (heq w hw).symm
      rw [← planarWirtingerDeriv_eq_of_eventuallyEq hev,
        planarWirtingerDeriv_add_conj (hh_an 0 (mem_ball_self one_pos)).differentiableAt
          (hg_an 0 (mem_ball_self one_pos)).differentiableAt,
        hh.deriv_zero]

/-- Characterization of `IsNormalizedHarmonicZero` ($\mathcal{H}^0$) via `h + conj g` with
`g 0 = 0` and `deriv g 0 = 0`. -/
theorem isNormalizedHarmonicZero_iff_exists {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔
      ∃ h g : ℂ → ℂ, IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        g 0 = 0 ∧ deriv g 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · intro ⟨hfH, hfbar0⟩
    obtain ⟨hh, hg, hg0, heq⟩ := harmonicParts_spec hfH.1
    refine ⟨harmonicAnalyticPart f, harmonicCoAnalyticPart f,
      isNormalizedAnalytic_iff.mpr ⟨hh.differentiableOn, ?_, ?_⟩,
      hg.differentiableOn, hg0, ?_, heq⟩
    · have h0 := heq 0 (mem_ball_self one_pos)
      rw [hfH.2.1, hg0, map_zero, add_zero] at h0
      exact h0.symm
    · rw [← planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hfH.1 (mem_ball_self one_pos),
        hfH.2.2]
    · have hbar := planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart
        hfH.1 (mem_ball_self one_pos)
      rw [hfbar0] at hbar
      have hconj : conj (deriv (harmonicCoAnalyticPart f) 0) = 0 := hbar.symm
      simpa using congrArg conj hconj
  · rintro ⟨h, g, hh, hg, hg0, hdg0, heq⟩
    have hfH := isNormalizedHarmonic_iff_exists.mpr ⟨h, g, hh, hg, hg0, heq⟩
    refine ⟨hfH, ?_⟩
    have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 (0 : ℂ)] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        fun w hw ↦ (heq w hw).symm
    rw [← planarWirtingerDerivBar_eq_of_eventuallyEq hev,
      planarWirtingerDerivBar_add_conj
        (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
        (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))),
      hdg0, map_zero]

/-- If `f ∈ \mathcal{H}`, its canonical analytic part belongs to `IsNormalizedAnalytic`. -/
theorem IsNormalizedHarmonic.isNormalizedAnalytic_analyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonic f) : IsNormalizedAnalytic (harmonicAnalyticPart f) := by
  obtain ⟨hh, hg, hg0, heq⟩ := harmonicParts_spec hf.1
  refine isNormalizedAnalytic_iff.mpr ⟨hh.differentiableOn, ?_, ?_⟩
  · have h0 := heq 0 (mem_ball_self one_pos)
    rw [hf.2.1, hg0, map_zero, add_zero] at h0
    exact h0.symm
  · rw [← planarWirtingerDeriv_eq_deriv_harmonicAnalyticPart hf.1 (mem_ball_self one_pos), hf.2.2]

/-- If `f ∈ \mathcal{H}`, its canonical co-analytic part is differentiable on `Metric.ball 0 1`
with value `0` at `0`. -/
theorem IsNormalizedHarmonic.differentiableOn_coAnalyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonic f) :
    DifferentiableOn ℂ (harmonicCoAnalyticPart f) (Metric.ball 0 1) :=
  (harmonicParts_spec hf.1).2.1.differentiableOn

/-- Vanishing at `0` of the canonical co-analytic part for `f ∈ \mathcal{H}`. -/
theorem IsNormalizedHarmonic.coAnalyticPart_zero {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f) :
    harmonicCoAnalyticPart f 0 = 0 :=
  (harmonicParts_spec hf.1).2.2.1

/-- Vanishing first derivative at `0` of the canonical co-analytic part for `f ∈ \mathcal{H}^0`. -/
theorem IsNormalizedHarmonicZero.deriv_coAnalyticPart_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : deriv (harmonicCoAnalyticPart f) 0 = 0 := by
  have hbar := planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart
    hf.1.1 (mem_ball_self one_pos)
  rw [hf.2] at hbar
  simpa using congrArg conj hbar.symm

end HarmonicClasses

/-! ### Differential operator and subclasses $\mathcal{D}(\alpha, M)$,
$\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$, $\mathcal{B}_{\mathcal{H}}^0(M)$, $\mathcal{B}(M)$,
and $\mathcal{P}(M)$ -/

section Subclasses

/-- The second-order linear differential operator
`D_α φ(z) = (1 - α) φ'(z) + α z φ''(z)`. -/
@[expose] noncomputable def alphaDiffOp (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - α : ℝ) : ℂ) * deriv φ z + (α : ℂ) * z * deriv (deriv φ) z

/-- Function-level unfolding of `alphaDiffOp`. -/
theorem alphaDiffOp_def (α : ℝ) (φ : ℂ → ℂ) :
    alphaDiffOp α φ = fun z ↦ ((1 - α : ℝ) : ℂ) * deriv φ z + (α : ℂ) * z * deriv (deriv φ) z :=
  rfl

/-- Pointwise evaluation of `alphaDiffOp`. -/
@[simp, grind =]
theorem alphaDiffOp_apply (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    alphaDiffOp α φ z = ((1 - α : ℝ) : ℂ) * deriv φ z + (α : ℂ) * z * deriv (deriv φ) z :=
  rfl

/-- `alphaDiffOp` specializes at `α = 1` to `z ↦ z * deriv (deriv φ) z`. -/
theorem alphaDiffOp_one (φ : ℂ → ℂ) (z : ℂ) :
    alphaDiffOp 1 φ z = z * deriv (deriv φ) z := by
  simp [alphaDiffOp_apply]

/-- `alphaDiffOp α φ` is complex-differentiable on `Metric.ball (0 : ℂ) 1` when `φ` is. -/
theorem differentiableOn_alphaDiffOp (α : ℝ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) :
    DifferentiableOn ℂ (alphaDiffOp α φ) (Metric.ball 0 1) := by
  have hd1 := hφ.deriv isOpen_ball
  have hd2 := hd1.deriv isOpen_ball
  exact (hd1.const_mul _).add ((differentiableOn_id.const_mul _).mul hd2)

/-- Additivity of `alphaDiffOp` on complex-differentiable functions on `Metric.ball (0 : ℂ) 1`. -/
theorem alphaDiffOp_add (α : ℝ) {φ ψ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    alphaDiffOp α (fun w ↦ φ w + ψ w) z = alphaDiffOp α φ z + alphaDiffOp α ψ z := by
  have h1 : deriv (fun w ↦ φ w + ψ w) =ᶠ[𝓝 z] fun w ↦ deriv φ w + deriv ψ w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_add (hφ.differentiableAt (isOpen_ball.mem_nhds hw))
      (hψ.differentiableAt (isOpen_ball.mem_nhds hw))
  have h2 : deriv (deriv (fun w ↦ φ w + ψ w)) z = deriv (deriv φ) z + deriv (deriv ψ) z := by
    rw [h1.deriv_eq]
    exact deriv_add ((hφ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz))
      ((hψ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz))
  simp only [alphaDiffOp_apply, h1.self_of_nhds, h2]
  ring

/-- Scalar homogeneity of `alphaDiffOp` on complex-differentiable functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem alphaDiffOp_const_mul (α : ℝ) (c : ℂ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    alphaDiffOp α (fun w ↦ c * φ w) z = c * alphaDiffOp α φ z := by
  have h1 : deriv (fun w ↦ c * φ w) =ᶠ[𝓝 z] fun w ↦ c * deriv φ w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_const_mul c (hφ.differentiableAt (isOpen_ball.mem_nhds hw))
  have h2 : deriv (deriv (fun w ↦ c * φ w)) z = c * deriv (deriv φ) z := by
    rw [h1.deriv_eq]
    exact deriv_const_mul c ((hφ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz))
  simp only [alphaDiffOp_apply, h1.self_of_nhds, h2]
  ring

/-- Taylor series of `alphaDiffOp α φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_alphaDiffOp (α : ℝ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (((n + 1 : ℝ) + ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ)) * α : ℝ) : ℂ) *
          taylorCoeffZero φ (n + 1) * z ^ n)
      (alphaDiffOp α φ z) := by
  have h1 := (hasSum_deriv_taylorCoeffZero hφ hz).mul_left ((1 - α : ℝ) : ℂ)
  have h2_shift : HasSum
      (fun m : ℕ ↦ (α : ℂ) * ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
        taylorCoeffZero φ (m + 2) * z ^ (m + 1))
      ((α : ℂ) * z * deriv (deriv φ) z) := by
    refine ((hasSum_deriv_deriv_taylorCoeffZero hφ hz).mul_left ((α : ℂ) * z)).congr_fun
      fun m ↦ ?_
    rw [pow_succ]
    ring
  let gterm : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => (α : ℂ) * ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
        taylorCoeffZero φ (m + 2) * z ^ (m + 1)
  have h2 : HasSum gterm ((α : ℂ) * z * deriv (deriv φ) z) :=
    (hasSum_nat_add_iff' (f := gterm) 1).mp (by simpa [gterm] using h2_shift)
  refine (h1.add h2).congr_fun fun n ↦ ?_
  cases n with
  | zero =>
    dsimp only [gterm]
    simp only [zero_add, pow_zero, mul_one, add_zero]
    push_cast
    ring
  | succ m =>
    simp only [gterm, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_natCast,
      ofReal_one, ofReal_ofNat, Nat.cast_add, Nat.cast_one]
    ring

/-- The `(n + 1)`-th Taylor coefficient weight `(n + 1) + ((n + 1)^2 - 2*(n + 1))*α` appearing
in `alphaDiffOp α φ`: specifically, `taylorCoeffZero (alphaDiffOp α φ) n` equals
`((n + 1) + ((n + 1)^2 - 2*(n + 1)) * α) * taylorCoeffZero φ (n + 1)`. -/
theorem taylorCoeffZero_alphaDiffOp (α : ℝ) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (alphaDiffOp α φ) n =
      (((n + 1 : ℝ) + ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ)) * α : ℝ) : ℂ) *
        taylorCoeffZero φ (n + 1) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_alphaDiffOp α hφ hz) n

/-- The analytic subclass $\mathcal{D}(\alpha, M)$: functions `φ ∈ \mathcal{A}`
(`IsNormalizedAnalytic`) with `0 < M`, `α ∈ (0, 1]`, and
`‖(1 - α) φ'(z) + α z φ''(z) - (1 - α)‖ ≤ M` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsClassD (α M : ℝ) (φ : ℂ → ℂ) : Prop :=
  0 < M ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧ IsNormalizedAnalytic φ ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖alphaDiffOp α φ z - ((1 - α : ℝ) : ℂ)‖ ≤ M

/-- Definitional characterization of `IsClassD`. -/
@[simp, grind =]
theorem isClassD_iff {α M : ℝ} {φ : ℂ → ℂ} :
    IsClassD α M φ ↔
      0 < M ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧ IsNormalizedAnalytic φ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖alphaDiffOp α φ z - ((1 - α : ℝ) : ℂ)‖ ≤ M := Iff.rfl

/-- The harmonic subclass $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: functions `f ∈ \mathcal{H}^0`
(`IsNormalizedHarmonicZero f`) with `0 < M`, `α ∈ (0, 1]`, and
`‖(1 - α) h'(z) + α z h''(z) - (1 - α)‖ ≤ M - ‖(1 - α) g'(z) + α z g''(z)‖` for `z ∈ \mathbb{D}`.
-/
@[expose] def IsClassDH0 (α M : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < M ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧ IsNormalizedHarmonicZero f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖alphaDiffOp α (harmonicAnalyticPart f) z - ((1 - α : ℝ) : ℂ)‖ ≤
        M - ‖alphaDiffOp α (harmonicCoAnalyticPart f) z‖

/-- Definitional characterization of `IsClassDH0`. -/
@[simp, grind =]
theorem isClassDH0_iff {α M : ℝ} {f : ℂ → ℂ} :
    IsClassDH0 α M f ↔
      0 < M ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖alphaDiffOp α (harmonicAnalyticPart f) z - ((1 - α : ℝ) : ℂ)‖ ≤
            M - ‖alphaDiffOp α (harmonicCoAnalyticPart f) z‖ := Iff.rfl

/-- Equivalence for `IsClassDH0` in terms of an explicit analytic/co-analytic decomposition
`f = h + conj g` on `Metric.ball (0 : ℂ) 1` with `g 0 = 0` and `deriv g 0 = 0`. -/
theorem isClassDH0_iff_exists {α M : ℝ} {f : ℂ → ℂ} :
    IsClassDH0 α M f ↔
      0 < M ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∃ h g : ℂ → ℂ, IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
          g 0 = 0 ∧ deriv g 0 = 0 ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            ‖alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)‖ ≤ M - ‖alphaDiffOp α g z‖ := by
  constructor
  · intro ⟨hM, hα, hf0, hbd⟩
    refine ⟨hM, hα, harmonicAnalyticPart f, harmonicCoAnalyticPart f,
      hf0.1.isNormalizedAnalytic_analyticPart, hf0.1.differentiableOn_coAnalyticPart,
      hf0.1.coAnalyticPart_zero, hf0.deriv_coAnalyticPart_zero,
      (harmonicParts_spec hf0.1.1).2.2.2, hbd⟩
  · rintro ⟨hM, hα, h, g, hh, hg, hg0, hdg0, heq, hbd⟩
    have hf0 : IsNormalizedHarmonicZero f :=
      isNormalizedHarmonicZero_iff_exists.mpr ⟨h, g, hh, hg, hg0, hdg0, heq⟩
    obtain ⟨heq_h, heq_g⟩ := eqOn_harmonicParts hh.differentiableOn hg hg0 heq
    refine ⟨hM, hα, hf0, fun z hz ↦ ?_⟩
    have hnhd_h := heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hnhd_g := heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd_h : deriv (harmonicAnalyticPart f) =ᶠ[𝓝 z] deriv h := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    have hd_g : deriv (harmonicCoAnalyticPart f) =ᶠ[𝓝 z] deriv g := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    have hop_h : alphaDiffOp α (harmonicAnalyticPart f) z = alphaDiffOp α h z := by
      simp only [alphaDiffOp_apply, hnhd_h.deriv_eq, hd_h.deriv_eq]
    have hop_g : alphaDiffOp α (harmonicCoAnalyticPart f) z = alphaDiffOp α g z := by
      simp only [alphaDiffOp_apply, hnhd_g.deriv_eq, hd_g.deriv_eq]
    rw [hop_h, hop_g]
    exact hbd z hz

/-- The harmonic subclass $\mathcal{B}_{\mathcal{H}}^0(M)$: functions `f ∈ \mathcal{H}^0`
satisfying `‖z h''(z)‖ ≤ M - ‖z g''(z)‖` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsClassBH0 (M : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < M ∧ IsNormalizedHarmonicZero f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv (harmonicAnalyticPart f)) z‖ ≤
        M - ‖z * deriv (deriv (harmonicCoAnalyticPart f)) z‖

/-- Definitional characterization of `IsClassBH0`. -/
@[simp, grind =]
theorem isClassBH0_iff {M : ℝ} {f : ℂ → ℂ} :
    IsClassBH0 M f ↔
      0 < M ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖z * deriv (deriv (harmonicAnalyticPart f)) z‖ ≤
            M - ‖z * deriv (deriv (harmonicCoAnalyticPart f)) z‖ := Iff.rfl

/-- At `α = 1`, `IsClassDH0 1 M f` coincides with `IsClassBH0 M f`. -/
theorem isClassDH0_one_iff_isClassBH0 {M : ℝ} {f : ℂ → ℂ} :
    IsClassDH0 1 M f ↔ IsClassBH0 M f := by
  simp [isClassDH0_iff, isClassBH0_iff]

/-- The analytic subclass $\mathcal{B}(M)$: functions `φ ∈ \mathcal{A}` with `0 < M` and
`‖z φ''(z)‖ ≤ M` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsClassB (M : ℝ) (φ : ℂ → ℂ) : Prop :=
  0 < M ∧ IsNormalizedAnalytic φ ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv (deriv φ) z‖ ≤ M

/-- Definitional characterization of `IsClassB`. -/
@[simp, grind =]
theorem isClassB_iff {M : ℝ} {φ : ℂ → ℂ} :
    IsClassB M φ ↔
      0 < M ∧ IsNormalizedAnalytic φ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv (deriv φ) z‖ ≤ M := Iff.rfl

/-- At `α = 1`, `IsClassD 1 M φ` coincides with `IsClassB M φ`. -/
theorem isClassD_one_iff_isClassB {M : ℝ} {φ : ℂ → ℂ} :
    IsClassD 1 M φ ↔ IsClassB M φ := by
  simp [isClassD_iff, isClassB_iff]

/-- The analytic subclass $\mathcal{P}(M)$: normalized analytic functions `f ∈ \mathcal{A}` with
`0 < M` satisfying `(z f''(z)).re > -M` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsClassP (M : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < M ∧ IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, -M < (z * deriv (deriv f) z).re

/-- Definitional characterization of `IsClassP`. -/
@[simp, grind =]
theorem isClassP_iff {M : ℝ} {f : ℂ → ℂ} :
    IsClassP M f ↔
      0 < M ∧ IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, -M < (z * deriv (deriv f) z).re := Iff.rfl

/-- Positivity of the parameter `M` for any member of `IsClassP M`. -/
theorem IsClassP.pos {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) : 0 < M := hf.1

/-- Any member of `IsClassP M` is normalized analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassP.isNormalizedAnalytic {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) :
    IsNormalizedAnalytic f := hf.2.1

end Subclasses

/-! ### Carathéodory correspondence and Ali–Ponnusamy–Singh univalence for $\mathcal{P}(M)$ -/

section ClassPBridge

/-- The normalized Carathéodory function `p(z) = 1 + z f''(z) / M` associated with
`f ∈ \mathcal{P}(M)`. -/
@[expose] noncomputable def caratheodoryOfClassP (M : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + z * deriv (deriv f) z / (M : ℂ)

/-- Function-level unfolding of `caratheodoryOfClassP`. -/
theorem caratheodoryOfClassP_def (M : ℝ) (f : ℂ → ℂ) :
    caratheodoryOfClassP M f = fun z ↦ 1 + z * deriv (deriv f) z / (M : ℂ) := rfl

/-- Pointwise evaluation of `caratheodoryOfClassP`. -/
@[simp, grind =]
theorem caratheodoryOfClassP_apply (M : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    caratheodoryOfClassP M f z = 1 + z * deriv (deriv f) z / (M : ℂ) := rfl

/-- For `f ∈ \mathcal{P}(M)`, the function `p(z) = 1 + z f''(z) / M` belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem IsClassP.isNormalizedCaratheodory_caratheodoryOfClassP {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassP M f) :
    IsNormalizedCaratheodory (caratheodoryOfClassP M f) := by
  have hM : 0 < M := hf.pos
  have hfA := hf.isNormalizedAnalytic
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    (hfA.differentiableOn.deriv isOpen_ball).deriv isOpen_ball
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨(differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.mul hd2).div_const _),
      fun z hz ↦ ?_⟩, ?_⟩
  · rw [caratheodoryOfClassP_apply, add_re, one_re, div_ofReal_re]
    have hre := hf.2.2 z hz
    have hpos : 0 < 1 + (z * deriv (deriv f) z).re / M := by
      rw [← mul_div_cancel_left₀ (1 : ℝ) hM.ne', ← add_div]
      exact div_pos (by linarith) hM
    exact hpos.le
  · simp [caratheodoryOfClassP_apply]

private lemma taylorCoeffZero_caratheodoryOfClassP_succ {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassP M f) (n : ℕ) :
    taylorCoeffZero (caratheodoryOfClassP M f) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) / (M : ℂ) := by
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).deriv isOpen_ball
  let a : ℕ → ℂ := fun k ↦
    (if k = 0 then (1 : ℂ) else 0) +
      taylorCoeffZero (fun w ↦ w * deriv (deriv f) w) k / (M : ℂ)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (caratheodoryOfClassP M f z) := fun z hz ↦ by
    have h1 : HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * z ^ k) 1 := by
      simpa using hasSum_single (0 : ℕ) (f := fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * z ^ k)
        (fun b hb ↦ by simp [hb])
    have hmul_id : DifferentiableOn ℂ (fun w ↦ w * deriv (deriv f) w) (Metric.ball 0 1) :=
      differentiableOn_id.mul hd2
    have h2 : HasSum
        (fun k : ℕ ↦ taylorCoeffZero (fun w ↦ w * deriv (deriv f) w) k / (M : ℂ) * z ^ k)
        (z * deriv (deriv f) z / (M : ℂ)) :=
      ((hasSum_taylorCoeffZero_mul_pow hmul_id hz).div_const (M : ℂ)).congr_fun fun k ↦ by ring
    refine (h1.add h2).congr_fun fun k ↦ ?_
    simp only [a]
    ring
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)
  have ha : a (n + 1) =
      taylorCoeffZero (fun w ↦ w * deriv (deriv f) w) (n + 1) / (M : ℂ) := by
    simp [a]
  rw [hcoeff, ha, taylorCoeffZero_mul_id_succ hd2 n, taylorCoeffZero_deriv_deriv f n]

/-- Relation `a₂ = (M / 2) * c₁` for `p = caratheodoryOfClassP M f`. -/
theorem IsClassP.taylorCoeffZero_two_eq {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) :
    taylorCoeffZero f 2 = ((M : ℂ) / 2) * taylorCoeffZero (caratheodoryOfClassP M f) 1 := by
  have hp := taylorCoeffZero_caratheodoryOfClassP_succ hf 0
  have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hf.pos.ne'
  rw [hp]
  norm_num
  field_simp [hM]

/-- Relation `a₃ = (M / 6) * c₂` for `p = caratheodoryOfClassP M f`. -/
theorem IsClassP.taylorCoeffZero_three_eq {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) :
    taylorCoeffZero f 3 = ((M : ℂ) / 6) * taylorCoeffZero (caratheodoryOfClassP M f) 2 := by
  have hp := taylorCoeffZero_caratheodoryOfClassP_succ hf 1
  have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hf.pos.ne'
  rw [hp]
  norm_num
  field_simp [hM]

/-- Relation `a₄ = (M / 12) * c₃` for `p = caratheodoryOfClassP M f`. -/
theorem IsClassP.taylorCoeffZero_four_eq {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) :
    taylorCoeffZero f 4 = ((M : ℂ) / 12) * taylorCoeffZero (caratheodoryOfClassP M f) 3 := by
  have hp := taylorCoeffZero_caratheodoryOfClassP_succ hf 2
  have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hf.pos.ne'
  rw [hp]
  norm_num
  field_simp [hM]

/-- **Ali–Ponnusamy–Singh lower derivative bound**: every `f ∈ \mathcal{P}(M)` satisfies
`1 - 2 * M * Real.log (1 + ‖z‖) ≤ (deriv f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsClassP.re_deriv_ge_one_sub_two_mul_log {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - 2 * M * Real.log (1 + ‖z‖) ≤ (deriv f z).re := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf.isNormalizedAnalytic.deriv_zero]
  have hM : 0 < M := hf.pos
  have hp := hf.isNormalizedCaratheodory_caratheodoryOfClassP
  have hp_disc := (isNormalizedCaratheodory_iff.mp hp).1
  have hp0 : caratheodoryOfClassP M f 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hfA := hf.isNormalizedAnalytic
  have hd1 := hfA.differentiableOn.deriv isOpen_ball
  have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog_bd : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      -2 * M * ‖w‖ / (1 + ‖w‖) ≤ (w * deriv (deriv f) w).re := fun {w} hw ↦ by
    have harn := hp_disc.re_zero_mul_one_sub_div_one_add_le_re hw
    rw [hp0, one_re, one_mul, caratheodoryOfClassP_apply, add_re, one_re, div_ofReal_re] at harn
    have h1w : 0 < 1 + ‖w‖ := by positivity
    have hstep : ((1 - ‖w‖) / (1 + ‖w‖) - 1) * M ≤ (w * deriv (deriv f) w).re := by
      have hdiv : (1 - ‖w‖) / (1 + ‖w‖) - 1 ≤ (w * deriv (deriv f) w).re / M := by linarith
      calc ((1 - ‖w‖) / (1 + ‖w‖) - 1) * M
          ≤ ((w * deriv (deriv f) w).re / M) * M := mul_le_mul_of_nonneg_right hdiv hM.le
        _ = (w * deriv (deriv f) w).re := div_mul_cancel₀ _ hM.ne'
    have halg : -2 * M * ‖w‖ / (1 + ‖w‖) = ((1 - ‖w‖) / (1 + ‖w‖) - 1) * M := by
      field_simp [h1w.ne']
      ring
    linarith
  let ψ : ℝ → ℝ := fun t ↦ (deriv f ((t : ℂ) * z)).re + 2 * M * Real.log (1 + t * ‖z‖)
  let ψ' : ℝ → ℝ := fun t ↦ (z * deriv (deriv f) ((t : ℂ) * z)).re + 2 * M * ‖z‖ / (1 + t * ‖z‖)
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    have hcomp : HasDerivAt (fun s : ℝ ↦ deriv f ((s : ℂ) * z))
        (deriv (deriv f) ((t : ℂ) * z) * z) t := by
      change HasDerivAt (deriv f ∘ fun s : ℝ ↦ (s : ℂ) * z) (deriv (deriv f) ((t : ℂ) * z) * z) t
      exact (hd1.differentiableAt (isOpen_ball.mem_nhds (hmem_seg t ht))).hasDerivAt.comp t hlin
    have hre_d : HasDerivAt (fun s : ℝ ↦ (deriv f ((s : ℂ) * z)).re)
        (z * deriv (deriv f) ((t : ℂ) * z)).re t := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      change HasDerivAt (fun s : ℝ ↦ (deriv f ((s : ℂ) * z)).re)
        (Complex.reCLM (deriv (deriv f) ((t : ℂ) * z) * z)) t at h
      simpa [Complex.reCLM_apply, mul_comm z] using h
    have harg_pos : 0 < 1 + t * ‖z‖ := by nlinarith [ht.1, norm_nonneg z]
    have hlog_d : HasDerivAt (fun s : ℝ ↦ 2 * M * Real.log (1 + s * ‖z‖))
        (2 * M * ‖z‖ / (1 + t * ‖z‖)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * ‖z‖) ‖z‖ t := by
        simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_add 1
      have h2 := ((hasDerivAt_log harg_pos.ne').comp t h1).const_mul (2 * M)
      exact h2.congr_deriv (by ring)
    exact hre_d.add hlog_d
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ'_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ ψ' t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hbd := hlog_bd (hmem_seg t ht_mem)
    have hnorm_t : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hre_t : ((t : ℂ) * z * deriv (deriv f) ((t : ℂ) * z)).re =
        t * (z * deriv (deriv f) ((t : ℂ) * z)).re := by
      rw [mul_assoc, re_ofReal_mul]
    rw [hnorm_t, hre_t] at hbd
    have hmul : 0 ≤ t * ψ' t := by
      dsimp only [ψ']
      have h1t : 0 < 1 + t * ‖z‖ := by nlinarith [ht.1, norm_nonneg z]
      have halg : t * ((z * deriv (deriv f) ((t : ℂ) * z)).re + 2 * M * ‖z‖ / (1 + t * ‖z‖)) =
          t * (z * deriv (deriv f) ((t : ℂ) * z)).re - (-2 * M * (t * ‖z‖) / (1 + t * ‖z‖)) := by
        field_simp [h1t.ne']
        ring
      rw [halg]
      linarith
    exact nonneg_of_mul_nonneg_right hmul ht.1
  have hmono : MonotoneOn ψ (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hψ_cont
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt) hψ'_nonneg
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 1 := by simp [ψ, hfA.deriv_zero]
  have hψ1 : ψ 1 = (deriv f z).re + 2 * M * Real.log (1 + ‖z‖) := by simp [ψ]
  linarith

/-- **Ali–Ponnusamy–Singh theorem**: for `0 < M ≤ 1 / Real.log 4`, every function
`f ∈ \mathcal{P}(M)` belongs to the Noshiro–Warschawski class $\mathcal{R}$. -/
theorem IsClassP.isNoshiroWarschawski {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f)
    (hM_le : M ≤ 1 / Real.log 4) : IsNoshiroWarschawski f := by
  refine isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hf.isNormalizedAnalytic, fun z hz ↦ ?_⟩
  have hbd := hf.re_deriv_ge_one_sub_two_mul_log hz
  have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog_lt : Real.log (1 + ‖z‖) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have h1 : 2 * M * Real.log (1 + ‖z‖) < 2 * M * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog_lt (by linarith [hf.pos])
  have h2 : 2 * M * Real.log 2 ≤ 1 := by
    calc 2 * M * Real.log 2 = M * Real.log 4 := by rw [hlog4_eq]; ring
      _ ≤ (1 / Real.log 4) * Real.log 4 := mul_le_mul_of_nonneg_right hM_le hlog4_pos.le
      _ = 1 := one_div_mul_cancel hlog4_pos.ne'
  linarith

/-- Every `f ∈ \mathcal{P}(M)` with `0 < M ≤ 1 / Real.log 4` is univalent (`IsSchlicht`). -/
theorem IsClassP.isSchlicht {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f)
    (hM_le : M ≤ 1 / Real.log 4) : IsSchlicht f :=
  (hf.isNoshiroWarschawski hM_le).isSchlicht

/-- Rotation invariance of `IsClassP M`: for every real angle `θ`, `rotateNormalized θ f` stays
in `IsClassP M`. -/
theorem IsClassP.rotateNormalized {M : ℝ} {f : ℂ → ℂ} (hf : IsClassP M f) (θ : ℝ) :
    IsClassP M (Complex.rotateNormalized θ f) := by
  have hM := hf.pos
  have hfA := hf.isNormalizedAnalytic
  have hrotA : IsNormalizedAnalytic (Complex.rotateNormalized θ f) := hfA.rotateNormalized θ
  refine ⟨hM, hrotA, fun z hz ↦ ?_⟩
  let u : ℂ := Complex.exp (I * (θ : ℂ))
  have hu_norm : ‖u‖ = 1 := by simp [u, mul_comm I]
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hrot_deriv : deriv (Complex.rotateNormalized θ f) =ᶠ[𝓝 z]
      fun w ↦ deriv f (u * w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hw_mem : u * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hw
    have hfd : HasDerivAt f (deriv f (u * w)) (u * w) :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
    have hmul : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
      simpa using (hasDerivAt_id w).const_mul u
    have hcomp := (hfd.comp w hmul).const_mul (Complex.exp (-I * (θ : ℂ)))
    change HasDerivAt (fun ζ ↦ Complex.exp (-I * (θ : ℂ)) * f (u * ζ))
      (Complex.exp (-I * (θ : ℂ)) * (deriv f (u * w) * u)) w at hcomp
    have hcongr : (fun ζ ↦ Complex.exp (-I * (θ : ℂ)) * f (u * ζ)) =
        Complex.rotateNormalized θ f :=
      funext fun ζ ↦ (rotateNormalized_apply θ f ζ).symm
    rw [hcongr] at hcomp
    have hinv : Complex.exp (-I * (θ : ℂ)) * u = 1 := by
      dsimp only [u]
      rw [← Complex.exp_add]
      simp
    have hderiv_val : Complex.exp (-I * (θ : ℂ)) * (deriv f (u * w) * u) = deriv f (u * w) := by
      calc Complex.exp (-I * (θ : ℂ)) * (deriv f (u * w) * u)
          = (Complex.exp (-I * (θ : ℂ)) * u) * deriv f (u * w) := by ring
        _ = deriv f (u * w) := by rw [hinv, one_mul]
    rw [hcomp.deriv, hderiv_val]
  have hd2_eq : deriv (deriv (Complex.rotateNormalized θ f)) z = u * deriv (deriv f) (u * z) := by
    rw [hrot_deriv.deriv_eq]
    have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) :=
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hmul : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hcomp := hfd2.comp z hmul
    change HasDerivAt (fun ζ ↦ deriv f (u * ζ)) (deriv (deriv f) (u * z) * u) z at hcomp
    simpa [mul_comm u] using hcomp.deriv
  rw [hd2_eq]
  have hassoc : z * (u * deriv (deriv f) (u * z)) = u * z * deriv (deriv f) (u * z) := by ring
  rw [hassoc]
  exact hf.2.2 (u * z) huz

/-- Existence of a rotation of `f ∈ \mathcal{P}(M)` whose associated Carathéodory function has
nonnegative real first coefficient `c₁ ∈ [0, 2]` while preserving the modulus of the second
logarithmic inverse Hankel determinant. -/
theorem IsClassP.exists_rotateNormalized_taylorCoeffZero_one_nonneg {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassP M f) :
    ∃ f₀ : ℂ → ℂ, IsClassP M f₀ ∧
      (0 : ℝ) ≤ (taylorCoeffZero (caratheodoryOfClassP M f₀) 1).re ∧
      (taylorCoeffZero (caratheodoryOfClassP M f₀) 1).im = 0 ∧
      ‖invLogHankelDet f₀ 2 1‖ = ‖invLogHankelDet f 2 1‖ := by
  let p := caratheodoryOfClassP M f
  let c₁ : ℂ := taylorCoeffZero p 1
  let θ : ℝ := -(Complex.arg c₁)
  let u : ℂ := Complex.exp (I * (θ : ℂ))
  let f₀ := Complex.rotateNormalized θ f
  have hf₀ : IsClassP M f₀ := hf.rotateNormalized θ
  have hu_norm : ‖u‖ = 1 := by simp [u, mul_comm I]
  have hrot_eq_conj : f₀ = fun z ↦ u⁻¹ * f (u * z) := by
    ext z
    dsimp only [f₀, u]
    rw [rotateNormalized_apply, ← Complex.exp_neg, neg_mul]
  have hf₀2 : taylorCoeffZero f₀ 2 = u * taylorCoeffZero f 2 := by
    rw [hrot_eq_conj]
    simpa using hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu_norm 1
  have hc₁_rot : taylorCoeffZero (caratheodoryOfClassP M f₀) 1 = (‖c₁‖ : ℂ) := by
    have hM_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hf.pos.ne'
    have hEq2 := hf.taylorCoeffZero_two_eq
    have hEq2' := hf₀.taylorCoeffZero_two_eq
    have hscaled : taylorCoeffZero (caratheodoryOfClassP M f₀) 1 = u * c₁ := by
      have hmul : ((M : ℂ) / 2) * taylorCoeffZero (caratheodoryOfClassP M f₀) 1 =
          ((M : ℂ) / 2) * (u * c₁) := by
        rw [← hEq2', hf₀2, hEq2]
        dsimp only [c₁, p]
        ring
      exact mul_left_cancel₀ (div_ne_zero hM_ne two_ne_zero) hmul
    rw [hscaled]
    have harg : c₁ = (‖c₁‖ : ℂ) * Complex.exp ((Complex.arg c₁ : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I c₁).symm
    conv_lhs => rw [harg]
    have hexp_cancel : u * Complex.exp ((Complex.arg c₁ : ℂ) * I) = 1 := by
      dsimp only [u, θ]
      rw [← Complex.exp_add]
      simp [mul_comm I]
    calc u * ((‖c₁‖ : ℂ) * Complex.exp ((Complex.arg c₁ : ℂ) * I))
        = (‖c₁‖ : ℂ) * (u * Complex.exp ((Complex.arg c₁ : ℂ) * I)) := by ring
      _ = (‖c₁‖ : ℂ) := by rw [hexp_cancel, mul_one]
  refine ⟨f₀, hf₀, ?_, ?_, hf.isNormalizedAnalytic.norm_invLogHankelDet_rotateNormalized_two_one θ⟩
  · rw [hc₁_rot, ofReal_re]
    exact norm_nonneg c₁
  · rw [hc₁_rot, ofReal_im]

end ClassPBridge

/-! ### Non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma deriv_z_sq (c z : ℂ) : deriv (fun w : ℂ ↦ w + c * w ^ 2) z = 1 + 2 * c * z := by
  have hd : HasDerivAt (fun w : ℂ ↦ w + c * w ^ 2) (1 + c * (2 * z ^ 1)) z :=
    (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul c)
  rw [hd.deriv]
  ring

private lemma deriv_deriv_z_sq (c z : ℂ) :
    deriv (deriv (fun w : ℂ ↦ w + c * w ^ 2)) z = 2 * c := by
  have hfun : deriv (fun w : ℂ ↦ w + c * w ^ 2) = fun w : ℂ ↦ 1 + 2 * c * w :=
    funext (deriv_z_sq c)
  rw [hfun]
  have hd : HasDerivAt (fun w : ℂ ↦ 1 + 2 * c * w) (2 * c) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * c)).const_add 1
  exact hd.deriv

private lemma deriv_conj_sq (c z : ℂ) : deriv (fun w : ℂ ↦ c * w ^ 2) z = 2 * c * z := by
  have hd := (hasDerivAt_pow 2 z).const_mul c
  rw [hd.deriv]
  ring

private lemma deriv_deriv_conj_sq (c z : ℂ) :
    deriv (deriv (fun w : ℂ ↦ c * w ^ 2)) z = 2 * c := by
  have hfun : deriv (fun w : ℂ ↦ c * w ^ 2) = fun w : ℂ ↦ 2 * c * w :=
    funext (deriv_conj_sq c)
  rw [hfun]
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * c * w) (2 * c) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * c)
  exact hd.deriv

/-- Positive witness: `z ↦ z + (M / 2) * z^2` belongs to `IsClassDH0 α M` for every `M > 0`
and `α ∈ (0, 1]`. -/
theorem isClassDH0_quad_analytic {α M : ℝ} (hM : 0 < M) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsClassDH0 α M (fun z : ℂ ↦ z + ((M / 2 : ℝ) : ℂ) * z ^ 2) := by
  let h : ℂ → ℂ := fun z ↦ z + ((M / 2 : ℝ) : ℂ) * z ^ 2
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (differentiable_id.add (differentiable_const _ |>.mul (differentiable_pow 2))).differentiableOn
  have hhA : IsNormalizedAnalytic h := isNormalizedAnalytic_iff.mpr
    ⟨hh_diff, by simp [h], by simp [h, deriv_z_sq]⟩
  refine isClassDH0_iff_exists.mpr
    ⟨hM, hα, h, 0, hhA, differentiableOn_const 0, rfl, by simp, fun z _ ↦ by simp [h],
      fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd1 : deriv h z = 1 + (M : ℂ) * z := by
    rw [deriv_z_sq]
    push_cast
    ring
  have hd2 : deriv (deriv h) z = (M : ℂ) := by
    rw [deriv_deriv_z_sq]
    push_cast
    ring
  have hop_g : alphaDiffOp α (0 : ℂ → ℂ) z = 0 := by
    simp [alphaDiffOp_apply, show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]
  rw [hop_g, norm_zero, sub_zero]
  have hop_h : alphaDiffOp α h z - ((1 - α : ℝ) : ℂ) = (M : ℂ) * z := by
    rw [alphaDiffOp_apply, hd1, hd2]
    push_cast
    ring
  rw [hop_h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  nlinarith

/-- Positive witness: `z ↦ z + (M / 2) * conj (z^2)` belongs to `IsClassDH0 α M` for every
`M > 0` and `α ∈ (0, 1]`. -/
theorem isClassDH0_quad_coAnalytic {α M : ℝ} (hM : 0 < M) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsClassDH0 α M (fun z : ℂ ↦ z + conj (((M / 2 : ℝ) : ℂ) * z ^ 2)) := by
  let g : ℂ → ℂ := fun z ↦ ((M / 2 : ℝ) : ℂ) * z ^ 2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiable_const _ |>.mul (differentiable_pow 2)).differentiableOn
  refine isClassDH0_iff_exists.mpr
    ⟨hM, hα, id, g, isNormalizedAnalytic_id, hg_diff, by simp [g],
      by simp [g], fun z _ ↦ rfl, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hop_id : alphaDiffOp α id z - ((1 - α : ℝ) : ℂ) = 0 := by
    simp [alphaDiffOp_apply, deriv_id]
  have hop_g : alphaDiffOp α g z = (M : ℂ) * z := by
    rw [alphaDiffOp_apply, deriv_conj_sq, deriv_deriv_conj_sq]
    push_cast
    ring
  rw [hop_id, norm_zero, hop_g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  nlinarith

/-- Negative witness: `z ↦ z + M * z^2` does not belong to `IsClassDH0 α M` when `M > 0`. -/
theorem not_isClassDH0_quad {α M : ℝ} (hM : 0 < M) :
    ¬ IsClassDH0 α M (fun z : ℂ ↦ z + (M : ℂ) * z ^ 2) := by
  intro hf
  obtain ⟨_, _, h, g, hh, hg, hg0, _, heq, hbd⟩ := isClassDH0_iff_exists.mp hf
  let h₀ : ℂ → ℂ := fun z ↦ z + (M : ℂ) * z ^ 2
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 1) :=
    (differentiable_id.add (differentiable_const _ |>.mul (differentiable_pow 2))).differentiableOn
  obtain ⟨heq_h, _⟩ := eqOn_of_add_conj_eqOn_ball one_pos
    (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)
    (hh₀_diff.analyticOnNhd isOpen_ball) analyticOnNhd_const hg0 fun z hz ↦ by
      simpa [h₀] using (heq z hz).symm
  have hz : (3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h1 := hbd (3 / 4 : ℂ) hz
  have hnhd_h : h =ᶠ[𝓝 (3 / 4 : ℂ)] h₀ := heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hd_h : deriv h =ᶠ[𝓝 (3 / 4 : ℂ)] deriv h₀ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
  have hop_h : alphaDiffOp α h (3 / 4 : ℂ) - ((1 - α : ℝ) : ℂ) =
      2 * (M : ℂ) * (3 / 4 : ℂ) := by
    rw [alphaDiffOp_apply, hnhd_h.deriv_eq, hd_h.deriv_eq, deriv_z_sq, deriv_deriv_z_sq]
    push_cast
    ring
  have hnorm_h : ‖alphaDiffOp α h (3 / 4 : ℂ) - ((1 - α : ℝ) : ℂ)‖ = (3 / 2 : ℝ) * M := by
    rw [hop_h, show 2 * (M : ℂ) * (3 / 4 : ℂ) = (((3 / 2 : ℝ) * M : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_g : 0 ≤ ‖alphaDiffOp α g (3 / 4 : ℂ)‖ := norm_nonneg _
  linarith

/-- Positive witness: `z ↦ z + (M / 4) * z^2` belongs to `IsClassP M` for every `M > 0`. -/
theorem isClassP_quad {M : ℝ} (hM : 0 < M) :
    IsClassP M (fun z : ℂ ↦ z + ((M / 4 : ℝ) : ℂ) * z ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z + ((M / 4 : ℝ) : ℂ) * z ^ 2
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiable_id.add (differentiable_const _ |>.mul (differentiable_pow 2))).differentiableOn
  refine ⟨hM, isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp, by simp [deriv_z_sq]⟩,
    fun z hz ↦ ?_⟩
  rw [deriv_deriv_z_sq]
  have hre : (z * (2 * ((M / 4 : ℝ) : ℂ))).re = (M / 2) * z.re := by
    have heq : z * (2 * ((M / 4 : ℝ) : ℂ)) = ((M / 2 : ℝ) : ℂ) * z := by push_cast; ring
    rw [heq, re_ofReal_mul]
  rw [hre]
  have hz_abs : -1 < z.re := by
    have h1 := neg_le_abs z.re
    have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h3 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    linarith
  nlinarith

/-- Negative witness: `z ↦ z + M * z^2` does not belong to `IsClassP M` when `M > 0`. -/
theorem not_isClassP_quad {M : ℝ} (hM : 0 < M) :
    ¬ IsClassP M (fun z : ℂ ↦ z + (M : ℂ) * z ^ 2) := by
  intro hf
  have hbd := hf.2.2 (-3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num)
  rw [deriv_deriv_z_sq] at hbd
  have hre : ((-3 / 4 : ℂ) * (2 * (M : ℂ))).re = -(3 / 2 : ℝ) * M := by
    have heq : (-3 / 4 : ℂ) * (2 * (M : ℂ)) = ((-(3 / 2 : ℝ) * M : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, ofReal_re]
  rw [hre] at hbd
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2505_19160
