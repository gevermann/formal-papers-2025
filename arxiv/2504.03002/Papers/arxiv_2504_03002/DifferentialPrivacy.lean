module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feiran Yang, "Improving Efficiency in
   Federated Learning with Optimized Homomorphic Encryption", arXiv:2504.03002,
   https://arxiv.org/abs/2504.03002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03002.Correctness
public import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Laplace.Basic
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential Privacy of Masked & Aggregated FL (`arXiv:2504.03002`, §3.2.3 & §6.3)

Formalizes Definition 3.16 (`\label{dp_def}`, `main.tex:268-273`), Theorem 3.18
(`\label{dp_composition}`, `main.tex:282-284`), Definition 3.19 (`main.tex:286-296`), and
Theorem 6.3 (`\label{thm:HE_DP}`, `main.tex:659-702`) of Feiran Yang, *Improving Efficiency in
Federated Learning with Optimized Homomorphic Encryption* (`arXiv:2504.03002`).

## Main definitions

* `Papers.arxiv_2504_03002.DifferentiallyPrivate`: 1:1 re-export of
  `Cslib.Privacy.DifferentiallyPrivate` (Definition 3.16, `main.tex:268-273`).
* `Papers.arxiv_2504_03002.MeasureDifferentiallyPrivate`: measure-theoretic `(ε, δ)`-DP for
  continuous mechanisms over measurable sets (`main.tex:684`).
* `Papers.arxiv_2504_03002.indepTuple`: independent product of `n` arbitrary `PMF` distributions
  without finiteness restrictions on the output space.
* `Papers.arxiv_2504_03002.ClientAdjacent`: federated record-level adjacency where at most one
  client's private local dataset changes to an adjacent dataset.
* `Papers.arxiv_2504_03002.laplaceMechanism`, `Papers.arxiv_2504_03002.gaussianMechanism`:
  continuous Laplace (via `TauCeti.Probability.laplaceMeasure`) and Gaussian (via Mathlib's
  `ProbabilityTheory.gaussianReal`) DP mechanisms (`main.tex:292, 664-689`).

## Main results

* `Papers.arxiv_2504_03002.dp_composition_adaptive` and
  `Papers.arxiv_2504_03002.dp_composition_tuple`:
  Theorem 3.18 (`\label{dp_composition}`, `main.tex:282-284`), proving `(k * ε, k * δ)`-DP for
  `k`-fold adaptive and non-adaptive composition.
* `Papers.arxiv_2504_03002.measureDifferentiallyPrivate_laplaceMechanism` and
  `Papers.arxiv_2504_03002.measureDifferentiallyPrivate_gaussianMechanism`:
  calibrated continuous Laplace `(ε, 0)`-DP and Gaussian `(ε, δ)`-DP under query sensitivity `Δ`.
* `Papers.arxiv_2504_03002.he_encrypt_preserves_dp`,
  `Papers.arxiv_2504_03002.fl_parallel_composition_dp`,
  `Papers.arxiv_2504_03002.fl_single_round_he_aggregate_dp`,
  `Papers.arxiv_2504_03002.fl_multi_round_advanced_composition_dp`, and
  `Papers.arxiv_2504_03002.fl_multi_round_target_budget_dp`:
  Theorem 6.3 (`\label{thm:HE_DP}`, `main.tex:659-702`), covering randomized HE post-processing,
  single-round parallel composition across clients, and `K`-round advanced composition.
* `Papers.arxiv_2504_03002.multi_round_unscaled_dp_counterexample` and
  `Papers.arxiv_2504_03002.unperturbed_plaintext_coordinate_violates_dp`:
  formalization-note counterexamples for unscaled multi-round composition and unnoised plaintext
  release.
-/

public section

namespace Papers.arxiv_2504_03002

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Definition 3.16: Discrete and Continuous Differential Privacy -/

section DPDefinitions

/-- `(ε, δ)`-differential privacy for discrete (`PMF`-valued) mechanisms
(Definition 3.16, `main.tex:268-273`), directly re-exporting
`Cslib.Privacy.DifferentiallyPrivate` from `CslibFrontier.Privacy.DifferentialPrivacy.Basic`. -/
abbrev DifferentiallyPrivate {D R : Type*} (Adj : D → D → Prop) (M : D → PMF R)
    (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  Cslib.Privacy.DifferentiallyPrivate Adj M ε δ

/-- Measure-theoretic `(ε, δ)`-differential privacy for continuous mechanisms `M : D → Measure R`
over measurable sets `S` (Definition 3.16, `main.tex:268-273`; Proof of Theorem 6.3,
`main.tex:684`): `M x S ≤ exp(ε) * M y S + δ` for all adjacent `x, y` and measurable `S`. -/
def MeasureDifferentiallyPrivate {D R : Type*} [MeasurableSpace R]
    (Adj : D → D → Prop) (M : D → Measure R) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ⦃x y : D⦄, Adj x y → ∀ S : Set R, MeasurableSet S →
    M x S ≤ ENNReal.ofReal (Real.exp ε) * M y S + δ

/-- Measure-theoretic differential privacy is preserved by deterministic measurable post-processing.
-/
theorem MeasureDifferentiallyPrivate.map {D R R' : Type*}
    [MeasurableSpace R] [MeasurableSpace R'] {Adj : D → D → Prop}
    {M : D → Measure R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : MeasureDifferentiallyPrivate Adj M ε δ) {f : R → R'} (hf : Measurable f) :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).map f) ε δ := by
  intro x y hxy S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h hxy (f ⁻¹' S) (hf hS)

/-- Every `PMF`-valued `(ε, δ)`-differentially private mechanism is measure-theoretically
`(ε, δ)`-differentially private under `PMF.toMeasure`. -/
theorem DifferentiallyPrivate.toMeasure {D R : Type*} [MeasurableSpace R]
    {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate Adj M ε δ) :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).toMeasure) ε δ := by
  intro x y hxy S hS
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply (M x) hS,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply (M y) hS]
  exact h hxy S

end DPDefinitions

/-! ### Independent Finite Products of Arbitrary `PMF`s -/

section IndepTuple

/-- Independent product of `n` arbitrary `PMF` distributions `ps : Fin n → PMF R` without requiring
finiteness of `R`. -/
noncomputable def indepTuple {R : Type*} : ∀ {n : ℕ}, (Fin n → PMF R) → PMF (Fin n → R)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, ps =>
      (ps 0).bind fun x =>
        (indepTuple (fun i => ps i.succ)).map (Fin.cons x)

/-- Base case of `indepTuple`. -/
theorem indepTuple_zero {R : Type*} (ps : Fin 0 → PMF R) :
    indepTuple ps = PMF.pure Fin.elim0 := by
  rw [indepTuple]

/-- Recursive step of `indepTuple`. -/
theorem indepTuple_succ {R : Type*} {n : ℕ} (ps : Fin (n + 1) → PMF R) :
    indepTuple ps =
      (ps 0).bind fun x => (indepTuple (fun i => ps i.succ)).map (Fin.cons x) := by
  rw [indepTuple]

/-- Pointwise mass function of `indepTuple`: `indepTuple ps v = ∏ i, ps i (v i)`. -/
theorem indepTuple_apply {R : Type*} :
    ∀ {n : ℕ} (ps : Fin n → PMF R) (v : Fin n → R),
      indepTuple ps v = ∏ i : Fin n, ps i (v i)
  | 0, ps, v => by
    rw [indepTuple_zero, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    simp [hv]
  | n + 1, ps, v => by
    classical
    rw [indepTuple_succ, PMF.bind_apply, Fin.prod_univ_succ]
    have hsingle :
        ∑' x : R, ps 0 x * ((indepTuple (fun i => ps i.succ)).map (Fin.cons x)) v =
        ps 0 (v 0) * ((indepTuple (fun i => ps i.succ)).map (Fin.cons (v 0))) v := by
      refine tsum_eq_single (v 0) fun x hx => ?_
      have hmap0 : ((indepTuple (fun i => ps i.succ)).map (Fin.cons x)) v = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun tail => ?_
        split_ifs with heq
        · exfalso
          have h0 : x = v 0 := by
            have := congrArg (fun f : Fin (n + 1) → R => f 0) heq
            simpa using this.symm
          exact hx h0
        · rfl
      rw [hmap0, mul_zero]
    rw [hsingle]
    congr 1
    rw [PMF.map_apply]
    refine (tsum_eq_single (Fin.tail v) fun tail hne => ?_).trans ?_
    · rw [ite_eq_right]
      intro heq
      exfalso
      apply hne
      have := congrArg Fin.tail heq
      simpa using this.symm
    · rw [ite_eq_left (Fin.cons_self_tail v).symm, indepTuple_apply]
      rfl

/-- Factoring out coordinate `i₀` from `indepTuple ps`: drawing `v` from `indepTuple ps` is
identical to drawing `x ← ps i₀`, independently drawing `w ← indepTuple ps`, and updating
coordinate `i₀` to `x`. -/
theorem indepTuple_eq_bind_update {R : Type*} {n : ℕ} (ps : Fin n → PMF R) (i₀ : Fin n) :
    indepTuple ps =
      (ps i₀).bind fun x =>
        (indepTuple (Function.update ps i₀ (PMF.pure x))) := by
  classical
  ext v
  rw [PMF.bind_apply, indepTuple_apply]
  have hsingle :
      ∑' x : R, ps i₀ x * indepTuple (Function.update ps i₀ (PMF.pure x)) v =
      ps i₀ (v i₀) * indepTuple (Function.update ps i₀ (PMF.pure (v i₀))) v := by
    refine tsum_eq_single (v i₀) fun x hx => ?_
    rw [indepTuple_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      Function.update_self, PMF.pure_apply, ite_eq_right (Ne.symm hx), zero_mul, mul_zero]
  rw [hsingle, indepTuple_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      Function.update_self, PMF.pure_apply, ite_eq_left rfl, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end IndepTuple

/-! ### Theorem 3.18: Basic Composition Theorem -/

section BasicComposition

/-- **Composition Theorem for Differential Privacy — Adaptive Form**
(Theorem 3.18, `main.tex:282-284`), directly recalling
`Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition`:
`k` adaptive `(ε, δ)`-DP mechanisms compose to `(k * ε, k * δ)`-DP. -/
theorem dp_composition_adaptive {D R : Type*} {Adj : D → D → Prop}
    {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ history : List R, DifferentiallyPrivate Adj (M history) ε δ) (k : ℕ) :
    DifferentiallyPrivate Adj (Cslib.Privacy.adaptiveComposition M k)
      ((k : ℝ) * ε) ((k : ℝ≥0∞) * δ) := by
  have hcomp := Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition
    (ε := fun _ => ε) (δ := fun _ => δ) h k
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hcomp

/-- **Composition Theorem for Differential Privacy — Tuple Form**
(Theorem 3.18, `main.tex:282-284`):
if `A 0, ..., A (k - 1)` are `k` mechanisms each satisfying `(ε, δ)`-DP, then their joint release
`A(D) = (A_0(D), ..., A_{k-1}(D))` satisfies `(k * ε, k * δ)`-DP. -/
theorem dp_composition_tuple {D R : Type*} {Adj : D → D → Prop} :
    ∀ {k : ℕ} {A : Fin k → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞},
      (∀ i : Fin k, DifferentiallyPrivate Adj (A i) ε δ) →
      DifferentiallyPrivate Adj (fun d => indepTuple (fun i => A i d))
        ((k : ℝ) * ε) ((k : ℝ≥0∞) * δ)
  | 0, _, _, _, _ => by
    intro x y _ S
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero,
      indepTuple_zero, le_rfl]
  | k + 1, A, ε, δ, hA => by
    have ih := dp_composition_tuple (A := fun i : Fin k => A i.succ) (fun i => hA i.succ)
    have hprod := (hA 0).prod ih
    have hmap := hprod.map (fun p : R × (Fin k → R) => Fin.cons (α := fun _ => R) p.1 p.2)
    have heq : (fun d => indepTuple (fun i => A i d)) =
        (fun d => ((do
          let r₁ ← A 0 d
          let r₂ ← indepTuple (fun i : Fin k => A i.succ d)
          return (r₁, r₂))).map
            (fun p : R × (Fin k → R) => Fin.cons (α := fun _ => R) p.1 p.2)) := by
      funext d
      rw [indepTuple_succ]
      simp only [Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
    rw [heq]
    refine hmap.mono (le_of_eq ?_) (le_of_eq ?_)
    · push_cast; ring
    · push_cast; ring

end BasicComposition

/-! ### Calibrated Local Noise Mechanisms (Definition 3.19 & `main.tex:664-689`) -/

section NoiseMechanisms

/-- Discrete Laplace mechanism for integer queries (`CslibFrontier.Privacy.DifferentialPrivacy`),
recalling `Cslib.Privacy.differentiallyPrivate_addNoise_discreteLaplace`. -/
theorem dp_discreteLaplace_scalar {D : Type*} {Adj : D → D → Prop} {q : D → ℤ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hq : Cslib.Privacy.Sensitivity Adj (fun x => (q x : ℝ)) Δ) (hε : 0 < ε) :
    DifferentiallyPrivate Adj
      (Cslib.Privacy.addNoise q (Cslib.Privacy.discreteLaplace (Δ / ε) (div_pos hΔ hε))) ε 0 :=
  Cslib.Privacy.differentiallyPrivate_addNoise_discreteLaplace hΔ hq hε

/-- Continuous Laplace mechanism on `ℝ` built on `TauCeti.Probability.laplaceMeasure`
(Definition 3.19 and Proof of Theorem 6.3, `main.tex:290, 664-689`). -/
noncomputable def laplaceMechanism {D : Type*} (q : D → ℝ) (b : ℝ) (x : D) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (q x) b

/-- **Continuous Laplace Mechanism Privacy** (`main.tex:290, 664-689`):
for any real query `q : D → ℝ` with sensitivity at most `Δ > 0`, adding Laplace noise of scale
`b = Δ / ε` (`ε > 0`) achieves exact measure-theoretic `(ε, 0)`-differential privacy. -/
theorem measureDifferentiallyPrivate_laplaceMechanism {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : Cslib.Privacy.Sensitivity Adj q Δ) :
    MeasureDifferentiallyPrivate Adj (laplaceMechanism q (Δ / ε)) ε 0 := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  intro x y hxy S hS
  rw [add_zero, laplaceMechanism, laplaceMechanism,
    TauCeti.Probability.laplaceMeasure_eq_withDensity,
    TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun z _ => ?_
  rw [TauCeti.Probability.laplacePDF_of_pos hb, TauCeti.Probability.laplacePDF_of_pos hb,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : |z - q y| - |z - q x| ≤ |q x - q y| := by
    have h := abs_sub_abs_le_abs_sub (z - q y) (z - q x)
    have hsub : (z - q y) - (z - q x) = q x - q y := by ring
    rw [hsub] at h
    exact h
  have hsens : |q x - q y| ≤ Δ := hq hxy
  have hexpLe : -|z - q x| / (Δ / ε) ≤ ε + -|z - q y| / (Δ / ε) := by
    have hdiv : (|z - q y| - |z - q x|) / (Δ / ε) ≤ Δ / (Δ / ε) :=
      div_le_div_of_nonneg_right (htri.trans hsens) hb.le
    have hcancel : Δ / (Δ / ε) = ε := by field_simp [hΔ.ne', hε.ne']
    rw [hcancel] at hdiv
    linarith [show (|z - q y| - |z - q x|) / (Δ / ε) =
      |z - q y| / (Δ / ε) - |z - q x| / (Δ / ε) by ring,
      show -|z - q x| / (Δ / ε) = -(|z - q x| / (Δ / ε)) by ring,
      show -|z - q y| / (Δ / ε) = -(|z - q y| / (Δ / ε)) by ring]
  have h2b : 0 ≤ (2 * (Δ / ε))⁻¹ := inv_nonneg.mpr (by positivity)
  calc (2 * (Δ / ε))⁻¹ * Real.exp (-|z - q x| / (Δ / ε))
      ≤ (2 * (Δ / ε))⁻¹ * Real.exp (ε + -|z - q y| / (Δ / ε)) := by gcongr
    _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ * Real.exp (-|z - q y| / (Δ / ε))) := by
        rw [Real.exp_add]; ring

/-- Standard normal upper-tail Chernoff bound: for `Z ~ N(0, 1)` and `t ≥ 0`,
`Pr[Z ≥ t] ≤ exp(-t² / 2)`. -/
theorem gaussianReal_std_tail_le_exp {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {z : ℝ | t ≤ z} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  have hmarkov := mul_meas_ge_le_lintegral₀
    (μ := gaussianReal 0 1)
    (f := fun z : ℝ => ENNReal.ofReal (Real.exp (t * z)))
    (by fun_prop : AEMeasurable (fun z : ℝ => ENNReal.ofReal (Real.exp (t * z)))
      (gaussianReal 0 1))
    (ENNReal.ofReal (Real.exp (t * t)))
  have hsub : {z : ℝ | t ≤ z} ⊆
      {z : ℝ | ENNReal.ofReal (Real.exp (t * t)) ≤ ENNReal.ofReal (Real.exp (t * z))} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht))
  have hmgf : ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    have hint : Integrable (fun z : ℝ => Real.exp (t * z)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal t
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hm
    rw [hm]
  have hle1 : ENNReal.ofReal (Real.exp (t * t)) * gaussianReal 0 1 {z : ℝ | t ≤ z} ≤
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    calc ENNReal.ofReal (Real.exp (t * t)) * gaussianReal 0 1 {z : ℝ | t ≤ z}
        ≤ ENNReal.ofReal (Real.exp (t * t)) *
            gaussianReal 0 1
              {z : ℝ | ENNReal.ofReal (Real.exp (t * t)) ≤ ENNReal.ofReal (Real.exp (t * z))} := by
          gcongr
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂gaussianReal 0 1 := hmarkov
      _ = ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := hmgf
  have hpos : ENNReal.ofReal (Real.exp (t * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have htop : ENNReal.ofReal (Real.exp (t * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc gaussianReal 0 1 {z : ℝ | t ≤ z}
      = (ENNReal.ofReal (Real.exp (t * t)))⁻¹ *
          (ENNReal.ofReal (Real.exp (t * t)) * gaussianReal 0 1 {z : ℝ | t ≤ z}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (t * t)))⁻¹ * ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
          ← Real.exp_neg, ← Real.exp_add]
        congr 2
        ring

/-- Continuous Gaussian mechanism on `ℝ` built on Mathlib's `ProbabilityTheory.gaussianReal`
(Definition 3.19 and Proof of Theorem 6.3, `main.tex:292, 666-688`). -/
noncomputable def gaussianMechanism {D : Type*} (q : D → ℝ) (σ : ℝ≥0) (x : D) : Measure ℝ :=
  gaussianReal (q x) (σ ^ 2)

/-- **Continuous Gaussian Mechanism Privacy** (Definition 3.19 & Proof of Theorem 6.3,
`main.tex:292, 666-688`): for a real query `q` of sensitivity `Δ`, privacy parameters `ε > 0`,
`0 < δ ≤ 1`, and noise scale `σ > 0` satisfying
`Δ * √(2 ln (1 / δ)) + Δ² / (2 * σ) ≤ ε * σ` (equivalently `σ = Θ(Δ √(ln(1/δ)) / ε)`),
`gaussianMechanism q σ` is measure-theoretically `(ε, δ)`-differentially private. -/
theorem measureDifferentiallyPrivate_gaussianMechanism {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ ε δ : ℝ} {σ : ℝ≥0}
    (hε : 0 < ε) (hδPos : 0 < δ) (hδLe : δ ≤ 1) (hσPos : 0 < (σ : ℝ))
    (hcal : Δ * Real.sqrt (2 * Real.log (1 / δ)) + Δ ^ 2 / (2 * (σ : ℝ)) ≤ ε * (σ : ℝ))
    (hq : Cslib.Privacy.Sensitivity Adj q Δ) :
    MeasureDifferentiallyPrivate Adj (gaussianMechanism q σ) ε (ENNReal.ofReal δ) := by
  have hvNe : (σ ^ 2 : ℝ≥0) ≠ 0 := by
    intro h0
    have hσ0 : σ = 0 := eq_zero_of_pow_eq_zero h0
    rw [hσ0, NNReal.coe_zero] at hσPos
    exact lt_irrefl 0 hσPos
  have hσR : (0 : ℝ) < (σ : ℝ) ^ 2 := sq_pos_of_pos hσPos
  intro x y hxy S hS
  rw [gaussianMechanism, gaussianMechanism]
  set μ₁ : ℝ := q x
  set μ₂ : ℝ := q y
  set diff : ℝ := μ₁ - μ₂
  by_cases hdiff0 : diff = 0
  · have hμ : μ₁ = μ₂ := sub_eq_zero.mp hdiff0
    rw [hμ]
    exact le_add_right (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le)))
  have hdiffAbsPos : 0 < |diff| := abs_pos.mpr hdiff0
  have hdiffAbsLe : |diff| ≤ Δ := hq hxy
  set good : Set ℝ := {z : ℝ | (z - μ₁) * diff / ((σ : ℝ) ^ 2) + diff ^ 2 / (2 * (σ : ℝ) ^ 2) ≤ ε}
  set bad : Set ℝ := {z : ℝ | ε < (z - μ₁) * diff / ((σ : ℝ) ^ 2) + diff ^ 2 / (2 * (σ : ℝ) ^ 2)}
  have hgoodMeas : MeasurableSet good :=
    measurableSet_le (by fun_prop) measurable_const
  have hbadMeas : MeasurableSet bad :=
    measurableSet_lt measurable_const (by fun_prop)
  have hcover : S ⊆ (S ∩ good) ∪ (S ∩ bad) := by
    intro z hz
    rcases le_or_gt
      ((z - μ₁) * diff / ((σ : ℝ) ^ 2) + diff ^ 2 / (2 * (σ : ℝ) ^ 2)) ε with hg | hb
    · exact Or.inl ⟨hz, hg⟩
    · exact Or.inr ⟨hz, hb⟩
  have hsplit : gaussianReal μ₁ (σ ^ 2) S ≤
      gaussianReal μ₁ (σ ^ 2) (S ∩ good) + gaussianReal μ₁ (σ ^ 2) (S ∩ bad) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hgoodBound : gaussianReal μ₁ (σ ^ 2) (S ∩ good) ≤
      ENNReal.ofReal (Real.exp ε) * gaussianReal μ₂ (σ ^ 2) S := by
    calc gaussianReal μ₁ (σ ^ 2) (S ∩ good)
        = ∫⁻ z in S ∩ good, gaussianPDF μ₁ (σ ^ 2) z := gaussianReal_apply μ₁ hvNe _
      _ ≤ ∫⁻ z in S ∩ good, ENNReal.ofReal (Real.exp ε) * gaussianPDF μ₂ (σ ^ 2) z := by
          refine setLIntegral_mono' (hS.inter hgoodMeas) fun z hz => ?_
          have hgz : (z - μ₁) * diff / ((σ : ℝ) ^ 2) + diff ^ 2 / (2 * (σ : ℝ) ^ 2) ≤ ε := hz.2
          rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [gaussianPDFReal, NNReal.coe_pow]
          have hquad : -(z - μ₁) ^ 2 / (2 * (σ : ℝ) ^ 2) ≤
              ε + -(z - μ₂) ^ 2 / (2 * (σ : ℝ) ^ 2) := by
            have hid :
                -(z - μ₁) ^ 2 / (2 * (σ : ℝ) ^ 2) - (-(z - μ₂) ^ 2 / (2 * (σ : ℝ) ^ 2)) =
                  (z - μ₁) * diff / ((σ : ℝ) ^ 2) + diff ^ 2 / (2 * (σ : ℝ) ^ 2) := by
              have hμ2 : z - μ₂ = (z - μ₁) + diff := by dsimp only [diff]; ring
              rw [hμ2]
              field_simp [hσPos.ne']
              ring
            linarith
          have hcoeff : 0 ≤ (√(2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ := by positivity
          calc (√(2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ * Real.exp (-(z - μ₁) ^ 2 / (2 * (σ : ℝ) ^ 2))
              ≤ (√(2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ *
                  Real.exp (ε + -(z - μ₂) ^ 2 / (2 * (σ : ℝ) ^ 2)) := by gcongr
            _ = Real.exp ε *
                  ((√(2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ *
                    Real.exp (-(z - μ₂) ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
                rw [Real.exp_add]; ring
      _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ z in S ∩ good, gaussianPDF μ₂ (σ ^ 2) z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (Real.exp ε) * gaussianReal μ₂ (σ ^ 2) (S ∩ good) := by
          rw [gaussianReal_apply μ₂ hvNe]
      _ ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal μ₂ (σ ^ 2) S := by
          gcongr
          exact Set.inter_subset_left
  have hbadBound : gaussianReal μ₁ (σ ^ 2) (S ∩ bad) ≤ ENNReal.ofReal δ := by
    set t : ℝ := Real.sqrt (2 * Real.log (1 / δ))
    have hlogNonneg : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδPos).mpr hδLe)
    have htNonneg : 0 ≤ t := Real.sqrt_nonneg _
    have hΔPos : 0 < Δ := lt_of_lt_of_le hdiffAbsPos hdiffAbsLe
    have hcalDiv : t ≤ ε * (σ : ℝ) / Δ - Δ / (2 * (σ : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hcal hΔPos.le
      have h1 : (Δ * t + Δ ^ 2 / (2 * (σ : ℝ))) / Δ = t + Δ / (2 * (σ : ℝ)) := by
        field_simp [hΔPos.ne', hσPos.ne']
      linarith
    have htLe : t ≤ ε * (σ : ℝ) / |diff| - |diff| / (2 * (σ : ℝ)) := by
      have h1 : ε * (σ : ℝ) / Δ ≤ ε * (σ : ℝ) / |diff| :=
        div_le_div_of_nonneg_left (by positivity) hdiffAbsPos hdiffAbsLe
      have h2 : |diff| / (2 * (σ : ℝ)) ≤ Δ / (2 * (σ : ℝ)) :=
        div_le_div_of_nonneg_right hdiffAbsLe (by positivity)
      linarith
    let sgn : ℝ := if 0 < diff then (σ : ℝ) else -(σ : ℝ)
    have hsgnSq : sgn ^ 2 = (σ : ℝ) ^ 2 := by
      dsimp only [sgn]
      split_ifs <;> ring
    have hsgnDiff : sgn * diff = (σ : ℝ) * |diff| := by
      dsimp only [sgn]
      split_ifs with hp
      · rw [abs_of_pos hp]
      · have hn : diff < 0 := lt_of_le_of_ne (not_lt.mp hp) hdiff0
        rw [abs_of_neg hn]
        ring
    have hmapEq : (gaussianReal 0 1).map (fun u : ℝ => sgn * u + μ₁) = gaussianReal μ₁ (σ ^ 2) := by
      have h1 : (gaussianReal 0 1).map (fun u : ℝ => sgn * u) = gaussianReal 0 (σ ^ 2) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          simp only [NNReal.coe_mk, mul_one, hsgnSq, NNReal.coe_pow]
      have h2 : (gaussianReal 0 (σ ^ 2)).map (fun w : ℝ => w + μ₁) = gaussianReal μ₁ (σ ^ 2) := by
        simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := σ ^ 2) μ₁
      rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hpre : (fun u : ℝ => sgn * u + μ₁) ⁻¹' bad ⊆ {u : ℝ | t ≤ u} := by
      intro u hu
      change ε < ((sgn * u + μ₁) - μ₁) * diff / ((σ : ℝ) ^ 2) +
          diff ^ 2 / (2 * (σ : ℝ) ^ 2) at hu
      have hsimp : ((sgn * u + μ₁) - μ₁) * diff / ((σ : ℝ) ^ 2) = u * |diff| / (σ : ℝ) := by
        rw [add_sub_cancel_right]
        have hmul : sgn * u * diff = u * (sgn * diff) := by ring
        rw [hmul, hsgnDiff]
        field_simp [hσPos.ne']
      have hsq : diff ^ 2 = |diff| ^ 2 := (sq_abs diff).symm
      rw [hsimp, hsq] at hu
      have huGt : ε * (σ : ℝ) / |diff| - |diff| / (2 * (σ : ℝ)) < u := by
        have hmul := mul_lt_mul_of_pos_right hu (div_pos hσPos hdiffAbsPos)
        have hlhs : ε * ((σ : ℝ) / |diff|) = ε * (σ : ℝ) / |diff| := by ring
        have hrhs : (u * |diff| / (σ : ℝ) + |diff| ^ 2 / (2 * (σ : ℝ) ^ 2)) *
            ((σ : ℝ) / |diff|) = u + |diff| / (2 * (σ : ℝ)) := by
          field_simp [hσPos.ne', hdiffAbsPos.ne']
        linarith
      exact htLe.trans huGt.le
    calc gaussianReal μ₁ (σ ^ 2) (S ∩ bad)
        ≤ gaussianReal μ₁ (σ ^ 2) bad := measure_mono Set.inter_subset_right
      _ = ((gaussianReal 0 1).map (fun u : ℝ => sgn * u + μ₁)) bad := by rw [hmapEq]
      _ = gaussianReal 0 1 ((fun u : ℝ => sgn * u + μ₁) ⁻¹' bad) :=
          Measure.map_apply (by fun_prop) hbadMeas
      _ ≤ gaussianReal 0 1 {u : ℝ | t ≤ u} := measure_mono hpre
      _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := gaussianReal_std_tail_le_exp htNonneg
      _ = ENNReal.ofReal δ := by
          congr 1
          rw [show t ^ 2 = 2 * Real.log (1 / δ) from Real.sq_sqrt (by positivity),
            show -(2 * Real.log (1 / δ)) / 2 = -Real.log (1 / δ) by ring,
            Real.exp_neg, Real.exp_log (div_pos one_pos hδPos), one_div, inv_inv]
  exact hsplit.trans (add_le_add hgoodBound hbadBound)

end NoiseMechanisms

/-! ### Theorem 6.3: Federated DP & Multi-Round Composition -/

section FLDifferentialPrivacy

/-- Federated record-level adjacency across `N` clients holding disjoint private datasets:
two global dataset tuples `D, D' : Fin N → LocalD` are adjacent if they either coincide or differ
at a single client `i₀` where `Adj i₀ (D i₀) (D' i₀)` holds (Theorem 6.3, `main.tex:659-702`). -/
def ClientAdjacent {N : ℕ} {LocalD : Type*} (Adj : Fin N → LocalD → LocalD → Prop)
    (D D' : Fin N → LocalD) : Prop :=
  D = D' ∨ ∃ i₀ : Fin N, Adj i₀ (D i₀) (D' i₀) ∧ ∀ j : Fin N, j ≠ i₀ → D j = D' j

/-- `ClientAdjacent` is symmetric whenever every per-client adjacency relation is symmetric. -/
theorem clientAdjacent_symm {N : ℕ} {LocalD : Type*} {Adj : Fin N → LocalD → LocalD → Prop}
    (hsym : ∀ i ⦃x y⦄, Adj i x y → Adj i y x) ⦃D D' : Fin N → LocalD⦄
    (h : ClientAdjacent Adj D D') : ClientAdjacent Adj D' D := by
  rcases h with rfl | ⟨i₀, hi₀, hrest⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i₀, hsym i₀ hi₀, fun j hj => (hrest j hj).symm⟩

/-- **Randomized Homomorphic Encryption Preserves Differential Privacy** (`main.tex:672-683`):
applying a randomized (e.g., IND-CPA) encryption map `enc : M → PMF C` after a local `(ε, δ)`-DP
noise mechanism preserves `(ε, δ)`-differential privacy by randomized post-processing
(`Cslib.Privacy.DifferentiallyPrivate.bind`). -/
theorem he_encrypt_preserves_dp {LocalD M C : Type*} {Adj : LocalD → LocalD → Prop}
    {noisyUpdate : LocalD → PMF M} {ε : ℝ} {δ : ℝ≥0∞}
    (hDP : DifferentiallyPrivate Adj noisyUpdate ε δ) (enc : M → PMF C) :
    DifferentiallyPrivate Adj (fun d => (noisyUpdate d).bind enc) ε δ :=
  hDP.bind enc

/-- **Parallel Composition across Federated Clients** (Theorem 6.3,
`main.tex:659-702`): if `N` clients hold disjoint private datasets and each client `i`'s local
noisy-and-encrypted update mechanism `clientMech i : LocalD → PMF C` is `(ε, δ)`-DP (`0 ≤ ε`),
then the joint tuple of all `N` clients' encrypted updates is `(ε, δ)`-DP with respect to
`ClientAdjacent Adj` (with no factor-of-`N` privacy loss and no finiteness restriction on `C`). -/
theorem fl_parallel_composition_dp {N : ℕ} {LocalD C : Type*}
    {Adj : Fin N → LocalD → LocalD → Prop} {clientMech : Fin N → LocalD → PMF C}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hClient : ∀ i : Fin N, DifferentiallyPrivate (Adj i) (clientMech i) ε δ) :
    DifferentiallyPrivate (ClientAdjacent Adj)
      (fun D => indepTuple (fun i => clientMech i (D i))) ε δ := by
  intro D D' hAdj S
  dsimp only
  rcases hAdj with rfl | ⟨i₀, hi₀, hrest⟩
  · exact le_add_right (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)))
  · rw [indepTuple_eq_bind_update (fun i => clientMech i (D i)) i₀,
      indepTuple_eq_bind_update (fun i => clientMech i (D' i)) i₀]
    let K : C → PMF (Fin N → C) := fun c =>
      indepTuple (Function.update (fun i => clientMech i (D i)) i₀ (PMF.pure c))
    have hKeq : ∀ c : C,
        indepTuple (Function.update (fun i => clientMech i (D' i)) i₀ (PMF.pure c)) = K c := by
      intro c
      dsimp only [K]
      congr 1
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, hrest j hj]
    have hbind : ((clientMech i₀ (D' i₀)).bind fun c =>
        indepTuple (Function.update (fun i => clientMech i (D' i)) i₀ (PMF.pure c))) =
        (clientMech i₀ (D' i₀)).bind K := by
      congr 1
      funext c
      exact hKeq c
    rw [hbind]
    exact ((hClient i₀).bind K) hi₀ S

/-- **Single-Round Homomorphic FL Aggregation Differential Privacy**
(Theorem 6.3, `main.tex:659-702`): combining local DP noise injection,
randomized HE encryption, parallel composition across `N` clients, and server-side homomorphic
aggregation (`agg : (Fin N → C) → C`) yields an `(ε, δ)`-differentially private global aggregate
ciphertext. -/
theorem fl_single_round_he_aggregate_dp {N : ℕ} {LocalD M C : Type*}
    {Adj : Fin N → LocalD → LocalD → Prop}
    {noisyUpdate : Fin N → LocalD → PMF M} {enc : M → PMF C}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hLocal : ∀ i : Fin N, DifferentiallyPrivate (Adj i) (noisyUpdate i) ε δ)
    (agg : (Fin N → C) → C) :
    DifferentiallyPrivate (ClientAdjacent Adj)
      (fun D => (indepTuple (fun i => (noisyUpdate i (D i)).bind enc)).map agg) ε δ := by
  have hEnc : ∀ i : Fin N, DifferentiallyPrivate (Adj i)
      (fun d => (noisyUpdate i d).bind enc) ε δ :=
    fun i => he_encrypt_preserves_dp (hLocal i) enc
  exact (fl_parallel_composition_dp hε hEnc).map agg

/-- **Multi-Round FL Advanced Composition** (Proof of Theorem 6.3, `main.tex:691-699`), directly
applying `Cslib.Privacy.DifferentiallyPrivate.advancedComposition`:
if each FL round (given previous global models `history`) is `(ε, δ)`-DP (`0 ≤ ε`) for a symmetric
adjacency relation `Adj`, then `K` adaptive FL rounds are
`(√(2 * K * ln (1 / δ')) * ε + K * ε * (exp ε - 1), K * δ + δ')`-DP for every `δ' > 0`. -/
theorem fl_multi_round_advanced_composition_dp {GlobalD Agg : Type*}
    {Adj : GlobalD → GlobalD → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {roundMech : List Agg → GlobalD → PMF Agg} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hRound : ∀ history : List Agg, DifferentiallyPrivate Adj (roundMech history) ε δ)
    (K : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    DifferentiallyPrivate Adj (Cslib.Privacy.adaptiveComposition roundMech K)
      (Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ')) * ε + (K : ℝ) * ε * (Real.exp ε - 1))
      ((K : ℝ≥0∞) * δ + ENNReal.ofReal δ') :=
  Cslib.Privacy.DifferentiallyPrivate.advancedComposition hsym hε hRound K hδ'

/-- **Multi-Round FL Target Privacy Budget Calibration** (Theorem 6.3, `main.tex:661, 691-701`),
directly applying `Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target`:
calibrating each of `K` FL rounds to per-round parameter
`ε_round = ε₀ / (2 * √(2 * K * ln (1 / δ')))` (with `0 ≤ ε₀ ≤ 8 * ln (1 / δ')`) guarantees global
`(ε₀, K * δ + δ')`-differential privacy across all `K` rounds. -/
theorem fl_multi_round_target_budget_dp {GlobalD Agg : Type*}
    {Adj : GlobalD → GlobalD → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {roundMech : List Agg → GlobalD → PMF Agg} {ε₀ : ℝ} {δ : ℝ≥0∞}
    (K : ℕ) {δ' : ℝ} (hε₀ : 0 ≤ ε₀) (hδ' : 0 < δ')
    (hbudget : ε₀ ≤ 8 * Real.log (1 / δ'))
    (hRound : ∀ history : List Agg, DifferentiallyPrivate Adj (roundMech history)
      (ε₀ / (2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ')))) δ) :
    DifferentiallyPrivate Adj (Cslib.Privacy.adaptiveComposition roundMech K)
      ε₀ ((K : ℝ≥0∞) * δ + ENNReal.ofReal δ') :=
  Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target hsym K hε₀ hδ' hbudget hRound

/-! ### Formalization-Note Counterexamples & End-to-End Non-Vacuity Witness -/

/-- Counterexample showing why `K`-round FL composition cannot keep the unscaled per-round `(ε, 0)`
privacy budget (`main.tex:691-701`): `Cslib.Privacy.randomizedResponse` is `(ln 3, 0)`-DP per
round, yet releasing 2 independent rounds is NOT `(ln 3, 0)`-DP (the likelihood ratio on
`(true, true)` is `9 > 3 = exp (ln 3)`). -/
theorem multi_round_unscaled_dp_counterexample :
    DifferentiallyPrivate (fun _ _ : Bool => True)
      (fun b => Cslib.ProbComp.eval (Cslib.Privacy.randomizedResponse b)) (Real.log 3) 0 ∧
    ¬ DifferentiallyPrivate (fun _ _ : Bool => True)
      (fun b => indepTuple (fun _ : Fin 2 =>
        Cslib.ProbComp.eval (Cslib.Privacy.randomizedResponse b))) (Real.log 3) 0 := by
  refine ⟨Cslib.Privacy.differentiallyPrivate_randomizedResponse, ?_⟩
  intro h2
  have hpt := Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.mp h2
    (x := true) (y := false) trivial (fun _ : Fin 2 => true)
  rw [indepTuple_apply, indepTuple_apply, Fin.prod_univ_two, Fin.prod_univ_two,
    Cslib.Privacy.eval_randomizedResponse_apply, Cslib.Privacy.eval_randomizedResponse_apply,
    Real.exp_log (by norm_num), ENNReal.ofReal_ofNat] at hpt
  simp only [↓reduceIte, Bool.true_eq_false] at hpt
  ennreal_to_real at hpt
  norm_num at hpt

/-- Counterexample showing why releasing unperturbed data-dependent low-sensitivity coordinates
in plaintext alongside noisy encrypted sensitive coordinates (`main.tex:489-517` vs. `main.tex:661`)
breaks `(ε, δ)`-DP for every `ε : ℝ` and every `δ < 1`. -/
theorem unperturbed_plaintext_coordinate_violates_dp {D C : Type*} {Adj : D → D → Prop}
    {x y : D} (hxy : Adj x y) (encMech : D → PMF C) (plainCoord : D → ℝ)
    (hne : plainCoord x ≠ plainCoord y) (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ DifferentiallyPrivate Adj
      (fun d => (encMech d).map (fun c => (c, plainCoord d))) ε δ := by
  intro hDP
  have hS := hDP hxy {p : C × ℝ | p.2 = plainCoord x}
  have hLHS : ((encMech x).map (fun c => (c, plainCoord x))).toOuterMeasure
      {p : C × ℝ | p.2 = plainCoord x} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have h1 : ∀ p : C × ℝ,
        ({p : C × ℝ | p.2 = plainCoord x}).indicator
          ((encMech x).map (fun c => (c, plainCoord x))) p =
        ((encMech x).map (fun c => (c, plainCoord x))) p := by
      intro p
      by_cases hp : p.2 = plainCoord x
      · exact Set.indicator_of_mem hp _
      · rw [Set.indicator_of_notMem hp, PMF.map_apply]
        symm
        refine tsum_eq_zero_iff.mpr fun c => ?_
        split_ifs with heq
        · exfalso
          exact hp (congrArg Prod.snd heq)
        · rfl
    simp_rw [h1]
    exact ((encMech x).map (fun c => (c, plainCoord x))).tsum_coe
  have hRHS : ((encMech y).map (fun c => (c, plainCoord y))).toOuterMeasure
      {p : C × ℝ | p.2 = plainCoord x} = 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun p => ?_
    by_cases hp : p.2 = plainCoord x
    · rw [Set.indicator_of_mem hp, PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun c => ?_
      split_ifs with heq
      · exfalso
        have hpy : p.2 = plainCoord y := congrArg Prod.snd heq
        exact hne (hp.symm.trans hpy)
      · rfl
    · exact Set.indicator_of_notMem hp _
  rw [hLHS, hRHS, mul_zero, zero_add] at hS
  exact not_lt_of_ge hS hδ

/-- Unit-step adjacency on integer client datasets `|x - y| ≤ 1`. -/
def unitIntAdjacent (_ : Fin 2) (x y : ℤ) : Prop :=
  |(x : ℝ) - (y : ℝ)| ≤ 1

/-- Concrete end-to-end non-vacuity witness combining:
2 federated clients holding bounded integer updates (`unitIntAdjacent`),
calibrated discrete Laplace noise (`ε = 1`, `Δ = 1`),
RLWE encryption over `(ℤ/17ℤ)[X]/(X^4 + 1)`,
and weighted homomorphic aggregation — jointly witnessing exact single-round `(1, 0)`-DP
and `3`-round advanced composition (`Theorem 6.3`). -/
theorem fl_he_dp_end_to_end_nonvacuity :
    ∃ (f : Polynomial (ZMod 17))
      (roundMech : (Fin 2 → ℤ) → PMF (RLWECiphertext 17 f)),
      DifferentiallyPrivate (ClientAdjacent unitIntAdjacent) roundMech 1 0 ∧
      DifferentiallyPrivate (ClientAdjacent unitIntAdjacent)
        (Cslib.Privacy.adaptiveComposition (fun _ => roundMech) 3)
        (Real.sqrt (2 * (3 : ℝ) * Real.log (1 / (1 / 10 : ℝ))) * 1 +
          (3 : ℝ) * 1 * (Real.exp 1 - 1))
        ((3 : ℝ≥0∞) * 0 + ENNReal.ofReal (1 / 10 : ℝ)) := by
  let f : Polynomial (ZMod 17) := Polynomial.X ^ 4 + 1
  let mk : Polynomial (ZMod 17) →+* RLWERing 17 f := Ideal.Quotient.mk _
  let E := rlweExactLinearScheme 17 f (mk (Polynomial.X ^ 2 + 3)) (mk (Polynomial.X + 1))
    (mk (Polynomial.X + 2))
  let pk : RLWEPublicKey 17 f :=
    rlweKeyGenFrom (mk (Polynomial.X ^ 2 + 3)) (mk (Polynomial.X + 1)) 0
  let noisy : Fin 2 → ℤ → PMF ℤ := fun _ =>
    Cslib.Privacy.addNoise id (Cslib.Privacy.discreteLaplace (1 / 1) (by positivity))
  let enc : ℤ → PMF (RLWECiphertext 17 f) := fun z => E.encrypt pk (z : RLWERing 17 f)
  let α : Fin 2 → RLWERing 17 f := ![mk 1, mk 1]
  let roundMech : (Fin 2 → ℤ) → PMF (RLWECiphertext 17 f) := fun D =>
    (indepTuple (fun i => (noisy i (D i)).bind enc)).map (E.weightedAggregate pk α)
  have hLocal : ∀ i : Fin 2, DifferentiallyPrivate (unitIntAdjacent i) (noisy i) 1 0 := fun i =>
    dp_discreteLaplace_scalar (Δ := 1) (ε := 1) one_pos (fun _ _ hxy => hxy) one_pos
  have hSingle : DifferentiallyPrivate (ClientAdjacent unitIntAdjacent) roundMech 1 0 :=
    fl_single_round_he_aggregate_dp zero_le_one hLocal (E.weightedAggregate pk α)
  have hSym : ∀ ⦃D D' : Fin 2 → ℤ⦄,
      ClientAdjacent unitIntAdjacent D D' → ClientAdjacent unitIntAdjacent D' D :=
    clientAdjacent_symm (fun _ _ _ h => by unfold unitIntAdjacent at h ⊢; rwa [abs_sub_comm])
  have hMulti := fl_multi_round_advanced_composition_dp hSym zero_le_one
    (roundMech := fun _ => roundMech) (fun _ => hSingle) 3 (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨f, roundMech, hSingle, hMulti⟩

end FLDifferentialPrivacy

end Papers.arxiv_2504_03002
