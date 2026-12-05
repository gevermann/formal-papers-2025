module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 10", arXiv:2504.04593 (v1), https://arxiv.org/abs/2504.04593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Topology.FixedPoint.AdmissibleContraction
public import PaperLib.Topology.FixedPoint.JungckContraction
public import Papers.arxiv_2504_04593.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Refutation of Mishra and Tripathi's Common Fixed Point Assertions

Formalizes Section 5 (`\section{\cite{MishTrip}'s mappings}`) of Laurence Boxer, *Remarks on
Fixed Point Assertions in Digital Topology, 10* (`arXiv:2504.04593v1`):
1. Assertions 5.1 and 5.3 and Example 5.2: refutation via $(\mathbb{Z}, |\cdot-\cdot|, c_1)$ with
   $H(x) = 0$, $G(x) = x + 1$, and $\rho = 1/2$ (even without uniqueness).
2. Definition 5.4: Jungck's sequential compatibility
   (`Function.MetricCompatible`).
3. Assertion 5.5: proved false in general (`not_mishTripAssertionCor`)
   via an explicit non-uniformly-discrete metric on $\mathbb{N} \subset \mathbb{Z}$, while
   vacuously true under uniform discreteness because the carrier collapses to a subsingleton.

## Main declarations

- `MishTripAssertion31`, `mishTripAssertion31_def`, `MishTripAssertion32`,
  `mishTripAssertion32_def`, `mishTripCounterexampleImage`, `mishTripCounterexampleMetric`,
  `mishTripCounterexampleH`, `mishTripCounterexampleG`,
  `range_mishTripCounterexampleH_subset_range_G`, `mishTripCounterexample_contraction`,
  `not_exists_isFixedPt_mishTripCounterexampleG`, `not_mishTripAssertion31_exists`,
  `not_mishTripAssertion31`, `not_mishTripAssertion32_exists`, `not_mishTripAssertion32`.
- `MishTripAssertionCor`, `mishTripAssertionCor_def`, `not_mishTripAssertionCor`,
  `injective_of_strictMono_coord0`, `subsingleton_of_mishTripCor_isUniformlyDiscreteSpace`,
  `metricCompatible_of_mishTripCor_isUniformlyDiscreteSpace`.

## Source correspondence (`main-4-6-25.tex`, `arXiv:2504.04593v1`)

- `\label{MishTrip3.1}`: `MishTripAssertion31`, `not_mishTripAssertion31_exists`,
  `not_mishTripAssertion31`.
- `\label{MishTripCounterexample}`: `mishTripCounterexampleImage`, `mishTripCounterexampleMetric`,
  `mishTripCounterexampleH`, `mishTripCounterexampleG`,
  `range_mishTripCounterexampleH_subset_range_G`, `mishTripCounterexample_contraction`,
  `not_exists_isFixedPt_mishTripCounterexampleG`.
- `\label{MishTrip3.2}`: `MishTripAssertion32`, `not_mishTripAssertion32_exists`,
  `not_mishTripAssertion32`.
- `\label{compatibleDef}`: `Function.MetricCompatible`.
- `\label{MishTripCor}`: `MishTripAssertionCor`, `not_mishTripAssertionCor`,
  `subsingleton_of_mishTripCor_isUniformlyDiscreteSpace`,
  `metricCompatible_of_mishTripCor_isUniformlyDiscreteSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_04593

open Filter Function Set
open scoped Topology

/-! ### 1. Assertions 5.1 and 5.3 and Boxer's Counterexample on $\mathbb{Z}$ -/

section MishraTripathiAssertions

/-- Claimed common fixed-point property for pairs $G, H : Y \to Y$ on a nonempty digital metric
space $(Y, \theta, \kappa)$ ($Y \subseteq \mathbb{Z}^n$) with $H(Y) \subseteq G(Y)$ and
$\theta(Hx, Hy) \le \rho\,\theta(Gx, Gy)$ for some $0 \le \rho < 1$. -/
def MishTripAssertion31 : Prop :=
  ∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
    (G H : I.carrier → I.carrier) (ρ : ℝ), range H ⊆ range G → 0 ≤ ρ → ρ < 1 →
    (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
      ρ * @dist I.carrier m.toDist (G x) (G y)) →
    ∃! z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z

/-- Definitional unfolding of `MishTripAssertion31`. -/
lemma mishTripAssertion31_def :
    MishTripAssertion31 =
      (∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
        (G H : I.carrier → I.carrier) (ρ : ℝ), range H ⊆ range G → 0 ≤ ρ → ρ < 1 →
        (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
          ρ * @dist I.carrier m.toDist (G x) (G y)) →
        ∃! z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z) := by rfl

/-- Claimed common fixed-point property for pairs $G, H : Y \to Y$ on a nonempty digital metric
space $(Y, \theta, \kappa)$ ($Y \subseteq \mathbb{Z}^n$) with
$\theta(Hx, Hy) \le \rho\,\theta(Gx, Gy)$ for some $0 \le \rho < 1$ (omitting range
inclusion). -/
def MishTripAssertion32 : Prop :=
  ∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
    (G H : I.carrier → I.carrier) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
    (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
      ρ * @dist I.carrier m.toDist (G x) (G y)) →
    ∃! z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z

/-- Definitional unfolding of `MishTripAssertion32`. -/
lemma mishTripAssertion32_def :
    MishTripAssertion32 =
      (∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
        (G H : I.carrier → I.carrier) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
        (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
          ρ * @dist I.carrier m.toDist (G x) (G y)) →
        ∃! z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z) := by rfl

/-- The ambient digital image $(\mathbb{Z}, c_1)$ on the integers. -/
def mishTripCounterexampleImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos univ Set.univ_nonempty

/-- Definitional unfolding of `mishTripCounterexampleImage`. -/
lemma mishTripCounterexampleImage_def :
    mishTripCounterexampleImage =
      SimpleGraph.cuDigitalImage 1 1 Nat.one_pos univ Set.univ_nonempty := by rfl

/-- The carrier of `mishTripCounterexampleImage` is `univ`. -/
@[simp]
lemma mishTripCounterexampleImage_carrier : mishTripCounterexampleImage.carrier = univ := by
  rw [mishTripCounterexampleImage_def, SimpleGraph.cuDigitalImage_carrier]

/-- The standard metric $\theta(x, y) = |x - y|$ on `mishTripCounterexampleImage.carrier`. -/
@[instance_reducible]
noncomputable def mishTripCounterexampleMetric :
    MetricSpace mishTripCounterexampleImage.carrier :=
  subsetLpMetricSpace (n := 1) mishTripCounterexampleImage.carrier le_rfl

/-- Definitional unfolding of `mishTripCounterexampleMetric`. -/
lemma mishTripCounterexampleMetric_def :
    mishTripCounterexampleMetric =
      subsetLpMetricSpace (n := 1) mishTripCounterexampleImage.carrier le_rfl := by rfl

/-- The constant map $H(x) = 0$ on $\mathbb{Z}$. -/
def mishTripCounterexampleH :
    mishTripCounterexampleImage.carrier → mishTripCounterexampleImage.carrier :=
  fun _ ↦ ⟨fun _ ↦ 0, by simp [mishTripCounterexampleImage_carrier]⟩

/-- Coordinate evaluation of `mishTripCounterexampleH`. -/
@[simp]
lemma mishTripCounterexampleH_apply (x : mishTripCounterexampleImage.carrier) (i : Fin 1) :
    (mishTripCounterexampleH x).1 i = 0 := by rfl

/-- The translation map $G(x) = x + 1$ on $\mathbb{Z}$. -/
def mishTripCounterexampleG (x : mishTripCounterexampleImage.carrier) :
    mishTripCounterexampleImage.carrier :=
  ⟨fun _ ↦ x.1 0 + 1, by simp [mishTripCounterexampleImage_carrier]⟩

/-- Coordinate evaluation of `mishTripCounterexampleG`. -/
@[simp]
lemma mishTripCounterexampleG_apply (x : mishTripCounterexampleImage.carrier) (i : Fin 1) :
    (mishTripCounterexampleG x).1 i = x.1 0 + 1 := by rfl

/-- $H(\mathbb{Z}) \subseteq G(\mathbb{Z})$ since $0 = G(-1)$. -/
theorem range_mishTripCounterexampleH_subset_range_G :
    range mishTripCounterexampleH ⊆ range mishTripCounterexampleG := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨fun _ ↦ -1, by simp [mishTripCounterexampleImage_carrier]⟩, ?_⟩
  ext i; fin_cases i; simp

/-- $\theta(Hx, Hy) = 0 \le \frac{1}{2} \theta(Gx, Gy)$ for all $x, y \in \mathbb{Z}$. -/
theorem mishTripCounterexample_contraction (x y : mishTripCounterexampleImage.carrier) :
    @dist mishTripCounterexampleImage.carrier mishTripCounterexampleMetric.toDist
      (mishTripCounterexampleH x) (mishTripCounterexampleH y) ≤ (1 / 2 : ℝ) *
      @dist mishTripCounterexampleImage.carrier mishTripCounterexampleMetric.toDist
        (mishTripCounterexampleG x) (mishTripCounterexampleG y) := by
  have hH : mishTripCounterexampleH x = mishTripCounterexampleH y := by ext i; simp
  rw [hH, @dist_self _ mishTripCounterexampleMetric.toPseudoMetricSpace _]
  exact mul_nonneg (by norm_num)
    (@dist_nonneg _ mishTripCounterexampleMetric.toPseudoMetricSpace _ _)

/-- $G(x) = x + 1$ has no fixed point in $\mathbb{Z}$. -/
theorem not_exists_isFixedPt_mishTripCounterexampleG :
    ¬ ∃ z : mishTripCounterexampleImage.carrier, IsFixedPt mishTripCounterexampleG z := by
  rintro ⟨z, hz⟩; have h0 := congrArg (fun v : mishTripCounterexampleImage.carrier ↦ v.1 0) hz
  simp only [mishTripCounterexampleG_apply] at h0; omega

/-- Refutation of Assertion 5.1 even without uniqueness of the common fixed point. -/
theorem not_mishTripAssertion31_exists :
    ¬ ∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
        (G H : I.carrier → I.carrier) (ρ : ℝ), range H ⊆ range G → 0 ≤ ρ → ρ < 1 →
        (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
          ρ * @dist I.carrier m.toDist (G x) (G y)) →
        ∃ z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z := by
  intro h31
  obtain ⟨z, hzG, _⟩ := h31 mishTripCounterexampleImage mishTripCounterexampleMetric
    mishTripCounterexampleG mishTripCounterexampleH (1 / 2 : ℝ)
    range_mishTripCounterexampleH_subset_range_G (by norm_num) (by norm_num)
    mishTripCounterexample_contraction
  exact not_exists_isFixedPt_mishTripCounterexampleG ⟨z, hzG⟩

/-- Refutation of `MishTripAssertion31` via the integer translation counterexample. -/
theorem not_mishTripAssertion31 : ¬ MishTripAssertion31 := fun h31 ↦
  not_mishTripAssertion31_exists fun {_} I m G H ρ hr h0 h1 hc ↦
    let ⟨z, hz, _⟩ := h31 I m G H ρ hr h0 h1 hc; ⟨z, hz⟩

/-- Refutation of Assertion 5.3 even without uniqueness of the common fixed point. -/
theorem not_mishTripAssertion32_exists :
    ¬ ∀ {n : ℕ} (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
        (G H : I.carrier → I.carrier) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
        (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
          ρ * @dist I.carrier m.toDist (G x) (G y)) →
        ∃ z : I.carrier, IsFixedPt G z ∧ IsFixedPt H z := by
  intro h32
  obtain ⟨z, hzG, _⟩ := h32 mishTripCounterexampleImage mishTripCounterexampleMetric
    mishTripCounterexampleG mishTripCounterexampleH (1 / 2 : ℝ) (by norm_num) (by norm_num)
    mishTripCounterexample_contraction
  exact not_exists_isFixedPt_mishTripCounterexampleG ⟨z, hzG⟩

/-- Refutation of `MishTripAssertion32` via the integer translation counterexample. -/
theorem not_mishTripAssertion32 : ¬ MishTripAssertion32 := fun h32 ↦
  not_mishTripAssertion32_exists fun {_} I m G H ρ h0 h1 hc ↦
    let ⟨z, hz, _⟩ := h32 I m G H ρ h0 h1 hc; ⟨z, hz⟩

end MishraTripathiAssertions

/-! ### 2. Assertion 5.5: Counterexample and Uniform-Discrete Collapse -/

section MishraTripathiCorollary

/-- Claimed compatibility property for strictly increasing mappings $G, H : Y \to Y$
($Y \subseteq \mathbb{Z}$) with $H(Y) \subseteq G(Y)$ and
$\theta(Hx, Hy) \le \rho\,\theta(Gx, Gy)$. -/
def MishTripAssertionCor : Prop :=
  ∀ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
    (G H : I.carrier → I.carrier) (ρ : ℝ),
    StrictMono (fun x : I.carrier ↦ (G x).1 0) →
    StrictMono (fun x : I.carrier ↦ (H x).1 0) →
    range H ⊆ range G → 0 ≤ ρ → ρ < 1 →
    (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
      ρ * @dist I.carrier m.toDist (G x) (G y)) →
    @Function.MetricCompatible I.carrier m.toPseudoMetricSpace G H

/-- Definitional unfolding of `MishTripAssertionCor`. -/
lemma mishTripAssertionCor_def :
    MishTripAssertionCor =
      (∀ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
        (G H : I.carrier → I.carrier) (ρ : ℝ),
        StrictMono (fun x : I.carrier ↦ (G x).1 0) →
        StrictMono (fun x : I.carrier ↦ (H x).1 0) →
        range H ⊆ range G → 0 ≤ ρ → ρ < 1 →
        (∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
          ρ * @dist I.carrier m.toDist (G x) (G y)) →
        @Function.MetricCompatible I.carrier m.toPseudoMetricSpace G H) := by rfl

private def mishTripNatImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos {x : Fin 1 → ℤ | 0 ≤ x 0} ⟨0, by simp⟩

private lemma mishTripNatImage_carrier :
    mishTripNatImage.carrier = {x : Fin 1 → ℤ | 0 ≤ x 0} := by
  unfold mishTripNatImage; exact SimpleGraph.cuDigitalImage_carrier _ _ _ _ _

private lemma mem_mishTripNatImage_carrier {x : Fin 1 → ℤ} :
    x ∈ mishTripNatImage.carrier ↔ 0 ≤ x 0 := by
  rw [mishTripNatImage_carrier]; rfl

private noncomputable def mishTripU : ℕ → ℝ
  | 0 => 0
  | m + 1 => if (m + 1) % 2 = 0 then (1 / 2 : ℝ) * mishTripU ((m + 1) / 2)
      else 1 + 1 / (((m + 1 : ℕ) : ℝ) + 10)

private lemma mishTripU_zero : mishTripU 0 = 0 := by rw [mishTripU]

private lemma mishTripU_even {m : ℕ} (hm : 0 < m) (heven : m % 2 = 0) :
    mishTripU m = (1 / 2 : ℝ) * mishTripU (m / 2) := by
  cases m with | zero => omega | succ k => rw [mishTripU]; simp [heven]

private lemma mishTripU_odd {m : ℕ} (hodd : m % 2 = 1) :
    mishTripU m = 1 + 1 / ((m : ℝ) + 10) := by
  cases m with | zero => simp at hodd | succ k => rw [mishTripU]; simp [hodd]

private lemma mishTripU_bounds {m : ℕ} (hm : 0 < m) : 0 < mishTripU m ∧ mishTripU m ≤ 12 / 11 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
    · rw [mishTripU_even hm heven]
      obtain ⟨_, _⟩ := ih (m / 2) (by omega) (by omega)
      exact ⟨by positivity, by linarith⟩
    · rw [mishTripU_odd hodd]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hden : (11 : ℝ) ≤ (m : ℝ) + 10 := by linarith
      exact ⟨by positivity, by linarith [one_div_le_one_div_of_le (by norm_num) hden]⟩

private lemma mishTripU_gt_one_of_odd {m : ℕ} (hodd : m % 2 = 1) : 1 < mishTripU m := by
  rw [mishTripU_odd hodd]; linarith [(by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 10))]

private lemma mishTripU_le_six_elevenths_of_even {m : ℕ} (hm : 0 < m) (heven : m % 2 = 0) :
    mishTripU m ≤ 6 / 11 := by
  rw [mishTripU_even hm heven]; linarith [(mishTripU_bounds (by omega : 0 < m / 2)).2]

private lemma mishTripU_injective : Function.Injective mishTripU := by
  intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb; · rfl
      linarith [(mishTripU_bounds hb).1, mishTripU_zero]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · linarith [(mishTripU_bounds ha).1, mishTripU_zero]
      · rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · rw [mishTripU_even ha ha0, mishTripU_even hb hb0] at hab
          have hdiv := ih (a / 2) (by omega) (by linarith : mishTripU (a / 2) = mishTripU (b / 2))
          omega
        · linarith [mishTripU_le_six_elevenths_of_even ha ha0, mishTripU_gt_one_of_odd hb1]
        · linarith [mishTripU_gt_one_of_odd ha1, mishTripU_le_six_elevenths_of_even hb hb0]
        · rw [mishTripU_odd ha1, mishTripU_odd hb1] at hab
          have hinv : (1 : ℝ) / ((a : ℝ) + 10) = 1 / ((b : ℝ) + 10) := by linarith
          have hmul := (div_eq_div_iff (by positivity : (a : ℝ) + 10 ≠ 0)
            (by positivity : (b : ℝ) + 10 ≠ 0)).mp hinv
          exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))

private noncomputable def mishTripNatEmbed (x : mishTripNatImage.carrier) : ℝ :=
  mishTripU (x.1 0).toNat

private lemma mishTripNatEmbed_injective : Function.Injective mishTripNatEmbed := by
  intro x y hxy
  have hnat : (x.1 0).toNat = (y.1 0).toNat := mishTripU_injective hxy
  have hx0 : 0 ≤ x.1 0 := mem_mishTripNatImage_carrier.mp x.2
  have hy0 : 0 ≤ y.1 0 := mem_mishTripNatImage_carrier.mp y.2
  exact Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; omega)

@[instance_reducible]
private noncomputable def mishTripNatMetric : MetricSpace mishTripNatImage.carrier :=
  @MetricSpace.induced mishTripNatImage.carrier ℝ mishTripNatEmbed
    mishTripNatEmbed_injective inferInstance

private def mishTripNatG (x : mishTripNatImage.carrier) : mishTripNatImage.carrier :=
  ⟨fun _ ↦ x.1 0 + 1,
    mem_mishTripNatImage_carrier.mpr (by have := mem_mishTripNatImage_carrier.mp x.2; omega)⟩

private def mishTripNatH (x : mishTripNatImage.carrier) : mishTripNatImage.carrier :=
  ⟨fun _ ↦ 2 * x.1 0 + 2,
    mem_mishTripNatImage_carrier.mpr (by have := mem_mishTripNatImage_carrier.mp x.2; omega)⟩

private lemma mishTripU_two_pow (n : ℕ) : mishTripU (2 ^ n) = (1 / 2 : ℝ) ^ n * (12 / 11) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, mishTripU_odd (by norm_num)]; norm_num
  | succ n ih =>
    have heven : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ']; omega
    rw [mishTripU_even (by positivity) heven,
      show 2 ^ (n + 1) / 2 = 2 ^ n by rw [pow_succ']; omega, ih]; ring

private lemma lt_iff_coord0_lt {I : SimpleGraph.DigitalImage 1} (x y : I.carrier) :
    x < y ↔ x.1 0 < y.1 0 := by
  rw [← Subtype.coe_lt_coe, Pi.lt_def, Fin.exists_fin_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ by rw [Fin.eq_zero i]; exact h.le, h⟩⟩

/-- Refutation of Assertion 5.5 via an explicit non-uniformly-discrete
metric on $\mathbb{N} \subset \mathbb{Z}$ with $G(k) = k + 1$, $H(k) = 2k + 2$, and
$\rho = 1 / 2$. -/
theorem not_mishTripAssertionCor : ¬ MishTripAssertionCor := by
  intro hcor
  have hGmono : StrictMono (fun x : mishTripNatImage.carrier ↦ (mishTripNatG x).1 0) :=
    fun x y hxy ↦ by have := (lt_iff_coord0_lt x y).mp hxy; change x.1 0 + 1 < y.1 0 + 1; omega
  have hHmono : StrictMono (fun x : mishTripNatImage.carrier ↦ (mishTripNatH x).1 0) :=
    fun x y hxy ↦ by
      have := (lt_iff_coord0_lt x y).mp hxy; change 2 * x.1 0 + 2 < 2 * y.1 0 + 2; omega
  have hrange : range mishTripNatH ⊆ range mishTripNatG := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨fun _ ↦ 2 * x.1 0 + 1, mem_mishTripNatImage_carrier.mpr
      (by have := mem_mishTripNatImage_carrier.mp x.2; omega)⟩, ?_⟩
    ext i; fin_cases i; change 2 * x.1 0 + 1 + 1 = 2 * x.1 0 + 2; ring
  have hH_half_G : ∀ x : mishTripNatImage.carrier,
      mishTripNatEmbed (mishTripNatH x) = (1 / 2 : ℝ) * mishTripNatEmbed (mishTripNatG x) := by
    intro x; have hx0 : 0 ≤ x.1 0 := mem_mishTripNatImage_carrier.mp x.2
    have hGnat : ((mishTripNatG x).1 0).toNat = (x.1 0).toNat + 1 := by
      change (x.1 0 + 1).toNat = (x.1 0).toNat + 1; omega
    have hHnat : ((mishTripNatH x).1 0).toNat = 2 * ((x.1 0).toNat + 1) := by
      change (2 * x.1 0 + 2).toNat = 2 * ((x.1 0).toNat + 1); omega
    simp only [mishTripNatEmbed, hHnat, hGnat]
    rw [mishTripU_even (m := 2 * ((x.1 0).toNat + 1)) (by omega) (by omega),
      Nat.mul_div_right _ zero_lt_two]
  have hcontr : ∀ x y : mishTripNatImage.carrier,
      @dist mishTripNatImage.carrier mishTripNatMetric.toDist (mishTripNatH x) (mishTripNatH y) ≤
      (1 / 2 : ℝ) * @dist mishTripNatImage.carrier mishTripNatMetric.toDist
        (mishTripNatG x) (mishTripNatG y) := fun x y ↦ by
    change dist (mishTripNatEmbed (mishTripNatH x)) (mishTripNatEmbed (mishTripNatH y)) ≤
      (1 / 2 : ℝ) * dist (mishTripNatEmbed (mishTripNatG x)) (mishTripNatEmbed (mishTripNatG y))
    rw [hH_half_G x, hH_half_G y, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcomp := hcor mishTripNatImage mishTripNatMetric mishTripNatG mishTripNatH (1 / 2 : ℝ)
    hGmono hHmono hrange (by norm_num) (by norm_num) hcontr
  let xseq : ℕ → mishTripNatImage.carrier := fun n ↦ ⟨fun _ ↦ ((2 ^ n : ℕ) : ℤ) - 1,
    mem_mishTripNatImage_carrier.mpr
      (Int.sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n)))⟩
  let t₀ : mishTripNatImage.carrier := ⟨fun _ ↦ 0, mem_mishTripNatImage_carrier.mpr le_rfl⟩
  have ht0 : mishTripNatEmbed t₀ = 0 := by change mishTripU (0 : ℤ).toNat = 0; simp [mishTripU_zero]
  have hhalf_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hG_dist : ∀ n : ℕ, @dist mishTripNatImage.carrier mishTripNatMetric.toDist
      (mishTripNatG (xseq n)) t₀ = (1 / 2 : ℝ) ^ n * (12 / 11) := fun n ↦ by
    have hnat : ((mishTripNatG (xseq n)).1 0).toNat = 2 ^ n := by
      change (((2 ^ n : ℕ) : ℤ) - 1 + 1).toNat = 2 ^ n; rw [sub_add_cancel, Int.toNat_natCast]
    change |mishTripNatEmbed (mishTripNatG (xseq n)) - mishTripNatEmbed t₀| = _
    rw [ht0, sub_zero, mishTripNatEmbed, hnat, mishTripU_two_pow, abs_of_pos (by positivity)]
  have hH_dist : ∀ n : ℕ, @dist mishTripNatImage.carrier mishTripNatMetric.toDist
      (mishTripNatH (xseq n)) t₀ = (1 / 2 : ℝ) ^ (n + 1) * (12 / 11) := fun n ↦ by
    have hnat : ((mishTripNatH (xseq n)).1 0).toNat = 2 ^ (n + 1) := by
      change (2 * (((2 ^ n : ℕ) : ℤ) - 1) + 2).toNat = 2 ^ (n + 1)
      rw [show (2 * (((2 ^ n : ℕ) : ℤ) - 1) + 2 : ℤ) = ((2 ^ (n + 1) : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    change |mishTripNatEmbed (mishTripNatH (xseq n)) - mishTripNatEmbed t₀| = _
    rw [ht0, sub_zero, mishTripNatEmbed, hnat, mishTripU_two_pow, abs_of_pos (by positivity)]
  have hG_tend : @Tendsto ℕ mishTripNatImage.carrier (fun n ↦ mishTripNatG (xseq n)) atTop
      (@nhds _ mishTripNatMetric.toUniformSpace.toTopologicalSpace t₀) := by
    rw [@tendsto_iff_dist_tendsto_zero _ _ mishTripNatMetric.toPseudoMetricSpace]
    simpa only [hG_dist, zero_mul] using hhalf_pow.mul_const (12 / 11 : ℝ)
  have hH_tend : @Tendsto ℕ mishTripNatImage.carrier (fun n ↦ mishTripNatH (xseq n)) atTop
      (@nhds _ mishTripNatMetric.toUniformSpace.toTopologicalSpace t₀) := by
    rw [@tendsto_iff_dist_tendsto_zero _ _ mishTripNatMetric.toPseudoMetricSpace]
    simpa [hH_dist, Function.comp_def] using
      (hhalf_pow.comp (tendsto_add_atTop_nat 1)).mul_const (12 / 11 : ℝ)
  have hlim := hcomp xseq t₀ hG_tend hH_tend
  have hbound : ∀ n : ℕ, (5 / 11 : ℝ) ≤ @dist mishTripNatImage.carrier mishTripNatMetric.toDist
      (mishTripNatG (mishTripNatH (xseq n))) (mishTripNatH (mishTripNatG (xseq n))) := fun n ↦ by
    have hGH_nat : ((mishTripNatG (mishTripNatH (xseq n))).1 0).toNat = 2 ^ (n + 1) + 1 := by
      change (2 * (((2 ^ n : ℕ) : ℤ) - 1) + 2 + 1).toNat = 2 ^ (n + 1) + 1
      rw [show (2 * (((2 ^ n : ℕ) : ℤ) - 1) + 2 + 1 : ℤ) = ((2 ^ (n + 1) + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    have hHG_nat : ((mishTripNatH (mishTripNatG (xseq n))).1 0).toNat = 2 * (2 ^ n + 1) := by
      change (2 * (((2 ^ n : ℕ) : ℤ) - 1 + 1) + 2).toNat = 2 * (2 ^ n + 1)
      rw [show (2 * (((2 ^ n : ℕ) : ℤ) - 1 + 1) + 2 : ℤ) = ((2 * (2 ^ n + 1) : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    have hGH_gt : (1 : ℝ) < mishTripNatEmbed (mishTripNatG (mishTripNatH (xseq n))) := by
      rw [mishTripNatEmbed, hGH_nat]; exact mishTripU_gt_one_of_odd (by rw [pow_succ']; omega)
    have hHG_le : mishTripNatEmbed (mishTripNatH (mishTripNatG (xseq n))) ≤ 6 / 11 := by
      rw [mishTripNatEmbed, hHG_nat]
      exact mishTripU_le_six_elevenths_of_even (by positivity) (by omega)
    change (5 / 11 : ℝ) ≤ |mishTripNatEmbed (mishTripNatG (mishTripNatH (xseq n))) -
      mishTripNatEmbed (mishTripNatH (mishTripNatG (xseq n)))|
    exact le_trans (by linarith) (le_abs_self _)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound]

/-- Any self-map $f : Y \to Y$ on a 1D digital image `I : SimpleGraph.DigitalImage 1` whose
first coordinate is strictly monotone is injective. -/
theorem injective_of_strictMono_coord0 {I : SimpleGraph.DigitalImage 1}
    {f : I.carrier → I.carrier} (hf : StrictMono (fun x : I.carrier ↦ (f x).1 0)) :
    Injective f := by
  intro x y hxy; by_contra hne
  have h0 : x.1 0 ≠ y.1 0 := fun h ↦ hne (Subtype.ext (funext fun i ↦ by fin_cases i; exact h))
  have hf0 : (f x).1 0 = (f y).1 0 := congrArg (fun v ↦ v.1 0) hxy
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · have := hf ((lt_iff_coord0_lt x y).mpr hlt); dsimp only at this; linarith
  · have := hf ((lt_iff_coord0_lt y x).mpr hgt); dsimp only at this; linarith

/-- On any uniformly discrete digital metric space, if $H$ is injective, $H(Y) \subseteq G(Y)$,
and $d(Hx, Hy) \le \rho\,d(Gx, Gy)$ for some $0 \le \rho < 1$, then $Y$ has cardinality at most
one (`Subsingleton I.carrier`, hence `#I.carrier = 1` by nonemptiness). -/
theorem subsingleton_of_mishTripCor_isUniformlyDiscreteSpace {n : ℕ}
    (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
    (hud : @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace)
    (G H : I.carrier → I.carrier) (ρ : ℝ) (hH : Injective H) (hrange : range H ⊆ range G)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
      ρ * @dist I.carrier m.toDist (G x) (G y)) : Subsingleton I.carrier := by
  classical
  refine ⟨fun x₀ y₀ ↦ ?_⟩; by_contra hne0
  obtain ⟨ε, hε, hsep⟩ :=
    (@Metric.isUniformlyDiscreteSpace_iff_lt I.carrier m.toPseudoMetricSpace).mp hud
  have hlift : ∀ p : I.carrier × I.carrier, ∃ q : I.carrier × I.carrier,
      G q.1 = H p.1 ∧ G q.2 = H p.2 := fun p ↦
    let ⟨a, ha⟩ := hrange (mem_range_self p.1); let ⟨b, hb⟩ := hrange (mem_range_self p.2)
    ⟨(a, b), ha, hb⟩
  choose next hnext using hlift
  let seq : ℕ → I.carrier × I.carrier := Nat.rec (x₀, y₀) (fun _ p ↦ next p)
  have hseq_ne : ∀ k : ℕ, (seq k).1 ≠ (seq k).2 := by
    intro k; induction k with
    | zero => exact hne0
    | succ k ih =>
      intro heq; have hGeq : G (seq (k + 1)).1 = G (seq (k + 1)).2 := congrArg G heq
      rw [(hnext (seq k)).1, (hnext (seq k)).2] at hGeq; exact ih (hH hGeq)
  have hdist_le : ∀ k : ℕ, @dist I.carrier m.toDist (H (seq k).1) (H (seq k).2) ≤
      ρ ^ k * @dist I.carrier m.toDist (H x₀) (H y₀) := by
    intro k; induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hle := hcontr (seq (k + 1)).1 (seq (k + 1)).2
      rw [(hnext (seq k)).1, (hnext (seq k)).2] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left ih hρ0).trans_eq (by ring))
  have hsep_k : ∀ k : ℕ, ε ≤ ρ ^ k * @dist I.carrier m.toDist (H x₀) (H y₀) := fun k ↦
    (hsep _ _ (hH.ne (hseq_ne k))).le.trans (hdist_le k)
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * @dist I.carrier m.toDist (H x₀) (H y₀))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const _
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend hsep_k]

/-- Consequently, under uniform discreteness the hypotheses of Assertion 5.5 force `G` and `H` to
be `Function.MetricCompatible` (vacuously, because the carrier is a subsingleton). -/
theorem metricCompatible_of_mishTripCor_isUniformlyDiscreteSpace {n : ℕ}
    (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
    (hud : @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace)
    (G H : I.carrier → I.carrier) (ρ : ℝ) (hH : Injective H) (hrange : range H ⊆ range G)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : ∀ x y : I.carrier, @dist I.carrier m.toDist (H x) (H y) ≤
      ρ * @dist I.carrier m.toDist (G x) (G y)) :
    @Function.MetricCompatible I.carrier m.toPseudoMetricSpace G H := by
  have hsub := subsingleton_of_mishTripCor_isUniformlyDiscreteSpace I m hud G H ρ hH hrange hρ0 hρ1
    hcontr
  intro x z _ _
  have hzero : (fun n : ℕ ↦ @dist I.carrier m.toDist (G (H (x n))) (H (G (x n)))) =
      fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    rw [hsub.elim (G (H (x n))) (H (G (x n))), @dist_self I.carrier m.toPseudoMetricSpace]
  rw [hzero]; exact tendsto_const_nhds

end MishraTripathiCorollary

end Papers.arxiv_2504_04593
