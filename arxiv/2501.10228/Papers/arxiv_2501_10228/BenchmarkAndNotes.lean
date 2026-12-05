module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Polimeni, Raphael Seidel, "End-to-end
   compilable implementation of quantum elliptic curve logarithm in Qrisp", arXiv:2501.10228,
   https://arxiv.org/abs/2501.10228. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10228.EllipticArithmetic
public import Papers.arxiv_2501_10228.ShorECDLP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Elliptic Curve Shor Instantiation, Witnesses, and Notes (`arXiv:2501.10228`)

Combines the short Weierstrass elliptic curve arithmetic of `EllipticArithmetic` (§2) with the
quantum ECDLP analysis of `ShorECDLP` (§3) to establish:

1. End-to-end theorems for Shor's algorithm on finite-field elliptic curves `E(𝔽_p)` (`p > 3`
   prime, `4a³ + 27b² ≠ 0`), both for arbitrary subgroup order `r = addOrderOf G` (exact direct
   recovery probability `φ(r) / r`) and for prime subgroup order `r` (exact direct recovery
   probability `1 - 1 / r`).
2. Non-degenerate intended-domain witnesses on the paper's benchmark curve `E(𝔽₇): y² = x³ + 5x + 4`
   for both the composite-order benchmark instance (`G = (3, 2)`, `r = 10`, `P = (0, 2)`, `l = 6`,
   and all four ancilla initializations `P₀ ∈ {(2,6), (4,2), (0,5), (5,0)}`) and the prime-order
   subgroup (`G' = (2, 6)`, `r = 5`, `P = (0, 2)`, `l = 3`).
3. Compiling standard-Lean-axioms counterexamples supporting `## Formalization Notes` in
   `Papers/arxiv_2501_10228/README.md` (`main.tex:337-339`).

## Main definitions

* `Papers.arxiv_2501_10228.ecShorFinalState`: final 3-register quantum state of Shor's ECDLP
  circuit on `(shortWeierstrass a b).toAffine.Point` over `𝔽_p`.
* `Papers.arxiv_2501_10228.ecShorRegisterOutcome`: marginal measurement distribution on the
  two QFT registers `(y₁, y₂) ∈ (ZMod (addOrderOf G))²` on `E(𝔽_p)`.

## Main results

* `Papers.arxiv_2501_10228.ecdlp_shor_end_to_end`: end-to-end Shor ECDLP theorem on `E(𝔽_p)`.
* `Papers.arxiv_2501_10228.ecdlp_shor_prime_order`: sharp prime-order `1 - 1 / r` theorem.
* `Papers.arxiv_2501_10228.benchmark_ecdlp_witness`: full witness on the Section 4 benchmark
  curve with ancilla invariance across all four `P₀` initializations.
* `Papers.arxiv_2501_10228.prime_order_ecdlp_witness`: non-degenerate prime-order elliptic curve
  witness achieving exact recovery probability `4 / 5 = 1 - 1 / 5`.
* `Papers.arxiv_2501_10228.counterexample_composite_order_recovery_prob`,
  `Papers.arxiv_2501_10228.counterexample_y2_cardinality_and_zero`,
  `Papers.arxiv_2501_10228.counterexample_phase_nonzero_argument`: compiling counterexamples for
  Section 3 prose statements (`main.tex:337-339`).
-/

public section

namespace Papers.arxiv_2501_10228

open WeierstrassCurve Finset Cslib.Quantum
open scoped ENNReal

/-! ### Elliptic-curve Shor state, measurement, and end-to-end theorems -/

section EllipticShor

/-- Final three-register quantum state of Shor's ECDLP circuit on the short Weierstrass curve
`E(𝔽_p) : y² = x³ + a x + b` with ancilla initialized to `P₀`. -/
noncomputable def ecShorFinalState {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (G P P₀ : (shortWeierstrass a b).toAffine.Point) :
    EuclideanSpace ℂ ((ZMod (addOrderOf G) × ZMod (addOrderOf G)) ×
      (shortWeierstrass a b).toAffine.Point) :=
  let _ : Fintype (shortWeierstrass a b).toAffine.Point := pointFintype _
  let _ : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  shorFinalState (addOrderOf G) (dlogFun G P (addOrderOf G)) P₀

/-- Marginal measurement distribution on the two QFT registers `(y₁, y₂)` of Shor's ECDLP circuit
on `E(𝔽_p) : y² = x³ + a x + b` with ancilla initialized to `P₀`. -/
noncomputable def ecShorRegisterOutcome {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (G P P₀ : (shortWeierstrass a b).toAffine.Point) :
    PMF (ZMod (addOrderOf G) × ZMod (addOrderOf G)) :=
  let _ : Fintype (shortWeierstrass a b).toAffine.Point := pointFintype _
  let _ : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  shorRegisterOutcome G P P₀

/-- Support set of `ecShorRegisterOutcome a b G P P₀`. -/
noncomputable def ecShorRegisterSupport {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (shortWeierstrass a b).toAffine.Point) (l : ZMod (addOrderOf G)) :
    Finset (ZMod (addOrderOf G) × ZMod (addOrderOf G)) :=
  let _ : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  shorRegisterSupport (addOrderOf G) l

/-- `ecShorRegisterSupport G l` is nonempty. -/
theorem ecShorRegisterSupport_nonempty {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (shortWeierstrass a b).toAffine.Point) (l : ZMod (addOrderOf G)) :
    (ecShorRegisterSupport G l).Nonempty := by
  have : NeZero (addOrderOf G) := ⟨(isOfFinAddOrder_of_finite G).addOrderOf_pos.ne'⟩
  exact shorRegisterSupport_nonempty (addOrderOf G) l

/-- End-to-end Shor ECDLP theorem on a nonsingular short Weierstrass elliptic curve
`E(𝔽_p) : y² = x³ + a x + b` (`p > 3` prime, `4 a³ + 27 b² ≠ 0`, `main.tex:212-339`):
for any generator `G ∈ E(𝔽_p)`, target `P ∈ ⟨G⟩`, and arbitrary ancilla initialization
`P₀ ∈ E(𝔽_p)`, the curve is elliptic, `r = addOrderOf G > 0`, `l = dlogZMod hP` satisfies
`l.val • G = P`, the marginal QFT measurement distribution is uniform on `{(y₁, -l y₁)}`
independent of `P₀`, measuring `y₁ ≠ 0` occurs with probability `1 - 1 / r`, and direct modular
inversion recovery `l = -y₂ y₁⁻¹ mod r` (`IsUnit y₁`) succeeds with exact probability `φ(r) / r`. -/
theorem ecdlp_shor_end_to_end {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (a b : ZMod p)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (G P P₀ : (shortWeierstrass a b).toAffine.Point)
    (hP : P ∈ AddSubgroup.zmultiples G) :
    (shortWeierstrass a b).IsElliptic ∧
      0 < addOrderOf G ∧
      (dlogZMod hP).val • G = P ∧
      ecShorRegisterOutcome a b G P P₀ = ecShorRegisterOutcome a b G P 0 ∧
      ecShorRegisterOutcome a b G P P₀ =
        Cslib.Probability.PMF.uniformOfFinset (ecShorRegisterSupport G (dlogZMod hP))
          (ecShorRegisterSupport_nonempty G (dlogZMod hP)) ∧
      ((ecShorRegisterOutcome a b G P P₀).toOuterMeasure
          {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod hP}).toReal =
        (Nat.totient (addOrderOf G) : ℝ) / (addOrderOf G : ℝ) ∧
      ((ecShorRegisterOutcome a b G P P₀).toOuterMeasure {y | y.1 ≠ 0}).toReal =
        1 - (addOrderOf G : ℝ)⁻¹ := by
  let _ : Fintype (shortWeierstrass a b).toAffine.Point := pointFintype _
  have hrpos : 0 < addOrderOf G := (isOfFinAddOrder_of_finite G).addOrderOf_pos
  have : NeZero (addOrderOf G) := ⟨hrpos.ne'⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hell : (shortWeierstrass a b).IsElliptic :=
    (shortWeierstrass_isElliptic_iff h2 a b).mpr hΔ
  have hl : (dlogZMod hP).val • G = P := dlogZMod_spec hP
  have hnz : ((ecShorRegisterOutcome a b G P P₀).toOuterMeasure {y | y.1 ≠ 0}).toReal =
      1 - (addOrderOf G : ℝ)⁻¹ := by
    change ((shorRegisterOutcome G P P₀).toOuterMeasure {y | y.1 ≠ 0}).toReal = _
    rw [shorRegisterOutcome_nonzero_fst G P P₀ hl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hrpos, Nat.cast_one]
    have hrne : (addOrderOf G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
    field_simp
  exact ⟨hell, hrpos, hl, shorRegisterOutcome_indep_ancilla G P P₀ hP,
    shorRegisterOutcome_eq_uniformOfFinset G P P₀ hl,
    shorRegisterOutcome_recover_isUnit_toReal G P P₀ hl, hnz⟩

/-- Prime-order elliptic curve Shor ECDLP theorem (sharp form of `main.tex:339`): when
`r = addOrderOf G` is prime, every nonzero `y₁` is invertible in `ZMod r`, so `l = -y₂ y₁⁻¹ mod r`
recovers the discrete logarithm with exact probability `1 - 1 / r`. -/
theorem ecdlp_shor_prime_order {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (a b : ZMod p)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (G P P₀ : (shortWeierstrass a b).toAffine.Point)
    (hP : P ∈ AddSubgroup.zmultiples G)
    (hprime : Nat.Prime (addOrderOf G)) :
    (shortWeierstrass a b).IsElliptic ∧
      (dlogZMod hP).val • G = P ∧
      ((ecShorRegisterOutcome a b G P P₀).toOuterMeasure
          {y | y.1 ≠ 0 ∧ IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod hP}).toReal =
        1 - (addOrderOf G : ℝ)⁻¹ := by
  let _ : Fintype (shortWeierstrass a b).toAffine.Point := pointFintype _
  have : NeZero (addOrderOf G) := ⟨hprime.ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  exact ⟨(shortWeierstrass_isElliptic_iff h2 a b).mpr hΔ, dlogZMod_spec hP,
    shorRegisterOutcome_recover_prime G P P₀ (dlogZMod_spec hP) hprime⟩

end EllipticShor

/-! ### Non-degenerate witnesses and formalization-note counterexamples -/

section WitnessesAndCounterexamples

open scoped Papers.arxiv_2501_10228

private theorem benchmarkG_neZero : NeZero (addOrderOf benchmarkG) :=
  ⟨by rw [benchmarkG_addOrderOf]; norm_num⟩

private theorem benchmarkPrimeG_neZero : NeZero (addOrderOf benchmarkPrimeG) :=
  ⟨by rw [benchmarkPrimeG_spec.2.1]; norm_num⟩

private theorem totient_ten : Nat.totient 10 = 4 := by decide

private theorem not_coprime_two_ten : ¬ Nat.Coprime 2 10 := by decide

private theorem benchmark_dlogZMod_eq :
    dlogZMod benchmark_dlog_eq_six.1 = (6 : ZMod (addOrderOf benchmarkG)) := by
  have : NeZero (addOrderOf benchmarkG) := benchmarkG_neZero
  symm
  apply dlogZMod_unique benchmark_dlog_eq_six.1
  have hlt : 6 < addOrderOf benchmarkG := by rw [benchmarkG_addOrderOf]; norm_num
  rw [show (6 : ZMod (addOrderOf benchmarkG)) = ((6 : ℕ) : ZMod (addOrderOf benchmarkG)) from rfl,
    ZMod.val_natCast_of_lt hlt]
  exact benchmarkG_multiples.2.2.2.2.1

private theorem benchmarkPrime_dlogZMod_eq :
    dlogZMod benchmarkPrimeG_spec.2.2.2 = (3 : ZMod (addOrderOf benchmarkPrimeG)) := by
  have : NeZero (addOrderOf benchmarkPrimeG) := benchmarkPrimeG_neZero
  symm
  apply dlogZMod_unique benchmarkPrimeG_spec.2.2.2
  have hlt : 3 < addOrderOf benchmarkPrimeG := by rw [benchmarkPrimeG_spec.2.1]; norm_num
  rw [show (3 : ZMod (addOrderOf benchmarkPrimeG)) =
      ((3 : ℕ) : ZMod (addOrderOf benchmarkPrimeG)) from rfl,
    ZMod.val_natCast_of_lt hlt]
  exact benchmarkPrimeG_spec.2.2.1

/-- Non-degenerate benchmark witness (`main.tex:163-206, 342, 363-364`):
on `E(𝔽₇) : y² = x³ + 5x + 4` with `G = (3, 2)` (`addOrderOf G = 10`) and `P = (0, 2)` (`l = 6`),
all four ancilla initializations `P₀ ∈ {(2,6), (4,2), (0,5), (5,0)}` produce the exact same
marginal QFT distribution as `P₀ = O`, and direct modular inversion recovery `l = -y₂ y₁⁻¹`
succeeds with exact probability `φ(10) / 10 = 2 / 5`. -/
theorem benchmark_ecdlp_witness :
    benchmarkCurve.IsElliptic ∧
      addOrderOf benchmarkG = 10 ∧
      dlogZMod benchmark_dlog_eq_six.1 = (6 : ZMod (addOrderOf benchmarkG)) ∧
      ecShorRegisterOutcome 5 4 benchmarkG benchmarkP benchmarkP0₁ =
        ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0 ∧
      ecShorRegisterOutcome 5 4 benchmarkG benchmarkP benchmarkP0₂ =
        ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0 ∧
      ecShorRegisterOutcome 5 4 benchmarkG benchmarkP benchmarkP0₃ =
        ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0 ∧
      ecShorRegisterOutcome 5 4 benchmarkG benchmarkP benchmarkP0₄ =
        ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0 ∧
      ((ecShorRegisterOutcome 5 4 benchmarkG benchmarkP benchmarkP0₁).toOuterMeasure
          {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod benchmark_dlog_eq_six.1}).toReal =
        (2 : ℝ) / 5 := by
  let _ : Fintype benchmarkCurve.toAffine.Point := pointFintype _
  have : NeZero (addOrderOf benchmarkG) := benchmarkG_neZero
  refine ⟨inferInstance, benchmarkG_addOrderOf, benchmark_dlogZMod_eq,
    shorRegisterOutcome_indep_ancilla benchmarkG benchmarkP benchmarkP0₁ benchmark_dlog_eq_six.1,
    shorRegisterOutcome_indep_ancilla benchmarkG benchmarkP benchmarkP0₂ benchmark_dlog_eq_six.1,
    shorRegisterOutcome_indep_ancilla benchmarkG benchmarkP benchmarkP0₃ benchmark_dlog_eq_six.1,
    shorRegisterOutcome_indep_ancilla benchmarkG benchmarkP benchmarkP0₄ benchmark_dlog_eq_six.1,
    ?_⟩
  change ((shorRegisterOutcome benchmarkG benchmarkP benchmarkP0₁).toOuterMeasure _).toReal = _
  rw [shorRegisterOutcome_recover_isUnit_toReal benchmarkG benchmarkP benchmarkP0₁
    (dlogZMod_spec benchmark_dlog_eq_six.1), benchmarkG_addOrderOf, totient_ten]
  norm_num

/-- Non-degenerate prime-order elliptic curve witness on `E(𝔽₇) : y² = x³ + 5x + 4`:
for the prime-order subgroup generator `G' = (2, 6)` (`addOrderOf G' = 5`, prime) and target
`P = (0, 2) = 3 • G'`, direct recovery `l = -y₂ y₁⁻¹` for `y₁ ≠ 0` succeeds with exact
probability `1 - 1 / 5 = 4 / 5`. -/
theorem prime_order_ecdlp_witness :
    Nat.Prime (addOrderOf benchmarkPrimeG) ∧
      addOrderOf benchmarkPrimeG = 5 ∧
      dlogZMod benchmarkPrimeG_spec.2.2.2 = (3 : ZMod (addOrderOf benchmarkPrimeG)) ∧
      ((ecShorRegisterOutcome 5 4 benchmarkPrimeG benchmarkP 0).toOuterMeasure
          {y | y.1 ≠ 0 ∧ IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod benchmarkPrimeG_spec.2.2.2}).toReal =
        1 - (5 : ℝ)⁻¹ ∧
      (1 : ℝ) - (5 : ℝ)⁻¹ = (4 : ℝ) / 5 := by
  let _ : Fintype benchmarkCurve.toAffine.Point := pointFintype _
  have : NeZero (addOrderOf benchmarkPrimeG) := benchmarkPrimeG_neZero
  refine ⟨benchmarkPrimeG_spec.1, benchmarkPrimeG_spec.2.1, benchmarkPrime_dlogZMod_eq, ?_,
    by norm_num⟩
  change ((shorRegisterOutcome benchmarkPrimeG benchmarkP 0).toOuterMeasure _).toReal = _
  rw [shorRegisterOutcome_recover_prime benchmarkPrimeG benchmarkP 0
    (dlogZMod_spec benchmarkPrimeG_spec.2.2.2) benchmarkPrimeG_spec.1, benchmarkPrimeG_spec.2.1]
  norm_num

/-- Counterexample to the unrestricted `y₁ ≠ 0` invertibility and `1 - 1 / r` recovery-probability
claim (`main.tex:339`) for composite subgroup order: on the paper's own benchmark curve
`E(𝔽₇) : y² = x³ + 5x + 4` with `G = (3, 2)` (`r = 10`) and `P = (0, 2)` (`l = 6`),
1. Direct modular-inversion recovery succeeds with probability `2 / 5 < 9 / 10 = 1 - 1 / 10`.
2. The outcome `(y₁, y₂) = (2, 8)` in `(ZMod r)²` has `y₁ ≠ 0` and positive measurement
   probability `1 / 10`, yet `y₁` is not a unit in `ZMod r`, and the congruence `y₂ + l' y₁ = 0`
   admits two distinct solutions `l' = 1` and `l' = 6` in `ZMod r`. -/
theorem counterexample_composite_order_recovery_prob :
    ((ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0).toOuterMeasure
        {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod benchmark_dlog_eq_six.1}).toReal <
      1 - (addOrderOf benchmarkG : ℝ)⁻¹ ∧
      ((2 : ZMod (addOrderOf benchmarkG)) ≠ 0) ∧
      ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0
        ((2 : ZMod (addOrderOf benchmarkG)), (8 : ZMod (addOrderOf benchmarkG))) =
        (10 : ENNReal)⁻¹ ∧
      ¬ IsUnit (2 : ZMod (addOrderOf benchmarkG)) ∧
      (8 : ZMod (addOrderOf benchmarkG)) + 1 * 2 = 0 ∧
      (8 : ZMod (addOrderOf benchmarkG)) + 6 * 2 = 0 ∧
      (1 : ZMod (addOrderOf benchmarkG)) ≠ (6 : ZMod (addOrderOf benchmarkG)) := by
  let _ : Fintype benchmarkCurve.toAffine.Point := pointFintype _
  have : NeZero (addOrderOf benchmarkG) := benchmarkG_neZero
  have hr : addOrderOf benchmarkG = 10 := benchmarkG_addOrderOf
  have hl : dlogZMod benchmark_dlog_eq_six.1 = (6 : ZMod (addOrderOf benchmarkG)) :=
    benchmark_dlogZMod_eq
  have hprob : ((ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0).toOuterMeasure
      {y | IsUnit y.1 ∧ -y.2 * y.1⁻¹ = dlogZMod benchmark_dlog_eq_six.1}).toReal <
      1 - (addOrderOf benchmarkG : ℝ)⁻¹ := by
    change ((shorRegisterOutcome benchmarkG benchmarkP 0).toOuterMeasure _).toReal < _
    rw [shorRegisterOutcome_recover_isUnit_toReal benchmarkG benchmarkP 0
      (dlogZMod_spec benchmark_dlog_eq_six.1), hr, totient_ten]
    norm_num
  have h2ne : (2 : ZMod (addOrderOf benchmarkG)) ≠ 0 := by
    intro h
    have hdvd : addOrderOf benchmarkG ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h
    rw [hr] at hdvd
    omega
  have hnotunit : ¬ IsUnit (2 : ZMod (addOrderOf benchmarkG)) := by
    rw [show (2 : ZMod (addOrderOf benchmarkG)) = ((2 : ℕ) : ZMod (addOrderOf benchmarkG)) from rfl,
      ZMod.isUnit_iff_coprime, hr]
    exact not_coprime_two_ten
  have hsol1 : (8 : ZMod (addOrderOf benchmarkG)) + 1 * 2 = 0 := by
    rw [show (8 : ZMod (addOrderOf benchmarkG)) + 1 * 2 =
        ((10 : ℕ) : ZMod (addOrderOf benchmarkG)) by norm_num, ← hr]
    exact ZMod.natCast_self _
  have hsol6 : (8 : ZMod (addOrderOf benchmarkG)) + 6 * 2 = 0 := by
    rw [show (8 : ZMod (addOrderOf benchmarkG)) + 6 * 2 =
        ((2 * 10 : ℕ) : ZMod (addOrderOf benchmarkG)) by norm_num, ← hr, Nat.cast_mul,
      ZMod.natCast_self, mul_zero]
  have hmeas : ecShorRegisterOutcome 5 4 benchmarkG benchmarkP 0
      ((2 : ZMod (addOrderOf benchmarkG)), (8 : ZMod (addOrderOf benchmarkG))) =
      (10 : ENNReal)⁻¹ := by
    change shorRegisterOutcome benchmarkG benchmarkP 0 _ = _
    rw [shorRegisterOutcome_apply benchmarkG benchmarkP 0 (dlogZMod_spec benchmark_dlog_eq_six.1),
      hl, ite_eq_left hsol6, hr]
    norm_num
  have h1ne6 : (1 : ZMod (addOrderOf benchmarkG)) ≠ (6 : ZMod (addOrderOf benchmarkG)) := by
    intro h
    have h5 : ((5 : ℕ) : ZMod (addOrderOf benchmarkG)) = 0 := by
      have : (6 : ZMod (addOrderOf benchmarkG)) - 1 = 0 := sub_eq_zero.mpr h.symm
      simpa [show (6 : ZMod (addOrderOf benchmarkG)) - 1 = 5 by norm_num] using this
    have hdvd : addOrderOf benchmarkG ∣ 5 := (ZMod.natCast_eq_zero_iff 5 _).mp h5
    rw [hr] at hdvd
    omega
  exact ⟨hprob, h2ne, hmeas, hnotunit, hsol1, hsol6, h1ne6⟩

/-- Counterexample to the claim that `y₂` takes `r` different values and that `y₂ = 0` only occurs
when `y₁ = 0` (`main.tex:339`): on the benchmark instance (`r = 10`, `l = 6`), `y₂` takes only
`5 ≠ 10` distinct values, and `(y₁, y₂) = (5, 0)` lies in the measurement support with `y₂ = 0`
yet `y₁ ≠ 0`. -/
theorem counterexample_y2_cardinality_and_zero :
    ((ecShorRegisterSupport benchmarkG (dlogZMod benchmark_dlog_eq_six.1)).image Prod.snd).card =
        5 ∧
      ((ecShorRegisterSupport benchmarkG (dlogZMod benchmark_dlog_eq_six.1)).image Prod.snd).card ≠
        addOrderOf benchmarkG ∧
      ((5 : ZMod (addOrderOf benchmarkG)), (0 : ZMod (addOrderOf benchmarkG))) ∈
        ecShorRegisterSupport benchmarkG (dlogZMod benchmark_dlog_eq_six.1) ∧
      (5 : ZMod (addOrderOf benchmarkG)) ≠ 0 := by
  have : NeZero (addOrderOf benchmarkG) := benchmarkG_neZero
  have hr : addOrderOf benchmarkG = 10 := benchmarkG_addOrderOf
  have hl : dlogZMod benchmark_dlog_eq_six.1 = (6 : ZMod (addOrderOf benchmarkG)) :=
    benchmark_dlogZMod_eq
  have hlval : (dlogZMod benchmark_dlog_eq_six.1).val = 6 := by
    rw [hl, show (6 : ZMod (addOrderOf benchmarkG)) =
      ((6 : ℕ) : ZMod (addOrderOf benchmarkG)) from rfl]
    exact ZMod.val_natCast_of_lt (by rw [hr]; norm_num)
  have hcard : ((ecShorRegisterSupport benchmarkG
      (dlogZMod benchmark_dlog_eq_six.1)).image Prod.snd).card = 5 := by
    change ((shorRegisterSupport (addOrderOf benchmarkG)
      (dlogZMod benchmark_dlog_eq_six.1)).image Prod.snd).card = 5
    rw [card_supported_y2_eq, hlval, hr]
    decide
  have h5ne : (5 : ZMod (addOrderOf benchmarkG)) ≠ 0 := by
    intro h
    have hdvd : addOrderOf benchmarkG ∣ 5 := (ZMod.natCast_eq_zero_iff 5 _).mp h
    rw [hr] at hdvd
    omega
  have hmem : ((5 : ZMod (addOrderOf benchmarkG)), (0 : ZMod (addOrderOf benchmarkG))) ∈
      ecShorRegisterSupport benchmarkG (dlogZMod benchmark_dlog_eq_six.1) := by
    change _ ∈ shorRegisterSupport (addOrderOf benchmarkG) (dlogZMod benchmark_dlog_eq_six.1)
    rw [mem_shorRegisterSupport_iff, hl, zero_add]
    rw [show (6 : ZMod (addOrderOf benchmarkG)) * 5 =
        ((3 * 10 : ℕ) : ZMod (addOrderOf benchmarkG)) by norm_num, ← hr, Nat.cast_mul,
      ZMod.natCast_self, mul_zero]
  refine ⟨hcard, ?_, hmem, h5ne⟩
  rw [hcard, hr]
  norm_num

/-- Counterexample clarifying the prose remark in `main.tex:337` ("If `y₂ + l y₁ = 0 mod r`, the
exponential has zero argument"): for `r = 5`, `G' = (2, 6)`, `P = (0, 2)` (`l = 3`), `P₀ = O`,
`k = 1`, `y₁ = 1`, `y₂ = 2`, we have `y₂ + l y₁ = 0` in `ZMod 5`, yet the complex amplitude of
`|1, 2, G'⟩` is `5⁻¹ * stdAddChar 1 ≠ 5⁻¹` (nontrivial phase `e^{2πi/5} ≠ 1`), while its squared
modulus equals `1 / 25`. -/
theorem counterexample_phase_nonzero_argument :
    ((2 : ZMod (addOrderOf benchmarkPrimeG)) + dlogZMod benchmarkPrimeG_spec.2.2.2 * 1 = 0) ∧
      (ecShorFinalState 5 4 benchmarkPrimeG benchmarkP 0).ofLp
          (((1 : ZMod (addOrderOf benchmarkPrimeG)), (2 : ZMod (addOrderOf benchmarkPrimeG))),
            (0 : benchmarkCurve.toAffine.Point) +
              (1 : ZMod (addOrderOf benchmarkPrimeG)).val • benchmarkPrimeG) ≠
        (addOrderOf benchmarkPrimeG : ℂ)⁻¹ ∧
      ‖(ecShorFinalState 5 4 benchmarkPrimeG benchmarkP 0).ofLp
          (((1 : ZMod (addOrderOf benchmarkPrimeG)), (2 : ZMod (addOrderOf benchmarkPrimeG))),
            (0 : benchmarkCurve.toAffine.Point) +
              (1 : ZMod (addOrderOf benchmarkPrimeG)).val • benchmarkPrimeG)‖ ^ 2 =
        ((addOrderOf benchmarkPrimeG : ℝ) ^ 2)⁻¹ := by
  let _ : Fintype benchmarkCurve.toAffine.Point := pointFintype _
  have : NeZero (addOrderOf benchmarkPrimeG) := benchmarkPrimeG_neZero
  have hr : addOrderOf benchmarkPrimeG = 5 := benchmarkPrimeG_spec.2.1
  have hl : dlogZMod benchmarkPrimeG_spec.2.2.2 = (3 : ZMod (addOrderOf benchmarkPrimeG)) :=
    benchmarkPrime_dlogZMod_eq
  have hrel : (2 : ZMod (addOrderOf benchmarkPrimeG)) +
      dlogZMod benchmarkPrimeG_spec.2.2.2 * 1 = 0 := by
    rw [hl, mul_one, show (2 : ZMod (addOrderOf benchmarkPrimeG)) + 3 =
        ((5 : ℕ) : ZMod (addOrderOf benchmarkPrimeG)) by norm_num, ← hr]
    exact ZMod.natCast_self _
  have hamp := shorFinalState_dlogFun_apply_eval benchmarkPrimeG benchmarkP 0
    (dlogZMod_spec benchmarkPrimeG_spec.2.2.2) 1 2 1
  rw [ite_eq_left hrel, mul_one] at hamp
  have hnorm := norm_shorFinalState_dlogFun_apply_sq benchmarkPrimeG benchmarkP 0
    (dlogZMod_spec benchmarkPrimeG_spec.2.2.2) 1 2 1
  rw [ite_eq_left hrel] at hnorm
  refine ⟨hrel, ?_, hnorm⟩
  change (shorFinalState (addOrderOf benchmarkPrimeG)
    (dlogFun benchmarkPrimeG benchmarkP (addOrderOf benchmarkPrimeG)) 0).ofLp _ ≠ _
  rw [hamp]
  intro heq
  have hrne : ((addOrderOf benchmarkPrimeG : ℂ)⁻¹) ≠ 0 := by
    rw [hr]
    norm_num
  have hchar1 : ZMod.stdAddChar (1 : ZMod (addOrderOf benchmarkPrimeG)) = 1 :=
    mul_left_cancel₀ hrne (heq.trans (mul_one _).symm)
  have h10 : ((1 : ℕ) : ZMod (addOrderOf benchmarkPrimeG)) = 0 := by
    simpa using ZMod.injective_stdAddChar (hchar1.trans (AddChar.map_zero_eq_one _).symm)
  have hdvd : addOrderOf benchmarkPrimeG ∣ 1 := (ZMod.natCast_eq_zero_iff 1 _).mp h10
  rw [hr] at hdvd
  omega

end WitnessesAndCounterexamples

end Papers.arxiv_2501_10228
