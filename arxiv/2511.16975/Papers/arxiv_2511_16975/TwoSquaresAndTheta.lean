module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Constancy of an
   Infinite Cyclotomic Product via Ramanujan Sums", arXiv:2511.16975 (v2),
   https://arxiv.org/abs/2511.16975v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusReciprocal
public import PaperLib.NumberTheory.ModularForms.BinaryThetaLevel
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Papers.arxiv_2511_16975.CyclotomicLogSeries

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Sum-of-Two-Squares Representations, Ramanujan Series, and Theta Modularity (Section 3)

Unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the two-squares representation formula, Ramanujan's alternating odd
Ramanujan-sum series, the logarithmic-derivative power-series identity for `θ₃(z)^2 - 1`,
and weight-1 modularity of `θ₃(2τ)^2` on `Γ₀(4)` from Section 3 of Hartosh Singh Bal,
*"Constancy of an Infinite Cyclotomic Product via Ramanujan Sums"* (`arXiv:2511.16975v2`).

## Main declarations

- `Papers.arxiv_2511_16975.twoSquaresCount`, `Papers.arxiv_2511_16975.twoSquaresCount_def`,
  `Papers.arxiv_2511_16975.divisorsMod4Count`, `Papers.arxiv_2511_16975.divisorsMod4Count_def`,
  `Papers.arxiv_2511_16975.twoSquaresCount_eq_card_pairs`,
  `Papers.arxiv_2511_16975.twoSquaresCount_eq_four_mul_sub`,
  `Papers.arxiv_2511_16975.ramanujan_twoSquares_identity`: $r_2(n) = 4(d_1(n) - d_3(n))$ and
  $\pi \sum_{i=0}^{\infty} (-1)^i c_{2i+1}(n)/(2i+1) = r_2(n)$.
- `Papers.arxiv_2511_16975.four_mul_tsum_alternating_log_one_sub_odd_pow`,
  `Papers.arxiv_2511_16975.section3_logDeriv_powerSeries_identity`,
  `Papers.arxiv_2511_16975.section3_logDeriv_powerSeries_tsum_eq`: divisor generating function
  and logarithmic-derivative power-series identities on $|z| < 1$.
- `Papers.arxiv_2511_16975.thetaThree`, `Papers.arxiv_2511_16975.thetaThree_def`,
  `Papers.arxiv_2511_16975.thetaThree_zero`,
  `Papers.arxiv_2511_16975.thetaThree_sq_sub_one_eq_tsum_twoSquaresCount`,
  `Papers.arxiv_2511_16975.jacobiTheta_two_mul_eq_thetaThree`,
  `Papers.arxiv_2511_16975.jacobiTheta_two_mul_sq_sub_one_eq_tsum_twoSquaresCount`,
  `Papers.arxiv_2511_16975.jacobiTheta_sq_sub_one_eq_tsum_twoSquaresCount`:
  $\theta_3(z)^2 - 1 = \sum_{n=1}^{\infty} r_2(n) z^n$ on $|z| < 1$ and specialization to
  $q = e^{2\pi i \tau}$ ($\vartheta(2\tau) = \theta_3(q)$).
- `Papers.arxiv_2511_16975.section3LogSeries`, `Papers.arxiv_2511_16975.section3LogSeries_def`,
  `Papers.arxiv_2511_16975.hasDerivAt_section3LogSeries`,
  `Papers.arxiv_2511_16975.section3_logDeriv_eq_thetaThree_sq_sub_one`:
  term-by-term differentiation of the Section 3 logarithmic series and
  $z \frac{d}{dz} \log(\cdots) = \theta_3(z)^2 - 1$.
- `Papers.arxiv_2511_16975.jacobiTheta_two_mul_sq_eq_binaryThetaSeries`,
  `Papers.arxiv_2511_16975.section3_theta_sq_modular_Gamma0_four`,
  `Papers.arxiv_2511_16975.section3_jacobiTheta_identity`:
  weight-1 modularity of $\theta_3(2\tau)^2$ on $\Gamma_0(4)$ via
  `TauCeti.IntegralLattice.binaryThetaForm` and the combined Section 3 identity.

## Source correspondence

- `arxivupdate__1_.tex` (`arXiv:2511.16975v2`), Section 3
  (lines 301–367).
-/

open Filter Topology
open scoped Manifold MatrixGroups ModularForm

namespace Papers.arxiv_2511_16975

public section

private def twoSquaresForm : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩

private lemma twoSquaresForm_posDef : 0 < twoSquaresForm.a ∧ twoSquaresForm.discrim < 0 := by
  refine ⟨by decide, ?_⟩
  norm_num [twoSquaresForm, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]

private lemma mem_twoSquaresForm_reprShell_iff_sq (n : ℕ) (p : ℤ × ℤ) :
    p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ↔ p ∈ twoSquaresForm.reprShell n := by
  have ⟨ha, hD⟩ := twoSquaresForm_posDef
  rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
    TauCeti.BinaryQuadraticForm.eval_def]
  dsimp only [twoSquaresForm]
  constructor <;> intro h <;> linarith

private lemma mem_twoSquaresForm_reprShell_iff (n : ℕ) (p : ℤ × ℤ) :
    p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n ↔ p ∈ twoSquaresForm.reprShell n := by
  rw [← mem_twoSquaresForm_reprShell_iff_sq]
  have hsq1 : ((p.1.natAbs ^ 2 : ℕ) : ℤ) = p.1 ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  have hsq2 : ((p.2.natAbs ^ 2 : ℕ) : ℤ) = p.2 ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  omega

/-- The number `r_2(n)` of representations of `n : ℕ` as a sum of two integer squares `x^2 + y^2`,
defined on the canonical `TauCeti.BinaryQuadraticForm ℤ` carrier `⟨1, 0, 1⟩`. -/
def twoSquaresCount (n : ℕ) : ℕ :=
  (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n

theorem twoSquaresCount_def (n : ℕ) :
    twoSquaresCount n = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := by rfl

/-- The number `d_r(n)` of positive divisors of `n` congruent to `r` modulo `4`. -/
def divisorsMod4Count (r n : ℕ) : ℕ :=
  (n.divisors.filter (fun d ↦ d % 4 = r)).card

theorem divisorsMod4Count_def (r n : ℕ) :
    divisorsMod4Count r n = (n.divisors.filter (fun d ↦ d % 4 = r)).card := by rfl

/-- The representation count `twoSquaresCount n` equals the cardinality of the set of integer
pairs `(x, y)` satisfying `x^2 + y^2 = n`. -/
theorem twoSquaresCount_eq_card_pairs (n : ℕ) :
    Nat.card { p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) } = twoSquaresCount n := by
  have e : { p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) } ≃
      { p : ℤ × ℤ // p ∈ twoSquaresForm.reprShell n } :=
    Equiv.subtypeEquivRight (mem_twoSquaresForm_reprShell_iff_sq n)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    ← TauCeti.BinaryQuadraticForm.reprCount_def]
  rfl

private lemma kroneckerSym_neg_four_nat (d : ℕ) :
    TauCeti.kroneckerSym (-4) d =
      if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 := by
  have hD : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  have hmod : (d : ℤ) % (-4 : ℤ) = ((d % 4 : ℕ) : ℤ) % (-4 : ℤ) := by
    rw [Int.emod_neg, Int.emod_neg]; norm_cast; omega
  rw [TauCeti.kroneckerSym_mod_right' hD hmod]
  have hlt : d % 4 < 4 := Nat.mod_lt d (by decide)
  interval_cases h : d % 4
  · simp [TauCeti.kroneckerSym_zero_right]
  · simp [TauCeti.kroneckerSym_one_right]
  · simp [TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide : (-4 : ℤ).gcd 2 ≠ 1)]
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [show (-4 : ℤ) = (-1 : ℤ) * 2 ^ 2 by norm_num,
      TauCeti.kroneckerSym_mul_sq (by decide) (by decide),
      show (↑(3 : ℕ) : ℤ) = 3 from rfl,
      TauCeti.kroneckerSym_of_odd (-1) (by decide : Odd (3 : ℤ))]
    norm_num [← jacobiSym.legendreSym.to_jacobiSym 3 (-1), legendreSym.eq_neg_one_iff]
    decide +revert

/-- Jacobi's two-squares divisor-class formula: for every `n ≥ 1`,
`r_2(n) = 4 (d_1(n) - d_3(n))`. -/
theorem twoSquaresCount_eq_four_mul_sub {n : ℕ} (hn : 1 ≤ n) :
    (twoSquaresCount n : ℤ) =
      4 * ((divisorsMod4Count 1 n : ℤ) - (divisorsMod4Count 3 n : ℤ)) := by
  rw [twoSquaresCount, TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hn]
  congr 1
  simp_rw [kroneckerSym_neg_four_nat]
  have hsplit : ∀ d ∈ n.divisors,
      (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) =
      (if d % 4 = 1 then (1 : ℤ) else 0) - (if d % 4 = 3 then (1 : ℤ) else 0) := by
    intro d _; by_cases h1 : d % 4 = 1
    · simp [h1]
    · by_cases h3 : d % 4 = 3 <;> simp [h1, h3]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rfl

private lemma sum_odd_divisors_sign_eq_sub_divisorsMod4Count (n : ℕ) :
    (∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2)) =
      (divisorsMod4Count 1 n : ℝ) - (divisorsMod4Count 3 n : ℝ) := by
  have hsplit : ∀ d ∈ n.divisors.filter Odd,
      (-1 : ℝ) ^ ((d - 1) / 2) =
      (if d % 4 = 1 then (1 : ℝ) else 0) - (if d % 4 = 3 then (1 : ℝ) else 0) := by
    intro d hd
    have hodd : d % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hd).2
    rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h1 | h3
    · simp [h1, Even.neg_one_pow (n := (d - 1) / 2) ⟨(d - 1) / 4, by omega⟩]
    · simp [h3, Odd.neg_one_pow (n := (d - 1) / 2) ⟨(d - 1) / 4, by omega⟩]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hf : ∀ r : ℕ, r = 1 ∨ r = 3 →
      (n.divisors.filter Odd).filter (fun d ↦ d % 4 = r) =
        n.divisors.filter (fun d ↦ d % 4 = r) := by
    intro r hr; ext d; simp only [Finset.mem_filter, Nat.odd_iff]
    exact ⟨fun ⟨⟨hd, _⟩, h4⟩ ↦ ⟨hd, h4⟩, fun ⟨hd, h4⟩ ↦ ⟨⟨hd, by omega⟩, h4⟩⟩
  rw [Finset.sum_boole, Finset.sum_boole, hf 1 (Or.inl rfl), hf 3 (Or.inr rfl)]
  rfl

/-- Ramanujan's two-squares identity: unconditionally for every `n ≥ 1`,
`π * ∑_{i=0}^∞ (-1)^i c_{2i+1}(n) / (2i + 1) = r_2(n)`. -/
theorem ramanujan_twoSquares_identity {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦ Real.pi * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ))
      atTop (𝓝 (twoSquaresCount n : ℝ)) := by
  have hram :=
    (ArithmeticFunction.tendsto_sum_range_alternating_odd_ramanujanSum_div hn).const_mul Real.pi
  have htarget :
      Real.pi * ((∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2)) * (4 / Real.pi)) =
        (twoSquaresCount n : ℝ) := by
    rw [sum_odd_divisors_sign_eq_sub_divisorsMod4Count n]
    have h4 : (twoSquaresCount n : ℝ) =
        4 * ((divisorsMod4Count 1 n : ℝ) - (divisorsMod4Count 3 n : ℝ)) := by
      exact_mod_cast twoSquaresCount_eq_four_mul_sub hn
    rw [h4]; field_simp [Real.pi_pos.ne']
  rwa [htarget] at hram

private lemma ramanujan_twoSquares_identity_complex {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦ (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum n (2 * i + 1) : ℂ) /
          ((2 * i + 1 : ℕ) : ℂ))
      atTop (𝓝 (twoSquaresCount n : ℂ)) := by
  have hR := (Complex.continuous_ofReal.tendsto (twoSquaresCount n : ℝ)).comp
    (ramanujan_twoSquares_identity hn)
  refine hR.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; rfl

private lemma sigma_odd_divisor_mk_eq {n₁ n₂ d₁ d₂ : ℕ}
    {h₁ : d₁ ∈ (n₁ + 1).divisors.filter Odd} {h₂ : d₂ ∈ (n₂ + 1).divisors.filter Odd}
    (hn : n₁ = n₂) (hd : d₁ = d₂) :
    (⟨n₁, ⟨d₁, h₁⟩⟩ : Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors.filter Odd }) = ⟨n₂, ⟨d₂, h₂⟩⟩ := by
  subst hn hd; rfl

private def oddDivisorSigmaEquiv :
    ℕ × ℕ ≃ Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors.filter Odd } where
  toFun p :=
    ⟨(2 * p.1 + 1) * (p.2 + 1) - 1,
      ⟨2 * p.1 + 1, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨p.2 + 1, by
          have h1 : 1 ≤ (2 * p.1 + 1) * (p.2 + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega⟩, Nat.succ_ne_zero _⟩, ⟨p.1, rfl⟩⟩⟩⟩
  invFun q := ((q.2.1 - 1) / 2, (q.1 + 1) / q.2.1 - 1)
  left_inv := fun ⟨i, k⟩ ↦ by
    have h1 : 1 ≤ (2 * i + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hsub : (2 * i + 1) * (k + 1) - 1 + 1 = (2 * i + 1) * (k + 1) := by omega
    ext
    · dsimp only; omega
    · simp [hsub, Nat.mul_div_cancel_left _ (Nat.succ_pos (2 * i))]
  right_inv := fun ⟨n, ⟨d, hd⟩⟩ ↦ by
    obtain ⟨hdiv, hodd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdiv
    have hodd' : d % 2 = 1 := Nat.odd_iff.mp hodd
    have hq_pos : 0 < (n + 1) / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.pos_of_mem_divisors hdiv)
    have hmul : d * ((n + 1) / d) = n + 1 := Nat.mul_div_cancel' hdvd
    have hd1 : 2 * ((d - 1) / 2) + 1 = d := by omega
    have hq1 : (n + 1) / d - 1 + 1 = (n + 1) / d := by omega
    refine sigma_odd_divisor_mk_eq ?_ hd1
    rw [hd1, hq1, hmul, Nat.add_sub_cancel]

private lemma summable_double_odd_divisor_series {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
      ((-1 : ℂ) ^ p.1 / ((2 * p.1 + 1 : ℕ) : ℂ)) *
        (z ^ ((2 * p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ))) := by
  have hgeom1 : Summable (fun i : ℕ ↦ ‖z‖ ^ (i + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg z) hz)
  have hprod : Summable (fun p : ℕ × ℕ ↦ ‖z‖ ^ (p.1 + 1) * ‖z‖ ^ p.2) :=
    hgeom1.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg z) hz)
      (fun i ↦ pow_nonneg (norm_nonneg z) (i + 1)) (fun k ↦ pow_nonneg (norm_nonneg z) k)
  refine Summable.of_norm_bounded hprod fun ⟨i, k⟩ ↦ ?_
  have hi1 : (1 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
  have hpow_le : ‖z‖ ^ ((2 * i + 1) * (k + 1)) ≤ ‖z‖ ^ (i + 1) * ‖z‖ ^ k := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith [Nat.zero_le (i * k)])
  rw [norm_mul, norm_div, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  calc (1 / ((2 * i + 1 : ℕ) : ℝ)) * (‖z‖ ^ ((2 * i + 1) * (k + 1)) / ((k + 1 : ℕ) : ℝ))
      ≤ (1 / 1) * ((‖z‖ ^ (i + 1) * ‖z‖ ^ k) / 1) := by gcongr
    _ = ‖z‖ ^ (i + 1) * ‖z‖ ^ k := by simp

/-- Divisor generating function for `r_2(n)` on `‖z‖ < 1`:
`4 * ∑_{i ≥ 0} (-1)^{i+1} log(1 - z^{2i+1}) / (2i + 1) = ∑_{n ≥ 1} (r_2(n) / n) z^n`. -/
theorem four_mul_tsum_alternating_log_one_sub_odd_pow {z : ℂ} (hz : ‖z‖ < 1) :
    4 * (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
      (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) =
      ∑' n : ℕ, ((twoSquaresCount (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
  have hrow : ∀ i : ℕ,
      (-1 : ℂ) ^ (i + 1) * (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)) =
        ∑' k : ℕ, ((-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ)) *
          (z ^ ((2 * i + 1) * (k + 1)) / ((k + 1 : ℕ) : ℂ)) := by
    intro i
    have hlog := Complex.hasSum_taylorSeries_neg_log'
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero _) :
        ‖z ^ (2 * i + 1)‖ < 1)
    rw [show (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)) =
        ((-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ)) * (-Complex.log (1 - z ^ (2 * i + 1))) by
      rw [pow_succ]; ring, ← hlog.tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [← pow_mul]; push_cast; rfl
  simp_rw [hrow]
  have hdouble := summable_double_odd_divisor_series hz
  rw [← hdouble.tsum_prod]
  let e := oddDivisorSigmaEquiv
  let g : (Σ n : ℕ, { d : ℕ // d ∈ (n + 1).divisors.filter Odd }) → ℂ := fun q ↦
    ((-1 : ℂ) ^ ((q.2.1 - 1) / 2) / ((q.2.1 : ℕ) : ℂ)) *
      (z ^ (q.1 + 1) / (((q.1 + 1) / q.2.1 : ℕ) : ℂ))
  have he_term : ∀ p : ℕ × ℕ, g (e p) =
      ((-1 : ℂ) ^ p.1 / ((2 * p.1 + 1 : ℕ) : ℂ)) *
        (z ^ ((2 * p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)) := by
    rintro ⟨i, k⟩
    have h1 : 1 ≤ (2 * i + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [g, e, oddDivisorSigmaEquiv, Equiv.coe_fn_mk]
    rw [show (2 * i + 1 - 1) / 2 = i by omega,
      show (2 * i + 1) * (k + 1) - 1 + 1 = (2 * i + 1) * (k + 1) by omega,
      Nat.mul_div_cancel_left _ (Nat.succ_pos (2 * i))]
  have hdouble_sigma : Summable g := e.summable_iff.mp (hdouble.congr fun p ↦ (he_term p).symm)
  rw [show (∑' p : ℕ × ℕ, _) = ∑' q, g q by
        rw [← e.tsum_eq]; exact tsum_congr fun p ↦ (he_term p).symm,
    hdouble_sigma.tsum_sigma, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Finset.sum_coe_sort ((n + 1).divisors.filter Odd) (fun d ↦
    ((-1 : ℂ) ^ ((d - 1) / 2) / ((d : ℕ) : ℂ)) * (z ^ (n + 1) / (((n + 1) / d : ℕ) : ℂ)))]
  have hterm : ∀ d ∈ (n + 1).divisors.filter Odd,
      ((-1 : ℂ) ^ ((d - 1) / 2) / ((d : ℕ) : ℂ)) * (z ^ (n + 1) / (((n + 1) / d : ℕ) : ℂ)) =
      ((-1 : ℂ) ^ ((d - 1) / 2) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    intro d hd
    have hdiv := (Finset.mem_filter.mp hd).1
    have hdvd : d ∣ n + 1 := Nat.dvd_of_mem_divisors hdiv
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hdiv).ne'
    have hq0 : (((n + 1) / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.pos_of_mem_divisors hdiv)).ne'
    rw [show ((n + 1 : ℕ) : ℂ) = (d : ℂ) * (((n + 1) / d : ℕ) : ℂ) by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm]
    field_simp [hd0, hq0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  have h4c : (4 : ℂ) * (∑ d ∈ (n + 1).divisors.filter Odd, (-1 : ℂ) ^ ((d - 1) / 2)) =
      (twoSquaresCount (n + 1) : ℂ) := by
    have h4R : (4 : ℝ) * (∑ d ∈ (n + 1).divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2)) =
        (twoSquaresCount (n + 1) : ℝ) := by
      rw [sum_odd_divisors_sign_eq_sub_divisorsMod4Count (n + 1)]
      exact_mod_cast (twoSquaresCount_eq_four_mul_sub (Nat.succ_pos n)).symm
    simpa using congrArg Complex.ofReal h4R
  rw [← mul_assoc, ← mul_div_assoc, h4c]

private lemma summable_nat_succ_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1)) := by
  have hz_norm : ‖‖z‖‖ < 1 := by rwa [norm_norm]
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * ‖z‖ ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hz_norm).congr fun k ↦ by rw [pow_one]
  refine (((summable_nat_add_iff 1).mpr h1).mul_left C).congr fun n ↦ by ring

private lemma card_divisors_filter_le (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((n + 1).divisors.filter p).card ≤ n + 1 := by
  have hsub : (n + 1).divisors.filter p ⊆ Finset.Icc 1 (n + 1) := fun d hd ↦ by
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.succ_pos n), Nat.le_of_dvd (Nat.succ_pos n) hd.1.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma twoSquaresCount_le_four_mul (n : ℕ) :
    (twoSquaresCount (n + 1) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by
  have h4eq : (twoSquaresCount (n + 1) : ℝ) =
      4 * ((divisorsMod4Count 1 (n + 1) : ℝ) - (divisorsMod4Count 3 (n + 1) : ℝ)) := by
    exact_mod_cast twoSquaresCount_eq_four_mul_sub (Nat.succ_pos n)
  have hd1 : (divisorsMod4Count 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_divisors_filter_le n (fun d ↦ d % 4 = 1))
  have hd3 : (0 : ℝ) ≤ (divisorsMod4Count 3 (n + 1) : ℝ) := Nat.cast_nonneg _
  linarith

private lemma summable_twoSquaresCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (twoSquaresCount (n + 1) : ℂ) * z ^ (n + 1)) := by
  refine Summable.of_norm_bounded (summable_nat_succ_mul_norm_pow hz 4) fun n ↦ ?_
  have hr2_le := twoSquaresCount_le_four_mul n
  rw [norm_mul, Complex.norm_natCast, norm_pow]; gcongr

private lemma exists_bound_alternating_odd_ramanujanSum_div :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n M : ℕ),
      |∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
          (2 * i + 1 : ℝ)| ≤ B * ((n + 1 : ℕ) : ℝ) := by
  have hrange : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
        (-1 : ℝ) ^ j * (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ))
      atTop (𝓝 (4 / Real.pi)) := by
    have h0 := ArithmeticFunction.oddMoebiusAlternatingReciprocalSumEq
    rw [ArithmeticFunction.OddMoebiusAlternatingReciprocalSumEq_def, tendsto_atTop'] at h0
    rw [tendsto_atTop']
    intro s hs; obtain ⟨N₀, hN₀⟩ := h0 s hs
    refine ⟨N₀ + 1, fun K hK ↦ ?_⟩
    obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    exact hN₀ J (by omega)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hrange).subset_closedBall 0
  refine ⟨max C 0, le_max_right C 0, fun n M ↦ ?_⟩
  have hB : ∀ K : ℕ, |∑ j ∈ Finset.range K, (-1 : ℝ) ^ j *
      (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)| ≤ max C 0 := fun K ↦ by
    have hmem := hC ⟨K, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left C 0)
  rw [ArithmeticFunction.sum_range_alternating_odd_ramanujanSum_div_eq (Nat.succ_pos n) M]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ d ∈ (n + 1).divisors.filter Odd,
      |(-1 : ℝ) ^ ((d - 1) / 2) *
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1),
          (-1 : ℝ) ^ j * (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)| ≤
        max C 0 := fun d hd ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdpos : 0 < d := (Finset.mem_filter.mp hd).2.pos
    rw [show (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1) =
        Finset.range (((2 * M + 1) / d + 1) / 2) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨_, hle⟩
        have := (Nat.le_div_iff_mul_le hdpos).mpr hle; omega
      · intro hlt
        have hle := (Nat.le_div_iff_mul_le hdpos).mp (by omega : 2 * j + 1 ≤ (2 * M + 1) / d)
        have := Nat.le_mul_of_pos_right (2 * j + 1) hdpos; exact ⟨by omega, hle⟩]
    exact hB _
  calc ∑ d ∈ (n + 1).divisors.filter Odd, _
      ≤ ∑ _d ∈ (n + 1).divisors.filter Odd, max C 0 := Finset.sum_le_sum hterm_le
    _ = (((n + 1).divisors.filter Odd).card : ℝ) * max C 0 := by simp
    _ ≤ ((n + 1 : ℕ) : ℝ) * max C 0 := by
        gcongr; exact Nat.cast_le.mpr (card_divisors_filter_le n Odd)
    _ = max C 0 * ((n + 1 : ℕ) : ℝ) := mul_comm _ _

/-- Logarithmic-derivative power-series identity on `‖z‖ < 1`: as the truncation `M → ∞`,
`∑_{n ≥ 1} (π ∑_{i=0}^M (-1)^i c_{2i+1}(n) / (2i + 1)) z^n → ∑_{n ≥ 1} r_2(n) z^n`. -/
theorem section3_logDeriv_powerSeries_identity {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ ∑' n : ℕ,
        ((Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
            ((2 * i + 1 : ℕ) : ℂ)) * z ^ (n + 1))
      atTop (𝓝 (∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) * z ^ (n + 1))) := by
  obtain ⟨B, _, hunif⟩ := exists_bound_alternating_odd_ramanujanSum_div
  refine tendsto_tsum_of_dominated_convergence (summable_nat_succ_mul_norm_pow hz (Real.pi * B))
    (fun n ↦ (ramanujan_twoSquares_identity_complex (Nat.succ_pos n)).mul_const (z ^ (n + 1)))
    (Filter.Eventually.of_forall fun M n ↦ ?_)
  have hcast :
      (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
          ((2 * i + 1 : ℕ) : ℂ) =
      ((Real.pi * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
          (2 * i + 1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
    norm_pow]
  calc Real.pi * |∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
          (2 * i + 1 : ℝ)| * ‖z‖ ^ (n + 1)
      ≤ Real.pi * (B * ((n + 1 : ℕ) : ℝ)) * ‖z‖ ^ (n + 1) := by gcongr; exact hunif n M
    _ = Real.pi * B * ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1) := by ring

/-- Termwise-limit form of the logarithmic-derivative power-series identity on `‖z‖ < 1`:
`∑_{n ≥ 1} (π lim_{M → ∞} ∑_{i=0}^M (-1)^i c_{2i+1}(n) / (2i + 1)) z^n = ∑_{n ≥ 1} r_2(n) z^n`. -/
theorem section3_logDeriv_powerSeries_tsum_eq {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ,
        ((Real.pi : ℂ) * Filter.limUnder Filter.atTop (fun M : ℕ ↦
          ∑ i ∈ Finset.range (M + 1),
            (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
              ((2 * i + 1 : ℕ) : ℂ))) * z ^ (n + 1) =
      ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) * z ^ (n + 1) := by
  have hcoeff : ∀ n : ℕ,
      (Real.pi : ℂ) * Filter.limUnder Filter.atTop (fun M : ℕ ↦
        ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
            ((2 * i + 1 : ℕ) : ℂ)) =
      (twoSquaresCount (n + 1) : ℂ) := by
    intro n
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hlim :
        Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
            (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
              ((2 * i + 1 : ℕ) : ℂ))
          atTop (𝓝 ((twoSquaresCount (n + 1) : ℂ) / (Real.pi : ℂ))) := by
      refine ((ramanujan_twoSquares_identity_complex (Nat.succ_pos n)).div_const
        (Real.pi : ℂ)).congr fun M ↦ by field_simp [hpi0]
    rw [hlim.limUnder_eq]; field_simp [hpi0]
  exact ((summable_twoSquaresCount_mul_pow hz).hasSum.congr_fun fun n ↦ by rw [hcoeff n]).tsum_eq

/-! ### Theta function `θ₃(z)^2 - 1`, logarithmic derivative, and `Γ₀(4)` modularity -/

private def intSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
  invFun m := match m with
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv m := by cases m <;> rfl

private def twoSquaresFiberEquiv (n : ℕ) :
    { p : ℤ × ℤ // p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n } ≃
      { p : ℤ × ℤ // p ∈ twoSquaresForm.reprShell n } :=
  Equiv.subtypeEquivRight (mem_twoSquaresForm_reprShell_iff n)

private lemma norm_exp_pi_mul_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp, show (Real.pi * Complex.I * τ).re = -Real.pi * τ.im by
    simp [Complex.mul_re], Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma norm_exp_two_pi_mul_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * τ = Real.pi * Complex.I * (2 * τ) by ring]
  have h2τ : 0 < (2 * τ).im := by
    rw [Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    linarith
  exact norm_exp_pi_mul_I_mul_lt_one h2τ

private lemma exp_pi_mul_I_mul_nat_sq {τ : ℂ} (m : ℤ) :
    Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * τ) =
      Complex.exp (Real.pi * Complex.I * τ) ^ (m.natAbs ^ 2) := by
  rw [← Complex.exp_nat_mul]; congr 1
  have hsq : (m : ℂ) ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℂ) := by
    rw [← Int.cast_pow, show m ^ 2 = ((m.natAbs ^ 2 : ℕ) : ℤ) by rw [Nat.cast_pow, Int.natAbs_sq],
      Int.cast_natCast]
  rw [hsq]; ring

private lemma summable_pow_sq {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ ↦ q ^ (n ^ 2)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n ↦ ?_
  rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero n)

/-- Jacobi's third theta function `θ₃(z) = ∑_{m ∈ ℤ} z^{m²}` on the open unit disk `‖z‖ < 1`. -/
noncomputable def thetaThree (z : ℂ) : ℂ :=
  ∑' m : ℤ, z ^ (m.natAbs ^ 2)

theorem thetaThree_def (z : ℂ) :
    thetaThree z = ∑' m : ℤ, z ^ (m.natAbs ^ 2) := by rfl

@[simp] theorem thetaThree_zero : thetaThree 0 = 1 := by
  rw [thetaThree_def]
  have hterm : (fun m : ℤ ↦ (0 : ℂ) ^ (m.natAbs ^ 2)) =
      fun m : ℤ ↦ if m = 0 then (1 : ℂ) else 0 := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hne : m.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hm)
      simp [hm, zero_pow hne]
  rw [hterm, tsum_ite_eq]

private lemma summable_thetaThree_int {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℤ ↦ q ^ (m.natAbs ^ 2)) := by
  have hnat := summable_pow_sq hq
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

private lemma thetaThree_sq_eq_tsum_prod {q : ℂ} (hq : ‖q‖ < 1) :
    thetaThree q ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  have hsummZ := summable_thetaThree_int hq
  rw [sq, thetaThree_def, tsum_mul_tsum_of_summable_norm hsummZ.norm hsummZ.norm]
  exact tsum_congr fun p ↦ (pow_add q _ _).symm

/-- Theta-square generating series identity on the open unit disk: for every `z : ℂ` with
`‖z‖ < 1`, `θ₃(z)^2 - 1 = ∑_{n ≥ 1} r_2(n) z^n`. -/
theorem thetaThree_sq_sub_one_eq_tsum_twoSquaresCount {z : ℂ} (hz : ‖z‖ < 1) :
    thetaThree z ^ 2 - 1 = ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) * z ^ (n + 1) := by
  have hsummZ := summable_thetaThree_int hz
  have hprod_fib : Summable (fun p : ℤ × ℤ ↦ z ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    have hprodZ : Summable (fun p : ℤ × ℤ ↦ ‖z ^ (p.1.natAbs ^ 2)‖ * ‖z ^ (p.2.natAbs ^ 2)‖) :=
      hsummZ.norm.mul_of_nonneg hsummZ.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprodZ fun p ↦ by rw [pow_add, norm_mul]
  let eFib := Equiv.sigmaFiberEquiv (fun p : ℤ × ℤ ↦ p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
  have hsigma_summ :
      Summable (fun s : Σ n : ℕ, { p : ℤ × ℤ // p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n } ↦
        z ^ (s.2.1.1.natAbs ^ 2 + s.2.1.2.natAbs ^ 2)) :=
    eFib.summable_iff.mpr hprod_fib
  rw [thetaThree_sq_eq_tsum_prod hz, ← eFib.tsum_eq]
  simp only [eFib, Equiv.sigmaFiberEquiv_apply]
  rw [hsigma_summ.tsum_sigma]
  have hfiber : ∀ n : ℕ,
      (∑' p : { p : ℤ × ℤ // p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n },
        z ^ (p.1.1.natAbs ^ 2 + p.1.2.natAbs ^ 2)) = (twoSquaresCount n : ℂ) * z ^ n := by
    intro n
    have htsum_eq :
        (∑' p : { p : ℤ × ℤ // p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n },
          z ^ (p.1.1.natAbs ^ 2 + p.1.2.natAbs ^ 2)) =
        ∑' p : { p : ℤ × ℤ // p ∈ twoSquaresForm.reprShell n }, z ^ n := by
      rw [← (twoSquaresFiberEquiv n).tsum_eq]
      refine tsum_congr fun ⟨p, hp⟩ ↦ by
        dsimp only [twoSquaresFiberEquiv, Equiv.subtypeEquivRight_apply]; rw [hp]
    rw [htsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← TauCeti.BinaryQuadraticForm.reprCount_def]
    rfl
  simp_rw [hfiber]
  have hsummN : Summable (fun n : ℕ ↦ (twoSquaresCount n : ℂ) * z ^ n) :=
    (summable_nat_add_iff 1).mp (summable_twoSquaresCount_mul_pow hz)
  have hr2_0 : twoSquaresCount 0 = 1 :=
    TauCeti.BinaryQuadraticForm.reprCount_zero_of_posDef twoSquaresForm_posDef.1
      twoSquaresForm_posDef.2
  rw [hsummN.tsum_eq_zero_add, hr2_0, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]

private lemma jacobiTheta_eq_thetaThree_exp {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ = thetaThree (Complex.exp (Real.pi * Complex.I * τ)) := by
  have hq0 : ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := norm_exp_pi_mul_I_mul_lt_one hτ
  have htheta0 := jacobiTheta_eq_tsum_nat hτ
  have hnat0 : ∀ n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * τ) =
      Complex.exp (Real.pi * Complex.I * τ) ^ ((n + 1) ^ 2) := fun n ↦ by
    rw [show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℤ) : ℂ) by push_cast; ring, exp_pi_mul_I_mul_nat_sq]
    congr 1
  simp_rw [hnat0] at htheta0
  set q := Complex.exp (Real.pi * Complex.I * τ)
  have hnat := summable_pow_sq hq0
  have hsummZ := summable_thetaThree_int hq0
  have hsum_equiv : (∑' m : ℤ, q ^ (m.natAbs ^ 2)) =
      (∑' n : ℕ, q ^ (n ^ 2)) + ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
    rw [← intSumEquiv.tsum_eq]
    have hse : Summable (fun x : ℕ ⊕ ℕ ↦ q ^ ((intSumEquiv x).natAbs ^ 2)) :=
      intSumEquiv.summable_iff.mpr hsummZ
    rw [Summable.tsum_sum (hse.comp_injective Sum.inl_injective)
      (hse.comp_injective Sum.inr_injective)]
    congr 1
  rw [thetaThree_def, htheta0, hsum_equiv, hnat.tsum_eq_zero_add, zero_pow two_ne_zero,
    pow_zero, two_mul, add_assoc]

/-- Relation between Mathlib's `jacobiTheta` and `θ₃(q)` for `q = exp(2 π i τ)` (`0 < τ.im`):
`jacobiTheta (2 * τ) = thetaThree (exp (2 π i τ))`. -/
theorem jacobiTheta_two_mul_eq_thetaThree {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) = thetaThree (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  have h2τ : 0 < (2 * τ).im := by
    rw [Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    linarith
  rw [jacobiTheta_eq_thetaThree_exp h2τ,
    show Real.pi * Complex.I * (2 * τ) = 2 * Real.pi * Complex.I * τ by ring]

/-- Upper half-plane theta square identity in `q = exp(2 π i τ)`: for every `τ : ℂ` with
`0 < τ.im`, `jacobiTheta (2 * τ) ^ 2 - 1 = ∑_{n ≥ 1} r_2(n) exp(2 π i n τ)`. -/
theorem jacobiTheta_two_mul_sq_sub_one_eq_tsum_twoSquaresCount {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) ^ 2 - 1 =
      ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * τ) := by
  rw [jacobiTheta_two_mul_eq_thetaThree hτ,
    thetaThree_sq_sub_one_eq_tsum_twoSquaresCount (norm_exp_two_pi_mul_I_mul_lt_one hτ)]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring

/-- Jacobi theta square identity on the upper half-plane: for every `τ : ℂ` with `0 < τ.im`,
`jacobiTheta τ ^ 2 - 1 = ∑_{n ≥ 1} r_2(n) exp(π i n τ)`. -/
theorem jacobiTheta_sq_sub_one_eq_tsum_twoSquaresCount {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ ^ 2 - 1 =
      ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * τ) := by
  rw [jacobiTheta_eq_thetaThree_exp hτ,
    thetaThree_sq_sub_one_eq_tsum_twoSquaresCount (norm_exp_pi_mul_I_mul_lt_one hτ)]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring

/-- The Section 3 logarithmic series `4 * ∑_{i=0}^∞ (-1)^{i+1} log(1 - z^{2i+1}) / (2i + 1)`
representing the logarithm of the Section 3 infinite cyclotomic product on `‖z‖ < 1`. -/
noncomputable def section3LogSeries (z : ℂ) : ℂ :=
  4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) * (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))

theorem section3LogSeries_def (z : ℂ) :
    section3LogSeries z =
      4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)) := by rfl

private lemma hasDerivAt_section3LogSeries_aux {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt section3LogSeries (∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) * z ^ n) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  let g : ℕ → ℂ → ℂ := fun n w ↦
    ((twoSquaresCount (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)
  let g' : ℕ → ℂ → ℂ := fun n w ↦ (twoSquaresCount (n + 1) : ℂ) * w ^ n
  let u : ℕ → ℝ := fun n ↦ 4 * ((n + 1 : ℕ) : ℝ) * r ^ n
  have hu : Summable u := by
    have hnorm_r : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.le]; exact hr1
    have hu1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_r).congr fun n ↦ by rw [pow_one]
    have hu0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr.le hr1
    exact ((hu1.add hu0).mul_left 4).congr fun n ↦ by dsimp only [u]; push_cast; ring
  have hg_deriv : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    have hpow : HasDerivAt (fun x : ℂ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w := by
      have h := hasDerivAt_pow (n + 1) w
      rwa [Nat.add_sub_cancel] at h
    have hc : HasDerivAt (g n)
        (((twoSquaresCount (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) *
          (((n + 1 : ℕ) : ℂ) * w ^ n)) w :=
      hpow.const_mul _
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rwa [← mul_assoc, div_mul_cancel₀ _ hn0] at hc
  have hg'_bound : ∀ n w, w ∈ Metric.ball (0 : ℂ) r → ‖g' n w‖ ≤ u n := by
    intro n w hw
    have hw_le : ‖w‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw.le
    have hr2_le := twoSquaresCount_le_four_mul n
    dsimp only [g', u]
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    gcongr
  have hg0 : Summable (fun n ↦ g n 0) :=
    summable_zero.congr fun n ↦ by simp [g, zero_pow (Nat.succ_ne_zero n)]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hzr
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self hr) hg0
    hz_ball
  refine htsum.congr_of_eventuallyEq ?_
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz
  filter_upwards [Metric.isOpen_ball.mem_nhds hz1] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [section3LogSeries_def]
  exact four_mul_tsum_alternating_log_one_sub_odd_pow hw

/-- Term-by-term complex derivative of `section3LogSeries` on `‖z‖ < 1`:
`(d/dz) section3LogSeries(z) = ∑_{n=0}^∞ r_2(n + 1) z^n`. -/
theorem hasDerivAt_section3LogSeries {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt section3LogSeries (∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) * z ^ n) z :=
  hasDerivAt_section3LogSeries_aux hz

/-- Logarithmic derivative of the Section 3 cyclotomic product equals `θ₃(z)^2 - 1` on
`‖z‖ < 1`: `z * (d/dz) section3LogSeries(z) = thetaThree z ^ 2 - 1`. -/
theorem section3_logDeriv_eq_thetaThree_sq_sub_one {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv section3LogSeries z = thetaThree z ^ 2 - 1 := by
  rw [(hasDerivAt_section3LogSeries hz).deriv, ← tsum_mul_left,
    thetaThree_sq_sub_one_eq_tsum_twoSquaresCount hz]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ]; ring

/-- On the upper half-plane, `jacobiTheta (2 * τ) ^ 2` equals the weight-one binary theta series
`TauCeti.IntegralLattice.binaryThetaSeries 1 0 1` of the sum-of-two-squares lattice `ℤ²`. -/
theorem jacobiTheta_two_mul_sq_eq_binaryThetaSeries (τ : UpperHalfPlane) :
    jacobiTheta (2 * (τ : ℂ)) ^ 2 =
      TauCeti.IntegralLattice.binaryThetaSeries 1 0 1 (by decide) (by decide) τ := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ < 1 :=
    norm_exp_two_pi_mul_I_mul_lt_one τ.im_pos
  rw [jacobiTheta_two_mul_eq_thetaThree τ.im_pos, thetaThree_sq_eq_tsum_prod hq,
    TauCeti.IntegralLattice.binaryThetaSeries_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  have hsq1 : ((p.1.natAbs ^ 2 : ℕ) : ℤ) = p.1 ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  have hsq2 : ((p.2.natAbs ^ 2 : ℕ) : ℤ) = p.2 ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  have hsqC : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℂ) =
      ((1 * p.1 ^ 2 + 0 * p.1 * p.2 + 1 * p.2 ^ 2 : ℤ) : ℂ) := by
    rw [← Int.cast_natCast (p.1.natAbs ^ 2 + p.2.natAbs ^ 2), Nat.cast_add, hsq1, hsq2]
    push_cast; ring
  rw [show ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (τ : ℂ)) =
      2 * Real.pi * Complex.I * ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℂ) * (τ : ℂ) by ring,
    hsqC]

/-- Weight-one modularity on `Γ₀(4)` for `θ₃(2τ)^2 = jacobiTheta (2 * τ) ^ 2` via
`TauCeti.IntegralLattice.binaryThetaForm 1 0 1`: holomorphy on `ℍ`, cusp boundedness, weight-1
`Γ₀(4)` transformation law with character `kroneckerSym (-4) (A 1 1)`, and identification with
the logarithmic derivative `q (d/dq) section3LogSeries(q) = f(τ) - 1`. -/
theorem section3_theta_sq_modular_Gamma0_four :
    let f := TauCeti.IntegralLattice.binaryThetaForm 1 0 1 (by decide) (by decide)
    (∀ τ : UpperHalfPlane, f τ = jacobiTheta (2 * (τ : ℂ)) ^ 2) ∧
    MDiff (⇑f) ∧
    (∀ {p : OnePoint ℝ}, IsCusp p 𝒮ℒ → p.IsBoundedAt (⇑f) 1) ∧
    (∀ {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}, A ∈ CongruenceSubgroup.Gamma0 4 →
      (⇑f ∣[(1 : ℤ)] A) = (TauCeti.kroneckerSym (-4) (A 1 1) : ℂ) • ⇑f) ∧
    (∀ τ : UpperHalfPlane,
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
          deriv section3LogSeries (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) =
        f τ - 1 ∧
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
          deriv section3LogSeries (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))) =
        ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (τ : ℂ))) := by
  intro f
  have hf : (⇑f : UpperHalfPlane → ℂ) =
      TauCeti.IntegralLattice.binaryThetaSeries 1 0 1 (by decide) (by decide) :=
    TauCeti.IntegralLattice.coe_binaryThetaForm 1 0 1 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact (congrFun hf τ).trans (jacobiTheta_two_mul_sq_eq_binaryThetaSeries τ).symm
  · rw [hf]
    exact TauCeti.IntegralLattice.binaryThetaSeries_mdifferentiable 1 0 1 (by decide) (by decide)
  · intro p hp
    rw [hf]
    exact TauCeti.IntegralLattice.binaryThetaSeries_isBoundedAt_cusps 1 0 1 (by decide) (by decide)
      hp
  · intro A hA
    rw [hf]
    have h4 : (4 * (1 : ℤ) * 1 - 0 ^ 2).natAbs = 4 := by norm_num
    have hn4 : -(4 * (1 : ℤ) * 1 - 0 ^ 2) = -4 := by norm_num
    have hres := TauCeti.IntegralLattice.binaryThetaSeries_slash_Gamma0 1 0 1 (by decide)
      (by decide)
      (h4.symm ▸ hA)
    rwa [hn4] at hres
  · intro τ
    have hq := norm_exp_two_pi_mul_I_mul_lt_one τ.im_pos
    have hftau : f τ = jacobiTheta (2 * (τ : ℂ)) ^ 2 :=
      (congrFun hf τ).trans (jacobiTheta_two_mul_sq_eq_binaryThetaSeries τ).symm
    have hlog := section3_logDeriv_eq_thetaThree_sq_sub_one hq
    rw [← jacobiTheta_two_mul_eq_thetaThree τ.im_pos, ← hftau] at hlog
    refine ⟨hlog, hlog.trans ?_⟩
    rw [hftau]
    exact jacobiTheta_two_mul_sq_sub_one_eq_tsum_twoSquaresCount τ.im_pos

/-- Combined Section 3 identity for `q = exp(2 π i τ)` on the upper half-plane (`0 < τ.im`):
`jacobiTheta (2 * τ) ^ 2 - 1 = ∑_{n ≥ 1} r_2(n) exp(2 π i n τ)`,
`q * (d/dq) section3LogSeries(q) = jacobiTheta (2 * τ) ^ 2 - 1`, and every coefficient `r_2(n)`
(`n ≥ 1`) equals `π * ∑_{i=0}^∞ (-1)^i c_{2i+1}(n) / (2i + 1)`. -/
theorem section3_jacobiTheta_identity {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) ^ 2 - 1 =
      ∑' n : ℕ, (twoSquaresCount (n + 1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * τ) ∧
    Complex.exp (2 * Real.pi * Complex.I * τ) *
        deriv section3LogSeries (Complex.exp (2 * Real.pi * Complex.I * τ)) =
      jacobiTheta (2 * τ) ^ 2 - 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      Tendsto (fun M : ℕ ↦ (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum n (2 * i + 1) : ℂ) /
            ((2 * i + 1 : ℕ) : ℂ))
        atTop (𝓝 (twoSquaresCount n : ℂ)) :=
  ⟨jacobiTheta_two_mul_sq_sub_one_eq_tsum_twoSquaresCount hτ,
    by
      rw [section3_logDeriv_eq_thetaThree_sq_sub_one (norm_exp_two_pi_mul_I_mul_lt_one hτ),
        jacobiTheta_two_mul_eq_thetaThree hτ],
    fun _ hn ↦ ramanujan_twoSquares_identity_complex hn⟩

end

end Papers.arxiv_2511_16975
