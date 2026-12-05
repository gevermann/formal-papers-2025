module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa Cortadellas Benitez, Carlos
   D'Andrea, Ana Belen de Felipe, Joel Hurtado Moreno, M. Eulalia Montoro, "On the effective
   Pourchet's Theorem", arXiv:2511.11783, https://arxiv.org/abs/2511.11783. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2511_11783.HankelDiscriminant
public import Papers.arxiv_2511_11783.PadicPolynomials
public import Papers.arxiv_2511_11783.PourchetCriterion
public import TauCeti.Algebra.Polynomial.Reverse

import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Effective Pourchet Algorithms and Counterexample Families

This module formalizes the algorithms and counterexample results from Section 1, Section 2
(`Algorithm \ref{algc}`, `Algorithm \ref{alg9}`, `Algorithm \ref{algn}`), and Section 3
(`Theorem \ref{ct1}`, `Proposition \ref{dos}`, `Theorem \ref{uno}`) of
*On the effective Pourchet's Theorem* (`arXiv:2511.11783`), proved under standard Lean axioms:

1. **Odd-valuation reduction algorithm (`Algorithm \ref{algc}`)**:
   `algcInit`, `algcStep`, `algcCandidate`, and Newton polygon purity
   (`isPureNewton_sub_two_zpow`) for $f(x) - 2^{-2l}$.
2. **Necessity of the odd leading-valuation hypothesis (`Proposition \ref{dos}`)**:
   for $f(x) = g(x)^2 + 8a - 1$ with $a \in \mathbb{Z}_{>0}$ and $\deg g = 2k + 1$,
   $f > 0$ on $\mathbb{R}$, $\mathrm{ord}_2(\mathrm{lc}(f))$ is even,
   $f \notin \Sigma_4(\mathbb{Q}[x])$, and $f(x) - 2^{-2l} \notin \Sigma_4(\mathbb{Q}[x])$ for all
   $l \ge 2$ (`proposition_dos`).
3. **Counterexample family to `Algorithm \ref{alg9}` (`Theorem \ref{ct1}`)**:
   for $f_{k,N}(x) = \frac{4}{N^2}x^{2(2k+1)} + \frac{1}{N^2}x^{2k+1} + \frac{4}{N^2}$ with
   $N$ odd and $N > 64$, `alg9Init` initializes $l \ge 6$ (`six_le_alg9Init_of_lt_fknPoly`), and
   for every $l \ge 6$ neither $f_{k,N}(x) - 2^{-2l}$ nor $f_{k,N}(x) - 2^{-2l}x^{\deg f_{k,N}}$
   is irreducible in $\mathbb{Q}_2[x]$ or in $\Sigma_4(\mathbb{Q}[x])$, so `Algorithm \ref{alg9}`
   never terminates (`theorem_ct1`).
4. **Degree-multiple-of-$4$ algorithm (`Algorithm \ref{algn}` and `Theorem \ref{uno}`)**:
   `algnOutput` terminates in at most $2(d/4)$ steps in the even-$k_d$ branch (and $d$ steps in
   the odd-$k_d$ branch) and satisfies $f - (\mathrm{algnOutput}\;f\;\varepsilon)^2 \in
   \Sigma_4(\mathbb{Q}[x])$ (`theorem_uno`).

## Source correspondence

- `Algorithm \ref{algc}`: `newtonSlopeBound`, `algcBoundOne`, `algcBoundTwo`, `algcBoundThree`,
  `algcInit`, `algcStep`, `algcCandidate`.
- `Proposition \ref{dos}`: `dosPoly`, `dosPoly_pos_real`,
  `dosPoly_even_padicValRat_leadingCoeff`, `dosPoly_notMem_sumSqBounded_four`,
  `dosPoly_sub_two_pow_notMem_sumSqBounded_four`, `proposition_dos`.
- `Algorithm \ref{alg9}` & `Theorem \ref{ct1}`: `fknPoly`, `alg9Init`, `alg9Step`,
  `fknPoly_eq_sq_add`, `fknPoly_pos_real`, `fknPoly_squarefree`,
  `fknPoly_notMem_sumSqBounded_four`, `fknPoly_reverse_eq`, `six_le_alg9Init_of_lt_fknPoly`,
  `fknPoly_sub_const_not_irreducible_padicTwo`, `fknPoly_sub_monomial_not_irreducible_padicTwo`,
  `theorem_ct1`.
- `Algorithm \ref{algn}` & `Theorem \ref{uno}`: `algnStep`, `algnSearchBound`,
  `algnSearchSteps`, `algnExponent`, `algnOutput`, `theorem_uno`.
-/

@[expose] public section

namespace Papers.arxiv_2511_11783

open IsDiscreteValuationRing Polynomial

/-! ### 1. Shared $2$-adic Obstruction and Valuation Helpers -/

section PadicHelpers

private lemma even_natDegree_of_even_odd_mult_padicTwo :
    ∀ P : ℚ_[2][X], P ≠ 0 →
      (∀ q : ℚ_[2][X], Irreducible q → Odd q.natDegree → Even (multiplicity q P)) →
      Even P.natDegree := by
  classical
  intro P
  induction P using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro hP0; exact absurd rfl hP0
  | @h1 u hu => intro _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Even.zero
  | @hpr p i hp =>
    intro _ hev
    rw [natDegree_pow]
    rcases Nat.even_or_odd p.natDegree with hp_even | hp_odd
    · exact hp_even.mul_left i
    · have hi_even : Even i := by
        simpa [multiplicity_pow_self hp.irreducible.ne_zero hp.irreducible.not_isUnit] using
          hev p hp.irreducible hp_odd
      exact hi_even.mul_right p.natDegree
  | @hcp x y hrel ihx ihy =>
    intro hxy0 hev
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
    have hstep : ∀ {u v : ℚ_[2][X]}, IsRelPrime u v → u * v ≠ 0 →
        (∀ q : ℚ_[2][X], Irreducible q → Odd q.natDegree → Even (multiplicity q (u * v))) →
        ∀ q : ℚ_[2][X], Irreducible q → Odd q.natDegree → Even (multiplicity q u) := by
      intro u v huv huv0 hev' q hq hq_odd
      have hfin : FiniteMultiplicity q (u * v) := (hq.prime.finiteMultiplicity_iff_ne_zero).mpr huv0
      have hmul := hev' q hq hq_odd
      rw [multiplicity_mul hq.prime hfin] at hmul
      by_cases hqv : q ∣ v
      · rw [multiplicity_eq_zero_of_not_dvd fun hqu ↦ hq.not_isUnit (huv hqu hqv)]
        exact Even.zero
      · rwa [multiplicity_eq_zero_of_not_dvd hqv, add_zero] at hmul
    rw [natDegree_mul hx0 hy0]
    exact (ihx hx0 (hstep hrel hxy0 hev)).add
      (ihy hy0 (hstep hrel.symm (mul_comm x y ▸ hxy0) fun q hq ho ↦ mul_comm x y ▸ hev q hq ho))

private lemma exists_odd_deg_odd_mult_factor_of_odd_natDegree {A : ℚ_[2][X]}
    (hA_odd : Odd A.natDegree) :
    ∃ q : ℚ_[2][X], Irreducible q ∧ Odd q.natDegree ∧ Odd (multiplicity q A) := by
  by_contra hnone
  push Not at hnone
  have hev : Even A.natDegree :=
    even_natDegree_of_even_odd_mult_padicTwo A (ne_zero_of_natDegree_gt hA_odd.pos)
      fun q hq hq_odd ↦ hnone q hq hq_odd
  exact (Nat.not_odd_iff_even.mpr hev) hA_odd

private lemma notMem_sumSqBounded_four_of_coprime_odd_factors {f : ℚ[X]} (hf0 : f ≠ 0)
    {A B : ℚ_[2][X]} (hfac : f.map (algebraMap ℚ ℚ_[2]) = A * B)
    (hcop : IsCoprime A B) (hA_odd : Odd A.natDegree) :
    f ∉ Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨q, hq, hq_deg, hq_multA⟩ := exists_odd_deg_odd_mult_factor_of_odd_natDegree hA_odd
  have hqA : q ∣ A := by
    simpa using dvd_trans (pow_dvd_pow q hq_multA.pos) (pow_multiplicity_dvd q A)
  have hq_not_B : ¬ q ∣ B := fun hqB ↦ hq.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
  have hf2_ne : f.map (algebraMap ℚ ℚ_[2]) ≠ 0 := by
    rwa [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective]
  have hfin : FiniteMultiplicity q (f.map (algebraMap ℚ ℚ_[2])) :=
    (hq.prime.finiteMultiplicity_iff_ne_zero).mpr hf2_ne
  have hq_mult_f : Odd (multiplicity q (f.map (algebraMap ℚ ℚ_[2]))) := by
    rw [hfac] at hfin ⊢
    rw [multiplicity_mul hq.prime hfin, multiplicity_eq_zero_of_not_dvd hq_not_B, add_zero]
    exact hq_multA
  exact notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo hf0 hq hq_deg hq_mult_f

private lemma realAddVal_padicInt_unit (u : ℤ_[2]ˣ) :
    realAddVal ℤ_[2] ℚ_[2] (algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])) = 0 := by
  have hmul : algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2]) *
      algebraMap ℤ_[2] ℚ_[2] ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hsum := congrArg (realAddVal ℤ_[2] ℚ_[2]) hmul
  rw [(realAddVal ℤ_[2] ℚ_[2]).map_mul, realAddVal_one] at hsum
  have hnonneg : ∀ v : ℤ_[2]ˣ, 0 ≤ realAddVal ℤ_[2] ℚ_[2] (algebraMap ℤ_[2] ℚ_[2] (v : ℤ_[2])) := by
    intro v; rw [realAddVal_algebraMap]; cases addVal ℤ_[2] (v : ℤ_[2]) <;> simp
  have hne_top : ∀ v : ℤ_[2]ˣ,
      realAddVal ℤ_[2] ℚ_[2] (algebraMap ℤ_[2] ℚ_[2] (v : ℤ_[2])) ≠ ⊤ := by
    intro v; rw [realAddVal_algebraMap]
    intro htop
    have hv0 : (v : ℤ_[2]) = 0 := by
      cases h : addVal ℤ_[2] (v : ℤ_[2]) with
      | top => exact addVal_eq_top_iff.mp h
      | coe n => rw [h] at htop; simp at htop
    exact v.ne_zero hv0
  have h1 := hnonneg u
  have h2 := hnonneg u⁻¹
  cases hv1 : realAddVal ℤ_[2] ℚ_[2] (algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])) with
  | top => exact absurd hv1 (hne_top u)
  | coe r₁ =>
    cases hv2 : realAddVal ℤ_[2] ℚ_[2] (algebraMap ℤ_[2] ℚ_[2] ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) with
    | top => exact absurd hv2 (hne_top u⁻¹)
    | coe r₂ =>
      rw [hv1, hv2, ← WithTop.coe_add, WithTop.coe_eq_zero] at hsum
      rw [hv1] at h1; rw [hv2] at h2
      have hr1 : r₁ = 0 := by linarith [WithTop.coe_le_coe.mp h1, WithTop.coe_le_coe.mp h2]
      rw [hr1, WithTop.coe_zero]

private lemma realAddVal_ratCast_two {q : ℚ} (hq : q ≠ 0) :
    realAddVal ℤ_[2] ℚ_[2] (q : ℚ_[2]) = ((padicValRat 2 q : ℝ) : WithTop ℝ) := by
  set k₁ : ℕ := padicValInt 2 q.num
  set k₂ : ℕ := multiplicity 2 q.den
  obtain ⟨a, ha⟩ := (padicValInt_dvd q.num : (2 : ℤ) ^ k₁ ∣ q.num)
  obtain ⟨b, hb⟩ := pow_multiplicity_dvd 2 q.den
  have ha_odd : ¬ (2 : ℤ) ∣ a := by
    rintro ⟨r, rfl⟩
    have hdvd : (2 : ℕ) ^ (k₁ + 1) ∣ q.num.natAbs := by
      rw [← Int.natCast_dvd]
      exact_mod_cast (⟨r, by rw [ha, pow_succ]; ring⟩ : (2 : ℤ) ^ (k₁ + 1) ∣ q.num)
    have hle : k₁ + 1 ≤ k₁ := by
      simpa [k₁, padicValInt] using
        (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))).mp hdvd
    omega
  have hb_odd : ¬ 2 ∣ b := by
    rintro ⟨r, rfl⟩
    have hle : k₂ + 1 ≤ k₂ :=
      (multiplicity_dvd_iff_le q.den_ne_zero).mp ⟨r, by rw [hb, pow_succ]; ring⟩
    omega
  have ha_unit : IsUnit (a : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr ha_odd
  have hb_unit : IsUnit (b : ℤ_[2]) := PadicInt.isUnit_natCast_iff.mpr hb_odd
  have h2_eq : algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2]) = (2 : ℚ_[2]) :=
    map_ofNat (algebraMap ℤ_[2] ℚ_[2]) 2
  have h2_ne : algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2]) ≠ 0 := by rw [h2_eq]; norm_num
  have hq_cast : (q : ℚ_[2]) =
      (algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2])) ^ ((k₁ : ℤ) - (k₂ : ℤ)) *
        algebraMap ℤ_[2] ℚ_[2] (ha_unit.unit : ℤ_[2]) *
        algebraMap ℤ_[2] ℚ_[2] ((hb_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) := by
    have hq_div : (q : ℚ_[2]) = (q.num : ℚ_[2]) / (q.den : ℚ_[2]) := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hnum_cast : (q.num : ℚ_[2]) =
        (algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2])) ^ (k₁ : ℤ) *
          algebraMap ℤ_[2] ℚ_[2] (ha_unit.unit : ℤ_[2]) := by
      rw [zpow_natCast, IsUnit.unit_spec, h2_eq, map_intCast]
      exact_mod_cast ha
    have hden_cast : (q.den : ℚ_[2]) =
        (algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2])) ^ (k₂ : ℤ) *
          algebraMap ℤ_[2] ℚ_[2] (hb_unit.unit : ℤ_[2]) := by
      rw [zpow_natCast, IsUnit.unit_spec, h2_eq, map_natCast]
      exact_mod_cast hb
    have hinv_b : (algebraMap ℤ_[2] ℚ_[2] (hb_unit.unit : ℤ_[2]))⁻¹ =
        algebraMap ℤ_[2] ℚ_[2] ((hb_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) := by
      apply inv_eq_of_mul_eq_one_right; rw [← map_mul, Units.mul_inv, map_one]
    rw [hq_div, hnum_cast, hden_cast, div_eq_mul_inv, mul_inv, zpow_sub₀ h2_ne, hinv_b]; ring
  rw [hq_cast, (realAddVal ℤ_[2] ℚ_[2]).map_mul, (realAddVal ℤ_[2] ℚ_[2]).map_mul]
  have h2_p : algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2]) =
      algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]) := by norm_num
  rw [h2_p, realAddVal_uniformizer_zpow (PadicInt.irreducible_p (p := 2)) ((k₁ : ℤ) - (k₂ : ℤ)),
    realAddVal_padicInt_unit ha_unit.unit, realAddVal_padicInt_unit hb_unit.unit⁻¹,
    add_zero, add_zero, padicValRat_def]

private lemma eight_dvd_odd_sq_sub_one (N : ℕ) (hN : Odd N) : (8 : ℤ) ∣ (N : ℤ) ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ := hN
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨(r : ℤ) * (2 * (r : ℤ) + 1), ?_⟩; push_cast; ring
  · refine ⟨((r : ℤ) + 1) * (2 * (r : ℤ) + 1), ?_⟩; push_cast; ring

end PadicHelpers

/-! ### 2. Odd-Valuation Reduction Algorithm (`Algorithm \ref{algc}`) -/

section AlgorithmC

/-- Individual interior Newton-polygon slope bound `(j * k_d - d * k_j) / (2 * d - 2 * j)` in `ℚ`
for `Algorithm \ref{algc}` and `Algorithm \ref{algn}`. -/
noncomputable def newtonSlopeBound (f : ℚ[X]) (j : ℕ) : ℚ :=
  ((j : ℚ) * (padicValRat 2 f.leadingCoeff : ℚ) -
    (f.natDegree : ℚ) * (padicValRat 2 (f.coeff j) : ℚ)) /
    (2 * (f.natDegree : ℚ) - 2 * (j : ℚ))

/-- Definitional unfolding of `newtonSlopeBound`. -/
theorem newtonSlopeBound_def (f : ℚ[X]) (j : ℕ) :
    newtonSlopeBound f j =
      ((j : ℚ) * (padicValRat 2 f.leadingCoeff : ℚ) -
        (f.natDegree : ℚ) * (padicValRat 2 (f.coeff j) : ℚ)) /
        (2 * (f.natDegree : ℚ) - 2 * (j : ℚ)) := rfl

/-- Positivity lower bound `l₁ = ⌈-1/2 * log₂ ε⌉` in `Algorithm \ref{algc}` and
`Algorithm \ref{algn}`. -/
noncomputable def algcBoundOne (ε : ℝ) : ℤ :=
  ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉

/-- Definitional unfolding of `algcBoundOne`. -/
theorem algcBoundOne_def (ε : ℝ) :
    algcBoundOne ε = ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉ := rfl

/-- Constant-coefficient valuation lower bound `l₂ = ⌈-k₀ / 2⌉ + 1` in `Algorithm \ref{algc}` and
`Algorithm \ref{algn}`. -/
noncomputable def algcBoundTwo (f : ℚ[X]) : ℤ :=
  ⌈-(padicValRat 2 (f.coeff 0) : ℝ) / 2⌉ + 1

/-- Definitional unfolding of `algcBoundTwo`. -/
theorem algcBoundTwo_def (f : ℚ[X]) :
    algcBoundTwo f = ⌈-(padicValRat 2 (f.coeff 0) : ℝ) / 2⌉ + 1 := rfl

/-- Interior Newton-polygon lower bound `l₃` in `Algorithm \ref{algc}` and `Algorithm \ref{algn}`:
the ceiling of the maximum of `(j * k_d - d * k_j) / (2 * d - 2 * j)` over `0 < j < d` with
`f.coeff j ≠ 0` (or `0` when no such interior coefficients exist). -/
noncomputable def algcBoundThree (f : ℚ[X]) : ℤ :=
  let S := (Finset.Ioo 0 f.natDegree).filter fun j ↦ f.coeff j ≠ 0
  if h : S.Nonempty then ⌈S.sup' h (newtonSlopeBound f)⌉ else 0

/-- Definitional unfolding of `algcBoundThree`. -/
theorem algcBoundThree_def (f : ℚ[X]) :
    algcBoundThree f =
      let S := (Finset.Ioo 0 f.natDegree).filter fun j ↦ f.coeff j ≠ 0
      if h : S.Nonempty then ⌈S.sup' h (newtonSlopeBound f)⌉ else 0 := rfl

/-- Initial exponent `l_init = max {l₁, l₂, l₃}` (cast to `ℕ`) in `Algorithm \ref{algc}` and
`Algorithm \ref{algn}`. -/
noncomputable def algcInit (f : ℚ[X]) (ε : ℝ) : ℕ :=
  (max (algcBoundOne ε) (max (algcBoundTwo f) (algcBoundThree f))).toNat

/-- Definitional unfolding of `algcInit`. -/
theorem algcInit_def (f : ℚ[X]) (ε : ℝ) :
    algcInit f ε =
      (max (algcBoundOne ε) (max (algcBoundTwo f) (algcBoundThree f))).toNat := rfl

/-- Termination predicate `gcd(d, 2 * l + k_d) = 1` at step `l` of `Algorithm \ref{algc}`. -/
noncomputable def algcStep (f : ℚ[X]) (l : ℕ) : Prop :=
  Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 1

/-- Definitional unfolding of `algcStep`. -/
theorem algcStep_def (f : ℚ[X]) (l : ℕ) :
    algcStep f l ↔
      Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 1 := Iff.rfl

noncomputable instance (f : ℚ[X]) (l : ℕ) : Decidable (algcStep f l) := by
  unfold algcStep
  infer_instance

/-- Candidate output `2 ^ (-l)` in `ℚ[X]` produced by `Algorithm \ref{algc}` and
`Algorithm \ref{algn}` at exponent `l : ℕ`. -/
noncomputable def algcCandidate (l : ℕ) : ℚ[X] :=
  C ((2 : ℚ) ^ (-(l : ℤ)))

/-- Definitional unfolding of `algcCandidate`. -/
theorem algcCandidate_def (l : ℕ) :
    algcCandidate l = C ((2 : ℚ) ^ (-(l : ℤ))) := rfl

/-- Evaluation of `algcCandidate l` over `ℝ`. -/
theorem algcCandidate_eval_real (l : ℕ) (t : ℝ) :
    ((algcCandidate l).map (algebraMap ℚ ℝ)).eval t = (2 : ℝ) ^ (-(l : ℤ)) := by
  simp [algcCandidate_def]

/-- Algebraic evaluation of `algcCandidate l` over `ℝ` in `simp`-normal form. -/
@[simp, grind =] theorem algcCandidate_aeval_real (l : ℕ) (t : ℝ) :
    Polynomial.aeval t (algcCandidate l) = (2 : ℝ) ^ (-(l : ℤ)) := by
  simp [algcCandidate_def]

theorem algcBoundOne_le_algcInit (f : ℚ[X]) (ε : ℝ) :
    algcBoundOne ε ≤ (algcInit f ε : ℤ) :=
  (le_max_left _ _).trans (Int.self_le_toNat _)

theorem algcBoundTwo_le_algcInit (f : ℚ[X]) (ε : ℝ) :
    algcBoundTwo f ≤ (algcInit f ε : ℤ) :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (Int.self_le_toNat _)

theorem algcBoundThree_le_algcInit (f : ℚ[X]) (ε : ℝ) :
    algcBoundThree f ≤ (algcInit f ε : ℤ) :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (Int.self_le_toNat _)

theorem newtonSlopeBound_le_algcBoundThree {f : ℚ[X]} {j : ℕ}
    (hj0 : 0 < j) (hjd : j < f.natDegree) (hcj : f.coeff j ≠ 0) :
    newtonSlopeBound f j ≤ (algcBoundThree f : ℚ) := by
  let S := (Finset.Ioo 0 f.natDegree).filter fun i ↦ f.coeff i ≠ 0
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj0, hjd⟩, hcj⟩
  have hne : S.Nonempty := ⟨j, hjS⟩
  have hle : newtonSlopeBound f j ≤ S.sup' hne (newtonSlopeBound f) :=
    Finset.le_sup' (newtonSlopeBound f) hjS
  rw [algcBoundThree_def]
  dsimp only
  split_ifs with hne'
  · exact hle.trans (Int.le_ceil _)
  · exact absurd hne hne'

/-- Any exponent `l : ℕ` with `algcBoundOne ε ≤ l` satisfies `(2 : ℝ) ^ (-2 * l) ≤ ε`. -/
theorem two_zpow_neg_two_mul_le_of_boundOne {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : algcBoundOne ε ≤ (l : ℤ)) :
    (2 : ℝ) ^ (-(2 * (l : ℤ))) ≤ ε := by
  have hl_real : -(1 / 2 : ℝ) * Real.logb 2 ε ≤ (l : ℝ) :=
    (Int.ceil_le.mp hl).trans (by exact_mod_cast le_rfl)
  have hlog_ge : ((-(2 * (l : ℤ)) : ℤ) : ℝ) ≤ Real.logb 2 ε := by
    push_cast
    linarith
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hrpow_le : (2 : ℝ) ^ (((-(2 * (l : ℤ)) : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (Real.logb 2 ε) :=
    Real.rpow_le_rpow_of_exponent_le h2_gt1.le hlog_ge
  rw [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) hε] at hrpow_le
  exact hrpow_le

/-- For any `f : ℚ[X]` of positive degree and `l ≥ max {l₂, l₃}`, the polynomial
`f(x) - 2 ^ (-2 * l)` has a pure Newton polygon over `ℚ_[2]` of slope `(2 * l + k_d) / d`. -/
theorem isPureNewton_sub_two_zpow {f : ℚ[X]} (hd : 0 < f.natDegree) {l : ℕ}
    (hl2 : algcBoundTwo f ≤ (l : ℤ)) (hl3 : algcBoundThree f ≤ (l : ℤ)) :
    IsPureNewton ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2]))
      (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ)) / (f.natDegree : ℚ)) := by
  let c : ℚ := (2 : ℚ) ^ (-(2 * (l : ℤ)))
  let g : ℚ[X] := f - C c
  let G : ℚ_[2][X] := g.map (algebraMap ℚ ℚ_[2])
  have hc_val : padicValRat 2 c = -(2 * (l : ℤ)) := by
    have h2_self : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by norm_num)
    dsimp only [c]
    rw [padicValRat.zpow, h2_self, mul_one]
  have hl2_lt : -(2 * (l : ℤ)) < padicValRat 2 (f.coeff 0) := by
    have hceil : -(padicValRat 2 (f.coeff 0) : ℝ) / 2 ≤ ((algcBoundTwo f - 1 : ℤ) : ℝ) := by
      rw [show algcBoundTwo f - 1 = ⌈-(padicValRat 2 (f.coeff 0) : ℝ) / 2⌉ by
        rw [algcBoundTwo_def]; ring]
      exact Int.le_ceil _
    have hl2_real : ((algcBoundTwo f : ℤ) : ℝ) ≤ (l : ℝ) := Int.cast_le.mpr hl2
    push_cast at hceil
    have hlt_real : ((-(2 * (l : ℤ)) : ℤ) : ℝ) < (padicValRat 2 (f.coeff 0) : ℝ) := by
      push_cast; linarith
    exact Int.cast_lt.mp hlt_real
  have hg0_coeff : g.coeff 0 = f.coeff 0 - c := by simp [g, coeff_C]
  have hg0_ne : g.coeff 0 ≠ 0 := by
    intro h0
    have hfc : f.coeff 0 = c := sub_eq_zero.mp (hg0_coeff ▸ h0)
    rw [hfc, hc_val] at hl2_lt; omega
  have hg0_val : padicValRat 2 (g.coeff 0) = -(2 * (l : ℤ)) := by
    rw [hg0_coeff, sub_eq_add_neg]
    have hneg_c_val : padicValRat 2 (-c) = -(2 * (l : ℤ)) := by rw [padicValRat.neg, hc_val]
    have hle1 : padicValRat 2 (-c) ≤ padicValRat 2 (f.coeff 0 + -c) := by
      rw [add_comm]
      exact padicValRat.le_padicValRat_add_of_le
        (by rwa [add_comm, ← sub_eq_add_neg, ← hg0_coeff]) (by omega)
    have hle2 : padicValRat 2 (f.coeff 0 + -c) ≤ padicValRat 2 (-c) := by
      by_cases hf0 : f.coeff 0 = 0
      · simp [hf0]
      · by_contra hgt
        push Not at hgt
        have hsub : -c = (f.coeff 0 + -c) + -(f.coeff 0) := by ring
        have hneg_c_ne : (f.coeff 0 + -c) + -(f.coeff 0) ≠ 0 := by
          rw [← hsub]; exact neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))
        have hle_min := padicValRat.min_le_padicValRat_add (p := 2) hneg_c_ne
        rw [padicValRat.neg, ← hsub] at hle_min
        exact not_le_of_gt (lt_min hgt (by omega)) hle_min
    exact le_antisymm (hle2.trans (le_of_eq hneg_c_val)) ((le_of_eq hneg_c_val.symm).trans hle1)
  have hC_deg : (C c).natDegree < f.natDegree := by simpa using hd
  have hg_deg : g.natDegree = f.natDegree := natDegree_sub_eq_left_of_natDegree_lt hC_deg
  have hg_lead : g.leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff, leadingCoeff, hg_deg, coeff_sub,
      coeff_eq_zero_of_natDegree_lt hC_deg, sub_zero]
  have hinj : Function.Injective (algebraMap ℚ ℚ_[2]) := RingHom.injective _
  have hG_deg : G.natDegree = f.natDegree := by rw [natDegree_map_eq_of_injective hinj, hg_deg]
  have hG0_ne : G.coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero_iff _ hinj).mpr hg0_ne
  have hG_lead : G.leadingCoeff = (f.leadingCoeff : ℚ_[2]) := by
    rw [leadingCoeff_map_of_injective hinj, hg_lead]; rfl
  have hG0_val : realAddVal ℤ_[2] ℚ_[2] (G.coeff 0) = (((-(2 * (l : ℤ)) : ℤ) : ℝ) : WithTop ℝ) := by
    rw [coeff_map]; change realAddVal ℤ_[2] ℚ_[2] (g.coeff 0 : ℚ_[2]) = _
    rw [realAddVal_ratCast_two hg0_ne, hg0_val]
  have hG_lead_val : realAddVal ℤ_[2] ℚ_[2] G.leadingCoeff =
      (((padicValRat 2 f.leadingCoeff : ℤ) : ℝ) : WithTop ℝ) := by
    rw [hG_lead, realAddVal_ratCast_two (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd))]
  have hmain := isPureNewton_of_endpoints (p := 2) (f := G) (by omega) hG0_ne
    (k := 2 * (l : ℤ) + padicValRat 2 f.leadingCoeff) ?_ ?_
  · have hslope_eq :
        (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℤ) : ℚ) / (G.natDegree : ℚ)) =
          (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ)) / (f.natDegree : ℚ)) := by
      rw [hG_deg]; push_cast; rfl
    rwa [hslope_eq] at hmain
  · rw [hG_lead_val, hG0_val, ← WithTop.coe_add, WithTop.coe_eq_coe]; push_cast; ring
  · intro n
    rw [hG0_val, WithTop.untop₀_coe, hG_deg]
    by_cases hn0 : n = 0
    · subst hn0; rw [hG0_val, WithTop.coe_le_coe]; simp
    · by_cases hnd : n = f.natDegree
      · subst hnd
        rw [show G.coeff f.natDegree = G.leadingCoeff by rw [leadingCoeff, hG_deg],
          hG_lead_val, WithTop.coe_le_coe]
        have hd_ne : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        push_cast; field_simp [hd_ne]; ring_nf; exact le_rfl
      · by_cases hgt : f.natDegree < n
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n), realAddVal_zero]
          exact le_top
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hn_lt : n < f.natDegree := by omega
          have hgn : g.coeff n = f.coeff n := by simp [g, coeff_C, hn0]
          by_cases hfn0 : f.coeff n = 0
          · rw [coeff_map, hgn, hfn0, map_zero, realAddVal_zero]; exact le_top
          · rw [coeff_map, hgn]
            change _ ≤ realAddVal ℤ_[2] ℚ_[2] (f.coeff n : ℚ_[2])
            rw [realAddVal_ratCast_two hfn0, WithTop.coe_le_coe]
            have hslope_le : newtonSlopeBound f n ≤ (l : ℚ) :=
              (newtonSlopeBound_le_algcBoundThree hn_pos hn_lt hfn0).trans (Int.cast_le.mpr hl3)
            have hden_pos : (0 : ℚ) < 2 * (f.natDegree : ℚ) - 2 * (n : ℚ) := by
              have : (n : ℚ) < (f.natDegree : ℚ) := Nat.cast_lt.mpr hn_lt; linarith
            have hmul_q := (div_le_iff₀ hden_pos).mp hslope_le
            have hd_pos_q : (0 : ℚ) < (f.natDegree : ℚ) := Nat.cast_pos.mpr hd
            have hineq_q : (-(2 * (l : ℤ)) : ℚ) +
                ((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ) / (f.natDegree : ℚ)) *
                  (n : ℚ) ≤ (padicValRat 2 (f.coeff n) : ℚ) := by
              rw [div_mul_eq_mul_div, ← mul_div_cancel_right₀ (-(2 * (l : ℤ)) : ℚ) hd_pos_q.ne',
                ← add_div, div_le_iff₀ hd_pos_q]
              push_cast at hmul_q ⊢; linarith
            exact_mod_cast hineq_q

end AlgorithmC

/-! ### 3. Necessity of Odd Leading Valuation (`Proposition \ref{dos}`) -/

section PropositionDos

/-- The polynomial family `f(x) = g(x)^2 + 8a - 1` of `Proposition \ref{dos}`. -/
noncomputable def dosPoly (a : ℕ) (g : ℤ[X]) : ℚ[X] :=
  (g.map (algebraMap ℤ ℚ)) ^ 2 + C (8 * (a : ℚ) - 1)

/-- Definitional unfolding of `dosPoly`. -/
theorem dosPoly_def (a : ℕ) (g : ℤ[X]) :
    dosPoly a g = (g.map (algebraMap ℤ ℚ)) ^ 2 + C (8 * (a : ℚ) - 1) := rfl

private lemma dosPoly_natDegree_and_leadingCoeff {a k : ℕ} {g : ℤ[X]}
    (hg : g.natDegree = 2 * k + 1) :
    (dosPoly a g).natDegree = 2 * (2 * k + 1) ∧
      (dosPoly a g).leadingCoeff = (g.leadingCoeff : ℚ) ^ 2 := by
  let gQ : ℚ[X] := g.map (algebraMap ℤ ℚ)
  have hg_ne : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg; omega
  have hmap_deg : gQ.natDegree = g.natDegree := by
    refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
    dsimp only [gQ]
    rw [coeff_map]
    exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg_ne)
  have hgQ_deg : gQ.natDegree = 2 * k + 1 := hmap_deg.trans hg
  have hgQ_ne : gQ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hgQ_deg]; omega)
  have hsq_deg : (gQ ^ 2).natDegree = 2 * (2 * k + 1) := by
    rw [_root_.sq, natDegree_mul hgQ_ne hgQ_ne, hgQ_deg]; omega
  have hC_lt : (C (8 * (a : ℚ) - 1)).natDegree < (gQ ^ 2).natDegree := by
    rw [natDegree_C, hsq_deg]; omega
  have hdeg_add : (gQ ^ 2 + C (8 * (a : ℚ) - 1)).natDegree = 2 * (2 * k + 1) := by
    rw [natDegree_add_eq_left_of_natDegree_lt hC_lt, hsq_deg]
  have hgQ_lead : gQ.leadingCoeff = (g.leadingCoeff : ℚ) := by
    change gQ.coeff gQ.natDegree = (g.coeff g.natDegree : ℚ)
    rw [hmap_deg]; dsimp only [gQ]; rw [coeff_map]; rfl
  refine ⟨by rw [dosPoly_def]; exact hdeg_add, ?_⟩
  change (dosPoly a g).coeff (dosPoly a g).natDegree = (g.leadingCoeff : ℚ) ^ 2
  rw [dosPoly_def, hdeg_add, ← hsq_deg, coeff_add,
    coeff_eq_zero_of_natDegree_lt hC_lt, add_zero, ← leadingCoeff, leadingCoeff_pow, hgQ_lead]

/-- `Proposition \ref{dos}` (positivity on `ℝ`): for `0 < a`, `dosPoly a g` is strictly positive
everywhere on `ℝ`. -/
theorem dosPoly_pos_real {a : ℕ} (ha : 0 < a) (g : ℤ[X]) (t : ℝ) :
    0 < ((dosPoly a g).map (algebraMap ℚ ℝ)).eval t := by
  rw [dosPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    eval_add, eval_pow, eval_C]
  simp only [map_sub, map_mul, map_ofNat, map_natCast, map_one]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  linarith [sq_nonneg (((g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ)).eval t)]

/-- `Proposition \ref{dos}` (even leading valuation): for `deg g = 2k + 1`, the `2`-adic
valuation of the leading coefficient of `dosPoly a g` is even. -/
theorem dosPoly_even_padicValRat_leadingCoeff (a : ℕ) {k : ℕ} {g : ℤ[X]}
    (hg : g.natDegree = 2 * k + 1) :
    Even (padicValRat 2 (dosPoly a g).leadingCoeff) := by
  obtain ⟨_, hlc⟩ := dosPoly_natDegree_and_leadingCoeff (a := a) hg
  simp [hlc, padicValRat.pow]

/-- `Proposition \ref{dos}` (not a sum of 4 squares): for `0 < a` and `deg g = 2k + 1`,
`dosPoly a g` is not a sum of four squares in `ℚ[X]`. -/
theorem dosPoly_notMem_sumSqBounded_four {a : ℕ} (ha : 0 < a) {k : ℕ} {g : ℤ[X]}
    (hg : g.natDegree = 2 * k + 1) :
    dosPoly a g ∉ Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨α, hα⟩ := padicTwo_isSquare_of_eight_dvd_sub
    (⟨-(a : ℤ_[2]), by ring⟩ : (8 : ℤ_[2]) ∣ ((-8 * (a : ℤ_[2]) + 1) - 1))
  have hα_sq : α ^ 2 = -8 * (a : ℚ_[2]) + 1 := by rw [_root_.sq, ← hα]; push_cast; rfl
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hα_sq
    have hint : (((-8 * (a : ℤ) + 1 : ℤ)) : ℚ_[2]) = ((0 : ℤ) : ℚ_[2]) := by
      push_cast; exact hα_sq.symm
    have := Int.cast_injective hint; omega
  let G : ℚ_[2][X] := (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℚ_[2])
  let A : ℚ_[2][X] := G + C α
  let B : ℚ_[2][X] := G - C α
  have h8a_cast : algebraMap ℚ ℚ_[2] (8 * (a : ℚ) - 1) = 8 * (a : ℚ_[2]) - 1 := by simp
  have hfac : (dosPoly a g).map (algebraMap ℚ ℚ_[2]) = A * B := by
    rw [dosPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C, h8a_cast]
    have hc_eq : C (8 * (a : ℚ_[2]) - 1) = -C (α ^ 2) := by
      rw [hα_sq, ← C_neg]; congr 1; ring
    dsimp only [A, B]
    rw [hc_eq, map_pow]; ring
  have hcop : IsCoprime A B := by
    have h2α : (2 * α) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    refine ⟨C ((2 * α)⁻¹), -C ((2 * α)⁻¹), ?_⟩
    dsimp only [A, B]
    have hlin : C ((2 * α)⁻¹) * (G + C α) + -C ((2 * α)⁻¹) * (G - C α) =
        C ((2 * α)⁻¹) * C α * 2 := by ring
    rw [hlin, ← C_mul, ← C_ofNat, ← C_mul,
      show (2 * α)⁻¹ * α * 2 = (2 * α)⁻¹ * (2 * α) by ring, inv_mul_cancel₀ h2α, map_one]
  have hG_deg : G.natDegree = 2 * k + 1 := by
    dsimp only [G]
    rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℚ_[2]))]
    have hg_ne : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg; omega
    have hmap_deg : (g.map (algebraMap ℤ ℚ)).natDegree = g.natDegree := by
      refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
      rw [coeff_map]; exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg_ne)
    rw [hmap_deg, hg]
  have hA_deg : A.natDegree = 2 * k + 1 := by
    dsimp only [A]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hG_deg]; omega), hG_deg]
  have hf_ne : dosPoly a g ≠ 0 := by
    intro h0; have hp := dosPoly_pos_real ha g 0
    rw [h0, Polynomial.map_zero, eval_zero] at hp; exact lt_irrefl 0 hp
  exact notMem_sumSqBounded_four_of_coprime_odd_factors hf_ne hfac hcop ⟨k, hA_deg⟩

/-- `Proposition \ref{dos}` (failure of `2^{-2l}` subtraction): for `0 < a`, `deg g = 2k + 1`,
and every `l ≥ 2`, `dosPoly a g - C (1 / 2 ^ (2 * l))` is not a sum of four squares in `ℚ[X]`. -/
theorem dosPoly_sub_two_pow_notMem_sumSqBounded_four {a : ℕ} (ha : 0 < a) {k : ℕ} {g : ℤ[X]}
    (hg : g.natDegree = 2 * k + 1) {l : ℕ} (hl : 2 ≤ l) :
    dosPoly a g - C (1 / (2 : ℚ) ^ (2 * l)) ∉ Ring.sumSqBounded ℚ[X] 4 := by
  have h2l_pow : (2 : ℤ_[2]) ^ (2 * l) = 8 * (2 : ℤ_[2]) ^ (2 * l - 3) := by
    conv_lhs => rw [show 2 * l = 3 + (2 * l - 3) by omega, pow_add]
    norm_num
  let u_l : ℤ_[2] := 1 - (2 : ℤ_[2]) ^ (2 * l) * (8 * (a : ℤ_[2]) - 1)
  have hdvd8 : (8 : ℤ_[2]) ∣ u_l - 1 :=
    ⟨-(2 : ℤ_[2]) ^ (2 * l - 3) * (8 * (a : ℤ_[2]) - 1), by dsimp only [u_l]; rw [h2l_pow]; ring⟩
  obtain ⟨α, hα⟩ := padicTwo_isSquare_of_eight_dvd_sub hdvd8
  have hα_sq : α ^ 2 = 1 - (2 : ℚ_[2]) ^ (2 * l) * (8 * (a : ℚ_[2]) - 1) := by
    rw [_root_.sq, ← hα]; dsimp only [u_l]; push_cast; rfl
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hα_sq
    have hint : (((1 - (2 : ℤ) ^ (2 * l) * (8 * (a : ℤ) - 1) : ℤ)) : ℚ_[2]) =
        ((0 : ℤ) : ℚ_[2]) := by
      push_cast; exact hα_sq.symm
    have hint0 : (1 - (2 : ℤ) ^ (2 * l) * (8 * (a : ℤ) - 1) : ℤ) = 0 := Int.cast_injective hint
    have h4 : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ (2 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h4; nlinarith
  let G : ℚ_[2][X] := (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℚ_[2])
  let c2 : ℚ_[2] := (2 : ℚ_[2]) ^ l
  have hc2_ne : c2 ≠ 0 := pow_ne_zero l (by norm_num)
  let A : ℚ_[2][X] := C (c2⁻¹) * (C c2 * G + C α)
  let B : ℚ_[2][X] := C (c2⁻¹) * (C c2 * G - C α)
  have h8a_cast : algebraMap ℚ ℚ_[2] (8 * (a : ℚ) - 1) = 8 * (a : ℚ_[2]) - 1 := by simp
  have h2l_cast : algebraMap ℚ ℚ_[2] (1 / (2 : ℚ) ^ (2 * l)) = 1 / (2 : ℚ_[2]) ^ (2 * l) := by simp
  have hfac : (dosPoly a g - C (1 / (2 : ℚ) ^ (2 * l))).map (algebraMap ℚ ℚ_[2]) = A * B := by
    rw [dosPoly_def, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, h8a_cast, h2l_cast]
    have hconst : C (8 * (a : ℚ_[2]) - 1) - C (1 / (2 : ℚ_[2]) ^ (2 * l)) =
        -C ((c2⁻¹ * α) ^ 2) := by
      rw [← C_sub, ← C_neg]; congr 1
      have h2l_sq : (2 : ℚ_[2]) ^ (2 * l) = c2 ^ 2 := by
        dsimp only [c2]; rw [← pow_mul, mul_comm l 2]
      rw [h2l_sq, mul_pow, hα_sq, h2l_sq]
      field_simp [hc2_ne]; ring
    have hA_simp : A = G + C (c2⁻¹ * α) := by
      dsimp only [A]; rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc2_ne, map_one, one_mul,
        ← C_mul]
    have hB_simp : B = G - C (c2⁻¹ * α) := by
      dsimp only [B]; rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc2_ne, map_one, one_mul,
        ← C_mul]
    calc G ^ 2 + C (8 * (a : ℚ_[2]) - 1) - C (1 / (2 : ℚ_[2]) ^ (2 * l))
        = G ^ 2 + (C (8 * (a : ℚ_[2]) - 1) - C (1 / (2 : ℚ_[2]) ^ (2 * l))) := by ring
      _ = G ^ 2 - C ((c2⁻¹ * α) ^ 2) := by rw [hconst, sub_eq_add_neg]
      _ = A * B := by rw [hA_simp, hB_simp, map_pow]; ring
  have hcop : IsCoprime A B := by
    have h2α : (2 * α) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    refine ⟨C (c2 * (2 * α)⁻¹), -C (c2 * (2 * α)⁻¹), ?_⟩
    dsimp only [A, B]
    have hlin : C (c2 * (2 * α)⁻¹) * (C (c2⁻¹) * (C c2 * G + C α)) +
          -C (c2 * (2 * α)⁻¹) * (C (c2⁻¹) * (C c2 * G - C α)) =
        C (c2 * (2 * α)⁻¹) * C (c2⁻¹) * C α * 2 := by ring
    rw [hlin, ← C_mul, ← C_mul, ← C_ofNat, ← C_mul,
      show c2 * (2 * α)⁻¹ * c2⁻¹ * α * 2 = (c2 * c2⁻¹) * ((2 * α)⁻¹ * (2 * α)) by ring,
      mul_inv_cancel₀ hc2_ne, inv_mul_cancel₀ h2α, mul_one, map_one]
  have hG_deg : G.natDegree = 2 * k + 1 := by
    dsimp only [G]
    rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℚ_[2]))]
    have hg_ne : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg; omega
    have hmap_deg : (g.map (algebraMap ℤ ℚ)).natDegree = g.natDegree := by
      refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
      rw [coeff_map]; exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg_ne)
    rw [hmap_deg, hg]
  have hA_deg : A.natDegree = 2 * k + 1 := by
    dsimp only [A]; rw [natDegree_C_mul (inv_ne_zero hc2_ne),
      natDegree_add_eq_left_of_natDegree_lt
        (by rw [natDegree_C, natDegree_C_mul hc2_ne, hG_deg]; omega),
      natDegree_C_mul hc2_ne, hG_deg]
  have hf_ne : dosPoly a g - C (1 / (2 : ℚ) ^ (2 * l)) ≠ 0 := by
    intro h0
    have hmap0 : (dosPoly a g - C (1 / (2 : ℚ) ^ (2 * l))).map (algebraMap ℚ ℚ_[2]) = 0 := by
      rw [h0, Polynomial.map_zero]
    rw [hfac] at hmap0
    rcases mul_eq_zero.mp hmap0 with hA0 | hB0
    · have : A.natDegree = 0 := by rw [hA0, natDegree_zero]
      omega
    · have hB_deg : B.natDegree = 2 * k + 1 := by
        dsimp only [B]; rw [natDegree_C_mul (inv_ne_zero hc2_ne),
          natDegree_sub_eq_left_of_natDegree_lt
            (by rw [natDegree_C, natDegree_C_mul hc2_ne, hG_deg]; omega),
          natDegree_C_mul hc2_ne, hG_deg]
      have : B.natDegree = 0 := by rw [hB0, natDegree_zero]
      omega
  exact notMem_sumSqBounded_four_of_coprime_odd_factors hf_ne hfac hcop ⟨k, hA_deg⟩

/-- **Proposition `\ref{dos}`**: for `a > 0` and `g ∈ ℤ[X]` of odd degree `2k + 1`,
`f(x) = g(x)^2 + 8a - 1` is strictly positive on `ℝ` and not a sum of four squares in `ℚ[X]`,
has even `2`-adic leading valuation, and `f(x) - 2^{-2l}` fails to be a sum of four squares for
all `l ≥ 2`. -/
theorem proposition_dos {a : ℕ} (ha : 0 < a) {k : ℕ} {g : ℤ[X]} (hg : g.natDegree = 2 * k + 1) :
    (∀ t : ℝ, 0 < ((dosPoly a g).map (algebraMap ℚ ℝ)).eval t) ∧
      Even (padicValRat 2 (dosPoly a g).leadingCoeff) ∧
      dosPoly a g ∉ Ring.sumSqBounded ℚ[X] 4 ∧
      ∀ l : ℕ, 2 ≤ l → dosPoly a g - C (1 / (2 : ℚ) ^ (2 * l)) ∉ Ring.sumSqBounded ℚ[X] 4 :=
  ⟨dosPoly_pos_real ha g,
    dosPoly_even_padicValRat_leadingCoeff a hg,
    dosPoly_notMem_sumSqBounded_four ha hg,
    fun _ hl ↦ dosPoly_sub_two_pow_notMem_sumSqBounded_four ha hg hl⟩

end PropositionDos

/-! ### 4. Counterexample Family to `Algorithm \ref{alg9}` (`Theorem \ref{ct1}`) -/

section CounterexampleAlg9

/-- The counterexample polynomial family
`f_{k,N}(x) = (4 / N^2) x^{2(2k+1)} + (1 / N^2) x^{2k+1} + 4 / N^2` of `Theorem \ref{ct1}`. -/
noncomputable def fknPoly (k N : ℕ) : ℚ[X] :=
  C (4 / (N : ℚ) ^ 2) * X ^ (2 * (2 * k + 1)) +
    C (1 / (N : ℚ) ^ 2) * X ^ (2 * k + 1) +
    C (4 / (N : ℚ) ^ 2)

/-- Definitional unfolding of `fknPoly`. -/
theorem fknPoly_def (k N : ℕ) :
    fknPoly k N =
      C (4 / (N : ℚ) ^ 2) * X ^ (2 * (2 * k + 1)) +
        C (1 / (N : ℚ) ^ 2) * X ^ (2 * k + 1) +
        C (4 / (N : ℚ) ^ 2) := rfl

/-- Initial exponent `l = ⌈-1/2 * log₂ ε⌉` in `Algorithm \ref{alg9}`. -/
noncomputable def alg9Init (ε : ℝ) : ℕ :=
  Int.toNat ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉

/-- Definitional unfolding of `alg9Init`. -/
theorem alg9Init_def (ε : ℝ) :
    alg9Init ε = Int.toNat ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉ := rfl

/-- Loop termination predicate at step `l` of `Algorithm \ref{alg9}`:
either `f(x) - 2^{-2l}` or `f(x) - 2^{-2l} x^d` is irreducible in `ℚ_[2][X]`. -/
def alg9Step (f : ℚ[X]) (l : ℕ) : Prop :=
  Irreducible (f.map (algebraMap ℚ ℚ_[2]) - C (1 / (2 : ℚ_[2]) ^ (2 * l))) ∨
    Irreducible (f.map (algebraMap ℚ ℚ_[2]) - C (1 / (2 : ℚ_[2]) ^ (2 * l)) * X ^ f.natDegree)

/-- Definitional unfolding of `alg9Step`. -/
theorem alg9Step_def (f : ℚ[X]) (l : ℕ) :
    alg9Step f l ↔
      Irreducible (f.map (algebraMap ℚ ℚ_[2]) - C (1 / (2 : ℚ_[2]) ^ (2 * l))) ∨
        Irreducible (f.map (algebraMap ℚ ℚ_[2]) -
          C (1 / (2 : ℚ_[2]) ^ (2 * l)) * X ^ f.natDegree) := Iff.rfl

/-- Completing-the-square identity `f_{k,N}(x) = ((2/N) x^{2k+1} + 1/(4N))^2 + 63/(16 N^2)`. -/
theorem fknPoly_eq_sq_add (k N : ℕ) :
    fknPoly k N =
      (C (2 / (N : ℚ)) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ)))) ^ 2 +
        C (63 / (16 * (N : ℚ) ^ 2)) := by
  rw [fknPoly_def]
  have hpow : (X ^ (2 * k + 1) : ℚ[X]) ^ 2 = X ^ (2 * (2 * k + 1)) := by
    rw [← pow_mul, mul_comm (2 * k + 1) 2]
  have hc1 : C (4 / (N : ℚ) ^ 2) = C (2 / (N : ℚ)) ^ 2 := by rw [← map_pow]; congr 1; ring
  have hc2 : C (1 / (N : ℚ) ^ 2) = 2 * C (2 / (N : ℚ)) * C (1 / (4 * (N : ℚ))) := by
    rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul, ← C_mul]; congr 1; ring
  have hc3 : C (4 / (N : ℚ) ^ 2) = C (1 / (4 * (N : ℚ))) ^ 2 + C (63 / (16 * (N : ℚ) ^ 2)) := by
    rw [← map_pow, ← C_add]; congr 1; ring
  calc C (4 / (N : ℚ) ^ 2) * X ^ (2 * (2 * k + 1)) +
        C (1 / (N : ℚ) ^ 2) * X ^ (2 * k + 1) + C (4 / (N : ℚ) ^ 2)
      = C (2 / (N : ℚ)) ^ 2 * (X ^ (2 * k + 1)) ^ 2 +
          (2 * C (2 / (N : ℚ)) * C (1 / (4 * (N : ℚ)))) * X ^ (2 * k + 1) +
          (C (1 / (4 * (N : ℚ))) ^ 2 + C (63 / (16 * (N : ℚ) ^ 2))) := by
        rw [← hpow, hc2]
        have hterm1 : C (4 / (N : ℚ) ^ 2) * (X ^ (2 * k + 1)) ^ 2 =
            C (2 / (N : ℚ)) ^ 2 * (X ^ (2 * k + 1)) ^ 2 := by rw [hc1]
        rw [hterm1, hc3]
    _ = (C (2 / (N : ℚ)) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ)))) ^ 2 +
          C (63 / (16 * (N : ℚ) ^ 2)) := by ring

/-- `fknPoly k N` is strictly positive on `ℝ` for every `N > 0`. -/
theorem fknPoly_pos_real {k N : ℕ} (hN : 0 < N) (t : ℝ) :
    0 < ((fknPoly k N).map (algebraMap ℚ ℝ)).eval t := by
  rw [fknPoly_eq_sq_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, eval_add, eval_pow, eval_add, eval_mul,
    eval_C, eval_pow, eval_X, eval_C, eval_C]
  have h1 : algebraMap ℚ ℝ (2 / (N : ℚ)) = 2 / (N : ℝ) := by simp
  have h2 : algebraMap ℚ ℝ (1 / (4 * (N : ℚ))) = 1 / (4 * (N : ℝ)) := by simp
  have h3 : algebraMap ℚ ℝ (63 / (16 * (N : ℚ) ^ 2)) = 63 / (16 * (N : ℝ) ^ 2) := by simp
  rw [h1, h2, h3]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrem : (0 : ℝ) < 63 / (16 * (N : ℝ) ^ 2) := by positivity
  linarith [sq_nonneg (2 / (N : ℝ) * t ^ (2 * k + 1) + 1 / (4 * (N : ℝ)))]

private lemma fknPoly_natDegree {k N : ℕ} (hN : 0 < N) :
    (fknPoly k N).natDegree = 2 * (2 * k + 1) := by
  have hc_ne : (4 / (N : ℚ) ^ 2) ≠ 0 := by positivity
  let p₁ : ℚ[X] := C (4 / (N : ℚ) ^ 2) * X ^ (2 * (2 * k + 1))
  let p₂ : ℚ[X] := C (1 / (N : ℚ) ^ 2) * X ^ (2 * k + 1)
  have hp₁_deg : p₁.natDegree = 2 * (2 * k + 1) := by
    dsimp only [p₁]; rw [natDegree_C_mul hc_ne, natDegree_X_pow]
  have hp₂_lt : p₂.natDegree < p₁.natDegree := by
    rw [hp₁_deg]; dsimp only [p₂]
    exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le _).trans_lt (by omega))
  have hp₁₂_deg : (p₁ + p₂).natDegree = 2 * (2 * k + 1) := by
    rw [natDegree_add_eq_left_of_natDegree_lt hp₂_lt, hp₁_deg]
  have hC_lt : (C (4 / (N : ℚ) ^ 2)).natDegree < (p₁ + p₂).natDegree := by
    rw [natDegree_C, hp₁₂_deg]; omega
  rw [fknPoly_def]
  change (p₁ + p₂ + C (4 / (N : ℚ) ^ 2)).natDegree = 2 * (2 * k + 1)
  rw [natDegree_add_eq_left_of_natDegree_lt hC_lt, hp₁₂_deg]

private lemma exists_padicTwo_sqrt_neg_63_div_16_N_sq {N : ℕ} (hN_odd : Odd N) :
    ∃ α : ℚ_[2], α ^ 2 = -(63 / (16 * (N : ℚ_[2]) ^ 2)) ∧ α ≠ 0 := by
  have hdvd8 : (8 : ℤ_[2]) ∣ (-63 * (N : ℤ_[2]) ^ 2 - 1) := by
    obtain ⟨m, hm⟩ := eight_dvd_odd_sq_sub_one N hN_odd
    have hm' : (N : ℤ_[2]) ^ 2 = 1 + 8 * (m : ℤ_[2]) := by
      have : (N : ℤ) ^ 2 = 1 + 8 * m := by linarith
      exact_mod_cast this
    refine ⟨-8 - 63 * (m : ℤ_[2]), ?_⟩; rw [hm']; ring
  obtain ⟨β, hβ⟩ := padicTwo_isSquare_of_eight_dvd_sub hdvd8
  have hβ_sq : β ^ 2 = -63 * (N : ℚ_[2]) ^ 2 := by rw [_root_.sq, ← hβ]; push_cast; rfl
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have hden_ne : (4 * (N : ℚ_[2]) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hN_ne)
  refine ⟨β / (4 * (N : ℚ_[2]) ^ 2), ?_, ?_⟩
  · rw [div_pow, hβ_sq]; field_simp [hN_ne]; norm_num
  · intro h0
    have hβ0 : β = 0 := by
      have hmul := congrArg (· * (4 * (N : ℚ_[2]) ^ 2)) h0
      rwa [div_mul_cancel₀ _ hden_ne, zero_mul] at hmul
    rw [hβ0, zero_pow (by decide : 2 ≠ 0)] at hβ_sq
    have h63 : (63 : ℚ_[2]) * (N : ℚ_[2]) ^ 2 = 0 := by linear_combination hβ_sq
    rcases mul_eq_zero.mp h63 with h63_0 | hN2_0
    · norm_num at h63_0
    · exact hN_ne (eq_zero_of_pow_eq_zero hN2_0)

private lemma fknPoly_factor_padicTwo {k N : ℕ} (hN_odd : Odd N) :
    ∃ (α : ℚ_[2]) (P₁ P₂ : ℚ_[2][X]),
      P₁ = C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α) ∧
      P₂ = C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α) ∧
      α ^ 2 = -(63 / (16 * (N : ℚ_[2]) ^ 2)) ∧
      (fknPoly k N).map (algebraMap ℚ ℚ_[2]) = P₁ * P₂ ∧
      IsCoprime P₁ P₂ ∧
      P₁.natDegree = 2 * k + 1 := by
  obtain ⟨α, hα_sq, hα_ne⟩ := exists_padicTwo_sqrt_neg_63_div_16_N_sq hN_odd
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have h2N_ne : (2 / (N : ℚ_[2])) ≠ 0 := div_ne_zero (by norm_num) hN_ne
  let P₁ : ℚ_[2][X] := C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)
  let P₂ : ℚ_[2][X] := C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)
  have h1 : algebraMap ℚ ℚ_[2] (2 / (N : ℚ)) = 2 / (N : ℚ_[2]) := by simp
  have h2 : algebraMap ℚ ℚ_[2] (1 / (4 * (N : ℚ))) = 1 / (4 * (N : ℚ_[2])) := by simp
  have h3 : algebraMap ℚ ℚ_[2] (63 / (16 * (N : ℚ) ^ 2)) = 63 / (16 * (N : ℚ_[2]) ^ 2) := by simp
  refine ⟨α, P₁, P₂, rfl, rfl, hα_sq, ?_, ?_, ?_⟩
  · rw [fknPoly_eq_sq_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X, h1, h2, h3]
    dsimp only [P₁, P₂]
    calc (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])))) ^ 2 +
          C (63 / (16 * (N : ℚ_[2]) ^ 2))
        = (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])))) ^ 2 -
            C (α ^ 2) := by rw [hα_sq, map_neg C, sub_neg_eq_add]
      _ = (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)) := by
          rw [map_pow, C_add, C_sub]; ring
  · have h2α : (2 * α) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    refine ⟨C ((2 * α)⁻¹), -C ((2 * α)⁻¹), ?_⟩
    dsimp only [P₁, P₂]
    have hlin : C ((2 * α)⁻¹) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)) +
          -C ((2 * α)⁻¹) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)) =
        C ((2 * α)⁻¹) * C α * 2 := by rw [C_add, C_sub]; ring
    rw [hlin, ← C_mul, ← C_ofNat, ← C_mul,
      show (2 * α)⁻¹ * α * 2 = (2 * α)⁻¹ * (2 * α) by ring, inv_mul_cancel₀ h2α, map_one]
  · dsimp only [P₁]
    rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul h2N_ne, natDegree_X_pow]; omega),
      natDegree_C_mul h2N_ne, natDegree_X_pow]

/-- `fknPoly k N` is square-free for every odd `N`. -/
theorem fknPoly_squarefree {k N : ℕ} (hN_odd : Odd N) : Squarefree (fknPoly k N) := by
  obtain ⟨α, P₁, P₂, hP₁, hP₂, hα_sq, hfac, hcop, _⟩ := fknPoly_factor_padicTwo (k := k) hN_odd
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have hbin_sep : ∀ b : ℚ_[2], b ≠ 0 →
      (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C b).Separable := by
    intro b hb
    let Q : ℚ_[2][X] := C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C b
    have hQ_deriv : Q.derivative =
        C ((2 / (N : ℚ_[2])) * ((2 * k + 1 : ℕ) : ℚ_[2])) * X ^ (2 * k) := by
      dsimp only [Q]
      rw [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C, add_zero,
        Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
    have hm_ne : ((2 * k + 1 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmb_ne : ((2 * k + 1 : ℕ) : ℚ_[2]) * b ≠ 0 := mul_ne_zero hm_ne hb
    refine ⟨C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ * C ((2 * k + 1 : ℕ) : ℚ_[2]),
      -(C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ * X), ?_⟩
    rw [hQ_deriv]
    have hpow_succ : (X : ℚ_[2][X]) * X ^ (2 * k) = X ^ (2 * k + 1) := by rw [pow_succ']
    calc C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ * C ((2 * k + 1 : ℕ) : ℚ_[2]) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C b) +
          -(C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ * X) *
            (C ((2 / (N : ℚ_[2])) * ((2 * k + 1 : ℕ) : ℚ_[2])) * X ^ (2 * k))
        = C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ *
            (C (((2 * k + 1 : ℕ) : ℚ_[2]) * (2 / (N : ℚ_[2]))) * X ^ (2 * k + 1) +
              C (((2 * k + 1 : ℕ) : ℚ_[2]) * b) -
              C (((2 * k + 1 : ℕ) : ℚ_[2]) * (2 / (N : ℚ_[2]))) * (X * X ^ (2 * k))) := by
          have hC_mul : ∀ x y : ℚ_[2], C (x * y) = C x * C y := fun x y ↦ map_mul C x y
          simp only [hC_mul]; ring
      _ = C (((2 * k + 1 : ℕ) : ℚ_[2]) * b)⁻¹ * C (((2 * k + 1 : ℕ) : ℚ_[2]) * b) := by
          rw [hpow_succ]; ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hmb_ne, map_one]
  have h16_ne : (16 * (N : ℚ_[2]) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hN_ne)
  have hsq_ne : α ^ 2 ≠ 1 / (16 * (N : ℚ_[2]) ^ 2) := by
    intro hsq1
    rw [hα_sq] at hsq1
    have h64 : (64 : ℚ_[2]) / (16 * (N : ℚ_[2]) ^ 2) = 0 := by linear_combination -hsq1
    have hmul := congrArg (· * (16 * (N : ℚ_[2]) ^ 2)) h64
    rw [div_mul_cancel₀ _ h16_ne, zero_mul] at hmul
    norm_num at hmul
  have hb1 : 1 / (4 * (N : ℚ_[2])) + α ≠ 0 := fun h0 ↦
    hsq_ne (by rw [eq_neg_of_add_eq_zero_right h0]; ring)
  have hb2 : 1 / (4 * (N : ℚ_[2])) - α ≠ 0 := fun h0 ↦
    hsq_ne (by rw [← sub_eq_zero.mp h0]; ring)
  have hmap_sqf : Squarefree ((fknPoly k N).map (algebraMap ℚ ℚ_[2])) := by
    rw [hfac, hP₁, hP₂]
    exact ((hbin_sep _ hb1).mul (hbin_sep _ hb2) (hP₁ ▸ hP₂ ▸ hcop)).squarefree
  intro d hdvd
  have hd_map : d.map (algebraMap ℚ ℚ_[2]) * d.map (algebraMap ℚ ℚ_[2]) ∣
      (fknPoly k N).map (algebraMap ℚ ℚ_[2]) := by
    rw [← Polynomial.map_mul]; exact map_dvd (algebraMap ℚ ℚ_[2]) hdvd
  have hu_map : IsUnit (d.map (algebraMap ℚ ℚ_[2])) := hmap_sqf _ hd_map
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hu_map
  have hd_deg : d.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℚ_[2]))]
    exact natDegree_eq_zero_of_isUnit hu_map
  rw [eq_C_of_natDegree_eq_zero hd_deg] at hd_ne ⊢
  exact isUnit_C.mpr (Ne.isUnit (by simpa using hd_ne))

/-- `fknPoly k N` is not a sum of four squares in `ℚ[X]` for any odd `N`. -/
theorem fknPoly_notMem_sumSqBounded_four {k N : ℕ} (hN_odd : Odd N) :
    fknPoly k N ∉ Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨_, P₁, P₂, _, _, _, hfac, hcop, hP₁_deg⟩ := fknPoly_factor_padicTwo (k := k) hN_odd
  exact notMem_sumSqBounded_four_of_coprime_odd_factors
    (fknPoly_squarefree hN_odd).ne_zero hfac hcop ⟨k, hP₁_deg⟩

/-- `fknPoly k N` is self-reciprocal (`(fknPoly k N).reverse = fknPoly k N`). -/
theorem fknPoly_reverse_eq (k N : ℕ) : (fknPoly k N).reverse = fknPoly k N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [fknPoly_def]
  · have hdeg : (fknPoly k N).natDegree = 2 * (2 * k + 1) := fknPoly_natDegree hN
    ext i
    rw [reverse, coeff_reflect, hdeg]
    by_cases hi : i ≤ 2 * (2 * k + 1)
    · rw [revAt_le hi]
      simp only [fknPoly_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      split_ifs <;> (first | rfl | omega | ring)
    · have hgt : 2 * (2 * k + 1) < revAt (2 * (2 * k + 1)) i := by
        change 2 * (2 * k + 1) < if i ≤ 2 * (2 * k + 1) then 2 * (2 * k + 1) - i else i
        split_ifs; omega
      simp only [fknPoly_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      split_ifs <;> (first | rfl | omega)

/-- For `N` odd with `64 < N` and any `0 < ε` strictly below `f_{k,N}` on `ℝ`, `alg9Init ε ≥ 6`. -/
theorem six_le_alg9Init_of_lt_fknPoly {k N : ℕ} (_hN_odd : Odd N) (hN_gt : 64 < N)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ∀ t : ℝ, ε < ((fknPoly k N).map (algebraMap ℚ ℝ)).eval t) :
    6 ≤ alg9Init ε := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * k + 1)) (Set.Icc (-1) 0) :=
    (continuous_pow (2 * k + 1)).continuousOn
  have hleft : (-1 : ℝ) ^ (2 * k + 1) ≤ -(1 / 8 : ℝ) := by
    rw [(by exact ⟨k, rfl⟩ : Odd (2 * k + 1)).neg_one_pow]; norm_num
  have hright : -(1 / 8 : ℝ) ≤ (0 : ℝ) ^ (2 * k + 1) := by rw [zero_pow (by omega)]; norm_num
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont ⟨hleft, hright⟩
  dsimp only at ht₀
  have heval_t₀ :
      ((fknPoly k N).map (algebraMap ℚ ℝ)).eval t₀ = 63 / (16 * (N : ℝ) ^ 2) := by
    rw [fknPoly_eq_sq_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X, eval_add, eval_pow, eval_add, eval_mul,
      eval_C, eval_pow, eval_X, eval_C, eval_C, ht₀]
    have h1 : algebraMap ℚ ℝ (2 / (N : ℚ)) = 2 / (N : ℝ) := by simp
    have h2 : algebraMap ℚ ℝ (1 / (4 * (N : ℚ))) = 1 / (4 * (N : ℝ)) := by simp
    have h3 : algebraMap ℚ ℝ (63 / (16 * (N : ℚ) ^ 2)) = 63 / (16 * (N : ℝ) ^ 2) := by simp
    rw [h1, h2, h3]; ring
  have hN_ge : (65 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 65 ≤ N by omega)
  have hmin_lt : 63 / (16 * (N : ℝ) ^ 2) < (2 : ℝ) ^ (-10 : ℝ) := by
    have hpow2 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by
      rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]; norm_num
    rw [hpow2, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε_lt_pow : ε < (2 : ℝ) ^ (-10 : ℝ) := (hε_lt t₀).trans (heval_t₀ ▸ hmin_lt)
  have hlog_lt : Real.logb 2 ε < -10 := by
    have h1 := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hε (by positivity)).mpr hε_lt_pow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have h5_lt : (5 : ℝ) < -(1 / 2 : ℝ) * Real.logb 2 ε := by linarith
  have h6_le : (6 : ℤ) ≤ ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉ := by
    by_contra hlt; push Not at hlt
    have hle5 : ⌈-(1 / 2 : ℝ) * Real.logb 2 ε⌉ ≤ 5 := by omega
    linarith [(Int.ceil_le.mp hle5).trans (by norm_num : (5 : ℝ) ≤ 5)]
  rw [alg9Init_def]
  exact Int.ofNat_le.mp (h6_le.trans (Int.self_le_toNat _))

private lemma exists_padicTwo_sqrt_sub_63_div_16_N_sq {N : ℕ} (hN_odd : Odd N)
    {l : ℕ} (hl : 6 ≤ l) :
    ∃ α : ℚ_[2],
      α ^ 2 = 1 / (2 : ℚ_[2]) ^ (2 * l) - 63 / (16 * (N : ℚ_[2]) ^ 2) ∧
        α ≠ 0 ∧ α ^ 2 ≠ 1 / (16 * (N : ℚ_[2]) ^ 2) := by
  have h2_pow : (2 : ℤ_[2]) ^ (2 * (l - 2)) = 8 * (2 : ℤ_[2]) ^ (2 * (l - 2) - 3) := by
    conv_lhs => rw [show 2 * (l - 2) = 3 + (2 * (l - 2) - 3) by omega, pow_add]
    norm_num
  let M_l : ℤ_[2] := (N : ℤ_[2]) ^ 2 - (2 : ℤ_[2]) ^ (2 * (l - 2)) * 63
  have hdvd8 : (8 : ℤ_[2]) ∣ M_l - 1 := by
    obtain ⟨m, hm⟩ := eight_dvd_odd_sq_sub_one N hN_odd
    have hm' : (N : ℤ_[2]) ^ 2 - 1 = 8 * (m : ℤ_[2]) := by exact_mod_cast hm
    refine ⟨(m : ℤ_[2]) - (2 : ℤ_[2]) ^ (2 * (l - 2) - 3) * 63, ?_⟩
    dsimp only [M_l]
    have hlin : (N : ℤ_[2]) ^ 2 - (2 : ℤ_[2]) ^ (2 * (l - 2)) * 63 - 1 =
        ((N : ℤ_[2]) ^ 2 - 1) - (2 : ℤ_[2]) ^ (2 * (l - 2)) * 63 := by ring
    rw [hlin, hm', h2_pow]; ring
  obtain ⟨β, hβ⟩ := padicTwo_isSquare_of_eight_dvd_sub hdvd8
  have hβ_sq : β ^ 2 = (N : ℚ_[2]) ^ 2 - (2 : ℚ_[2]) ^ (2 * (l - 2)) * 63 := by
    rw [_root_.sq, ← hβ]; dsimp only [M_l]; push_cast; rfl
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have h2l_eq : (2 : ℚ_[2]) ^ (2 * l) = 16 * (2 : ℚ_[2]) ^ (2 * (l - 2)) := by
    conv_lhs => rw [show 2 * l = 4 + 2 * (l - 2) by omega, pow_add]
    norm_num
  obtain ⟨m, hm⟩ := hN_odd
  have hN_int : (N : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have hodd_sq : (2 * (m : ℤ) + 1) ^ 2 = 2 * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ)) + 1 := by ring
  let α : ℚ_[2] := β / ((N : ℚ_[2]) * (2 : ℚ_[2]) ^ l)
  have hα_sq : α ^ 2 = 1 / (2 : ℚ_[2]) ^ (2 * l) - 63 / (16 * (N : ℚ_[2]) ^ 2) := by
    dsimp only [α]
    rw [div_pow, hβ_sq, mul_pow, ← pow_mul, mul_comm l 2, h2l_eq]
    field_simp [hN_ne, (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hα_sq
    have hdiff : ((N : ℚ_[2]) ^ 2 - (2 : ℚ_[2]) ^ (2 * (l - 2)) * 63) = 0 := by
      have h1 : 1 / (2 : ℚ_[2]) ^ (2 * l) - 63 / (16 * (N : ℚ_[2]) ^ 2) = 0 := hα_sq.symm
      rw [h2l_eq] at h1
      have hmul := congrArg (· * (16 * (N : ℚ_[2]) ^ 2 * (2 : ℚ_[2]) ^ (2 * (l - 2)))) h1
      have h2ne : (2 : ℚ_[2]) ^ (2 * (l - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hN_ne, h2ne] at hmul; linear_combination hmul
    have hint : (((N : ℤ) ^ 2 - (2 : ℤ) ^ (2 * (l - 2)) * 63 : ℤ) : ℚ_[2]) = ((0 : ℤ) : ℚ_[2]) := by
      push_cast; exact hdiff
    have hint0 : (N : ℤ) ^ 2 - (2 : ℤ) ^ (2 * (l - 2)) * 63 = 0 := Int.cast_injective hint
    have h2_int : (2 : ℤ) ^ (2 * (l - 2)) = 2 * (2 : ℤ) ^ (2 * (l - 2) - 1) := by
      conv_lhs => rw [show 2 * (l - 2) = 1 + (2 * (l - 2) - 1) by omega, pow_add, pow_one]
    rw [hN_int, h2_int, hodd_sq] at hint0; omega
  have hα_ne_quarter : α ^ 2 ≠ 1 / (16 * (N : ℚ_[2]) ^ 2) := by
    intro hq; rw [hα_sq] at hq
    have h4 : 1 / (2 : ℚ_[2]) ^ (2 * l) = 4 / (N : ℚ_[2]) ^ 2 := by linear_combination hq
    have hmul : (N : ℚ_[2]) ^ 2 = (2 : ℚ_[2]) ^ (2 * l + 2) := by
      have hmul' := congrArg (· * ((2 : ℚ_[2]) ^ (2 * l) * (N : ℚ_[2]) ^ 2)) h4
      have h2ne : (2 : ℚ_[2]) ^ (2 * l) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hN_ne, h2ne] at hmul'
      calc (N : ℚ_[2]) ^ 2 = (2 : ℚ_[2]) ^ (2 * l) * 4 := hmul'
        _ = (2 : ℚ_[2]) ^ (2 * l + 2) := by rw [pow_add]; norm_num
    have hint : ((N : ℤ) ^ 2 : ℚ_[2]) = (((2 : ℤ) ^ (2 * l + 2) : ℤ) : ℚ_[2]) := by
      push_cast; exact hmul
    have hint0 : (N : ℤ) ^ 2 = (2 : ℤ) ^ (2 * l + 2) := Int.cast_injective hint
    have h2_even : (2 : ℤ) ^ (2 * l + 2) = 2 * (2 : ℤ) ^ (2 * l + 1) := by
      conv_lhs => rw [show 2 * l + 2 = (2 * l + 1) + 1 by omega, pow_succ']
    rw [hN_int, hodd_sq, h2_even] at hint0; omega
  exact ⟨α, hα_sq, hα_ne, hα_ne_quarter⟩

private lemma fknPoly_sub_const_factor_padicTwo {k N : ℕ} (hN_odd : Odd N) {l : ℕ} (hl : 6 ≤ l) :
    ∃ A B : ℚ_[2][X],
      ((fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l))).map (algebraMap ℚ ℚ_[2])) = A * B ∧
        IsCoprime A B ∧ A.natDegree = 2 * k + 1 ∧ B.natDegree = 2 * k + 1 := by
  obtain ⟨α, hα_sq, hα_ne, _⟩ := exists_padicTwo_sqrt_sub_63_div_16_N_sq hN_odd hl
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have h2N_ne : (2 / (N : ℚ_[2])) ≠ 0 := div_ne_zero (by norm_num) hN_ne
  let A : ℚ_[2][X] := C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)
  let B : ℚ_[2][X] := C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)
  have h1 : algebraMap ℚ ℚ_[2] (2 / (N : ℚ)) = 2 / (N : ℚ_[2]) := by simp
  have h2 : algebraMap ℚ ℚ_[2] (1 / (4 * (N : ℚ))) = 1 / (4 * (N : ℚ_[2])) := by simp
  have h3 : algebraMap ℚ ℚ_[2] (63 / (16 * (N : ℚ) ^ 2)) = 63 / (16 * (N : ℚ_[2]) ^ 2) := by simp
  have h4 : algebraMap ℚ ℚ_[2] (1 / (2 : ℚ) ^ (2 * l)) = 1 / (2 : ℚ_[2]) ^ (2 * l) := by simp
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.map_sub, fknPoly_eq_sq_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, h1, h2, h3, h4]
    dsimp only [A, B]
    calc (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])))) ^ 2 +
          C (63 / (16 * (N : ℚ_[2]) ^ 2)) - C (1 / (2 : ℚ_[2]) ^ (2 * l))
        = (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])))) ^ 2 -
            C (α ^ 2) := by rw [hα_sq, C_sub]; ring
      _ = (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)) := by
          rw [map_pow, C_add, C_sub]; ring
  · have h2α : (2 * α) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    refine ⟨C ((2 * α)⁻¹), -C ((2 * α)⁻¹), ?_⟩
    dsimp only [A, B]
    have hlin : C ((2 * α)⁻¹) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) + α)) +
          -C ((2 * α)⁻¹) *
            (C (2 / (N : ℚ_[2])) * X ^ (2 * k + 1) + C (1 / (4 * (N : ℚ_[2])) - α)) =
        C ((2 * α)⁻¹) * C α * 2 := by rw [C_add, C_sub]; ring
    rw [hlin, ← C_mul, ← C_ofNat, ← C_mul,
      show (2 * α)⁻¹ * α * 2 = (2 * α)⁻¹ * (2 * α) by ring, inv_mul_cancel₀ h2α, map_one]
  · dsimp only [A]; rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul h2N_ne, natDegree_X_pow]; omega),
      natDegree_C_mul h2N_ne, natDegree_X_pow]
  · dsimp only [B]; rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul h2N_ne, natDegree_X_pow]; omega),
      natDegree_C_mul h2N_ne, natDegree_X_pow]

private lemma fknPoly_sub_monomial_factor_padicTwo {k N : ℕ} (hN_odd : Odd N) {l : ℕ} (hl : 6 ≤ l) :
    ∃ A B : ℚ_[2][X],
      ((fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l)) * X ^ (fknPoly k N).natDegree).map
        (algebraMap ℚ ℚ_[2])) = A * B ∧
        IsCoprime A B ∧ A.natDegree = 2 * k + 1 ∧ B.natDegree = 2 * k + 1 := by
  obtain ⟨α, hα_sq, hα_ne, hα_ne_quarter⟩ := exists_padicTwo_sqrt_sub_63_div_16_N_sq hN_odd hl
  have hN_ne : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  let a₁ : ℚ_[2] := 1 / (4 * (N : ℚ_[2])) + α
  let a₂ : ℚ_[2] := 1 / (4 * (N : ℚ_[2])) - α
  have ha₁_ne : a₁ ≠ 0 := fun h0 ↦
    hα_ne_quarter (by rw [eq_neg_of_add_eq_zero_right h0]; ring)
  have ha₂_ne : a₂ ≠ 0 := fun h0 ↦
    hα_ne_quarter (by rw [← sub_eq_zero.mp h0]; ring)
  let A : ℚ_[2][X] := C a₁ * X ^ (2 * k + 1) + C (2 / (N : ℚ_[2]))
  let B : ℚ_[2][X] := C a₂ * X ^ (2 * k + 1) + C (2 / (N : ℚ_[2]))
  have hdeg : (fknPoly k N).natDegree = 2 * (2 * k + 1) := fknPoly_natDegree hN_odd.pos
  have hc4 : algebraMap ℚ ℚ_[2] (4 / (N : ℚ) ^ 2) = 4 / (N : ℚ_[2]) ^ 2 := by simp
  have hc1 : algebraMap ℚ ℚ_[2] (1 / (N : ℚ) ^ 2) = 1 / (N : ℚ_[2]) ^ 2 := by simp
  have hcl : algebraMap ℚ ℚ_[2] (1 / (2 : ℚ) ^ (2 * l)) = 1 / (2 : ℚ_[2]) ^ (2 * l) := by simp
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [hdeg, fknPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_pow, hc4, hc1, hcl]
    have hpow : (X ^ (2 * k + 1) : ℚ_[2][X]) ^ 2 = X ^ (2 * (2 * k + 1)) := by
      rw [← pow_mul, mul_comm (2 * k + 1) 2]
    have ha_prod : a₁ * a₂ = 4 / (N : ℚ_[2]) ^ 2 - 1 / (2 : ℚ_[2]) ^ (2 * l) := by
      dsimp only [a₁, a₂]
      calc (1 / (4 * (N : ℚ_[2])) + α) * (1 / (4 * (N : ℚ_[2])) - α)
          = 1 / (16 * (N : ℚ_[2]) ^ 2) - α ^ 2 := by ring
        _ = 4 / (N : ℚ_[2]) ^ 2 - 1 / (2 : ℚ_[2]) ^ (2 * l) := by rw [hα_sq]; ring
    have ha_sum : a₁ * (2 / (N : ℚ_[2])) + a₂ * (2 / (N : ℚ_[2])) = 1 / (N : ℚ_[2]) ^ 2 := by
      dsimp only [a₁, a₂]; ring
    dsimp only [A, B]
    calc C (4 / (N : ℚ_[2]) ^ 2) * X ^ (2 * (2 * k + 1)) +
          C (1 / (N : ℚ_[2]) ^ 2) * X ^ (2 * k + 1) + C (4 / (N : ℚ_[2]) ^ 2) -
          C (1 / (2 : ℚ_[2]) ^ (2 * l)) * X ^ (2 * (2 * k + 1))
        = C (a₁ * a₂) * (X ^ (2 * k + 1)) ^ 2 +
            C (a₁ * (2 / (N : ℚ_[2])) + a₂ * (2 / (N : ℚ_[2]))) * X ^ (2 * k + 1) +
            C ((2 / (N : ℚ_[2])) * (2 / (N : ℚ_[2]))) := by
          rw [hpow, ha_prod, ha_sum, C_sub]; ring
      _ = (C a₁ * X ^ (2 * k + 1) + C (2 / (N : ℚ_[2]))) *
            (C a₂ * X ^ (2 * k + 1) + C (2 / (N : ℚ_[2]))) := by
          dsimp only [a₁, a₂]; simp only [C_add, C_sub, C_mul]; ring
  · have h2α : (2 * α) ≠ 0 := mul_ne_zero (by norm_num) hα_ne
    have hdiff : A - B = C (2 * α) * X ^ (2 * k + 1) := by
      dsimp only [A, B, a₁, a₂]; rw [C_add, C_sub, C_mul, C_ofNat]; ring
    have hcop_X : IsCoprime (X ^ (2 * k + 1)) (C (2 / (N : ℚ_[2]))) := by
      refine IsCoprime.pow_left ⟨0, C ((N : ℚ_[2]) / 2), ?_⟩
      rw [zero_mul, zero_add, ← C_mul, show (N : ℚ_[2]) / 2 * (2 / (N : ℚ_[2])) = 1 by
        field_simp [hN_ne], map_one]
    have hcop_diff : IsCoprime (A - B) B := by
      rw [hdiff]
      refine IsCoprime.mul_left
        ⟨C ((2 * α)⁻¹), 0, by rw [← C_mul, inv_mul_cancel₀ h2α, map_one, zero_mul, add_zero]⟩ ?_
      rw [show B = C (2 / (N : ℚ_[2])) + X ^ (2 * k + 1) * C a₂ by dsimp only [B]; ring]
      exact hcop_X.add_mul_left_right (C a₂)
    obtain ⟨U, V, hUV⟩ := hcop_diff
    exact ⟨U, V - U, by linear_combination hUV⟩
  · dsimp only [A]; rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul ha₁_ne, natDegree_X_pow]; omega),
      natDegree_C_mul ha₁_ne, natDegree_X_pow]
  · dsimp only [B]; rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul ha₂_ne, natDegree_X_pow]; omega),
      natDegree_C_mul ha₂_ne, natDegree_X_pow]

private lemma not_irreducible_of_odd_deg_factors {P : ℚ_[2][X]} {k : ℕ}
    (hex : ∃ A B : ℚ_[2][X], P = A * B ∧ IsCoprime A B ∧
      A.natDegree = 2 * k + 1 ∧ B.natDegree = 2 * k + 1) :
    ¬ Irreducible P := by
  obtain ⟨A, B, hfac, _, hA_deg, hB_deg⟩ := hex
  rw [hfac]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hAu | hBu
  · have := natDegree_eq_zero_of_isUnit hAu; omega
  · have := natDegree_eq_zero_of_isUnit hBu; omega

private lemma notMem_sumSqBounded_four_of_factor_pair {g : ℚ[X]} {k : ℕ}
    (hex : ∃ A B : ℚ_[2][X], g.map (algebraMap ℚ ℚ_[2]) = A * B ∧ IsCoprime A B ∧
      A.natDegree = 2 * k + 1 ∧ B.natDegree = 2 * k + 1) :
    g ∉ Ring.sumSqBounded ℚ[X] 4 := by
  obtain ⟨A, B, hfac, hcop, hA_deg, hB_deg⟩ := hex
  have hg_ne : g ≠ 0 := by
    intro h0
    have hmap0 : g.map (algebraMap ℚ ℚ_[2]) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hfac] at hmap0
    rcases mul_eq_zero.mp hmap0 with hA0 | hB0
    · rw [hA0, natDegree_zero] at hA_deg; omega
    · rw [hB0, natDegree_zero] at hB_deg; omega
  exact notMem_sumSqBounded_four_of_coprime_odd_factors hg_ne hfac hcop ⟨k, hA_deg⟩

/-- For `N` odd and `l ≥ 6`, `f_{k,N}(x) - 2^{-2l}` is reducible in `ℚ_[2][X]`. -/
theorem fknPoly_sub_const_not_irreducible_padicTwo {k N : ℕ} (hN_odd : Odd N)
    {l : ℕ} (hl : 6 ≤ l) :
    ¬ Irreducible ((fknPoly k N).map (algebraMap ℚ ℚ_[2]) - C (1 / (2 : ℚ_[2]) ^ (2 * l))) := by
  have hmap_eq : (fknPoly k N).map (algebraMap ℚ ℚ_[2]) - C (1 / (2 : ℚ_[2]) ^ (2 * l)) =
      ((fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l))).map (algebraMap ℚ ℚ_[2])) := by simp
  rw [hmap_eq]
  exact not_irreducible_of_odd_deg_factors (fknPoly_sub_const_factor_padicTwo hN_odd hl)

/-- For `N` odd and `l ≥ 6`, `f_{k,N}(x) - 2^{-2l} x^d` is reducible in `ℚ_[2][X]`. -/
theorem fknPoly_sub_monomial_not_irreducible_padicTwo {k N : ℕ} (hN_odd : Odd N)
    {l : ℕ} (hl : 6 ≤ l) :
    ¬ Irreducible ((fknPoly k N).map (algebraMap ℚ ℚ_[2]) -
      C (1 / (2 : ℚ_[2]) ^ (2 * l)) * X ^ (fknPoly k N).natDegree) := by
  have hmap_eq : (fknPoly k N).map (algebraMap ℚ ℚ_[2]) -
      C (1 / (2 : ℚ_[2]) ^ (2 * l)) * X ^ (fknPoly k N).natDegree =
      ((fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l)) * X ^ (fknPoly k N).natDegree).map
        (algebraMap ℚ ℚ_[2])) := by simp
  rw [hmap_eq]
  exact not_irreducible_of_odd_deg_factors (fknPoly_sub_monomial_factor_padicTwo hN_odd hl)

/-- For `N` odd and `l ≥ 6`, `f_{k,N}(x) - 2^{-2l}` is not a sum of four squares in `ℚ[X]`. -/
theorem fknPoly_sub_const_notMem_sumSqBounded_four {k N : ℕ} (hN_odd : Odd N)
    {l : ℕ} (hl : 6 ≤ l) :
    fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l)) ∉ Ring.sumSqBounded ℚ[X] 4 :=
  notMem_sumSqBounded_four_of_factor_pair (fknPoly_sub_const_factor_padicTwo hN_odd hl)

/-- For `N` odd and `l ≥ 6`, `f_{k,N}(x) - 2^{-2l} x^d` is not a sum of four squares in `ℚ[X]`. -/
theorem fknPoly_sub_monomial_notMem_sumSqBounded_four {k N : ℕ} (hN_odd : Odd N)
    {l : ℕ} (hl : 6 ≤ l) :
    fknPoly k N - C (1 / (2 : ℚ) ^ (2 * l)) * X ^ (fknPoly k N).natDegree ∉
      Ring.sumSqBounded ℚ[X] 4 :=
  notMem_sumSqBounded_four_of_factor_pair (fknPoly_sub_monomial_factor_padicTwo hN_odd hl)

/-- **Theorem `\ref{ct1}`**: for every `k : ℕ`, every odd `N > 64`, and any valid initial error
tolerance `0 < ε` strictly below `f_{k,N}` on `ℝ`, `Algorithm \ref{alg9}` never satisfies its
termination condition after any finite number `n : ℕ` of iterations. -/
theorem theorem_ct1 {k N : ℕ} (hN_odd : Odd N) (hN_gt : 64 < N)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ∀ t : ℝ, ε < ((fknPoly k N).map (algebraMap ℚ ℝ)).eval t) :
    ¬ ∃ n : ℕ, alg9Step (fknPoly k N) (alg9Init ε + n) := by
  rintro ⟨n, hn⟩
  have hl6 : 6 ≤ alg9Init ε + n :=
    (six_le_alg9Init_of_lt_fknPoly hN_odd hN_gt hε hε_lt).trans (Nat.le_add_right _ n)
  rcases hn with hconst | hmon
  · exact fknPoly_sub_const_not_irreducible_padicTwo hN_odd hl6 hconst
  · exact fknPoly_sub_monomial_not_irreducible_padicTwo hN_odd hl6 hmon

end CounterexampleAlg9

/-! ### 5. Degree-Multiple-of-$4$ Algorithm (`Algorithm \ref{algn}` & `Theorem \ref{uno}`) -/

section AlgorithmN

/-- Loop termination predicate at step `l` of `Algorithm \ref{algn}`:
`gcd(d, 2 * l + k_d) = 1` when `k_d` is odd, and `gcd(d, 2 * l + k_d) = 2` when `k_d` is even. -/
noncomputable def algnStep (f : ℚ[X]) (l : ℕ) : Prop :=
  if Odd (padicValRat 2 f.leadingCoeff) then
    Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 1
  else
    Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 2

/-- Definitional unfolding of `algnStep`. -/
theorem algnStep_def (f : ℚ[X]) (l : ℕ) :
    algnStep f l ↔
      if Odd (padicValRat 2 f.leadingCoeff) then
        Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 1
      else
        Nat.gcd f.natDegree (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 2 := Iff.rfl

noncomputable instance (f : ℚ[X]) (l : ℕ) : Decidable (algnStep f l) := by
  unfold algnStep; split_ifs <;> infer_instance

/-- Bounded iteration ceiling for `Algorithm \ref{algn}`: `f.natDegree` when `k_d` is odd, and
`2 * (f.natDegree / 4)` when `k_d` is even. -/
noncomputable def algnSearchBound (f : ℚ[X]) : ℕ :=
  if Odd (padicValRat 2 f.leadingCoeff) then f.natDegree else 2 * (f.natDegree / 4)

/-- Definitional unfolding of `algnSearchBound`. -/
theorem algnSearchBound_def (f : ℚ[X]) :
    algnSearchBound f =
      if Odd (padicValRat 2 f.leadingCoeff) then f.natDegree else 2 * (f.natDegree / 4) := rfl

/-- Number of while-loop iterations executed by `Algorithm \ref{algn}` starting from
`algcInit f ε`. -/
noncomputable def algnSearchSteps (f : ℚ[X]) (ε : ℝ) : ℕ :=
  ((List.range (algnSearchBound f)).find?
    (fun n ↦ decide (algnStep f (algcInit f ε + n)))).getD 0

/-- Definitional unfolding of `algnSearchSteps`. -/
theorem algnSearchSteps_def (f : ℚ[X]) (ε : ℝ) :
    algnSearchSteps f ε =
      ((List.range (algnSearchBound f)).find?
        (fun n ↦ decide (algnStep f (algcInit f ε + n)))).getD 0 := rfl

/-- Final exponent `l` chosen by `Algorithm \ref{algn}`. -/
noncomputable def algnExponent (f : ℚ[X]) (ε : ℝ) : ℕ :=
  algcInit f ε + algnSearchSteps f ε

/-- Definitional unfolding of `algnExponent`. -/
theorem algnExponent_def (f : ℚ[X]) (ε : ℝ) :
    algnExponent f ε = algcInit f ε + algnSearchSteps f ε := rfl

/-- Output polynomial `h(x) = 2 ^ (-l)` produced by `Algorithm \ref{algn}`. -/
noncomputable def algnOutput (f : ℚ[X]) (ε : ℝ) : ℚ[X] :=
  C ((2 : ℚ) ^ (-(algnExponent f ε : ℤ)))

/-- Definitional unfolding of `algnOutput`. -/
theorem algnOutput_def (f : ℚ[X]) (ε : ℝ) :
    algnOutput f ε = C ((2 : ℚ) ^ (-(algnExponent f ε : ℤ))) := rfl

/-- In the odd-`k_d` branch, `Algorithm \ref{algn}` (and `Algorithm \ref{algc}`) finds a valid
exponent within `f.natDegree` steps whenever `0 < f.natDegree`. -/
theorem exists_algnStep_odd {f : ℚ[X]} (hd : 0 < f.natDegree)
    (hk_odd : Odd (padicValRat 2 f.leadingCoeff)) (l_init : ℕ) :
    ∃ n < f.natDegree, algnStep f (l_init + n) := by
  obtain ⟨m, hm⟩ := hk_odd
  let a : ℤ := (l_init : ℤ) + m
  let r : ℤ := (-a).emod (f.natDegree : ℤ)
  have hd_pos : (0 : ℤ) < (f.natDegree : ℤ) := Nat.cast_pos.mpr hd
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_pos.ne'
  have hr_lt : r < (f.natDegree : ℤ) := Int.emod_lt_of_pos _ hd_pos
  refine ⟨r.toNat, by omega, ?_⟩
  rw [algnStep_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨m, hm⟩).elim]
  have hd_dvd : (f.natDegree : ℤ) ∣ a + (r.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hr_nonneg]
    have hmod : r + (f.natDegree : ℤ) * (-a / (f.natDegree : ℤ)) = -a :=
      Int.emod_add_mul_ediv (-a) (f.natDegree : ℤ)
    exact ⟨-((-a) / (f.natDegree : ℤ)), by linarith⟩
  have hd_dvd2 : (f.natDegree : ℤ) ∣ 2 * (a + (r.toNat : ℤ)) := dvd_mul_of_dvd_right hd_dvd 2
  have hval_eq : 2 * ((l_init + r.toNat : ℕ) : ℤ) + padicValRat 2 f.leadingCoeff =
      2 * (a + (r.toNat : ℤ)) + 1 := by dsimp only [a]; push_cast; linarith
  rw [hval_eq]
  apply Nat.eq_one_of_dvd_one
  have hg1 : ((Nat.gcd f.natDegree (2 * (a + (r.toNat : ℤ)) + 1).natAbs : ℕ) : ℤ) ∣
      (f.natDegree : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hg2 : ((Nat.gcd f.natDegree (2 * (a + (r.toNat : ℤ)) + 1).natAbs : ℕ) : ℤ) ∣
      2 * (a + (r.toNat : ℤ)) + 1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hg2 (dvd_trans hg1 hd_dvd2))

/-- In the even-`k_d` branch with `4 ∣ f.natDegree` and `0 < f.natDegree`, `Algorithm \ref{algn}`
finds a valid exponent within `2 * (f.natDegree / 4)` steps. -/
theorem exists_algnStep_even {f : ℚ[X]} (hd : 0 < f.natDegree) (hd4 : 4 ∣ f.natDegree)
    (hk_even : Even (padicValRat 2 f.leadingCoeff)) (l_init : ℕ) :
    ∃ n < 2 * (f.natDegree / 4), algnStep f (l_init + n) := by
  obtain ⟨d₀, hd_eq⟩ := hd4
  have hd₀_pos : 0 < d₀ := by omega
  obtain ⟨m, hm⟩ := hk_even
  let a : ℤ := (l_init : ℤ) + m
  let M : ℤ := (2 * d₀ : ℕ)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let r : ℤ := (1 - a).emod M
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hM_pos.ne'
  have hr_lt : r < M := Int.emod_lt_of_pos _ hM_pos
  refine ⟨r.toNat, by dsimp only [M] at hr_lt; omega, ?_⟩
  rw [algnStep_def,
    ite_eq_right_iff.mpr fun hodd ↦ False.elim (Int.not_odd_iff_even.mpr ⟨m, hm⟩ hodd)]
  have hM_dvd : M ∣ (a + (r.toNat : ℤ)) - 1 := by
    rw [Int.toNat_of_nonneg hr_nonneg]
    have hmod : r + M * ((1 - a) / M) = 1 - a := Int.emod_add_mul_ediv (1 - a) M
    exact ⟨-((1 - a) / M), by linarith⟩
  have hcop_M : Nat.gcd (2 * d₀) (a + (r.toNat : ℤ)).natAbs = 1 := by
    apply Nat.eq_one_of_dvd_one
    have hg1 : ((Nat.gcd (2 * d₀) (a + (r.toNat : ℤ)).natAbs : ℕ) : ℤ) ∣ M :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hg2 : ((Nat.gcd (2 * d₀) (a + (r.toNat : ℤ)).natAbs : ℕ) : ℤ) ∣
        a + (r.toNat : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hg2 (dvd_trans hg1 hM_dvd))
  have hval_eq : 2 * ((l_init + r.toNat : ℕ) : ℤ) + padicValRat 2 f.leadingCoeff =
      2 * (a + (r.toNat : ℤ)) := by dsimp only [a]; push_cast; linarith
  rw [hd_eq, hval_eq,
    show (2 * (a + (r.toNat : ℤ))).natAbs = 2 * (a + (r.toNat : ℤ)).natAbs by
      rw [Int.natAbs_mul]; norm_num,
    show 4 * d₀ = 2 * (2 * d₀) by ring, Nat.gcd_mul_left, hcop_M]

private lemma algnSearchSteps_spec_of_exists {f : ℚ[X]} {ε : ℝ}
    (hex : ∃ n < algnSearchBound f, algnStep f (algcInit f ε + n)) :
    algnSearchSteps f ε < algnSearchBound f ∧ algnStep f (algnExponent f ε) := by
  obtain ⟨n₀, hn₀_lt, hn₀_step⟩ := hex
  let p : ℕ → Bool := fun n ↦ decide (algnStep f (algcInit f ε + n))
  have hmem : n₀ ∈ List.range (algnSearchBound f) := List.mem_range.mpr hn₀_lt
  have hp : p n₀ = true := decide_eq_true hn₀_step
  cases hfind : (List.range (algnSearchBound f)).find? p with
  | none => rw [List.find?_eq_none] at hfind; exact absurd hp (hfind n₀ hmem)
  | some m =>
    have hm_mem : m ∈ List.range (algnSearchBound f) := List.mem_of_find?_eq_some hfind
    have hm_p : p m = true := List.find?_some hfind
    rw [algnExponent_def, algnSearchSteps_def]
    change ((List.range (algnSearchBound f)).find? p).getD 0 < algnSearchBound f ∧
      algnStep f (algcInit f ε + ((List.range (algnSearchBound f)).find? p).getD 0)
    rw [hfind, Option.getD_some]
    exact ⟨List.mem_range.mp hm_mem, of_decide_eq_true hm_p⟩

private lemma rat_den_div_intCast_natCast_eq_of_coprime {x : ℤ} {n : ℕ} (hn : 0 < n)
    (hcop : x.natAbs.Coprime n) :
    ((x : ℚ) / (n : ℚ)).den = n := by
  let q : ℚ := (x : ℚ) / (n : ℚ)
  have hmul_q : q * (n : ℚ) = (x : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have h2 : (q.num : ℚ) * (n : ℚ) = (q.den : ℚ) * (x : ℚ) := by
    calc (q.num : ℚ) * (n : ℚ) = (q * (q.den : ℚ)) * (n : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
      _ = (q.den : ℚ) * (x : ℚ) := by rw [hmul_q, mul_comm]
  have hmul_z : q.num * (n : ℤ) = (q.den : ℤ) * x := by exact_mod_cast h2
  have hmul_abs : q.num.natAbs * n = q.den * x.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul_z
  have h1 : n ∣ q.den := hcop.symm.dvd_of_dvd_mul_right ⟨q.num.natAbs, by linarith⟩
  have h2' : q.den ∣ n := q.reduced.symm.dvd_of_dvd_mul_left ⟨x.natAbs, hmul_abs⟩
  exact Nat.dvd_antisymm h2' h1

/-- **Theorem `\ref{uno}`**: for every `f : ℚ[X]` of positive degree divisible by `4` which is
strictly positive on `ℝ`, and any `0 < ε` strictly below `f` on `ℝ`, `Algorithm \ref{algn}`
terminates within at most `2 * (f.natDegree / 4)` steps in the even-`k_d` branch (and
`f.natDegree` steps in the odd-`k_d` branch) and produces `h = algnOutput f ε` such that
`f - h ^ 2 ∈ Ring.sumSqBounded ℚ[X] 4`. -/
theorem theorem_uno {f : ℚ[X]} (hd : 0 < f.natDegree) (hd4 : 4 ∣ f.natDegree)
    (_hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℚ ℝ)).eval t)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ∀ t : ℝ, ε < (f.map (algebraMap ℚ ℝ)).eval t) :
    algnSearchSteps f ε < algnSearchBound f ∧
      algnStep f (algnExponent f ε) ∧
      f - (algnOutput f ε) ^ 2 ∈ Ring.sumSqBounded ℚ[X] 4 := by
  have hex : ∃ n < algnSearchBound f, algnStep f (algcInit f ε + n) := by
    rw [algnSearchBound_def]
    by_cases hk_odd : Odd (padicValRat 2 f.leadingCoeff)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_odd).elim]
      exact exists_algnStep_odd hd hk_odd (algcInit f ε)
    · rw [ite_eq_right_iff.mpr fun hodd ↦ (hk_odd hodd).elim]
      exact exists_algnStep_even hd hd4 (Int.not_odd_iff_even.mp hk_odd) (algcInit f ε)
  obtain ⟨hsteps_lt, hstep⟩ := algnSearchSteps_spec_of_exists hex
  refine ⟨hsteps_lt, hstep, ?_⟩
  let l := algnExponent f ε
  have hl_ge : algcInit f ε ≤ l := Nat.le_add_right _ _
  have hl1 : algcBoundOne ε ≤ (l : ℤ) :=
    (algcBoundOne_le_algcInit f ε).trans (Int.ofNat_le.mpr hl_ge)
  have hl2 : algcBoundTwo f ≤ (l : ℤ) :=
    (algcBoundTwo_le_algcInit f ε).trans (Int.ofNat_le.mpr hl_ge)
  have hl3 : algcBoundThree f ≤ (l : ℤ) :=
    (algcBoundThree_le_algcInit f ε).trans (Int.ofNat_le.mpr hl_ge)
  have hsq_eq : (algnOutput f ε) ^ 2 = C ((2 : ℚ) ^ (-(2 * (l : ℤ)))) := by
    rw [algnOutput_def, ← map_pow, ← zpow_natCast, ← zpow_mul]; congr 2; ring
  rw [hsq_eq]
  have hnonneg : ∀ t : ℝ,
      0 ≤ ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℝ)).eval t := by
    intro t
    simp only [Polynomial.map_sub, Polynomial.map_C, eval_sub, eval_C, map_zpow₀, map_ofNat]
    linarith [hε_lt t, two_zpow_neg_two_mul_le_of_boundOne hε hl1]
  have hpure := isPureNewton_sub_two_zpow hd hl2 hl3
  refine mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo hnonneg fun q hq_irr hq_dvd ↦ ?_
  by_cases hk_odd : Odd (padicValRat 2 f.leadingCoeff)
  · rw [algnStep_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_odd).elim] at hstep
    have hdeg_sub : ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2])).natDegree =
        f.natDegree := by
      rw [natDegree_map_eq_of_injective (RingHom.injective _)]
      exact natDegree_sub_eq_left_of_natDegree_lt (by simpa using hd)
    have hcop : (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs.Coprime
        ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2])).natDegree := by
      rw [hdeg_sub]; exact Nat.coprime_comm.mp hstep
    have hpure' : IsPureNewton ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2]))
        (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℤ) : ℚ) /
          (((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2])).natDegree : ℚ)) := by
      have hslope_eq :
          (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ)) / (f.natDegree : ℚ)) =
            (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℤ) : ℚ) /
              (((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2])).natDegree : ℚ)) := by
        rw [hdeg_sub]; push_cast; rfl
      rwa [← hslope_eq]
    have hirr_full : Irreducible ((f - C ((2 : ℚ) ^ (-(2 * (l : ℤ))))).map (algebraMap ℚ ℚ_[2])) :=
      generalized_eisenstein_irreducible hpure' hcop
    obtain ⟨c, hc⟩ := hq_dvd
    have hq_deg_eq : q.natDegree = f.natDegree := by
      rcases hirr_full.isUnit_or_isUnit hc with hqu | hcu
      · exact absurd hqu hq_irr.not_isUnit
      · have hmul_deg := congrArg natDegree hc
        rw [hdeg_sub, natDegree_mul hq_irr.ne_zero hcu.ne_zero,
          natDegree_eq_zero_of_isUnit hcu, add_zero] at hmul_deg
        exact hmul_deg.symm
    obtain ⟨d₀, hd₀⟩ := hd4
    exact ⟨2 * d₀, by omega⟩
  · rw [algnStep_def, ite_eq_right_iff.mpr fun hodd ↦ (hk_odd hodd).elim] at hstep
    obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp hk_odd
    obtain ⟨d₀, hd₀⟩ := hd4
    have hd₀_pos : 0 < d₀ := by omega
    have hnum_eq : 2 * (l : ℤ) + padicValRat 2 f.leadingCoeff = 2 * ((l : ℤ) + m) := by linarith
    have hgcd_two : 2 * Nat.gcd (2 * d₀) ((l : ℤ) + m).natAbs = 2 := by
      have h1 : Nat.gcd (4 * d₀) (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff).natAbs = 2 := by
        simpa [hd₀] using hstep
      rwa [hnum_eq,
        show (2 * ((l : ℤ) + m)).natAbs = 2 * ((l : ℤ) + m).natAbs by
          rw [Int.natAbs_mul]; norm_num,
        show 4 * d₀ = 2 * (2 * d₀) by ring, Nat.gcd_mul_left] at h1
    have hcop_den : ((l : ℤ) + m).natAbs.Coprime (2 * d₀) := by
      rw [Nat.Coprime, Nat.gcd_comm]; omega
    let slopeQ : ℚ := ((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ)) / (f.natDegree : ℚ)
    have hslope_eq : slopeQ = ((((l : ℤ) + m : ℤ) : ℚ)) / ((2 * d₀ : ℕ) : ℚ) := by
      dsimp only [slopeQ]
      have hnum_q : (2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ) =
          (((2 * ((l : ℤ) + m) : ℤ) : ℚ)) := by exact_mod_cast hnum_eq
      rw [hnum_q, hd₀]; push_cast; field_simp [Nat.cast_ne_zero.mpr hd₀_pos.ne']; ring
    have hden_eq : slopeQ.den = 2 * d₀ := by
      rw [hslope_eq]; exact rat_den_div_intCast_natCast_eq_of_coprime (by omega) hcop_den
    have hden_even :
        Even (((2 * (l : ℤ) + padicValRat 2 f.leadingCoeff : ℚ)) / (f.natDegree : ℚ)).den :=
      ⟨d₀, hden_eq.trans (two_mul d₀)⟩
    exact even_natDegree_dvd_of_pure_even_den hpure hden_even hq_dvd

end AlgorithmN

end Papers.arxiv_2511_11783
