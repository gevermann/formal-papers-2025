module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22651.BasisBound
public import Papers.arxiv_2506_22651.DiscriminantSeven
public import Papers.arxiv_2506_22651.Factorization

/-!
# Source Counterexamples and Joint Non-Vacuity Checks

Formal Lean 4 counterexamples on genuine carriers for the source discrepancies documented in
`README.md#formalization-notes`, together with intended-domain joint non-vacuity checks
on the maximal order $\mathcal{H}_{1,7} \subset \left(\frac{-1,-7}{\mathbb{Q}}\right)$:

* `delta_zero_not_mem_dedekindHasseSet_orderDisc7`,
  `reduction_deltas_unguarded_false_on_orderDisc7`, and
  `reduction_alphas_unguarded_false_on_orderDisc7`: on the genuine left-PID maximal order
  `orderDisc7` ($\mathcal{H}_{1,7}$), the zero coordinate vector `d = 0` at `p = 2` satisfies
  `0 ≤ d 0`, `∀ i, |d i| ≤ p / 2`, and `p ∣ N(δ)`, yet `δ / p = 0 ∉ dedekindHasseSet orderDisc7`,
  refuting the unguarded literal statements of Theorems `\ref{Reduction_deltas}`,
  `\ref{Reduction_primes}`, and `\ref{Reduction_alphas}` when `d ≠ 0` (`δ ≠ 0`) is omitted.
* `hardy_wright_small_Q_counterexample`: for $n = 1$, $Q = 1/2 > 0$, and $\xi = (0)$, no integer
  $1 \le u \le Q^1 = 1/2$ exists, refuting the unguarded $Q \in \mathbb{R}^+$ domain in
  Theorem `\ref{Hardy-Wright-Thm}` when $0 < Q < 1$.
* `theta7`, `isPrimitive_theta7`, `natNorm_theta7`, and
  `nonvacuity_primitive_factorization_orderDisc7`: joint instantiation on the non-degenerate
  primitive element $\theta_7 = 2 v_0 + v_1 + v_2 \in \mathcal{H}_{1,7}$ of norm $9$, exhibiting
  both a prime quaternion factorization of norms `[3, 3]` and a unique right divisor of norm `3`
  up to left associates.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section ReductionDeltaCounterexample

private theorem ha7_ce : (0 : ℚ) < (1 : ℚ) := by norm_num

private theorem hb7_ce : (0 : ℚ) < (7 : ℚ) := by norm_num

/-- The zero coordinate vector `0 : Fin 4 → ℤ` maps under `basisLinComb basisOrderDisc7` to
`0 : orderDisc7`. -/
theorem basisLinComb_zero_orderDisc7 :
    basisLinComb basisOrderDisc7 (0 : Fin 4 → ℤ) = 0 := by
  simp [basisLinComb_apply]

/-- **Erratum 1 (membership failure at `d = 0`)**: on the maximal order `orderDisc7`
($\mathcal{H}_{1,7}$), the element `(2 : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 0 : AlgDisc7)`
equals `0 ∈ orderDisc7`, so it does not belong to `dedekindHasseSet orderDisc7`. -/
theorem delta_zero_not_mem_dedekindHasseSet_orderDisc7 :
    ((2 : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 (0 : Fin 4 → ℤ) : AlgDisc7)) ∉
      dedekindHasseSet orderDisc7 := by
  intro hmem
  have hnot := (mem_dedekindHasseSet_iff.mp hmem).1
  rw [basisLinComb_zero_orderDisc7, ZeroMemClass.coe_zero, smul_zero] at hnot
  exact hnot orderDisc7.zero_mem

/-- **Erratum 1 (`OrdersPID_ArXiv.tex`, Theorems `\ref{Reduction_deltas}` and
`\ref{Reduction_primes}`)**: `orderDisc7` is a left principal ideal ring
(`isPrincipalIdealRing_orderDisc7`), yet the unguarded universal condition over all
`d : Fin 4 → ℤ` (without `d ≠ 0`) fails at `p = 2` and `d = 0`. -/
theorem reduction_deltas_unguarded_false_on_orderDisc7 :
    ¬ (∀ p : ℕ, Nat.Prime p → ∀ d : Fin 4 → ℤ,
      0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
      ((p : ℤ) ∣ intNorm isOrder_orderDisc7 (basisLinComb basisOrderDisc7 d)) →
      ((p : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 d : AlgDisc7)) ∈
        dedekindHasseSet orderDisc7) := by
  intro hall
  have h2 : Nat.Prime 2 := by decide
  have h0_le : (0 : ℤ) ≤ (0 : Fin 4 → ℤ) 0 := le_rfl
  have hbound : ∀ i : Fin 4, |(0 : Fin 4 → ℤ) i| ≤ (2 : ℤ) / 2 := by
    intro i
    simp
  have hdvd :
      (2 : ℤ) ∣ intNorm isOrder_orderDisc7 (basisLinComb basisOrderDisc7 (0 : Fin 4 → ℤ)) := by
    rw [intNorm_basisLinComb_orderDisc7]
    simp
  exact delta_zero_not_mem_dedekindHasseSet_orderDisc7 (hall 2 h2 0 h0_le hbound hdvd)

/-- **Erratum 1 (`OrdersPID_ArXiv.tex`, Theorem `\ref{Reduction_alphas}`)**: at `p = 2` and
`d = 0` in `orderDisc7`, no `c : Fin 4 → ℤ` and `β : orderDisc7` can place
`(basisLinComb basisOrderDisc7 c) * ((2 : ℚ)⁻¹ • basisLinComb basisOrderDisc7 0) - β` into
`unitNormBall 1 7`, because that difference equals `-β ∈ orderDisc7` and thus has integer
reduced norm. -/
theorem reduction_alphas_unguarded_false_on_orderDisc7 :
    ¬ (∃ c : Fin 4 → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (2 : ℤ) / 2) ∧
      ∃ β : orderDisc7,
        (basisLinComb basisOrderDisc7 c : AlgDisc7) *
          ((2 : ℚ)⁻¹ • (basisLinComb basisOrderDisc7 (0 : Fin 4 → ℤ) : AlgDisc7)) -
          (β : AlgDisc7) ∈ unitNormBall 1 7) := by
  rintro ⟨c, _, _, β, hball⟩
  rw [basisLinComb_zero_orderDisc7, ZeroMemClass.coe_zero, smul_zero, mul_zero,
    zero_sub] at hball
  obtain ⟨hpos, hlt⟩ := mem_unitNormBall_iff.mp hball
  obtain ⟨z, hz⟩ := qNorm_mem_range_int isOrder_orderDisc7 (-β).2
  rw [NegMemClass.coe_neg] at hz
  rw [← hz] at hpos hlt
  have hz_pos : 0 < z := by exact_mod_cast hpos
  have hz_lt : z < 1 := by exact_mod_cast hlt
  omega

end ReductionDeltaCounterexample

section HardyWrightCounterexample

/-- **Erratum 2 (`OrdersPID_ArXiv.tex`, Theorem `\ref{Hardy-Wright-Thm}`, line 502)**: the
source states Dirichlet's simultaneous approximation theorem for arbitrary $Q \in \mathbb{R}^+$
($Q > 0$), but when $0 < Q < 1$ (here $n = 1$, $Q = 1/2$, $\xi = (0)$), no natural number
$u \ge 1$ satisfies $u \le Q^1 = 1/2$. -/
theorem hardy_wright_small_Q_counterexample :
    let Q : ℝ := 1 / 2
    let ξ : Fin 1 → ℝ := fun _ ↦ 0
    0 < Q ∧
      ¬ ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ Q ^ 1 ∧
        ∃ k : Fin 1 → ℤ, ∀ i : Fin 1, |(u : ℝ) * ξ i - (k i : ℝ)| < Q⁻¹ := by
  intro Q ξ
  refine ⟨by norm_num [Q], ?_⟩
  rintro ⟨u, hu1, hu_le, _⟩
  have hu_real : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu1
  have hQ1 : Q ^ 1 = (1 : ℝ) / 2 := by norm_num [Q]
  rw [hQ1] at hu_le
  linarith

end HardyWrightCounterexample

section JointNonVacuity

/-- Explicit non-degenerate element $\theta_7 = 2 v_0 + v_1 + v_2 \in \mathcal{H}_{1,7}$ of
reduced norm $9$. -/
noncomputable def theta7 : orderDisc7 :=
  basisLinComb basisOrderDisc7 ![2, 1, 1, 0]

/-- The natural reduced norm of `theta7` in `orderDisc7` equals `9`. -/
theorem natNorm_theta7 : natNorm isOrder_orderDisc7 theta7 = 9 := by
  apply Int.ofNat_inj.mp
  rw [coe_natNorm ha7_ce hb7_ce isOrder_orderDisc7 theta7]
  dsimp only [theta7]
  rw [intNorm_basisLinComb_orderDisc7]
  norm_num

/-- `theta7 = 2 v₀ + v₁ + v₂` is primitive in `orderDisc7` (its $v_1$-coordinate is `1`). -/
theorem isPrimitive_theta7 : IsPrimitive theta7 := by
  rw [isPrimitive_iff_nat]
  intro n hn ⟨q, hq⟩
  have hrepr_theta : basisOrderDisc7.repr theta7 1 = 1 := by
    have h1 : theta7 = (2 : ℤ) • basisOrderDisc7 0 + (1 : ℤ) • basisOrderDisc7 1 +
        (1 : ℤ) • basisOrderDisc7 2 + (0 : ℤ) • basisOrderDisc7 3 := by
      dsimp only [theta7]
      simp [basisLinComb_apply, Fin.sum_univ_four]
    rw [h1, LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Module.Basis.repr_self]
    simp
  have hmul_zsmul : (n : orderDisc7) * q = (n : ℤ) • q := by
    rw [zsmul_eq_mul]
    rfl
  have hrepr_prod :
      basisOrderDisc7.repr ((n : orderDisc7) * q) 1 =
        (n : ℤ) * basisOrderDisc7.repr q 1 := by
    rw [hmul_zsmul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoord1 : (n : ℤ) * basisOrderDisc7.repr q 1 = 1 := by
    have h1 := congrArg (fun x : orderDisc7 ↦ basisOrderDisc7.repr x 1) hq
    rw [hrepr_prod, hrepr_theta] at h1
    exact h1.symm
  have habs := congrArg Int.natAbs hcoord1
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at habs
  have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right habs
  omega

/-- **Intended-domain joint non-vacuity**: on the genuine left-PID maximal order `orderDisc7`
($\mathcal{H}_{1,7}$), the primitive element `theta7` of norm `9` simultaneously witnesses:
1. `IsPrincipalIdealRing orderDisc7`, `IsPrimitive theta7`, and
   `natNorm isOrder_orderDisc7 theta7 = 9`;
2. existence of a length-`2` prime quaternion factorization of `theta7` with norms `[3, 3]`
   (Theorem `\ref{Fact_thm}`); and
3. existence and uniqueness up to left associates of a right divisor of `theta7` of norm `3`
   (Theorem `\ref{divisor}`). -/
theorem nonvacuity_primitive_factorization_orderDisc7 :
    IsPrincipalIdealRing orderDisc7 ∧
      IsPrimitive theta7 ∧
      natNorm isOrder_orderDisc7 theta7 = 9 ∧
      (∃ πs : List orderDisc7, πs.length = 2 ∧ πs.prod = theta7 ∧
        (∀ π ∈ πs, IsPrimeQuaternion π) ∧
        πs.map (natNorm isOrder_orderDisc7) = [3, 3]) ∧
      (∃ γ : orderDisc7, ((∃ f : orderDisc7, theta7 = f * γ) ∧
          natNorm isOrder_orderDisc7 γ = 3) ∧
        ∀ δ : orderDisc7, (∃ ε : orderDisc7, theta7 = ε * δ) →
          natNorm isOrder_orderDisc7 δ = 3 → IsLeftAssociate γ δ) := by
  have _ : IsPrincipalIdealRing orderDisc7 := isPrincipalIdealRing_orderDisc7
  have h3_prime : Nat.Prime 3 := by decide
  have hps_prime : ∀ p ∈ ([3, 3] : List ℕ), Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact h3_prime
  have hps_prod : ([3, 3] : List ℕ).prod = natNorm isOrder_orderDisc7 theta7 := by
    rw [natNorm_theta7]
    norm_num
  have h3_dvd : 3 ∣ natNorm isOrder_orderDisc7 theta7 := by
    rw [natNorm_theta7]
    decide
  refine ⟨isPrincipalIdealRing_orderDisc7, isPrimitive_theta7, natNorm_theta7, ?_, ?_⟩
  · exact exists_prime_factorization_of_prim_of_isPrincipalIdealRing
      ha7_ce hb7_ce isOrder_orderDisc7 isPrimitive_theta7
      (List.cons_ne_nil 3 [3]) hps_prime hps_prod
  · exact exists_unique_right_divisor_of_dvd_natNorm
      ha7_ce hb7_ce isOrder_orderDisc7 isPrimitive_theta7 h3_dvd

end JointNonVacuity

end Papers.arxiv_2506_22651
