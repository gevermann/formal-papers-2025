module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Doron Zeilberger,
   "Proofs Of Three Geode Conjectures", arXiv:2506.17862 (v1), https://arxiv.org/abs/2506.17862v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17862.ConjectureThree
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The Third Geode Conjecture: Partition Identities and Constant-Term Proofs (Section 3)

This module formalizes the $a > 1$ partition-sum identities and constant-term (`CT_z`) proofs in
Section 3 of `arXiv:2506.17862` (`geode.tex:336–415`), together with a canonical bijection to
Mathlib's integer partitions `Nat.Partition`:
- **Multiplicity-tuple representation** (`partFinset`, `partSize`, `partMult`): `2a`-tuples
  `m : Fin (2 * a) → ℕ` summing to `n`, encoding $\lambda = 1^{m_1} 2^{m_2} \cdots (2a)^{m_{2a}}$
  with $\ell(\lambda) = n$ and $\lambda_1 \le 2a$.
- **Power-series constant-term proof of Claim 2 and Claim 1** (`claim2_eval`, `claim2`, `claim1`):
  proves Claim 2 over $\mathbb{Q}[X]$ via constant-term extraction (`CT_z`) and deduces Claim 1 via
  the multinomial recurrence (`geode.tex:363–415`).
- **Equations `\eqref{conj3claim*}`, `\eqref{conj3claim**}`, and `\eqref{conj3claim}`**
  (`conj3_claim_star`, `conj3_claim_star_star`, `conj3_claim`, `geode.tex:339–356`).
- **Canonical `Nat.Partition` bridge** (`boundedPartitionFinset`, `boundedPartitionEquiv`,
  `claim2_partition`, `claim1_partition`, `conj3_claim_star_partition`,
  `conj3_claim_star_star_partition`, `conj3_claim_partition`): transports all five identities
  literally onto `Σ N : ℕ, Nat.Partition N` (`p.parts.card = n` and `∀ k ∈ p.parts, k ≤ 2 * a`).

## Main declarations

- `Papers.arxiv_2506_17862.partFinset`, `Papers.arxiv_2506_17862.partSize`,
  `Papers.arxiv_2506_17862.partMult`: multiplicity-tuple index set, size $|\lambda|$, and
  multinomial coefficient $\binom{n}{m_1, \dots, m_{2a}}$.
- `Papers.arxiv_2506_17862.claim2_eval`, `Papers.arxiv_2506_17862.claim2`,
  `Papers.arxiv_2506_17862.claim1`, `Papers.arxiv_2506_17862.conj3_claim_star`,
  `Papers.arxiv_2506_17862.conj3_claim_star_star`, `Papers.arxiv_2506_17862.conj3_claim`:
  Section 3 partition identities in multiplicity coordinates.
- `Papers.arxiv_2506_17862.boundedPartitionFinset`,
  `Papers.arxiv_2506_17862.boundedPartitionEquiv`: explicit equivalence between length-`n`
  partitions `Nat.Partition N` with parts `≤ 2 * a` and `partFinset a n`.
- `Papers.arxiv_2506_17862.claim2_partition`, `Papers.arxiv_2506_17862.claim1_partition`,
  `Papers.arxiv_2506_17862.conj3_claim_star_partition`,
  `Papers.arxiv_2506_17862.conj3_claim_star_star_partition`,
  `Papers.arxiv_2506_17862.conj3_claim_partition`: literal `Nat.Partition` versions.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862`, `\end{document}` at line 466):
  - Equations `\eqref{conj3claim}`, `\eqref{conj3claim*}`, `\eqref{conj3claim**}`
    (`geode.tex:336–356`): `conj3_claim`, `conj3_claim_star`, `conj3_claim_star_star`, and
    `*_partition`.
  - Claim 1 & Claim 2 (`geode.tex:363–415`): `claim2_eval`, `claim2`, `claim1`, and `*_partition`.
-/

public section

namespace Papers.arxiv_2506_17862

open scoped Polynomial

/-! ### Multiplicity-tuple representation and constant-term proofs -/

/-- The `2a`-part partition index set for length `n`: tuples `m : Fin (2 * a) → ℕ` summing to
`n`, corresponding to $\lambda = 1^{m_1} 2^{m_2} \cdots (2a)^{m_{2a}} \in \mathcal{P}$ with
$\ell(\lambda) = n$ and $\lambda_1 \le 2a$. -/
@[expose] noncomputable def partFinset (a n : ℕ) : Finset (Fin (2 * a) → ℕ) :=
  (Finset.univ : Finset (Fin (2 * a))).piAntidiag n

/-- Unfolding formula for `partFinset`. -/
theorem partFinset_def (a n : ℕ) :
    partFinset a n = (Finset.univ : Finset (Fin (2 * a))).piAntidiag n := rfl

/-- Size $|\lambda| = \sum_{i=1}^{2a} i m_i$ for a tuple `m : Fin (2 * a) → ℕ` (0-indexed weight
`∑ i, (i + 1) * m i`). -/
@[expose] def partSize {a : ℕ} (m : Fin (2 * a) → ℕ) : ℕ :=
  ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i

/-- Unfolding formula for `partSize`. -/
theorem partSize_def {a : ℕ} (m : Fin (2 * a) → ℕ) :
    partSize m = ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i := rfl

/-- Multinomial coefficient $\binom{n}{m_1, \dots, m_{2a}}$ for `m ∈ partFinset a n`. -/
@[expose] def partMult {a : ℕ} (m : Fin (2 * a) → ℕ) : ℕ :=
  Nat.multinomial Finset.univ m

/-- Unfolding formula for `partMult`. -/
theorem partMult_def {a : ℕ} (m : Fin (2 * a) → ℕ) :
    partMult m = Nat.multinomial Finset.univ m := rfl

private lemma powerSeries_alternating_geom (a : ℕ) :
    (∑ i : Fin (2 * a), (-1 : PowerSeries ℚ) ^ ((i : ℕ) + 1) *
        (1 + PowerSeries.X : PowerSeries ℚ) ^ ((i : ℕ) + 1)) *
      (2 + PowerSeries.X) =
      -(1 + PowerSeries.X) * (1 - (1 + PowerSeries.X) ^ (2 * a)) := by
  let q : PowerSeries ℚ := -(1 + PowerSeries.X)
  have h1q : (1 - q : PowerSeries ℚ) = 2 + PowerSeries.X := by dsimp [q]; ring
  have hsum :
      ∑ i : Fin (2 * a), (-1 : PowerSeries ℚ) ^ ((i : ℕ) + 1) *
          (1 + PowerSeries.X : PowerSeries ℚ) ^ ((i : ℕ) + 1) =
        q * ∑ i : Fin (2 * a), q ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [q]; rw [neg_eq_neg_one_mul (1 + PowerSeries.X), mul_pow, pow_succ']; ring
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i) (2 * a), ← h1q, mul_assoc]
  have hgeom : (∑ i ∈ Finset.range (2 * a), q ^ i) * (1 - q) = 1 - q ^ (2 * a) := by
    rw [← neg_sub q 1, mul_neg, geom_sum_mul q (2 * a)]; ring
  rw [hgeom]
  have hq2a : q ^ (2 * a) = (1 + PowerSeries.X) ^ (2 * a) := by
    dsimp [q]; rw [neg_eq_neg_one_mul, mul_pow, pow_mul]; simp
  rw [hq2a]

private lemma powerSeries_one_sub_one_add_X_pow (m : ℕ) :
    1 - (1 + PowerSeries.X : PowerSeries ℚ) ^ m =
      -PowerSeries.X * ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℚ) • PowerSeries.X ^ k) := by
  have hbinom : (1 + PowerSeries.X : PowerSeries ℚ) ^ m =
      1 + PowerSeries.X * ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℚ) • PowerSeries.X ^ k) := by
    rw [add_comm 1 PowerSeries.X, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow]
    rw [add_comm _ 1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', PowerSeries.smul_eq_C_mul, ← map_natCast PowerSeries.C]; ring
  rw [hbinom]; ring

private lemma constantCoeff_two_add_X_inv_mul_geom (a : ℕ) (ha : 1 ≤ a) :
    PowerSeries.constantCoeff
        (((PowerSeries.invOfUnit (2 + PowerSeries.X : PowerSeries ℚ) (Units.mk0 2 (by norm_num))) *
          ((1 + PowerSeries.X : PowerSeries ℚ) *
            ∑ k ∈ Finset.range (2 * a),
              ((2 * a).choose (k + 1) : ℚ) • PowerSeries.X ^ k))) =
      (a : ℚ) := by
  rw [map_mul, map_mul, PowerSeries.constantCoeff_invOfUnit, map_add,
    PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, one_mul, map_sum,
    Finset.sum_eq_single 0]
  · simp [Nat.choose_one_right, Units.val_inv_eq_inv_val]
  · intro b _ hb0
    rw [PowerSeries.constantCoeff_smul, map_pow, PowerSeries.constantCoeff_X, zero_pow hb0,
      smul_zero]
  · simp [show 0 < 2 * a by omega]

/-- Evaluated polynomial-parameter partition identity for `a ≥ 1`, `n : ℕ`, and `x : ℚ`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n - 1 \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n - 1}{m_1, \dots, m_{2a}} \binom{|\lambda| + n + x}{n - 1}
  = a^{n - 1}.$$ -/
theorem claim2_eval (a n : ℕ) (ha : 1 ≤ a) (x : ℚ) :
    ∑ m ∈ partFinset a (n - 1),
        (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
          Ring.choose ((partSize m : ℚ) + (n : ℚ) + x) (n - 1) =
      (a : ℚ) ^ (n - 1) := by
  let S : PowerSeries ℚ := PowerSeries.binomialSeries ℚ ((n : ℚ) + x)
  let F : PowerSeries ℚ :=
    ∑ i : Fin (2 * a), (-1 : PowerSeries ℚ) ^ ((i : ℕ) + 1) *
      (1 + PowerSeries.X : PowerSeries ℚ) ^ ((i : ℕ) + 1)
  have hsum_ps :
      ∑ m ∈ partFinset a (n - 1),
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            Ring.choose ((partSize m : ℚ) + (n : ℚ) + x) (n - 1) =
        PowerSeries.coeff (n - 1) (S * F ^ (n - 1)) := by
    have hF_pow :
        F ^ (n - 1) =
          ∑ m ∈ partFinset a (n - 1),
            (((-1 : ℚ) ^ partSize m * (partMult m : ℚ)) •
              (1 + PowerSeries.X : PowerSeries ℚ) ^ partSize m) := by
      dsimp [F]
      rw [partFinset_def, Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hprod :
          ∏ i : Fin (2 * a),
              ((-1 : PowerSeries ℚ) ^ ((i : ℕ) + 1) *
                (1 + PowerSeries.X : PowerSeries ℚ) ^ ((i : ℕ) + 1)) ^ m i =
            (-1 : PowerSeries ℚ) ^ partSize m *
              (1 + PowerSeries.X : PowerSeries ℚ) ^ partSize m := by
        simp_rw [mul_pow, ← pow_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        congr 1
      rw [hprod, show (partMult m : ℚ) = (Nat.multinomial Finset.univ m : ℚ) from rfl,
        PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
        ← nsmul_eq_mul]
      ring
    rw [hF_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    dsimp [S]
    rw [← PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) (partSize m),
      ← PowerSeries.binomialSeries_add, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      add_comm ((n : ℚ) + x), ← add_assoc]
  have hF_geom : F * (2 + PowerSeries.X) =
      PowerSeries.X * (1 + PowerSeries.X) *
        ∑ k ∈ Finset.range (2 * a), ((2 * a).choose (k + 1) : ℚ) • PowerSeries.X ^ k := by
    rw [show F = ∑ i : Fin (2 * a), (-1 : PowerSeries ℚ) ^ ((i : ℕ) + 1) *
        (1 + PowerSeries.X : PowerSeries ℚ) ^ ((i : ℕ) + 1) from rfl,
      powerSeries_alternating_geom a, powerSeries_one_sub_one_add_X_pow (2 * a)]
    ring
  let inv2X : PowerSeries ℚ :=
    PowerSeries.invOfUnit (2 + PowerSeries.X : PowerSeries ℚ) (Units.mk0 2 (by norm_num))
  have hinv2X : (2 + PowerSeries.X : PowerSeries ℚ) * inv2X = 1 :=
    PowerSeries.mul_invOfUnit (2 + PowerSeries.X : PowerSeries ℚ) _ (by
      rw [map_add, map_ofNat, PowerSeries.constantCoeff_X, add_zero]; rfl)
  let G : PowerSeries ℚ :=
    inv2X * ((1 + PowerSeries.X : PowerSeries ℚ) *
      ∑ k ∈ Finset.range (2 * a), ((2 * a).choose (k + 1) : ℚ) • PowerSeries.X ^ k)
  have hF_eq : F = PowerSeries.X * G := by
    calc
      F = F * ((2 + PowerSeries.X) * inv2X) := by rw [hinv2X, mul_one]
      _ = (F * (2 + PowerSeries.X)) * inv2X := by ring
      _ = PowerSeries.X * G := by rw [hF_geom]; dsimp [G]; ring
  rw [hsum_ps, show S * F ^ (n - 1) = PowerSeries.X ^ (n - 1) * (S * G ^ (n - 1)) by
    rw [hF_eq, mul_pow]; ring]
  have hcoeff :
      PowerSeries.coeff (n - 1) (PowerSeries.X ^ (n - 1) * (S * G ^ (n - 1))) =
        PowerSeries.constantCoeff (S * G ^ (n - 1)) := by
    simpa [zero_add] using PowerSeries.coeff_X_pow_mul (S * G ^ (n - 1)) (n - 1) 0
  rw [hcoeff, map_mul, map_pow, show PowerSeries.constantCoeff S = 1 from
    PowerSeries.binomialSeries_constantCoeff _, constantCoeff_two_add_X_inv_mul_geom a ha, one_mul]

private lemma eval_claim_sum (a n k : ℕ) (x : ℚ) :
    Polynomial.eval x
        (∑ m ∈ partFinset a k,
          (-1 : ℚ[X]) ^ partSize m * (partMult m : ℚ[X]) *
            Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)) =
      ∑ m ∈ partFinset a k,
        (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
          Ring.choose ((partSize m : ℚ) + (n : ℚ) + x) (n - 1) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast]
  congr 1
  have hch := Ring.map_choose (Polynomial.evalRingHom x)
    ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)
  simpa [Polynomial.coe_evalRingHom] using hch

/-- Polynomial-parameter partition identity over $\mathbb{Q}[X]$ for all `n : ℕ` and `a ≥ 1`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n - 1 \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n - 1}{m_1, \dots, m_{2a}} \binom{|\lambda| + n + X}{n - 1}
  = a^{n - 1}.$$ -/
theorem claim2 (a n : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ partFinset a (n - 1),
        (-1 : ℚ[X]) ^ partSize m * (partMult m : ℚ[X]) *
          Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) =
      ((a : ℚ[X]) ^ (n - 1)) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_claim_sum, Polynomial.eval_pow, Polynomial.eval_natCast]
  exact claim2_eval a n ha x

private lemma sum_update_eq_of_mem {a : ℕ} (m : Fin (2 * a) → ℕ) (i : Fin (2 * a)) (v : ℕ) :
    ∑ j : Fin (2 * a), Function.update m i v j + m i = ∑ j : Fin (2 * a), m j + v := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update m i v) (Finset.mem_univ i)
  have hcongr :
      ∑ j ∈ Finset.univ.erase i, Function.update m i v j = ∑ j ∈ Finset.univ.erase i, m j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [Function.update_self, hcongr] at h2
  change m i + ∑ j ∈ Finset.univ.erase i, m j = ∑ j : Fin (2 * a), m j at h1
  change v + ∑ j ∈ Finset.univ.erase i, m j = ∑ j : Fin (2 * a), Function.update m i v j at h2
  omega

private lemma partMult_update_mul_eq {a n : ℕ} {m : Fin (2 * a) → ℕ}
    (hm : m ∈ partFinset a n) {i : Fin (2 * a)} (hi : m i ≠ 0) :
    m i * partMult m = n * partMult (Function.update m i (m i - 1)) := by
  classical
  have hsum : ∑ j : Fin (2 * a), m j = n := (Finset.mem_piAntidiag.mp hm).1
  have hipos : 1 ≤ m i := Nat.pos_of_ne_zero hi
  have hn0 : 1 ≤ n := by
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hspec : (∏ j : Fin (2 * a), (m j).factorial) * partMult m = n.factorial := by
    simpa [partMult_def, hsum] using Nat.multinomial_spec Finset.univ m
  have hsum_upd : ∑ j : Fin (2 * a), Function.update m i (m i - 1) j = n - 1 := by
    have := sum_update_eq_of_mem m i (m i - 1); omega
  have hspec_upd :
      (∏ j : Fin (2 * a), (Function.update m i (m i - 1) j).factorial) *
        partMult (Function.update m i (m i - 1)) = (n - 1).factorial := by
    simpa [partMult_def, hsum_upd] using
      Nat.multinomial_spec Finset.univ (Function.update m i (m i - 1))
  have hprod_rel :
      ∏ j : Fin (2 * a), (m j).factorial =
        m i * ∏ j : Fin (2 * a), (Function.update m i (m i - 1) j).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (m j).factorial) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update m i (m i - 1) j).factorial)
        (Finset.mem_univ i),
      Function.update_self,
      Finset.prod_congr rfl fun j hj ↦
        congrArg Nat.factorial (Function.update_of_ne (Finset.ne_of_mem_erase hj) (m i - 1) m).symm,
      ← Nat.mul_factorial_pred hi, mul_assoc]
  have hprod_pos : 0 < ∏ j : Fin (2 * a), (Function.update m i (m i - 1) j).factorial :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  refine mul_left_cancel₀ hprod_pos.ne' ?_
  calc
    (∏ j : Fin (2 * a), (Function.update m i (m i - 1) j).factorial) * (m i * partMult m)
      = (∏ j : Fin (2 * a), (m j).factorial) * partMult m := by rw [hprod_rel]; ring
    _ = n * (n - 1).factorial := by rw [hspec, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
    _ = (∏ j : Fin (2 * a), (Function.update m i (m i - 1) j).factorial) *
          (n * partMult (Function.update m i (m i - 1))) := by rw [← hspec_upd]; ring

private lemma partMult_eq_sum_update {a n : ℕ} (hn : 1 ≤ n) {m : Fin (2 * a) → ℕ}
    (hm : m ∈ partFinset a n) :
    partMult m =
      ∑ i : Fin (2 * a), if m i = 0 then 0 else partMult (Function.update m i (m i - 1)) := by
  have hsum : ∑ i : Fin (2 * a), m i = n := (Finset.mem_piAntidiag.mp hm).1
  refine mul_left_cancel₀ (Nat.pos_of_ne_zero (by omega : n ≠ 0)).ne' ?_
  rw [Finset.mul_sum]
  calc
    n * partMult m = (∑ i : Fin (2 * a), m i) * partMult m := by rw [hsum]
    _ = ∑ i : Fin (2 * a), m i * partMult m := Finset.sum_mul _ _ _
    _ = ∑ i : Fin (2 * a),
          n * (if m i = 0 then 0 else partMult (Function.update m i (m i - 1))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : m i = 0 <;> simp [hi, partMult_update_mul_eq hm]

private lemma partSize_update_add_of_pos {a : ℕ} (m : Fin (2 * a) → ℕ) {i : Fin (2 * a)}
    (hi : m i ≠ 0) :
    partSize (Function.update m i (m i - 1)) + ((i : ℕ) + 1) = partSize m := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin (2 * a) ↦ ((j : ℕ) + 1) * m j)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j : Fin (2 * a) ↦ ((j : ℕ) + 1) * Function.update m i (m i - 1) j)
    (Finset.mem_univ i)
  have hcongr :
      ∑ j ∈ Finset.univ.erase i, ((j : ℕ) + 1) * Function.update m i (m i - 1) j =
        ∑ j ∈ Finset.univ.erase i, ((j : ℕ) + 1) * m j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hcongr] at h2
  have hipos : 1 ≤ m i := Nat.pos_of_ne_zero hi
  have hm_eq : ((i : ℕ) + 1) * (m i - 1) + ((i : ℕ) + 1) = ((i : ℕ) + 1) * m i := by
    calc
      ((i : ℕ) + 1) * (m i - 1) + ((i : ℕ) + 1) = ((i : ℕ) + 1) * ((m i - 1) + 1) := by ring
      _ = ((i : ℕ) + 1) * m i := by rw [Nat.sub_add_cancel hipos]
  change (∑ j : Fin (2 * a), ((j : ℕ) + 1) * Function.update m i (m i - 1) j) + ((i : ℕ) + 1) =
    ∑ j : Fin (2 * a), ((j : ℕ) + 1) * m j
  linarith

private lemma sum_partFinset_update {R : Type*} [AddCommMonoid R] {a n : ℕ} (hn : 1 ≤ n)
    (i : Fin (2 * a)) (g : (Fin (2 * a) → ℕ) → R) :
    ∑ m ∈ partFinset a n, (if m i = 0 then 0 else g (Function.update m i (m i - 1))) =
      ∑ μ ∈ partFinset a (n - 1), g μ := by
  classical
  let s : Finset (Fin (2 * a) → ℕ) := (partFinset a n).filter (fun m ↦ m i ≠ 0)
  have hfilter :
      ∑ m ∈ partFinset a n, (if m i = 0 then 0 else g (Function.update m i (m i - 1))) =
        ∑ m ∈ s, g (Function.update m i (m i - 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hi : m i = 0 <;> simp [hi]
  rw [hfilter]
  refine Finset.sum_bij (fun m _ ↦ Function.update m i (m i - 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_mem, hi⟩
    rw [partFinset_def, Finset.mem_piAntidiag] at hm_mem ⊢
    have hupd := sum_update_eq_of_mem m i (m i - 1)
    have hsum : ∑ j : Fin (2 * a), m j = n := hm_mem.1
    have hipos : 1 ≤ m i := Nat.pos_of_ne_zero hi
    refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    change ∑ j : Fin (2 * a), Function.update m i (m i - 1) j = n - 1
    omega
  · intro m₁ hm₁ m₂ hm₂ h_eq
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    ext j
    by_cases hj : j = i
    · subst hj
      have hj_eq := congrFun h_eq j
      simp only [Function.update_self] at hj_eq
      omega
    · simpa [Function.update_of_ne hj] using congrFun h_eq j
  · intro μ hμ
    refine ⟨Function.update μ i (μ i + 1), Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [partFinset_def, Finset.mem_piAntidiag] at hμ ⊢
      have hupd := sum_update_eq_of_mem μ i (μ i + 1)
      have hsum : ∑ j : Fin (2 * a), μ j = n - 1 := hμ.1
      refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
      change ∑ j : Fin (2 * a), Function.update μ i (μ i + 1) j = n
      omega
    · ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]

/-- Alternating partition vanishing identity over $\mathbb{Q}[X]$ for `1 ≤ a` and `1 ≤ n`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n}{m_1, \dots, m_{2a}} \binom{|\lambda| + n + X}{n - 1}
  = 0.$$ -/
theorem claim1 (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ m ∈ partFinset a n,
        (-1 : ℚ[X]) ^ partSize m * (partMult m : ℚ[X]) *
          Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) = 0 := by
  have h1 :
      ∑ m ∈ partFinset a n,
          (-1 : ℚ[X]) ^ partSize m * (partMult m : ℚ[X]) *
            Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) =
        ∑ m ∈ partFinset a n, ∑ i : Fin (2 * a),
          if m i = 0 then 0 else
            (-1 : ℚ[X]) ^ partSize m * (partMult (Function.update m i (m i - 1)) : ℚ[X]) *
              Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [partMult_eq_sum_update hn hm, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : m i = 0 <;> simp [hi]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ i : Fin (2 * a), ∑ m ∈ partFinset a n,
          (if m i = 0 then (0 : ℚ[X]) else
            (-1 : ℚ[X]) ^ partSize m * (partMult (Function.update m i (m i - 1)) : ℚ[X]) *
              Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)) =
        ∑ i : Fin (2 * a), (-1 : ℚ[X]) ^ ((i : ℕ) + 1) *
          ∑ μ ∈ partFinset a (n - 1),
            (-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
              Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) +
                (Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X]))) (n - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g : (Fin (2 * a) → ℕ) → ℚ[X] := fun μ ↦
      (-1 : ℚ[X]) ^ ((i : ℕ) + 1) * ((-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
        Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) +
          (Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X]))) (n - 1))
    have hinner :
        ∑ m ∈ partFinset a n,
            (if m i = 0 then (0 : ℚ[X]) else
              (-1 : ℚ[X]) ^ partSize m * (partMult (Function.update m i (m i - 1)) : ℚ[X]) *
                Ring.choose ((partSize m : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)) =
          ∑ m ∈ partFinset a n, (if m i = 0 then 0 else g (Function.update m i (m i - 1))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hi : m i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, g]
        rw [← partSize_update_add_of_pos m hi, pow_add, Nat.cast_add,
          show ((partSize (Function.update m i (m i - 1)) : ℚ[X]) +
              (((i : ℕ) + 1 : ℕ) : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) =
            (partSize (Function.update m i (m i - 1)) : ℚ[X]) + (n : ℚ[X]) +
              (Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X])) by ring]
        ring
    rw [hinner, sum_partFinset_update hn i g, ← Finset.mul_sum]
  rw [h2]
  have hclaim2_shift : ∀ i : Fin (2 * a),
      ∑ μ ∈ partFinset a (n - 1),
          (-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
            Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) +
              (Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X]))) (n - 1) =
        ((a : ℚ[X]) ^ (n - 1)) := fun i ↦ by
    let p : ℚ[X] := Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X])
    have hsub := congrArg (Polynomial.compRingHom p) (claim2 a n ha)
    have hcomp :
        (Polynomial.compRingHom p)
          (∑ μ ∈ partFinset a (n - 1),
            (-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
              Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)) =
          ∑ μ ∈ partFinset a (n - 1),
            (-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
              Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) + p) (n - 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, Polynomial.coe_compRingHom]
      congr 1
      have hch := Ring.map_choose (Polynomial.compRingHom p)
        ((partSize μ : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1)
      simpa [Polynomial.coe_compRingHom] using hch
    rw [hcomp] at hsub
    simpa [p, map_pow, map_natCast] using hsub
  calc
    ∑ i : Fin (2 * a), (-1 : ℚ[X]) ^ ((i : ℕ) + 1) *
        ∑ μ ∈ partFinset a (n - 1),
          (-1 : ℚ[X]) ^ partSize μ * (partMult μ : ℚ[X]) *
            Ring.choose ((partSize μ : ℚ[X]) + (n : ℚ[X]) +
              (Polynomial.X + (((i : ℕ) + 1 : ℕ) : ℚ[X]))) (n - 1)
      = (∑ i : Fin (2 * a), (alternSign a i : ℚ[X])) * ((a : ℚ[X]) ^ (n - 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hclaim2_shift i, alternSign_cast]
    _ = 0 := by rw [sum_alternSign_eq_zero (R := ℚ[X]) a, zero_mul]

/-- Partition vanishing identity for `1 ≤ a` and `1 ≤ n`:
$$-\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n}{m_1, \dots, m_{2a}} \binom{|\lambda| + n}{|\lambda| + 1} = 0.$$ -/
theorem conj3_claim_star (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    -∑ m ∈ partFinset a n,
        (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
          (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) = 0 := by
  have h := congrArg (Polynomial.eval (0 : ℚ)) (claim1 a n ha hn)
  rw [eval_claim_sum, Polynomial.eval_zero] at h
  have hcongr :
      ∑ m ∈ partFinset a n,
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            Ring.choose ((partSize m : ℚ) + (n : ℚ) + 0) (n - 1) =
        ∑ m ∈ partFinset a n,
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [add_zero, show (partSize m : ℚ) + (n : ℚ) = ((partSize m + n : ℕ) : ℚ) by push_cast; ring,
      Ring.choose_natCast]
    congr 1
    rw [← Nat.choose_symm (by omega : n - 1 ≤ partSize m + n),
      show partSize m + n - (n - 1) = partSize m + 1 by omega]
  rw [hcongr] at h
  rw [h, neg_zero]

/-- Shifted partition evaluation identity for `1 ≤ a` and `1 ≤ n`:
$$\sum_{\substack{\mu \in \mathcal{P} \\ \ell(\mu) = n - 1 \\ \mu_1 \le 2a}}
    (-1)^{|\mu|} \binom{n - 1}{m_1, \dots, m_{2a}} \binom{|\mu| + 2a + n}{|\mu| + 2a + 1}
  = a^{n - 1}.$$ -/
theorem conj3_claim_star_star (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ m ∈ partFinset a (n - 1),
        (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
          (((partSize m + 2 * a + n).choose (partSize m + 2 * a + 1) : ℕ) : ℚ) =
      (a : ℚ) ^ (n - 1) := by
  have h := congrArg (Polynomial.eval (2 * a : ℚ)) (claim2 a n ha)
  rw [eval_claim_sum, Polynomial.eval_pow, Polynomial.eval_natCast] at h
  have hcongr :
      ∑ m ∈ partFinset a (n - 1),
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            Ring.choose ((partSize m : ℚ) + (n : ℚ) + (2 * a : ℚ)) (n - 1) =
        ∑ m ∈ partFinset a (n - 1),
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            (((partSize m + 2 * a + n).choose (partSize m + 2 * a + 1) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [show (partSize m : ℚ) + (n : ℚ) + (2 * (a : ℚ)) =
        ((partSize m + 2 * a + n : ℕ) : ℚ) by push_cast; ring, Ring.choose_natCast]
    congr 1
    rw [← Nat.choose_symm (by omega : n - 1 ≤ partSize m + 2 * a + n),
      show partSize m + 2 * a + n - (n - 1) = partSize m + 2 * a + 1 by omega]
  rw [hcongr] at h
  exact h

private lemma partSize_choose_div_rel {a n : ℕ} (hn : 1 ≤ n) (m : Fin (2 * a) → ℕ) :
    (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
        ((partSize m + n + 1 : ℕ) : ℚ) =
      (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) / (n : ℚ) := by
  have hnat : (partSize m + n + 1).choose (partSize m + 1) * n =
      (partSize m + n + 1) * (partSize m + n).choose (partSize m + 1) := by
    have hsym1 : (partSize m + n + 1).choose (partSize m + 1) = (partSize m + n + 1).choose n := by
      rw [← Nat.choose_symm (by omega : n ≤ partSize m + n + 1),
        show partSize m + n + 1 - n = partSize m + 1 by omega]
    have hsym2 : (partSize m + n).choose (partSize m + 1) = (partSize m + n).choose (n - 1) := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ partSize m + n),
        show partSize m + n - (n - 1) = partSize m + 1 by omega]
    rw [hsym1, hsym2]
    have hmul := Nat.add_one_mul_choose_eq (partSize m + n) (n - 1)
    rw [Nat.sub_add_cancel hn] at hmul
    exact hmul.symm
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  exact_mod_cast (by linarith : (partSize m + n + 1).choose (partSize m + 1) * n =
    (partSize m + n).choose (partSize m + 1) * (partSize m + n + 1))

private lemma conj3_claim_split_sum (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ m ∈ partFinset a n,
        (-1 : ℚ) ^ (1 + partSize m) *
          ((n - m ⟨2 * a - 1, by omega⟩ : ℕ) : ℚ) * (partMult m : ℚ) *
          (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
          ((partSize m + n + 1 : ℕ) : ℚ) =
      (-∑ m ∈ partFinset a n,
          (-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ)) +
        ∑ m ∈ partFinset a n,
          (if m ⟨2 * a - 1, by omega⟩ = 0 then (0 : ℚ) else
            (-1 : ℚ) ^ partSize m *
              (partMult (Function.update m ⟨2 * a - 1, by omega⟩
                (m ⟨2 * a - 1, by omega⟩ - 1)) : ℚ) *
              (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ)) := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ j : Fin (2 * a), m j = n := (Finset.mem_piAntidiag.mp hm).1
  have hm_le : m lastIdx ≤ n := by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
  have hd2 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (-1 : ℚ) ^ (1 + partSize m) = -((-1 : ℚ) ^ partSize m) := by
    rw [pow_add, pow_one]; ring
  have hl : (-1 : ℚ) ^ (1 + partSize m) * ((n - m lastIdx : ℕ) : ℚ) * (partMult m : ℚ) *
        (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
        ((partSize m + n + 1 : ℕ) : ℚ) =
      (-1 : ℚ) ^ (1 + partSize m) * ((n - m lastIdx : ℕ) : ℚ) * (partMult m : ℚ) *
        ((((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
          ((partSize m + n + 1 : ℕ) : ℚ)) := by ring
  by_cases hlast : m lastIdx = 0
  · change _ = _ + (if m lastIdx = 0 then (0 : ℚ) else _)
    rw [ite_eq_left hlast, add_zero, hl, partSize_choose_div_rel hn m, hlast, Nat.sub_zero, hpow]
    field_simp [hd2]
  · change _ = _ + (if m lastIdx = 0 then (0 : ℚ) else _)
    rw [ite_eq_right hlast]
    have hupd_q : (m lastIdx : ℚ) * (partMult m : ℚ) =
        (n : ℚ) * (partMult (Function.update m lastIdx (m lastIdx - 1)) : ℚ) := by
      exact_mod_cast partMult_update_mul_eq hm hlast
    rw [hl, partSize_choose_div_rel hn m, Nat.cast_sub hm_le, hpow]
    calc
      -((-1 : ℚ) ^ partSize m) * ((n : ℚ) - (m lastIdx : ℚ)) * (partMult m : ℚ) *
          ((((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) / (n : ℚ))
        = -((-1 : ℚ) ^ partSize m) * (n : ℚ) * (partMult m : ℚ) *
            ((((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) / (n : ℚ)) +
          (-1 : ℚ) ^ partSize m * ((m lastIdx : ℚ) * (partMult m : ℚ)) *
            ((((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) / (n : ℚ)) := by ring
      _ = -((-1 : ℚ) ^ partSize m * (partMult m : ℚ) *
            (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ)) +
          (-1 : ℚ) ^ partSize m *
            (partMult (Function.update m lastIdx (m lastIdx - 1)) : ℚ) *
            (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ) := by
          rw [hupd_q]; field_simp [hd2]

private lemma conj3_claim_reindex (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ m ∈ partFinset a n,
        (if m ⟨2 * a - 1, by omega⟩ = 0 then (0 : ℚ) else
          (-1 : ℚ) ^ partSize m *
            (partMult (Function.update m ⟨2 * a - 1, by omega⟩
              (m ⟨2 * a - 1, by omega⟩ - 1)) : ℚ) *
            (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ)) =
      ∑ μ ∈ partFinset a (n - 1),
        (-1 : ℚ) ^ partSize μ * (partMult μ : ℚ) *
          (((partSize μ + 2 * a + n).choose (partSize μ + 2 * a + 1) : ℕ) : ℚ) := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  let g : (Fin (2 * a) → ℕ) → ℚ := fun μ ↦
    (-1 : ℚ) ^ partSize μ * (partMult μ : ℚ) *
      (((partSize μ + 2 * a + n).choose (partSize μ + 2 * a + 1) : ℕ) : ℚ)
  have hinner :
      ∑ m ∈ partFinset a n,
          (if m lastIdx = 0 then (0 : ℚ) else
            (-1 : ℚ) ^ partSize m * (partMult (Function.update m lastIdx (m lastIdx - 1)) : ℚ) *
              (((partSize m + n).choose (partSize m + 1) : ℕ) : ℚ)) =
        ∑ m ∈ partFinset a n,
          (if m lastIdx = 0 then 0 else g (Function.update m lastIdx (m lastIdx - 1))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hlast : m lastIdx = 0
    · simp [hlast]
    · simp only [hlast, ↓reduceIte, g]
      have hps := partSize_update_add_of_pos m hlast
      rw [show ((lastIdx : ℕ) + 1) = 2 * a by dsimp [lastIdx]; omega] at hps
      have hneg :
          (-1 : ℚ) ^ partSize m =
            (-1 : ℚ) ^ partSize (Function.update m lastIdx (m lastIdx - 1)) := by
        rw [← hps, pow_add, pow_mul]; simp
      rw [hneg, ← hps]
  change ∑ m ∈ partFinset a n, (if m lastIdx = 0 then (0 : ℚ) else _) = _
  rw [hinner]
  exact sum_partFinset_update hn lastIdx g

/-- Partition multinomial sum identity for `1 ≤ a` and `1 ≤ n`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{1 + |\lambda|} \frac{(n - m_{2a}) \binom{n}{m_1, \dots, m_{2a}}
      \binom{|\lambda| + n + 1}{|\lambda| + 1}}{|\lambda| + n + 1}
  = a^{n - 1}.$$ -/
theorem conj3_claim (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ m ∈ partFinset a n,
        (-1 : ℚ) ^ (1 + partSize m) *
          ((n - m ⟨2 * a - 1, by omega⟩ : ℕ) : ℚ) * (partMult m : ℚ) *
          (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
          ((partSize m + n + 1 : ℕ) : ℚ) =
      (a : ℚ) ^ (n - 1) := by
  rw [conj3_claim_split_sum a n ha hn, conj3_claim_star a n ha hn, zero_add,
    conj3_claim_reindex a n ha hn, conj3_claim_star_star a n ha hn]

/-! ### Canonical Mathlib `Nat.Partition` bridge (`geode.tex:336–370`) -/

/-- The finite set of integer partitions `λ ∈ Nat.Partition N` (`N ≤ 2 * a * n`) of length
`ℓ(λ) = λ.parts.card = n` with every part bounded by `2 * a` (`geode.tex:336–338`). -/
@[expose] noncomputable def boundedPartitionFinset (a n : ℕ) : Finset (Σ N : ℕ, Nat.Partition N) :=
  (Finset.range (2 * a * n + 1)).sigma fun N ↦
    (Finset.univ : Finset (Nat.Partition N)).filter
      (fun p ↦ p.parts.card = n ∧ ∀ k ∈ p.parts, k ≤ 2 * a)

/-- Unfolding formula for `boundedPartitionFinset`. -/
theorem boundedPartitionFinset_def (a n : ℕ) :
    boundedPartitionFinset a n =
      (Finset.range (2 * a * n + 1)).sigma fun N ↦
        (Finset.univ : Finset (Nat.Partition N)).filter
          (fun p ↦ p.parts.card = n ∧ ∀ k ∈ p.parts, k ≤ 2 * a) := rfl

/-- Membership characterization for `boundedPartitionFinset`. -/
@[simp]
theorem mem_boundedPartitionFinset {a n : ℕ} {p : Σ N : ℕ, Nat.Partition N} :
    p ∈ boundedPartitionFinset a n ↔
      p.1 ≤ 2 * a * n ∧ p.2.parts.card = n ∧ ∀ k ∈ p.2.parts, k ≤ 2 * a := by
  simp [boundedPartitionFinset]

private lemma fst_le_of_parts_card_and_le {N a n : ℕ} (p : Nat.Partition N)
    (hcard : p.parts.card = n) (hle : ∀ k ∈ p.parts, k ≤ 2 * a) :
    N ≤ 2 * a * n := by
  calc
    N = p.parts.sum := p.parts_sum.symm
    _ ≤ p.parts.card • (2 * a) := Multiset.sum_le_card_nsmul p.parts (2 * a) hle
    _ = 2 * a * n := by rw [hcard, smul_eq_mul]; ring

private lemma multiset_card_eq_sum_count {M : ℕ} (s : Multiset ℕ)
    (hpos : ∀ k ∈ s, 0 < k) (hle : ∀ k ∈ s, k ≤ M) :
    s.card = ∑ i : Fin M, s.count ((i : ℕ) + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons k t ih =>
      have hk1 : 1 ≤ k := hpos k (Multiset.mem_cons_self k t)
      have hkM : k ≤ M := hle k (Multiset.mem_cons_self k t)
      let i₀ : Fin M := ⟨k - 1, by omega⟩
      have hiff : ∀ i : Fin M, ((i : ℕ) + 1 = k) ↔ i₀ = i := fun i ↦
        ⟨fun h ↦ Fin.ext (by dsimp [i₀]; omega), fun h ↦ by subst h; dsimp [i₀]; omega⟩
      have hsingle : (∑ i : Fin M, if i₀ = i then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [Multiset.card_cons, ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))]
      simp only [Multiset.count_cons, hiff]
      rw [Finset.sum_add_distrib, hsingle, add_comm]

private lemma multiset_sum_eq_sum_count {M : ℕ} (s : Multiset ℕ)
    (hpos : ∀ k ∈ s, 0 < k) (hle : ∀ k ∈ s, k ≤ M) :
    s.sum = ∑ i : Fin M, ((i : ℕ) + 1) * s.count ((i : ℕ) + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons k t ih =>
      have hk1 : 1 ≤ k := hpos k (Multiset.mem_cons_self k t)
      have hkM : k ≤ M := hle k (Multiset.mem_cons_self k t)
      let i₀ : Fin M := ⟨k - 1, by omega⟩
      have hiff : ∀ i : Fin M, ((i : ℕ) + 1 = k) ↔ i₀ = i := fun i ↦
        ⟨fun h ↦ Fin.ext (by dsimp [i₀]; omega), fun h ↦ by subst h; dsimp [i₀]; omega⟩
      have hsingle : (∑ i : Fin M, ((i : ℕ) + 1) * if i₀ = i then 1 else 0) = k := by
        rw [Finset.sum_eq_single i₀]
        · simp [show (i₀ : ℕ) + 1 = k by dsimp [i₀]; omega]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [Multiset.sum_cons, ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))]
      simp only [Multiset.count_cons, mul_add, hiff]
      rw [Finset.sum_add_distrib, hsingle, add_comm]

private def tupleToMultiset {a : ℕ} (m : Fin (2 * a) → ℕ) : Multiset ℕ :=
  ∑ i : Fin (2 * a), Multiset.replicate (m i) ((i : ℕ) + 1)

private lemma tupleToMultiset_sum {a : ℕ} (m : Fin (2 * a) → ℕ) :
    (tupleToMultiset m).sum = partSize m := by
  dsimp [tupleToMultiset, partSize]
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma tupleToMultiset_card {a : ℕ} (m : Fin (2 * a) → ℕ) :
    (tupleToMultiset m).card = ∑ i : Fin (2 * a), m i := by
  dsimp [tupleToMultiset]
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Multiset.card_replicate _ _

private lemma tupleToMultiset_bounds {a : ℕ} (m : Fin (2 * a) → ℕ) {k : ℕ}
    (hk : k ∈ tupleToMultiset m) : 0 < k ∧ k ≤ 2 * a := by
  dsimp [tupleToMultiset] at hk
  rcases Multiset.mem_sum.mp hk with ⟨i, _, hi⟩
  rw [Multiset.eq_of_mem_replicate hi]
  omega

private lemma tupleToMultiset_count_succ {a : ℕ} (m : Fin (2 * a) → ℕ) (i : Fin (2 * a)) :
    (tupleToMultiset m).count ((i : ℕ) + 1) = m i := by
  classical
  have hgen : ∀ s : Finset (Fin (2 * a)),
      (∑ j ∈ s, Multiset.replicate (m j) ((j : ℕ) + 1)).count ((i : ℕ) + 1) =
        if i ∈ s then m i else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Multiset.count_add, ih, Multiset.count_replicate]
        by_cases hji : j = i
        · subst hji; simp [hj]
        · have hji' : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hji
          simp [hji', Ne.symm hji]
  simpa [tupleToMultiset] using hgen Finset.univ

private lemma ofSums_tupleToMultiset_parts {a : ℕ} (m : Fin (2 * a) → ℕ) :
    (Nat.Partition.ofSums (partSize m) (tupleToMultiset m) (tupleToMultiset_sum m)).parts =
      tupleToMultiset m := by
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [Nat.Partition.count_ofSums_zero]
    exact (Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (tupleToMultiset_bounds m h).1).symm
  · exact Nat.Partition.count_ofSums_of_ne_zero (tupleToMultiset_sum m) hk

private lemma sigma_partition_ext {N₁ N₂ : ℕ} {p₁ : Nat.Partition N₁} {p₂ : Nat.Partition N₂}
    (hN : N₁ = N₂) (hp : p₁.parts = p₂.parts) :
    (⟨N₁, p₁⟩ : Σ N : ℕ, Nat.Partition N) = ⟨N₂, p₂⟩ := by
  subst hN
  congr 1
  exact Nat.Partition.ext hp

/-- Canonical bijection between bounded partitions `λ ∈ Nat.Partition N` with `ℓ(λ) = n` and
`λ₁ ≤ 2 * a` (`boundedPartitionFinset a n`) and multiplicity tuples `m ∈ partFinset a n`,
sending `p` to `fun i : Fin (2 * a) ↦ p.1.2.parts.count ((i : ℕ) + 1)` (`geode.tex:336–338`). -/
noncomputable def boundedPartitionEquiv (a n : ℕ) :
    { p // p ∈ boundedPartitionFinset a n } ≃ { m // m ∈ partFinset a n } where
  toFun p :=
    ⟨fun i : Fin (2 * a) ↦ p.1.2.parts.count ((i : ℕ) + 1), by
      have hp := mem_boundedPartitionFinset.mp p.2
      rw [partFinset_def, Finset.mem_piAntidiag]
      refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
      rw [← multiset_card_eq_sum_count p.1.2.parts (fun _ hk ↦ p.1.2.parts_pos hk) hp.2.2]
      exact hp.2.1⟩
  invFun m :=
    ⟨⟨partSize m.1,
        Nat.Partition.ofSums (partSize m.1) (tupleToMultiset m.1) (tupleToMultiset_sum m.1)⟩, by
      have hparts := ofSums_tupleToMultiset_parts m.1
      have hcard :
          (Nat.Partition.ofSums (partSize m.1) (tupleToMultiset m.1)
            (tupleToMultiset_sum m.1)).parts.card = n := by
        rw [hparts, tupleToMultiset_card, (Finset.mem_piAntidiag.mp m.2).1]
      have hle : ∀ k ∈ (Nat.Partition.ofSums (partSize m.1) (tupleToMultiset m.1)
          (tupleToMultiset_sum m.1)).parts, k ≤ 2 * a := by
        intro k hk; rw [hparts] at hk; exact (tupleToMultiset_bounds m.1 hk).2
      exact mem_boundedPartitionFinset.mpr
        ⟨fst_le_of_parts_card_and_le _ hcard hle, hcard, hle⟩⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨N, part⟩, hp_mem⟩
    have hp := mem_boundedPartitionFinset.mp hp_mem
    dsimp only at hp ⊢
    refine sigma_partition_ext ?_ ?_
    · rw [partSize_def,
        ← multiset_sum_eq_sum_count part.parts (fun _ hk ↦ part.parts_pos hk) hp.2.2,
        part.parts_sum]
    · rw [ofSums_tupleToMultiset_parts]
      ext k
      by_cases hk0 : k = 0
      · subst hk0
        rw [Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (tupleToMultiset_bounds _ h).1,
          Multiset.count_eq_zero.mpr fun h ↦ Nat.lt_irrefl 0 (part.parts_pos h)]
      · by_cases hk2a : k ≤ 2 * a
        · let i₀ : Fin (2 * a) := ⟨k - 1, by omega⟩
          have hi₀ : (i₀ : ℕ) + 1 = k := by dsimp [i₀]; omega
          rw [← hi₀, tupleToMultiset_count_succ]
        · rw [Multiset.count_eq_zero.mpr fun h ↦ hk2a (tupleToMultiset_bounds _ h).2,
            Multiset.count_eq_zero.mpr fun h ↦ hk2a (hp.2.2 k h)]
  right_inv m := by
    apply Subtype.ext
    ext i
    dsimp only
    rw [Nat.Partition.count_ofSums_of_ne_zero (tupleToMultiset_sum m.1) (by omega),
      tupleToMultiset_count_succ]

/-- Evaluation formula for `boundedPartitionEquiv`. -/
@[simp]
theorem boundedPartitionEquiv_apply (a n : ℕ) (p : { p // p ∈ boundedPartitionFinset a n })
    (i : Fin (2 * a)) :
    (boundedPartitionEquiv a n p).1 i = p.1.2.parts.count ((i : ℕ) + 1) := by
  simp [boundedPartitionEquiv]

/-- `boundedPartitionEquiv` preserves partition size $|\lambda|$ (`geode.tex:337`). -/
theorem boundedPartitionEquiv_fst (a n : ℕ) (p : { p // p ∈ boundedPartitionFinset a n }) :
    p.1.1 = partSize (boundedPartitionEquiv a n p).1 := by
  have hp := mem_boundedPartitionFinset.mp p.2
  rw [partSize_def]
  simp only [boundedPartitionEquiv_apply]
  rw [← multiset_sum_eq_sum_count p.1.2.parts (fun _ hk ↦ p.1.2.parts_pos hk) hp.2.2,
    p.1.2.parts_sum]

/-- `boundedPartitionEquiv` preserves the multinomial coefficient $\binom{n}{m_1,\dots,m_{2a}}$. -/
theorem boundedPartitionEquiv_multinomial (a n : ℕ)
    (p : { p // p ∈ boundedPartitionFinset a n }) :
    Nat.multinomial Finset.univ (fun i : Fin (2 * a) ↦ p.1.2.parts.count ((i : ℕ) + 1)) =
      partMult (boundedPartitionEquiv a n p).1 := by
  simp [boundedPartitionEquiv, partMult]

/-- Literal `Nat.Partition` form of Claim 2 (`geode.tex:368–370`) over $\mathbb{Q}[X]$ for `1 ≤ a`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n - 1 \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n - 1}{m_1, \dots, m_{2a}} \binom{|\lambda| + n + X}{n - 1}
  = a^{n - 1}.$$ -/
theorem claim2_partition (a n : ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ boundedPartitionFinset a (n - 1),
        (-1 : ℚ[X]) ^ p.1 *
          (Nat.multinomial Finset.univ
            (fun i : Fin (2 * a) ↦ p.2.parts.count ((i : ℕ) + 1)) : ℚ[X]) *
          Ring.choose ((p.1 : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) =
      ((a : ℚ[X]) ^ (n - 1)) := by
  rw [← Finset.sum_coe_sort (boundedPartitionFinset a (n - 1)),
    ← claim2 a n ha, ← Finset.sum_coe_sort (partFinset a (n - 1))]
  refine Finset.sum_equiv (boundedPartitionEquiv a (n - 1)) (fun _ ↦ by simp) fun p _ ↦ ?_
  simp only [boundedPartitionEquiv_fst a (n - 1) p, boundedPartitionEquiv_multinomial a (n - 1) p]

/-- Literal `Nat.Partition` form of Claim 1 (`geode.tex:363–365`) over $\mathbb{Q}[X]$ for
`1 ≤ a` and `1 ≤ n`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n}{m_1, \dots, m_{2a}} \binom{|\lambda| + n + X}{n - 1}
  = 0.$$ -/
theorem claim1_partition (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ p ∈ boundedPartitionFinset a n,
        (-1 : ℚ[X]) ^ p.1 *
          (Nat.multinomial Finset.univ
            (fun i : Fin (2 * a) ↦ p.2.parts.count ((i : ℕ) + 1)) : ℚ[X]) *
          Ring.choose ((p.1 : ℚ[X]) + (n : ℚ[X]) + Polynomial.X) (n - 1) = 0 := by
  rw [← Finset.sum_coe_sort (boundedPartitionFinset a n),
    ← claim1 a n ha hn, ← Finset.sum_coe_sort (partFinset a n)]
  refine Finset.sum_equiv (boundedPartitionEquiv a n) (fun _ ↦ by simp) fun p _ ↦ ?_
  simp only [boundedPartitionEquiv_fst a n p, boundedPartitionEquiv_multinomial a n p]

/-- Literal `Nat.Partition` form of `\eqref{conj3claim*}` (`geode.tex:347–349`) for `1 ≤ a` and
`1 ≤ n`:
$$-\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{|\lambda|} \binom{n}{m_1, \dots, m_{2a}} \binom{|\lambda| + n}{|\lambda| + 1} = 0.$$ -/
theorem conj3_claim_star_partition (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    -∑ p ∈ boundedPartitionFinset a n,
        (-1 : ℚ) ^ p.1 *
          (Nat.multinomial Finset.univ
            (fun i : Fin (2 * a) ↦ p.2.parts.count ((i : ℕ) + 1)) : ℚ) *
          (((p.1 + n).choose (p.1 + 1) : ℕ) : ℚ) = 0 := by
  rw [← conj3_claim_star a n ha hn]
  congr 1
  rw [← Finset.sum_coe_sort (boundedPartitionFinset a n),
    ← Finset.sum_coe_sort (partFinset a n)]
  refine Finset.sum_equiv (boundedPartitionEquiv a n) (fun _ ↦ by simp) fun p _ ↦ ?_
  simp only [boundedPartitionEquiv_fst a n p, boundedPartitionEquiv_multinomial a n p]

/-- Literal `Nat.Partition` form of `\eqref{conj3claim**}` (`geode.tex:350–351`) for `1 ≤ a` and
`1 ≤ n`:
$$\sum_{\substack{\mu \in \mathcal{P} \\ \ell(\mu) = n - 1 \\ \mu_1 \le 2a}}
    (-1)^{|\mu|} \binom{n - 1}{m_1, \dots, m_{2a}} \binom{|\mu| + 2a + n}{|\mu| + 2a + 1}
  = a^{n - 1}.$$ -/
theorem conj3_claim_star_star_partition (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ p ∈ boundedPartitionFinset a (n - 1),
        (-1 : ℚ) ^ p.1 *
          (Nat.multinomial Finset.univ
            (fun i : Fin (2 * a) ↦ p.2.parts.count ((i : ℕ) + 1)) : ℚ) *
          (((p.1 + 2 * a + n).choose (p.1 + 2 * a + 1) : ℕ) : ℚ) =
      (a : ℚ) ^ (n - 1) := by
  rw [← Finset.sum_coe_sort (boundedPartitionFinset a (n - 1)),
    ← conj3_claim_star_star a n ha hn, ← Finset.sum_coe_sort (partFinset a (n - 1))]
  refine Finset.sum_equiv (boundedPartitionEquiv a (n - 1)) (fun _ ↦ by simp) fun p _ ↦ ?_
  simp only [boundedPartitionEquiv_fst a (n - 1) p, boundedPartitionEquiv_multinomial a (n - 1) p]

/-- Literal `Nat.Partition` form of `\eqref{conj3claim}` (`geode.tex:338–342`) for `1 ≤ a` and
`1 ≤ n`:
$$\sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{1 + |\lambda|} \frac{(n - m_{2a}) \binom{n}{m_1, \dots, m_{2a}}
      \binom{|\lambda| + n + 1}{|\lambda| + 1}}{|\lambda| + n + 1}
  = a^{n - 1}.$$ -/
theorem conj3_claim_partition (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ p ∈ boundedPartitionFinset a n,
        (-1 : ℚ) ^ (1 + p.1) *
          ((n - p.2.parts.count (2 * a) : ℕ) : ℚ) *
          (Nat.multinomial Finset.univ
            (fun i : Fin (2 * a) ↦ p.2.parts.count ((i : ℕ) + 1)) : ℚ) *
          (((p.1 + n + 1).choose (p.1 + 1) : ℕ) : ℚ) /
          ((p.1 + n + 1 : ℕ) : ℚ) =
      (a : ℚ) ^ (n - 1) := by
  rw [← Finset.sum_coe_sort (boundedPartitionFinset a n),
    ← conj3_claim a n ha hn, ← Finset.sum_coe_sort (partFinset a n)]
  refine Finset.sum_equiv (boundedPartitionEquiv a n) (fun _ ↦ by simp) fun p _ ↦ ?_
  have h2a : ((⟨2 * a - 1, by omega⟩ : Fin (2 * a)) : ℕ) + 1 = 2 * a := by simp; omega
  have hm2a : p.1.2.parts.count (2 * a) =
      (boundedPartitionEquiv a n p).1 ⟨2 * a - 1, by omega⟩ := by
    rw [boundedPartitionEquiv_apply, h2a]
  simp only [boundedPartitionEquiv_fst a n p, boundedPartitionEquiv_multinomial a n p, hm2a]

end Papers.arxiv_2506_17862
