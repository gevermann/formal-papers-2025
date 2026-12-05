module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan and Shubh N. Singh,
"On prime coprime graphs of certain finite groups", arXiv:2507.15993 (v1),
https://arxiv.org/abs/2507.15993v1 (DOI: 10.22049/cco.2026.30921.2661).
Original paper copyright (c) 2025 Ravi Ranjan and Shubh N. Singh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2507_15993/README.md.
-/

public import Papers.arxiv_2507_15993.Preliminaries

/-!
# Vertex Degrees in Prime Coprime Graphs of Cyclic, Dihedral, and Dicyclic Groups

This module formalizes Section 6 (*Vertex Degree*) of Ravi Ranjan and Shubh N. Singh,
*"On prime coprime graphs of certain finite groups"*, `arXiv:2507.15993v1`:

1. **Dominating-set vertex degrees and equal-order invariance**:
   - Every `g ∈ Group.primeCoprimeDomSet G` of a finite group `G` has degree `Fintype.card G - 1`.
   - Equal-order elements of `Multiplicative (ZMod n)` (`n ≠ 0`) have equal degree.
2. **Divisor-sum identities for Euler's totient function**:
   - Indexed canonical-factorization identity expressing `∑ d ∈ n.divisors, d.totient` as
     `∑ a ∈ {0, 1}^k, ∏ i, (p i ^ α i - 1) ^ a i`, plus its `n.primeFactors.powerset` form.
3. **Composite-order vertex degrees in `Group.primeCoprimeGraph (Multiplicative (ZMod n))`**:
   - Exact binary-indicator sum over `Δ` under `n = ∏ i, p i ^ α i`, plus its intrinsic
     `n.primeFactors.powerset` counterpart.
4. **Composite-order vertex degrees in `Group.primeCoprimeGraph (DihedralGroup n)`**:
   - Rotation degree formula adding `n`, and identification of composite-order elements as
     rotations.
5. **Vertex degrees in `Group.primeCoprimeGraph (QuaternionGroup n)` and odd-`n` repair**:
   - Exact degree formulas for `QuaternionGroup.a i`, `QuaternionGroup.xa i`, even `n`, and
     arbitrary `n ≠ 0`, plus a counterexample on `QuaternionGroup 3` for the odd-`n`, `4 ∣ d` case.

## Main declarations

- `degree_primeCoprimeGraph_of_mem_domSet`, `degree_primeCoprimeGraph_zmod_eq_of_orderOf_eq`.
- `sum_divisors_totient_eq_sum_indicator_prod`,
  `sum_divisors_totient_eq_sum_powerset_primeFactors`.
- `degree_primeCoprimeGraph_zmod_of_factorization`, `degree_primeCoprimeGraph_zmod_of_composite`.
- `degree_primeCoprimeGraph_dihedral_r`, `degree_primeCoprimeGraph_dihedral_of_composite_order`.
- `degree_primeCoprimeGraph_quaternion_a`,
  `degree_primeCoprimeGraph_quaternion_xa`,
  `degree_primeCoprimeGraph_quaternion_of_even`,
  `degree_primeCoprimeGraph_quaternion`,
  `counterexample_degree_quaternion_three_xa`.

## Source correspondence

Corresponds to Section 6 (`Vertex Degree`, lines 965–1070) of
`arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`):
- Dominating-set vertex degree (line 967): `degree_primeCoprimeGraph_of_mem_domSet`.
- `\label{Le_sum_phi(d)}` (lines 981–1001): `sum_divisors_totient_eq_sum_indicator_prod`,
  `sum_divisors_totient_eq_sum_powerset_primeFactors`.
- `\label{th_vert_deg_Zn}` (lines 1006–1041): `degree_primeCoprimeGraph_zmod_of_factorization`,
  `degree_primeCoprimeGraph_zmod_of_composite`.
- Dihedral composite-order vertex degree (lines 1045–1053):
  `degree_primeCoprimeGraph_dihedral_r`, `degree_primeCoprimeGraph_dihedral_of_composite_order`.
- Dicyclic composite-order vertex degree (lines 1058–1069):
  `degree_primeCoprimeGraph_quaternion_a`,
  `degree_primeCoprimeGraph_quaternion_xa`,
  `degree_primeCoprimeGraph_quaternion_of_even`,
  `degree_primeCoprimeGraph_quaternion`,
  `counterexample_degree_quaternion_three_xa`.

## Formalization Notes

In `arXiv:2507.15993v1`, Section 6, lines 1058–1069, the displayed formula for the degree of an
element `x` of composite order `d` in the dicyclic group `Q_n` (`n ≥ 2`) writes
`deg_{Θ(Q_n)}(x) = deg_{Θ(Z_{2n})}(x)` whenever `4 ∣ d`:
- For elements `x ∈ ⟨a⟩` (`QuaternionGroup.a i`), `d ∣ 2n` always holds and the formula holds for
  every `n ≠ 0` (`degree_primeCoprimeGraph_quaternion_a`).
- When `n` is even, `4 ∣ 2n`, so `Z_{2n}` contains elements `y` of order `4` and every coset
  element `x ∈ Q_n \ ⟨a⟩` has degree `deg_{Θ(Z_{2n})}(y)`
  (`degree_primeCoprimeGraph_quaternion_of_even`).
- When `n` is odd (`n ≥ 3`), `4 ∤ 2n`: no element of `Z_{2n}` has order `4`, and every coset
  element `x ∈ Q_n \ ⟨a⟩` has composite order `d = 4` (`4 ∣ d`) and degree `2n` in `Θ(Q_n)`,
  exceeding `deg_{Θ(Z_{2n})}(y) ≤ 2n - 1` for every `y ∈ Z_{2n}`. This statement discrepancy for
  odd `n` is witnessed on `QuaternionGroup 3` (`3 ≥ 2`) by
  `counterexample_degree_quaternion_three_xa` and resolved across all `n ≠ 0` by
  `degree_primeCoprimeGraph_quaternion_xa` and `degree_primeCoprimeGraph_quaternion`.
-/

public section

namespace Papers.arxiv_2507_15993

/-! ### 1. Dominating-Set Vertex Degrees and Equal-Order Degree Invariance -/

/-- Every element of `Group.primeCoprimeDomSet G` has degree `Fintype.card G - 1` in
`Group.primeCoprimeGraph G`. -/
theorem degree_primeCoprimeGraph_of_mem_domSet {G : Type*} [_root_.Group G] [Fintype G]
    [DecidableEq G] {g : G} (hg : g ∈ Group.primeCoprimeDomSet G) :
    (Group.primeCoprimeGraph G).degree g = Fintype.card G - 1 := by
  have huniv := (Group.isUniversal_primeCoprimeGraph_iff g).mpr hg
  have hnb : (Group.primeCoprimeGraph G).neighborFinset g = Finset.univ.erase g := by
    ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hadj ↦ hadj.ne', fun hne ↦ huniv hne.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ]

private lemma neighborFinset_primeCoprimeGraph_of_notMem_domSet {G : Type*} [_root_.Group G]
    [Fintype G] [DecidableEq G] {g : G} (hg : g ∉ Group.primeCoprimeDomSet G) :
    (Group.primeCoprimeGraph G).neighborFinset g =
      Finset.univ.filter (fun y : G ↦
        Nat.gcd (orderOf g) (orderOf y) = 1 ∨ (Nat.gcd (orderOf g) (orderOf y)).Prime) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Group.primeCoprimeGraph_adj,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨fun heq ↦ hg (by simpa [← heq] using h), h⟩⟩

/-- Elements of equal order in `Multiplicative (ZMod n)` (`n ≠ 0`) have equal degree in
`Group.primeCoprimeGraph (Multiplicative (ZMod n))`. -/
theorem degree_primeCoprimeGraph_zmod_eq_of_orderOf_eq {n : ℕ} [NeZero n]
    {x y : Multiplicative (ZMod n)} (hxy : orderOf x = orderOf y) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree x =
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree y := by
  classical
  by_cases hx : x ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod n))
  · have hy : y ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
      simpa [Group.mem_primeCoprimeDomSet_iff, ← hxy] using hx
    rw [degree_primeCoprimeGraph_of_mem_domSet hx, degree_primeCoprimeGraph_of_mem_domSet hy]
  · have hy : y ∉ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
      simpa [Group.mem_primeCoprimeDomSet_iff, ← hxy] using hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      neighborFinset_primeCoprimeGraph_of_notMem_domSet hx,
      neighborFinset_primeCoprimeGraph_of_notMem_domSet hy]
    simp only [hxy]

/-! ### 2. Divisor-Sum Identities for Euler's Totient Function -/

private lemma sum_Icc_one_totient_prime_pow {p γ : ℕ} (hp : p.Prime) :
    ∑ m ∈ Finset.Icc 1 γ, (p ^ m).totient = p ^ γ - 1 := by
  have hsum := Nat.sum_totient (p ^ γ)
  rw [Nat.divisors_prime_pow hp γ, Finset.sum_map] at hsum
  have hrange : Finset.range (γ + 1) = insert 0 (Finset.Icc 1 γ) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hsum
  simpa [Function.Embedding.coeFn_mk] using Nat.eq_sub_of_add_eq' hsum

private lemma finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finsupp.add_apply, ih, Finset.sum_insert hnot]

private lemma factorization_prod_prime_pow_at {k : ℕ} {p c : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (i : Fin k) :
    (∏ j : Fin k, p j ^ c j).factorization (p i) = c i := by
  rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (c j) (hp j).ne_zero),
    finsupp_finset_sum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hp i).factorization_self, mul_one]
  · intro j _ hji
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd
        ((Nat.Prime.dvd_iff_eq (hp j) (hp i).ne_one).not.mpr fun h ↦ hji (hp_inj h)), mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private lemma factorization_prod_prime_pow_eq_zero {k q : ℕ} {p c : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, q ≠ p i) :
    (∏ j : Fin k, p j ^ c j).factorization q = 0 := by
  rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (c j) (hp j).ne_zero),
    finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hqp : q.Prime
  · rw [Nat.factorization_eq_zero_of_not_dvd
      ((Nat.Prime.dvd_iff_eq (hp j) hqp.ne_one).not.mpr fun h ↦ hq j h.symm), mul_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime (p j) hqp, mul_zero]

private lemma eq_prod_factorization_of_dvd {k n d : ℕ} {p α : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hfac : n = ∏ i, p i ^ α i)
    (hd_ne : d ≠ 0) (hd : d ∣ n) :
    (∀ i, d.factorization (p i) ≤ α i) ∧ d = ∏ i, p i ^ d.factorization (p i) := by
  have hn_ne : n ≠ 0 :=
    hfac ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hp i).ne_zero
  have hle_all := (Nat.factorization_prime_le_iff_dvd hd_ne hn_ne).mpr hd
  have hle : ∀ i, d.factorization (p i) ≤ α i := fun i ↦ by
    have hi := hle_all (p i) (hp i)
    rwa [hfac, factorization_prod_prime_pow_at hp_inj hp i] at hi
  refine ⟨hle, Nat.eq_of_factorization_eq hd_ne
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero) fun q ↦ ?_⟩
  by_cases hq_mem : ∃ i, q = p i
  · obtain ⟨i, rfl⟩ := hq_mem
    exact (factorization_prod_prime_pow_at (c := fun j ↦ d.factorization (p j)) hp_inj hp i).symm
  · push Not at hq_mem
    rw [factorization_prod_prime_pow_eq_zero hp hq_mem]
    by_cases hqp : q.Prime
    · have hle_q := hle_all q hqp
      rw [hfac, factorization_prod_prime_pow_eq_zero hp hq_mem] at hle_q
      exact Nat.le_zero.mp hle_q
    · exact Nat.factorization_eq_zero_of_not_prime d hqp

private lemma totient_prod_prime_pow {k : ℕ} {p c : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    (∏ i : Fin k, p i ^ c i).totient = ∏ i : Fin k, (p i ^ c i).totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hcop : (p 0 ^ c 0).Coprime (∏ j : Fin k, p j.succ ^ c j.succ) :=
      Finset.prod_induction _ (fun m ↦ (p 0 ^ c 0).Coprime m) (fun _ _ ↦ Nat.Coprime.mul_right)
        (Nat.coprime_one_right _) fun j _ ↦ Nat.Coprime.pow (c 0) (c j.succ)
          ((Nat.coprime_primes (hp 0) (hp j.succ)).mpr fun h ↦ Fin.succ_ne_zero j (hp_inj h.symm))
    rw [Nat.totient_mul hcop, ih (p := fun j ↦ p j.succ) (c := fun j ↦ c j.succ)
      (hp_inj.comp (Fin.succ_injective k)) (fun j ↦ hp j.succ)]

private lemma sum_piFinset_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → ℕ) :
    ∑ x ∈ Fintype.piFinset t, ∏ i, f i (x i) = ∏ i, ∑ j ∈ t i, f i j :=
  (Finset.prod_univ_sum t f).symm

private lemma sum_divisors_filter_totient_eq {k n : ℕ} {p α : Fin k → ℕ}
    (hn_pos : 0 < n) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hfac : n = ∏ i, p i ^ α i) (P : ℕ → Prop) [DecidablePred P] :
    ∑ d ∈ n.divisors.filter P, d.totient =
      ∑ c ∈ (Fintype.piFinset fun i : Fin k ↦ Finset.Icc 0 (α i)).filter
        (fun c ↦ P (∏ i, p i ^ c i)), ∏ i : Fin k, (p i ^ c i).totient := by
  refine Finset.sum_bij (fun d _ i ↦ d.factorization (p i)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨hle, hprod⟩ := eq_prod_factorization_of_dvd hp_inj hp hfac
      (Nat.pos_of_dvd_of_pos hd.1.1 hn_pos).ne' hd.1.1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle i⟩, hprod ▸ hd.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    rw [(eq_prod_factorization_of_dvd hp_inj hp hfac
        (Nat.pos_of_dvd_of_pos hd₁.1.1 hn_pos).ne' hd₁.1.1).2,
      (eq_prod_factorization_of_dvd hp_inj hp hfac
        (Nat.pos_of_dvd_of_pos hd₂.1.1 hn_pos).ne' hd₂.1.1).2]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [congrFun heq i]
  · intro c hc
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
    exact ⟨∏ i, p i ^ c i, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac ▸
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
        Nat.pow_dvd_pow (p i) (Finset.mem_Icc.mp (hc.1 i)).2, hn_pos.ne'⟩, hc.2⟩,
      funext (factorization_prod_prime_pow_at hp_inj hp)⟩
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    conv_lhs => rw [(eq_prod_factorization_of_dvd hp_inj hp hfac
      (Nat.pos_of_dvd_of_pos hd.1.1 hn_pos).ne' hd.1.1).2]
    exact totient_prod_prime_pow hp_inj hp

/-- Indexed canonical-factorization form of the divisor-sum identity for Euler's totient function:
for an integer `n > 1` with canonical factorization `n = ∏ i, p i ^ α i`, the divisor sum
`∑ d ∈ n.divisors, d.totient` equals the sum over `a ∈ {0, 1}^k` of `∏ i, (p i ^ α i - 1) ^ a i`. -/
theorem sum_divisors_totient_eq_sum_indicator_prod {k n : ℕ} {p α : Fin k → ℕ}
    (hn : 1 < n) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hα : ∀ i, 0 < α i) (hfac : n = ∏ i, p i ^ α i) :
    ∑ d ∈ n.divisors, d.totient =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ ({0, 1} : Finset ℕ)),
        ∏ i : Fin k, (p i ^ α i - 1) ^ a i := by
  have hfilter : n.divisors.filter (fun _ ↦ True) = n.divisors :=
    Finset.filter_true_of_mem fun _ _ ↦ trivial
  have hc_true : (Fintype.piFinset fun i : Fin k ↦ Finset.Icc 0 (α i)).filter (fun _ ↦ True) =
      Fintype.piFinset fun i : Fin k ↦ Finset.Icc 0 (α i) :=
    Finset.filter_true_of_mem fun _ _ ↦ trivial
  rw [← hfilter, sum_divisors_filter_totient_eq (Nat.zero_lt_of_lt hn) hp_inj hp hfac, hc_true,
    sum_piFinset_prod (fun i : Fin k ↦ Finset.Icc 0 (α i)) (fun i m ↦ (p i ^ m).totient),
    sum_piFinset_prod (fun _ : Fin k ↦ ({0, 1} : Finset ℕ)) (fun i b ↦ (p i ^ α i - 1) ^ b)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsplit : Finset.Icc 0 (α i) = insert 0 (Finset.Icc 1 (α i)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hge : 1 ≤ p i ^ α i :=
    Nat.le_trans (Nat.succ_le_of_lt (hα i)) (Nat.lt_pow_self (hp i).one_lt).le
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, Nat.totient_one,
    sum_Icc_one_totient_prime_pow (hp i), Finset.sum_pair zero_ne_one, pow_zero, pow_one,
    Nat.add_sub_of_le hge]

/-- Intrinsic `n.primeFactors` form of the divisor-sum identity for Euler's totient function:
for every nonzero natural number `n`, `∑ d ∈ n.divisors, d.totient` equals
`∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (p ^ n.factorization p - 1)`. -/
theorem sum_divisors_totient_eq_sum_powerset_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d.totient =
      ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (p ^ n.factorization p - 1) := by
  rw [Nat.sum_totient, ← Finset.prod_add_one]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  exact Finset.prod_congr rfl fun p hp ↦
    (Nat.sub_add_cancel (Nat.one_le_pow _ p (Nat.prime_of_mem_primeFactors hp).pos)).symm

/-! ### 3. Composite-Order Vertex Degrees in `Θ(Z_n)` -/

private lemma degree_primeCoprimeGraph_zmod_eq_sum_divisors {n : ℕ} [NeZero n]
    {x : Multiplicative (ZMod n)}
    (hx : x ∉ Group.primeCoprimeDomSet (Multiplicative (ZMod n))) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree x =
      ∑ d ∈ n.divisors.filter
        (fun d ↦ Nat.gcd (orderOf x) d = 1 ∨ (Nat.gcd (orderOf x) d).Prime), d.totient := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_primeCoprimeGraph_of_notMem_domSet hx]
  let S := n.divisors.filter (fun d ↦ Nat.gcd (orderOf x) d = 1 ∨ (Nat.gcd (orderOf x) d).Prime)
  have hpart : Finset.univ.filter (fun y : Multiplicative (ZMod n) ↦
      Nat.gcd (orderOf x) (orderOf y) = 1 ∨ (Nat.gcd (orderOf x) (orderOf y)).Prime) =
      S.biUnion (fun d ↦ Finset.univ.filter (fun y : Multiplicative (ZMod n) ↦ orderOf y = d)) := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨orderOf y, ⟨⟨Group.orderOf_multiplicative_zmod_dvd y, NeZero.ne n⟩, h⟩, rfl⟩,
      fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
  have hdisj : (S : Set ℕ).PairwiseDisjoint
      (fun d ↦ Finset.univ.filter (fun y : Multiplicative (ZMod n) ↦ orderOf y = d)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  have hset : (Finset.univ.filter (fun y : Multiplicative (ZMod n) ↦ orderOf y = d) :
      Set (Multiplicative (ZMod n))) = {y : Multiplicative (ZMod n) | orderOf y = d} := by
    ext y; simp
  rw [← Set.ncard_coe_finset, hset,
    Group.ncard_orderSlice_multiplicative_zmod (Nat.pos_of_dvd_of_pos hd.1.1 (NeZero.pos n)) hd.1.1]

private lemma gcd_prod_prime_pow {k : ℕ} {p β c : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    Nat.gcd (∏ i, p i ^ β i) (∏ i, p i ^ c i) = ∏ i, p i ^ min (β i) (c i) := by
  have hb_ne : (∏ i, p i ^ β i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (β i) (hp i).ne_zero
  have hc_ne : (∏ i, p i ^ c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (c i) (hp i).ne_zero
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hb_ne)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero) fun q ↦ ?_
  rw [Nat.factorization_gcd hb_ne hc_ne, Finsupp.inf_apply]
  by_cases hq_mem : ∃ i, q = p i
  · obtain ⟨i, rfl⟩ := hq_mem; simp [factorization_prod_prime_pow_at hp_inj hp i]
  · push Not at hq_mem; simp [factorization_prod_prime_pow_eq_zero hp hq_mem]

private lemma prod_prime_pow_eq_one_or_prime_iff {k : ℕ} {p m : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    (∏ i, p i ^ m i) = 1 ∨ (∏ i, p i ^ m i).Prime ↔
      (∀ i, m i ≤ 1) ∧ (Finset.univ.filter (fun i : Fin k ↦ 1 ≤ m i)).card ≤ 1 := by
  let S := Finset.univ.filter (fun i : Fin k ↦ 1 ≤ m i)
  change (∏ i, p i ^ m i) = 1 ∨ (∏ i, p i ^ m i).Prime ↔ (∀ i, m i ≤ 1) ∧ S.card ≤ 1
  constructor
  · rintro (h1 | hprime)
    · have hm0 : ∀ i, m i = 0 := fun i ↦ by
        have hfi := factorization_prod_prime_pow_at (c := m) hp_inj hp i
        rw [h1, Nat.factorization_one, Finsupp.zero_apply] at hfi; exact hfi.symm
      have hS0 : S = ∅ := by ext i; simp [S, hm0 i]
      exact ⟨fun i ↦ by rw [hm0 i]; omega, by simp [hS0]⟩
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀, p i₀ = ∏ i, p i ^ m i := by
        by_contra hnone; push Not at hnone
        have hself := hprime.factorization_self
        rw [factorization_prod_prime_pow_eq_zero hp (fun i h ↦ hnone i h.symm)] at hself
        exact zero_ne_one hself
      have hm_eq : ∀ i, m i = if i = i₀ then 1 else 0 := fun i ↦ by
        have hfi := factorization_prod_prime_pow_at (c := m) hp_inj hp i
        rw [← hi₀] at hfi
        split_ifs with h
        · subst h; simpa [(hp i).factorization_self] using hfi.symm
        · have hndvd : ¬ p i ∣ p i₀ :=
            (Nat.Prime.dvd_iff_eq (hp i₀) (hp i).ne_one).not.mpr fun heq ↦ h (hp_inj heq.symm)
          simpa [Nat.factorization_eq_zero_of_not_dvd hndvd] using hfi.symm
      have hS_sub : S ⊆ {i₀} := fun i hi ↦ Finset.mem_singleton.mpr <| by
        have h1 : 1 ≤ m i := (Finset.mem_filter.mp hi).2
        rw [hm_eq i] at h1; by_contra hne; simp [hne] at h1
      exact ⟨fun i ↦ by rw [hm_eq i]; split_ifs <;> omega,
        le_trans (Finset.card_le_card hS_sub) (by simp)⟩
  · rintro ⟨hle1, hcard⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · left
      rw [Finset.card_eq_zero] at h0
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : ¬ 1 ≤ m i := fun h ↦
        Finset.notMem_empty i (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hm0 : m i = 0 := by omega
      simp [hm0]
    · right
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hi₀_mem : i₀ ∈ S := hi₀ ▸ Finset.mem_singleton_self i₀
      have hm_i₀ : m i₀ = 1 := le_antisymm (hle1 i₀) (Finset.mem_filter.mp hi₀_mem).2
      have hP_eq : (∏ i, p i ^ m i) = p i₀ := by
        rw [Finset.prod_eq_single i₀]
        · rw [hm_i₀, pow_one]
        · intro j _ hji
          have hj_not : j ∉ S := fun hj ↦ hji (Finset.mem_singleton.mp (hi₀ ▸ hj))
          have hmj : m j = 0 := by
            have : ¬ 1 ≤ m j := fun h ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            omega
          rw [hmj, pow_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))
      exact hP_eq ▸ hp i₀

/-- Composite-order vertex degree in `Group.primeCoprimeGraph (Multiplicative (ZMod n))` with
respect to an indexed canonical factorization `n = ∏ i, p i ^ α i`: for an element
`x : Multiplicative (ZMod n)` of composite order `∏ i, p i ^ β i` (so `n` is composite), the
degree of `x` equals `∑ a ∈ Δ, ∏ i, (p i ^ γ i - 1) ^ a i`, where `γ i = 1` if `2 ≤ β i` and
`γ i = α i` otherwise, and `Δ` ranges over `a ∈ {0, 1}^k` with
`∑ j ∈ {j | 1 ≤ β j}, a j ≤ 1`. -/
theorem degree_primeCoprimeGraph_zmod_of_factorization {k n : ℕ} [NeZero n]
    {p α β : Fin k → ℕ} {x : Multiplicative (ZMod n)}
    (hp_inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hα : ∀ i, 0 < α i) (hfac : n = ∏ i, p i ^ α i)
    (hx_comp : 1 < orderOf x ∧ ¬ (orderOf x).Prime)
    (hx_ord : orderOf x = ∏ i, p i ^ β i) :
    let γ : Fin k → ℕ := fun i ↦ if 2 ≤ β i then 1 else α i
    let Δ : Finset (Fin k → ℕ) :=
      (Fintype.piFinset fun _ : Fin k ↦ ({0, 1} : Finset ℕ)).filter
        (fun a ↦ (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ 1 ≤ β j), a j) ≤ 1)
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree x =
      ∑ a ∈ Δ, ∏ i : Fin k, (p i ^ γ i - 1) ^ a i := by
  intro γ Δ
  have hx_not_dom : x ∉ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) :=
    fun h ↦ (Group.mem_primeCoprimeDomSet_iff.mp h).elim (ne_of_gt hx_comp.1) hx_comp.2
  have hγ_le_α : ∀ i, γ i ≤ α i := fun i ↦ by
    dsimp only [γ]; split_ifs
    · exact Nat.succ_le_of_lt (hα i)
    · exact le_rfl
  rw [degree_primeCoprimeGraph_zmod_eq_sum_divisors hx_not_dom,
    sum_divisors_filter_totient_eq (NeZero.pos n) hp_inj hp hfac]
  let supp : (Fin k → ℕ) → (Fin k → ℕ) := fun c i ↦ if c i = 0 then 0 else 1
  let validC := (Fintype.piFinset fun i : Fin k ↦ Finset.Icc 0 (α i)).filter
    (fun c ↦ Nat.gcd (orderOf x) (∏ i, p i ^ c i) = 1 ∨
      (Nat.gcd (orderOf x) (∏ i, p i ^ c i)).Prime)
  change ∑ c ∈ validC, ∏ i : Fin k, (p i ^ c i).totient =
    ∑ a ∈ Δ, ∏ i : Fin k, (p i ^ γ i - 1) ^ a i
  have hmem_validC : ∀ c : Fin k → ℕ, c ∈ validC ↔ (∀ i, c i ≤ γ i) ∧ supp c ∈ Δ := by
    intro c
    simp only [validC, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, zero_le, true_and,
      hx_ord, gcd_prod_prime_pow hp_inj hp, prod_prime_pow_eq_one_or_prime_iff hp_inj hp]
    have hcard_eq : (Finset.univ.filter (fun i : Fin k ↦ 1 ≤ min (β i) (c i))).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ 1 ≤ β j), supp c j := by
      have hsub : Finset.univ.filter (fun i : Fin k ↦ 1 ≤ min (β i) (c i)) =
          (Finset.univ.filter (fun j : Fin k ↦ 1 ≤ β j)).filter (fun j ↦ supp c j = 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp, le_inf_iff]
        by_cases h0 : c j = 0
        · simp [h0]
        · simp [h0]; omega
      rw [hsub, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : c j = 0 <;> simp [supp, h0]
    rw [hcard_eq]
    refine ⟨fun ⟨hcα, hmin, hsum⟩ ↦ ⟨fun i ↦ ?_,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hsum⟩⟩,
      fun ⟨hcγ, haΔ⟩ ↦ ⟨fun i ↦ (hcγ i).trans (hγ_le_α i), fun i ↦ ?_,
        (Finset.mem_filter.mp haΔ).2⟩⟩
    · have hci := hcα i; have hmi := hmin i; dsimp only [γ]; split_ifs <;> omega
    · by_cases h0 : c i = 0 <;> simp [supp, h0]
    · have hci := hcγ i; dsimp only [γ] at hci; split_ifs at hci <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun c hc ↦ ((hmem_validC c).mp hc).2)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pi : ∀ i, a i = 0 ∨ a i = 1 := fun i ↦ by
    simpa using (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) i
  let fibSet : Fin k → Finset ℕ := fun i ↦ if a i = 0 then {0} else Finset.Icc 1 (γ i)
  have hfib : validC.filter (fun c ↦ supp c = a) = Fintype.piFinset fibSet := by
    ext c
    rw [Finset.mem_filter, hmem_validC, Fintype.mem_piFinset]
    refine ⟨?_, fun hfib_c ↦ ?_⟩
    · rintro ⟨⟨hcγ, _⟩, rfl⟩ i
      by_cases h0 : c i = 0
      · simp [fibSet, supp, h0]
      · simp [fibSet, supp, h0, Nat.one_le_iff_ne_zero.mpr h0, hcγ i]
    · have hsupp_eq : supp c = a := funext fun i ↦ by
        have hi := hfib_c i
        rcases ha_pi i with ha0 | ha1
        · simp only [fibSet, ha0, ↓reduceIte, Finset.mem_singleton] at hi; simp [supp, hi, ha0]
        · simp only [fibSet, ha1, one_ne_zero, ↓reduceIte, Finset.mem_Icc] at hi
          have hne : c i ≠ 0 := by omega
          simp [supp, hne, ha1]
      refine ⟨⟨fun i ↦ ?_, hsupp_eq ▸ ha⟩, hsupp_eq⟩
      have hi := hfib_c i
      rcases ha_pi i with ha0 | ha1
      · simp only [fibSet, ha0, ↓reduceIte, Finset.mem_singleton] at hi; omega
      · simp only [fibSet, ha1, one_ne_zero, ↓reduceIte, Finset.mem_Icc] at hi; exact hi.2
  rw [hfib, sum_piFinset_prod fibSet (fun i m ↦ (p i ^ m).totient)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases ha_pi i with ha0 | ha1
  · simp [fibSet, ha0]
  · simp only [fibSet, ha1, one_ne_zero, ↓reduceIte, pow_one]
    exact sum_Icc_one_totient_prime_pow (hp i)

/-- Intrinsic `n.primeFactors` formula for composite-order vertex degrees in
`Group.primeCoprimeGraph (Multiplicative (ZMod n))`: for `n ≠ 0` and any element
`x ∈ Group.primeCoprimeNonDomSet (Multiplicative (ZMod n))`, the degree of `x` equals the sum
over subsets `S ⊆ n.primeFactors` containing at most one prime divisor of `orderOf x` of
`∏ p ∈ S, (p ^ (if 2 ≤ (orderOf x).factorization p then 1 else n.factorization p) - 1)`. -/
theorem degree_primeCoprimeGraph_zmod_of_composite {n : ℕ} [NeZero n]
    {x : Multiplicative (ZMod n)}
    (hx : x ∈ Group.primeCoprimeNonDomSet (Multiplicative (ZMod n))) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree x =
      ∑ S ∈ n.primeFactors.powerset.filter
          (fun S ↦ (S.filter (fun p ↦ p ∣ orderOf x)).card ≤ 1),
        ∏ p ∈ S,
          (p ^ (if 2 ≤ (orderOf x).factorization p then 1 else n.factorization p) - 1) := by
  have hx_pos : 0 < orderOf x := Group.orderOf_multiplicative_zmod_pos x
  have hx_nondom := Group.mem_primeCoprimeNonDomSet_iff.mp hx
  have hx_gt1 : 1 < orderOf x := by have := hx_nondom.1; omega
  have hdvd : orderOf x ∣ n := Group.orderOf_multiplicative_zmod_dvd x
  set k := n.primeFactors.card
  let e : Fin k ≃ n.primeFactors := n.primeFactors.equivFin.symm
  let p : Fin k → ℕ := fun i ↦ (e i).1
  let α : Fin k → ℕ := fun i ↦ n.factorization (p i)
  let β : Fin k → ℕ := fun i ↦ (orderOf x).factorization (p i)
  have hp_inj : Function.Injective p := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hp : ∀ i, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (e i).2
  have hα : ∀ i, 0 < α i := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ (e i).2))
  have hfac : n = ∏ i, p i ^ α i := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (NeZero.ne n)]
    rw [← Finset.prod_attach]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [p, α]
  have hx_ord : orderOf x = ∏ i, p i ^ β i :=
    (eq_prod_factorization_of_dvd hp_inj hp hfac hx_pos.ne' hdvd).2
  rw [degree_primeCoprimeGraph_zmod_of_factorization hp_inj hp hα hfac
    ⟨hx_gt1, hx_nondom.2⟩ hx_ord]
  let γ : Fin k → ℕ := fun i ↦ if 2 ≤ β i then 1 else α i
  let Δ : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ ({0, 1} : Finset ℕ)).filter
      (fun a ↦ (∑ j ∈ Finset.univ.filter (fun j ↦ 1 ≤ β j), a j) ≤ 1)
  change ∑ a ∈ Δ, ∏ i, (p i ^ γ i - 1) ^ a i = _
  have hβ_pos_iff : ∀ i, 1 ≤ β i ↔ p i ∣ orderOf x := fun i ↦ by
    change 1 ≤ (orderOf x).factorization (p i) ↔ p i ∣ orderOf x
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, Nat.factorization_eq_zero_iff]
    simp [hp i, hx_pos.ne']
  let emb : Fin k ↪ ℕ := ⟨p, hp_inj⟩
  have hcard_map : ∀ a : Fin k → ℕ, (∀ i, a i ∈ ({0, 1} : Finset ℕ)) →
      (((Finset.univ.filter (fun i ↦ a i = 1)).map emb).filter (fun q ↦ q ∣ orderOf x)).card =
        ∑ j ∈ Finset.univ.filter (fun j ↦ 1 ≤ β j), a j := by
    intro a ha01; rw [Finset.filter_map, Finset.card_map]
    have hfeq : Finset.filter ((fun q ↦ q ∣ orderOf x) ∘ emb)
        (Finset.univ.filter (fun i ↦ a i = 1)) =
        (Finset.univ.filter (fun j ↦ 1 ≤ β j)).filter (fun j ↦ a j = 1) := by
      ext i; simp [emb, hβ_pos_iff i, and_comm]
    rw [hfeq, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Finset.mem_insert.mp (ha01 j) with hj0 | hj1
    · simp [hj0]
    · rw [Finset.mem_singleton.mp hj1]; simp
  refine Finset.sum_bij (fun a _ ↦ (Finset.univ.filter (fun i ↦ a i = 1)).map emb) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun q hq ↦ by rcases Finset.mem_map.mp hq with ⟨i, _, rfl⟩; exact (e i).2, ?_⟩
    rw [hcard_map a (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1)]
    exact (Finset.mem_filter.mp ha).2
  · intro a₁ ha₁ a₂ ha₂ heq
    funext i
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha₁).1 i
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha₂).1 i
    have hiff : a₁ i = 1 ↔ a₂ i = 1 := by
      have hm : emb i ∈ (Finset.univ.filter (fun j ↦ a₁ j = 1)).map emb ↔
          emb i ∈ (Finset.univ.filter (fun j ↦ a₂ j = 1)).map emb := by rw [heq]
      simpa using hm
    rcases Finset.mem_insert.mp h1 with h10 | h11 <;>
      rcases Finset.mem_insert.mp h2 with h20 | h21
    · exact h10.trans h20.symm
    · exact False.elim (zero_ne_one (h10 ▸ hiff.mpr (Finset.mem_singleton.mp h21)))
    · exact False.elim (zero_ne_one (h20 ▸ hiff.mp (Finset.mem_singleton.mp h11)))
    · exact (Finset.mem_singleton.mp h11).trans (Finset.mem_singleton.mp h21).symm
  · intro S hS
    let a : Fin k → ℕ := fun i ↦ if p i ∈ S then 1 else 0
    have ha01 : ∀ i, a i ∈ ({0, 1} : Finset ℕ) := fun i ↦ by dsimp only [a]; split_ifs <;> simp
    have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hmap_eq : (Finset.univ.filter (fun i ↦ a i = 1)).map emb = S := by
      ext q
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk, a]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun hqS ↦ ⟨e.symm ⟨q, hS_sub hqS⟩, ?_, by simp [p, e]⟩⟩
      · subst heq; by_contra hnot; simp [hnot] at hi
      · have hpe : p (e.symm ⟨q, hS_sub hqS⟩) = q := by simp [p, e]
        simp [hpe, hqS]
    refine ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha01, ?_⟩, hmap_eq⟩
    rw [← hcard_map a ha01, hmap_eq]
    exact (Finset.mem_filter.mp hS).2
  · intro a ha
    rw [Finset.prod_map]
    have hrew : ∏ i : Fin k, (p i ^ γ i - 1) ^ a i =
        ∏ i : Fin k, if a i = 1 then
          (emb i ^ (if 2 ≤ (orderOf x).factorization (emb i) then 1
            else n.factorization (emb i)) - 1) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i)
        with hi0 | hi1
      · simp [hi0]
      · rw [Finset.mem_singleton.mp hi1]; simp [emb, γ, β, α]
    rw [hrew, Finset.prod_filter]

/-! ### 4. Vertex Degrees in `Θ(D_n)` -/

/-- For every `n ≠ 0` and every rotation `DihedralGroup.r i` (`i : ZMod n`), its degree in
`Group.primeCoprimeGraph (DihedralGroup n)` equals `n` plus the degree of `Multiplicative.ofAdd i`
in `Group.primeCoprimeGraph (Multiplicative (ZMod n))`. -/
theorem degree_primeCoprimeGraph_dihedral_r (n : ℕ) [NeZero n] (i : ZMod n) :
    (Group.primeCoprimeGraph (_root_.DihedralGroup n)).degree
        (_root_.DihedralGroup.r i) =
      n + (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree
        (Multiplicative.ofAdd i) := by
  classical
  have hiso := (DihedralGroup.primeCoprimeGraphJoinIso n).degree_eq (_root_.DihedralGroup.r i)
  rw [DihedralGroup.primeCoprimeGraphJoinIso_r, SimpleGraph.degree_join_inl,
    Fintype.card_fin] at hiso
  rw [← hiso, add_comm]

/-- Every element `x : DihedralGroup n` (`n ≠ 0`) of composite order is a rotation
`DihedralGroup.r i`, and for every `y : Multiplicative (ZMod n)` with `orderOf y = orderOf x`,
the degree of `x` in `Group.primeCoprimeGraph (DihedralGroup n)` equals `n` plus the degree of `y`
in `Group.primeCoprimeGraph (Multiplicative (ZMod n))`. -/
theorem degree_primeCoprimeGraph_dihedral_of_composite_order {n : ℕ} [NeZero n]
    {x : _root_.DihedralGroup n} (hx : 1 < orderOf x ∧ ¬ (orderOf x).Prime) :
    (∃ i : ZMod n, x = _root_.DihedralGroup.r i) ∧
      ∀ y : Multiplicative (ZMod n), orderOf y = orderOf x →
        (Group.primeCoprimeGraph (_root_.DihedralGroup n)).degree x =
          n + (Group.primeCoprimeGraph (Multiplicative (ZMod n))).degree y := by
  rcases x with i | i
  · refine ⟨⟨i, rfl⟩, fun y hy ↦ ?_⟩
    rw [degree_primeCoprimeGraph_dihedral_r,
      degree_primeCoprimeGraph_zmod_eq_of_orderOf_eq
        ((DihedralGroup.orderOf_r_eq n i).symm.trans hy.symm)]
  · rw [_root_.DihedralGroup.orderOf_sr] at hx
    exact False.elim (hx.2 Nat.prime_two)

/-! ### 5. Vertex Degrees in `Θ(Q_n)` and Odd-`n` Coset Discrepancy -/

private lemma gcd_four_eq_one_or_prime_iff {d : ℕ} :
    Nat.gcd d 4 = 1 ∨ (Nat.gcd d 4).Prime ↔ ¬ 4 ∣ d := by
  refine ⟨fun h h4 ↦ h.elim (fun h1 ↦ (by decide : ¬ 4 ∣ 1) (h1 ▸ Nat.dvd_gcd h4 dvd_rfl))
    (fun hp ↦ (by decide : ¬ Nat.Prime 4)
      (Nat.dvd_antisymm (Nat.gcd_dvd_right d 4) (Nat.dvd_gcd h4 dvd_rfl) ▸ hp)), fun hnot4 ↦ ?_⟩
  set g := Nat.gcd d 4
  have hdvd_d : g ∣ d := Nat.gcd_dvd_left d 4
  have hdvd_4 : g ∣ 4 := Nat.gcd_dvd_right d 4
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right d (by decide)
  have hle : g ≤ 4 := Nat.le_of_dvd (by decide) hdvd_4
  interval_cases g
  · exact Or.inl rfl
  · exact Or.inr Nat.prime_two
  · exact False.elim ((by decide : ¬ 3 ∣ 4) hdvd_4)
  · exact False.elim (hnot4 hdvd_d)

private lemma adj_rotHom_iff {n : ℕ} {i : ZMod (2 * n)} {g : _root_.QuaternionGroup n} :
    (∃ y ∈ (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).neighborSet
        (Multiplicative.ofAdd i), QuaternionGroup.rotHom n y = g) ↔
      ∃ j : ZMod (2 * n), g = _root_.QuaternionGroup.a j ∧
        (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).Adj
          (_root_.QuaternionGroup.a i) (_root_.QuaternionGroup.a j) := by
  constructor
  · rintro ⟨y, ⟨hne, hgcd⟩, rfl⟩
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
    refine ⟨j, rfl, fun h ↦ hne (congrArg Multiplicative.ofAdd (_root_.QuaternionGroup.a.inj h)),
      by simpa [QuaternionGroup.orderOf_a_eq] using hgcd⟩
  · rintro ⟨j, rfl, hne, hgcd⟩
    refine ⟨Multiplicative.ofAdd j, ⟨fun h ↦ hne (congrArg _root_.QuaternionGroup.a
      (Multiplicative.ofAdd.injective h)), by simpa [QuaternionGroup.orderOf_a_eq] using hgcd⟩, rfl⟩

/-- Vertex degree in `Group.primeCoprimeGraph (QuaternionGroup n)` (`n ≠ 0`) for any element
`QuaternionGroup.a i` in the cyclic subgroup: the degree equals the degree of
`Multiplicative.ofAdd i` in `Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` when
`4 ∣ orderOf (QuaternionGroup.a i)`, and adds `2 * n` when `¬ 4 ∣ orderOf (QuaternionGroup.a i)`. -/
theorem degree_primeCoprimeGraph_quaternion_a (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree
        (_root_.QuaternionGroup.a i) =
      if 4 ∣ orderOf (_root_.QuaternionGroup.a i : _root_.QuaternionGroup n) then
        (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree
          (Multiplicative.ofAdd i)
      else
        2 * n + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree
          (Multiplicative.ofAdd i) := by
  classical
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  let embA : Multiplicative (ZMod (2 * n)) ↪ _root_.QuaternionGroup n :=
    ⟨QuaternionGroup.rotHom n, QuaternionGroup.rotHom_injective n⟩
  let embXA : ZMod (2 * n) ↪ _root_.QuaternionGroup n :=
    ⟨_root_.QuaternionGroup.xa, fun _ _ h ↦ _root_.QuaternionGroup.xa.inj h⟩
  by_cases h4 : 4 ∣ orderOf (_root_.QuaternionGroup.a i : _root_.QuaternionGroup n)
  · simp only [h4, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).neighborFinset
        (_root_.QuaternionGroup.a i) =
        ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).neighborFinset
          (Multiplicative.ofAdd i)).map embA := by
      ext g
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, embA,
        Function.Embedding.coeFn_mk, ← SimpleGraph.mem_neighborSet, adj_rotHom_iff]
      rcases g with j | j
      · simp
      · simp [Group.primeCoprimeGraph_adj, _root_.QuaternionGroup.orderOf_xa,
          gcd_four_eq_one_or_prime_iff, h4]
    rw [hnb, Finset.card_map]
  · simp only [h4, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Finset.univ.map embXA)
        (((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).neighborFinset
          (Multiplicative.ofAdd i)).map embA) := by
      refine Finset.disjoint_left.mpr fun _ hx hy ↦ ?_
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y, _, heq⟩
      obtain ⟨_, rfl⟩ := Multiplicative.ofAdd.surjective y; cases heq
    have hnb : (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).neighborFinset
        (_root_.QuaternionGroup.a i) =
        Finset.univ.map embXA ∪
          ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).neighborFinset
            (Multiplicative.ofAdd i)).map embA := by
      ext g
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, embXA, embA, Function.Embedding.coeFn_mk,
        ← SimpleGraph.mem_neighborSet, adj_rotHom_iff]
      rcases g with j | j
      · simp
      · refine ⟨fun _ ↦ Or.inl ⟨j, rfl⟩, fun _ ↦ ?_⟩
        rw [SimpleGraph.mem_neighborSet, Group.primeCoprimeGraph_adj,
          _root_.QuaternionGroup.orderOf_xa]
        exact ⟨by simp, gcd_four_eq_one_or_prime_iff.mpr h4⟩
    rw [hnb, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
      ZMod.card, Finset.card_map]

/-- Vertex degrees of coset elements `QuaternionGroup.xa i` in
`Group.primeCoprimeGraph (QuaternionGroup n)` (`n ≠ 0`):
- When `Odd n`, the degree of `QuaternionGroup.xa i` equals `2 * n`.
- When `Even n`, `Multiplicative (ZMod (2 * n))` contains an element of order `4`, and for every
  `y : Multiplicative (ZMod (2 * n))` with `orderOf y = 4`, the degree of `QuaternionGroup.xa i`
  equals the degree of `y` in `Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))`. -/
theorem degree_primeCoprimeGraph_quaternion_xa (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    (Odd n →
      (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree
          (_root_.QuaternionGroup.xa i) = 2 * n) ∧
    (Even n →
      (∃ y : Multiplicative (ZMod (2 * n)), orderOf y = 4) ∧
        ∀ y : Multiplicative (ZMod (2 * n)), orderOf y = 4 →
          (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree
              (_root_.QuaternionGroup.xa i) =
            (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree y) := by
  classical
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hiso := (QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd hodd).degree_eq
      (_root_.QuaternionGroup.xa i)
    rw [QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd_xa, SimpleGraph.degree_join_inr,
      SimpleGraph.bot_degree, zero_add, Fintype.card_multiplicative, ZMod.card] at hiso
    exact hiso.symm
  · obtain ⟨m, rfl⟩ := heven
    have hm_pos : 0 < m := by have := NeZero.pos (m + m); omega
    let y₀ : Multiplicative (ZMod (2 * (m + m))) :=
      Multiplicative.ofAdd ((m : ℕ) : ZMod (2 * (m + m)))
    have hy₀_ord : orderOf y₀ = 4 := by
      have hm_lt : m < 2 * (m + m) := by omega
      have h2n_eq : 2 * (m + m) = m * 4 := by omega
      rw [Group.orderOf_multiplicative_ofAdd_zmod, ZMod.val_natCast_of_lt hm_lt, h2n_eq,
        Nat.gcd_eq_right ⟨4, rfl⟩, Nat.mul_div_right _ hm_pos]
    refine ⟨⟨y₀, hy₀_ord⟩, fun y hy ↦ ?_⟩
    rw [degree_primeCoprimeGraph_zmod_eq_of_orderOf_eq (hy.trans hy₀_ord.symm)]
    let embA : Multiplicative (ZMod (2 * (m + m))) ↪ _root_.QuaternionGroup (m + m) :=
      ⟨QuaternionGroup.rotHom (m + m), QuaternionGroup.rotHom_injective (m + m)⟩
    have hy₀_not_dom : y₀ ∉ Group.primeCoprimeDomSet
        (Multiplicative (ZMod (2 * (m + m)))) := by
      rw [Group.mem_primeCoprimeDomSet_iff, hy₀_ord]; decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (Group.primeCoprimeGraph (_root_.QuaternionGroup (m + m))).neighborFinset
        (_root_.QuaternionGroup.xa i) =
        ((Group.primeCoprimeGraph
          (Multiplicative (ZMod (2 * (m + m))))).neighborFinset y₀).map embA := by
      ext g
      rcases g with j | j
      · rw [neighborFinset_primeCoprimeGraph_of_notMem_domSet hy₀_not_dom]
        simp only [SimpleGraph.mem_neighborFinset, Group.primeCoprimeGraph_adj, ne_eq,
          reduceCtorEq, not_false_eq_true, _root_.QuaternionGroup.orderOf_xa,
          QuaternionGroup.orderOf_a_eq, Nat.gcd_comm 4, true_and, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, hy₀_ord, embA, Function.Embedding.coeFn_mk]
        refine ⟨fun hgcd ↦ ⟨Multiplicative.ofAdd j, hgcd, rfl⟩, ?_⟩
        rintro ⟨z, hgcd, heq⟩
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
        cases _root_.QuaternionGroup.a.inj heq; exact hgcd
      · simp only [SimpleGraph.mem_neighborFinset, Group.primeCoprimeGraph_adj,
          _root_.QuaternionGroup.orderOf_xa, Nat.gcd_self, Finset.mem_map, embA,
          Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨_, h4⟩ ↦ False.elim ((by decide : ¬ (4 = 1 ∨ Nat.Prime 4)) h4), ?_⟩
        rintro ⟨z, _, heq⟩; obtain ⟨_, rfl⟩ := Multiplicative.ofAdd.surjective z; cases heq
    rw [hnb, Finset.card_map]

/-- Unified vertex degree formula for `QuaternionGroup n` when `n` is even (`n ≠ 0`): for
every element `x : QuaternionGroup n`, there exists `y : Multiplicative (ZMod (2 * n))` with
`orderOf y = orderOf x`, and for every such `y`, the degree of `x` in
`Group.primeCoprimeGraph (QuaternionGroup n)` equals the degree of `y` in
`Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` when `4 ∣ orderOf x`, and adds `2 * n`
when `¬ 4 ∣ orderOf x`. -/
theorem degree_primeCoprimeGraph_quaternion_of_even {n : ℕ} [NeZero n]
    (heven : Even n) (x : _root_.QuaternionGroup n) :
    (∃ y : Multiplicative (ZMod (2 * n)), orderOf y = orderOf x) ∧
      ∀ y : Multiplicative (ZMod (2 * n)), orderOf y = orderOf x →
        (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree x =
          if 4 ∣ orderOf x then
            (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree y
          else
            2 * n + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree y := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rcases x with i | i
  · refine ⟨⟨Multiplicative.ofAdd i, (QuaternionGroup.orderOf_a_eq n i).symm⟩, fun y hy ↦ ?_⟩
    rw [degree_primeCoprimeGraph_quaternion_a,
      degree_primeCoprimeGraph_zmod_eq_of_orderOf_eq
        ((QuaternionGroup.orderOf_a_eq n i).symm.trans hy.symm)]
  · obtain ⟨hex, hdeg⟩ := (degree_primeCoprimeGraph_quaternion_xa n i).2 heven
    rw [_root_.QuaternionGroup.orderOf_xa]
    refine ⟨hex, fun y hy ↦ ?_⟩
    simp only [dvd_rfl, ↓reduceIte]
    exact hdeg y hy

/-- Complete vertex degree classification in `Group.primeCoprimeGraph (QuaternionGroup n)` for
arbitrary `n ≠ 0` and any element `x : QuaternionGroup n`:
1. If `¬ 4 ∣ orderOf x`, then `x` lies in `Set.range (QuaternionGroup.rotHom n)` and
   `degree x = 2 * n + degree y` for its preimage `y : Multiplicative (ZMod (2 * n))`.
2. If `4 ∣ orderOf x` and `Even n`, then `Multiplicative (ZMod (2 * n))` contains elements of
   order `orderOf x`, and `degree x = degree y` for every `y` of order `orderOf x`.
3. If `4 ∣ orderOf x` and `Odd n`, then `x ∈ Set.range QuaternionGroup.xa` and
   `degree x = 2 * n`. -/
theorem degree_primeCoprimeGraph_quaternion {n : ℕ} [NeZero n]
    (x : _root_.QuaternionGroup n) :
    (¬ 4 ∣ orderOf x →
      ∃ y : Multiplicative (ZMod (2 * n)),
        QuaternionGroup.rotHom n y = x ∧
          (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree x =
            2 * n + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree y) ∧
    (4 ∣ orderOf x → Even n →
      (∃ y : Multiplicative (ZMod (2 * n)), orderOf y = orderOf x) ∧
        ∀ y : Multiplicative (ZMod (2 * n)), orderOf y = orderOf x →
          (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree x =
            (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).degree y) ∧
    (4 ∣ orderOf x → Odd n →
      x ∈ Set.range (_root_.QuaternionGroup.xa (n := n)) ∧
        (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).degree x = 2 * n) := by
  refine ⟨fun hnot4 ↦ ?_, fun h4 heven ↦ ?_, fun h4 hodd ↦ ?_⟩
  · rcases x with i | i
    · refine ⟨Multiplicative.ofAdd i, rfl, ?_⟩
      rw [degree_primeCoprimeGraph_quaternion_a]
      simp only [hnot4, ↓reduceIte]
    · rw [_root_.QuaternionGroup.orderOf_xa] at hnot4
      exact False.elim (hnot4 dvd_rfl)
  · obtain ⟨hex, hdeg⟩ := degree_primeCoprimeGraph_quaternion_of_even heven x
    refine ⟨hex, fun y hy ↦ ?_⟩
    rw [hdeg y hy]; simp only [h4, ↓reduceIte]
  · rcases x with i | i
    · have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
      have hdvd_2n : orderOf (_root_.QuaternionGroup.a i : _root_.QuaternionGroup n) ∣ 2 * n := by
        rw [QuaternionGroup.orderOf_a_eq]
        exact Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd i)
      exact False.elim (hodd.not_two_dvd_nat
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (h4.trans hdvd_2n)))
    · exact ⟨⟨i, rfl⟩, (degree_primeCoprimeGraph_quaternion_xa n i).1 hodd⟩

/-- Concrete counterexample on `QuaternionGroup 3` (`3 ≥ 2`, satisfying the source's standing
assumption `n ≥ 2` on dicyclic groups `Q_n`) to the literal `4 ∣ d` clause of the dicyclic vertex
degree formula in `arXiv:2507.15993v1` (Section 6, lines 1058–1069): `x = QuaternionGroup.xa 0`
has composite order `4` (`4 ∣ orderOf x`), does not lie in the cyclic subgroup
`Set.range QuaternionGroup.a`, and has degree `6` in
`Group.primeCoprimeGraph (QuaternionGroup 3)`, whereas every vertex `y : Multiplicative (ZMod 6)`
has degree strictly less than `6` in `Group.primeCoprimeGraph (Multiplicative (ZMod 6))`. -/
theorem counterexample_degree_quaternion_three_xa :
    let x : _root_.QuaternionGroup 3 := _root_.QuaternionGroup.xa 0
    1 < orderOf x ∧ ¬ (orderOf x).Prime ∧ 4 ∣ orderOf x ∧
      x ∉ Set.range (_root_.QuaternionGroup.a (n := 3)) ∧
      (Group.primeCoprimeGraph (_root_.QuaternionGroup 3)).degree x = 6 ∧
      ∀ y : Multiplicative (ZMod 6),
        (Group.primeCoprimeGraph (Multiplicative (ZMod 6))).degree y < 6 := by
  dsimp only
  have hord : orderOf (_root_.QuaternionGroup.xa 0 : _root_.QuaternionGroup 3) = 4 :=
    _root_.QuaternionGroup.orderOf_xa 0
  refine ⟨by rw [hord]; decide, by rw [hord]; decide, by rw [hord], ?_, ?_, ?_⟩
  · rintro ⟨_, hi⟩; cases hi
  · simpa using (degree_primeCoprimeGraph_quaternion_xa 3 0).1 (by decide)
  · intro y
    have hlt := (Group.primeCoprimeGraph (Multiplicative (ZMod 6))).degree_lt_card_verts y
    rwa [Fintype.card_multiplicative, ZMod.card] at hlt

end Papers.arxiv_2507_15993
