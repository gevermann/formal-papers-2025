module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Xuantai Wu, Jingjie Lv,
   Qinshan Zhang, Shu-Tao Xia, "Constructions of block MDS LDPC codes from punctured circulant
   matrices", arXiv:2511.22183 (v1), https://arxiv.org/abs/2511.22183. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_22183/README.md.
-/

public import Papers.arxiv_2511_22183.MooreCodes
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Concrete Binomial Block MDS LDPC Constructions and Discrepancy Examples

This module formalizes the concrete $q = 2, r = 2$ binomial constructions and polynomial-list
discrepancy analyses in Section 4 (lines 785–906) of Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan
Zhang, and Shu-Tao Xia, *"Constructions of block MDS LDPC codes from punctured circulant matrices"*
(`arXiv:2511.22183v1`), under standard Lean axioms:

1. **Order-$18$ primitive-root witness ($N = 19, m = 3$)**:
   verification of the $(3, 1)$ $4$-cycle-free binary MDS array code of sub-packetization level
   $18$ (`binomial_r2_N19_m3_witness`).
2. **Index-$2$ quadratic-residue coprimality theorem and $(12, 10)$ code $\mathcal{C}_{10}$ at
   $N = 239$**:
   a general algebraic criterion (`associated_gcd_indicator_of_unique_diff_of_orderOf_two`) proving
   $\gcd(\sum_{u \in S} X^u, X^N - 1) \sim X - 1$ over $\mathbb{F}_2$ whenever $N \equiv 3
   \pmod 4$ is prime, $\mathrm{ord}_N(2) = (N - 1) / 2$, $|S|$ is even, and some nonzero $d \in
   \mathbb{Z}_N$ has a unique representation $u - v = d$ in $S \times S$; followed by the full
   verification of $\mathcal{C}_{10}$ at $N = 239$, $m = 12$ (`example17_zmod2_N239_m12_witness`),
   including `IsMDSArrayCode ... 10`, `IsFourCycleFree`, and exact Tanner-graph girth
   `egirth = 6` and `girth = 6`.
3. **Printed polynomial-list discrepancy analyses ($N = 133$ and $N = 1453$)**:
   formal proofs that $(X^7 - 1) \mid \gcd(a_4(X), X^{133} - 1)$ at $N = 133$
   (`example17_N133_a4_gcd_ne_X_sub_one`) and that $a_3(X) = a_4(X)$ at $N = 1453$
   (`example18_N1453_a3_eq_a4`).
4. **$(12, 10)$ code $\mathcal{C}_{12}$ at $N = 163$**:
   full verification of the $N = 163$, $m = 12$ binary binomial MDS array code of sub-packetization
   level $162$ without $4$-cycles (`example19_zmod2_N163_m12_witness`).

## Main declarations

* `Papers.arxiv-2511.22183.binomial_r2_N19_m3_witness`
* `Papers.arxiv-2511.22183.example17_zmod2_N239_m12_witness`
* `Papers.arxiv-2511.22183.example17_N133_a4_gcd_ne_X_sub_one`
* `Papers.arxiv-2511.22183.example18_N1453_a3_eq_a4`
* `Papers.arxiv-2511.22183.example19_zmod2_N163_m12_witness`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 778–906:
  * Lines 778–784: $r = 2, q = 2$ binomial construction witness at $N = 19, m = 3$.
  * Lines 785–803: Example 17, Part 1 (`\label{ex17}`, $N = 239$, $m = 12$, code $\mathcal{C}_{10}$
    of parameters $(2856, 2380)$ and girth $6$).
  * Lines 809–826: Example 17, Part 2 (`\label{ex17}`, $N = 133$, composite-$N$ polynomial
    $a_4(x) = x^{46} + x^{116}$).
  * Lines 834–870: Example 18 (`\label{ex18}`, $N = 1453$, duplicate polynomial $a_3(x) = a_4(x)$).
  * Lines 881–906: Example 19 (`\label{ex19}`, $N = 163$, $m = 12$, code $\mathcal{C}_{12}$ of
    parameters $(1944, 1620)$).

## Formalization Notes

* In Example 17 (`\label{ex17}`, second part, lines 809–826), for the composite block length
  $N = 133 = 7 \times 19$, the fourth listed polynomial $a_4(x) = x^{46} + x^{116} =
  x^{46}(1 + x^{70})$ satisfies $(x^7 - 1) \mid a_4(x)$ and $(x^7 - 1) \mid (x^{133} - 1)$ in
  $\mathbb{F}_2[x]$, so $\gcd(a_4(x), x^{133} - 1)$ is not associated to $x - 1$; see
  `example17_N133_a4_gcd_ne_X_sub_one`.
* In Example 18 (`\label{ex18}`, lines 835–870, $N = 1453$), $a_3(x) = x^{1322} + x^{63}$ and
  $a_4(x) = x^{1322} + x^{63}$ are printed identically (and the label $a_{27}(x)$ appears twice on
  lines 863–864), so $a_3(x) a_4(x) (a_4(x) - a_3(x)) = 0$ and its greatest common divisor with
  $x^{1453} - 1$ is $x^{1453} - 1 \neq x - 1$; see `example18_N1453_a3_eq_a4`.
-/

public section

open scoped BigOperators Matrix Pointwise Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. Shared Helper Lemmas for Concrete Binomial Families -/

section BinomialHelpers

private lemma orderOf_eq_two_mul_three_pow {G : Type*} [Group G] {g : G} {e : ℕ} (he : 0 < e)
    (h1 : g ^ (2 * 3 ^ e) = 1) (h2 : g ^ (3 ^ e) ≠ 1) (h3 : g ^ (2 * 3 ^ (e - 1)) ≠ 1) :
    orderOf g = 2 * 3 ^ e := by
  have hdvd : orderOf g ∣ 2 * 3 ^ e := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨k, hk⟩ := hdvd
  by_cases hk2 : 2 ∣ k
  · exfalso
    obtain ⟨m, rfl⟩ := hk2
    have hdiv : orderOf g ∣ 3 ^ e := ⟨m,
      Nat.mul_left_cancel Nat.two_pos (by linear_combination hk)⟩
    exact h2 (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  · have hcop2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr hk2
    have hk_dvd_3 : k ∣ 3 ^ e :=
      hcop2.symm.dvd_of_dvd_mul_left ⟨orderOf g, by rw [hk, mul_comm]⟩
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hk_dvd_3
    rcases i with _ | i
    · simpa using hk.symm
    · exfalso
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      have hdiv3 : orderOf g ∣ 2 * 3 ^ f := ⟨3 ^ i,
        Nat.mul_right_cancel (by decide : 0 < 3) (by
          rw [Nat.succ_eq_add_one, pow_succ 3 f, pow_succ 3 i] at hk; linear_combination hk)⟩
      exact h3 (orderOf_dvd_iff_pow_eq_one.mp hdiv3)

private def pairCrossSumDisjointBool {N : ℕ} [DecidableEq (ZMod N)]
    (a₁ b₁ a₂ b₂ : ZMod N) : Bool :=
  let v₁₁ := a₁ - 2 * a₁; let v₁₂ := a₁ - 2 * b₁
  let v₂₁ := b₁ - 2 * a₁; let v₂₂ := b₁ - 2 * b₁
  let w₁₁ := a₂ - 2 * a₂; let w₁₂ := a₂ - 2 * b₂
  let w₂₁ := b₂ - 2 * a₂; let w₂₂ := b₂ - 2 * b₂
  (v₁₁ != w₁₁) && (v₁₁ != w₁₂) && (v₁₁ != w₂₁) && (v₁₁ != w₂₂) &&
  (v₁₂ != w₁₁) && (v₁₂ != w₁₂) && (v₁₂ != w₂₁) && (v₁₂ != w₂₂) &&
  (v₂₁ != w₁₁) && (v₂₁ != w₁₂) && (v₂₁ != w₂₁) && (v₂₁ != w₂₂) &&
  (v₂₂ != w₁₁) && (v₂₂ != w₁₂) && (v₂₂ != w₂₁) && (v₂₂ != w₂₂)

private lemma zero_not_mem_sub_pair_of_bool {N : ℕ} [DecidableEq (ZMod N)]
    {a₁ b₁ a₂ b₂ : ZMod N} (h : pairCrossSumDisjointBool a₁ b₁ a₂ b₂ = true) :
    (0 : ZMod N) ∉
      (({a₁, b₁} : Finset (ZMod N)) + (({a₂, b₂} : Finset (ZMod N)).image (2 * ·))) -
        (({a₂, b₂} : Finset (ZMod N)) + (({a₁, b₁} : Finset (ZMod N)).image (2 * ·))) := by
  simp only [pairCrossSumDisjointBool, Bool.and_eq_true, bne_iff_ne] at h
  intro hmem
  rcases Finset.mem_sub.mp hmem with ⟨z₁, hz₁, z₂, hz₂, hsub⟩
  rcases Finset.mem_add.mp hz₁ with ⟨x₁, hx₁, _, hy₂, rfl⟩
  rcases Finset.mem_add.mp hz₂ with ⟨x₂, hx₂, _, hy₁, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨y₂, hy₂_mem, rfl⟩
  rcases Finset.mem_image.mp hy₁ with ⟨y₁, hy₁_mem, rfl⟩
  have heq : x₁ - 2 * y₁ = x₂ - 2 * y₂ := by linear_combination hsub
  have hx₁' : x₁ = a₁ ∨ x₁ = b₁ := by simpa using hx₁
  have hy₁' : y₁ = a₁ ∨ y₁ = b₁ := by simpa using hy₁_mem
  have hx₂' : x₂ = a₂ ∨ x₂ = b₂ := by simpa using hx₂
  have hy₂' : y₂ = a₂ ∨ y₂ = b₂ := by simpa using hy₂_mem
  rcases hx₁' with hx₁_eq | hx₁_eq <;> rcases hy₁' with hy₁_eq | hy₁_eq <;>
    rcases hx₂' with hx₂_eq | hx₂_eq <;> rcases hy₂' with hy₂_eq | hy₂_eq <;>
    (rw [hx₁_eq, hy₁_eq, hx₂_eq, hy₂_eq] at heq; tauto)

private lemma disjoint_modDiffSet_pair_of_diff_ne {N : ℕ} {u₁ v₁ u₂ v₂ : ZMod N}
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂)
    (hdiff₁ : u₁ - v₁ ≠ u₂ - v₂) (hdiff₂ : u₁ - v₁ ≠ v₂ - u₂) :
    Disjoint (modDiffSet ({u₁, v₁} : Finset (ZMod N)))
      (modDiffSet ({u₂, v₂} : Finset (ZMod N))) := by
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  rcases (mem_modDiffSet_pair_iff hne₁).mp hd₁ with h1 | h1 <;>
    rcases (mem_modDiffSet_pair_iff hne₂).mp hd₂ with h2 | h2
  · exact hdiff₁ (h1.symm.trans h2)
  · exact hdiff₂ (by linear_combination -h1 + h2)
  · exact hdiff₂ (by linear_combination h1 - h2)
  · exact hdiff₁ (by linear_combination h1 - h2)

private lemma pair_family_injective {N m : ℕ} {u v : Fin m → ZMod N}
    (hne : ∀ j : Fin m, u j ≠ v j)
    (hpair_ne : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      (u j₁ ≠ u j₂ ∨ v j₁ ≠ v j₂) ∧ (u j₁ ≠ v j₂ ∨ v j₁ ≠ u j₂)) :
    Function.Injective (fun j ↦ ({u j, v j} : Finset (ZMod N))) := by
  intro j₁ j₂ heq
  by_contra hj
  have hwlog : ∀ a b : Fin m, a < b →
      ({u a, v a} : Finset (ZMod N)) = {u b, v b} → False := by
    intro a b hab hset
    have hua : u a ∈ ({u b, v b} : Finset (ZMod N)) := hset ▸ Finset.mem_insert_self _ _
    have hva' : v a ∈ ({u b, v b} : Finset (ZMod N)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hua hva'
    obtain ⟨h1, h2⟩ := hpair_ne a b hab
    rcases hua with hu_eq | hu_eq <;> rcases hva' with hv_eq | hv_eq
    · exact hne a (hu_eq.trans hv_eq.symm)
    · exact h1.elim (fun h ↦ h hu_eq) (fun h ↦ h hv_eq)
    · exact h2.elim (fun h ↦ h hu_eq) (fun h ↦ h hv_eq)
    · exact hne a (hu_eq.trans hv_eq.symm)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact hwlog j₁ j₂ hlt heq
  · exact hwlog j₂ j₁ hgt heq.symm

private lemma binomial_r2_pair_family_isMDSArrayCode_and_isFourCycleFree {N m : ℕ}
    [hpN : Fact (Nat.Prime N)] (hN3 : 3 < N) (hcop : Nat.Coprime 2 N)
    (hord : orderOf (ZMod.unitOfCoprime 2 hcop) = N - 1)
    (hm : 2 < m) (u v : Fin m → ZMod N)
    (hne : ∀ j : Fin m, u j ≠ v j)
    (hpair_ne : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      (u j₁ ≠ u j₂ ∨ v j₁ ≠ v j₂) ∧ (u j₁ ≠ v j₂ ∨ v j₁ ≠ u j₂))
    (hdiff_ne : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      u j₁ - v j₁ ≠ u j₂ - v j₂ ∧ u j₁ - v j₁ ≠ v j₂ - u j₂)
    (hcross : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      pairCrossSumDisjointBool (u j₁) (v j₁) (u j₂) (v j₂) = true) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (puncturedMooreBlock 2
          (fun j ↦ cmOfIndexSet (ZMod 2) ({u j, v j} : Finset (ZMod N))) 2))
      (m - 2) ∧
    IsFourCycleFree
      (blockParityCheckMatrix
        (puncturedMooreBlock 2
          (fun j ↦ cmOfIndexSet (ZMod 2) ({u j, v j} : Finset (ZMod N))) 2)) := by
  refine binomial_r2_isMDSArrayCode_and_isFourCycleFree hN3 hcop hord hm
    (fun j ↦ ({u j, v j} : Finset (ZMod N))) (fun j ↦ Finset.card_pair (hne j))
    (pair_family_injective hne hpair_ne)
    (fun j₁ j₂ hlt ↦ disjoint_modDiffSet_pair_of_diff_ne (hne j₁) (hne j₂)
      (hdiff_ne j₁ j₂ hlt).1 (hdiff_ne j₁ j₂ hlt).2)
    (fun j₁ j₂ hlt ↦ zero_not_mem_sub_pair_of_bool (hcross j₁ j₂ hlt))

end BinomialHelpers

/-! ### 2. Index-2 Quadratic Residue Coprimality Criterion -/

section IndexTwoQRCoprimality

private lemma zmod_eq_neg_or_pos_two_pow_of_orderOf {N : ℕ} [Fact (Nat.Prime N)]
    (hN_mod : N % 4 = 3) (hcop : Nat.Coprime 2 N)
    (hord : orderOf (ZMod.unitOfCoprime 2 hcop) = (N - 1) / 2)
    {z : ZMod N} (hz : z ≠ 0) :
    ∃ m : ℕ, z = (2 ^ m : ZMod N) ∨ z = -(2 ^ m : ZMod N) := by
  have hN_prime : Nat.Prime N := Fact.out
  have hN3 : 3 ≤ N := by omega
  let u₂ : (ZMod N)ˣ := ZMod.unitOfCoprime 2 hcop
  let H : Subgroup (ZMod N)ˣ := Subgroup.zpowers u₂
  have hcardH : Nat.card H = (N - 1) / 2 := by
    rw [Nat.card_zpowers, hord]
  have hoddH : Odd (Nat.card H) := by
    rw [hcardH]
    have hdiv : N = 4 * (N / 4) + 3 := by
      have := (Nat.div_add_mod N 4).symm
      rwa [hN_mod] at this
    exact ⟨N / 4, by omega⟩
  have hneg_ne : (-1 : (ZMod N)ˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : ZMod N) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod N) = 0 := by linear_combination -h1
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
    have hle := Nat.le_of_dvd Nat.two_pos hdvd
    omega
  have hord_neg : orderOf (-1 : (ZMod N)ˣ) = 2 :=
    orderOf_eq_prime (by ext; simp) hneg_ne
  have hneg_not_mem : (-1 : (ZMod N)ˣ) ∉ H := by
    intro hmem
    have hdvd : orderOf (⟨(-1 : (ZMod N)ˣ), hmem⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
    have hord_sub : orderOf (⟨(-1 : (ZMod N)ˣ), hmem⟩ : H) = 2 := by
      rw [H.orderOf_mk (-1) hmem, hord_neg]
    rw [hord_sub] at hdvd
    exact Nat.not_even_iff_odd.mpr hoddH (even_iff_two_dvd.mpr hdvd)
  let H_pos : Finset (ZMod N)ˣ :=
    (Finset.univ : Finset H).image (fun x ↦ (x.1 : (ZMod N)ˣ))
  let H_neg : Finset (ZMod N)ˣ := H_pos.image (fun x ↦ -x)
  have hcard_pos : H_pos.card = (N - 1) / 2 := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcardH]
  have hcard_neg : H_neg.card = (N - 1) / 2 := by
    rw [Finset.card_image_of_injective _ neg_injective, hcard_pos]
  have hdisj : Disjoint H_pos H_neg := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx₂
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have hneg_eq : (-1 : (ZMod N)ˣ) = b.1 * a.1⁻¹ := by
      calc (-1 : (ZMod N)ˣ) = (-x) * x⁻¹ := by simp
        _ = y * x⁻¹ := by rw [← hyx, neg_neg]
        _ = b.1 * a.1⁻¹ := by rw [hb, ha]
    exact hneg_not_mem (hneg_eq ▸ H.mul_mem b.2 (H.inv_mem a.2))
  have hcard_union : (H_pos ∪ H_neg).card = Fintype.card (ZMod N)ˣ := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg,
      ZMod.card_units_eq_totient, Nat.totient_prime hN_prime]
    omega
  have huniv : H_pos ∪ H_neg = Finset.univ :=
    Finset.eq_univ_of_card _ hcard_union
  let u : (ZMod N)ˣ := Units.mk0 z hz
  have hu_mem : u ∈ H_pos ∪ H_neg := by rw [huniv]; exact Finset.mem_univ u
  have hzpow : ∀ g ∈ H, ∃ m : ℕ, (g : (ZMod N)ˣ) = u₂ ^ m := fun g hg ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hord_pos : 0 < orderOf u₂ := by rw [hord]; omega
    refine ⟨(k % (orderOf u₂ : ℤ)).toNat, ?_⟩
    have hmod_nn : 0 ≤ k % (orderOf u₂ : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne')
    calc u₂ ^ k = u₂ ^ (k % (orderOf u₂ : ℤ)) := (zpow_mod_orderOf u₂ k).symm
      _ = u₂ ^ ((k % (orderOf u₂ : ℤ)).toNat : ℤ) := by rw [Int.toNat_of_nonneg hmod_nn]
      _ = u₂ ^ (k % (orderOf u₂ : ℤ)).toNat := zpow_natCast u₂ _
  rcases Finset.mem_union.mp hu_mem with hu_pos | hu_neg
  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu_pos
    obtain ⟨m, hm⟩ := hzpow a.1 a.2
    refine ⟨m, Or.inl ?_⟩
    have hval : (u : ZMod N) = (u₂ ^ m : (ZMod N)ˣ) := congrArg Units.val (ha.symm.trans hm)
    simpa [u, u₂] using hval
  · obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu_neg
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm⟩ := hzpow b.1 b.2
    refine ⟨m, Or.inr ?_⟩
    have hval : (u : ZMod N) = -((u₂ ^ m : (ZMod N)ˣ) : ZMod N) := by
      have heq : u = -(u₂ ^ m) := by rw [← hyu, ← hb, hm]
      exact congrArg Units.val heq
    simpa [u, u₂] using hval

private theorem associated_gcd_indicator_of_unique_diff_of_orderOf_two
    {N : ℕ} [hpN : Fact (Nat.Prime N)] (hN_mod : N % 4 = 3) (hcop : Nat.Coprime 2 N)
    (hord : orderOf (ZMod.unitOfCoprime 2 hcop) = (N - 1) / 2)
    (S : Finset (ZMod N)) (heven : Even S.card)
    {d : ZMod N} (_hd0 : d ≠ 0)
    (huniq : ∃ u₀ ∈ S, ∃ v₀ ∈ S, u₀ - v₀ = d ∧
      ∀ u ∈ S, ∀ v ∈ S, u - v = d → u = u₀ ∧ v = v₀) :
    Associated
      (EuclideanDomain.gcd (∑ u ∈ S, (Polynomial.X : (ZMod 2)[X]) ^ u.val)
        (Polynomial.X ^ N - 1))
      (Polynomial.X - 1 : (ZMod 2)[X]) := by
  classical
  have hN_prime : Nat.Prime N := hpN.out
  have hN_odd : Odd N := hN_prime.odd_of_ne_two (by omega)
  let P : (ZMod 2)[X] := ∑ u ∈ S, Polynomial.X ^ u.val
  let Φ : (ZMod 2)[X] := Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2))
  have hXΦ : (Polynomial.X - 1 : (ZMod 2)[X]) * Φ = Polynomial.X ^ N - 1 :=
    Matrix.X_sub_one_mul_circulantPoly_const_one N
  have hX1_dvd_P : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ P := by
    rw [show (Polynomial.X - 1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    change (Polynomial.evalRingHom (1 : ZMod 2)) P = 0
    rw [map_sum]
    simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul]
  have hΦ_eval1 : Φ.eval 1 = 1 := by
    rw [Matrix.circulantPoly_eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hN_odd
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  have hcop_XΦ : IsCoprime (Polynomial.X - 1 : (ZMod 2)[X]) Φ := by
    have hdiv : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ Φ - 1 := by
      rw [show (Polynomial.X - 1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, hΦ_eval1,
        Polynomial.eval_one, sub_self]
    obtain ⟨Q, hQ⟩ := hdiv
    refine ⟨-Q, 1, ?_⟩
    calc (-Q) * (Polynomial.X - 1) + 1 * Φ
        = Φ - (Polynomial.X - 1) * Q := by ring
      _ = Φ - (Φ - 1) := by rw [← hQ]
      _ = 1 := by ring
  have hΦ_ne0 : Φ ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero] at hΦ_eval1
    exact zero_ne_one hΦ_eval1
  suffices hcop_PΦ : IsCoprime P Φ by
    set g := EuclideanDomain.gcd P (Polynomial.X ^ N - 1)
    have hX1_dvd_g : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ g :=
      EuclideanDomain.dvd_gcd hX1_dvd_P ⟨Φ, hXΦ.symm⟩
    have hg_dvd_X1 : g ∣ Polynomial.X - 1 := by
      obtain ⟨A, B, hAB⟩ := hcop_PΦ.mul_left hcop_XΦ
      have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left _ _
      have hgXN : g ∣ Polynomial.X ^ N - 1 := EuclideanDomain.gcd_dvd_right _ _
      have h1 : A * (P * (Polynomial.X - 1)) + B * Φ = 1 := hAB
      have h2 : (Polynomial.X - 1) * (A * (P * (Polynomial.X - 1)) + B * Φ) =
          (Polynomial.X - 1) * 1 := congrArg ((Polynomial.X - 1) * ·) h1
      have hlin : (A * (Polynomial.X - 1) ^ 2) * P + B * (Polynomial.X ^ N - 1) =
          Polynomial.X - 1 := by
        calc (A * (Polynomial.X - 1) ^ 2) * P + B * (Polynomial.X ^ N - 1)
            = (A * (Polynomial.X - 1) ^ 2) * P + B * ((Polynomial.X - 1) * Φ) := by rw [hXΦ]
          _ = (Polynomial.X - 1) * (A * (P * (Polynomial.X - 1)) + B * Φ) := by ring
          _ = (Polynomial.X - 1) * 1 := h2
          _ = Polynomial.X - 1 := mul_one _
      exact hlin ▸ dvd_add (dvd_mul_of_dvd_right hgP _) (dvd_mul_of_dvd_right hgXN _)
    exact associated_of_dvd_dvd hg_dvd_X1 hX1_dvd_g
  by_contra hnot_cop
  set d₀ := EuclideanDomain.gcd P Φ
  have hd₀_unit : ¬ IsUnit d₀ := fun hu ↦ hnot_cop <| by
    obtain ⟨u, hu⟩ := hu
    refine ⟨EuclideanDomain.gcdA P Φ * ↑u⁻¹, EuclideanDomain.gcdB P Φ * ↑u⁻¹, ?_⟩
    calc EuclideanDomain.gcdA P Φ * ↑u⁻¹ * P + EuclideanDomain.gcdB P Φ * ↑u⁻¹ * Φ
        = (P * EuclideanDomain.gcdA P Φ + Φ * EuclideanDomain.gcdB P Φ) * ↑u⁻¹ := by ring
      _ = d₀ * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = 1 := by rw [← hu, Units.mul_inv]
  have hd₀_ne0 : d₀ ≠ 0 := fun h0 ↦
    hΦ_ne0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P Φ))
  obtain ⟨g, hg_irr, hg_dvd_d₀⟩ := WfDvdMonoid.exists_irreducible_factor hd₀_unit hd₀_ne0
  have hg_dvd_P : g ∣ P := hg_dvd_d₀.trans (EuclideanDomain.gcd_dvd_left P Φ)
  have hg_dvd_Φ : g ∣ Φ := hg_dvd_d₀.trans (EuclideanDomain.gcd_dvd_right P Φ)
  let I_g : Ideal (ZMod 2)[X] := Ideal.span {g}
  have hmax : I_g.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hg_irr
  let _ : Field ((ZMod 2)[X] ⧸ I_g) := Ideal.Quotient.field I_g
  let K := (ZMod 2)[X] ⧸ I_g
  let mk : (ZMod 2)[X] →+* K := Ideal.Quotient.mk I_g
  have h2K : (2 : K) = 0 := by
    change mk (2 : (ZMod 2)[X]) = 0
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      change ((2 : ℕ) : (ZMod 2)[X]) = 0
      exact CharP.cast_eq_zero ((ZMod 2)[X]) 2
    rw [h2, map_zero]
  have hcharK : CharP K 2 := ⟨fun n ↦ by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero h0, fun ⟨k, hk⟩ ↦ ?_⟩
      rw [hk, Nat.cast_mul, Nat.cast_two, h2K, zero_mul]
    · refine ⟨fun hn ↦ ?_, fun hdvd ↦ absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)⟩
      have hdiv := (Nat.div_add_mod n 2).symm
      rw [h1] at hdiv
      have hcast : (n : K) = 1 := by
        rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_two, h2K, zero_mul, zero_add, Nat.cast_one]
      exact absurd (hn.symm.trans hcast) zero_ne_one⟩
  let ζ : K := mk Polynomial.X
  have hζ_pow_N : ζ ^ N = 1 := by
    have hdvd_XN : g ∣ Polynomial.X ^ N - 1 :=
      hg_dvd_Φ.trans ⟨Polynomial.X - 1, by rw [← hXΦ, mul_comm]⟩
    have hsub : ζ ^ N - 1 = 0 := by
      change mk (Polynomial.X ^ N - 1) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_XN)
    exact sub_eq_zero.mp hsub
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hsub : mk (Polynomial.X - 1) = 0 := by simpa [ζ] using sub_eq_zero.mpr h1
    have hdvd_X1 : g ∣ Polynomial.X - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    exact hg_irr.not_isUnit (hcop_XΦ.isUnit_of_dvd' hdvd_X1 hg_dvd_Φ)
  have hord_ζ : orderOf ζ = N := orderOf_eq_prime hζ_pow_N hζ_ne1
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ by
    have : (0 : K) ^ N = 1 := h0 ▸ hζ_pow_N
    rw [zero_pow hN_prime.ne_zero] at this
    exact zero_ne_one this
  have hζ_inj : Function.Injective (fun z : ZMod N ↦ ζ ^ z.val) := by
    intro z₁ z₂ hpow
    dsimp only at hpow
    suffices hle_inj : ∀ a b : ZMod N, a.val ≤ b.val → ζ ^ a.val = ζ ^ b.val → a = b by
      rcases le_total z₁.val z₂.val with h | h
      · exact hle_inj z₁ z₂ h hpow
      · exact (hle_inj z₂ z₁ h hpow.symm).symm
    intro a b hle hab
    have hdiff : ζ ^ (b.val - a.val) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero a.val hζ_ne0)
      rw [one_mul, ← pow_add, Nat.sub_add_cancel hle, hab]
    have hdvd : N ∣ b.val - a.val := by
      have ho := orderOf_dvd_of_pow_eq_one hdiff
      rwa [hord_ζ] at ho
    have hz : b.val - a.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.val_lt)
    exact ZMod.val_injective N (by omega)
  have hζ_val_add : ∀ a b : ZMod N, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := fun a b ↦ by
    have hmod_eq : (a + b).val = (a.val + b.val) % N := ZMod.val_add a b
    have hq_eq : a.val + b.val = N * ((a.val + b.val) / N) + (a.val + b.val) % N :=
      (Nat.div_add_mod (a.val + b.val) N).symm
    have hpow_tot : ζ ^ (a.val + b.val) = ζ ^ ((a.val + b.val) % N) := by
      conv_lhs => rw [hq_eq, pow_add, pow_mul, hζ_pow_N, one_pow, one_mul]
    rw [hmod_eq, ← hpow_tot, pow_add]
  have hζ_val_mul : ∀ (k : ℕ) (a : ZMod N), (ζ ^ a.val) ^ k = ζ ^ ((k : ZMod N) * a).val :=
    fun k a ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hζ_val_add, mul_comm]
  have hP_eval_ζ : ∑ u ∈ S, ζ ^ u.val = 0 := by
    have h0 : mk P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg_dvd_P)
    simpa [P, ζ, map_sum, map_pow] using h0
  have hP_eval_two_pow : ∀ m : ℕ, ∑ u ∈ S, ζ ^ (((2 ^ m : ZMod N) * u).val) = 0 := fun m ↦ by
    have hpow := congrArg (· ^ (2 ^ m)) hP_eval_ζ
    rw [zero_pow (pow_ne_zero m (by decide : 2 ≠ 0)), sum_pow_char_pow] at hpow
    simpa [hζ_val_mul] using hpow
  let cnt : ZMod N → ℕ := fun w ↦
    ((S ×ˢ S).filter fun p : ZMod N × ZMod N ↦ p.1 - p.2 = w).card
  let R : (ZMod 2)[X] :=
    ∑ w : ZMod N, Polynomial.C ((cnt w : ℕ) : ZMod 2) * Polynomial.X ^ w.val
  let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hR_eval : ∀ z : ZMod N, (R.map φ).eval (ζ ^ z.val) = 0 := fun z ↦ by
    have hmap : R.map φ =
        ∑ w : ZMod N, Polynomial.C ((cnt w : ℕ) : K) * Polynomial.X ^ w.val := by
      simp [R, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmap]
    change (Polynomial.evalRingHom (ζ ^ z.val))
      (∑ w : ZMod N, Polynomial.C ((cnt w : ℕ) : K) * Polynomial.X ^ w.val) = 0
    rw [map_sum]
    have hsum_w :
        (∑ w : ZMod N,
          (Polynomial.evalRingHom (ζ ^ z.val))
            (Polynomial.C ((cnt w : ℕ) : K) * Polynomial.X ^ w.val)) =
        (∑ u ∈ S, ζ ^ (z * u).val) * (∑ v ∈ S, ζ ^ (-(z * v)).val) := by
      have hterm : ∀ w : ZMod N,
          (Polynomial.evalRingHom (ζ ^ z.val))
            (Polynomial.C ((cnt w : ℕ) : K) * Polynomial.X ^ w.val) =
          ∑ p ∈ (S ×ˢ S).filter (fun p : ZMod N × ZMod N ↦ p.1 - p.2 = w),
            ζ ^ (z * p.1).val * ζ ^ (-(z * p.2)).val := fun w ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hconst : ∀ p ∈ (S ×ˢ S).filter (fun p : ZMod N × ZMod N ↦ p.1 - p.2 = w),
            ζ ^ (z * p.1).val * ζ ^ (-(z * p.2)).val = (ζ ^ z.val) ^ w.val := fun p hp ↦ by
          have hp_eq : p.1 - p.2 = w := (Finset.mem_filter.mp hp).2
          have hmul_eq : z * p.1 + -(z * p.2) = z * w := by rw [← hp_eq]; ring
          rw [← hζ_val_add, hmul_eq, mul_comm z w]
          have hw := (hζ_val_mul w.val z).symm
          rwa [ZMod.natCast_zmod_val] at hw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
      have hfib_sum := Finset.sum_fiberwise_of_maps_to
        (s := S ×ˢ S) (t := (Finset.univ : Finset (ZMod N)))
        (g := fun p : ZMod N × ZMod N ↦ p.1 - p.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun p : ZMod N × ZMod N ↦ ζ ^ (z * p.1).val * ζ ^ (-(z * p.2)).val)
      rw [hfib_sum]
      simp_rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    rw [hsum_w]
    by_cases hz0 : z = 0
    · subst hz0
      have hcard_even : (S.card : K) = 0 := by
        obtain ⟨k, hk⟩ := heven
        rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_two, h2K, zero_mul]
      have hfac0 : ∑ u ∈ S, ζ ^ ((0 : ZMod N) * u).val = 0 := by simpa using hcard_even
      rw [hfac0, zero_mul]
    · obtain ⟨m, hm | hm⟩ := zmod_eq_neg_or_pos_two_pow_of_orderOf hN_mod hcop hord hz0
      · rw [hm, hP_eval_two_pow m, zero_mul]
      · rw [hm]
        have hfac2 : ∑ v ∈ S, ζ ^ (-(-(2 ^ m : ZMod N) * v)).val = 0 := by
          have := hP_eval_two_pow m
          simpa using this
        rw [hfac2, mul_zero]
  have hR_deg : (R.map φ).natDegree < N := by
    refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change Finset.sup Finset.univ (fun w : ZMod N ↦
      (Polynomial.C ((cnt w : ℕ) : ZMod 2) * Polynomial.X ^ w.val).natDegree) < N
    rw [Finset.sup_lt_iff (NeZero.pos N)]
    intro w _
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) w.val_lt
  have hcard_roots : N ≤ (Finset.univ.image (fun z : ZMod N ↦ ζ ^ z.val)).card := by
    rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_univ, ZMod.card N]
  have hR_map_zero : R.map φ = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (Finset.univ.image (fun z : ZMod N ↦ ζ ^ z.val))
      (fun x hx ↦ by
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        exact hR_eval z)
      (lt_of_lt_of_le hR_deg hcard_roots)
  have hR_zero : R = 0 :=
    Polynomial.map_injective φ φ.injective (by simpa using hR_map_zero)
  have hR_coeff_d : R.coeff d.val = 1 := by
    have hcoeff_sum : R.coeff d.val =
        ∑ w : ZMod N, (Polynomial.C ((cnt w : ℕ) : ZMod 2) * Polynomial.X ^ w.val).coeff d.val := by
      change (Polynomial.lcoeff (ZMod 2) d.val) R = _
      rw [map_sum]
      rfl
    rw [hcoeff_sum, Finset.sum_eq_single d]
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv, huniq'⟩ := huniq
      have hfilt : (S ×ˢ S).filter (fun p : ZMod N × ZMod N ↦ p.1 - p.2 = d) = {(u₀, v₀)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hp1, hp2⟩, hdiff⟩ ↦ ?_, fun hp ↦ by rw [hp]; exact ⟨⟨hu₀, hv₀⟩, huv⟩⟩
        obtain ⟨hp1_eq, hp2_eq⟩ := huniq' p.1 hp1 p.2 hp2 hdiff
        exact Prod.ext hp1_eq hp2_eq
      have hcnt : cnt d = 1 := by simp [cnt, hfilt]
      simp [hcnt]
    · intro w _ hwd
      simp [Ne.symm (fun h ↦ hwd (ZMod.val_injective N h))]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hR_zero, Polynomial.coeff_zero] at hR_coeff_d
  exact zero_ne_one hR_coeff_d

end IndexTwoQRCoprimality


/-! ### 3. Concrete Binomial Witnesses ($N = 19, 239, 133, 1453, 163$) -/

section ConcreteExamples

private def n19Left : Fin 3 → ZMod 19 := ![0, 3, 4]
private def n19Right : Fin 3 → ZMod 19 := ![1, 8, 15]

/-- Concrete verification on prime $N = 19 > 3$ (where $2$ has multiplicative order $18 = 19 - 1$)
and $m = 3 > 2$: the three binomial exponent sets $I_0 = \{0, 1\}$, $I_1 = \{3, 8\}$,
$I_2 = \{4, 15\} \subseteq \mathbb{Z}_{19}$ yield a $4$-cycle-free $(3, 1)$ binary MDS array code
with sub-packetization level $18$. -/
theorem binomial_r2_N19_m3_witness :
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (puncturedMooreBlock 2
          (fun j : Fin 3 ↦ cmOfIndexSet (ZMod 2) (![{0, 1}, {3, 8}, {4, 15}] j : Finset (ZMod 19)))
          2)) 1 ∧
    IsFourCycleFree
      (blockParityCheckMatrix
        (puncturedMooreBlock 2
          (fun j : Fin 3 ↦ cmOfIndexSet (ZMod 2) (![{0, 1}, {3, 8}, {4, 15}] j : Finset (ZMod 19)))
          2)) := by
  have hne : ∀ j : Fin 3, n19Left j ≠ n19Right j := by decide
  have hpair : ∀ j₁ j₂ : Fin 3, j₁ < j₂ →
      (n19Left j₁ ≠ n19Left j₂ ∨ n19Right j₁ ≠ n19Right j₂) ∧
      (n19Left j₁ ≠ n19Right j₂ ∨ n19Right j₁ ≠ n19Left j₂) := by decide
  have hdiff : ∀ j₁ j₂ : Fin 3, j₁ < j₂ →
      n19Left j₁ - n19Right j₁ ≠ n19Left j₂ - n19Right j₂ ∧
      n19Left j₁ - n19Right j₁ ≠ n19Right j₂ - n19Left j₂ := by decide
  have hcross : ∀ j₁ j₂ : Fin 3, j₁ < j₂ →
      pairCrossSumDisjointBool (n19Left j₁) (n19Right j₁) (n19Left j₂) (n19Right j₂) = true := by
    decide
  have hord : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 19)) = 19 - 1 :=
    orderOf_eq_two_mul_three_pow (e := 2) (by decide) (by decide) (by decide) (by decide)
  have hI : (![{0, 1}, {3, 8}, {4, 15}] : Fin 3 → Finset (ZMod 19)) =
      fun j ↦ ({n19Left j, n19Right j} : Finset (ZMod 19)) := funext fun j ↦ by
    fin_cases j <;> simp [n19Left, n19Right]
  rw [hI]
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact binomial_r2_pair_family_isMDSArrayCode_and_isFourCycleFree
    (by decide : 3 < 19) (by decide : Nat.Coprime 2 19) hord (by decide : 2 < 3)
    n19Left n19Right hne hpair hdiff hcross

private lemma prime_239 : Nat.Prime 239 := by
  have hsmall : ∀ d : Fin 16, 2 ≤ d.1 → ¬ d.1 ∣ 239 := by decide
  rw [Nat.prime_def_lt']
  refine ⟨by decide, fun m hm2 hm239 ⟨q, hmq⟩ ↦ ?_⟩
  by_cases hm16 : m < 16
  · exact hsmall ⟨m, hm16⟩ hm2 ⟨q, hmq⟩
  · have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    have hq16 : q < 16 := by
      by_contra hq_ge
      have := Nat.mul_le_mul (not_lt.mp hm16) (not_lt.mp hq_ge)
      omega
    exact hsmall ⟨q, hq16⟩ hq2 ⟨m, by rw [hmq, mul_comm]⟩

private def ex17N239Left : Fin 12 → ZMod 239
  | 0 => 230 | 1 => 167 | 2 => 179 | 3 => 61 | 4 => 121 | 5 => 128
  | 6 => 158 | 7 => 143 | 8 => 175 | 9 => 101 | 10 => 159 | 11 => 127

private def ex17N239Right : Fin 12 → ZMod 239
  | 0 => 29 | 1 => 36 | 2 => 80 | 3 => 3 | 4 => 25 | 5 => 66
  | 6 => 85 | 7 => 38 | 8 => 46 | 9 => 92 | 10 => 95 | 11 => 53

private lemma mooreProdPoly_two_zmod2 (a b : (ZMod 2)[X]) :
    mooreProdPoly (fun k : Fin 2 ↦ if k = 0 then a else b) = a * (b * (b - a)) := by
  rw [mooreProdPoly_def, Fin.prod_univ_two]
  have h0 :
      (∏ v : Fin (0 : Fin 2) → ZMod 2,
        ((if (0 : Fin 2) = 0 then a else b) -
          ∑ j : Fin (0 : Fin 2),
            Polynomial.C (v j) *
              (if Fin.castLT j (j.is_lt.trans (0 : Fin 2).is_lt) = 0 then a else b))) = a := by
    have huniv0 : (Finset.univ : Finset (Fin (0 : Fin 2) → ZMod 2)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun v _ ↦ funext fun l ↦ l.elim0⟩
    change (∏ v : Fin 0 → ZMod 2, _) = a
    rw [huniv0, Finset.prod_singleton]
    simp
  have h1 :
      (∏ v : Fin (1 : Fin 2) → ZMod 2,
        ((if (1 : Fin 2) = 0 then a else b) -
          ∑ j : Fin (1 : Fin 2),
            Polynomial.C (v j) *
              (if Fin.castLT j (j.is_lt.trans (1 : Fin 2).is_lt) = 0 then a else b))) =
        b * (b - a) := by
    refine (Fintype.prod_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _
      (fun c : ZMod 2 ↦ b - Polynomial.C c * a) fun v ↦ ?_).trans ?_
    · change (if (1 : Fin 2) = 0 then a else b) -
          ∑ j : Fin 1, Polynomial.C (v j) * (if (⟨j.1, by omega⟩ : Fin 2) = 0 then a else b) = _
      rw [Fin.sum_univ_one]
      simp
    · change (∏ c ∈ (Finset.univ : Finset (ZMod 2)), (b - Polynomial.C c * a)) = b * (b - a)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.prod_insert (by decide), Finset.prod_singleton]
      simp
  change (∏ v : Fin (0 : Fin 2) → ZMod 2, _) * (∏ v : Fin (1 : Fin 2) → ZMod 2, _) = _
  rw [h0, h1]

private lemma gcd_mul_X_sub_one_of_associated {N : ℕ} (hN_odd : Odd N)
    {A B : (ZMod 2)[X]}
    (hA : Associated (EuclideanDomain.gcd A (Polynomial.X ^ N - 1)) (Polynomial.X - 1))
    (hB : Associated (EuclideanDomain.gcd B (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    Associated (EuclideanDomain.gcd (A * B) (Polynomial.X ^ N - 1)) (Polynomial.X - 1) := by
  have : NeZero N := ⟨hN_odd.pos.ne'⟩
  let Φ : (ZMod 2)[X] := Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2))
  have hXΦ : (Polynomial.X - 1 : (ZMod 2)[X]) * Φ = Polynomial.X ^ N - 1 :=
    Matrix.X_sub_one_mul_circulantPoly_const_one N
  have hΦ_eval1 : Φ.eval 1 = 1 := by
    rw [Matrix.circulantPoly_eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hN_odd
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  have hcop_XΦ : IsCoprime (Polynomial.X - 1 : (ZMod 2)[X]) Φ := by
    have hdiv : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ Φ - 1 := by
      rw [show (Polynomial.X - 1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, hΦ_eval1,
        Polynomial.eval_one, sub_self]
    obtain ⟨Q, hQ⟩ := hdiv
    refine ⟨-Q, 1, ?_⟩
    calc (-Q) * (Polynomial.X - 1) + 1 * Φ
        = Φ - (Polynomial.X - 1) * Q := by ring
      _ = Φ - (Φ - 1) := by rw [← hQ]
      _ = 1 := by ring
  have hX1_ne0 : (Polynomial.X - 1 : (ZMod 2)[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hcop_of : ∀ P : (ZMod 2)[X],
      Associated (EuclideanDomain.gcd P (Polynomial.X ^ N - 1)) (Polynomial.X - 1) →
      IsCoprime P Φ := fun P hP ↦ by
    obtain ⟨Q, hQ⟩ : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ P :=
      hP.symm.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hu : IsUnit (EuclideanDomain.gcd Q Φ) := by
      have hd_dvd : (Polynomial.X - 1) * EuclideanDomain.gcd Q Φ ∣ Polynomial.X - 1 := by
        have hdP : (Polynomial.X - 1) * EuclideanDomain.gcd Q Φ ∣ P := by
          rw [hQ]
          exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left Q Φ)
        have hdXN : (Polynomial.X - 1) * EuclideanDomain.gcd Q Φ ∣ Polynomial.X ^ N - 1 := by
          rw [← hXΦ]
          exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_right Q Φ)
        exact (EuclideanDomain.dvd_gcd hdP hdXN).trans hP.dvd
      rcases hd_dvd with ⟨t, ht⟩
      have ht1 : (Polynomial.X - 1) * (EuclideanDomain.gcd Q Φ * t) = (Polynomial.X - 1) * 1 := by
        rw [mul_one, ← mul_assoc, ← ht]
      exact isUnit_of_dvd_one ⟨t, (mul_left_cancel₀ hX1_ne0 ht1).symm⟩
    obtain ⟨u, hu⟩ := hu
    let C : (ZMod 2)[X] := EuclideanDomain.gcdA Q Φ * ↑u⁻¹
    let D : (ZMod 2)[X] := EuclideanDomain.gcdB Q Φ * ↑u⁻¹
    have h1 : C * Q + D * Φ = 1 := by
      calc C * Q + D * Φ
          = (Q * EuclideanDomain.gcdA Q Φ + Φ * EuclideanDomain.gcdB Q Φ) * ↑u⁻¹ := by
              simp only [C, D]; ring
        _ = EuclideanDomain.gcd Q Φ * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := by rw [← hu, Units.mul_inv]
    obtain ⟨A₀, B₀, hAB₀⟩ := hcop_XΦ
    refine ⟨C * A₀, C * B₀ * Q + D, ?_⟩
    calc (C * A₀) * P + (C * B₀ * Q + D) * Φ
        = (C * A₀) * ((Polynomial.X - 1) * Q) + C * B₀ * Q * Φ + D * Φ := by
            rw [hQ]; ring
      _ = C * Q * (A₀ * (Polynomial.X - 1) + B₀ * Φ) + D * Φ := by ring
      _ = C * Q * 1 + D * Φ := by rw [hAB₀]
      _ = C * Q + D * Φ := by rw [mul_one]
      _ = 1 := h1
  have hcop_AB : IsCoprime (A * B) Φ := (hcop_of A hA).mul_left (hcop_of B hB)
  have hX1_dvd_AB : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ A * B :=
    dvd_mul_of_dvd_left (hA.symm.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)) B
  set g := EuclideanDomain.gcd (A * B) (Polynomial.X ^ N - 1)
  have hX1_dvd_g : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ g :=
    EuclideanDomain.dvd_gcd hX1_dvd_AB ⟨Φ, hXΦ.symm⟩
  have hg_dvd_X1 : g ∣ Polynomial.X - 1 := by
    obtain ⟨C, D, hCD⟩ := hcop_AB.mul_left hcop_XΦ
    have hgAB : g ∣ A * B := EuclideanDomain.gcd_dvd_left _ _
    have hgXN : g ∣ Polynomial.X ^ N - 1 := EuclideanDomain.gcd_dvd_right _ _
    have h1 : C * ((A * B) * (Polynomial.X - 1)) + D * Φ = 1 := hCD
    have h2 : (Polynomial.X - 1) * (C * ((A * B) * (Polynomial.X - 1)) + D * Φ) =
        (Polynomial.X - 1) * 1 := congrArg ((Polynomial.X - 1) * ·) h1
    have hlin : (C * (Polynomial.X - 1) ^ 2) * (A * B) + D * (Polynomial.X ^ N - 1) =
        Polynomial.X - 1 := by
      calc (C * (Polynomial.X - 1) ^ 2) * (A * B) + D * (Polynomial.X ^ N - 1)
          = (C * (Polynomial.X - 1) ^ 2) * (A * B) + D * ((Polynomial.X - 1) * Φ) := by rw [hXΦ]
        _ = (Polynomial.X - 1) * (C * ((A * B) * (Polynomial.X - 1)) + D * Φ) := by ring
        _ = (Polynomial.X - 1) * 1 := h2
        _ = Polynomial.X - 1 := mul_one _
    exact hlin ▸ dvd_add (dvd_mul_of_dvd_right hgAB _) (dvd_mul_of_dvd_right hgXN _)
  exact associated_of_dvd_dvd hg_dvd_X1 hX1_dvd_g

private lemma circulantPoly_indexVec_eq_sum_X_pow {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Matrix.circulantPoly (indexVec (ZMod 2) S) = ∑ u ∈ S, (Polynomial.X : (ZMod 2)[X]) ^ u.val := by
  rw [Matrix.circulantPoly_def]
  have hterm : ∀ k : Fin N,
      Polynomial.C (indexVec (ZMod 2) S k) * Polynomial.X ^ (k : ℕ) =
        if ((k : ℕ) : ZMod N) ∈ S then (Polynomial.X : (ZMod 2)[X]) ^ (k : ℕ) else 0 := fun k ↦ by
    simp only [indexVec_apply]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  let f : Fin N → ZMod N := fun k ↦ ((k : ℕ) : ZMod N)
  refine Finset.sum_bij (fun k _ ↦ f k)
    (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
    (fun k₁ _ k₂ _ h ↦ Fin.ext <| by
      have hv := congrArg ZMod.val h
      simpa [f, ZMod.val_natCast_of_lt k₁.is_lt, ZMod.val_natCast_of_lt k₂.is_lt] using hv)
    (fun z hz ↦ ⟨⟨z.val, z.val_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using hz⟩, by simp [f]⟩)
    (fun k _ ↦ by simp [f, ZMod.val_natCast_of_lt k.is_lt])

private lemma circulantPoly_indexVec_sub_eq_sum_union {N : ℕ} [NeZero N]
    {S₁ S₂ : Finset (ZMod N)} (hdisj : Disjoint S₁ S₂) :
    Matrix.circulantPoly (indexVec (ZMod 2) S₂) - Matrix.circulantPoly (indexVec (ZMod 2) S₁) =
      ∑ u ∈ S₁ ∪ S₂, (Polynomial.X : (ZMod 2)[X]) ^ u.val := by
  rw [circulantPoly_indexVec_eq_sum_X_pow, circulantPoly_indexVec_eq_sum_X_pow,
    Finset.sum_union hdisj]
  have hneg : -(∑ u ∈ S₁, (Polynomial.X : (ZMod 2)[X]) ^ u.val) =
      ∑ u ∈ S₁, (Polynomial.X : (ZMod 2)[X]) ^ u.val := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      change ((2 : ℕ) : (ZMod 2)[X]) = 0
      exact CharP.cast_eq_zero ((ZMod 2)[X]) 2
    apply eq_of_sub_eq_zero
    calc -(∑ u ∈ S₁, (Polynomial.X : (ZMod 2)[X]) ^ u.val) -
          ∑ u ∈ S₁, (Polynomial.X : (ZMod 2)[X]) ^ u.val
        = -(2 * ∑ u ∈ S₁, (Polynomial.X : (ZMod 2)[X]) ^ u.val) := by ring
      _ = 0 := by rw [h2, zero_mul, neg_zero]
  rw [sub_eq_add_neg, hneg, add_comm]

private lemma ex17_uniq_pair (j₁ j₂ : Fin 12) (h : j₁ ≠ j₂) :
    ex17N239Left j₁ - ex17N239Right j₁ = ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₁ - ex17N239Left j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₁ - ex17N239Left j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₁ - ex17N239Right j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₁ - ex17N239Left j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₁ - ex17N239Right j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₁ - ex17N239Left j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₁ - ex17N239Right j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₂ - ex17N239Left j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₂ - ex17N239Right j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₂ - ex17N239Left j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₂ - ex17N239Right j₁ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₂ - ex17N239Left j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Left j₂ - ex17N239Right j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₂ - ex17N239Left j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ ∧
    ex17N239Right j₂ - ex17N239Right j₂ ≠ ex17N239Left j₁ - ex17N239Right j₁ := by
  revert j₁ j₂ h; decide

private lemma ex17_diff_ne (j₁ j₂ : Fin 12) (h : j₁ < j₂) :
    ex17N239Left j₁ - ex17N239Right j₁ ≠ ex17N239Left j₂ - ex17N239Right j₂ ∧
    ex17N239Left j₁ - ex17N239Right j₁ ≠ ex17N239Right j₂ - ex17N239Left j₂ := by
  revert j₁ j₂ h; decide

private lemma ex17_two_mul_diff_ne (k : Fin 12) :
    (2 : ZMod 239) * (ex17N239Left k - ex17N239Right k) ≠ 0 := by
  revert k; decide

/-- Concrete verification on prime $N = 239 > 3$ ($239 \equiv 3 \pmod 4$, where $2$ has
multiplicative order $119 = (239 - 1) / 2$) and $m = 12$: the $12$ binomial exponent pairs
$\{230, 29\}, \{167, 36\}, \{179, 80\}, \{61, 3\}, \{121, 25\}, \{128, 66\}, \{158, 85\},
\{143, 38\}, \{175, 46\}, \{101, 92\}, \{159, 95\}, \{127, 53\} \subseteq \mathbb{Z}_{239}$ yield
a $(12, 10)$ binary MDS array code $\mathcal{C}_{10}$ with sub-packetization level $238$ (a binary
LDPC code of length $2856$ and dimension $2380$) whose parity-check matrix is $4$-cycle-free and
whose Tanner graph has exact girth $6$ (extended girth $6$ and $\mathbb{N}$-valued girth $6$). -/
theorem example17_zmod2_N239_m12_witness :
    let I : Fin 12 → Finset (ZMod 239) :=
      ![{230, 29}, {167, 36}, {179, 80}, {61, 3}, {121, 25}, {128, 66},
        {158, 85}, {143, 38}, {175, 46}, {101, 92}, {159, 95}, {127, 53}]
    let H := blockParityCheckMatrix (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)) 10 ∧
    IsFourCycleFree H ∧
    (tannerGraph H).egirth = 6 ∧
    (tannerGraph H).girth = 6 := by
  intro I H
  have : Fact (Nat.Prime 239) := ⟨prime_239⟩
  have hN_odd : Odd 239 := ⟨119, rfl⟩
  have hcop : Nat.Coprime 2 239 := by decide
  have hord : orderOf (ZMod.unitOfCoprime 2 hcop) = (239 - 1) / 2 := by
    rw [show (239 - 1) / 2 = 119 by rfl, orderOf_eq_iff (by decide : 0 < 119)]
    refine ⟨?_, fun m hm hpos ↦ ?_⟩
    · have h119 : (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 239)) ^ 119 = 1 := by decide
      exact h119
    · have hm' : ∀ k : Fin 119, 0 < k.1 →
          (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 239)) ^ k.1 ≠ 1 := by decide
      exact hm' ⟨m, hm⟩ hpos
  have hI_eq : I = fun j ↦ ({ex17N239Left j, ex17N239Right j} : Finset (ZMod 239)) :=
    funext fun j ↦ by fin_cases j <;> simp [I, ex17N239Left, ex17N239Right]
  have hne : ∀ j : Fin 12, ex17N239Left j ≠ ex17N239Right j := by decide
  have hcard : ∀ j : Fin 12, (I j).card = 2 := fun j ↦ by
    rw [hI_eq]
    exact Finset.card_pair (hne j)
  have heven : ∀ j : Fin 12, Even (I j).card := fun j ↦ by rw [hcard j]; exact even_two
  have hpair_disj : ∀ j₁ j₂ : Fin 12, j₁ ≠ j₂ →
      ex17N239Left j₁ ≠ ex17N239Left j₂ ∧ ex17N239Left j₁ ≠ ex17N239Right j₂ ∧
      ex17N239Right j₁ ≠ ex17N239Left j₂ ∧ ex17N239Right j₁ ≠ ex17N239Right j₂ := by decide
  have hdisj_set : ∀ j₁ j₂ : Fin 12, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := by
    intro j₁ j₂ hj
    rw [hI_eq]
    obtain ⟨h11, h12, h21, h22⟩ := hpair_disj j₁ j₂ hj
    simp [Finset.disjoint_left, h11, h12, h21, h22]
  have hcross : ∀ j₁ j₂ : Fin 12, j₁ < j₂ →
      pairCrossSumDisjointBool (ex17N239Left j₁) (ex17N239Right j₁)
        (ex17N239Left j₂) (ex17N239Right j₂) = true := by decide
  have hgcd_single : ∀ j : Fin 12,
      Associated
        (EuclideanDomain.gcd (Matrix.circulantPoly (indexVec (ZMod 2) (I j)))
          (Polynomial.X ^ 239 - 1))
        (Polynomial.X - 1) := fun j ↦ by
    rw [circulantPoly_indexVec_eq_sum_X_pow]
    refine associated_gcd_indicator_of_unique_diff_of_orderOf_two (N := 239)
      (by decide : 239 % 4 = 3) hcop hord (I j) (heven j)
      (sub_ne_zero.mpr (hne j)) ?_
    rw [hI_eq]
    refine ⟨ex17N239Left j, Finset.mem_insert_self _ _, ex17N239Right j,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl, fun u hu v hv huv ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have h2u := ex17_two_mul_diff_ne j
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (hne j (sub_eq_zero.mp (by rw [sub_self] at huv; exact huv.symm)))
    · exact ⟨rfl, rfl⟩
    · exact False.elim (h2u (by linear_combination -huv))
    · exact False.elim (hne j (sub_eq_zero.mp (by rw [sub_self] at huv; exact huv.symm)))
  have hgcd_union : ∀ j₁ j₂ : Fin 12, j₁ ≠ j₂ →
      Associated
        (EuclideanDomain.gcd
          (Matrix.circulantPoly (indexVec (ZMod 2) (I j₂)) -
            Matrix.circulantPoly (indexVec (ZMod 2) (I j₁)))
          (Polynomial.X ^ 239 - 1))
        (Polynomial.X - 1) := fun j₁ j₂ hj ↦ by
    have hdisj := hdisj_set j₁ j₂ hj
    rw [circulantPoly_indexVec_sub_eq_sum_union hdisj]
    have hcard_union : Even (I j₁ ∪ I j₂).card := by
      rw [Finset.card_union_of_disjoint hdisj, hcard j₁, hcard j₂]
      exact ⟨2, rfl⟩
    refine associated_gcd_indicator_of_unique_diff_of_orderOf_two (N := 239)
      (by decide : 239 % 4 = 3) hcop hord (I j₁ ∪ I j₂) hcard_union
      (sub_ne_zero.mpr (hne j₁)) ?_
    have hmem_l₁ : ex17N239Left j₁ ∈ I j₁ ∪ I j₂ :=
      Finset.mem_union_left _ (by rw [hI_eq]; exact Finset.mem_insert_self _ _)
    have hmem_r₁ : ex17N239Right j₁ ∈ I j₁ ∪ I j₂ :=
      Finset.mem_union_left _
        (by rw [hI_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ⟨ex17N239Left j₁, hmem_l₁, ex17N239Right j₁, hmem_r₁, rfl, fun u hu v hv huv ↦ ?_⟩
    have hcases := ex17_uniq_pair j₁ j₂ hj
    rcases hcases with ⟨_, hrl, hll, hrr, h12a, h12b, h12c, h12d, h21a, h21b, h21c, h21d,
      h22a, h22b, h22c, h22d⟩
    rw [hI_eq] at hu hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hv with (rfl | rfl) | (rfl | rfl)
    · exact False.elim (hll huv)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (h12a huv)
    · exact False.elim (h12b huv)
    · exact False.elim (hrl huv)
    · exact False.elim (hrr huv)
    · exact False.elim (h12c huv)
    · exact False.elim (h12d huv)
    · exact False.elim (h21a huv)
    · exact False.elim (h21b huv)
    · exact False.elim (h22a huv)
    · exact False.elim (h22b huv)
    · exact False.elim (h21c huv)
    · exact False.elim (h21d huv)
    · exact False.elim (h22c huv)
    · exact False.elim (h22d huv)
  have hgcd : ∀ t : Fin 2 ↪ Fin 12,
      Associated
        (EuclideanDomain.gcd
          (mooreProdPoly (fun k ↦ Matrix.circulantPoly (indexVec (ZMod 2) (I (t k)))))
          (Polynomial.X ^ 239 - 1))
        (Polynomial.X - 1) := fun t ↦ by
    let p : Fin 2 → (ZMod 2)[X] := fun k ↦ Matrix.circulantPoly (indexVec (ZMod 2) (I (t k)))
    have hp_eq : p = fun k : Fin 2 ↦ if k = 0 then p 0 else p 1 := funext fun k ↦ by
      fin_cases k <;> rfl
    change Associated (EuclideanDomain.gcd (mooreProdPoly p) (Polynomial.X ^ 239 - 1))
      (Polynomial.X - 1)
    rw [hp_eq, mooreProdPoly_two_zmod2]
    exact gcd_mul_X_sub_one_of_associated hN_odd (hgcd_single (t 0))
      (gcd_mul_X_sub_one_of_associated hN_odd (hgcd_single (t 1))
        (hgcd_union (t 0) (t 1) (t.injective.ne (by decide))))
  have h22 : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin 12, j₁ ≠ j₂ →
      TwoByTwoGolombSumDisjoint
        ((I j₁).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod 239) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod 239) * x)
        ((I j₁).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod 239) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod 239) * x) := by
    intro i₁ i₂ hi j₁ j₂ hj
    refine twoByTwoGolombSumDisjoint_image_two_pow_of_card_two (by decide : 3 < 239) I hcard
      (fun a b hab ↦ ?_) (fun a b hab ↦ ?_) hi hj
    · rw [hI_eq]
      exact disjoint_modDiffSet_pair_of_diff_ne (hne a) (hne b)
        (ex17_diff_ne a b hab).1 (ex17_diff_ne a b hab).2
    · rw [hI_eq]
      exact zero_not_mem_sub_pair_of_bool (hcross a b hab)
  obtain ⟨hmds, h4⟩ := thmsec_isMDSArrayCode_and_isFourCycleFree hN_odd (by decide : 1 < 2)
    (by decide : 2 < 12) I heven hgcd h22
  have heg_ge : (6 : ℕ∞) ≤ (tannerGraph H).egirth :=
    (six_le_egirth_tannerGraph_iff_isFourCycleFree H).mpr h4
  have hentry : ∀ (rIdx : Fin 238) (j : Fin 12) (cIdx : Fin 238) (z : ZMod 239),
      z ∈ I j → ((cIdx : ℕ) : ZMod 239) - ((rIdx : ℕ) : ZMod 239) = z →
      H (0, rIdx) (j, cIdx) ≠ 0 := by
    intro rIdx j cIdx z hz hdiff
    dsimp only [H]
    rw [blockParityCheckMatrix_apply, puncturedMooreBlock_apply, punctureMatrix_apply,
      show (2 : ℕ) ^ ((0 : Fin 2) : ℕ) = 1 from rfl, pow_one,
      cmOfIndexSet_entry_ne_zero_iff]
    simpa [Fin.val_castLE, hdiff] using hz
  have heg_le : (tannerGraph H).egirth ≤ 6 :=
    egirth_tannerGraph_le_six_of_sixCycle H
      (r₁ := (0, 100)) (r₂ := (0, 27)) (r₃ := (0, 36))
      (c₁ := (6, 185)) (c₂ := (9, 128)) (c₃ := (10, 195))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hentry 100 6 185 85 (by simp [I]) (by simp; ring))
      (hentry 27 6 185 158 (by simp [I]) (by simp; ring))
      (hentry 27 9 128 101 (by simp [I]) (by simp; ring))
      (hentry 36 9 128 92 (by simp [I]) (by simp; ring))
      (hentry 36 10 195 159 (by simp [I]) (by simp; ring))
      (hentry 100 10 195 95 (by simp [I]) (by simp; ring))
  have heg : (tannerGraph H).egirth = 6 := le_antisymm heg_le heg_ge
  exact ⟨hmds, h4, heg, tannerGraph_girth_eq_of_egirth_eq_natCast heg⟩

private lemma prime_163 : Nat.Prime 163 := by
  have hsmall : ∀ d : Fin 13, 2 ≤ d.1 → ¬ d.1 ∣ 163 := by decide
  rw [Nat.prime_def_lt']
  refine ⟨by decide, fun m hm2 hm163 ⟨q, hmq⟩ ↦ ?_⟩
  by_cases hm13 : m < 13
  · exact hsmall ⟨m, hm13⟩ hm2 ⟨q, hmq⟩
  · have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
    have hq13 : q < 13 := by
      by_contra hq_ge
      have := Nat.mul_le_mul (not_lt.mp hm13) (not_lt.mp hq_ge)
      omega
    exact hsmall ⟨q, hq13⟩ hq2 ⟨m, by rw [hmq, mul_comm]⟩

private def ex19Left : Fin 12 → ZMod 163
  | 0 => 100 | 1 => 70 | 2 => 61 | 3 => 49 | 4 => 34 | 5 => 60
  | 6 => 101 | 7 => 42 | 8 => 37 | 9 => 134 | 10 => 85 | 11 => 24

private def ex19Right : Fin 12 → ZMod 163
  | 0 => 126 | 1 => 128 | 2 => 97 | 3 => 50 | 4 => 137 | 5 => 132
  | 6 => 143 | 7 => 103 | 8 => 76 | 9 => 159 | 10 => 88 | 11 => 154

/-- Concrete verification on prime $N = 163 > 3$ (where $2$ is a primitive root modulo $163$ of
order $162$) and $m = 12$: the $12$ binomial exponent pairs
$\{100, 126\}, \{70, 128\}, \{61, 97\}, \{49, 50\}, \{34, 137\}, \{60, 132\}, \{101, 143\},
\{42, 103\}, \{37, 76\}, \{134, 159\}, \{85, 88\}, \{24, 154\} \subseteq \mathbb{Z}_{163}$ yield a
$4$-cycle-free $(12, 10)$ binary MDS array code with sub-packetization level $162$ (a binary LDPC
code of length $1944$ and dimension $1620$). -/
theorem example19_zmod2_N163_m12_witness :
    let I : Fin 12 → Finset (ZMod 163) :=
      ![{100, 126}, {70, 128}, {61, 97}, {49, 50}, {34, 137}, {60, 132},
        {101, 143}, {42, 103}, {37, 76}, {134, 159}, {85, 88}, {24, 154}]
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)) 10 ∧
    IsFourCycleFree
      (blockParityCheckMatrix
        (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)) := by
  intro I
  have hne : ∀ j : Fin 12, ex19Left j ≠ ex19Right j := by decide
  have hpair : ∀ j₁ j₂ : Fin 12, j₁ < j₂ →
      (ex19Left j₁ ≠ ex19Left j₂ ∨ ex19Right j₁ ≠ ex19Right j₂) ∧
      (ex19Left j₁ ≠ ex19Right j₂ ∨ ex19Right j₁ ≠ ex19Left j₂) := by decide
  have hdiff : ∀ j₁ j₂ : Fin 12, j₁ < j₂ →
      ex19Left j₁ - ex19Right j₁ ≠ ex19Left j₂ - ex19Right j₂ ∧
      ex19Left j₁ - ex19Right j₁ ≠ ex19Right j₂ - ex19Left j₂ := by decide
  have hcross : ∀ j₁ j₂ : Fin 12, j₁ < j₂ →
      pairCrossSumDisjointBool (ex19Left j₁) (ex19Right j₁) (ex19Left j₂) (ex19Right j₂) = true :=
    by decide
  have hord : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 163)) = 163 - 1 :=
    orderOf_eq_two_mul_three_pow (e := 4) (by decide) (by decide) (by decide) (by decide)
  have hI : I = fun j ↦ ({ex19Left j, ex19Right j} : Finset (ZMod 163)) := funext fun j ↦ by
    fin_cases j <;> simp [I, ex19Left, ex19Right]
  rw [hI]
  have : Fact (Nat.Prime 163) := ⟨prime_163⟩
  exact binomial_r2_pair_family_isMDSArrayCode_and_isFourCycleFree
    (by decide : 3 < 163) (by decide : Nat.Coprime 2 163) hord (by decide : 2 < 12)
    ex19Left ex19Right hne hpair hdiff hcross

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ with composite block length $N = 133 = 7 \times 19$, the
binomial $a_4(X) = X^{46} + X^{116} \in (\mathrm{ZMod}\ 2)[X]$ satisfies $(X^7 - 1) \mid a_4(X)$
and $(X^7 - 1) \mid (X^{133} - 1)$, so $\gcd(a_4(X), X^{133} - 1)$ is not associated to $X - 1$. -/
theorem example17_N133_a4_gcd_ne_X_sub_one :
    let a₄ : (ZMod 2)[X] := Polynomial.X ^ 46 + Polynomial.X ^ 116
    (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]) ∣ a₄ ∧
    (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]) ∣ (Polynomial.X ^ 133 - 1 : (ZMod 2)[X]) ∧
    ¬ Associated
      (EuclideanDomain.gcd a₄ (Polynomial.X ^ 133 - 1 : (ZMod 2)[X]))
      (Polynomial.X - 1 : (ZMod 2)[X]) := by
  intro a₄
  have hchar : (1 : (ZMod 2)[X]) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, CharP.cast_eq_zero ((ZMod 2)[X]) 2]
  have ha₄_eq : a₄ = Polynomial.X ^ 46 * ((Polynomial.X ^ 7) ^ 10 - 1 ^ 10) := by
    change Polynomial.X ^ 46 + Polynomial.X ^ 116 = _
    calc (Polynomial.X : (ZMod 2)[X]) ^ 46 + Polynomial.X ^ 116
        = Polynomial.X ^ 46 * ((Polynomial.X ^ 7) ^ 10 - 1 ^ 10) +
            ((1 : (ZMod 2)[X]) + 1) * Polynomial.X ^ 46 := by ring
      _ = Polynomial.X ^ 46 * ((Polynomial.X ^ 7) ^ 10 - 1 ^ 10) := by
          rw [hchar, zero_mul, add_zero]
  have hdvd_a₄ : (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]) ∣ a₄ :=
    ha₄_eq ▸ dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ 7 : (ZMod 2)[X]) 1 10) _
  have hdvd_133 : (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]) ∣ (Polynomial.X ^ 133 - 1) := by
    rw [show (Polynomial.X : (ZMod 2)[X]) ^ 133 - 1 = (Polynomial.X ^ 7) ^ 19 - 1 ^ 19 by ring]
    exact sub_dvd_pow_sub_pow (Polynomial.X ^ 7 : (ZMod 2)[X]) 1 19
  refine ⟨hdvd_a₄, hdvd_133, fun hassoc ↦ ?_⟩
  have hdvd_X1 : (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]) ∣ (Polynomial.X - 1) :=
    (EuclideanDomain.dvd_gcd hdvd_a₄ hdvd_133).trans hassoc.dvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd_X1 (Polynomial.X_sub_C_ne_zero 1)
  have hdeg7 : (Polynomial.X ^ 7 - 1 : (ZMod 2)[X]).natDegree = 7 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_pow_sub_C (n := 7) (a := (1 : ZMod 2))
  have hdeg1 : (Polynomial.X - 1 : (ZMod 2)[X]).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  omega

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ with $N = 1453$, when two binomials coincide as
$a_3(X) = X^{1322} + X^{63} = a_4(X)$, their Moore product $a_3(X) a_4(X) (a_4(X) - a_3(X))$
vanishes identically and its greatest common divisor with $X^{1453} - 1$ is not associated to
$X - 1$. -/
theorem example18_N1453_a3_eq_a4 :
    let a₃ : (ZMod 2)[X] := Polynomial.X ^ 1322 + Polynomial.X ^ 63
    let a₄ : (ZMod 2)[X] := Polynomial.X ^ 1322 + Polynomial.X ^ 63
    a₃ * a₄ * (a₄ - a₃) = 0 ∧
    ¬ Associated
      (EuclideanDomain.gcd (a₃ * a₄ * (a₄ - a₃)) (Polynomial.X ^ 1453 - 1 : (ZMod 2)[X]))
      (Polynomial.X - 1 : (ZMod 2)[X]) := by
  intro a₃ a₄
  have h0 : a₃ * a₄ * (a₄ - a₃) = 0 := by ring
  refine ⟨h0, fun hassoc ↦ ?_⟩
  rw [h0] at hassoc
  have hdvd_X1 : (Polynomial.X ^ 1453 - 1 : (ZMod 2)[X]) ∣ (Polynomial.X - 1) :=
    (EuclideanDomain.dvd_gcd (dvd_zero _) dvd_rfl).trans hassoc.dvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd_X1 (Polynomial.X_sub_C_ne_zero 1)
  have hdeg1453 : (Polynomial.X ^ 1453 - 1 : (ZMod 2)[X]).natDegree = 1453 := by
    simpa only [Polynomial.C_1] using
      Polynomial.natDegree_X_pow_sub_C (n := 1453) (a := (1 : ZMod 2))
  have hdeg1 : (Polynomial.X - 1 : (ZMod 2)[X]).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  omega

end ConcreteExamples

end Papers.arxiv_2511_22183

end
