module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranshu Gaba, Arnab Sur, "Recognizing
   Numbers", arXiv:2502.07314, https://arxiv.org/abs/2502.07314. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_07314/README.md.
-/

public import Papers.arxiv_2502_07314.MultiplicativeGeneral
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-!
# Recognizing Numbers: Multiplicative Positive Integers `(ℕ+, ×, 1)` and `N*` (Section 4.1)

Formalization of Section 4.1 (`main.tex:328-379`) of Pranshu Gaba and Arnab Sur,
*"Recognizing Numbers"* (`arXiv:2502.07314`).

## Main definitions

- `nthPrime`, `pnatMulEquivNatSeq`: prime-factorization isomorphism `(ℕ+, ×, 1) ≃* N*`
  (`main.tex:342`).
- `posIntMulEquivPNat`: isomorphism `(ℤ_{>0}, ×, 1) ≃* (ℕ+, ×, 1)`.

## Main results

- `not_isAddRecognizable_natSeq_len` (Proposition `prop:non-recognizable-subsets-of-N*` (1),
  `main.tex:358`): `{σ ∈ N* | P(|σ|)}` is unrecognizable for every non-trivial `P : ℕ → Prop`.
- `not_isAddRecognizable_natSeq_forall_iff`, `not_isAddRecognizable_natSeq_exists_iff`,
  `not_isAddRecognizable_natSeq_forall_prefix`, `not_isAddRecognizable_natSeq_exists_prefix`,
  with counterexamples `isAddRecognizable_natSeq_forall_odd_counterexample` and
  `isAddRecognizable_natSeq_exists_even_counterexample` (Proposition
  `prop:non-recognizable-subsets-of-N*` (2)–(3), `main.tex:359-360`).
- `not_isRecognizable_perfectSquares_pnat`, `not_isAddRecognizable_natSeq_even_len`
  (`main.tex:376`).
- `uncountable_addRecSet_natSeq`, `uncountable_recSet_pnat`, `uncountable_recSet_int_mul`
  (`main.tex:378`).
-/

public section

namespace Papers.arxiv_2502_07314

/-! ### Prime Enumeration and Factorization Isomorphism `(ℕ+, ×, 1) ≃* N*` -/

/-- The `k`-th prime number (1-indexed: `nthPrime 1 = 2`, `nthPrime 2 = 3`, …). -/
noncomputable def nthPrime (k : ℕ+) : ℕ :=
  Nat.nth Nat.Prime (k.val - 1)

/-- Every `nthPrime k` is prime. -/
theorem nthPrime_prime (k : ℕ+) : (nthPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k.val - 1)

/-- `nthPrime` is strictly monotone on `ℕ+`. -/
theorem nthPrime_strictMono : StrictMono nthPrime := by
  intro a b hab
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ha : 1 ≤ (a : ℕ) := a.pos
  have hb : (a : ℕ) < (b : ℕ) := hab
  omega

/-- `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

/-- Every prime number appears as `nthPrime k` for a unique `k : ℕ+`. -/
theorem exists_nthPrime_eq {p : ℕ} (hp : p.Prime) : ∃ k : ℕ+, nthPrime k = p := by
  refine ⟨⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩, ?_⟩
  simp only [nthPrime]
  exact Nat.nth_count hp

/-- Lower bound `k ≤ nthPrime k` for every `k : ℕ+`. -/
theorem le_nthPrime (k : ℕ+) : (k : ℕ) ≤ nthPrime k := by
  have hmono : ∀ n : ℕ, n + 1 ≤ Nat.nth Nat.Prime n := by
    intro n
    induction n with
    | zero =>
      have h2 : (Nat.nth Nat.Prime 0).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
      exact le_trans (by decide) h2.two_le
    | succ n ih =>
      have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
      omega
  have hk1 : k.val = (k.val - 1) + 1 := (Nat.sub_add_cancel k.pos).symm
  rw [hk1]
  exact hmono (k.val - 1)

private lemma natSeq_prod_pos (σ : NatSeq) : 0 < σ.prod (fun k e ↦ (nthPrime k) ^ e) := by
  rw [Finsupp.prod]
  exact Finset.prod_pos fun k _ ↦ pow_pos (nthPrime_prime k).pos _

private lemma factorization_natSeq_prod (σ : NatSeq) (j : ℕ+) :
    (σ.prod (fun k e ↦ (nthPrime k) ^ e)).factorization (nthPrime j) = σ j := by
  classical
  rw [Finsupp.prod]
  rw [Nat.factorization_prod (fun k _ ↦ (pow_pos (nthPrime_prime k).pos _).ne')]
  change Finsupp.applyAddHom (nthPrime j)
    (∑ k ∈ σ.support, ((nthPrime k) ^ (σ k)).factorization) = σ j
  rw [map_sum]
  have hterm : ∀ k ∈ σ.support,
      Finsupp.applyAddHom (nthPrime j) ((nthPrime k) ^ (σ k)).factorization =
        if k = j then σ k else 0 := by
    intro k _
    change ((nthPrime k) ^ (σ k)).factorization (nthPrime j) = _
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (nthPrime_prime k).factorization, Finsupp.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : nthPrime k ≠ nthPrime j := fun h ↦ hkj (nthPrime_injective h)
      simp [hkj, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ∈ σ.support
  · simp [hj]
  · simp [hj, Finsupp.notMem_support_iff.mp hj]

/-- Prime-factorization isomorphism `(ℕ+, ×, 1) ≃* Multiplicative NatSeq` (`main.tex:342`). -/
noncomputable def pnatMulEquivNatSeq : ℕ+ ≃* Multiplicative NatSeq where
  toFun n :=
    Multiplicative.ofAdd (n.val.factorization.comapDomain nthPrime nthPrime_injective.injOn)
  invFun σ := ⟨(Multiplicative.toAdd σ).prod (fun k e ↦ (nthPrime k) ^ e), natSeq_prod_pos _⟩
  left_inv n := by
    classical
    apply Subtype.ext
    change (n.val.factorization.comapDomain nthPrime nthPrime_injective.injOn).prod
      (fun k e ↦ (nthPrime k) ^ e) = n.val
    rw [Finsupp.prod]
    have hprod : ∏ k ∈ (n.val.factorization.comapDomain nthPrime nthPrime_injective.injOn).support,
        (nthPrime k) ^ (n.val.factorization (nthPrime k)) =
        ∏ p ∈ n.val.factorization.support, p ^ (n.val.factorization p) := by
      refine Finset.prod_nbij (fun k ↦ nthPrime k) ?_ ?_ ?_ ?_
      · intro k hk
        simpa [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] using hk
      · intro a _ b _ hab
        exact nthPrime_injective hab
      · intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        obtain ⟨k, rfl⟩ := exists_nthPrime_eq hp_prime
        refine ⟨k, ?_, rfl⟩
        simpa [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] using hp
      · intro k _
        rfl
    have hfac_eq : (n.val.factorization.prod (fun p k ↦ p ^ k)).factorization =
        n.val.factorization :=
      Nat.factorization_prod_pow_eq_self (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
    have hprod_ne : n.val.factorization.prod (fun p k ↦ p ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact (Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
    have hself : ∏ p ∈ n.val.factorization.support, p ^ (n.val.factorization p) = n.val := by
      change n.val.factorization.prod (fun p k ↦ p ^ k) = n.val
      exact Nat.factorization_inj hprod_ne n.ne_zero hfac_eq
    simpa [Finsupp.comapDomain_apply] using hprod.trans hself
  right_inv σ := by
    apply Multiplicative.toAdd.injective
    ext j
    simp only [toAdd_ofAdd, Finsupp.comapDomain_apply]
    exact factorization_natSeq_prod (Multiplicative.toAdd σ) j
  map_mul' m n := by
    apply Multiplicative.toAdd.injective
    ext j
    simp only [toAdd_ofAdd, toAdd_mul, Finsupp.add_apply, Finsupp.comapDomain_apply]
    have hmul : ((m * n : ℕ+) : ℕ).factorization = m.val.factorization + n.val.factorization :=
      Nat.factorization_mul m.ne_zero n.ne_zero
    rw [hmul, Finsupp.add_apply]

/-- Evaluating `pnatMulEquivNatSeq n` at coordinate `k : ℕ+` returns the exponent of
`nthPrime k` in the prime factorization of `n`. -/
theorem pnatMulEquivNatSeq_apply (n k : ℕ+) :
    Multiplicative.toAdd (pnatMulEquivNatSeq n) k = n.val.factorization (nthPrime k) := by
  change (n.val.factorization.comapDomain nthPrime nthPrime_injective.injOn) k = _
  rfl

/-- Isomorphism `(ℤ_{>0}, ×, 1) ≃* (ℕ+, ×, 1)`. -/
def posIntMulEquivPNat : posSubmonoid ℤ ≃* ℕ+ where
  toFun x := ⟨x.val.toNat, Int.lt_toNat.mpr (mem_posSubmonoid.mp x.prop)⟩
  invFun n := ⟨(n : ℤ), mem_posSubmonoid.mpr (Nat.cast_pos.mpr n.pos)⟩
  left_inv x := by
    apply Subtype.ext
    exact Int.toNat_of_nonneg (mem_posSubmonoid.mp x.prop).le
  right_inv n := by
    apply Subtype.ext
    exact Int.toNat_natCast n.val
  map_mul' x y := by
    apply Subtype.ext
    exact Int.toNat_mul (mem_posSubmonoid.mp x.prop).le (mem_posSubmonoid.mp y.prop).le

/-- Recognizability in `(ℕ+, ×, 1)` is equivalent to additive recognizability in `N*`
(`main.tex:342`). -/
theorem isRecognizable_pnat_iff_natSeq (X : Set ℕ+) :
    IsRecognizable X ↔
      IsAddRecognizable ((Multiplicative.ofAdd ⁻¹' (pnatMulEquivNatSeq '' X)) : Set NatSeq) := by
  rw [isAddRecognizable_iff_multiplicative,
    ← isRecognizable_mulEquiv_image_iff pnatMulEquivNatSeq]
  rfl

/-! ### Shared Sequence Helpers for `N*` and `Z*` -/

/-- Construct a finitely supported function on `ℕ+` from any function vanishing above `j`. -/
noncomputable def finsuppOfBounded {M : Type*} [Zero M] (j : ℕ+) (f : ℕ+ → M)
    (hf : ∀ l : ℕ+, j < l → f l = 0) : ℕ+ →₀ M :=
  Finsupp.ofSupportFinite f <| by
    have hsub : Function.support f ⊆ {l : ℕ+ | l ≤ j} := by
      intro l hl
      by_contra hgt
      exact hl (hf l (lt_of_not_ge hgt))
    have hfin : ({l : ℕ+ | l ≤ j}).Finite := by
      refine Set.Finite.of_finite_image (f := fun l : ℕ+ ↦ (l : ℕ)) ?_
        (fun _ _ _ _ h ↦ Subtype.ext h)
      refine (Set.finite_Iic (j : ℕ)).subset ?_
      rintro _ ⟨l, hl, rfl⟩
      exact hl
    exact hfin.subset hsub

/-- Evaluation lemma for `finsuppOfBounded`. -/
theorem finsuppOfBounded_apply {M : Type*} [Zero M] (j : ℕ+) (f : ℕ+ → M)
    (hf : ∀ l : ℕ+, j < l → f l = 0) (l : ℕ+) :
    finsuppOfBounded j f hf l = f l := by
  rfl

/-- Pigeonhole lemma: for any finite-index equivalence relation `s` on `ℕ+` and any bound
`p : ℕ`, there exist `i < j` in `ℕ+` strictly above `p` with `s.r i j`. -/
theorem exists_lt_equiv_above (s : Setoid ℕ+) [Finite (Quotient s)] (p : ℕ) :
    ∃ i j : ℕ+, p < (i : ℕ) ∧ i < j ∧ s.r i j := by
  let f : ℕ → Quotient s := fun n ↦ Quotient.mk' (s := s) ⟨p + n + 1, Nat.succ_pos _⟩
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  refine ⟨⟨p + a + 1, Nat.succ_pos _⟩, ⟨p + b + 1, Nat.succ_pos _⟩, ?_, ?_, Quotient.exact hab⟩
  · change p < p + a + 1; omega
  · change p + a + 1 < p + b + 1; omega

/-! ### Proposition `prop:non-recognizable-subsets-of-N*` (`main.tex:356-376`) -/

private lemma exists_equiv_triple_nat (s : Setoid ℕ+) [Finite (Quotient s)] {P : ℕ → Prop}
    (hP : IsNonTrivialProp P) :
    ∃ n₁ n₂ n₃ : ℕ+, n₁ < n₂ ∧ n₂ < n₃ ∧ P n₁ ∧ ¬ P n₂ ∧ P n₃ ∧ s.r n₁ n₃ := by
  rcases isNonTrivialProp_iff.mp hP with ⟨hPinf, hNinf⟩
  have hPpos_inf : Set.Infinite {k : ℕ+ | P k} := by
    intro hfin
    have hsub : {n : ℕ | P n} ⊆ ({0} : Set ℕ) ∪ (fun k : ℕ+ ↦ (k : ℕ)) '' {k : ℕ+ | P k} := by
      intro n hn
      cases n with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr ⟨⟨m + 1, Nat.succ_pos m⟩, hn, rfl⟩
    exact hPinf ((Set.finite_singleton 0).union (hfin.image _) |>.subset hsub)
  have _instInf : Infinite {k : ℕ+ | P k} := Set.infinite_coe_iff.mpr hPpos_inf
  have hex_class : ∃ q : Quotient s,
      Set.Infinite {k : ℕ+ | P k ∧ Quotient.mk' (s := s) k = q} := by
    by_contra hall
    push Not at hall
    have hfin_all : ({k : ℕ+ | P k}).Finite := by
      have hcov : {k : ℕ+ | P k} =
          ⋃ q : Quotient s, {k : ℕ+ | P k ∧ Quotient.mk' (s := s) k = q} := by
        ext k
        simp
      rw [hcov]
      exact Set.finite_iUnion hall
    exact hPpos_inf hfin_all
  obtain ⟨q, hq_inf⟩ := hex_class
  obtain ⟨n₁, hn₁P, hn₁q⟩ := hq_inf.nonempty
  obtain ⟨m₂, hm₂N, hm₂gt⟩ := hNinf.exists_gt (n₁ : ℕ)
  let n₂ : ℕ+ := ⟨m₂, lt_trans n₁.pos hm₂gt⟩
  have hn₁₂ : n₁ < n₂ := hm₂gt
  have hq_nat_inf : Set.Infinite
      ((fun k : ℕ+ ↦ (k : ℕ)) '' {k : ℕ+ | P k ∧ Quotient.mk' (s := s) k = q}) :=
    hq_inf.image (fun _ _ _ _ h ↦ Subtype.ext h)
  obtain ⟨m₃, ⟨n₃, ⟨hn₃P, hn₃q⟩, rfl⟩, hn₂₃⟩ := hq_nat_inf.exists_gt (n₂ : ℕ)
  refine ⟨n₁, n₂, n₃, hn₁₂, hn₂₃, hn₁P, hm₂N, hn₃P, ?_⟩
  exact Quotient.exact (hn₁q.trans hn₃q.symm)

/-- Proposition `prop:non-recognizable-subsets-of-N*` (Part 1, `main.tex:358`):
for every non-trivial property `P` of `ℕ`, `{σ ∈ N* | P (|σ|)}` is not recognizable. -/
theorem not_isAddRecognizable_natSeq_len {P : ℕ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : NatSeq | P (natSeqLen σ)} := by
  intro hrec
  obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_nat hrec
  obtain ⟨n₁, n₂, n₃, h12, h23, _, hP2, hP3, h13⟩ := exists_equiv_triple_nat s hP
  let π : NatSeq →+ (Quotient s →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  let s₁ : NatSeq := natSeqUnit n₂ + natSeqUnit n₃
  let s₂ : NatSeq := natSeqUnit n₁ + natSeqUnit n₂
  have hs₁ : s₁ ∈ {σ : NatSeq | P (natSeqLen σ)} := by
    change P (natSeqLen (natSeqUnit n₂ + natSeqUnit n₃))
    rw [natSeqLen_unit_add_unit h23]
    exact hP3
  have hs₂ : s₂ ∉ {σ : NatSeq | P (natSeqLen σ)} := by
    change ¬ P (natSeqLen (natSeqUnit n₁ + natSeqUnit n₂))
    rw [natSeqLen_unit_add_unit h12]
    exact hP2
  have hπ : π s₁ = π s₂ := by
    have hq : Quotient.mk' (s := s) n₁ = Quotient.mk' (s := s) n₃ := Quotient.sound h13
    simp only [s₁, s₂, map_add, π, natSeqUnit_eq_single, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, hq]
    exact add_comm _ _
  have hmem : s₂ ∈ {σ : NatSeq | P (natSeqLen σ)} := by
    rw [hsat]
    exact ⟨s₁, hs₁, hπ⟩
  exact hs₂ hmem

/-- `Even : ℕ → Prop` is a non-trivial property of `ℕ` (`main.tex:354`). -/
theorem isNonTrivialProp_even_nat : IsNonTrivialProp (Even : ℕ → Prop) := by
  rw [isNonTrivialProp_iff]
  constructor
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
      (fun a b h ↦ by dsimp at h; omega) (fun n ↦ ⟨n, by omega⟩)
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
      (fun a b h ↦ by dsimp at h; omega) (fun n ↦ ?_)
    rintro ⟨k, hk⟩
    omega

/-- `Odd : ℕ → Prop` is a non-trivial property of `ℕ`. -/
theorem isNonTrivialProp_odd_nat : IsNonTrivialProp (Odd : ℕ → Prop) := by
  have heq : (Odd : ℕ → Prop) = fun n ↦ ¬ Even n := by
    ext n
    constructor
    · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
    · intro hne
      refine ⟨n / 2, ?_⟩
      by_contra h
      exact hne ⟨n / 2, by omega⟩
  rw [heq]
  exact isNonTrivialProp_not_iff.mpr isNonTrivialProp_even_nat

/-- Counterexample to the literal unconstrained Part 2 of Proposition
`prop:non-recognizable-subsets-of-N*` (`main.tex:359`): `Odd` is non-trivial on `ℕ`, yet
`{σ ∈ N* | ∀ i, Odd (σ i)} = ∅`, which is recognizable. -/
theorem isAddRecognizable_natSeq_forall_odd_counterexample :
    IsNonTrivialProp (Odd : ℕ → Prop) ∧
      IsAddRecognizable {σ : NatSeq | ∀ i : ℕ+, Odd (σ i)} := by
  refine ⟨isNonTrivialProp_odd_nat, ?_⟩
  have hempty : {σ : NatSeq | ∀ i : ℕ+, Odd (σ i)} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : σ ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
      natSeqLen_le_iff.mp le_rfl ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
    have hodd := h ⟨natSeqLen σ + 1, Nat.succ_pos _⟩
    rw [h0] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  rw [hempty]
  exact isAddRecognizable_empty

/-- Counterexample to the literal unconstrained Part 3 of Proposition
`prop:non-recognizable-subsets-of-N*` (`main.tex:360`): `Even` is non-trivial on `ℕ`, yet
`{σ ∈ N* | ∃ i, Even (σ i)} = N*`, which is recognizable. -/
theorem isAddRecognizable_natSeq_exists_even_counterexample :
    IsNonTrivialProp (Even : ℕ → Prop) ∧
      IsAddRecognizable {σ : NatSeq | ∃ i : ℕ+, Even (σ i)} := by
  refine ⟨isNonTrivialProp_even_nat, ?_⟩
  have huniv : {σ : NatSeq | ∃ i : ℕ+, Even (σ i)} = Set.univ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨natSeqLen σ + 1, Nat.succ_pos _⟩, ?_⟩
    have h0 : σ ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
      natSeqLen_le_iff.mp le_rfl ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
    rw [h0]
    exact ⟨0, rfl⟩
  rw [huniv]
  exact isAddRecognizable_univ

/-- Sharp repair of Proposition `prop:non-recognizable-subsets-of-N*` (Part 2, `main.tex:359`):
if `P` is non-trivial on `ℕ` and `P 0` holds, then `{σ ∈ N* | ∀ i, P (σ i)}` is not
recognizable. -/
theorem not_isAddRecognizable_natSeq_forall_of_zero {P : ℕ → Prop}
    (hP : IsNonTrivialProp P) (h0 : P 0) :
    ¬ IsAddRecognizable {σ : NatSeq | ∀ i : ℕ+, P (σ i)} := by
  classical
  intro hrec
  obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_nat hrec
  obtain ⟨i, j, _, hij, hsij⟩ := exists_lt_equiv_above s 0
  rcases isNonTrivialProp_iff.mp hP with ⟨hPinf, hNinf⟩
  obtain ⟨n₂, hn₂N⟩ := hNinf.nonempty
  obtain ⟨n₃, hn₃P, hn₃gt⟩ := hPinf.exists_gt n₂
  let π : NatSeq →+ (Quotient s →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  let s₁ : NatSeq := Finsupp.single j n₃
  let s₂ : NatSeq := Finsupp.single i n₂ + Finsupp.single j (n₃ - n₂)
  have hs₁ : s₁ ∈ {σ : NatSeq | ∀ l : ℕ+, P (σ l)} := by
    intro l
    by_cases hlj : l = j
    · subst hlj
      simp only [s₁, Finsupp.single_eq_same]
      exact hn₃P
    · simp only [s₁, Finsupp.single_eq_of_ne hlj]
      exact h0
  have hs₂ : s₂ ∉ {σ : NatSeq | ∀ l : ℕ+, P (σ l)} := by
    intro h
    have hi := h i
    simp only [s₂, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij.ne, add_zero] at hi
    exact hn₂N hi
  have hπ : π s₁ = π s₂ := by
    have hq : Quotient.mk' (s := s) i = Quotient.mk' (s := s) j := Quotient.sound hsij
    simp only [s₁, s₂, map_add, π, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, hq, ← Finsupp.single_add]
    congr 1
    omega
  have hmem : s₂ ∈ {σ : NatSeq | ∀ l : ℕ+, P (σ l)} := by
    rw [hsat]
    exact ⟨s₁, hs₁, hπ⟩
  exact hs₂ hmem

/-- Exact necessary and sufficient condition for Part 2 of Proposition
`prop:non-recognizable-subsets-of-N*` (`main.tex:359`): for any non-trivial `P : ℕ → Prop`,
`{σ ∈ N* | ∀ i, P (σ i)}` is unrecognizable iff `P 0` holds. -/
theorem not_isAddRecognizable_natSeq_forall_iff {P : ℕ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : NatSeq | ∀ i : ℕ+, P (σ i)} ↔ P 0 := by
  constructor
  · intro hnot
    by_contra h0
    have hempty : {σ : NatSeq | ∀ i : ℕ+, P (σ i)} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hzero : σ ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
        natSeqLen_le_iff.mp le_rfl ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
      exact h0 (hzero ▸ h ⟨natSeqLen σ + 1, Nat.succ_pos _⟩)
    rw [hempty] at hnot
    exact hnot isAddRecognizable_empty
  · exact not_isAddRecognizable_natSeq_forall_of_zero hP

/-- Sharp repair of Proposition `prop:non-recognizable-subsets-of-N*` (Part 3, `main.tex:360`):
if `P` is non-trivial on `ℕ` and `¬ P 0`, then `{σ ∈ N* | ∃ i, P (σ i)}` is not recognizable. -/
theorem not_isAddRecognizable_natSeq_exists_of_not_zero {P : ℕ → Prop}
    (hP : IsNonTrivialProp P) (h0 : ¬ P 0) :
    ¬ IsAddRecognizable {σ : NatSeq | ∃ i : ℕ+, P (σ i)} := by
  intro hrec
  have hcompl : IsAddRecognizable ({σ : NatSeq | ∃ i : ℕ+, P (σ i)}ᶜ) := hrec.compl
  have heq : {σ : NatSeq | ∃ i : ℕ+, P (σ i)}ᶜ = {σ : NatSeq | ∀ i : ℕ+, ¬ P (σ i)} := by
    ext σ
    simp
  rw [heq] at hcompl
  exact not_isAddRecognizable_natSeq_forall_of_zero (isNonTrivialProp_not_iff.mpr hP) h0 hcompl

/-- Exact necessary and sufficient condition for Part 3 of Proposition
`prop:non-recognizable-subsets-of-N*` (`main.tex:360`): for any non-trivial `P : ℕ → Prop`,
`{σ ∈ N* | ∃ i, P (σ i)}` is unrecognizable iff `¬ P 0`. -/
theorem not_isAddRecognizable_natSeq_exists_iff {P : ℕ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : NatSeq | ∃ i : ℕ+, P (σ i)} ↔ ¬ P 0 := by
  constructor
  · intro hnot h0
    have huniv : {σ : NatSeq | ∃ i : ℕ+, P (σ i)} = Set.univ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⟨natSeqLen σ + 1, Nat.succ_pos _⟩, ?_⟩
      have hzero : σ ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
        natSeqLen_le_iff.mp le_rfl ⟨natSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
      rwa [hzero]
    rw [huniv] at hnot
    exact hnot isAddRecognizable_univ
  · exact not_isAddRecognizable_natSeq_exists_of_not_zero hP

/-- Bounded-prefix reading of Proposition `prop:non-recognizable-subsets-of-N*` (Part 2):
quantifying over active coordinates `1 ≤ i ≤ |σ|`, `{σ ∈ N* | ∀ i ≤ |σ|, P (σ i)}` is
unrecognizable for *every* non-trivial property `P` of `ℕ`. -/
theorem not_isAddRecognizable_natSeq_forall_prefix {P : ℕ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : NatSeq | ∀ i : ℕ+, (i : ℕ) ≤ natSeqLen σ → P (σ i)} := by
  classical
  intro hrec
  obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_nat hrec
  obtain ⟨i, j, _, hij, hsij⟩ := exists_lt_equiv_above s 0
  rcases isNonTrivialProp_iff.mp hP with ⟨hPinf, hNinf⟩
  obtain ⟨n₁, hn₁P, hn₁pos⟩ := hPinf.exists_gt 0
  obtain ⟨n₂, hn₂N, hn₂gt⟩ := hNinf.exists_gt n₁
  obtain ⟨n₃, hn₃P, hn₃gt⟩ := hPinf.exists_gt n₂
  let π : NatSeq →+ (Quotient s →₀ ℕ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  let f₁ : ℕ+ → ℕ := fun l ↦ if l ≤ j then (if l = j then n₃ else n₁) else 0
  let f₂ : ℕ+ → ℕ := fun l ↦
    if l ≤ j then (if l = j then n₁ + n₃ - n₂ else if l = i then n₂ else n₁) else 0
  let base : NatSeq := finsuppOfBounded j f₁ (fun l hl ↦ by simp [f₁, not_le.mpr hl])
  let base' : NatSeq := finsuppOfBounded j f₂ (fun l hl ↦ by simp [f₂, not_le.mpr hl])
  have hbase_len : natSeqLen base = (j : ℕ) := by
    apply natSeqLen_eq_of_support_max
    · rw [finsuppOfBounded_apply]
      simp only [f₁, le_refl, ite_true]
      omega
    · intro l hl
      rw [finsuppOfBounded_apply]
      have hgt : j < l := hl
      simp [f₁, not_le.mpr hgt]
  have hs₁ : base ∈ {σ : NatSeq | ∀ l : ℕ+, (l : ℕ) ≤ natSeqLen σ → P (σ l)} := by
    intro l hl
    rw [hbase_len] at hl
    have hlj_le : l ≤ j := hl
    rw [finsuppOfBounded_apply]
    simp only [f₁, hlj_le, ite_true]
    split_ifs
    · exact hn₃P
    · exact hn₁P
  have hbase'_len : natSeqLen base' = (j : ℕ) := by
    apply natSeqLen_eq_of_support_max
    · rw [finsuppOfBounded_apply]
      simp only [f₂, le_refl, ite_true]
      omega
    · intro l hl
      rw [finsuppOfBounded_apply]
      have hgt : j < l := hl
      simp [f₂, not_le.mpr hgt]
  have hs₂ : base' ∉ {σ : NatSeq | ∀ l : ℕ+, (l : ℕ) ≤ natSeqLen σ → P (σ l)} := by
    intro h
    have hi := h i (by rw [hbase'_len]; exact hij.le)
    rw [finsuppOfBounded_apply] at hi
    have hne : i ≠ j := hij.ne
    simp only [f₂, hij.le, ite_true, hne, ite_false] at hi
    exact hn₂N hi
  have hπ : π base = π base' := by
    have hdiff : base + Finsupp.single i n₂ + Finsupp.single j (n₁ + n₃ - n₂) =
        base' + Finsupp.single i n₁ + Finsupp.single j n₃ := by
      ext l
      simp only [Finsupp.add_apply, Finsupp.single_apply, base, base', finsuppOfBounded_apply,
        f₁, f₂]
      by_cases hlj : l = j
      · subst hlj
        have hne : i ≠ l := hij.ne
        simp only [le_refl, ite_true, hne, ite_false]
        omega
      · by_cases hli : l = i
        · subst hli
          have hne : j ≠ l := hij.ne'
          simp only [hij.le, ite_true, hne, hlj, ite_false]
          omega
        · have hne1 : i ≠ l := fun h ↦ hli h.symm
          have hne2 : j ≠ l := fun h ↦ hlj h.symm
          by_cases hle : l ≤ j <;> simp [hle, hlj, hli, hne1, hne2]
    have hq : Quotient.mk' (s := s) i = Quotient.mk' (s := s) j := Quotient.sound hsij
    have hπeq : π (Finsupp.single i n₂ + Finsupp.single j (n₁ + n₃ - n₂)) =
        π (Finsupp.single i n₁ + Finsupp.single j n₃) := by
      simp only [map_add, π, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hq,
        ← Finsupp.single_add]
      congr 1
      omega
    have hπsum := congrArg π hdiff
    simp only [map_add, add_assoc] at hπsum hπeq
    rw [hπeq] at hπsum
    exact add_right_cancel hπsum
  have hmem : base' ∈ {σ : NatSeq | ∀ l : ℕ+, (l : ℕ) ≤ natSeqLen σ → P (σ l)} := by
    rw [hsat]
    exact ⟨base, hs₁, hπ⟩
  exact hs₂ hmem

/-- Bounded-prefix reading of Proposition `prop:non-recognizable-subsets-of-N*` (Part 3):
`{σ ∈ N* | ∃ i ≤ |σ|, P (σ i)}` is unrecognizable for *every* non-trivial property `P` of `ℕ`. -/
theorem not_isAddRecognizable_natSeq_exists_prefix {P : ℕ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : NatSeq | ∃ i : ℕ+, (i : ℕ) ≤ natSeqLen σ ∧ P (σ i)} := by
  intro hrec
  have hcompl := hrec.compl
  have heq : {σ : NatSeq | ∃ i : ℕ+, (i : ℕ) ≤ natSeqLen σ ∧ P (σ i)}ᶜ =
      {σ : NatSeq | ∀ i : ℕ+, (i : ℕ) ≤ natSeqLen σ → ¬ P (σ i)} := by
    ext σ
    simp
  rw [heq] at hcompl
  exact not_isAddRecognizable_natSeq_forall_prefix (isNonTrivialProp_not_iff.mpr hP) hcompl

/-! ### Applications and Uncountability (`main.tex:376-378`) -/

/-- Application (`main.tex:376`): the set of perfect squares in `(ℕ+, ×, 1)` is not
recognizable. -/
theorem not_isRecognizable_perfectSquares_pnat :
    ¬ IsRecognizable {n : ℕ+ | ∃ m : ℕ+, m * m = n} := by
  rw [isRecognizable_pnat_iff_natSeq]
  have heq : (Multiplicative.ofAdd ⁻¹'
      (pnatMulEquivNatSeq '' {n : ℕ+ | ∃ m : ℕ+, m * m = n}) : Set NatSeq) =
      {σ : NatSeq | ∀ i : ℕ+, Even (σ i)} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, ⟨m, rfl⟩, hm⟩
      have hσ : σ = Multiplicative.toAdd (pnatMulEquivNatSeq m) +
          Multiplicative.toAdd (pnatMulEquivNatSeq m) := by
        have := congrArg Multiplicative.toAdd hm
        simpa [map_mul, toAdd_mul] using this.symm
      intro i
      rw [hσ, Finsupp.add_apply]
      exact ⟨Multiplicative.toAdd (pnatMulEquivNatSeq m) i, rfl⟩
    · intro heven
      let half : NatSeq := σ.mapRange (fun v ↦ v / 2) rfl
      let m : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd half)
      refine ⟨m * m, ⟨m, rfl⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      ext i
      simp only [map_mul, toAdd_mul, toAdd_ofAdd, m, MulEquiv.apply_symm_apply, Finsupp.add_apply,
        half, Finsupp.mapRange_apply]
      rcases heven i with ⟨k, hk⟩
      omega
  rw [heq]
  exact not_isAddRecognizable_natSeq_forall_of_zero isNonTrivialProp_even_nat ⟨0, rfl⟩

/-- Application (`main.tex:376`): the set of sequences of even length in `N*` is not
recognizable. -/
theorem not_isAddRecognizable_natSeq_even_len :
    ¬ IsAddRecognizable {σ : NatSeq | Even (natSeqLen σ)} :=
  not_isAddRecognizable_natSeq_len isNonTrivialProp_even_nat

/-- Uncountability of `Rec(N*)` (`main.tex:378`), proved using the commutative 3-element
monoid `MonoidM3` from Remark `rem:rec-infinite-generated-free-monoid-uncountable`. -/
theorem uncountable_addRecSet_natSeq : ¬ (addRecSet NatSeq).Countable := by
  classical
  intro hcount
  have _instFinA : Finite (Additive MonoidM3) := Finite.of_equiv MonoidM3 Additive.ofMul
  let mkHom : Set ℕ+ → (NatSeq →+ Additive MonoidM3) := fun S ↦
    Finsupp.liftAddHom (fun n : ℕ+ ↦
      { toFun := fun k ↦ k • Additive.ofMul (if n ∈ S then MonoidM3.gen else MonoidM3.zero)
        map_zero' := zero_nsmul _
        map_add' := fun a b ↦ add_nsmul _ a b })
  have hrec : ∀ S : Set ℕ+, IsAddRecognizable (natSeqUnit '' S) := by
    intro S
    have h := isAddRecognizable_of_finite_addMonoid (mkHom S) {Additive.ofMul MonoidM3.gen}
    convert h using 1
    ext σ
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      simp [mkHom, natSeqUnit_eq_single, hn]
    · intro hσ
      by_cases hsum : σ.sum (fun _ v ↦ v) = 1
      · have hsupp_ne : σ.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
          omega
        obtain ⟨n, hn⟩ := hsupp_ne
        have hσn_pos : 0 < σ n := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn)
        have hσ_eq : σ = natSeqUnit n := by
          ext k
          by_cases hkn : k = n
          · subst hkn
            have hle : σ k ≤ σ.sum (fun _ v ↦ v) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
            simp only [natSeqUnit_apply, ite_true]
            omega
          · have hnk : n ≠ k := Ne.symm hkn
            simp only [natSeqUnit_apply, hnk, ite_false]
            by_contra hne
            have hk_supp : k ∈ σ.support := Finsupp.mem_support_iff.mpr hne
            have hpair : σ k + σ n ≤ σ.sum (fun _ v ↦ v) := by
              have hsub : ({k, n} : Finset ℕ+) ⊆ σ.support := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ σ x)
                hsub (fun _ _ _ ↦ Nat.zero_le _)
              rw [Finsupp.sum]
              simpa [Finset.sum_pair hkn] using h1
            have hk_pos : 0 < σ k := Nat.pos_of_ne_zero hne
            omega
        subst hσ_eq
        by_cases hnS : n ∈ S
        · exact ⟨n, hnS, rfl⟩
        · exfalso
          simp [mkHom, natSeqUnit_eq_single, hnS] at hσ
      · exfalso
        have hone_eq : Additive.ofMul MonoidM3.one = (0 : Additive MonoidM3) := rfl
        rcases eq_or_ne (σ.sum (fun _ v ↦ v)) 0 with h0 | hne0
        · have hσ0 : σ = 0 := by
            ext k
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            have hle : σ k ≤ σ.sum (fun _ v ↦ v) := by
              by_cases hk : k ∈ σ.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
              · rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _
            omega
          subst hσ0
          rw [map_zero, ← hone_eq] at hσ
          have := Additive.ofMul.injective hσ
          cases this
        · have hge2 : 2 ≤ σ.sum (fun _ v ↦ v) := by omega
          have hval : mkHom S σ = Additive.ofMul MonoidM3.zero := by
            have haux : ∀ (τ : NatSeq),
                (τ.sum (fun _ v ↦ v) = 0 → mkHom S τ = Additive.ofMul MonoidM3.one) ∧
                (τ.sum (fun _ v ↦ v) = 1 →
                  mkHom S τ = Additive.ofMul MonoidM3.gen ∨
                  mkHom S τ = Additive.ofMul MonoidM3.zero) ∧
                (2 ≤ τ.sum (fun _ v ↦ v) → mkHom S τ = Additive.ofMul MonoidM3.zero) := by
              intro τ
              induction τ using Finsupp.induction with
              | zero =>
                refine ⟨fun _ ↦ by rw [map_zero, hone_eq], fun h ↦ by simp at h,
                  fun h ↦ by simp at h⟩
              | single_add a b f ha hb ih =>
                have hsum_eq : (Finsupp.single a b + f).sum (fun _ v ↦ v) =
                    b + f.sum (fun _ v ↦ v) := by
                  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                    Finsupp.sum_single_index rfl]
                have hsingle_ge1 : ∀ c : ℕ, 1 ≤ c →
                    (c = 1 → mkHom S (Finsupp.single a c) = Additive.ofMul MonoidM3.gen ∨
                      mkHom S (Finsupp.single a c) = Additive.ofMul MonoidM3.zero) ∧
                    (2 ≤ c → mkHom S (Finsupp.single a c) = Additive.ofMul MonoidM3.zero) := by
                  intro c hc
                  constructor
                  · intro hc1
                    subst hc1
                    by_cases haS : a ∈ S <;> simp [mkHom, haS]
                  · intro hc2
                    have hstep : ∀ d : ℕ,
                        mkHom S (Finsupp.single a (d + 2)) = Additive.ofMul MonoidM3.zero := by
                      intro d
                      induction d with
                      | zero =>
                        by_cases haS : a ∈ S
                        · simp [mkHom, haS, two_nsmul, ← ofMul_mul]
                        · simp [mkHom, haS, two_nsmul, ← ofMul_mul]; rfl
                      | succ d ihd =>
                        have hsplit : Finsupp.single a (d + 1 + 2) =
                            Finsupp.single a (d + 2) + Finsupp.single a 1 := by
                          rw [← Finsupp.single_add]
                        rw [hsplit, map_add, ihd]
                        by_cases haS : a ∈ S <;>
                          simp [mkHom, haS, ← ofMul_mul] <;> rfl
                    have hce : c = (c - 2) + 2 := by omega
                    rw [hce]
                    exact hstep (c - 2)
                have hmul_nonone : ∀ x y : MonoidM3,
                    (x = MonoidM3.gen ∨ x = MonoidM3.zero) →
                    (y = MonoidM3.gen ∨ y = MonoidM3.zero) →
                    Additive.ofMul x + Additive.ofMul y = Additive.ofMul MonoidM3.zero := by
                  rintro x y (rfl | rfl) (rfl | rfl) <;>
                    rw [← ofMul_mul] <;> rfl
                refine ⟨fun h ↦ by omega, fun h ↦ ?_, fun h ↦ ?_⟩
                · have hb1 : b = 1 := by omega
                  have hf0 : f.sum (fun _ v ↦ v) = 0 := by omega
                  rw [map_add, ih.1 hf0, hone_eq, add_zero]
                  exact (hsingle_ge1 b (by omega)).1 hb1
                · rw [map_add]
                  by_cases hb2 : 2 ≤ b
                  · rw [(hsingle_ge1 b (by omega)).2 hb2]
                    rcases eq_or_ne (f.sum (fun _ v ↦ v)) 0 with hf0 | hfne
                    · rw [ih.1 hf0, hone_eq, add_zero]
                    · rcases eq_or_ne (f.sum (fun _ v ↦ v)) 1 with hf1 | hfne1
                      · rcases ih.2.1 hf1 with h1 | h1 <;> rw [h1, ← ofMul_mul] <;> rfl
                      · rw [ih.2.2 (by omega), ← ofMul_mul]; rfl
                  · have hb1 : b = 1 := by omega
                    have hf_ge1 : 1 ≤ f.sum (fun _ v ↦ v) := by omega
                    rcases (hsingle_ge1 b (by omega)).1 hb1 with h1 | h1
                    · rw [h1]
                      rcases eq_or_ne (f.sum (fun _ v ↦ v)) 1 with hf1 | hfne1
                      · rcases ih.2.1 hf1 with h2 | h2
                        · rw [h2]; exact hmul_nonone _ _ (Or.inl rfl) (Or.inl rfl)
                        · rw [h2]; exact hmul_nonone _ _ (Or.inl rfl) (Or.inr rfl)
                      · rw [ih.2.2 (by omega)]
                        exact hmul_nonone _ _ (Or.inl rfl) (Or.inr rfl)
                    · rw [h1]
                      rcases eq_or_ne (f.sum (fun _ v ↦ v)) 1 with hf1 | hfne1
                      · rcases ih.2.1 hf1 with h2 | h2
                        · rw [h2]; exact hmul_nonone _ _ (Or.inr rfl) (Or.inl rfl)
                        · rw [h2]; exact hmul_nonone _ _ (Or.inr rfl) (Or.inr rfl)
                      · rw [ih.2.2 (by omega)]
                        exact hmul_nonone _ _ (Or.inr rfl) (Or.inr rfl)
            exact (haux σ).2.2 hge2
          rw [hval] at hσ
          have := Additive.ofMul.injective hσ
          cases this
  let emb : Set ℕ+ → addRecSet NatSeq := fun S ↦
    ⟨natSeqUnit '' S, mem_addRecSet_iff.mpr (hrec S)⟩
  have hunit_inj : Function.Injective natSeqUnit := by
    intro a b hab
    have h1 := Finsupp.ext_iff.mp hab a
    simp only [natSeqUnit_apply, ite_true] at h1
    by_contra hne
    have hba : b ≠ a := Ne.symm hne
    simp only [hba, ite_false] at h1
    omega
  have hinj : Function.Injective emb := by
    intro S₁ S₂ h
    exact (Set.image_injective.mpr hunit_inj) (congrArg Subtype.val h)
  have _instCount : Countable (addRecSet NatSeq) := hcount.to_subtype
  have hSetCount : Countable (Set ℕ+) := Function.Injective.countable hinj
  have hNatEmb : ℕ ↪ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun a b h ↦ by
    have := congrArg Subtype.val h; dsimp at this; omega⟩
  have hSetNatCount : Countable (Set ℕ) :=
    Function.Injective.countable (Set.image_injective.mpr hNatEmb.injective)
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  let g : ℕ → Set ℕ := Function.invFun f
  let D : Set ℕ := {n : ℕ | n ∉ g n}
  have hD : g (f D) = D := Function.leftInverse_invFun hf D
  have hcontra : f D ∈ D ↔ f D ∉ D := by
    change f D ∉ g (f D) ↔ f D ∉ D
    rw [hD]
  exact iff_not_self hcontra

/-- Uncountability of `Rec(ℕ+, ×, 1)` (`main.tex:378`). -/
theorem uncountable_recSet_pnat : ¬ (recSet ℕ+).Countable := by
  intro hcount
  apply uncountable_addRecSet_natSeq
  have hmap : addRecSet NatSeq ⊆
      (fun S : Set ℕ+ ↦ (Multiplicative.ofAdd ⁻¹' (pnatMulEquivNatSeq '' S) : Set NatSeq)) ''
        recSet ℕ+ := by
    intro X hX
    let S : Set ℕ+ := pnatMulEquivNatSeq ⁻¹' (Multiplicative.toAdd ⁻¹' X)
    refine ⟨S, ?_, ?_⟩
    · rw [mem_recSet_iff, isRecognizable_mulEquiv_preimage_iff,
        ← isAddRecognizable_iff_multiplicative]
      exact mem_addRecSet_iff.mp hX
    · ext σ
      simp only [S, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨n, hn, hEq⟩
        simpa [hEq] using hn
      · intro hσ
        refine ⟨pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σ), ?_, by simp⟩
        simpa using hσ
  exact (hcount.image _).mono hmap

/-- Uncountability of `Rec(ℤ, ×, 1)`
(`main.tex:378` + `rem:Rec-multiplicative-monoids-with-negatives`). -/
theorem uncountable_recSet_int_mul : ¬ (recSet ℤ).Countable := by
  intro hcount
  apply uncountable_recSet_pnat
  let liftSet : Set ℕ+ → Set ℤ := fun S ↦ {z : ℤ | ∃ n ∈ S, (n : ℤ) = z}
  have hinj : Function.Injective liftSet := by
    intro S₁ S₂ h
    ext n
    have hn := Set.ext_iff.mp h (n : ℤ)
    simp only [liftSet, Set.mem_ofPred_eq] at hn
    constructor
    · intro h1
      obtain ⟨m, hm, hmn⟩ := hn.mp ⟨n, h1, rfl⟩
      have : m = n := Subtype.ext (Int.ofNat.inj hmn)
      exact this ▸ hm
    · intro h2
      obtain ⟨m, hm, hmn⟩ := hn.mpr ⟨n, h2, rfl⟩
      have : m = n := Subtype.ext (Int.ofNat.inj hmn)
      exact this ▸ hm
  have hsub : liftSet '' recSet ℕ+ ⊆ recSet ℤ := by
    rintro _ ⟨S, hS, rfl⟩
    rw [mem_recSet_iff, isRecognizable_iff_pos_neg]
    constructor
    · have heq : {p : posSubmonoid ℤ | (p : ℤ) ∈ liftSet S} = posIntMulEquivPNat ⁻¹' S := by
        ext p
        simp only [liftSet, Set.mem_ofPred_eq, Set.mem_preimage]
        constructor
        · rintro ⟨n, hn, hnp⟩
          have : posIntMulEquivPNat p = n := by
            apply Subtype.ext
            change p.val.toNat = (n : ℕ)
            rw [← hnp]
            exact Int.toNat_natCast n.val
          exact this ▸ hn
        · intro hp
          refine ⟨posIntMulEquivPNat p, hp, ?_⟩
          change ((p.val.toNat : ℕ) : ℤ) = (p : ℤ)
          exact Int.toNat_of_nonneg (mem_posSubmonoid.mp p.prop).le
      rw [heq, isRecognizable_mulEquiv_preimage_iff]
      exact mem_recSet_iff.mp hS
    · have hempty : {p : posSubmonoid ℤ | -(p : ℤ) ∈ liftSet S} = ∅ := by
        ext p
        simp only [liftSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨n, _, hn⟩
        have hp : 0 < (p : ℤ) := mem_posSubmonoid.mp p.prop
        have hn0 : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr n.pos
        omega
      rw [hempty]
      exact isRecognizable_empty
  have himg_count : (liftSet '' recSet ℕ+).Countable := hcount.mono hsub
  have _instCount : Countable (liftSet '' recSet ℕ+) := himg_count.to_subtype
  have hrec_count : Countable (recSet ℕ+) :=
    Function.Injective.countable
      (f := fun S : recSet ℕ+ ↦ (⟨liftSet S.1, ⟨S.1, S.2, rfl⟩⟩ : liftSet '' recSet ℕ+))
      (fun S₁ S₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)))
  exact Set.countable_coe_iff.mp hrec_count

end Papers.arxiv_2502_07314
