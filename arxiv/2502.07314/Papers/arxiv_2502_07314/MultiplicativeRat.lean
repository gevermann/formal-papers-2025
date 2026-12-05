module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranshu Gaba, Arnab Sur, "Recognizing
   Numbers", arXiv:2502.07314, https://arxiv.org/abs/2502.07314. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_07314/README.md.
-/

public import Papers.arxiv_2502_07314.MultiplicativeNat

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Recognizing Numbers: Multiplicative Positive Rationals `(ℚ_{>0}, ×, 1)` and `Z*` (Section 4.2)

Formalization of Section 4.2 (`main.tex:380-424`) of Pranshu Gaba and Arnab Sur,
*"Recognizing Numbers"* (`arXiv:2502.07314`), together with unconditional non-degenerate
non-vacuity witnesses for all paper-defined predicates.

## Main definitions

- `posRatMulEquivIntSeq`: signed prime-factorization isomorphism `(ℚ_{>0}, ×, 1) ≃* Z*`
  (`main.tex:384`).
- `intSeqSumOn`: coordinate sum `∑_{n ∈ A} σ(n)` for `A ⊆ ℕ+` and `σ : IntSeq`.

## Main results

- `exists_intSeqLen_gt_of_isAddRecognizable` (Proposition
  `prop:Rec-Z*-sequence-lenth-unbounded`, `main.tex:398-406`) and
  `infinite_primeFactors_of_isRecognizable_posRat` (`main.tex:397`).
- `not_isAddRecognizable_intSeq_forall_iff`, `not_isAddRecognizable_intSeq_exists_iff`,
  `not_isAddRecognizable_intSeq_forall_prefix`, `not_isAddRecognizable_intSeq_exists_prefix`,
  with counterexamples `isAddRecognizable_intSeq_forall_odd_counterexample` and
  `isAddRecognizable_intSeq_exists_even_counterexample` (Proposition
  `prop:Z*-unrecognizable`, `main.tex:410-417`).
- `uncountable_addRecSet_intSeq`, `uncountable_recSet_posRat`, `uncountable_recSet_rat_mul`
  (`main.tex:419-424`), together with `not_isAddRecognizable_singleton_int_prod` and
  `not_isAddRecognizable_paper_witness_intSeq` documenting the paper's `S(X)` witness note.
- `nonvacuity_witnesses`: unconditional joint non-vacuity on concrete intended-domain objects.
-/

public section

namespace Papers.arxiv_2502_07314

open scoped NNReal

/-! ### Signed Prime-Factorization Isomorphism `(ℚ_{>0}, ×, 1) ≃* Z*` -/

/-- Canonical additive embedding `NatSeq →+ IntSeq` casting coordinates `ℕ → ℤ`. -/
noncomputable def natSeqToIntSeq : NatSeq →+ IntSeq :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private lemma natSeqToIntSeq_apply (σ : NatSeq) (k : ℕ+) :
    natSeqToIntSeq σ k = (σ k : ℤ) :=
  rfl

private lemma natSeqToIntSeq_injective : Function.Injective natSeqToIntSeq := by
  intro σ τ h
  ext k
  have hk : (σ k : ℤ) = (τ k : ℤ) := Finsupp.ext_iff.mp h k
  exact Int.ofNat.inj hk

/-- Prime-exponent embedding `ℕ+ → IntSeq`. -/
noncomputable def pnatToIntSeq (n : ℕ+) : IntSeq :=
  natSeqToIntSeq (Multiplicative.toAdd (pnatMulEquivNatSeq n))

private lemma pnatToIntSeq_mul (m n : ℕ+) :
    pnatToIntSeq (m * n) = pnatToIntSeq m + pnatToIntSeq n := by
  simp only [pnatToIntSeq, map_mul, toAdd_mul, map_add]

private lemma pnatToIntSeq_injective : Function.Injective pnatToIntSeq := by
  intro m n h
  exact pnatMulEquivNatSeq.injective
    (Multiplicative.toAdd.injective (natSeqToIntSeq_injective h))

private noncomputable def posRatToIntSeq (q : posSubmonoid ℚ) : IntSeq :=
  have hnum : 0 < q.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q.prop)
  pnatToIntSeq ⟨q.val.num.toNat, Int.lt_toNat.mpr hnum⟩ -
    pnatToIntSeq ⟨q.val.den, q.val.den_pos⟩

private lemma posRatToIntSeq_eq_sub_of_div {q : posSubmonoid ℚ} {a b : ℕ+}
    (hq : (q : ℚ) = (a : ℚ) / (b : ℚ)) :
    posRatToIntSeq q = pnatToIntSeq a - pnatToIntSeq b := by
  have hnum_pos : 0 < q.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q.prop)
  let n : ℕ+ := ⟨q.val.num.toNat, Int.lt_toNat.mpr hnum_pos⟩
  let d : ℕ+ := ⟨q.val.den, q.val.den_pos⟩
  have hnd : (q : ℚ) = (n : ℚ) / (d : ℚ) := by
    have hnum_cast : ((n : ℕ) : ℤ) = q.val.num := Int.toNat_of_nonneg hnum_pos.le
    calc
      (q : ℚ) = (q.val.num : ℚ) / (q.val.den : ℚ) := (Rat.num_div_den q.val).symm
      _ = (n : ℚ) / (d : ℚ) := by rw [← hnum_cast]; simp [d]
  have hcross_rat : (n : ℚ) * (b : ℚ) = (a : ℚ) * (d : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.ne_zero
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
    have hdiv : (n : ℚ) / (d : ℚ) = (a : ℚ) / (b : ℚ) := hnd.symm.trans hq
    exact (div_eq_div_iff hd0 hb0).mp hdiv
  have hcross_pnat : n * b = a * d := by
    apply Subtype.ext
    have hnat : ((n * b : ℕ+) : ℚ) = ((a * d : ℕ+) : ℚ) := by
      push_cast
      exact hcross_rat
    exact Nat.cast_injective hnat
  have hsum : pnatToIntSeq n + pnatToIntSeq b = pnatToIntSeq a + pnatToIntSeq d := by
    rw [← pnatToIntSeq_mul, ← pnatToIntSeq_mul, hcross_pnat]
  change pnatToIntSeq n - pnatToIntSeq d = pnatToIntSeq a - pnatToIntSeq b
  exact sub_eq_sub_iff_add_eq_add.mpr hsum

private noncomputable def intSeqToPosRat (σ : IntSeq) : posSubmonoid ℚ :=
  let σPos : NatSeq := σ.mapRange Int.toNat rfl
  let σNeg : NatSeq := (-σ).mapRange Int.toNat rfl
  let a : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σPos)
  let b : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σNeg)
  ⟨(a : ℚ) / (b : ℚ),
    mem_posSubmonoid.mpr (div_pos (Nat.cast_pos.mpr a.pos) (Nat.cast_pos.mpr b.pos))⟩

/-- Signed prime-factorization isomorphism `(ℚ_{>0}, ×, 1) ≃* Multiplicative IntSeq`
(`main.tex:384`). -/
noncomputable def posRatMulEquivIntSeq : posSubmonoid ℚ ≃* Multiplicative IntSeq where
  toFun q := Multiplicative.ofAdd (posRatToIntSeq q)
  invFun σ := intSeqToPosRat (Multiplicative.toAdd σ)
  left_inv q := by
    let σ := posRatToIntSeq q
    let σPos : NatSeq := σ.mapRange Int.toNat rfl
    let σNeg : NatSeq := (-σ).mapRange Int.toNat rfl
    let a : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σPos)
    let b : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σNeg)
    have hσ_decomp : natSeqToIntSeq σPos - natSeqToIntSeq σNeg = σ := by
      ext k
      simp only [Finsupp.sub_apply, natSeqToIntSeq_apply, σPos, σNeg, Finsupp.mapRange_apply,
        Finsupp.neg_apply]
      omega
    have ha : pnatToIntSeq a = natSeqToIntSeq σPos := by simp [pnatToIntSeq, a]
    have hb : pnatToIntSeq b = natSeqToIntSeq σNeg := by simp [pnatToIntSeq, b]
    have hnum_pos : 0 < q.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q.prop)
    let n : ℕ+ := ⟨q.val.num.toNat, Int.lt_toNat.mpr hnum_pos⟩
    let d : ℕ+ := ⟨q.val.den, q.val.den_pos⟩
    have hnd : (q : ℚ) = (n : ℚ) / (d : ℚ) := by
      have hnum_cast : ((n : ℕ) : ℤ) = q.val.num := Int.toNat_of_nonneg hnum_pos.le
      calc
        (q : ℚ) = (q.val.num : ℚ) / (q.val.den : ℚ) := (Rat.num_div_den q.val).symm
        _ = (n : ℚ) / (d : ℚ) := by rw [← hnum_cast]; simp [d]
    have hsub : pnatToIntSeq a - pnatToIntSeq b = pnatToIntSeq n - pnatToIntSeq d := by
      rw [ha, hb, hσ_decomp]
      rfl
    have hcross_pnat : a * d = n * b := by
      apply pnatToIntSeq_injective
      rw [pnatToIntSeq_mul, pnatToIntSeq_mul]
      exact sub_eq_sub_iff_add_eq_add.mp hsub
    apply Subtype.ext
    change (a : ℚ) / (b : ℚ) = (q : ℚ)
    rw [hnd]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.ne_zero
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
    rw [div_eq_div_iff hb0 hd0]
    have := congrArg (fun x : ℕ+ ↦ (x : ℚ)) hcross_pnat
    simpa using this
  right_inv σ := by
    apply Multiplicative.toAdd.injective
    let τ := Multiplicative.toAdd σ
    let σPos : NatSeq := τ.mapRange Int.toNat rfl
    let σNeg : NatSeq := (-τ).mapRange Int.toNat rfl
    let a : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σPos)
    let b : ℕ+ := pnatMulEquivNatSeq.symm (Multiplicative.ofAdd σNeg)
    have hdiv : (intSeqToPosRat τ : ℚ) = (a : ℚ) / (b : ℚ) := rfl
    change posRatToIntSeq (intSeqToPosRat τ) = τ
    rw [posRatToIntSeq_eq_sub_of_div hdiv]
    ext k
    simp only [Finsupp.sub_apply, pnatToIntSeq, a, b, MulEquiv.apply_symm_apply, toAdd_ofAdd,
      natSeqToIntSeq_apply, σPos, σNeg, Finsupp.mapRange_apply, Finsupp.neg_apply]
    omega
  map_mul' q₁ q₂ := by
    apply Multiplicative.toAdd.injective
    change posRatToIntSeq (q₁ * q₂) = posRatToIntSeq q₁ + posRatToIntSeq q₂
    have h1 : 0 < q₁.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q₁.prop)
    have h2 : 0 < q₂.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q₂.prop)
    let n₁ : ℕ+ := ⟨q₁.val.num.toNat, Int.lt_toNat.mpr h1⟩
    let d₁ : ℕ+ := ⟨q₁.val.den, q₁.val.den_pos⟩
    let n₂ : ℕ+ := ⟨q₂.val.num.toNat, Int.lt_toNat.mpr h2⟩
    let d₂ : ℕ+ := ⟨q₂.val.den, q₂.val.den_pos⟩
    have hq₁ : (q₁ : ℚ) = (n₁ : ℚ) / (d₁ : ℚ) := by
      have hc : ((n₁ : ℕ) : ℤ) = q₁.val.num := Int.toNat_of_nonneg h1.le
      calc
        (q₁ : ℚ) = (q₁.val.num : ℚ) / (q₁.val.den : ℚ) := (Rat.num_div_den q₁.val).symm
        _ = (n₁ : ℚ) / (d₁ : ℚ) := by rw [← hc]; simp [d₁]
    have hq₂ : (q₂ : ℚ) = (n₂ : ℚ) / (d₂ : ℚ) := by
      have hc : ((n₂ : ℕ) : ℤ) = q₂.val.num := Int.toNat_of_nonneg h2.le
      calc
        (q₂ : ℚ) = (q₂.val.num : ℚ) / (q₂.val.den : ℚ) := (Rat.num_div_den q₂.val).symm
        _ = (n₂ : ℚ) / (d₂ : ℚ) := by rw [← hc]; simp [d₂]
    have hq₁₂ : ((q₁ * q₂ : posSubmonoid ℚ) : ℚ) =
        ((n₁ * n₂ : ℕ+) : ℚ) / ((d₁ * d₂ : ℕ+) : ℚ) := by
      change (q₁ : ℚ) * (q₂ : ℚ) = _
      rw [hq₁, hq₂, div_mul_div_comm]
      push_cast
      rfl
    rw [posRatToIntSeq_eq_sub_of_div hq₁₂, pnatToIntSeq_mul, pnatToIntSeq_mul]
    change (pnatToIntSeq n₁ + pnatToIntSeq n₂) - (pnatToIntSeq d₁ + pnatToIntSeq d₂) =
      (pnatToIntSeq n₁ - pnatToIntSeq d₁) + (pnatToIntSeq n₂ - pnatToIntSeq d₂)
    abel

/-- Recognizability in `(ℚ_{>0}, ×, 1)` is equivalent to additive recognizability in `Z*`
(`main.tex:384`). -/
theorem isRecognizable_posRat_iff_intSeq (X : Set (posSubmonoid ℚ)) :
    IsRecognizable X ↔
      IsAddRecognizable ((Multiplicative.ofAdd ⁻¹' (posRatMulEquivIntSeq '' X)) : Set IntSeq) := by
  rw [isAddRecognizable_iff_multiplicative,
    ← isRecognizable_mulEquiv_image_iff posRatMulEquivIntSeq]
  rfl

/-! ### Proposition `prop:Rec-Z*-sequence-lenth-unbounded` (`main.tex:397-406`) -/

/-- Proposition `prop:Rec-Z*-sequence-lenth-unbounded` (`main.tex:398-406`):
every non-empty recognizable subset `X` of `Z*` contains sequences of length strictly greater
than `p` for every `p : ℕ` (in particular every integer `p > 0`). -/
theorem exists_intSeqLen_gt_of_isAddRecognizable {X : Set IntSeq} (hX : IsAddRecognizable X)
    (hne : X.Nonempty) (p : ℕ) : ∃ σ ∈ X, p < intSeqLen σ := by
  classical
  obtain ⟨σ, hσ⟩ := hne
  by_cases hlen : p < intSeqLen σ
  · exact ⟨σ, hσ, hlen⟩
  · have hle : intSeqLen σ ≤ p := Nat.le_of_not_lt hlen
    obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_int hX
    obtain ⟨n, n', hnp, hnn', hs⟩ := exists_lt_equiv_above s p
    let π : IntSeq →+ (Quotient s →₀ ℤ) :=
      Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
    let σ' : IntSeq := σ + intSeqUnit n - intSeqUnit n'
    have hπ : π σ' = π σ := by
      have hq : Quotient.mk' (s := s) n = Quotient.mk' (s := s) n' := Quotient.sound hs
      simp only [σ', map_sub, map_add, π, intSeqUnit_eq_single,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hq, add_sub_cancel_right]
    have hσ' : σ' ∈ X := by
      rw [hsat]
      exact ⟨σ, hσ, hπ.symm⟩
    have hσn' : σ n' = 0 := intSeqLen_le_iff.mp hle n' (lt_trans hnp hnn')
    have hσ'n' : σ' n' = -1 := by
      have hne_nn' : n ≠ n' := hnn'.ne
      simp [σ', hσn', hne_nn']
    have hlen' : p < intSeqLen σ' := by
      have h1 : (n' : ℕ) ≤ intSeqLen σ' := le_intSeqLen_of_ne_zero (by rw [hσ'n']; decide)
      exact lt_of_lt_of_le (lt_trans hnp hnn') h1
    exact ⟨σ', hσ', hlen'⟩

/-- Consequence of Proposition `prop:Rec-Z*-sequence-lenth-unbounded` (`main.tex:397`):
in every non-empty recognizable subset of `(ℚ_{>0}, ×, 1)`, the set of primes dividing the
numerator or denominator of elements in the subset is infinite. -/
theorem infinite_primeFactors_of_isRecognizable_posRat {X : Set (posSubmonoid ℚ)}
    (hX : IsRecognizable X) (hne : X.Nonempty) :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ q ∈ X, p ∣ q.val.num.natAbs ∨ p ∣ q.val.den} := by
  let Y : Set IntSeq := Multiplicative.ofAdd ⁻¹' (posRatMulEquivIntSeq '' X)
  have hY : IsAddRecognizable Y := (isRecognizable_posRat_iff_intSeq X).mp hX
  have hYne : Y.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨Multiplicative.toAdd (posRatMulEquivIntSeq q), ⟨q, hq, by simp⟩⟩
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨σ, hσY, hlen⟩ := exists_intSeqLen_gt_of_isAddRecognizable hY hYne B
  have hlen_pos : 0 < intSeqLen σ := lt_of_le_of_lt (Nat.zero_le B) hlen
  let k : ℕ+ := ⟨intSeqLen σ, hlen_pos⟩
  have hσk : σ k ≠ 0 := by
    by_contra h0
    have hle : intSeqLen σ ≤ intSeqLen σ - 1 := by
      rw [intSeqLen_le_iff]
      intro i hi
      by_cases hik : (i : ℕ) = intSeqLen σ
      · have : i = k := Subtype.ext hik
        exact this ▸ h0
      · exact intSeqLen_le_iff.mp le_rfl i (by omega)
    omega
  have hp_ge : B < nthPrime k := lt_of_lt_of_le hlen (le_nthPrime k)
  obtain ⟨q, hqX, hqσ⟩ := hσY
  have hσ_eq : σ = posRatToIntSeq q := by
    have := congrArg Multiplicative.toAdd hqσ
    simpa [posRatMulEquivIntSeq] using this.symm
  have hdiv : nthPrime k ∣ q.val.num.natAbs ∨ nthPrime k ∣ q.val.den := by
    by_contra hnot
    push Not at hnot
    have hnum_pos : 0 < q.val.num := Rat.num_pos.mpr (mem_posSubmonoid.mp q.prop)
    have hnatAbs : q.val.num.toNat = q.val.num.natAbs := by omega
    have hfac1 : q.val.num.toNat.factorization (nthPrime k) = 0 := by
      rw [hnatAbs]
      exact Nat.factorization_eq_zero_of_not_dvd hnot.1
    have hfac2 : q.val.den.factorization (nthPrime k) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot.2
    have h0 : σ k = 0 := by
      rw [hσ_eq]
      let n : ℕ+ := ⟨q.val.num.toNat, Int.lt_toNat.mpr hnum_pos⟩
      let d : ℕ+ := ⟨q.val.den, q.val.den_pos⟩
      have hsub : posRatToIntSeq q k = pnatToIntSeq n k - pnatToIntSeq d k := rfl
      rw [hsub]
      have h1 : pnatToIntSeq n k = (n.val.factorization (nthPrime k) : ℤ) := by
        rw [pnatToIntSeq, natSeqToIntSeq_apply, pnatMulEquivNatSeq_apply]
      have h2 : pnatToIntSeq d k = (d.val.factorization (nthPrime k) : ℤ) := by
        rw [pnatToIntSeq, natSeqToIntSeq_apply, pnatMulEquivNatSeq_apply]
      rw [h1, h2]
      change (q.val.num.toNat.factorization (nthPrime k) : ℤ) -
        (q.val.den.factorization (nthPrime k) : ℤ) = 0
      rw [hfac1, hfac2]
      simp
    exact hσk h0
  exact ⟨nthPrime k, ⟨nthPrime_prime k, q, hqX, hdiv⟩, hp_ge⟩

/-! ### Proposition `prop:Z*-unrecognizable` (`main.tex:410-417`) -/

/-- `Even : ℤ → Prop` is a non-trivial property of `ℤ`. -/
theorem isNonTrivialProp_even_int : IsNonTrivialProp (Even : ℤ → Prop) := by
  rw [isNonTrivialProp_iff]
  constructor
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (2 * n : ℤ))
      (fun a b h ↦ by dsimp at h; omega) (fun n ↦ ⟨(n : ℤ), by omega⟩)
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (2 * n + 1 : ℤ))
      (fun a b h ↦ by dsimp at h; omega) (fun n ↦ ?_)
    rintro ⟨k, hk⟩
    omega

/-- `Odd : ℤ → Prop` is a non-trivial property of `ℤ`. -/
theorem isNonTrivialProp_odd_int : IsNonTrivialProp (Odd : ℤ → Prop) := by
  have heq : (Odd : ℤ → Prop) = fun z ↦ ¬ Even z := by
    ext z
    constructor
    · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
    · intro hne
      refine ⟨z / 2, ?_⟩
      by_contra h
      exact hne ⟨z / 2, by omega⟩
  rw [heq]
  exact isNonTrivialProp_not_iff.mpr isNonTrivialProp_even_int

/-- Counterexample to the literal unconstrained Part 1 of Proposition `prop:Z*-unrecognizable`
(`main.tex:413`): `Odd` is non-trivial on `ℤ`, yet `{σ ∈ Z* | ∀ i, Odd (σ i)} = ∅` is
recognizable. -/
theorem isAddRecognizable_intSeq_forall_odd_counterexample :
    IsNonTrivialProp (Odd : ℤ → Prop) ∧
      IsAddRecognizable {σ : IntSeq | ∀ i : ℕ+, Odd (σ i)} := by
  refine ⟨isNonTrivialProp_odd_int, ?_⟩
  have hempty : {σ : IntSeq | ∀ i : ℕ+, Odd (σ i)} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : σ ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
      intSeqLen_le_iff.mp le_rfl ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
    have hodd := h ⟨intSeqLen σ + 1, Nat.succ_pos _⟩
    rw [h0] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  rw [hempty]
  exact isAddRecognizable_empty

/-- Counterexample to the literal unconstrained Part 2 of Proposition `prop:Z*-unrecognizable`
(`main.tex:414`): `Even` is non-trivial on `ℤ`, yet `{σ ∈ Z* | ∃ i, Even (σ i)} = Z*` is
recognizable. -/
theorem isAddRecognizable_intSeq_exists_even_counterexample :
    IsNonTrivialProp (Even : ℤ → Prop) ∧
      IsAddRecognizable {σ : IntSeq | ∃ i : ℕ+, Even (σ i)} := by
  refine ⟨isNonTrivialProp_even_int, ?_⟩
  have huniv : {σ : IntSeq | ∃ i : ℕ+, Even (σ i)} = Set.univ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨intSeqLen σ + 1, Nat.succ_pos _⟩, ?_⟩
    have h0 : σ ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
      intSeqLen_le_iff.mp le_rfl ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
    rw [h0]
    exact ⟨0, rfl⟩
  rw [huniv]
  exact isAddRecognizable_univ

/-- Sharp repair of Proposition `prop:Z*-unrecognizable` (Part 1, `main.tex:413`):
if `P` is non-trivial on `ℤ` and `P 0` holds, then `{σ ∈ Z* | ∀ i, P (σ i)}` is not
recognizable. -/
theorem not_isAddRecognizable_intSeq_forall_of_zero {P : ℤ → Prop}
    (hP : IsNonTrivialProp P) (h0 : P 0) :
    ¬ IsAddRecognizable {σ : IntSeq | ∀ i : ℕ+, P (σ i)} := by
  classical
  intro hrec
  obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_int hrec
  obtain ⟨i, j, _, hij, hsij⟩ := exists_lt_equiv_above s 0
  rcases isNonTrivialProp_iff.mp hP with ⟨_, hNinf⟩
  obtain ⟨n₂, hn₂N⟩ := hNinf.nonempty
  let π : IntSeq →+ (Quotient s →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  let s₁ : IntSeq := 0
  let s₂ : IntSeq := Finsupp.single i n₂ - Finsupp.single j n₂
  have hs₁ : s₁ ∈ {σ : IntSeq | ∀ l : ℕ+, P (σ l)} := fun _ ↦ h0
  have hs₂ : s₂ ∉ {σ : IntSeq | ∀ l : ℕ+, P (σ l)} := by
    intro h
    have hi := h i
    simp only [s₂, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij.ne, sub_zero] at hi
    exact hn₂N hi
  have hπ : π s₁ = π s₂ := by
    have hq : Quotient.mk' (s := s) i = Quotient.mk' (s := s) j := Quotient.sound hsij
    simp only [s₁, s₂, map_zero, map_sub, π, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, hq, sub_self]
  have hmem : s₂ ∈ {σ : IntSeq | ∀ l : ℕ+, P (σ l)} := by
    rw [hsat]
    exact ⟨s₁, hs₁, hπ⟩
  exact hs₂ hmem

/-- Exact necessary and sufficient condition for Part 1 of Proposition `prop:Z*-unrecognizable`
(`main.tex:413`): for any non-trivial `P : ℤ → Prop`, `{σ ∈ Z* | ∀ i, P (σ i)}` is
unrecognizable iff `P 0`. -/
theorem not_isAddRecognizable_intSeq_forall_iff {P : ℤ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : IntSeq | ∀ i : ℕ+, P (σ i)} ↔ P 0 := by
  constructor
  · intro hnot
    by_contra h0
    have hempty : {σ : IntSeq | ∀ i : ℕ+, P (σ i)} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hzero : σ ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
        intSeqLen_le_iff.mp le_rfl ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
      exact h0 (hzero ▸ h ⟨intSeqLen σ + 1, Nat.succ_pos _⟩)
    rw [hempty] at hnot
    exact hnot isAddRecognizable_empty
  · exact not_isAddRecognizable_intSeq_forall_of_zero hP

/-- Sharp repair of Proposition `prop:Z*-unrecognizable` (Part 2, `main.tex:414`):
if `P` is non-trivial on `ℤ` and `¬ P 0`, then `{σ ∈ Z* | ∃ i, P (σ i)}` is not recognizable. -/
theorem not_isAddRecognizable_intSeq_exists_of_not_zero {P : ℤ → Prop}
    (hP : IsNonTrivialProp P) (h0 : ¬ P 0) :
    ¬ IsAddRecognizable {σ : IntSeq | ∃ i : ℕ+, P (σ i)} := by
  intro hrec
  have hcompl := hrec.compl
  have heq : {σ : IntSeq | ∃ i : ℕ+, P (σ i)}ᶜ = {σ : IntSeq | ∀ i : ℕ+, ¬ P (σ i)} := by
    ext σ
    simp
  rw [heq] at hcompl
  exact not_isAddRecognizable_intSeq_forall_of_zero (isNonTrivialProp_not_iff.mpr hP) h0 hcompl

/-- Exact necessary and sufficient condition for Part 2 of Proposition `prop:Z*-unrecognizable`
(`main.tex:414`): for any non-trivial `P : ℤ → Prop`, `{σ ∈ Z* | ∃ i, P (σ i)}` is
unrecognizable iff `¬ P 0`. -/
theorem not_isAddRecognizable_intSeq_exists_iff {P : ℤ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : IntSeq | ∃ i : ℕ+, P (σ i)} ↔ ¬ P 0 := by
  constructor
  · intro hnot h0
    have huniv : {σ : IntSeq | ∃ i : ℕ+, P (σ i)} = Set.univ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨⟨intSeqLen σ + 1, Nat.succ_pos _⟩, ?_⟩
      have hzero : σ ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ = 0 :=
        intSeqLen_le_iff.mp le_rfl ⟨intSeqLen σ + 1, Nat.succ_pos _⟩ (Nat.lt_succ_self _)
      rwa [hzero]
    rw [huniv] at hnot
    exact hnot isAddRecognizable_univ
  · exact not_isAddRecognizable_intSeq_exists_of_not_zero hP

/-- Bounded-prefix reading of Proposition `prop:Z*-unrecognizable` (Part 1):
quantifying over active coordinates `1 ≤ i ≤ |σ|`, `{σ ∈ Z* | ∀ i ≤ |σ|, P (σ i)}` is
unrecognizable for *every* non-trivial property `P` of `ℤ`. -/
theorem not_isAddRecognizable_intSeq_forall_prefix {P : ℤ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : IntSeq | ∀ i : ℕ+, (i : ℕ) ≤ intSeqLen σ → P (σ i)} := by
  classical
  intro hrec
  obtain ⟨s, hfin, hsat⟩ := exists_finite_index_setoid_finsupp_int hrec
  obtain ⟨i, j, _, hij, hsij⟩ := exists_lt_equiv_above s 0
  rcases isNonTrivialProp_iff.mp hP with ⟨hPinf, hNinf⟩
  obtain ⟨n₁, hn₁P⟩ := hPinf.nonempty
  obtain ⟨n₂, hn₂N⟩ := hNinf.nonempty
  have hPinf' : Set.Infinite ({z : ℤ | P z} \ {0, n₂ - n₁}) :=
    hPinf.sdiff (Set.toFinite _)
  obtain ⟨n₃, ⟨hn₃P, hn₃_not⟩⟩ := hPinf'.nonempty
  have hn₃_ne0 : n₃ ≠ 0 := fun h ↦ hn₃_not (by simp [h])
  have hsum_ne0 : n₁ + n₃ - n₂ ≠ 0 := by
    intro h
    apply hn₃_not
    have : n₃ = n₂ - n₁ := by omega
    simp [this]
  let π : IntSeq →+ (Quotient s →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom (Quotient.mk' (s := s))
  let f₁ : ℕ+ → ℤ := fun l ↦ if l ≤ j then (if l = j then n₃ else n₁) else 0
  let base : IntSeq := finsuppOfBounded j f₁ (fun l hl ↦ by simp [f₁, not_le.mpr hl])
  have hbase_len : intSeqLen base = (j : ℕ) := by
    apply intSeqLen_eq_of_support_max
    · rw [finsuppOfBounded_apply]
      simp [f₁, hn₃_ne0]
    · intro l hl
      rw [finsuppOfBounded_apply]
      have hgt : j < l := hl
      simp [f₁, not_le.mpr hgt]
  have hs₁ : base ∈ {σ : IntSeq | ∀ l : ℕ+, (l : ℕ) ≤ intSeqLen σ → P (σ l)} := by
    intro l hl
    rw [hbase_len] at hl
    have hlj_le : l ≤ j := hl
    rw [finsuppOfBounded_apply]
    simp only [f₁, hlj_le, ite_true]
    split_ifs
    · exact hn₃P
    · exact hn₁P
  let base' : IntSeq := base + Finsupp.single i (n₂ - n₁) - Finsupp.single j (n₂ - n₁)
  have hbase'_apply : ∀ l : ℕ+,
      base' l = if l ≤ j then
        (if l = j then n₁ + n₃ - n₂ else if l = i then n₂ else n₁) else 0 := by
    intro l
    simp only [base', Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, base,
      finsuppOfBounded_apply, f₁]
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
  have hbase'_len : intSeqLen base' = (j : ℕ) := by
    apply intSeqLen_eq_of_support_max
    · rw [hbase'_apply j]
      simp [hsum_ne0]
    · intro l hl
      rw [hbase'_apply l]
      have hgt : j < l := hl
      simp [not_le.mpr hgt]
  have hs₂ : base' ∉ {σ : IntSeq | ∀ l : ℕ+, (l : ℕ) ≤ intSeqLen σ → P (σ l)} := by
    intro h
    have hi := h i (by rw [hbase'_len]; exact hij.le)
    rw [hbase'_apply i] at hi
    have hne : i ≠ j := hij.ne
    simp only [hij.le, ite_true, hne, ite_false] at hi
    exact hn₂N hi
  have hπ : π base = π base' := by
    have hq : Quotient.mk' (s := s) i = Quotient.mk' (s := s) j := Quotient.sound hsij
    simp only [base', map_sub, map_add, π, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, hq, add_sub_cancel_right]
  have hmem : base' ∈ {σ : IntSeq | ∀ l : ℕ+, (l : ℕ) ≤ intSeqLen σ → P (σ l)} := by
    rw [hsat]
    exact ⟨base, hs₁, hπ⟩
  exact hs₂ hmem

/-- Bounded-prefix reading of Proposition `prop:Z*-unrecognizable` (Part 2):
`{σ ∈ Z* | ∃ i ≤ |σ|, P (σ i)}` is unrecognizable for *every* non-trivial property `P` of `ℤ`. -/
theorem not_isAddRecognizable_intSeq_exists_prefix {P : ℤ → Prop} (hP : IsNonTrivialProp P) :
    ¬ IsAddRecognizable {σ : IntSeq | ∃ i : ℕ+, (i : ℕ) ≤ intSeqLen σ ∧ P (σ i)} := by
  intro hrec
  have hcompl := hrec.compl
  have heq : {σ : IntSeq | ∃ i : ℕ+, (i : ℕ) ≤ intSeqLen σ ∧ P (σ i)}ᶜ =
      {σ : IntSeq | ∀ i : ℕ+, (i : ℕ) ≤ intSeqLen σ → ¬ P (σ i)} := by
    ext σ
    simp
  rw [heq] at hcompl
  exact not_isAddRecognizable_intSeq_forall_prefix (isNonTrivialProp_not_iff.mpr hP) hcompl

/-! ### Uncountability of `Rec(Z*)` and Formalization Note on `S(X)` (`main.tex:419-424`) -/

/-- Sum of entries `∑_{n ∈ A} σ(n)` for `A ⊆ ℕ+` and `σ : IntSeq`. -/
noncomputable def intSeqSumOn (A : Set ℕ+) (σ : IntSeq) : ℤ := by
  classical
  exact σ.sum (fun n v ↦ if n ∈ A then v else 0)

/-- Evaluating `intSeqSumOn A` on `Finsupp.single a z` when `a ∈ A`. -/
theorem intSeqSumOn_single_of_mem {A : Set ℕ+} {a : ℕ+} (ha : a ∈ A) (z : ℤ) :
    intSeqSumOn A (Finsupp.single a z) = z := by
  classical
  change (Finsupp.single a z).sum (fun n v ↦ if n ∈ A then v else 0) = z
  rw [Finsupp.sum_single_index (by simp)]
  simp [ha]

/-- Evaluating `intSeqSumOn A` on `Finsupp.single a z` when `a ∉ A`. -/
theorem intSeqSumOn_single_of_notMem {A : Set ℕ+} {a : ℕ+} (ha : a ∉ A) (z : ℤ) :
    intSeqSumOn A (Finsupp.single a z) = 0 := by
  classical
  change (Finsupp.single a z).sum (fun n v ↦ if n ∈ A then v else 0) = 0
  rw [Finsupp.sum_single_index (by simp)]
  simp [ha]

/-- Counterexample to the remark in `main.tex:423`: the singleton `{(0, 1)}` is NOT
additively recognizable in `(ℤ × ℤ, +, 0)`. -/
theorem not_isAddRecognizable_singleton_int_prod :
    ¬ IsAddRecognizable ({((0 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)) := by
  intro hrec
  let ι : ℤ →+ ℤ × ℤ := AddMonoidHom.inr ℤ ℤ
  have hpre : IsAddRecognizable (ι ⁻¹' ({((0 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ))) :=
    isAddRecognizable_preimage ι hrec
  have heq : ι ⁻¹' ({((0 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ)) = {(1 : ℤ)} := by
    ext z
    simp [ι]
  rw [heq, isAddRecognizable_int_iff_isPeriodic] at hpre
  rcases isPeriodic_iff.mp hpre with ⟨p, hp, hper⟩
  have h1p : (1 : ℤ) + (p : ℤ) ∈ ({(1 : ℤ)} : Set ℤ) := (hper 1).mp rfl
  simp only [Set.mem_singleton_iff] at h1p
  omega

/-- Counterexample to the intermediate witness `S(A)` in `main.tex:420-423`: for any non-empty
`A ⊆ ℕ+`, the set `{σ ∈ Z* | ∑_{n ∈ A} σ(n) = 1 ∧ ∑_{n ∉ A} σ(n) = 0}` is NOT recognizable
in `Z*`. -/
theorem not_isAddRecognizable_paper_witness_intSeq {A : Set ℕ+} (hA : A.Nonempty) :
    ¬ IsAddRecognizable {σ : IntSeq | intSeqSumOn A σ = 1 ∧ intSeqSumOn Aᶜ σ = 0} := by
  intro hrec
  obtain ⟨a, ha⟩ := hA
  let ι : ℤ →+ IntSeq := Finsupp.singleAddHom a
  have hpre : IsAddRecognizable
      (ι ⁻¹' {σ : IntSeq | intSeqSumOn A σ = 1 ∧ intSeqSumOn Aᶜ σ = 0}) :=
    isAddRecognizable_preimage ι hrec
  have heq : ι ⁻¹' {σ : IntSeq | intSeqSumOn A σ = 1 ∧ intSeqSumOn Aᶜ σ = 0} = {(1 : ℤ)} := by
    ext z
    have ha' : a ∉ Aᶜ := by simp [ha]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, ι,
      Finsupp.singleAddHom_apply, intSeqSumOn_single_of_mem ha,
      intSeqSumOn_single_of_notMem ha', and_true]
  rw [heq, isAddRecognizable_int_iff_isPeriodic] at hpre
  rcases isPeriodic_iff.mp hpre with ⟨p, hp, hper⟩
  have h1p : (1 : ℤ) + (p : ℤ) ∈ ({(1 : ℤ)} : Set ℤ) := (hper 1).mp rfl
  simp only [Set.mem_singleton_iff] at h1p
  omega

/-- Section 4.2 (`main.tex:419`): `Rec(Z*)` is uncountable, proved via parity homomorphisms
`Z* →+ ZMod 2` sending `σ ↦ ∑_{n ∈ A} σ(n) mod 2`. -/
theorem uncountable_addRecSet_intSeq : ¬ (addRecSet IntSeq).Countable := by
  classical
  intro hcount
  let parityHom : Set ℕ+ → (IntSeq →+ ZMod 2) := fun A ↦
    Finsupp.liftAddHom (fun n : ℕ+ ↦ if n ∈ A then Int.castAddHom (ZMod 2) else 0)
  let S' : Set ℕ+ → Set IntSeq := fun A ↦ parityHom A ⁻¹' {(1 : ZMod 2)}
  have hrec : ∀ A : Set ℕ+, IsAddRecognizable (S' A) := fun A ↦
    isAddRecognizable_of_finite_addMonoid (parityHom A) {(1 : ZMod 2)}
  have hmem_unit : ∀ (A : Set ℕ+) (n : ℕ+), intSeqUnit n ∈ S' A ↔ n ∈ A := by
    intro A n
    simp only [S', Set.mem_preimage, Set.mem_singleton_iff, parityHom, intSeqUnit_eq_single,
      Finsupp.liftAddHom_apply_single]
    by_cases hn : n ∈ A
    · simp [hn]
    · simp [hn]
  have hinj : Function.Injective S' := by
    intro A B hAB
    ext n
    rw [← hmem_unit A n, ← hmem_unit B n, hAB]
  let emb : Set ℕ+ → addRecSet IntSeq := fun A ↦ ⟨S' A, mem_addRecSet_iff.mpr (hrec A)⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have _instCount : Countable (addRecSet IntSeq) := hcount.to_subtype
  have hSetCount : Countable (Set ℕ+) := Function.Injective.countable hemb_inj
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

/-- Uncountability of `Rec(ℚ_{>0}, ×, 1)` (`main.tex:419`). -/
theorem uncountable_recSet_posRat : ¬ (recSet (posSubmonoid ℚ)).Countable := by
  intro hcount
  apply uncountable_addRecSet_intSeq
  have hmap : addRecSet IntSeq ⊆
      (fun S : Set (posSubmonoid ℚ) ↦
        (Multiplicative.ofAdd ⁻¹' (posRatMulEquivIntSeq '' S) : Set IntSeq)) ''
        recSet (posSubmonoid ℚ) := by
    intro X hX
    let S : Set (posSubmonoid ℚ) := posRatMulEquivIntSeq ⁻¹' (Multiplicative.toAdd ⁻¹' X)
    refine ⟨S, ?_, ?_⟩
    · rw [mem_recSet_iff, isRecognizable_mulEquiv_preimage_iff,
        ← isAddRecognizable_iff_multiplicative]
      exact mem_addRecSet_iff.mp hX
    · ext σ
      simp only [S, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨q, hq, hEq⟩
        simpa [hEq] using hq
      · intro hσ
        refine ⟨posRatMulEquivIntSeq.symm (Multiplicative.ofAdd σ), ?_, by simp⟩
        simpa using hσ
  exact (hcount.image _).mono hmap

/-- Uncountability of `Rec(ℚ, ×, 1)`
(`main.tex:419` + `rem:Rec-multiplicative-monoids-with-negatives`). -/
theorem uncountable_recSet_rat_mul : ¬ (recSet ℚ).Countable := by
  intro hcount
  apply uncountable_recSet_posRat
  let liftSet : Set (posSubmonoid ℚ) → Set ℚ := fun S ↦ (Subtype.val : posSubmonoid ℚ → ℚ) '' S
  have hinj : Function.Injective liftSet := Set.image_injective.mpr Subtype.val_injective
  have hsub : liftSet '' recSet (posSubmonoid ℚ) ⊆ recSet ℚ := by
    rintro _ ⟨S, hS, rfl⟩
    rw [mem_recSet_iff, isRecognizable_iff_pos_neg]
    constructor
    · have heq : {p : posSubmonoid ℚ | (p : ℚ) ∈ liftSet S} = S :=
        Set.preimage_image_eq S Subtype.val_injective
      rw [heq]
      exact mem_recSet_iff.mp hS
    · have hempty : {p : posSubmonoid ℚ | -(p : ℚ) ∈ liftSet S} = ∅ := by
        ext p
        simp only [liftSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨q, _, hqp⟩
        have hp : 0 < (p : ℚ) := mem_posSubmonoid.mp p.prop
        have hq : 0 < (q : ℚ) := mem_posSubmonoid.mp q.prop
        linarith
      rw [hempty]
      exact isRecognizable_empty
  have himg_count : (liftSet '' recSet (posSubmonoid ℚ)).Countable := hcount.mono hsub
  have _instCount : Countable (liftSet '' recSet (posSubmonoid ℚ)) := himg_count.to_subtype
  have hrec_count : Countable (recSet (posSubmonoid ℚ)) :=
    Function.Injective.countable
      (f := fun S : recSet (posSubmonoid ℚ) ↦
        (⟨liftSet S.1, ⟨S.1, S.2, rfl⟩⟩ : liftSet '' recSet (posSubmonoid ℚ)))
      (fun S₁ S₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)))
  exact Set.countable_coe_iff.mp hrec_count

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the main custom predicates are jointly inhabited on concrete,
non-degenerate intended-domain mathematical objects. -/
theorem nonvacuity_witnesses :
    (IsArbitrarilyDivisible (posSubmonoid ℝ) ∧
      IsAddArbitrarilyDivisible ℚ≥0 ∧
      IsAddArbitrarilyDivisible ℝ≥0) ∧
    (IsUltimatelyPeriodic {n : ℕ | Even n} ∧ IsAddRecognizable {n : ℕ | Even n}) ∧
    (IsPeriodic {z : ℤ | Even z} ∧ IsAddRecognizable {z : ℤ | Even z}) ∧
    (IsNonTrivialProp (Even : ℕ → Prop) ∧ Even (0 : ℕ)) ∧
    (IsNonTrivialProp (Odd : ℕ → Prop) ∧ ¬ Odd (0 : ℕ)) ∧
    (IsNonTrivialProp (Even : ℤ → Prop) ∧ Even (0 : ℤ)) ∧
    (IsNonTrivialProp (Odd : ℤ → Prop) ∧ ¬ Odd (0 : ℤ)) := by
  have hup : IsUltimatelyPeriodic {n : ℕ | Even n} := by
    rw [isUltimatelyPeriodic_iff]
    refine ⟨2, by decide, 1, by decide, fun n _ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hper : IsPeriodic {z : ℤ | Even z} := by
    rw [isPeriodic_iff]
    refine ⟨2, by decide, fun z ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  refine ⟨⟨isArbitrarilyDivisible_posReal, isAddArbitrarilyDivisible_nnrat,
      isAddArbitrarilyDivisible_nnreal⟩,
    ⟨hup, (isAddRecognizable_nat_iff_isUltimatelyPeriodic _).mpr hup⟩,
    ⟨hper, (isAddRecognizable_int_iff_isPeriodic _).mpr hper⟩,
    ⟨isNonTrivialProp_even_nat, ⟨0, rfl⟩⟩,
    ⟨isNonTrivialProp_odd_nat, by rintro ⟨k, hk⟩; omega⟩,
    ⟨isNonTrivialProp_even_int, ⟨0, rfl⟩⟩,
    ⟨isNonTrivialProp_odd_int, by rintro ⟨k, hk⟩; omega⟩⟩

end Papers.arxiv_2502_07314
