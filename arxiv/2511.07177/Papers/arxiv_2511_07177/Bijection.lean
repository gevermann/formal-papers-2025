module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Aïd, "A Choice-free look at
   algebraic extensions of valuations", arXiv:2511.07177, https://arxiv.org/abs/2511.07177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Papers.arxiv_2511_07177.Ideals

import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Bijection Between Maximal Ideals and Valuation Extensions

This module formalizes Section 3 of Cédric Aïd's *"A Choice-free look at algebraic extensions of
valuations"* (`arXiv:2511.07177`), establishing a bijection between the maximal ideals of the
relative integral closure `R = integralClosure v.valuationSubring L` of a valuation ring in an
algebraic field extension `L / K` and the valuation subrings of `L` extending `v.valuationSubring`.

## Main declarations

* `Papers.arxiv_2511_07177.isIntegrallyClosed_valuationSubring` and
  `Papers.arxiv_2511_07177.integralClosure_valuationSubring_eq_bot`: relative integral closure of
  `O_v` in `K` is trivial (`O_v` is integrally closed).
* `Papers.arxiv_2511_07177.isIntegral_leading_mul`: if `∑ i ≤ n, a i • x ^ i = 0`, then
  `a n • x` is integral over the base ring.
* `Papers.arxiv_2511_07177.localizationAtPrime` and
  `Papers.arxiv_2511_07177.valuationSubringOfPrime`: for a prime ideal `I` of `R` contracting
  to `m_v` in `O_v`, the localization `R_I` is a valuation subring of `L` extending `O_v`.
* `Papers.arxiv_2511_07177.maximalIdealComap` and
  `Papers.arxiv_2511_07177.isMaximal_maximalIdealComap`: for any valuation subring `W` of `L`
  extending `O_v` (or valuation `w` extending `v`), `m_W ∩ R` is a maximal ideal of `R`.
* `Papers.arxiv_2511_07177.ideal_map_localization_comap`: contraction identity `I R_I ∩ R = I`.
* `Papers.arxiv_2511_07177.valuationSubringOfPrime_maximalIdealComap`: inverse identity
  `R_{m_W ∩ R} = W`.
* `Papers.arxiv_2511_07177.maximalSpectrumEquivValuationSubring` and
  `Papers.arxiv_2511_07177.maximalIdealEquivValuationSubring`: explicit bijection between
  maximal ideals of `R` and valuation subrings of `L` extending `O_v`.

## Source correspondence

Corresponds to Section 3 (`The Bijection`) of
`valuation_extensions.tex` (`arXiv:2511.07177`):
* Lemma `\label{cl}`: `isIntegrallyClosed_valuationSubring`,
  `integralClosure_valuationSubring_eq_bot`.
* Lemma `\label{ax}`: `isIntegral_leading_mul`.
* Proposition `\label{loc}`: `localizationAtPrime`, `mem_or_inv_mem_localizationAtPrime`,
  `valuationSubringOfPrime`, `valuationSubringOfPrime_comap`,
  `maximalIdeal_valuationSubringOfPrime_comap`.
* Proposition `\label{max}`: `integralClosure_le_of_comap_eq`, `maximalIdealComap`,
  `isMaximal_maximalIdealComap`, `isMaximal_maximalIdealComap_valuation`.
* Lemma `\label{invloc}`: `ideal_map_localization_comap`.
* Proposition `\label{invmax}`: `valuationSubringOfPrime_maximalIdealComap`.
* Theorem `\label{bijection}`: `maximalSpectrumEquivValuationSubring`,
  `maximalIdealEquivValuationSubring`.

## Formalization Notes

None.
-/

@[expose] public section

open IsLocalRing Polynomial

namespace Papers.arxiv_2511_07177

section PreliminaryLemmas

/-- A valuation subring `v.valuationSubring` of a field `K` is integrally closed. -/
theorem isIntegrallyClosed_valuationSubring {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    IsIntegrallyClosed v.valuationSubring :=
  (Valuation.valuationSubring.integers v).isIntegrallyClosed

/-- A valuation subring `v.valuationSubring` of a field `K` is relatively integrally closed in
`K`. -/
theorem integralClosure_valuationSubring_eq_bot {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    integralClosure v.valuationSubring K = ⊥ :=
  (Valuation.valuationSubring.integers v).integralClosure

private theorem integralClosure_eq_bot_of_valuationSubring {L : Type*} [Field L]
    (W : ValuationSubring L) :
    integralClosure W L = ⊥ :=
  (ValuationRing.integers W L).integralClosure

/-- If `x` satisfies a polynomial relation `∑ i ≤ n, a i • x ^ i = 0` over a commutative ring `R`,
then `a n • x` is integral over `R`. -/
theorem isIntegral_leading_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℕ) (a : ℕ → R) (x : S) (h : ∑ i ∈ Finset.range (n + 1), a i • x ^ i = 0) :
    IsIntegral R (a n • x) := by
  classical
  cases n with
  | zero =>
    rw [Finset.sum_range_one, pow_zero] at h
    have hx0 : a 0 • x = 0 := by
      rw [← one_mul x, ← smul_mul_assoc, h, zero_mul]
    rw [hx0]
    exact isIntegral_zero
  | succ m =>
    let q : R[X] := ∑ i ∈ Finset.range (m + 1), C (a (m + 1) ^ (m - i) * a i) * X ^ i
    have hfMonic : (X ^ (m + 1) + q).Monic := by
      by_cases hq0 : q = 0
      · rw [hq0, add_zero]
        exact monic_X_pow (m + 1)
      · have hqNat : q.natDegree ≤ m := by
          refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
          exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        have hqDeg : q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree hq0]
          exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hqNat)
        exact monic_X_pow_add hqDeg
    refine ⟨X ^ (m + 1) + q, hfMonic, ?_⟩
    have hpow : ∀ i ∈ Finset.range (m + 1),
        algebraMap R S (a (m + 1) ^ (m - i) * a i) * (a (m + 1) • x) ^ i =
          algebraMap R S (a (m + 1) ^ m) * (a i • x ^ i) := by
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow]
      simp only [map_mul, map_pow]
      have hexp : (algebraMap R S (a (m + 1))) ^ (m - i) *
          (algebraMap R S (a (m + 1))) ^ i = (algebraMap R S (a (m + 1))) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel him]
      calc
        (algebraMap R S (a (m + 1))) ^ (m - i) * algebraMap R S (a i) *
            ((algebraMap R S (a (m + 1))) ^ i * x ^ i)
          = ((algebraMap R S (a (m + 1))) ^ (m - i) * (algebraMap R S (a (m + 1))) ^ i) *
              (algebraMap R S (a i) * x ^ i) := by ring
        _ = (algebraMap R S (a (m + 1))) ^ m * (algebraMap R S (a i) * x ^ i) := by rw [hexp]
    have hlead : (a (m + 1) • x) ^ (m + 1) =
        algebraMap R S (a (m + 1) ^ m) * (a (m + 1) • x ^ (m + 1)) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, pow_succ]
      simp only [map_pow]
      ring
    let ev : R[X] →+ S :=
      { toFun := eval₂ (algebraMap R S) (a (m + 1) • x)
        map_zero' := eval₂_zero (algebraMap R S) (a (m + 1) • x)
        map_add' := fun _ _ ↦ eval₂_add _ _ }
    have hqEval : eval₂ (algebraMap R S) (a (m + 1) • x) q =
        ∑ i ∈ Finset.range (m + 1),
          algebraMap R S (a (m + 1) ^ (m - i) * a i) * (a (m + 1) • x) ^ i := by
      change ev (∑ i ∈ Finset.range (m + 1), C (a (m + 1) ^ (m - i) * a i) * X ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ev]
    rw [eval₂_add, eval₂_X_pow, hqEval, Finset.sum_congr rfl hpow, ← Finset.mul_sum, hlead,
      ← mul_add, add_comm (a (m + 1) • x ^ (m + 1)), ← Finset.sum_range_succ, h, mul_zero]

end PreliminaryLemmas

section BijectionSection

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

private theorem isFractionRing_integralClosure (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L] :
    IsFractionRing (integralClosure v.valuationSubring L) L := by
  have : Algebra.IsAlgebraic v.valuationSubring L :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K L)
  exact integralClosure.isFractionRing_of_algebraic (A := v.valuationSubring) (L := L)
    fun x hx ↦ IsFractionRing.to_map_eq_zero_iff.mp
      ((map_eq_zero (algebraMap K L)).mp
        ((IsScalarTower.algebraMap_apply v.valuationSubring K L x).symm.trans hx))

/-- The localization of `R = integralClosure v.valuationSubring L` at a prime ideal `I`, realized
as a subalgebra of `L`. -/
@[no_expose]
noncomputable def localizationAtPrime (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime] :
    Subalgebra (integralClosure v.valuationSubring L) L :=
  let _ := isFractionRing_integralClosure (L := L) v
  Localization.subalgebra.ofField (A := integralClosure v.valuationSubring L) L
    I.primeCompl I.primeCompl_le_nonZeroDivisors

/-- Membership characterization in `localizationAtPrime v I`. -/
theorem mem_localizationAtPrime_iff (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime] (x : L) :
    x ∈ localizationAtPrime v I ↔
      ∃ (a s : integralClosure v.valuationSubring L),
        s ∉ I ∧ x = (a : L) * (s : L)⁻¹ := by
  unfold localizationAtPrime
  rw [Localization.subalgebra.ofField, ← SetLike.mem_coe, Subalgebra.coe_copy]
  simp only [Ideal.mem_primeCompl_iff, exists_prop]
  rfl

private lemma exists_normalized_relation (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L] (x : L) :
    ∃ (n : ℕ) (c : ℕ → v.valuationSubring),
      (∃ k ≤ n, c k = 1) ∧ (∀ i, n < i → c i = 0) ∧
        ∑ i ∈ Finset.range (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i = 0 := by
  classical
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  set n := p.natDegree
  obtain ⟨k, hk, hck_ne, hkO⟩ := v.valuationSubring.exists_ne_zero_and_div_mem
    ⟨n, Finset.self_mem_range_succ n, leadingCoeff_ne_zero.mpr hp0⟩
  let c : ℕ → v.valuationSubring := fun i ↦
    if hi : i ≤ n then ⟨p.coeff i / p.coeff k, hkO i (Finset.mem_range_succ_iff.mpr hi)⟩ else 0
  refine ⟨n, c, ⟨k, Finset.mem_range_succ_iff.mp hk, ?_⟩, fun i hi ↦ ?_, ?_⟩
  · ext
    dsimp only [c]
    split_ifs with h
    · exact div_self hck_ne
    · exact absurd (Finset.mem_range_succ_iff.mp hk) h
  · dsimp only [c]
    split_ifs with h
    · exact absurd h (not_le.mpr hi)
    · rfl
  · rw [aeval_eq_sum_range] at hpx
    have hsum : ∑ i ∈ Finset.range (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i =
        (algebraMap K L (p.coeff k))⁻¹ * ∑ i ∈ Finset.range (n + 1), p.coeff i • x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
      have hci : algebraMap v.valuationSubring L (c i) =
          algebraMap K L (p.coeff i * (p.coeff k)⁻¹) := by
        dsimp only [c]
        split_ifs
        simp only [div_eq_mul_inv]
        rfl
      rw [hci, map_mul, map_inv₀, Algebra.smul_def]
      ring
    rw [hsum, hpx, mul_zero]

private lemma tail_sum_succ {v : Valuation K Γ₀} {n : ℕ}
    (c : ℕ → v.valuationSubring) (hc0 : ∀ i, n < i → c i = 0) (x : L) (m : ℕ) :
    (∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)) =
      x * (∑ i ∈ Finset.Ico (m + 1) (n + 1),
        algebraMap v.valuationSubring L (c i) * x ^ (i - (m + 1))) +
        algebraMap v.valuationSubring L (c m) := by
  by_cases hmn : m ≤ n
  · rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hmn), Nat.sub_self, pow_zero, mul_one,
      add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hexp : i - m = (i - (m + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · have hm_gt : n < m := not_le.mp hmn
    have h1 : Finset.Ico m (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h2 : Finset.Ico (m + 1) (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty, mul_zero, zero_add, hc0 m hm_gt, map_zero]

private lemma tail_mem_integralClosure (v : Valuation K Γ₀) {n : ℕ} {x : L}
    (c : ℕ → v.valuationSubring) (hc0 : ∀ i, n < i → c i = 0)
    (hrel : ∑ i ∈ Finset.range (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i = 0)
    {m : ℕ} (hmn : m ≤ n)
    (hnext : x * (∑ i ∈ Finset.Ico (m + 1) (n + 1),
      algebraMap v.valuationSubring L (c i) * x ^ (i - (m + 1))) ∈
      integralClosure v.valuationSubring L) :
    (∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)) ∈
      integralClosure v.valuationSubring L ∧
    x * (∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)) ∈
      integralClosure v.valuationSubring L := by
  classical
  let R := integralClosure v.valuationSubring L
  set αm := ∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)
  set αm1 := ∑ i ∈ Finset.Ico (m + 1) (n + 1),
    algebraMap v.valuationSubring L (c i) * x ^ (i - (m + 1))
  have hαm_eq : αm = x * αm1 + algebraMap v.valuationSubring L (c m) :=
    tail_sum_succ c hc0 x m
  have hαm_mem : αm ∈ R := by
    rw [hαm_eq]
    exact R.add_mem hnext (algebraMap v.valuationSubring R (c m)).2
  refine ⟨hαm_mem, ?_⟩
  let b : ℕ → R := fun i ↦ if i < m then algebraMap v.valuationSubring R (c i) else ⟨αm, hαm_mem⟩
  have hsum : ∑ i ∈ Finset.range (m + 1), b i • x ^ i = 0 := by
    rw [Finset.sum_range_succ]
    have hfront : ∑ i ∈ Finset.range m, b i • x ^ i =
        ∑ i ∈ Finset.range m, algebraMap v.valuationSubring L (c i) * x ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hbi : b i = algebraMap v.valuationSubring R (c i) := by simp [b, him]
      rw [hbi]
      exact Algebra.smul_def _ _
    have hbm_val : b m = ⟨αm, hαm_mem⟩ := by simp [b]
    have hlast : b m • x ^ m = (x * αm1 + algebraMap v.valuationSubring L (c m)) * x ^ m := by
      rw [hbm_val]
      change αm * x ^ m = _
      rw [hαm_eq]
    have htail : x ^ (m + 1) * αm1 =
        ∑ i ∈ Finset.Ico (m + 1) (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : m + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      calc
        x ^ (m + 1) * (algebraMap v.valuationSubring L (c i) * x ^ (i - (m + 1)))
          = algebraMap v.valuationSubring L (c i) * (x ^ (m + 1) * x ^ (i - (m + 1))) := by ring
        _ = algebraMap v.valuationSubring L (c i) * x ^ i := by
          rw [← pow_add, Nat.add_sub_cancel' him]
    calc
      ∑ i ∈ Finset.range m, b i • x ^ i + b m • x ^ m
        = (∑ i ∈ Finset.range m, algebraMap v.valuationSubring L (c i) * x ^ i +
            algebraMap v.valuationSubring L (c m) * x ^ m) + x ^ (m + 1) * αm1 := by
          rw [hfront, hlast]
          ring
      _ = ∑ i ∈ Finset.range (m + 1), algebraMap v.valuationSubring L (c i) * x ^ i +
            ∑ i ∈ Finset.Ico (m + 1) (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i := by
          rw [← Finset.sum_range_succ, htail]
      _ = ∑ i ∈ Finset.range (n + 1), algebraMap v.valuationSubring L (c i) * x ^ i :=
          Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hmn)
      _ = 0 := hrel
  have hint : IsIntegral R (x * αm) := by
    have hbm_val : b m = ⟨αm, hαm_mem⟩ := by simp [b]
    have hbm : b m • x = x * αm := by
      rw [hbm_val]
      change αm * x = x * αm
      exact mul_comm _ _
    simpa only [hbm] using isIntegral_leading_mul m b x hsum
  exact isIntegral_trans (R := v.valuationSubring) (x * αm) hint

/-- For a prime ideal `I` of `R = integralClosure v.valuationSubring L` contracting to `m_v` in
`O_v`, every element `x ∈ L` satisfies `x ∈ R_I` or `x⁻¹ ∈ R_I`. -/
theorem mem_or_inv_mem_localizationAtPrime (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring)
    (x : L) :
    x ∈ localizationAtPrime v I ∨ x⁻¹ ∈ localizationAtPrime v I := by
  let R := integralClosure v.valuationSubring L
  obtain ⟨n, c, ⟨k, hkn, hck⟩, hc0, hrel⟩ := exists_normalized_relation v x
  let α : ℕ → L := fun m ↦
    ∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)
  have hind : ∀ m : ℕ, m ≤ n + 1 →
      (∃ hmem : x * α m ∈ R, (⟨x * α m, hmem⟩ : R) ∈ I) →
      (∃ j < m, c j = 1) →
      x ∈ localizationAtPrime v I ∨ x⁻¹ ∈ localizationAtPrime v I := by
    intro m
    induction m with
    | zero =>
      intro _ _ ⟨j, hj, _⟩
      exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro hm1 ⟨hxαm1_mem, hxαm1_I⟩ ⟨j, hj, hcj⟩
      have hmn : m ≤ n := Nat.le_of_lt_succ hm1
      obtain ⟨hαm_mem, hxαm_mem⟩ := tail_mem_integralClosure v c hc0 hrel hmn hxαm1_mem
      let r₁ : R := ⟨α m, hαm_mem⟩
      let r₂ : R := ⟨x * α m, hxαm_mem⟩
      by_cases hcm : c m ∈ maximalIdeal v.valuationSubring
      · by_cases hr₂ : r₂ ∈ I
        · have hjm : j < m := by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · exact hlt
            · rw [hcj] at hcm
              exact absurd hcm (fun hmem ↦ (Ideal.IsMaximal.ne_top inferInstance)
                (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one))
          exact ih (hmn.trans n.le_succ) ⟨hxαm_mem, hr₂⟩ ⟨j, hjm, hcj⟩
        · right
          rw [mem_localizationAtPrime_iff]
          refine ⟨r₁, r₂, hr₂, ?_⟩
          have hr₂_ne : (r₂ : L) ≠ 0 := fun h0 ↦ hr₂ (by
            have : r₂ = 0 := Subtype.ext h0
            rw [this]
            exact I.zero_mem)
          change x⁻¹ = α m * (x * α m)⁻¹
          have hαm_ne : α m ≠ 0 := fun h0 ↦ hr₂_ne (by simp [r₂, h0])
          rw [mul_inv, mul_comm x⁻¹ (α m)⁻¹, ← mul_assoc, mul_inv_cancel₀ hαm_ne, one_mul]
      · left
        have hr₁ : r₁ ∉ I := by
          intro hr₁_I
          have hsub : algebraMap v.valuationSubring R (c m) ∈ I := by
            have heq : algebraMap v.valuationSubring R (c m) =
                r₁ - ⟨x * α (m + 1), hxαm1_mem⟩ := by
              ext
              change algebraMap v.valuationSubring L (c m) = α m - x * α (m + 1)
              dsimp only [α]
              rw [tail_sum_succ c hc0 x m, add_sub_cancel_left]
            rw [heq]
            exact I.sub_mem hr₁_I hxαm1_I
          rw [← Ideal.mem_comap (f := algebraMap v.valuationSubring R), hI] at hsub
          exact hcm hsub
        rw [mem_localizationAtPrime_iff]
        refine ⟨r₂, r₁, hr₁, ?_⟩
        have hr₁_ne : (r₁ : L) ≠ 0 := fun h0 ↦ hr₁ (by
          have : r₁ = 0 := Subtype.ext h0
          rw [this]
          exact I.zero_mem)
        change x = (x * α m) * (α m)⁻¹
        rw [mul_assoc, mul_inv_cancel₀ hr₁_ne, mul_one]
  have hαn1 : x * α (n + 1) = 0 := by
    simp [α]
  have hmem0 : x * α (n + 1) ∈ R := by
    rw [hαn1]
    exact R.zero_mem
  have hI0 : (⟨x * α (n + 1), hmem0⟩ : R) ∈ I := by
    have : (⟨x * α (n + 1), hmem0⟩ : R) = 0 := Subtype.ext hαn1
    rw [this]
    exact I.zero_mem
  exact hind (n + 1) le_rfl ⟨hmem0, hI0⟩ ⟨k, Nat.lt_succ_of_le hkn, hck⟩

/-- The valuation subring `R_I` of `L` associated to a prime ideal `I` of
`R = integralClosure v.valuationSubring L` contracting to `m_v` in `O_v`. -/
@[no_expose]
noncomputable def valuationSubringOfPrime (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring) :
    ValuationSubring L where
  __ := (localizationAtPrime v I).toSubring
  mem_or_inv_mem' := mem_or_inv_mem_localizationAtPrime v I hI

/-- Membership in `valuationSubringOfPrime v I hI` coincides with membership in
`localizationAtPrime v I`. -/
@[simp]
theorem mem_valuationSubringOfPrime_iff (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring)
    (x : L) :
    x ∈ valuationSubringOfPrime v I hI ↔
      ∃ (a s : integralClosure v.valuationSubring L),
        s ∉ I ∧ x = (a : L) * (s : L)⁻¹ :=
  mem_localizationAtPrime_iff v I x

/-- Every element of `R = integralClosure v.valuationSubring L` belongs to
`valuationSubringOfPrime v I hI`. -/
theorem integralClosure_le_valuationSubringOfPrime (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring)
    {x : L} (hx : x ∈ integralClosure v.valuationSubring L) :
    x ∈ valuationSubringOfPrime v I hI :=
  Subalgebra.algebraMap_mem (localizationAtPrime v I) ⟨x, hx⟩

/-- The valuation subring `valuationSubringOfPrime v I hI` extends `v.valuationSubring`. -/
theorem valuationSubringOfPrime_comap (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring) :
    (valuationSubringOfPrime v I hI).comap (algebraMap K L) = v.valuationSubring := by
  let R := integralClosure v.valuationSubring L
  apply le_antisymm
  · intro x hx
    rw [ValuationSubring.mem_comap] at hx
    by_contra hx_not
    have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ v.valuationSubring.zero_mem)
    have hinv_mem : x⁻¹ ∈ v.valuationSubring :=
      (v.valuationSubring.mem_or_inv_mem x).resolve_left hx_not
    have hinv_max : (⟨x⁻¹, hinv_mem⟩ : v.valuationSubring) ∈ maximalIdeal v.valuationSubring := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
      exact Or.inr hx_not
    have hinv_I : algebraMap v.valuationSubring R ⟨x⁻¹, hinv_mem⟩ ∈ I := by
      rw [← Ideal.mem_comap (f := algebraMap v.valuationSubring R), hI]
      exact hinv_max
    rw [mem_valuationSubringOfPrime_iff] at hx
    obtain ⟨a, s, hsI, hxs⟩ := hx
    have hs0 : (s : L) ≠ 0 := fun h0 ↦ hsI (by
      have : s = 0 := Subtype.ext h0
      rw [this]
      exact I.zero_mem)
    have hmul : s = a * algebraMap v.valuationSubring R ⟨x⁻¹, hinv_mem⟩ := by
      ext
      calc
        (s : L) = ((a : L) * (s : L)⁻¹ * algebraMap K L x⁻¹) * (s : L) := by
          rw [← hxs, ← map_mul, mul_inv_cancel₀ hx0, map_one, one_mul]
        _ = (a : L) * algebraMap K L x⁻¹ * ((s : L)⁻¹ * (s : L)) := by ring
        _ = (a : L) * algebraMap K L x⁻¹ := by rw [inv_mul_cancel₀ hs0, mul_one]
        _ = (a : L) * (algebraMap v.valuationSubring R ⟨x⁻¹, hinv_mem⟩ : L) := rfl
    exact hsI (hmul ▸ I.mul_mem_left a hinv_I)
  · intro x hx
    rw [ValuationSubring.mem_comap]
    exact integralClosure_le_valuationSubringOfPrime v I hI
      (algebraMap v.valuationSubring R ⟨x, hx⟩).2

private lemma comap_maximalIdeal_of_valuationSubring_comap (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    (maximalIdeal W).comap
      (((algebraMap K L).comp v.valuationSubring.subtype).codRestrict W.toSubring
        fun x ↦ ValuationSubring.mem_comap.mp (by rw [hW]; exact x.2)) =
      maximalIdeal v.valuationSubring := by
  ext ⟨x, hx⟩
  rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  simp only [ValuationSubring.mem_nonunits_iff_or]
  change (algebraMap K L x = 0 ∨ (algebraMap K L x)⁻¹ ∉ W) ↔ (x = 0 ∨ x⁻¹ ∉ v.valuationSubring)
  rw [map_eq_zero, ← map_inv₀, ← ValuationSubring.mem_comap, hW]

/-- The maximal ideal of `valuationSubringOfPrime v I hI` contracts to `m_v` in `O_v`. -/
theorem maximalIdeal_valuationSubringOfPrime_comap (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring) :
    (maximalIdeal (valuationSubringOfPrime v I hI)).comap
      (((algebraMap K L).comp v.valuationSubring.subtype).codRestrict
        (valuationSubringOfPrime v I hI).toSubring
        fun x ↦ ValuationSubring.mem_comap.mp
          (by rw [valuationSubringOfPrime_comap v I hI]; exact x.2)) =
      maximalIdeal v.valuationSubring :=
  comap_maximalIdeal_of_valuationSubring_comap v (valuationSubringOfPrime v I hI)
    (valuationSubringOfPrime_comap v I hI)

/-- Any valuation subring `W` of `L` extending `O_v` contains the relative integral closure
`R = integralClosure v.valuationSubring L`. -/
theorem integralClosure_le_of_comap_eq (v : Valuation K Γ₀)
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring)
    {x : L} (hx : x ∈ integralClosure v.valuationSubring L) :
    x ∈ W := by
  let φ : v.valuationSubring →+* W :=
    ((algebraMap K L).comp v.valuationSubring.subtype).codRestrict W.toSubring
      fun a ↦ ValuationSubring.mem_comap.mp (by rw [hW]; exact a.2)
  have hcomp : (algebraMap W L).comp φ = (algebraMap K L).comp v.valuationSubring.subtype := by
    ext a
    rfl
  obtain ⟨p, hpMonic, hpEval⟩ := hx
  have hintW : IsIntegral W x := by
    refine ⟨p.map φ, hpMonic.map φ, ?_⟩
    rw [eval₂_map, hcomp]
    exact hpEval
  have hbot : x ∈ integralClosure W L := hintW
  rw [integralClosure_eq_bot_of_valuationSubring W, Algebra.mem_bot] at hbot
  obtain ⟨w, rfl⟩ := hbot
  exact w.2

/-- The ring inclusion from `R = integralClosure v.valuationSubring L` into a valuation subring `W`
of `L` extending `O_v`. -/
def inclusionOfComapEq (v : Valuation K Γ₀) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    integralClosure v.valuationSubring L →+* W :=
  (integralClosure v.valuationSubring L).subtype.codRestrict W.toSubring
    fun x ↦ integralClosure_le_of_comap_eq v W hW x.2

@[simp]
theorem coe_inclusionOfComapEq (v : Valuation K Γ₀) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring)
    (x : integralClosure v.valuationSubring L) :
    (inclusionOfComapEq v W hW x : L) = x :=
  rfl

/-- The contraction `m_W ∩ R` of the maximal ideal of a valuation subring `W` of `L` extending `O_v`
to the relative integral closure `R = integralClosure v.valuationSubring L`. -/
def maximalIdealComap (v : Valuation K Γ₀) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    Ideal (integralClosure v.valuationSubring L) :=
  (maximalIdeal W).comap (inclusionOfComapEq v W hW)

/-- Membership in `maximalIdealComap v W hW`. -/
@[simp]
theorem mem_maximalIdealComap_iff (v : Valuation K Γ₀) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring)
    (x : integralClosure v.valuationSubring L) :
    x ∈ maximalIdealComap v W hW ↔ inclusionOfComapEq v W hW x ∈ maximalIdeal W :=
  Iff.rfl

/-- For any valuation subring `W` of `L` extending `O_v`, `m_W ∩ R` is a maximal ideal of
`R = integralClosure v.valuationSubring L`. -/
theorem isMaximal_maximalIdealComap (v : Valuation K Γ₀) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    (maximalIdealComap v W hW).IsMaximal := by
  let _ : (maximalIdealComap v W hW).IsPrime :=
    Ideal.IsPrime.comap (inclusionOfComapEq v W hW)
  refine isMaximal_of_isPrime_of_comap_eq v (maximalIdealComap v W hW) ?_
  rw [maximalIdealComap, Ideal.comap_comap]
  exact comap_maximalIdeal_of_valuationSubring_comap v W hW

/-- For any valuation `w` on `L` extending `v`, `w.valuationSubring` contracts to
`v.valuationSubring`. -/
theorem comap_valuationSubring_of_hasExtension (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    w.valuationSubring.comap (algebraMap K L) = v.valuationSubring := by
  ext x
  simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  exact Valuation.HasExtension.val_map_le_one_iff v w x

/-- For any valuation `w` on `L` extending `v`, `m_w ∩ R` is a maximal ideal of `R`. -/
theorem isMaximal_maximalIdealComap_valuation (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    (maximalIdealComap v w.valuationSubring
      (comap_valuationSubring_of_hasExtension v w)).IsMaximal :=
  isMaximal_maximalIdealComap v w.valuationSubring (comap_valuationSubring_of_hasExtension v w)

/-- For a prime ideal `I` of a commutative ring `R`, its extension and contraction along
localization at `I` satisfies `I R_I ∩ R = I`. -/
theorem ideal_map_localization_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) [I.IsPrime] [IsLocalization.AtPrime S I] :
    (Ideal.map (algebraMap R S) I).comap (algebraMap R S) = I := by
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff I.primeCompl S] at hx
  rcases hx with ⟨⟨⟨a, haI⟩, ⟨s, hs⟩⟩, hrs⟩
  have heq : algebraMap R S (s * x) = algebraMap R S a := by
    simpa only [map_mul, Algebra.smul_def, mul_comm] using hrs
  obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq_iff_exists I.primeCompl S).mp heq
  have hmem : (c * s) * x ∈ I := by
    have h1 : (c * s) * x = c * a := by linear_combination hce
    rw [h1]
    exact I.mul_mem_left c haI
  exact (‹I.IsPrime›.mem_or_mem hmem).resolve_left (I.primeCompl.mul_mem hc hs)

/-- For a valuation subring `W` of `L` extending `O_v` and `I = m_W ∩ R`, we have `R_I = W`. -/
theorem valuationSubringOfPrime_maximalIdealComap (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (W : ValuationSubring L) (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    have : (maximalIdealComap v W hW).IsMaximal := isMaximal_maximalIdealComap v W hW
    valuationSubringOfPrime v (maximalIdealComap v W hW)
      (comap_eq_maximalIdeal_of_isMaximal v (maximalIdealComap v W hW)) = W := by
  let I := maximalIdealComap v W hW
  let _ : I.IsMaximal := isMaximal_maximalIdealComap v W hW
  let R := integralClosure v.valuationSubring L
  apply le_antisymm
  · intro x hx
    rw [mem_valuationSubringOfPrime_iff] at hx
    obtain ⟨a, s, hsI, rfl⟩ := hx
    have haW : (a : L) ∈ W := integralClosure_le_of_comap_eq v W hW a.2
    have hs_not_max : inclusionOfComapEq v W hW s ∉ maximalIdeal W := hsI
    have hs_unit : IsUnit (inclusionOfComapEq v W hW s) :=
      notMem_maximalIdeal.mp hs_not_max
    have hs_inv_W : (s : L)⁻¹ ∈ W := by
      have hcoe : ((hs_unit.unit⁻¹ : Wˣ) : L) = (s : L)⁻¹ :=
        eq_inv_of_mul_eq_one_left (congrArg Subtype.val hs_unit.val_inv_mul)
      rw [← hcoe]
      exact SetLike.coe_mem _
    exact W.mul_mem _ _ haW hs_inv_W
  · intro x hx
    obtain ⟨n, c, ⟨k, hkn, hck⟩, hc0, hrel⟩ := exists_normalized_relation v x
    let α : ℕ → L := fun m ↦
      ∑ i ∈ Finset.Ico m (n + 1), algebraMap v.valuationSubring L (c i) * x ^ (i - m)
    have hind : ∀ m : ℕ, m ≤ n + 1 →
        (∃ hmem : x * α m ∈ R, (⟨x * α m, hmem⟩ : R) ∈ I) →
        (∃ j < m, c j = 1) →
        x ∈ valuationSubringOfPrime v I
          (comap_eq_maximalIdeal_of_isMaximal v I) := by
      intro m
      induction m with
      | zero =>
        intro _ _ ⟨j, hj, _⟩
        exact absurd hj (Nat.not_lt_zero j)
      | succ m ih =>
        intro hm1 ⟨hxαm1_mem, hxαm1_I⟩ ⟨j, hj, hcj⟩
        have hmn : m ≤ n := Nat.le_of_lt_succ hm1
        obtain ⟨hαm_mem, hxαm_mem⟩ := tail_mem_integralClosure v c hc0 hrel hmn hxαm1_mem
        let r₁ : R := ⟨α m, hαm_mem⟩
        let r₂ : R := ⟨x * α m, hxαm_mem⟩
        have hxαm1_val : W.valuation (x * α (m + 1)) < 1 :=
          (W.valuation_lt_one_iff (inclusionOfComapEq v W hW ⟨x * α (m + 1), hxαm1_mem⟩)).mp
            hxαm1_I
        by_cases hcm : c m ∈ maximalIdeal v.valuationSubring
        · have hcm_val : W.valuation (algebraMap v.valuationSubring L (c m)) < 1 := by
            have hmemW : algebraMap K L (c m : K) ∈ W.nonunits := by
              rw [← ValuationSubring.mem_nonunits_comap, hW, ValuationSubring.coe_mem_nonunits_iff]
              exact hcm
            exact (W.mem_nonunits_iff).mp hmemW
          have hαm_val : W.valuation (α m) < 1 := by
            dsimp only [α]
            rw [tail_sum_succ c hc0 x m]
            exact (W.valuation.map_add _ _).trans_lt (max_lt hxαm1_val hcm_val)
          have hr₁_I : r₁ ∈ I :=
            (W.valuation_lt_one_iff (inclusionOfComapEq v W hW r₁)).mpr hαm_val
          have hxαm_val : W.valuation (x * α m) < 1 := by
            rw [map_mul]
            exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff x).mpr hx)).trans_lt
              hαm_val
          have hr₂_I : r₂ ∈ I :=
            (W.valuation_lt_one_iff (inclusionOfComapEq v W hW r₂)).mpr hxαm_val
          have hjm : j < m := by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · exact hlt
            · rw [hcj] at hcm
              exact absurd hcm (fun hmem ↦ (Ideal.IsMaximal.ne_top inferInstance)
                (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one))
          exact ih (hmn.trans n.le_succ) ⟨hxαm_mem, hr₂_I⟩ ⟨j, hjm, hcj⟩
        · have hcm_unit : v.valuationSubring.valuation (c m : K) = 1 :=
            (v.valuationSubring.valuation_eq_one_iff (c m)).mp (notMem_maximalIdeal.mp hcm)
          have hcm_val : W.valuation (algebraMap K L (c m : K)) = 1 :=
            ValuationSubring.valuation_map_eq_one hW.ge hcm_unit
          have hlt : W.valuation (x * ∑ i ∈ Finset.Ico (m + 1) (n + 1),
              algebraMap v.valuationSubring L (c i) * x ^ (i - (m + 1))) <
              W.valuation (algebraMap v.valuationSubring L (c m)) := by
            change W.valuation (x * α (m + 1)) < W.valuation (algebraMap K L (c m : K))
            rw [hcm_val]
            exact hxαm1_val
          have hαm_val : W.valuation (α m) = 1 := by
            dsimp only [α]
            rw [tail_sum_succ c hc0 x m, W.valuation.map_add_eq_of_lt_right hlt]
            exact hcm_val
          have hr₁_not_I : r₁ ∉ I := fun hr₁_I ↦
            ((W.valuation_lt_one_iff (inclusionOfComapEq v W hW r₁)).mp hr₁_I).ne hαm_val
          rw [mem_valuationSubringOfPrime_iff]
          refine ⟨r₂, r₁, hr₁_not_I, ?_⟩
          have hr₁_ne : (r₁ : L) ≠ 0 := fun h0 ↦ hr₁_not_I (by
            have : r₁ = 0 := Subtype.ext h0
            rw [this]
            exact I.zero_mem)
          change x = (x * α m) * (α m)⁻¹
          rw [mul_assoc, mul_inv_cancel₀ hr₁_ne, mul_one]
    have hαn1 : x * α (n + 1) = 0 := by simp [α]
    have hmem0 : x * α (n + 1) ∈ R := by rw [hαn1]; exact R.zero_mem
    have hI0 : (⟨x * α (n + 1), hmem0⟩ : R) ∈ I := by
      have : (⟨x * α (n + 1), hmem0⟩ : R) = 0 := Subtype.ext hαn1
      rw [this]
      exact I.zero_mem
    exact hind (n + 1) le_rfl ⟨hmem0, hI0⟩ ⟨k, Nat.lt_succ_of_le hkn, hck⟩

private theorem maximalIdealComap_valuationSubringOfPrime (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] (I : Ideal (integralClosure v.valuationSubring L)) [I.IsPrime]
    (hI : I.comap (algebraMap v.valuationSubring (integralClosure v.valuationSubring L)) =
      maximalIdeal v.valuationSubring) :
    maximalIdealComap v (valuationSubringOfPrime v I hI)
      (valuationSubringOfPrime_comap v I hI) = I := by
  ext r
  rw [mem_maximalIdealComap_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rcases hr with hr0 | hr_inv
    · have : r = 0 := Subtype.ext hr0
      rw [this]
      exact I.zero_mem
    · by_contra hrI
      apply hr_inv
      rw [mem_valuationSubringOfPrime_iff]
      exact ⟨1, r, hrI, by simp⟩
  · by_cases hr0 : (r : L) = 0
    · exact Or.inl hr0
    · right
      intro hinv
      rw [mem_valuationSubringOfPrime_iff] at hinv
      obtain ⟨a, s, hsI, hinv_eq⟩ := hinv
      have hs0 : (s : L) ≠ 0 := fun h0 ↦ hsI (by
        have : s = 0 := Subtype.ext h0
        rw [this]
        exact I.zero_mem)
      have hinv_eq' : (r : L)⁻¹ = (a : L) * (s : L)⁻¹ := hinv_eq
      have heq : s = a * r := by
        ext
        calc
          (s : L) = ((a : L) * (s : L)⁻¹ * (r : L)) * (s : L) := by
            rw [← hinv_eq', inv_mul_cancel₀ hr0, one_mul]
          _ = (a : L) * (r : L) * ((s : L)⁻¹ * (s : L)) := by ring
          _ = (a : L) * (r : L) := by rw [inv_mul_cancel₀ hs0, mul_one]
      exact hsI (heq ▸ I.mul_mem_left a hr)

/-- Bijection between `MaximalSpectrum (integralClosure v.valuationSubring L)` and the valuation
subrings of `L` extending `v.valuationSubring`, sending `I ↦ R_I` and `W ↦ m_W ∩ R`. -/
noncomputable def maximalSpectrumEquivValuationSubring (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] :
    MaximalSpectrum (integralClosure v.valuationSubring L) ≃
      { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring } where
  toFun I :=
    ⟨valuationSubringOfPrime v I.asIdeal (comap_eq_maximalIdeal_of_isMaximal v I.asIdeal),
      valuationSubringOfPrime_comap v I.asIdeal (comap_eq_maximalIdeal_of_isMaximal v I.asIdeal)⟩
  invFun W :=
    ⟨maximalIdealComap v W.1 W.2, isMaximal_maximalIdealComap v W.1 W.2⟩
  left_inv I := by
    ext1
    exact maximalIdealComap_valuationSubringOfPrime v I.asIdeal
      (comap_eq_maximalIdeal_of_isMaximal v I.asIdeal)
  right_inv W := by
    ext1
    exact valuationSubringOfPrime_maximalIdealComap v W.1 W.2

/-- Forward evaluation of `maximalSpectrumEquivValuationSubring`. -/
@[simp]
theorem maximalSpectrumEquivValuationSubring_apply (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (I : MaximalSpectrum (integralClosure v.valuationSubring L)) :
    (maximalSpectrumEquivValuationSubring v I).1 =
      valuationSubringOfPrime v I.asIdeal (comap_eq_maximalIdeal_of_isMaximal v I.asIdeal) :=
  rfl

/-- Inverse evaluation of `maximalSpectrumEquivValuationSubring`. -/
@[simp]
theorem maximalSpectrumEquivValuationSubring_symm_apply (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L]
    (W : { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring }) :
    ((maximalSpectrumEquivValuationSubring v).symm W).asIdeal =
      maximalIdealComap v W.1 W.2 :=
  rfl

/-- Subtype variant of `maximalSpectrumEquivValuationSubring`: bijection between maximal ideals
of `integralClosure v.valuationSubring L` and valuation subrings of `L` extending
`v.valuationSubring`. -/
noncomputable def maximalIdealEquivValuationSubring (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] :
    { I : Ideal (integralClosure v.valuationSubring L) // I.IsMaximal } ≃
      { W : ValuationSubring L // W.comap (algebraMap K L) = v.valuationSubring } :=
  (MaximalSpectrum.equivSubtype (integralClosure v.valuationSubring L)).symm.trans
    (maximalSpectrumEquivValuationSubring v)

end BijectionSection

end Papers.arxiv_2511_07177
