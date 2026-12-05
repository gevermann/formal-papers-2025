module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2501_09170.CongruenceSolutions
public import Papers.arxiv_2501_09170.Signatures

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Enumeration of `(3, 6)`-Fullerene Signatures by Vertex Count

This module formalizes Sections 5 and 7 of Linda Green, Yadunand Sreelesh, and Saanvi Arora,
"Enumeration formulas for (3, 6)-fullerenes" (`arXiv:2501.09170v3`), establishing exact formulas
in terms of prime factorizations for the number of `(3, 6)`-fullerene signatures with `V`
vertices (`σ(V)`), coinciding signatures (`δ(V)`), self-mirror signatures (`μ(V)`), and
coinciding self-mirror signatures (`ν(V)`).

## Main Definitions and Results

- `signaturesWithVertices`, `sigmaCount`: finite set of signatures with `V` vertices and its
  cardinality `σ(V)`, evaluated via `ArithmeticFunction.sigma 1` and its prime-factorization
  product (Equation `eqn-sigma`, Lemma 2 of Green & Li 2024).
- `coincidingSigCount`: count `δ(V)` of coinciding signatures with `V` vertices, expressed as a
  divisor-square sum over `omega` and evaluated over the prime factorization of `V / 4`
  (Theorem 5.1).
- `selfMirrorSigCount`: count `μ(V)` of self-mirror signatures with `V` vertices, evaluated over
  the prime factorization of `V / 4` (Proposition 7.3).
- `coincidingSelfMirrorSigCount`: count `ν(V)` of coinciding self-mirror signatures with `V`
  vertices, characterizing when `ν(4N) = 1` versus `ν(4N) = 0` (Proposition 7.2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2501_09170

open scoped ArithmeticFunction.sigma

/-! ### Factorization and Decidability Helpers -/

private lemma prime_pow_factorization_apply {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (k : ℕ) :
    (p ^ k).factorization r = if p = r then k else 0 := by
  split_ifs with hpr
  · subst hpr
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  · apply Nat.factorization_eq_zero_of_not_dvd; intro hdvd
    rcases hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hdvd) with h1 | h2
    · exact hr.ne_one h1
    · exact hpr h2.symm

private lemma factorization_eq_zero_of_not_prime (n : ℕ) {r : ℕ} (hr : ¬ r.Prime) :
    n.factorization r = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
  exact fun hmem ↦ hr (Nat.prime_of_mem_primeFactors hmem)

private lemma factorization_prod_prime_pow {α : Type*} (S : Finset α) (p : α → ℕ) (e : α → ℕ)
    (hp : ∀ x ∈ S, (p x).Prime) {r : ℕ} (hr : r.Prime) :
    (∏ x ∈ S, p x ^ e x).factorization r = ∑ x ∈ S, if p x = r then e x else 0 := by
  rw [Nat.factorization_prod (fun x hx ↦ pow_ne_zero _ (hp x hx).ne_zero), Finset.sum_apply']
  exact Finset.sum_congr rfl fun x hx ↦ prime_pow_factorization_apply (hp x hx) hr (e x)

instance instDecidableCoincidingSig : DecidablePred coincidingSig :=
  fun sig ↦ decidable_of_iff (rot1 sig = sig ∧ rot2 sig = sig) Iff.rfl

instance instDecidableSelfMirrorSig : DecidablePred selfMirrorSig :=
  fun sig ↦ decidable_of_iff (mirrorSig sig = sig) Iff.rfl

/-! ### Signatures with Fixed Vertex Count `σ(V)` -/

/-- The finite set of all trihex signatures `(s, b, f)` with `4(s + 1)(b + 1) = V`. -/
def signaturesWithVertices (V : ℕ) : Finset Signature :=
  (Finset.range V ×ˢ Finset.range V).biUnion fun sb ↦
    if _ : 4 * (sb.1 + 1) * (sb.2 + 1) = V then
      (Finset.range (sb.1 + 1)).attach.image fun f ↦
        ⟨sb.1, sb.2, f.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp f.2)⟩
    else ∅

/-- Membership in `signaturesWithVertices V` holds iff `verticesCount sig = V`. -/
theorem mem_signaturesWithVertices {V : ℕ} {sig : Signature} :
    sig ∈ signaturesWithVertices V ↔ verticesCount sig = V := by
  simp only [signaturesWithVertices, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨s, b⟩, ⟨_, _⟩, hmem⟩
    split_ifs at hmem with hv
    · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨f, _, rfl⟩ := hmem; exact hv
    · simp at hmem
  · intro hv
    have hv' : 4 * (sig.s + 1) * (sig.b + 1) = V := hv
    have hs : sig.s < V := by have := Nat.succ_pos sig.b; nlinarith
    have hb : sig.b < V := by have := Nat.succ_pos sig.s; nlinarith
    refine ⟨(sig.s, sig.b), ⟨hs, hb⟩, ?_⟩
    rw [dite_eq_left_iff.mpr (fun h ↦ absurd hv' h)]
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨sig.f, Finset.mem_range.mpr (Nat.lt_succ_of_le sig.hf), rfl⟩

/-- Number `σ(V)` of trihex signatures with `V` vertices. -/
def sigmaCount (V : ℕ) : ℕ :=
  (signaturesWithVertices V).card

/-- No signature has `0` vertices: `σ(0) = 0`. -/
theorem sigmaCount_zero : sigmaCount 0 = 0 := by
  rw [sigmaCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro sig hsig
  rw [mem_signaturesWithVertices] at hsig
  change 4 * (sig.s + 1) * (sig.b + 1) = 0 at hsig
  have : 1 ≤ 4 * (sig.s + 1) * (sig.b + 1) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _)
  omega

/-- If `4` does not divide `V`, there are no signatures with `V` vertices: `σ(V) = 0`. -/
theorem sigmaCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : sigmaCount V = 0 := by
  rw [sigmaCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro sig hsig
  rw [mem_signaturesWithVertices] at hsig
  change 4 * (sig.s + 1) * (sig.b + 1) = V at hsig
  exact h ⟨(sig.s + 1) * (sig.b + 1), by rw [← hsig]; ring⟩

private lemma verticesCount_eq_four_mul_iff {N : ℕ} {sig : Signature} :
    verticesCount sig = 4 * N ↔ (sig.s + 1) * (sig.b + 1) = N := by
  change 4 * (sig.s + 1) * (sig.b + 1) = 4 * N ↔ _
  constructor
  · intro h; have h' : 4 * ((sig.s + 1) * (sig.b + 1)) = 4 * N := by rw [← mul_assoc]; exact h
    omega
  · intro h; rw [mul_assoc, h]

private lemma fiber_s_card {N d : ℕ} (hN : 1 ≤ N) (hd : d ∈ N.divisors) :
    ((signaturesWithVertices (4 * N)).filter fun sig ↦ sig.s + 1 = d).card = d := by
  have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hq1 : 1 ≤ N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
  refine (Finset.card_bij (t := Finset.range d) (fun sig _ ↦ sig.f)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ hsig₂ hf ↦ ?_) (fun f hf ↦ ?_)).trans
    (Finset.card_range d)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    have hlt : sig.f < sig.s + 1 := Nat.lt_succ_of_le sig.hf
    rw [hsig.2] at hlt; exact Finset.mem_range.mpr hlt
  · simp only [Finset.mem_filter, mem_signaturesWithVertices,
      verticesCount_eq_four_mul_iff] at hsig₁ hsig₂
    have hs_eq : sig₁.s = sig₂.s := by omega
    have hb_eq : sig₁.b = sig₂.b := by
      have hmul_eq : d * (sig₁.b + 1) = d * (sig₂.b + 1) := by
        calc d * (sig₁.b + 1) = (sig₁.s + 1) * (sig₁.b + 1) := by rw [hsig₁.2]
          _ = N := hsig₁.1
          _ = (sig₂.s + 1) * (sig₂.b + 1) := hsig₂.1.symm
          _ = d * (sig₂.b + 1) := by rw [hsig₂.2]
      have := Nat.eq_of_mul_eq_mul_left hd1 hmul_eq; omega
    exact Signature.ext hs_eq hb_eq hf
  · rw [Finset.mem_range] at hf
    refine ⟨⟨d - 1, N / d - 1, f, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices, verticesCount_eq_four_mul_iff]
    refine ⟨?_, by omega⟩
    rw [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hq1, Nat.mul_div_cancel' hdvd]

/-- For `N ≥ 1`, the number of signatures with `4N` vertices equals the sum-of-divisors
function `σ₁(N)` (Lemma 2 of Green & Li 2024). -/
theorem sigmaCount_four_mul {N : ℕ} (hN : 1 ≤ N) :
    sigmaCount (4 * N) = (σ 1) N := by
  rw [sigmaCount, ArithmeticFunction.sigma_one_apply]
  have hmaps : ∀ sig ∈ signaturesWithVertices (4 * N), sig.s + 1 ∈ N.divisors := by
    intro sig hsig
    rw [mem_signaturesWithVertices, verticesCount_eq_four_mul_iff] at hsig
    exact Nat.mem_divisors.mpr ⟨⟨sig.b + 1, hsig.symm⟩, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun d hd ↦ fiber_s_card hN hd

private lemma sum_range_pow_eq_div {p e : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range (e + 1), p ^ k = (p ^ (e + 1) - 1) / (p - 1) := by
  induction e with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    exact (Nat.div_self (by omega)).symm
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow2 : p ^ (e + 1) ≤ p ^ (e + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (p ^ (e + 1) - 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1 + 1) - 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]; omega
    rw [← Nat.add_mul_div_right _ _ (by omega : 0 < p - 1), hmul]

/-- Prime-factorization formula for `σ(4N)` (Lemma 2 of Green & Li 2024). -/
theorem sigmaCount_prime_factorization {N : ℕ} (hN : 1 ≤ N) :
    sigmaCount (4 * N) =
      ∏ p ∈ N.primeFactors, (p ^ (N.factorization p + 1) - 1) / (p - 1) := by
  rw [sigmaCount_four_mul hN,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simpa only [mul_one] using sum_range_pow_eq_div (Nat.prime_of_mem_primeFactors hp).two_le

/-! ### Coinciding Signature Count `δ(V)` (Theorem 5.1) -/

/-- Number `δ(V)` of coinciding signatures with `V` vertices. -/
def coincidingSigCount (V : ℕ) : ℕ :=
  ((signaturesWithVertices V).filter coincidingSig).card

private lemma fiber_coinciding_card {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ∈ N.divisors.filter fun m ↦ m ^ 2 ∣ N) :
    (((signaturesWithVertices (4 * N)).filter coincidingSig).filter
      fun sig ↦ sig.b + 1 = m).card = omega (N / m ^ 2) := by
  obtain ⟨hm_div, hm2_dvd⟩ := Finset.mem_filter.mp hm
  have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm_div
  have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
  set t := N / m ^ 2; have ht_mul : t * m ^ 2 = N := Nat.div_mul_cancel hm2_dvd
  have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (by omega) hm2_dvd) hm2_pos
  rw [omega_eq_card_range t ht1]
  refine Finset.card_bij (i := fun sig _ ↦ sig.f / m)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ hsig₂ hdiv ↦ ?_) (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    obtain ⟨⟨hv, hcoinc⟩, hb_eq⟩ := hsig
    obtain ⟨t', m', g, ht', hm', hgt', hquad, hs', hb', hf'⟩ := (coincidingSig_iff sig).mp hcoinc
    have hm'_eq : m' = m := by omega
    have ht'_eq : t' = t := by
      rw [verticesCount_eq_four_mul_iff] at hv
      have hs1 : sig.s + 1 = t' * m := by
        rw [hs', hm'_eq]; exact Nat.sub_add_cancel (Nat.mul_pos ht' hm1)
      have hmul : t' * m ^ 2 = t * m ^ 2 := by
        calc t' * m ^ 2 = (t' * m) * m := by ring
          _ = (sig.s + 1) * (sig.b + 1) := by rw [hs1, hb_eq]
          _ = N := hv
          _ = t * m ^ 2 := ht_mul.symm
      exact Nat.eq_of_mul_eq_mul_right hm2_pos hmul
    rw [show sig.f / m = g by rw [hf', hm'_eq, Nat.mul_div_cancel g (by omega)]]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht'_eq ▸ hgt'), ht'_eq ▸ hquad⟩
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig₁ hsig₂
    obtain ⟨⟨hv₁, hcoinc₁⟩, hb₁⟩ := hsig₁; obtain ⟨⟨hv₂, hcoinc₂⟩, hb₂⟩ := hsig₂
    obtain ⟨_, m₁, g₁, _, hm₁, _, _, _, hb'₁, hf₁⟩ := (coincidingSig_iff sig₁).mp hcoinc₁
    obtain ⟨_, m₂, g₂, _, hm₂, _, _, _, hb'₂, hf₂⟩ := (coincidingSig_iff sig₂).mp hcoinc₂
    have hm₁_eq : m₁ = m := by omega
    have hm₂_eq : m₂ = m := by omega
    have hf_eq : sig₁.f = sig₂.f := by
      have hg1 : sig₁.f / m = g₁ := by rw [hf₁, hm₁_eq, Nat.mul_div_cancel g₁ (by omega)]
      have hg2 : sig₂.f / m = g₂ := by rw [hf₂, hm₂_eq, Nat.mul_div_cancel g₂ (by omega)]
      rw [hf₁, hf₂, hm₁_eq, hm₂_eq, ← hg1, ← hg2, hdiv]
    have hb_eq : sig₁.b = sig₂.b := by omega
    have hs_eq : sig₁.s = sig₂.s := by
      rw [verticesCount_eq_four_mul_iff] at hv₁ hv₂
      have hmul_eq : (sig₁.s + 1) * m = (sig₂.s + 1) * m := by
        calc (sig₁.s + 1) * m = (sig₁.s + 1) * (sig₁.b + 1) := by rw [hb₁]
          _ = N := hv₁
          _ = (sig₂.s + 1) * (sig₂.b + 1) := hv₂.symm
          _ = (sig₂.s + 1) * m := by rw [hb₂]
      have := Nat.eq_of_mul_eq_mul_right hm1 hmul_eq; omega
    exact Signature.ext hs_eq hb_eq hf_eq
  · simp only [Finset.mem_filter, Finset.mem_range] at hg; obtain ⟨hgt, hquad⟩ := hg
    have hle : g * m ≤ t * m - 1 := by
      have h1 : (g + 1) * m ≤ t * m := Nat.mul_le_mul_right m hgt
      have h2 : g * m + m = (g + 1) * m := by ring
      omega
    refine ⟨⟨t * m - 1, m - 1, g * m, hle⟩, ?_, Nat.mul_div_cancel g (by omega)⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices, verticesCount_eq_four_mul_iff]
    refine ⟨⟨?_, (coincidingSig_iff _).mpr ⟨t, m, g, ht1, hm1, hgt, hquad, rfl, rfl, rfl⟩⟩,
      by omega⟩
    rw [Nat.sub_add_cancel (Nat.mul_pos ht1 hm1), Nat.sub_add_cancel hm1]
    calc (t * m) * m = t * m ^ 2 := by ring
      _ = N := ht_mul

/-- Decomposition of `δ(4N)` as a sum of `omega (N / m ^ 2)` over square divisors `m ^ 2 ∣ N`. -/
theorem coincidingSigCount_four_mul_eq_sum {N : ℕ} (hN : 1 ≤ N) :
    coincidingSigCount (4 * N) =
      ∑ m ∈ N.divisors.filter (fun m ↦ m ^ 2 ∣ N), omega (N / m ^ 2) := by
  rw [coincidingSigCount]
  have hmaps : ∀ sig ∈ (signaturesWithVertices (4 * N)).filter coincidingSig,
      sig.b + 1 ∈ N.divisors.filter fun m ↦ m ^ 2 ∣ N := by
    intro sig hsig
    simp only [Finset.mem_filter, mem_signaturesWithVertices, verticesCount_eq_four_mul_iff] at hsig
    obtain ⟨t, m, g, ht1, hm1, _, _, hs, hb, _⟩ := (coincidingSig_iff sig).mp hsig.2
    have hm_eq : sig.b + 1 = m := by omega
    have hs_eq : sig.s + 1 = t * m := by have := Nat.mul_pos ht1 hm1; omega
    have hm2_dvd : m ^ 2 ∣ N := ⟨t, by
      calc N = (sig.s + 1) * (sig.b + 1) := hsig.1.symm
        _ = (t * m) * m := by rw [hs_eq, hm_eq]
        _ = m ^ 2 * t := by ring⟩
    rw [hm_eq]
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans ⟨m, sq m⟩ hm2_dvd, by omega⟩, hm2_dvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun m hm ↦ fiber_coinciding_card hN hm

/-- If `N ≥ 1` has a prime factor `q ≡ 2 (mod 3)` appearing to an odd power, then `δ(4N) = 0`. -/
theorem coincidingSigCount_eq_zero_of_odd_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q)) :
    coincidingSigCount (4 * N) = 0 := by
  rw [coincidingSigCount_four_mul_eq_sum hN, Finset.sum_eq_zero]
  obtain ⟨q, hq_mem, hq_mod, hq_odd⟩ := h
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  intro m hm; obtain ⟨hm_div, hm2_dvd⟩ := Finset.mem_filter.mp hm
  have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hm_div))
  set t := N / m ^ 2; have ht_mul : t * m ^ 2 = N := Nat.div_mul_cancel hm2_dvd
  have ht_ne : t ≠ 0 := by intro ht0; rw [ht0, zero_mul] at ht_mul; omega
  have hfac : N.factorization q = t.factorization q + 2 * m.factorization q := by
    rw [← ht_mul, Nat.factorization_mul ht_ne hm2_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have ht_fac_pos : 1 ≤ t.factorization q := by rcases hq_odd with ⟨k, hk⟩; omega
  have hq_t : q ∈ t.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, Nat.dvd_of_factorization_pos (by omega), ht_ne⟩
  exact omega_eq_zero_of_prime_mod_three_eq_two (Nat.pos_of_ne_zero ht_ne) ⟨q, hq_t, hq_mod⟩

private lemma prime_mod_three_cases {p : ℕ} (hp : p.Prime) : p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  · right
    have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · omega
      · exact hp3 h3.symm
    omega

private lemma sum_parity_weight_eq (k : ℕ) :
    ∑ c ∈ Finset.range (k / 2 + 1), (if 2 * c < k then 2 else 1) = k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']; simp only [mul_zero, Nat.zero_lt_succ, ↓reduceIte]
      have hshift : ∑ c ∈ Finset.range (k / 2 + 1), (if 2 * (c + 1) < k + 2 then 2 else 1) =
          ∑ c ∈ Finset.range (k / 2 + 1), (if 2 * c < k then 2 else 1) :=
        Finset.sum_congr rfl fun c _ ↦ by by_cases hc : 2 * c < k <;> simp [hc] <;> omega
      rw [hshift, ih k (by omega)]

/-- If `N ≥ 1` has even exponent at every prime factor `q ≡ 2 (mod 3)`, then
`δ(4N) = ∏_{p ∣ N, p ≡ 1 (mod 3)} (v_p(N) + 1)`. -/
theorem coincidingSigCount_eq_prod {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q)) :
    coincidingSigCount (4 * N) =
      ∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1) := by
  classical
  rw [coincidingSigCount_four_mul_eq_sum hN]
  set P₁ := N.primeFactors.filter fun p ↦ p % 3 = 1
  set P₂ := N.primeFactors.filter fun q ↦ q % 3 = 2
  set M := N.divisors.filter fun m ↦ m ^ 2 ∣ N
  set w : ℕ → ℕ → ℕ := fun k c ↦ if 2 * c < k then 2 else 1
  set box := P₁.pi fun p ↦ Finset.range (N.factorization p / 2 + 1)
  have hprod_eq : ∏ p ∈ P₁, (N.factorization p + 1) =
      ∑ g ∈ box, ∏ x ∈ P₁.attach, w (N.factorization x.1) (g x.1 x.2) := by
    rw [Finset.prod_congr rfl (fun p _ ↦ (sum_parity_weight_eq (N.factorization p)).symm),
      Finset.prod_sum]
  rw [hprod_eq]
  let lift : ∀ g ∈ box, ℕ := fun g _ ↦
    (∏ x ∈ P₁.attach, x.1 ^ g x.1 x.2) *
      (∏ q ∈ P₂, q ^ (N.factorization q / 2)) * 3 ^ (N.factorization 3 / 2)
  have hlift_fac : ∀ (g : ∀ p ∈ P₁, ℕ) (hg : g ∈ box) (r : ℕ), r.Prime →
      (lift g hg).factorization r =
        if hr : r ∈ P₁ then g r hr
        else if r ∈ P₂ ∨ r = 3 then N.factorization r / 2 else 0 := by
    intro g hg r hr; dsimp [lift]
    have hpos1 : (∏ x ∈ P₁.attach, x.1 ^ g x.1 x.2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp x.2).1).ne_zero
    have hpos2 : (∏ q ∈ P₂, q ^ (N.factorization q / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    rw [Nat.factorization_mul (mul_ne_zero hpos1 hpos2) (pow_ne_zero _ (by norm_num)),
      Nat.factorization_mul hpos1 hpos2, Finsupp.add_apply, Finsupp.add_apply,
      factorization_prod_prime_pow P₁.attach Subtype.val (fun x ↦ g x.1 x.2)
        (fun x _ ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp x.2).1) hr,
      factorization_prod_prime_pow P₂ (fun q ↦ q) (fun q ↦ N.factorization q / 2)
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hr,
      prime_pow_factorization_apply Nat.prime_three hr _]
    have hsum1 : ∑ x ∈ P₁.attach, (if x.1 = r then g x.1 x.2 else 0) =
        if hr1 : r ∈ P₁ then g r hr1 else 0 := by
      split_ifs with hr1
      · rw [Finset.sum_eq_single ⟨r, hr1⟩]
        · simp
        · intro x _ hxr; have hne : x.1 ≠ r := fun heq ↦ hxr (Subtype.ext heq); simp [hne]
        · intro hnr; exact absurd (Finset.mem_attach P₁ ⟨r, hr1⟩) hnr
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : x.1 ≠ r := fun heq ↦ hr1 (heq ▸ x.2); simp [hne]
    have hsum2 : ∑ q ∈ P₂, (if q = r then N.factorization q / 2 else 0) =
        if r ∈ P₂ then N.factorization r / 2 else 0 := by
      split_ifs with hr2
      · rw [Finset.sum_eq_single r]
        · simp
        · intro q _ hqr; simp [hqr]
        · intro hnr; exact absurd hr2 hnr
      · exact Finset.sum_eq_zero fun q hq ↦ by
          have hqr : q ≠ r := fun hqeq ↦ hr2 (hqeq ▸ hq); simp [hqr]
    rw [hsum1, hsum2]
    by_cases hr1 : r ∈ P₁
    · have hr2 : r ∉ P₂ := fun h2 ↦ by
        have := (Finset.mem_filter.mp hr1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hr3 : 3 ≠ r := fun h3 ↦ by subst h3; have := (Finset.mem_filter.mp hr1).2; omega
      simp [hr1, hr2, hr3]
    · by_cases hr2 : r ∈ P₂
      · have hr3 : 3 ≠ r := fun h3 ↦ by subst h3; have := (Finset.mem_filter.mp hr2).2; omega
        simp [hr1, hr2, hr3]
      · by_cases hr3 : r = 3
        · subst hr3; simp [hr1, hr2]
        · simp [hr1, hr2, hr3, Ne.symm hr3]
  have hlift_mem : ∀ (g : ∀ p ∈ P₁, ℕ) (hg : g ∈ box), lift g hg ∈ M := by
    intro g hg
    have hm_ne : lift g hg ≠ 0 := by
      dsimp [lift]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ (by norm_num))
      · exact Finset.prod_ne_zero_iff.mpr fun x _ ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp x.2).1).ne_zero
      · exact Finset.prod_ne_zero_iff.mpr fun q hq ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    have hm2_dvd : (lift g hg) ^ 2 ∣ N := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm_ne) (by omega)]; intro r
      by_cases hr : r.Prime
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hlift_fac g hg r hr]
        split_ifs with hr1 hr23
        · have := Finset.mem_range.mp (Finset.mem_pi.mp hg r hr1); omega
        · omega
        · omega
      · rw [factorization_eq_zero_of_not_prime _ hr, factorization_eq_zero_of_not_prime _ hr]
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans ⟨lift g hg, sq _⟩ hm2_dvd, by omega⟩, hm2_dvd⟩
  have hlift_omega : ∀ (g : ∀ p ∈ P₁, ℕ) (hg : g ∈ box),
      omega (N / (lift g hg) ^ 2) = ∏ x ∈ P₁.attach, w (N.factorization x.1) (g x.1 x.2) := by
    intro g hg
    obtain ⟨hm_div, hm2_dvd⟩ := Finset.mem_filter.mp (hlift_mem g hg)
    have hm2_ne : (lift g hg) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.ne_of_gt (Nat.pos_of_mem_divisors hm_div))
    set t := N / (lift g hg) ^ 2
    have ht_mul : t * (lift g hg) ^ 2 = N := Nat.div_mul_cancel hm2_dvd
    have ht_ne : t ≠ 0 := by intro ht0; rw [ht0, zero_mul] at ht_mul; omega
    have ht_fac : ∀ r : ℕ, r.Prime →
        t.factorization r = N.factorization r - 2 * (lift g hg).factorization r := by
      intro r _
      have hadd : N.factorization r = t.factorization r + 2 * (lift g hg).factorization r := by
        rw [← ht_mul, Nat.factorization_mul ht_ne hm2_ne, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    have hno2 : ∀ q ∈ t.primeFactors, q % 3 ≠ 2 := by
      intro q hq_mem hq_mod
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_pos : 1 ≤ t.factorization q :=
        hq.factorization_pos_of_dvd ht_ne (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_N : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq_mem) (Nat.div_dvd_of_dvd hm2_dvd), by omega⟩
      have hq_P2 : q ∈ P₂ := Finset.mem_filter.mpr ⟨hq_N, hq_mod⟩
      have hq_not_P1 : q ∉ P₁ := fun hq1 ↦ by have := (Finset.mem_filter.mp hq1).2; omega
      rw [ht_fac q hq, hlift_fac g hg q hq] at hq_pos; split_ifs at hq_pos with hcond
      · obtain ⟨c, hc⟩ := h q hq_N hq_mod; omega
      · exact absurd (Or.inl hq_P2) hcond
    have hno9 : ∀ k > 1, ¬ (3 ^ k ∣ t) := by
      intro k hk hdvd
      have hle : k ≤ t.factorization 3 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three ht_ne).mp hdvd
      have h3_not_P1 : (3 : ℕ) ∉ P₁ := by simp [P₁]
      rw [ht_fac 3 Nat.prime_three, hlift_fac g hg 3 Nat.prime_three] at hle
      split_ifs at hle with hcond
      · omega
      · exact absurd (Or.inr rfl) hcond
    rw [omega_eq_two_pow (Nat.pos_of_ne_zero ht_ne) hno2 hno9]
    have herase_eq : t.primeFactors.erase 3 =
        (P₁.attach.filter fun x ↦ 2 * g x.1 x.2 < N.factorization x.1).image Subtype.val := by
      ext p; simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq, Finset.mem_image,
        Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]; constructor
      · rintro ⟨hp3, hp, hp_dvd, _⟩
        have hpos : 1 ≤ t.factorization p := hp.factorization_pos_of_dvd ht_ne hp_dvd
        rw [ht_fac p hp, hlift_fac g hg p hp] at hpos
        rcases prime_mod_three_cases hp with rfl | hp1 | hp2
        · exact absurd rfl hp3
        · have hp_N : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp, dvd_trans hp_dvd (Nat.div_dvd_of_dvd hm2_dvd), by omega⟩
          have hp_P1 : p ∈ P₁ := Finset.mem_filter.mpr ⟨hp_N, hp1⟩
          split_ifs at hpos; exact ⟨p, hp_P1, by omega, rfl⟩
        · exact absurd hp2 (hno2 p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, ht_ne⟩))
      · rintro ⟨p', hp_P1, hlt, rfl⟩
        obtain ⟨hp_N, _⟩ := Finset.mem_filter.mp hp_P1
        have hp : p'.Prime := Nat.prime_of_mem_primeFactors hp_N
        have hpos : 1 ≤ t.factorization p' := by
          rw [ht_fac p' hp, hlift_fac g hg p' hp]; split_ifs; omega
        exact ⟨by omega, hp, Nat.dvd_of_factorization_pos (by omega), ht_ne⟩
    rw [herase_eq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hprod_w : ∀ S : Finset { p // p ∈ P₁ },
        ∏ x ∈ S, w (N.factorization x.1) (g x.1 x.2) =
          2 ^ (S.filter fun x ↦ 2 * g x.1 x.2 < N.factorization x.1).card := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.filter_insert]; dsimp [w]; split_ifs with hcond
        · rw [Finset.card_insert_of_notMem (by simp [ha]), pow_succ', ih]
        · rw [ih, one_mul]
    exact (hprod_w P₁.attach).symm
  have huniq_fac : ∀ m : ℕ, m ≠ 0 → m ^ 2 ∣ N → omega (N / m ^ 2) ≠ 0 →
      ∀ r : ℕ, r.Prime → m.factorization r =
        if r ∈ P₁ then m.factorization r
        else if r ∈ P₂ ∨ r = 3 then N.factorization r / 2 else 0 := by
    intro m hm_ne hm2_dvd hne r hr
    set t := N / m ^ 2; have ht_mul : t * m ^ 2 = N := Nat.div_mul_cancel hm2_dvd
    have ht_ne : t ≠ 0 := by intro ht0; rw [ht0, zero_mul] at ht_mul; omega
    have ht_fac : N.factorization r = t.factorization r + 2 * m.factorization r := by
      rw [← ht_mul, Nat.factorization_mul ht_ne (pow_ne_zero 2 hm_ne), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hr1 hr23
    · rfl
    · rcases hr23 with hr2 | rfl
      · obtain ⟨hr_N, hr_mod⟩ := Finset.mem_filter.mp hr2
        have ht_r0 : t.factorization r = 0 := by
          by_contra hpos
          exact hne (omega_eq_zero_of_prime_mod_three_eq_two (Nat.pos_of_ne_zero ht_ne)
            ⟨r, Nat.mem_primeFactors.mpr ⟨hr, Nat.dvd_of_factorization_pos hpos, ht_ne⟩, hr_mod⟩)
        obtain ⟨c, hc⟩ := h r hr_N hr_mod; omega
      · have ht_3le : t.factorization 3 ≤ 1 := by
          by_contra hgt
          exact hne (omega_eq_zero_of_nine_dvd (Nat.pos_of_ne_zero ht_ne)
            ⟨t.factorization 3, by omega, Nat.ordProj_dvd t 3⟩)
        omega
    · have hr_not_N : r ∉ N.primeFactors := fun hr_N ↦ by
        rcases prime_mod_three_cases hr with rfl | hr1' | hr2'
        · exact hr23 (Or.inr rfl)
        · exact hr1 (Finset.mem_filter.mpr ⟨hr_N, hr1'⟩)
        · exact hr23 (Or.inl (Finset.mem_filter.mpr ⟨hr_N, hr2'⟩))
      have hN_r0 : N.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hr_not_N (Nat.mem_primeFactors.mpr ⟨hr, hdvd, by omega⟩)
      omega
  refine Finset.sum_bij_ne_zero
    (fun m _ _ ↦ fun p _ ↦ m.factorization p)
    (fun m hm _ ↦ ?_) (fun m₁ hm₁ hne₁ m₂ hm₂ hne₂ heq ↦ ?_)
    (fun g hg _ ↦ ?_) (fun m hm hne ↦ ?_)
  · simp only [Finset.mem_filter, M] at hm
    have hm_ne : m ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hm.1)
    have hle_fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm_ne) (by omega)).mpr hm.2
    refine Finset.mem_pi.mpr fun p _ ↦ Finset.mem_range.mpr ?_
    have hp_le := hle_fac p; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_le
    omega
  · simp only [Finset.mem_filter, M] at hm₁ hm₂
    have hm₁_ne : m₁ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hm₁.1)
    have hm₂_ne : m₂ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hm₂.1)
    apply Nat.factorization_inj hm₁_ne hm₂_ne; ext r
    by_cases hr : r.Prime
    · rw [huniq_fac m₁ hm₁_ne hm₁.2 hne₁ r hr, huniq_fac m₂ hm₂_ne hm₂.2 hne₂ r hr]
      split_ifs with hr1
      · exact congr_fun (congr_fun heq r) hr1
      · rfl
      · rfl
    · rw [factorization_eq_zero_of_not_prime _ hr, factorization_eq_zero_of_not_prime _ hr]
  · refine ⟨lift g hg, hlift_mem g hg, ?_, ?_⟩
    · rw [hlift_omega g hg]
      refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
      dsimp [w]; split_ifs <;> norm_num
    · funext p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [hlift_fac g hg p hp_prime]; split_ifs; rfl
  · simp only [Finset.mem_filter, M] at hm
    have hm_ne : m ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hm.1)
    have hle_fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hm_ne) (by omega)).mpr hm.2
    have hg_mem : (fun p (_ : p ∈ P₁) ↦ m.factorization p) ∈ box := by
      refine Finset.mem_pi.mpr fun p _ ↦ Finset.mem_range.mpr ?_
      have hp_le := hle_fac p; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_le
      omega
    have hm_eq_lift : m = lift (fun p _ ↦ m.factorization p) hg_mem := by
      have hlift_ne : lift (fun p _ ↦ m.factorization p) hg_mem ≠ 0 :=
        Nat.ne_of_gt (Nat.pos_of_mem_divisors
          (Finset.mem_filter.mp (hlift_mem (fun p _ ↦ m.factorization p) hg_mem)).1)
      apply Nat.factorization_inj hm_ne hlift_ne; ext r
      by_cases hr : r.Prime
      · rw [hlift_fac _ hg_mem r hr]; exact huniq_fac m hm_ne hm.2 hne r hr
      · rw [factorization_eq_zero_of_not_prime _ hr, factorization_eq_zero_of_not_prime _ hr]
    conv_lhs => rw [hm_eq_lift]; exact hlift_omega _ hg_mem

/-! ### Self-Mirror Signature Count `μ(V)` (Proposition 7.3) -/

/-- Number `μ(V)` of self-mirror signatures with `V` vertices. -/
def selfMirrorSigCount (V : ℕ) : ℕ :=
  ((signaturesWithVertices V).filter selfMirrorSig).card

private lemma selfMirrorSig_iff_dvd (sig : Signature) :
    selfMirrorSig sig ↔ sig.s + 1 ∣ 2 * sig.f + sig.b + 1 := by
  change mirrorSig sig = sig ↔ _
  have hf_lt : (sig.f : ℤ) < (sig.s + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le sig.hf
  constructor
  · intro hm
    have hf_eq : ((mirrorSig sig).f : ℤ) = (sig.f : ℤ) := by exact_mod_cast congrArg Signature.f hm
    rw [mirrorSig_f_intCast] at hf_eq
    have hmod_eq : ((sig.s : ℤ) - sig.b - sig.f) % ((sig.s + 1 : ℕ) : ℤ) =
        (sig.f : ℤ) % ((sig.s + 1 : ℕ) : ℤ) :=
      hf_eq.trans (Int.emod_eq_of_lt (by omega) hf_lt).symm
    have hdvdZ : ((sig.s + 1 : ℕ) : ℤ) ∣ ((sig.s : ℤ) - sig.b - sig.f) - (sig.f : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
    have hneg : ((sig.s + 1 : ℕ) : ℤ) ∣ ((2 * sig.f + sig.b + 1 : ℕ) : ℤ) := by
      obtain ⟨q, hq⟩ := hdvdZ; refine ⟨1 - q, ?_⟩; push_cast at hq ⊢; linarith
    exact Int.natCast_dvd_natCast.mp hneg
  · intro hdvd
    refine Signature.ext rfl rfl ?_
    rw [← Int.natCast_inj, mirrorSig_f_intCast]
    conv_rhs => rw [← Int.emod_eq_of_lt (by omega) hf_lt]
    rw [← Int.natCast_dvd_natCast] at hdvd; obtain ⟨q, hq⟩ := hdvd
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨1 - q, ?_⟩)
    have hq' : 2 * (sig.f : ℤ) + (sig.b : ℤ) + 1 = ((sig.s : ℤ) + 1) * q := by exact_mod_cast hq
    have hs1Z : ((sig.s + 1 : ℕ) : ℤ) = (sig.s : ℤ) + 1 := by push_cast; rfl
    rw [hs1Z]; linarith

private def mirrorFiberCount (A B : ℕ) : ℕ :=
  if Odd A then 1 else if Even B then 2 else 0

private lemma card_filter_dvd_two_mul_add {A B : ℕ} (hA : 1 ≤ A) :
    ((Finset.range A).filter fun f ↦ A ∣ 2 * f + B).card = mirrorFiberCount A B := by
  dsimp [mirrorFiberCount]; split_ifs with hA_odd hB_even
  · have hcop : Nat.Coprime 2 A := Nat.coprime_two_left.mpr hA_odd
    have : NeZero A := ⟨by omega⟩
    have hu : IsUnit (2 : ZMod A) := (ZMod.isUnit_iff_coprime 2 A).mpr hcop
    let inv2 : ZMod A := ((hu.unit⁻¹ : (ZMod A)ˣ) : ZMod A)
    have hmul2 : (2 : ZMod A) * inv2 = 1 := hu.mul_val_inv
    let x₀ : ZMod A := -(B : ZMod A) * inv2
    have hx₀ : (2 : ZMod A) * x₀ + (B : ZMod A) = 0 := by
      calc (2 : ZMod A) * x₀ + (B : ZMod A)
          = -(B : ZMod A) * ((2 : ZMod A) * inv2) + (B : ZMod A) := by dsimp [x₀]; ring
        _ = 0 := by rw [hmul2]; ring
    have hset : (Finset.range A).filter (fun f ↦ A ∣ 2 * f + B) = {x₀.val} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; constructor
      · rintro ⟨hfA, hdvd⟩
        have hcast : (2 : ZMod A) * (f : ZMod A) + (B : ZMod A) = 0 := by
          simpa using (ZMod.natCast_eq_zero_iff _ A).mpr hdvd
        have hdiff : (2 : ZMod A) * ((f : ZMod A) - x₀) = 0 := by
          calc (2 : ZMod A) * ((f : ZMod A) - x₀)
              = ((2 : ZMod A) * (f : ZMod A) + (B : ZMod A)) -
                  ((2 : ZMod A) * x₀ + (B : ZMod A)) := by ring
            _ = 0 := by rw [hcast, hx₀, sub_self]
        rw [← ZMod.val_natCast_of_lt hfA, sub_eq_zero.mp ((hu.mul_right_eq_zero).mp hdiff)]
      · rintro rfl
        refine ⟨ZMod.val_lt x₀, (ZMod.natCast_eq_zero_iff _ A).mp ?_⟩
        simpa [ZMod.natCast_zmod_val] using hx₀
    rw [hset, Finset.card_singleton]
  · obtain ⟨a, ha⟩ : Even A := Nat.not_odd_iff_even.mp hA_odd
    obtain ⟨b', hb'⟩ := hB_even; have ha1 : 1 ≤ a := by omega
    set r := (a - b' % a) % a; have hr_lt : r < a := Nat.mod_lt _ (by omega)
    have hr_dvd : a ∣ r + b' := by
      have hmod : (r + b') % a = 0 := by
        have h1 : b' % a < a := Nat.mod_lt _ (by omega)
        have h2 : (a - b' % a) + b' % a = a := Nat.sub_add_cancel (by omega)
        calc (r + b') % a = (r % a + b' % a) % a := Nat.add_mod r b' a
          _ = ((a - b' % a) % a + b' % a) % a := by rw [Nat.mod_mod]
          _ = ((a - b' % a) + b' % a) % a := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = a % a := by rw [h2]
          _ = 0 := Nat.mod_self a
      exact Nat.dvd_of_mod_eq_zero hmod
    have hset : (Finset.range A).filter (fun f ↦ A ∣ 2 * f + B) = {r, r + a} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have ha_eq : A = 2 * a := by omega
      have hb_eq : B = 2 * b' := by omega
      constructor
      · rintro ⟨hfA, hdvd⟩
        rw [ha_eq] at hfA; rw [ha_eq, hb_eq] at hdvd
        have hdvd_a : a ∣ f + b' := by obtain ⟨q, hq⟩ := hdvd; exact ⟨q, by linarith⟩
        have hdvd_diff : (a : ℤ) ∣ (f : ℤ) - (r : ℤ) := by
          obtain ⟨q₁, hq₁⟩ := hdvd_a; obtain ⟨q₂, hq₂⟩ := hr_dvd
          refine ⟨(q₁ : ℤ) - (q₂ : ℤ), ?_⟩
          have hq₁Z : (f : ℤ) + (b' : ℤ) = (a : ℤ) * (q₁ : ℤ) := by exact_mod_cast hq₁
          have hq₂Z : (r : ℤ) + (b' : ℤ) = (a : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq₂
          linarith
        obtain ⟨k, hk⟩ := hdvd_diff
        by_cases hk0 : k = 0
        · left; subst hk0; omega
        · by_cases hk1 : k = 1
          · right; subst hk1; omega
          · exfalso; rcases (by omega : k ≤ -1 ∨ 2 ≤ k) with hle | hge
            · have : (a : ℤ) * k ≤ (a : ℤ) * (-1) := mul_le_mul_of_nonneg_left hle (by positivity)
              omega
            · have : (a : ℤ) * 2 ≤ (a : ℤ) * k := mul_le_mul_of_nonneg_left hge (by positivity)
              omega
      · rintro (rfl | rfl)
        · refine ⟨by omega, ?_⟩; rw [ha_eq, hb_eq]; obtain ⟨q, hq⟩ := hr_dvd; exact ⟨q, by linarith⟩
        · refine ⟨by omega, ?_⟩; rw [ha_eq, hb_eq]
          obtain ⟨q, hq⟩ := hr_dvd; exact ⟨q + 1, by linarith⟩
    rw [hset, Finset.card_pair (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro f _ hdvd
    obtain ⟨a, ha⟩ : Even A := Nat.not_odd_iff_even.mp hA_odd
    obtain ⟨b', hb'⟩ : Odd B := Nat.not_even_iff_odd.mp hB_even
    obtain ⟨q, hq⟩ := hdvd
    have h2aq : (a + a) * q = 2 * (a * q) := by ring
    rw [ha, h2aq] at hq; omega

private lemma selfMirrorSigCount_four_mul_eq_sum {N : ℕ} (hN : 1 ≤ N) :
    selfMirrorSigCount (4 * N) = ∑ A ∈ N.divisors, mirrorFiberCount A (N / A) := by
  rw [selfMirrorSigCount]
  have hmaps : ∀ sig ∈ (signaturesWithVertices (4 * N)).filter selfMirrorSig,
      sig.s + 1 ∈ N.divisors := by
    intro sig hsig
    simp only [Finset.mem_filter, mem_signaturesWithVertices, verticesCount_eq_four_mul_iff] at hsig
    exact Nat.mem_divisors.mpr ⟨⟨sig.b + 1, hsig.1.symm⟩, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA_dvd : A ∣ N := Nat.dvd_of_mem_divisors hA
  have hA1 : 1 ≤ A := Nat.pos_of_mem_divisors hA
  have hB1 : 1 ≤ N / A := Nat.div_pos (Nat.le_of_dvd (by omega) hA_dvd) hA1
  rw [← card_filter_dvd_two_mul_add hA1]
  refine Finset.card_bij (i := fun sig _ ↦ sig.f)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ hsig₂ hf ↦ ?_) (fun f hf ↦ ?_)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices,
      verticesCount_eq_four_mul_iff, selfMirrorSig_iff_dvd] at hsig
    obtain ⟨⟨hprod, hdvd⟩, hsA⟩ := hsig
    have hb_eq : sig.b + 1 = N / A := Nat.eq_of_mul_eq_mul_left hA1 (by
      calc A * (sig.b + 1) = (sig.s + 1) * (sig.b + 1) := by rw [hsA]
        _ = N := hprod
        _ = A * (N / A) := (Nat.mul_div_cancel' hA_dvd).symm)
    rw [hsA, show 2 * sig.f + sig.b + 1 = 2 * sig.f + (sig.b + 1) by ring, hb_eq] at hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := Nat.lt_succ_of_le sig.hf; omega), hdvd⟩
  · simp only [Finset.mem_filter, mem_signaturesWithVertices,
      verticesCount_eq_four_mul_iff] at hsig₁ hsig₂
    have hb_eq : sig₁.b = sig₂.b := by
      have := Nat.eq_of_mul_eq_mul_left hA1 (by
        calc A * (sig₁.b + 1) = (sig₁.s + 1) * (sig₁.b + 1) := by rw [hsig₁.2]
          _ = N := hsig₁.1.1
          _ = (sig₂.s + 1) * (sig₂.b + 1) := hsig₂.1.1.symm
          _ = A * (sig₂.b + 1) := by rw [hsig₂.2])
      omega
    exact Signature.ext (by omega) hb_eq hf
  · simp only [Finset.mem_filter, Finset.mem_range] at hf
    refine ⟨⟨A - 1, N / A - 1, f, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices,
      verticesCount_eq_four_mul_iff, selfMirrorSig_iff_dvd]
    rw [Nat.sub_add_cancel hA1,
      show 2 * f + (N / A - 1) + 1 = 2 * f + (N / A - 1 + 1) by ring,
      Nat.sub_add_cancel hB1]
    exact ⟨⟨Nat.mul_div_cancel' hA_dvd, hf.2⟩, rfl⟩

/-- Divisor-sum formula for `μ(4N)` expressed directly via modular parity tests. -/
theorem selfMirrorSigCount_four_mul_eq_sum_mod {N : ℕ} (hN : 1 ≤ N) :
    selfMirrorSigCount (4 * N) =
      ∑ A ∈ N.divisors, if A % 2 = 1 then 1 else if (N / A) % 2 = 0 then 2 else 0 := by
  rw [selfMirrorSigCount_four_mul_eq_sum hN]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [mirrorFiberCount, Nat.odd_iff, Nat.even_iff]

/-- If `N ≥ 1` is odd (`N.factorization 2 = 0`), then
`μ(4N) = ∏_{p ∣ N, p ≠ 2} (v_p(N) + 1)`. -/
theorem selfMirrorSigCount_eq_prod_of_two_factorization_zero {N : ℕ} (hN : 1 ≤ N)
    (hw : N.factorization 2 = 0) :
    selfMirrorSigCount (4 * N) =
      ∏ p ∈ N.primeFactors.erase 2, (N.factorization p + 1) := by
  have hnot2 : 2 ∉ N.primeFactors := fun h2 ↦ by
    have := Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h2)
    omega
  have hodd_N : Odd N := by
    rw [Nat.odd_iff]; by_contra hne1
    exact hnot2 (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩)
  rw [selfMirrorSigCount_four_mul_eq_sum hN]
  have hone : ∀ A ∈ N.divisors, mirrorFiberCount A (N / A) = 1 := fun A hA ↦ by
    simp [mirrorFiberCount, hodd_N.of_dvd_nat (Nat.dvd_of_mem_divisors hA)]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.card_divisors (by omega), Finset.erase_eq_of_notMem hnot2]

private lemma sum_mirror_two_pow {w : ℕ} (hw : 0 < w) :
    ∑ i ∈ Finset.range (w + 1), (if i = 0 then 1 else if i < w then 2 else 0) = 2 * w - 1 := by
  rw [Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    (Nat.sub_add_cancel hw).symm, Finset.sum_range_succ]
  have hmid : ∑ i ∈ Finset.range (w - 1),
      (if i + 1 = 0 then 1 else if i + 1 < (w - 1) + 1 then 2 else 0) = 2 * (w - 1) := by
    have hterm : ∀ i ∈ Finset.range (w - 1),
        (if i + 1 = 0 then 1 else if i + 1 < (w - 1) + 1 then 2 else 0) = 2 := fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show i + 1 < (w - 1) + 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hmid]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, lt_self_iff_false, add_zero]
  omega

/-- If `N ≥ 1` has `w = N.factorization 2 > 0`, then
`μ(4N) = (2w - 1) * ∏_{p ∣ N, p ≠ 2} (v_p(N) + 1)`. -/
theorem selfMirrorSigCount_eq_prod_of_two_factorization_pos {N : ℕ} (hN : 1 ≤ N)
    (hw : 0 < N.factorization 2) :
    selfMirrorSigCount (4 * N) =
      (2 * N.factorization 2 - 1) * ∏ p ∈ N.primeFactors.erase 2, (N.factorization p + 1) := by
  set w := N.factorization 2; have h2w_dvd : 2 ^ w ∣ N := Nat.ordProj_dvd N 2
  set M := N / 2 ^ w; have hN_eq : 2 ^ w * M = N := Nat.mul_div_cancel' h2w_dvd
  have hM1 : 1 ≤ M := Nat.div_pos (Nat.le_of_dvd (by omega) h2w_dvd) (Nat.two_pow_pos w)
  have hodd_M : Odd M := by
    rw [Nat.odd_iff]; by_contra hne1
    have h2w1 : 2 ^ (w + 1) ∣ N := by
      rw [pow_succ, ← hN_eq]; exact mul_dvd_mul_left (2 ^ w) (Nat.dvd_of_mod_eq_zero (by omega))
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2w1; omega
  have hM_primeFactors : M.primeFactors = N.primeFactors.erase 2 := by
    ext p; simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq]; constructor
    · rintro ⟨hp, hpM, _⟩
      have hp2 : p ≠ 2 := fun hpeq ↦ by
        subst hpeq; rcases hodd_M with ⟨k, hk⟩; obtain ⟨q, hq⟩ := hpM; omega
      exact ⟨hp2, hp, dvd_trans hpM ⟨2 ^ w, by linarith⟩, by omega⟩
    · rintro ⟨hp2, hp, hpN, _⟩
      have hcop : Nat.Coprime p (2 ^ w) :=
        ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).symm).pow_right w
      rw [← hN_eq] at hpN; exact ⟨hp, hcop.dvd_of_dvd_mul_left hpN, by omega⟩
  have hM_fac_eq : ∀ p ∈ N.primeFactors.erase 2, M.factorization p = N.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hadd : N.factorization p = (2 ^ w).factorization p + M.factorization p := by
      rw [← hN_eq, Nat.factorization_mul (pow_ne_zero w (by norm_num)) (by omega),
        Finsupp.add_apply]
    rw [prime_pow_factorization_apply Nat.prime_two hp_prime w,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hp2.symm), zero_add] at hadd; exact hadd.symm
  rw [selfMirrorSigCount_four_mul_eq_sum hN]
  have h2pow_fac2 : ∀ {k d : ℕ}, Odd d → (2 ^ k * d).factorization 2 = k := by
    intro k d hd
    have hd_ne : d ≠ 0 := by rcases hd with ⟨c, hc⟩; omega
    have hd_f0 : d.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h2d ↦ by rcases hd with ⟨c, hc⟩; omega
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hd_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
      smul_eq_mul, mul_one, hd_f0, add_zero]
  have hdiv_bij : ∑ A ∈ N.divisors, mirrorFiberCount A (N / A) =
      ∑ id_pair ∈ Finset.range (w + 1) ×ˢ M.divisors,
        mirrorFiberCount (2 ^ id_pair.1 * id_pair.2) (N / (2 ^ id_pair.1 * id_pair.2)) := by
    refine (Finset.sum_bij (fun p _ ↦ 2 ^ p.1 * p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun A hA ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
      exact Nat.mem_divisors.mpr ⟨hN_eq ▸ mul_dvd_mul (pow_dvd_pow 2 (by omega)) hp.2.1, by omega⟩
    · simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp₁ hp₂
      have hi_eq : p₁.1 = p₂.1 := by
        have h1 := h2pow_fac2 (k := p₁.1) (hodd_M.of_dvd_nat hp₁.2.1)
        have h2 := h2pow_fac2 (k := p₂.1) (hodd_M.of_dvd_nat hp₂.2.1)
        rw [heq] at h1; omega
      rw [hi_eq] at heq
      exact Prod.ext hi_eq (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p₂.1) heq)
    · have hA_dvd : A ∣ N := Nat.dvd_of_mem_divisors hA
      have hA_ne : A ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hA)
      set i := A.factorization 2
      have hi_le : i ≤ w := (Nat.factorization_le_iff_dvd hA_ne (by omega)).mpr hA_dvd 2
      set d := A / 2 ^ i
      have hd_mul : 2 ^ i * d = A := Nat.mul_div_cancel' (Nat.ordProj_dvd A 2)
      have hd_odd : Odd d := by
        rw [Nat.odd_iff]; by_contra hne1
        have h2i1 : 2 ^ (i + 1) ∣ A := by
          rw [pow_succ, ← hd_mul]
          exact mul_dvd_mul_left (2 ^ i) (Nat.dvd_of_mod_eq_zero (by omega))
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hA_ne).mp h2i1; omega
      have hd_dvd_M : d ∣ M := by
        have hd_dvd_N : d ∣ N := dvd_trans ⟨2 ^ i, by linarith⟩ hA_dvd
        rw [← hN_eq] at hd_dvd_N
        exact ((Nat.coprime_two_right.mpr hd_odd).pow_right w).dvd_of_dvd_mul_left hd_dvd_N
      refine ⟨(i, d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.mem_divisors.mpr ⟨hd_dvd_M, by omega⟩⟩, hd_mul⟩
  rw [hdiv_bij, Finset.sum_product]
  have hinner : ∀ i ∈ Finset.range (w + 1),
      ∑ d ∈ M.divisors, mirrorFiberCount (2 ^ i * d) (N / (2 ^ i * d)) =
        (if i = 0 then 1 else if i < w then 2 else 0) * M.divisors.card := by
    intro i hi; rw [Finset.mem_range] at hi
    have hterm : ∀ d ∈ M.divisors,
        mirrorFiberCount (2 ^ i * d) (N / (2 ^ i * d)) =
          if i = 0 then 1 else if i < w then 2 else 0 := by
      intro d hd
      have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
      have hd_odd : Odd d := hodd_M.of_dvd_nat hd_dvd
      have hq_odd : Odd (M / d) := hodd_M.of_dvd_nat (Nat.div_dvd_of_dvd hd_dvd)
      have hquot : N / (2 ^ i * d) = 2 ^ (w - i) * (M / d) := by
        have hN_split : N = (2 ^ i * d) * (2 ^ (w - i) * (M / d)) := by
          calc N = 2 ^ w * M := hN_eq.symm
            _ = (2 ^ i * 2 ^ (w - i)) * (d * (M / d)) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega), Nat.mul_div_cancel' hd_dvd]
            _ = (2 ^ i * d) * (2 ^ (w - i) * (M / d)) := by ring
        rw [hN_split, Nat.mul_div_cancel_left _
          (Nat.mul_pos (Nat.two_pow_pos i) (Nat.pos_of_mem_divisors hd))]
      rw [hquot]; dsimp [mirrorFiberCount]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hd_odd]
      · have hA_not_odd : ¬ Odd (2 ^ i * d) :=
          Nat.not_odd_iff_even.mpr ((Even.pow_of_ne_zero (by decide : Even 2) hi0).mul_right d)
        simp only [hA_not_odd, hi0, ↓reduceIte]
        by_cases hiw : i < w
        · have hB_even : Even (2 ^ (w - i) * (M / d)) :=
            (Even.pow_of_ne_zero (by decide : Even 2) (by omega)).mul_right _
          simp [hB_even, hiw]
        · have hB_not_even : ¬ Even (2 ^ (w - i) * (M / d)) := by
            rw [show w - i = 0 by omega, pow_zero, one_mul]; exact Nat.not_even_iff_odd.mpr hq_odd
          simp [hB_not_even, hiw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_mirror_two_pow hw,
    Nat.card_divisors (by omega), hM_primeFactors]
  congr 1; exact Finset.prod_congr rfl fun p hp ↦ by rw [hM_fac_eq p hp]

/-! ### Coinciding Self-Mirror Signature Count `ν(V)` (Proposition 7.2) -/

/-- Number `ν(V)` of signatures with `V` vertices that are both coinciding and self-mirror. -/
def coincidingSelfMirrorSigCount (V : ℕ) : ℕ :=
  ((signaturesWithVertices V).filter fun sig ↦ coincidingSig sig ∧ selfMirrorSig sig).card

private lemma sq_ne_three_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro heq
  have hfac3 : (a ^ 2).factorization 3 = (3 * b ^ 2).factorization 3 := by rw [heq]
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hb), Finsupp.add_apply,
    Nat.prime_three.factorization_self, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac3; omega

private lemma coincidingSelfMirror_sig_form {N : ℕ} {sig : Signature}
    (hv : verticesCount sig = 4 * N) (hcs : coincidingSig sig ∧ selfMirrorSig sig) :
    (∃ (m : ℕ) (hm1 : 1 ≤ m), N = m ^ 2 ∧ sig = ⟨m - 1, m - 1, 0, by omega⟩) ∨
      (∃ (m : ℕ) (hm1 : 1 ≤ m), N = 3 * m ^ 2 ∧ sig = ⟨3 * m - 1, m - 1, m, by omega⟩) := by
  rw [verticesCount_eq_four_mul_iff] at hv
  rcases (coincidingSig_and_selfMirrorSig_iff sig).mp hcs with
    ⟨m, hm1, hs, hb, hf⟩ | ⟨m, hm1, hs, hb, hf⟩
  · refine Or.inl ⟨m, hm1, ?_, Signature.ext hs hb hf⟩
    calc N = (sig.s + 1) * (sig.b + 1) := hv.symm
      _ = m * m := by rw [hs, hb, Nat.sub_add_cancel hm1]
      _ = m ^ 2 := (sq m).symm
  · refine Or.inr ⟨m, hm1, ?_, Signature.ext hs hb hf⟩
    calc N = (sig.s + 1) * (sig.b + 1) := hv.symm
      _ = (3 * m) * m := by rw [hs, hb, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hm1]
      _ = 3 * m ^ 2 := by ring

private lemma coincidingSelfMirror_iff_sq_or_three_sq {N : ℕ} (hN : 1 ≤ N) :
    coincidingSelfMirrorSigCount (4 * N) = 1 ↔
      (∃ m ≥ 1, N = m ^ 2) ∨ (∃ m ≥ 1, N = 3 * m ^ 2) := by
  rw [coincidingSelfMirrorSigCount]; constructor
  · intro hcard
    obtain ⟨sig, hsig⟩ := Finset.card_eq_one.mp hcard
    have hmem : sig ∈ (signaturesWithVertices (4 * N)).filter
        fun s ↦ coincidingSig s ∧ selfMirrorSig s := by
      rw [hsig]; exact Finset.mem_singleton_self sig
    simp only [Finset.mem_filter, mem_signaturesWithVertices] at hmem
    rcases coincidingSelfMirror_sig_form hmem.1 hmem.2 with ⟨m, hm1, hN_eq, _⟩ | ⟨m, hm1, hN_eq, _⟩
    · exact Or.inl ⟨m, hm1, hN_eq⟩
    · exact Or.inr ⟨m, hm1, hN_eq⟩
  · rintro (⟨m, hm1, rfl⟩ | ⟨m, hm1, rfl⟩)
    · have hset : (signaturesWithVertices (4 * m ^ 2)).filter
          (fun sig ↦ coincidingSig sig ∧ selfMirrorSig sig) = {⟨m - 1, m - 1, 0, by omega⟩} := by
        ext sig; simp only [Finset.mem_filter, mem_signaturesWithVertices, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hcs⟩
          rcases coincidingSelfMirror_sig_form hv hcs with
            ⟨m', hm'1, hsq, hsig_eq⟩ | ⟨m', hm'1, hsq, _⟩
          · have : m' = m := by nlinarith
            subst this; exact hsig_eq
          · exact absurd hsq (sq_ne_three_mul_sq m m' (by omega))
        · rintro rfl
          refine ⟨?_, (coincidingSig_and_selfMirrorSig_iff _).mpr (Or.inl ⟨m, hm1, rfl, rfl, rfl⟩)⟩
          rw [verticesCount_eq_four_mul_iff, Nat.sub_add_cancel hm1]; exact (sq m).symm
      rw [hset, Finset.card_singleton]
    · have hset : (signaturesWithVertices (4 * (3 * m ^ 2))).filter
          (fun sig ↦ coincidingSig sig ∧ selfMirrorSig sig) =
            {⟨3 * m - 1, m - 1, m, by omega⟩} := by
        ext sig; simp only [Finset.mem_filter, mem_signaturesWithVertices, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hcs⟩
          rcases coincidingSelfMirror_sig_form hv hcs with
            ⟨m', hm'1, hsq, _⟩ | ⟨m', hm'1, hsq, hsig_eq⟩
          · exact absurd hsq.symm (sq_ne_three_mul_sq m' m (by omega))
          · have : m' = m := by nlinarith
            subst this; exact hsig_eq
        · rintro rfl
          refine ⟨?_, (coincidingSig_and_selfMirrorSig_iff _).mpr (Or.inr ⟨m, hm1, rfl, rfl, rfl⟩)⟩
          rw [verticesCount_eq_four_mul_iff, Nat.sub_add_cancel (by omega),
            Nat.sub_add_cancel hm1]; ring
      rw [hset, Finset.card_singleton]

private lemma coincidingSelfMirror_zero_or_one {N : ℕ} (hN : 1 ≤ N) :
    coincidingSelfMirrorSigCount (4 * N) = 0 ∨ coincidingSelfMirrorSigCount (4 * N) = 1 := by
  by_cases h : (∃ m ≥ 1, N = m ^ 2) ∨ (∃ m ≥ 1, N = 3 * m ^ 2)
  · exact Or.inr ((coincidingSelfMirror_iff_sq_or_three_sq hN).mpr h)
  · left; by_contra hne0; rw [coincidingSelfMirrorSigCount] at hne0
    obtain ⟨sig, hsig⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    rcases coincidingSelfMirror_sig_form hsig.1 hsig.2 with ⟨m, hm1, hN_eq, _⟩ | ⟨m, hm1, hN_eq, _⟩
    · exact h (Or.inl ⟨m, hm1, hN_eq⟩)
    · exact h (Or.inr ⟨m, hm1, hN_eq⟩)

/-- For `N ≥ 1`, `ν(4N) = 1` if and only if every prime factor `p ≠ 3` of `N` appears to an
even power. -/
theorem coincidingSelfMirrorSigCount_eq_one_iff {N : ℕ} (hN : 1 ≤ N) :
    coincidingSelfMirrorSigCount (4 * N) = 1 ↔
      ∀ p ∈ N.primeFactors.erase 3, Even (N.factorization p) := by
  classical
  rw [coincidingSelfMirror_iff_sq_or_three_sq hN]; constructor
  · rintro (⟨m, hm1, rfl⟩ | ⟨m, hm1, rfl⟩) p hp
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]; exact even_two_mul _
    · have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (by omega)), Finsupp.add_apply,
        ← pow_one 3, prime_pow_factorization_apply Nat.prime_three hp_prime 1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp3.symm), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
  · intro heven
    set m := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
    have hm1 : 1 ≤ m := Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm1
    have hN0_of : ∀ r : ℕ, r.Prime → r ∉ N.primeFactors → N.factorization r = 0 := fun r hr hrN ↦
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hrN (Nat.mem_primeFactors.mpr ⟨hr, hdvd, by omega⟩)
    have hm_fac : ∀ r : ℕ, r.Prime → m.factorization r = N.factorization r / 2 := by
      intro r hr; dsimp [m]
      rw [factorization_prod_prime_pow N.primeFactors (fun p ↦ p) (fun p ↦ N.factorization p / 2)
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hr]
      by_cases hrN : r ∈ N.primeFactors
      · rw [Finset.sum_eq_single r]
        · simp
        · intro p _ hpr; simp [hpr]
        · intro hnr; exact absurd hrN hnr
      · rw [hN0_of r hr hrN, Nat.zero_div]
        exact Finset.sum_eq_zero fun p hp ↦ by
          have hpr : p ≠ r := fun hpeq ↦ hrN (hpeq ▸ hp); simp [hpr]
    have heven_all : ∀ r : ℕ, r.Prime → r ≠ 3 → Even (N.factorization r) := fun r hr hr3 ↦
      if hrN : r ∈ N.primeFactors then heven r (Finset.mem_erase.mpr ⟨hr3, hrN⟩)
      else by rw [hN0_of r hr hrN]; exact Even.zero
    rcases Nat.even_or_odd (N.factorization 3) with h3_even | h3_odd
    · left; refine ⟨m, hm1, Nat.factorization_inj (by omega : N ≠ 0) (pow_ne_zero 2 hm_ne) ?_⟩
      ext r; by_cases hr : r.Prime
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hm_fac r hr]
        by_cases hr3 : r = 3
        · subst hr3; obtain ⟨c, hc⟩ := h3_even; omega
        · obtain ⟨c, hc⟩ := heven_all r hr hr3; omega
      · rw [factorization_eq_zero_of_not_prime _ hr, factorization_eq_zero_of_not_prime _ hr]
    · right; refine ⟨m, hm1, Nat.factorization_inj (by omega : N ≠ 0)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm_ne)) ?_⟩
      ext r; by_cases hr : r.Prime
      · rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm_ne), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hm_fac r hr]
        by_cases hr3 : r = 3
        · subst hr3; rw [Nat.prime_three.factorization_self]; obtain ⟨c, hc⟩ := h3_odd; omega
        · rw [← pow_one 3, prime_pow_factorization_apply Nat.prime_three hr 1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hr3)), zero_add]
          obtain ⟨c, hc⟩ := heven_all r hr hr3; omega
      · rw [factorization_eq_zero_of_not_prime _ hr, factorization_eq_zero_of_not_prime _ hr]

/-- For `N ≥ 1`, `ν(4N) = 0` if and only if at least one prime factor `p ≠ 3` of `N` appears to
an odd power. -/
theorem coincidingSelfMirrorSigCount_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) :
    coincidingSelfMirrorSigCount (4 * N) = 0 ↔
      ∃ p ∈ N.primeFactors.erase 3, Odd (N.factorization p) := by
  have h01 := coincidingSelfMirror_zero_or_one hN
  have h1 := coincidingSelfMirrorSigCount_eq_one_iff hN
  constructor
  · intro h0; by_contra hall; push Not at hall
    have := h1.mpr fun p hp ↦ hall p hp; omega
  · rintro ⟨p, hp, hodd⟩
    have hnot1 : coincidingSelfMirrorSigCount (4 * N) ≠ 1 := fun heq1 ↦
      (Nat.not_even_iff_odd.mpr hodd) (h1.mp heq1 p hp)
    omega

end Papers.arxiv_2501_09170
