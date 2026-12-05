module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.AffineOrbits
public import Papers.arxiv_2509_13238.BinaryEdgePoly

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Skewed Characteristic-`p` Orbit Polynomial, Lucas Theorem, and Width Bounds (Section 4.2)

This module formalizes the algebraic core of Section 4.2 (`hardness.tex:93-166`) of
`arXiv:2509.13238`:

1. **Theorem 4.5** (`lucas_modEq_prod_range_choose`, `hardness.tex:99-101`):
   recall of Lucas's theorem from Mathlib and its corollary (`not_dvd_choose_charPExp`,
   `choose_charPExp_cast_ne_zero`) that `p ∤ ((p^L - 1) + j * p^L).choose i` for all `i < p^L`.
2. **Claim 4.7** (`nisanRank_charPOrbitPoly`, `hardness.tex:123-141`):
   for every subcubic graph `G` (`Δ(G) ≤ 3`) and `7 ≤ p^L - 1`,
   `nisanRank (charPOrbitPoly F p L G) S = cutSize G S + 2` for every proper nonempty subset `S`,
   whence `roWidth (charPOrbitPoly F p L G) = cutwidth G + 2` for `2 ≤ n`.
3. **Lemma 4.8** (`roWidthInOrder_affineSubst_charPOrbitPoly_ge`,
   `hardness.tex:154-165`): for any non-monomial `A ∈ GL_n(F)`, `b ∈ F^n`, and `σ ∈ S_n`,
   `roWidthInOrder σ (affineSubst A b (charPOrbitPoly F p L G)) ≥ M - 1` whenever `7 ≤ M < p^L`.

## Main definitions

* `Papers.arxiv_2509_13238.charPExp`: asymmetric prime-power exponent `(p^L - 1) + j * p^L`.
* `Papers.arxiv_2509_13238.charPOrbitPoly`: the skewed characteristic-`p` polynomial
  (`hardness.tex:116-118`).

## Main results

* `Papers.arxiv_2509_13238.lucas_modEq_prod_range_choose`: Theorem 4.5.
* `Papers.arxiv_2509_13238.nisanRank_charPOrbitPoly`: Claim 4.7.
* `Papers.arxiv_2509_13238.roWidth_charPOrbitPoly`: `roWidth = cutwidth G + 2`.
* `Papers.arxiv_2509_13238.roWidthInOrder_affineSubst_charPOrbitPoly_ge`: Lemma 4.8.
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset

/-! ### Theorem 4.5 (Lucas's Theorem) and Prime-Power Exponent Nonvanishing -/

section LucasAndCharPPoly

/-- **Theorem 4.5 (`\label{thm:lucas}`, `hardness.tex:99-101`, Lucas's theorem)**:
for a prime `p` and `n, k < p^a`, `n.choose k` is congruent modulo `p` to the product of the
binomial coefficients of the base-`p` digits of `n` and `k`. -/
theorem lucas_modEq_prod_range_choose {p n k a : ℕ} [Fact p.Prime]
    (hn : n < p ^ a) (hk : k < p ^ a) :
    n.choose k ≡ ∏ i ∈ Finset.range a, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] :=
  Choose.choose_modEq_prod_range_choose_nat hn hk

/-- Asymmetric exponent `D_j = (p^L - 1) + j * p^L` (`hardness.tex:113`, 0-indexed `j`). -/
@[expose] def charPExp (p L j : ℕ) : ℕ :=
  (p ^ L - 1) + j * p ^ L

theorem charPExp_eq_add_mul (p L j : ℕ) :
    charPExp p L j = (p ^ L - 1) + j * p ^ L :=
  rfl

private theorem charPExp_div_pow_mod {p L j k : ℕ} (hp : p.Prime) (hk : k < L) :
    charPExp p L j / p ^ k % p = p - 1 := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpLk : 0 < p ^ (L - k) := pow_pos hp.pos (L - k)
  have hpow : p ^ L = p ^ k * p ^ (L - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
  have hdecomp : charPExp p L j =
      (p ^ k - 1) + p ^ k * ((p ^ (L - k) - 1) + j * p ^ (L - k)) := by
    unfold charPExp
    have h1 : p ^ L - 1 = (p ^ k - 1) + p ^ k * (p ^ (L - k) - 1) := by
      have : p ^ k * (p ^ (L - k) - 1) + p ^ k = p ^ k * p ^ (L - k) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hpLk
      omega
    rw [h1, hpow]
    ring
  have hdiv : charPExp p L j / p ^ k = (p ^ (L - k) - 1) + j * p ^ (L - k) := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hpk, Nat.div_eq_of_lt (Nat.sub_lt hpk one_pos), zero_add]
  rw [hdiv]
  have hp1 : 0 < p ^ (L - k - 1) := pow_pos hp.pos (L - k - 1)
  have hpow2 : p ^ (L - k) = p * p ^ (L - k - 1) := by
    conv_lhs => rw [show L - k = (L - k - 1) + 1 by omega, pow_succ']
  have hdecomp2 : (p ^ (L - k) - 1) + j * p ^ (L - k) =
      (p - 1) + p * ((p ^ (L - k - 1) - 1) + j * p ^ (L - k - 1)) := by
    have h2 : p ^ (L - k) - 1 = (p - 1) + p * (p ^ (L - k - 1) - 1) := by
      have : p * (p ^ (L - k - 1) - 1) + p = p * p ^ (L - k - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hp1
      have hp_pos : 0 < p := hp.pos
      have hp2 : 1 ≤ p * p ^ (L - k - 1) := Nat.mul_pos hp_pos hp1
      rw [hpow2]; omega
    rw [h2, hpow2]; ring
  rw [hdecomp2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]

/-- Corollary of Lucas's theorem (`hardness.tex:160`): for prime `p` and every `i < p^L`,
`p` does not divide `((p^L - 1) + j * p^L).choose i`. -/
theorem not_dvd_choose_charPExp {p L j i : ℕ} [Fact p.Prime] (hi : i < p ^ L) :
    ¬ p ∣ (charPExp p L j).choose i := by
  have hp : p.Prime := Fact.out
  have hmodZ := Choose.choose_modEq_choose_mul_prod_range_choose (p := p)
    (n := charPExp p L j) (k := i) L
  rw [Nat.div_eq_of_lt hi, Nat.choose_zero_right, Nat.cast_one, one_mul] at hmodZ
  have hmod : (charPExp p L j).choose i ≡
      ∏ k ∈ Finset.range L, (charPExp p L j / p ^ k % p).choose (i / p ^ k % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    simpa [Nat.cast_prod] using hmodZ
  intro hdvd
  have hprod_dvd : p ∣ ∏ k ∈ Finset.range L,
      (charPExp p L j / p ^ k % p).choose (i / p ^ k % p) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    dsimp only [Nat.ModEq] at hmod
    rw [← hmod, hdvd]
  obtain ⟨k, hk, hkdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod_dvd
  rw [charPExp_div_pow_mod hp (Finset.mem_range.mp hk)] at hkdvd
  set d := i / p ^ k % p
  have hd : d ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
  have hfac : (p - 1).choose d ∣ (p - 1).factorial :=
    ⟨d.factorial * (p - 1 - d).factorial, by
      rw [← mul_assoc]; exact (Nat.choose_mul_factorial_mul_factorial hd).symm⟩
  have hnot_fac : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
    intro m
    induction m with
    | zero => intro _; exact hp.not_dvd_one
    | succ m ih =>
      intro hm hdvd_s
      rw [Nat.factorial_succ, hp.dvd_mul] at hdvd_s
      rcases hdvd_s with h1 | h2
      · have hle := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
      · exact ih (by omega) h2
  exact hnot_fac (p - 1) (Nat.sub_lt hp.pos one_pos) (hkdvd.trans hfac)

/-- Over any field `F` of prime characteristic `p`, `((charPExp p L j).choose i : F) ≠ 0`
for all `i < p^L`. -/
theorem choose_charPExp_cast_ne_zero (F : Type*) [Field F] {p L j i : ℕ}
    [Fact p.Prime] [CharP F p] (hi : i < p ^ L) :
    (((charPExp p L j).choose i : ℕ) : F) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff F p]
  exact not_dvd_choose_charPExp hi

/-! ### The Characteristic-`p` Polynomial `charPOrbitPoly` and Claim 4.7 -/

/-- The characteristic-`p` orbit-hardness polynomial (`hardness.tex:116-118`):
`f_G(x) = ∑_{{i,j} ∈ E} x_i^{n_i(j)} x_j^{n_j(i)} + ∑_{j=0}^{n-1} x_j^{D_j}`
with `D_j = (p^L - 1) + j * p^L`. -/
@[expose] noncomputable def charPOrbitPoly (F : Type*) [Field F] (p L : ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : MvPolynomial (Fin n) F :=
  (∑ e ∈ edgeSet G,
      (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
        (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) +
    ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val

theorem charPOrbitPoly_eq_add (F : Type*) [Field F] (p L : ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    charPOrbitPoly F p L G =
      (∑ e ∈ edgeSet G,
          (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
            (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) +
        ∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val :=
  rfl

private theorem coeff_charPOrbitPoly (F : Type*) [Field F] (p L : ℕ)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hL7 : 7 ≤ p ^ L - 1)
    (m : Fin n →₀ ℕ) :
    (charPOrbitPoly F p L G).coeff m =
      (if ∃ e ∈ edgeSet G,
          m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1) then 1 else 0) +
      (if ∃ j : Fin n, m = Finsupp.single j (charPExp p L j.val) then 1 else 0) := by
  classical
  unfold charPOrbitPoly
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
  congr 1
  · have hmon : ∀ e : Fin n × Fin n,
        ((X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
          (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1).coeff m =
          if m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
              Finsupp.single e.2 (neighborRank G e.2 e.1) then 1 else 0 := by
      intro e
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      by_cases h : m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
          Finsupp.single e.2 (neighborRank G e.2 e.1)
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp_rw [hmon]
    by_cases hex : ∃ e ∈ edgeSet G,
        m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
          Finsupp.single e.2 (neighborRank G e.2 e.1)
    · rw [ite_eq_left hex]
      obtain ⟨e₀, he₀, hm₀⟩ := hex
      rw [Finset.sum_eq_single e₀]
      · rw [ite_eq_left hm₀]
      · intro e he hne
        rw [ite_eq_right]
        intro hm1
        apply hne
        have heq := hm₀.symm.trans hm1
        have hlt0 := (mem_edgeSet.mp he₀).1
        have hadj0 := (mem_edgeSet.mp he₀).2
        have hlt1 := (mem_edgeSet.mp he).1
        have hpos01 : 0 < neighborRank G e₀.1 e₀.2 := neighborRank_pos hadj0
        have hpos02 : 0 < neighborRank G e₀.2 e₀.1 := neighborRank_pos hadj0.symm
        have h1 : (Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1)) e₀.1 ≠ 0 := by
          have := congrFun (congrArg DFunLike.coe heq) e₀.1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (ne_of_lt hlt0), add_zero] at this
          rw [Finsupp.add_apply]; omega
        have h2 : (Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1)) e₀.2 ≠ 0 := by
          have := congrFun (congrArg DFunLike.coe heq) e₀.2
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (ne_of_gt hlt0), zero_add] at this
          rw [Finsupp.add_apply]; omega
        have hm1' : e₀.1 = e.1 ∨ e₀.1 = e.2 := by
          by_contra hc; push Not at hc
          simp [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2] at h1
        have hm2' : e₀.2 = e.1 ∨ e₀.2 = e.2 := by
          by_contra hc; push Not at hc
          simp [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2] at h2
        rcases hm1' with h1a | h1b <;> rcases hm2' with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) (ne_of_lt hlt0)
        · exact Prod.ext h1a.symm h2b.symm
        · exact absurd (lt_trans (h1b ▸ hlt0) (h2a ▸ hlt1)) (lt_irrefl _)
        · exact absurd (h1b.trans h2b.symm) (ne_of_lt hlt0)
      · intro h; exact absurd he₀ h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun e he => ite_eq_right fun hm => hex ⟨e, he, hm⟩
  · have hmon : ∀ j : Fin n,
        ((X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val).coeff m =
          if m = Finsupp.single j (charPExp p L j.val) then 1 else 0 := by
      intro j
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      by_cases h : m = Finsupp.single j (charPExp p L j.val)
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp_rw [hmon]
    by_cases hex : ∃ j : Fin n, m = Finsupp.single j (charPExp p L j.val)
    · rw [ite_eq_left hex]
      obtain ⟨j₀, hm₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left hm₀]
      · intro j _ hne
        rw [ite_eq_right]
        intro hm1
        apply hne
        have heq := hm₀.symm.trans hm1
        have hpos : 0 < charPExp p L j₀.val := by unfold charPExp; omega
        have := congrFun (congrArg DFunLike.coe heq) j₀
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at this
        omega
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hm => hex ⟨j, hm⟩

theorem charPOrbitPoly_ne_zero (F : Type*) [Field F] {p L n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hL7 : 7 ≤ p ^ L - 1) :
    charPOrbitPoly F p L G ≠ 0 := by
  intro h0
  let j₀ : Fin n := ⟨0, hn⟩
  have hc := congrArg (fun f : MvPolynomial (Fin n) F =>
    f.coeff (Finsupp.single j₀ (charPExp p L 0))) h0
  rw [coeff_charPOrbitPoly F p L G hL7] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hno_e : ¬ ∃ e ∈ edgeSet G,
      Finsupp.single j₀ (charPExp p L 0) =
        Finsupp.single e.1 (neighborRank G e.1 e.2) +
          Finsupp.single e.2 (neighborRank G e.2 e.1) := by
    rintro ⟨e, he, heq⟩
    have hlt := (mem_edgeSet.mp he).1
    have hadj := (mem_edgeSet.mp he).2
    have h1 : e.1 = j₀ := by
      by_contra hne
      have := congrFun (congrArg DFunLike.coe heq) e.1
      simp only [Finsupp.single_eq_of_ne hne, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_lt hlt), add_zero] at this
      have := neighborRank_pos hadj; omega
    have h2 : e.2 = j₀ := by
      by_contra hne
      have := congrFun (congrArg DFunLike.coe heq) e.2
      simp only [Finsupp.single_eq_of_ne hne, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_gt hlt), zero_add] at this
      have := neighborRank_pos hadj.symm; omega
    exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
  have hyes : ∃ j : Fin n, Finsupp.single j₀ (charPExp p L 0) =
      Finsupp.single j (charPExp p L j.val) := ⟨j₀, rfl⟩
  rw [ite_eq_right hno_e, ite_eq_left hyes, zero_add] at hc
  exact one_ne_zero hc

private theorem card_crossingEdges_eq_cutSize {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ((edgeSet G).filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).card =
      cutSize G S := by
  classical
  let sEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.1 else e.2
  let cEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.2 else e.1
  rw [cutSize_eq_card_interedges]
  refine Finset.card_bij (fun e _ => (sEnd e, cEnd e)) ?_ ?_ ?_
  · intro e he
    have he1 := mem_edgeSet.mp (Finset.mem_filter.mp he).1
    have he2 := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_interedges_iff]
    dsimp only [sEnd, cEnd]
    rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, he1.2]
    · simp [h1, h2, he1.2.symm]
  · intro e₁ he₁ e₂ he₂ heq
    have hs := congrArg Prod.fst heq
    have hc := congrArg Prod.snd heq
    have hlt1 := (mem_edgeSet.mp (Finset.mem_filter.mp he₁).1).1
    have hlt2 := (mem_edgeSet.mp (Finset.mem_filter.mp he₂).1).1
    dsimp only [sEnd, cEnd] at hs hc
    by_cases h1 : e₁.1 ∈ S <;> by_cases h2 : e₂.1 ∈ S
    · simp only [h1, h2, ↓reduceIte] at hs hc; exact Prod.ext hs hc
    · simp only [h1, h2, ↓reduceIte] at hs hc
      have : e₁.2 < e₁.1 := by rw [hc, hs]; exact hlt2
      exact absurd (lt_trans hlt1 this) (lt_irrefl _)
    · simp only [h1, h2, ↓reduceIte] at hs hc
      have : e₁.2 < e₁.1 := by rw [hs, hc]; exact hlt2
      exact absurd (lt_trans hlt1 this) (lt_irrefl _)
    · simp only [h1, h2, ↓reduceIte] at hs hc; exact Prod.ext hc hs
  · rintro ⟨u, v⟩ huv
    rw [SimpleGraph.mem_interedges_iff] at huv
    rcases lt_or_gt_of_ne huv.2.2.ne with hlt | hgt
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hlt, huv.2.2⟩,
        Or.inl ⟨huv.1, Finset.mem_compl.mp huv.2.1⟩⟩, ?_⟩
      simp [sEnd, cEnd, huv.1]
    · refine ⟨(v, u), Finset.mem_filter.mpr ⟨mem_edgeSet.mpr ⟨hgt, huv.2.2.symm⟩,
        Or.inr ⟨Finset.mem_compl.mp huv.2.1, huv.1⟩⟩, ?_⟩
      simp [sEnd, cEnd, Finset.mem_compl.mp huv.2.1]

private theorem nisanRank_charPOrbitPoly_le (F : Type*) [Field F] {p L n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (S : Finset (Fin n)) :
    nisanRank (charPOrbitPoly F p L G) S ≤ cutSize G S + 2 := by
  classical
  let E₁ : Finset (Fin n × Fin n) := (edgeSet G).filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  let E₂ : Finset (Fin n × Fin n) := (edgeSet G).filter fun e => e.1 ∉ S ∧ e.2 ∉ S
  let E₃ : Finset (Fin n × Fin n) :=
    (edgeSet G).filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)
  have hE3_card : E₃.card = cutSize G S := card_crossingEdges_eq_cutSize G S
  have hpart : edgeSet G = E₁ ∪ (E₂ ∪ E₃) := by
    ext e; simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> tauto
  have hdisj12 : Disjoint E₁ E₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  have hdisj13 : Disjoint E₁ E₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by
    rcases h3 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h h1.2
    · exact h h1.1
  have hdisj23 : Disjoint E₂ E₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by
    rcases h3 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h2.1 h
    · exact h2.2 h
  let gL : MvPolynomial (Fin n) F :=
    (∑ e ∈ E₁, (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
        (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) +
      ∑ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val
  let gR : MvPolynomial (Fin n) F :=
    (∑ e ∈ E₂, (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
        (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) +
      ∑ j ∈ Sᶜ, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val
  let gCross : MvPolynomial (Fin n) F :=
    ∑ e ∈ E₃, (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
      (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1
  have hsplit : charPOrbitPoly F p L G = gCross + (gL + gR) := by
    unfold charPOrbitPoly
    rw [hpart, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩),
      Finset.sum_union hdisj23]
    have hpow_split : (∑ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val) =
        (∑ j ∈ S, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val) +
        ∑ j ∈ Sᶜ, (X j : MvPolynomial (Fin n) F) ^ charPExp p L j.val := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hpow_split]
    dsimp only [gL, gR, gCross]; ring
  have hgL_supp : gL ∈ supported F (S : Set (Fin n)) := by
    refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun e he => ?_)
      (Subalgebra.sum_mem _ fun j hj =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _)
    have he' := (Finset.mem_filter.mp he).2
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr he'.1) _)
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr he'.2) _)
  have hgR_supp : gR ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun e he => ?_)
      (Subalgebra.sum_mem _ fun j hj =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hj) _)
    have he' := (Finset.mem_filter.mp he).2
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Finset.mem_compl.mpr he'.1)) _)
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Finset.mem_compl.mpr he'.2)) _)
  have hrL : nisanRank gL S ≤ 1 := by
    simpa using nisanRank_mul_disjoint_le_one hgL_supp (Subalgebra.one_mem _)
  have hrR : nisanRank gR S ≤ 1 := by
    simpa using nisanRank_mul_disjoint_le_one (Subalgebra.one_mem _) hgR_supp
  have hrCross : nisanRank gCross S ≤ E₃.card := by
    have hterm : ∀ e ∈ E₃,
        nisanRank ((X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
          (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) S ≤ 1 := by
      intro e _
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
      exact nisanRank_monomial_le_one _ 1 S
    have hsum : ∀ s : Finset (Fin n × Fin n),
        (∀ e ∈ s, nisanRank ((X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
          (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) S ≤ 1) →
        nisanRank (∑ e ∈ s, (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
          (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) S ≤ s.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [nisanRank_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 := hs a (Finset.mem_insert_self _ _)
        have h2 := ih fun e he => hs e (Finset.mem_insert_of_mem he)
        have h3 := nisanRank_add_le
          ((X a.1 : MvPolynomial (Fin n) F) ^ neighborRank G a.1 a.2 *
            (X a.2 : MvPolynomial (Fin n) F) ^ neighborRank G a.2 a.1)
          (∑ e ∈ s, (X e.1 : MvPolynomial (Fin n) F) ^ neighborRank G e.1 e.2 *
            (X e.2 : MvPolynomial (Fin n) F) ^ neighborRank G e.2 e.1) S
        omega
    exact hsum E₃ hterm
  rw [hsplit, ← hE3_card]
  exact (nisanRank_add_le _ _ S).trans (Nat.add_le_add hrCross
    ((nisanRank_add_le _ _ S).trans (Nat.add_le_add hrL hrR)))

private theorem nisanRank_charPOrbitPoly_ge (F : Type*) [Field F] {p L n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hL7 : 7 ≤ p ^ L - 1)
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hSn : S.card ≤ n - 1) :
    cutSize G S + 2 ≤ nisanRank (charPOrbitPoly F p L G) S := by
  classical
  let E₃ : Finset (Fin n × Fin n) :=
    (edgeSet G).filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)
  let sEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.1 else e.2
  let cEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ S then e.2 else e.1
  have hE3_card : E₃.card = cutSize G S := card_crossingEdges_eq_cutSize G S
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hSc_pos : 0 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hSc_pos
  have hj₀_not : j₀ ∉ S := Finset.mem_compl.mp hj₀
  let eEquiv : Fin E₃.card ≃ E₃ := (Fintype.equivFinOfCardEq (Fintype.card_coe E₃)).symm
  let rMon : Fin (E₃.card + 2) → Fin n →₀ ℕ := fun idx =>
    if h0 : idx.val = 0 then 0
    else if h1 : idx.val = 1 then Finsupp.single i₀ (charPExp p L i₀.val)
    else
      let e := (eEquiv ⟨idx.val - 2, by omega⟩).1
      Finsupp.single (sEnd e) (neighborRank G (sEnd e) (cEnd e))
  let cMon : Fin (E₃.card + 2) → Fin n →₀ ℕ := fun idx =>
    if h0 : idx.val = 0 then Finsupp.single j₀ (charPExp p L j₀.val)
    else if h1 : idx.val = 1 then 0
    else
      let e := (eEquiv ⟨idx.val - 2, by omega⟩).1
      Finsupp.single (cEnd e) (neighborRank G (cEnd e) (sEnd e))
  have hDge7 : ∀ j : Fin n, 7 ≤ charPExp p L j.val := fun j => by
    unfold charPExp; omega
  have hnr_le3 : ∀ {u v : Fin n}, G.Adj u v → neighborRank G u v ≤ 3 := fun {u v} _ =>
    (neighborRank_le_degree G u v).trans (hdeg u)
  have hnr_pos : ∀ {u v : Fin n}, G.Adj u v → 1 ≤ neighborRank G u v := fun hadj =>
    neighborRank_pos hadj
  have hsEnd_mem : ∀ e ∈ E₃, sEnd e ∈ S := fun e he => by
    dsimp only [sEnd]
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hcEnd_not : ∀ e ∈ E₃, cEnd e ∉ S := fun e he => by
    dsimp only [cEnd]
    rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have he_adj : ∀ e ∈ E₃, G.Adj (sEnd e) (cEnd e) := fun e he => by
    have hadj := (mem_edgeSet.mp (Finset.mem_filter.mp he).1).2
    dsimp only [sEnd, cEnd]
    by_cases h1 : e.1 ∈ S
    · simp [h1, hadj]
    · simp [h1, hadj.symm]
  have hrSupp : ∀ idx x, x ∉ S → rMon idx x = 0 := by
    intro idx x hx
    dsimp only [rMon]
    by_cases h0 : idx.val = 0
    · rw [dite_eq_left h0]; rfl
    · rw [dite_eq_right h0]
      by_cases h1 : idx.val = 1
      · rw [dite_eq_left h1]; exact Finsupp.single_eq_of_ne fun h => hx (h ▸ hi₀)
      · rw [dite_eq_right h1]
        exact Finsupp.single_eq_of_ne fun h =>
          hx (h ▸ hsEnd_mem _ (eEquiv ⟨idx.val - 2, by omega⟩).2)
  have hcSupp : ∀ idx x, x ∈ S → cMon idx x = 0 := by
    intro idx x hx
    dsimp only [cMon]
    by_cases h0 : idx.val = 0
    · rw [dite_eq_left h0]; exact Finsupp.single_eq_of_ne fun h => hj₀_not (h ▸ hx)
    · rw [dite_eq_right h0]
      by_cases h1 : idx.val = 1
      · rw [dite_eq_left h1]; rfl
      · rw [dite_eq_right h1]
        exact Finsupp.single_eq_of_ne fun h =>
          hcEnd_not _ (eEquiv ⟨idx.val - 2, by omega⟩).2 (h ▸ hx)
  have hedge_coord_le : ∀ e ∈ edgeSet G, ∀ x : Fin n,
      (Finsupp.single e.1 (neighborRank G e.1 e.2) +
        Finsupp.single e.2 (neighborRank G e.2 e.1)) x ≤ 3 := by
    intro e he x
    have he' := mem_edgeSet.mp he
    have h1 := hnr_le3 he'.2
    have h2 := hnr_le3 he'.2.symm
    by_cases hx1 : x = e.1
    · subst hx1; simp [ne_of_gt he'.1, h1]
    · by_cases hx2 : x = e.2
      · subst hx2; simp [ne_of_lt he'.1, h2]
      · simp [Ne.symm hx1, Ne.symm hx2]
  have htwo_not_single : ∀ (u v : Fin n) (cu cv : ℕ), u ≠ v → 0 < cu → 0 < cv →
      ∀ j : Fin n, ∀ d : ℕ, Finsupp.single u cu + Finsupp.single v cv ≠ Finsupp.single j d := by
    intro u v cu cv huv hcu hcv j d heq
    have h1 : u = j := by
      by_contra hne
      have hval := congrFun (congrArg DFunLike.coe heq) u
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne hne, add_zero] at hval
      omega
    have h2 : v = j := by
      by_contra hne
      have hval := congrFun (congrArg DFunLike.coe heq) v
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_of_ne hne, zero_add] at hval
      omega
    exact huv (h1.trans h2.symm)
  have hdiag : ∀ idx : Fin (E₃.card + 2),
      (charPOrbitPoly F p L G).coeff (rMon idx + cMon idx) ≠ 0 := by
    intro idx
    by_cases h0 : idx.val = 0
    · have hrc : rMon idx + cMon idx = Finsupp.single j₀ (charPExp p L j₀.val) := by
        dsimp only [rMon, cMon]; rw [dite_eq_left h0, dite_eq_left h0, zero_add]
      rw [hrc, coeff_charPOrbitPoly F p L G hL7]
      have hno : ¬ ∃ e ∈ edgeSet G, Finsupp.single j₀ (charPExp p L j₀.val) =
          Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1) := by
        rintro ⟨e, he, heq⟩
        have hle := hedge_coord_le e he j₀
        have hval := congrFun (congrArg DFunLike.coe heq) j₀
        simp only [Finsupp.single_eq_same] at hval
        have := hDge7 j₀; omega
      rw [ite_eq_right hno, ite_eq_left ⟨j₀, rfl⟩, zero_add]; exact one_ne_zero
    · by_cases h1 : idx.val = 1
      · have hrc : rMon idx + cMon idx = Finsupp.single i₀ (charPExp p L i₀.val) := by
          dsimp only [rMon, cMon]
          rw [dite_eq_right h0, dite_eq_left h1, dite_eq_right h0, dite_eq_left h1, add_zero]
        rw [hrc, coeff_charPOrbitPoly F p L G hL7]
        have hno : ¬ ∃ e ∈ edgeSet G, Finsupp.single i₀ (charPExp p L i₀.val) =
            Finsupp.single e.1 (neighborRank G e.1 e.2) +
              Finsupp.single e.2 (neighborRank G e.2 e.1) := by
          rintro ⟨e, he, heq⟩
          have hle := hedge_coord_le e he i₀
          have hval := congrFun (congrArg DFunLike.coe heq) i₀
          simp only [Finsupp.single_eq_same] at hval
          have := hDge7 i₀; omega
        rw [ite_eq_right hno, ite_eq_left ⟨i₀, rfl⟩, zero_add]; exact one_ne_zero
      · let e := (eEquiv ⟨idx.val - 2, by omega⟩).1
        have he3 : e ∈ E₃ := (eEquiv ⟨idx.val - 2, by omega⟩).2
        have he_mem : e ∈ edgeSet G := (Finset.mem_filter.mp he3).1
        have hrc : rMon idx + cMon idx =
            Finsupp.single (sEnd e) (neighborRank G (sEnd e) (cEnd e)) +
            Finsupp.single (cEnd e) (neighborRank G (cEnd e) (sEnd e)) := by
          dsimp only [rMon, cMon, e]
          rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h0, dite_eq_right h1]
        rw [hrc, coeff_charPOrbitPoly F p L G hL7]
        have hsum_eq : Finsupp.single (sEnd e) (neighborRank G (sEnd e) (cEnd e)) +
            Finsupp.single (cEnd e) (neighborRank G (cEnd e) (sEnd e)) =
            Finsupp.single e.1 (neighborRank G e.1 e.2) +
              Finsupp.single e.2 (neighborRank G e.2 e.1) := by
          dsimp only [sEnd, cEnd]
          by_cases hs : e.1 ∈ S
          · simp [hs]
          · simp [hs, add_comm]
        have hno_pow : ¬ ∃ j : Fin n,
            Finsupp.single (sEnd e) (neighborRank G (sEnd e) (cEnd e)) +
              Finsupp.single (cEnd e) (neighborRank G (cEnd e) (sEnd e)) =
            Finsupp.single j (charPExp p L j.val) := by
          rintro ⟨j, heq⟩
          rw [hsum_eq] at heq
          have hle := hedge_coord_le e he_mem j
          have hval := congrFun (congrArg DFunLike.coe heq) j
          simp only [Finsupp.single_eq_same] at hval
          have := hDge7 j; omega
        rw [ite_eq_left ⟨e, he_mem, hsum_eq⟩, ite_eq_right hno_pow, add_zero]
        exact one_ne_zero
  have hoff : ∀ a b : Fin (E₃.card + 2), b < a →
      (charPOrbitPoly F p L G).coeff (rMon a + cMon b) = 0 := by
    intro a b hba
    rw [coeff_charPOrbitPoly F p L G hL7]
    have hno_both : ∀ (m : Fin n →₀ ℕ),
        (¬ ∃ e ∈ edgeSet G, m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1)) →
        (¬ ∃ j : Fin n, m = Finsupp.single j (charPExp p L j.val)) →
        (if ∃ e ∈ edgeSet G, m = Finsupp.single e.1 (neighborRank G e.1 e.2) +
            Finsupp.single e.2 (neighborRank G e.2 e.1) then (1 : F) else 0) +
        (if ∃ j : Fin n, m = Finsupp.single j (charPExp p L j.val) then 1 else 0) = 0 := by
      intro m h1 h2; rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    have ha0 : a.val ≠ 0 := by omega
    by_cases ha1 : a.val = 1
    · have hb0 : b.val = 0 := by omega
      have hrc : rMon a + cMon b =
          Finsupp.single i₀ (charPExp p L i₀.val) + Finsupp.single j₀ (charPExp p L j₀.val) := by
        dsimp only [rMon, cMon]; rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_left hb0]
      rw [hrc]
      have hij : i₀ ≠ j₀ := fun h => hj₀_not (h ▸ hi₀)
      refine hno_both _ ?_ (fun ⟨j, heq⟩ =>
        htwo_not_single i₀ j₀ _ _ hij (by have := hDge7 i₀; omega)
          (by have := hDge7 j₀; omega) j _ heq)
      rintro ⟨e, he, heq⟩
      have hle := hedge_coord_le e he i₀
      have hval := congrFun (congrArg DFunLike.coe heq) i₀
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij, add_zero] at hval
      rw [Finsupp.add_apply] at hle
      have := hDge7 i₀; omega
    · set ea := (eEquiv ⟨a.val - 2, by omega⟩).1
      have hea : ea ∈ E₃ := (eEquiv ⟨a.val - 2, by omega⟩).2
      have hra : rMon a = Finsupp.single (sEnd ea) (neighborRank G (sEnd ea) (cEnd ea)) := by
        dsimp only [rMon, ea]; rw [dite_eq_right ha0, dite_eq_right ha1]
      by_cases hb0 : b.val = 0
      · have hcb : cMon b = Finsupp.single j₀ (charPExp p L j₀.val) := by
          dsimp only [cMon]; rw [dite_eq_left hb0]
        rw [hra, hcb]
        have hsj : sEnd ea ≠ j₀ := fun h => hj₀_not (h ▸ hsEnd_mem ea hea)
        refine hno_both _ ?_ (fun ⟨j, heq⟩ =>
          htwo_not_single (sEnd ea) j₀ _ _ hsj (hnr_pos (he_adj ea hea))
            (by have := hDge7 j₀; omega) j _ heq)
        rintro ⟨e, he, heq⟩
        have hle := hedge_coord_le e he j₀
        have hval := congrFun (congrArg DFunLike.coe heq) j₀
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hsj.symm, zero_add] at hval
        rw [Finsupp.add_apply] at hle
        have := hDge7 j₀; omega
      · by_cases hb1 : b.val = 1
        · have hcb : cMon b = 0 := by
            dsimp only [cMon]; rw [dite_eq_right hb0, dite_eq_left hb1]
          rw [hra, hcb, add_zero]
          refine hno_both _ ?_ ?_
          · rintro ⟨e, he, heq⟩
            have hlt := (mem_edgeSet.mp he).1
            have hadj := (mem_edgeSet.mp he).2
            exact htwo_not_single e.1 e.2 _ _ (ne_of_lt hlt) (hnr_pos hadj) (hnr_pos hadj.symm)
              (sEnd ea) _ heq.symm
          · rintro ⟨j, heq⟩
            have hval := congrFun (congrArg DFunLike.coe heq) j
            simp only [Finsupp.single_apply, ↓reduceIte] at hval
            have hle : neighborRank G (sEnd ea) (cEnd ea) ≤ 3 := hnr_le3 (he_adj ea hea)
            have := hDge7 j
            by_cases h : sEnd ea = j
            · rw [ite_eq_left h] at hval; omega
            · rw [ite_eq_right h] at hval; omega
        · set eb := (eEquiv ⟨b.val - 2, by omega⟩).1
          have heb : eb ∈ E₃ := (eEquiv ⟨b.val - 2, by omega⟩).2
          have hcb : cMon b = Finsupp.single (cEnd eb) (neighborRank G (cEnd eb) (sEnd eb)) := by
            dsimp only [cMon, eb]; rw [dite_eq_right hb0, dite_eq_right hb1]
          rw [hra, hcb]
          have hne_sc : sEnd ea ≠ cEnd eb := fun h => hcEnd_not eb heb (h ▸ hsEnd_mem ea hea)
          refine hno_both _ ?_ (fun ⟨j, heq⟩ =>
            htwo_not_single (sEnd ea) (cEnd eb) _ _ hne_sc
              (hnr_pos (he_adj ea hea)) (hnr_pos (he_adj eb heb).symm) j _ heq)
          rintro ⟨e, he, heq⟩
          have he_adj' := (mem_edgeSet.mp he).2
          have h1 : sEnd ea = e.1 ∨ sEnd ea = e.2 := by
            by_contra hc; push Not at hc
            have hval := congrFun (congrArg DFunLike.coe heq) (sEnd ea)
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              ite_eq_right hne_sc.symm, ite_eq_right (Ne.symm hc.1),
              ite_eq_right (Ne.symm hc.2), add_zero] at hval
            have := hnr_pos (he_adj ea hea); omega
          have h2 : cEnd eb = e.1 ∨ cEnd eb = e.2 := by
            by_contra hc; push Not at hc
            have hval := congrFun (congrArg DFunLike.coe heq) (cEnd eb)
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              ite_eq_right hne_sc, ite_eq_right (Ne.symm hc.1),
              ite_eq_right (Ne.symm hc.2), zero_add, add_zero] at hval
            have := hnr_pos (he_adj eb heb).symm; omega
          have hpair_eq : (e.1 = sEnd ea ∧ e.2 = cEnd eb) ∨ (e.1 = cEnd eb ∧ e.2 = sEnd ea) := by
            rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
            · exact absurd (h1a.trans h2a.symm) hne_sc
            · exact Or.inl ⟨h1a.symm, h2b.symm⟩
            · exact Or.inr ⟨h2a.symm, h1b.symm⟩
            · exact absurd (h1b.trans h2b.symm) hne_sc
          have hadj_ab : G.Adj (sEnd ea) (cEnd eb) := by
            rcases hpair_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [← h1', ← h2']; exact he_adj'
            · rw [← h1', ← h2']; exact he_adj'.symm
          have hidx_s : neighborIdx G (sEnd ea) (cEnd ea) = neighborIdx G (sEnd ea) (cEnd eb) := by
            have hval := congrFun (congrArg DFunLike.coe heq) (sEnd ea)
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              ite_eq_right hne_sc.symm, add_zero] at hval
            rcases hpair_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2'] at hval
              simp only [↓reduceIte, ite_eq_right hne_sc.symm, add_zero] at hval
              rw [neighborRank_eq_neighborIdx_add_one G (he_adj ea hea),
                neighborRank_eq_neighborIdx_add_one G hadj_ab] at hval
              omega
            · rw [h1', h2'] at hval
              simp only [↓reduceIte, ite_eq_right hne_sc.symm, zero_add] at hval
              rw [neighborRank_eq_neighborIdx_add_one G (he_adj ea hea),
                neighborRank_eq_neighborIdx_add_one G hadj_ab] at hval
              omega
          have hidx_c : neighborIdx G (cEnd eb) (sEnd eb) = neighborIdx G (cEnd eb) (sEnd ea) := by
            have hval := congrFun (congrArg DFunLike.coe heq) (cEnd eb)
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte,
              ite_eq_right hne_sc, zero_add] at hval
            rcases hpair_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2'] at hval
              simp only [↓reduceIte, ite_eq_right hne_sc, zero_add] at hval
              rw [neighborRank_eq_neighborIdx_add_one G (he_adj eb heb).symm,
                neighborRank_eq_neighborIdx_add_one G hadj_ab.symm] at hval
              omega
            · rw [h1', h2'] at hval
              simp only [↓reduceIte, ite_eq_right hne_sc, add_zero] at hval
              rw [neighborRank_eq_neighborIdx_add_one G (he_adj eb heb).symm,
                neighborRank_eq_neighborIdx_add_one G hadj_ab.symm] at hval
              omega
          have hc_eq : cEnd ea = cEnd eb :=
            neighborIdx_injOn G (sEnd ea) (he_adj ea hea) hadj_ab hidx_s
          have hs_eq : sEnd eb = sEnd ea :=
            neighborIdx_injOn G (cEnd eb) (he_adj eb heb).symm hadj_ab.symm hidx_c
          have hea_eq_eb : ea = eb := by
            have hlta := (mem_edgeSet.mp (Finset.mem_filter.mp hea).1).1
            have hltb := (mem_edgeSet.mp (Finset.mem_filter.mp heb).1).1
            dsimp only [sEnd, cEnd] at hs_eq hc_eq
            by_cases h1' : ea.1 ∈ S <;> by_cases h2' : eb.1 ∈ S
            · simp only [h1', h2', ↓reduceIte] at hs_eq hc_eq
              exact Prod.ext hs_eq.symm hc_eq
            · simp only [h1', h2', ↓reduceIte] at hs_eq hc_eq
              have : eb.2 < eb.1 := by rw [hs_eq, ← hc_eq]; exact hlta
              exact absurd (lt_trans hltb this) (lt_irrefl _)
            · simp only [h1', h2', ↓reduceIte] at hs_eq hc_eq
              have : ea.2 < ea.1 := by rw [← hs_eq, hc_eq]; exact hltb
              exact absurd (lt_trans hlta this) (lt_irrefl _)
            · simp only [h1', h2', ↓reduceIte] at hs_eq hc_eq
              exact Prod.ext hc_eq hs_eq.symm
          have hinj := eEquiv.injective (Subtype.ext hea_eq_eb)
          have hval : a.val - 2 = b.val - 2 := congrArg Fin.val hinj
          omega
  rw [← hE3_card]
  exact card_le_nisanRank_of_upperTriangular (charPOrbitPoly F p L G) S rMon cMon
    hrSupp hcSupp hoff hdiag

/-- **Claim 4.7 (`\label{claim:rank}`, `hardness.tex:123-141`)**: for every subcubic graph `G`
(`Δ(G) ≤ 3`), `7 ≤ p^L - 1`, and every proper nonempty subset `S ⊆ Fin n`,
`nisanRank (charPOrbitPoly F p L G) S = cutSize G S + 2`. -/
theorem nisanRank_charPOrbitPoly (F : Type*) [Field F] {p L n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hL7 : 7 ≤ p ^ L - 1)
    {S : Finset (Fin n)} (hS1 : 1 ≤ S.card) (hSn : S.card ≤ n - 1) :
    nisanRank (charPOrbitPoly F p L G) S = cutSize G S + 2 :=
  le_antisymm (nisanRank_charPOrbitPoly_le F S)
    (nisanRank_charPOrbitPoly_ge F hdeg hL7 hS1 hSn)

/-- Exact ROABP width of `charPOrbitPoly F p L G` for subcubic graphs with `2 ≤ n` and
`7 ≤ p^L - 1`: `roWidth (charPOrbitPoly F p L G) = cutwidth G + 2`. -/
theorem roWidth_charPOrbitPoly (F : Type*) [Field F] {p L n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hL7 : 7 ≤ p ^ L - 1) :
    roWidth (charPOrbitPoly F p L G) = cutwidth G + 2 := by
  have hne : charPOrbitPoly F p L G ≠ 0 := charPOrbitPoly_ne_zero F (by omega) G hL7
  have hord : ∀ σ : Equiv.Perm (Fin n),
      roWidthInOrder σ (charPOrbitPoly F p L G) =
        cutwidthOfOrder G ((finCongr (Fintype.card_fin n)).trans σ) + 2 := by
    intro σ
    let π : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans σ
    rw [roWidthInOrder_eq_sup_nisanRank (by omega) hne σ]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      by_cases hk0 : k.val = 0
      · rw [hk0, prefixSet_zero, nisanRank_empty hne]; omega
      · by_cases hkn : k.val = n
        · rw [hkn, prefixSet_self, nisanRank_univ hne]; omega
        · have hcard : (prefixSet σ k.val).card = k.val :=
            card_prefixSet σ k.val (Nat.le_of_lt_succ k.isLt)
          rw [nisanRank_charPOrbitPoly F hdeg hL7 (by omega) (by omega)]
          have hpref : prefixSet σ k.val = layoutPrefix π k.val := by
            ext x; simp [mem_prefixSet, mem_layoutPrefix, π]
          rw [hpref]
          have hle := cutSize_layoutPrefix_le_cutwidthOfOrder G π (k := k.val)
            (by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ k.isLt)
          exact Nat.add_le_add_right hle 2
    · have hne_u : (Finset.univ : Finset (Fin (Fintype.card (Fin n) + 1))).Nonempty :=
        ⟨0, Finset.mem_univ 0⟩
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne_u
        (fun j : Fin (Fintype.card (Fin n) + 1) => cutSize G (layoutPrefix π j.val))
      have hcw_eq : cutwidthOfOrder G π = cutSize G (layoutPrefix π k.val) := by
        rw [cutwidthOfOrder_eq_sup]; exact hk
      change cutwidthOfOrder G π + 2 ≤ _
      rw [hcw_eq]
      let k1 : Fin (n + 1) := ⟨1, by omega⟩
      by_cases hk0 : k.val = 0
      · rw [hk0, layoutPrefix_zero, cutSize_empty, zero_add]
        have hc1 : (prefixSet σ k1.val).card = 1 := card_prefixSet σ 1 (by omega)
        have hr1 : nisanRank (charPOrbitPoly F p L G) (prefixSet σ k1.val) =
            cutSize G (prefixSet σ k1.val) + 2 :=
          nisanRank_charPOrbitPoly F hdeg hL7 (by omega) (by omega)
        have hle := Finset.le_sup
          (f := fun j : Fin (n + 1) => nisanRank (charPOrbitPoly F p L G) (prefixSet σ j.val))
          (b := k1) (Finset.mem_univ _)
        omega
      · by_cases hkn : k.val = Fintype.card (Fin n)
        · rw [hkn, layoutPrefix_card π, cutSize_univ, zero_add]
          have hc1 : (prefixSet σ k1.val).card = 1 := card_prefixSet σ 1 (by omega)
          have hr1 : nisanRank (charPOrbitPoly F p L G) (prefixSet σ k1.val) =
              cutSize G (prefixSet σ k1.val) + 2 :=
            nisanRank_charPOrbitPoly F hdeg hL7 (by omega) (by omega)
          have hle := Finset.le_sup
            (f := fun j : Fin (n + 1) => nisanRank (charPOrbitPoly F p L G) (prefixSet σ j.val))
            (b := k1) (Finset.mem_univ _)
          omega
        · have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
          have hklt : k.val < n + 1 := by have := k.isLt; omega
          have hkn' : k.val ≠ n := by omega
          let k' : Fin (n + 1) := ⟨k.val, hklt⟩
          have hcard : (prefixSet σ k'.val).card = k.val :=
            card_prefixSet σ k'.val (by omega)
          have hpref : prefixSet σ k'.val = layoutPrefix π k.val := by
            ext x; simp [mem_prefixSet, mem_layoutPrefix, π, k']
          have hrk := nisanRank_charPOrbitPoly F hdeg hL7 (S := prefixSet σ k'.val)
            (by omega) (by omega)
          have hle := Finset.le_sup
            (f := fun j : Fin (n + 1) => nisanRank (charPOrbitPoly F p L G) (prefixSet σ j.val))
            (b := k') (Finset.mem_univ _)
          rw [← hpref]
          omega
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := (cutwidth_le_iff G).mp le_rfl
    let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans π
    have hle : roWidth (charPOrbitPoly F p L G) ≤ roWidthInOrder σ (charPOrbitPoly F p L G) :=
      roWidth_le_roWidthInOrder (by omega) hne σ
    rw [hord σ] at hle
    have hπ_eq : (finCongr (Fintype.card_fin n)).trans σ = π := by
      ext i; simp [σ]
    rw [hπ_eq] at hle
    omega
  · obtain ⟨σ, hσ⟩ := exists_roWidthInOrder_eq_roWidth (by omega) hne
    rw [← hσ, hord σ]
    have hcw := (cutwidth_le_iff G).mpr ⟨(finCongr (Fintype.card_fin n)).trans σ, le_rfl⟩
    omega

/-! ### Lemma 4.8: Non-Monomial Affine Substitutions in Characteristic `p` -/

private theorem totalDegree_affineSubst_X_le {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (i : Fin n) :
    (affineSubst A b (X i : MvPolynomial (Fin n) F)).totalDegree ≤ 1 := by
  rw [affineSubst_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem coeff_eq_zero_of_totalDegree_lt {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} {m : Fin n →₀ ℕ}
    (hlt : f.totalDegree < m.sum fun _ e => e) :
    f.coeff m = 0 := by
  by_contra hnz
  have hle := MvPolynomial.le_totalDegree (mem_support_iff.mpr hnz)
  omega

private theorem coeff_affineForm_pow_two_vars {F : Type*} [Field F] {n : ℕ}
    (row : Fin n → F) (c₀ : F) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) {D s : ℕ} (hs : s ≤ D) :
    (((∑ c : Fin n, C (row c) * (X c : MvPolynomial (Fin n) F)) + C c₀) ^ D).coeff
        (Finsupp.single k₁ s + Finsupp.single k₂ (D - s)) =
      (D.choose s : F) * row k₁ ^ s * row k₂ ^ (D - s) := by
  classical
  set m : Fin n →₀ ℕ := Finsupp.single k₁ s + Finsupp.single k₂ (D - s)
  have hm_deg : (m.sum fun _ e => e) = D := by
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
    have hsum : ∑ x : Fin n, m x = m k₁ + m k₂ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin n))) (fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [m, Ne.symm hx.1, Ne.symm hx.2])]
      exact Finset.sum_pair hne
    rw [hsum]
    simp only [m, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, add_zero, zero_add]
    omega
  let Lhom : MvPolynomial (Fin n) F := ∑ c : Fin n, C (row c) * X c
  have hLhom_deg : Lhom.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  -- Drop the constant term `C c₀` by degree comparison.
  have hdrop_const : ((Lhom + C c₀) ^ D).coeff m = (Lhom ^ D).coeff m := by
    rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single D]
    · simp
    · intro r hr hneD
      have hrlt : r < D := by have := Finset.mem_range.mp hr; omega
      apply coeff_eq_zero_of_totalDegree_lt
      have hdeg : (Lhom ^ r * C c₀ ^ (D - r) * (D.choose r : MvPolynomial (Fin n) F)).totalDegree ≤
          r := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (Lhom ^ r * C c₀ ^ (D - r)).totalDegree ≤ r := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hp := (MvPolynomial.totalDegree_pow Lhom r).trans (Nat.mul_le_mul_left r hLhom_deg)
          have hc : (C c₀ ^ (D - r) : MvPolynomial (Fin n) F).totalDegree = 0 := by
            rw [← map_pow, MvPolynomial.totalDegree_C]
          omega
        have h2 : ((D.choose r : MvPolynomial (Fin n) F)).totalDegree = 0 := by
          rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
        omega
      omega
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h
  rw [hdrop_const]
  -- Split `Lhom = u + rest` where `u = C (row k₁) * X k₁ + C (row k₂) * X k₂` and `rest` uses
  -- only variables outside `{k₁, k₂}`.
  let u : MvPolynomial (Fin n) F := C (row k₁) * X k₁ + C (row k₂) * X k₂
  let rest : MvPolynomial (Fin n) F :=
    ∑ c ∈ Finset.univ.filter (fun c => c ≠ k₁ ∧ c ≠ k₂), C (row c) * X c
  have hLhom_eq : Lhom = u + rest := by
    dsimp only [Lhom, u, rest]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        {k₁, k₂} ∪ Finset.univ.filter (fun c => c ≠ k₁ ∧ c ≠ k₂) := by
      ext c; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and]; tauto
    have hdisj : Disjoint ({k₁, k₂} : Finset (Fin n))
        (Finset.univ.filter (fun c => c ≠ k₁ ∧ c ≠ k₂)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc2
      rcases hc1 with rfl | rfl <;> tauto
    conv_lhs => rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair hne]
  -- Every monomial in `rest * p` has a nonzero exponent outside `{k₁, k₂}`.
  have hrest_coeff : ∀ (p : MvPolynomial (Fin n) F), (rest * p).coeff m = 0 := by
    intro p
    dsimp only [rest]
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' := (Finset.mem_filter.mp hc).2
    rw [mul_assoc, MvPolynomial.coeff_C_mul]
    have hX : ((X c : MvPolynomial (Fin n) F) * p).coeff m = 0 := by
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', ite_eq_right]
      intro hle
      have := hle c
      simp [m, Ne.symm hc'.1, Ne.symm hc'.2] at this
    rw [hX, mul_zero]
  rw [hLhom_eq, add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single D]
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    dsimp only [u]
    rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single s]
    · have hterm : ((C (row k₁) * X k₁) ^ s * (C (row k₂) * X k₂) ^ (D - s) *
          (D.choose s : MvPolynomial (Fin n) F)) =
          monomial m ((D.choose s : F) * row k₁ ^ s * row k₂ ^ (D - s)) := by
        rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← MvPolynomial.C_eq_natCast,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        have h1 : C (row k₁ ^ s) * monomial (Finsupp.single k₁ s) (1 : F) =
            monomial (Finsupp.single k₁ s) (row k₁ ^ s) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        have h2 : C (row k₂ ^ (D - s)) * monomial (Finsupp.single k₂ (D - s)) (1 : F) =
            monomial (Finsupp.single k₂ (D - s)) (row k₂ ^ (D - s)) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_comm _ (C _),
          MvPolynomial.C_mul_monomial]
        congr 1; ring
      rw [hterm, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro t _ hts
      have hterm : ((C (row k₁) * X k₁) ^ t * (C (row k₂) * X k₂) ^ (D - t) *
          (D.choose t : MvPolynomial (Fin n) F)) =
          monomial (Finsupp.single k₁ t + Finsupp.single k₂ (D - t))
            ((D.choose t : F) * row k₁ ^ t * row k₂ ^ (D - t)) := by
        rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← MvPolynomial.C_eq_natCast,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        have h1 : C (row k₁ ^ t) * monomial (Finsupp.single k₁ t) (1 : F) =
            monomial (Finsupp.single k₁ t) (row k₁ ^ t) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        have h2 : C (row k₂ ^ (D - t)) * monomial (Finsupp.single k₂ (D - t)) (1 : F) =
            monomial (Finsupp.single k₂ (D - t)) (row k₂ ^ (D - t)) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_comm _ (C _),
          MvPolynomial.C_mul_monomial]
        congr 1; ring
      rw [hterm, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hval := congrFun (congrArg DFunLike.coe heq) k₁
      simp only [m, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne, add_zero] at hval
      exact hts hval
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) h
  · intro r hr hneD
    have hrlt : r < D := by have := Finset.mem_range.mp hr; omega
    have hpow : rest ^ (D - r) = rest * rest ^ (D - r - 1) := by
      conv_lhs => rw [show D - r = (D - r - 1) + 1 by omega, pow_succ']
    have hrearr : u ^ r * rest ^ (D - r) * (D.choose r : MvPolynomial (Fin n) F) =
        rest * (u ^ r * rest ^ (D - r - 1) * (D.choose r : MvPolynomial (Fin n) F)) := by
      rw [hpow]; ring
    rw [hrearr]
    exact hrest_coeff _
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h

/-- **Lemma 4.8 (`\label{lem:width_char_p}`, `hardness.tex:154-165`)**:
over any field `F` of prime characteristic `p`, for any subcubic graph `G` (`Δ(G) ≤ 3`, `n > 0`),
`7 ≤ M < p^L`, non-monomial `A ∈ GL_n(F)`, arbitrary `b ∈ F^n`, and arbitrary ordering `σ`,
`roWidthInOrder σ (affineSubst A b (charPOrbitPoly F p L G)) ≥ M - 1`. -/
theorem roWidthInOrder_affineSubst_charPOrbitPoly_ge (F : Type*) [Field F] {p L M n : ℕ}
    [Fact p.Prime] [CharP F p] (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hM7 : 7 ≤ M) (hML : M < p ^ L)
    (A : Matrix.GeneralLinearGroup (Fin n) F)
    (hmon : ¬ IsMonomialMatrix (A : Matrix (Fin n) (Fin n) F))
    (b : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    M - 1 ≤ roWidthInOrder σ
      (affineSubst (A : Matrix (Fin n) (Fin n) F) b (charPOrbitPoly F p L G)) := by
  classical
  have hL7 : 7 ≤ p ^ L - 1 := by omega
  have hpPos : 0 < p ^ L := by omega
  have hf_ne : affineSubst (A : Matrix (Fin n) (Fin n) F) b (charPOrbitPoly F p L G) ≠ 0 :=
    affineSubst_ne_zero A b (charPOrbitPoly_ne_zero F hn G hL7)
  -- Pick the largest row index `j` of `A` having at least two nonzero entries.
  let badRows : Finset (Fin n) :=
    Finset.univ.filter fun j =>
      ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧ (A : Matrix _ _ F) j k₁ ≠ 0 ∧ (A : Matrix _ _ F) j k₂ ≠ 0
  have hbad_ne : badRows.Nonempty := by
    obtain ⟨j, k₁, k₂, hne, h1, h2⟩ := exists_row_two_ne_zero_of_not_isMonomialMatrix A hmon
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, k₁, k₂, hne, h1, h2⟩⟩
  let j := badRows.max' hbad_ne
  have hj_mem : j ∈ badRows := Finset.max'_mem badRows hbad_ne
  have hj_max : ∀ l : Fin n, j < l →
      ∀ c₁ c₂ : Fin n, (A : Matrix _ _ F) l c₁ ≠ 0 → (A : Matrix _ _ F) l c₂ ≠ 0 → c₁ = c₂ := by
    intro l hl c₁ c₂ h1 h2
    by_contra hne
    have hl_mem : l ∈ badRows := Finset.mem_filter.mpr ⟨Finset.mem_univ l, c₁, c₂, hne, h1, h2⟩
    have hle := Finset.le_max' badRows l hl_mem
    exact absurd hl (not_lt.mpr hle)
  obtain ⟨k₁', k₂', hne', hk1', hk2'⟩ := (Finset.mem_filter.mp hj_mem).2
  -- Orient `(k₁, k₂)` so `k₁` precedes `k₂` in `σ`.
  obtain ⟨k₁, k₂, hne, hk1, hk2, hord_lt⟩ :
      ∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧ (A : Matrix _ _ F) j k₁ ≠ 0 ∧ (A : Matrix _ _ F) j k₂ ≠ 0 ∧
        (σ.symm k₁).val < (σ.symm k₂).val := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (σ.symm.injective.ne hne')) with h | h
    · exact ⟨k₁', k₂', hne', hk1', hk2', h⟩
    · exact ⟨k₂', k₁', hne'.symm, hk2', hk1', h⟩
  let cutIdx : Fin (n + 1) := ⟨(σ.symm k₁).val + 1, by have := (σ.symm k₁).isLt; omega⟩
  let S : Finset (Fin n) := prefixSet σ cutIdx.val
  have hk1S : k₁ ∈ S := by simp [S, cutIdx]
  have hk2S : k₂ ∉ S := by simp [S, cutIdx]; omega
  set D := charPExp p L j.val
  have hMD : M ≤ D := by unfold D charPExp; omega
  let rMon : Fin (M - 1) → Fin n →₀ ℕ := fun i => Finsupp.single k₁ (i.val + 1)
  let cMon : Fin (M - 1) → Fin n →₀ ℕ := fun t => Finsupp.single k₂ (D - (t.val + 1))
  have hrSupp : ∀ i x, x ∉ S → rMon i x = 0 := fun i x hx =>
    Finsupp.single_eq_of_ne fun h => hx (h ▸ hk1S)
  have hcSupp : ∀ t x, x ∈ S → cMon t x = 0 := fun t x hx =>
    Finsupp.single_eq_of_ne fun h => hk2S (h ▸ hx)
  -- Helper: compute the coefficient of `rMon i + cMon t` for `t ≤ i`.
  have hcoeff_main : ∀ (i t : Fin (M - 1)), t ≤ i →
      (affineSubst (A : Matrix _ _ F) b (charPOrbitPoly F p L G)).coeff (rMon i + cMon t) =
        (affineSubst (A : Matrix _ _ F) b ((X j : MvPolynomial (Fin n) F) ^ D)).coeff
          (rMon i + cMon t) := by
    intro i t hti
    set m := rMon i + cMon t
    have hm_k1 : m k₁ = i.val + 1 := by
      simp [m, rMon, cMon, Finsupp.single_eq_of_ne hne]
    have hm_k2 : m k₂ = D - (t.val + 1) := by
      simp [m, rMon, cMon, Finsupp.single_eq_of_ne hne.symm]
    have hm_deg : (m.sum fun _ e => e) = D + (i.val - t.val) := by
      rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
      have hsum : ∑ x : Fin n, m x = m k₁ + m k₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin n))) (fun x _ hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [m, rMon, cMon, Ne.symm hx.1, Ne.symm hx.2])]
        exact Finset.sum_pair hne
      rw [hsum, hm_k1, hm_k2]
      have h1 : t.val + 1 ≤ D := by have := t.isLt; omega
      have h2 : t.val ≤ i.val := hti
      omega
    have hD_le_m : D ≤ m.sum fun _ e => e := by omega
    unfold charPOrbitPoly
    simp only [map_add, map_sum, map_mul, map_pow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_sum]
    have hedges0 : (∑ e ∈ edgeSet G,
        (affineSubst (A : Matrix _ _ F) b (X e.1) ^ neighborRank G e.1 e.2 *
          affineSubst (A : Matrix _ _ F) b (X e.2) ^ neighborRank G e.2 e.1).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hr1 : neighborRank G e.1 e.2 ≤ 3 :=
        (neighborRank_le_degree G e.1 e.2).trans (hdeg e.1)
      have hr2 : neighborRank G e.2 e.1 ≤ 3 :=
        (neighborRank_le_degree G e.2 e.1).trans (hdeg e.2)
      apply coeff_eq_zero_of_totalDegree_lt
      have hd1 := (MvPolynomial.totalDegree_pow _ (neighborRank G e.1 e.2)).trans
        (Nat.mul_le_mul_left _ (totalDegree_affineSubst_X_le (A : Matrix _ _ F) b e.1))
      have hd2 := (MvPolynomial.totalDegree_pow _ (neighborRank G e.2 e.1)).trans
        (Nat.mul_le_mul_left _ (totalDegree_affineSubst_X_le (A : Matrix _ _ F) b e.2))
      have hdm := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd1 hd2)
      omega
    rw [hedges0, zero_add, Finset.sum_eq_single j]
    · intro l _ hlj
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · -- `l < j`: total degree `≤ D_l < D ≤ deg(m)`.
        apply coeff_eq_zero_of_totalDegree_lt
        have hDl : charPExp p L l.val < D := by
          unfold D charPExp
          have : l.val * p ^ L < j.val * p ^ L := Nat.mul_lt_mul_of_pos_right hlt hpPos
          omega
        have hdeg_l := (MvPolynomial.totalDegree_pow _ (charPExp p L l.val)).trans
          (Nat.mul_le_mul_left _ (totalDegree_affineSubst_X_le (A : Matrix _ _ F) b l))
        omega
      · -- `j < l`: row `l` has at most one nonzero entry `c₀`, so `(ℓ_l)^{D_l}` uses `≤ 1` var.
        have hsupp1 : ∃ c₀ : Fin n,
            affineSubst (A : Matrix _ _ F) b (X l) ^ charPExp p L l.val ∈
              supported F ({c₀} : Set (Fin n)) := by
          by_cases hex : ∃ c₀ : Fin n, (A : Matrix _ _ F) l c₀ ≠ 0
          · obtain ⟨c₀, hc₀⟩ := hex
            refine ⟨c₀, Subalgebra.pow_mem _ ?_ _⟩
            rw [affineSubst_X]
            refine Subalgebra.add_mem _ ?_ (mem_supported.mpr (by simp))
            rw [Finset.sum_eq_single c₀]
            · exact Subalgebra.mul_mem _ (mem_supported.mpr (by simp))
                (MvPolynomial.X_mem_supported.mpr (Set.mem_singleton c₀))
            · intro c _ hne_c
              have hc0 : (A : Matrix _ _ F) l c = 0 := by
                by_contra hnz; exact hne_c (hj_max l hgt c c₀ hnz hc₀)
              simp [hc0]
            · intro h; exact absurd (Finset.mem_univ c₀) h
          · push Not at hex
            refine ⟨⟨0, hn⟩, Subalgebra.pow_mem _ ?_ _⟩
            rw [affineSubst_X]
            have h0 : (∑ c : Fin n, C ((A : Matrix _ _ F) l c) * X c) = 0 :=
              Finset.sum_eq_zero fun c _ => by simp [hex c]
            rw [h0, zero_add]
            exact mem_supported.mpr (by simp)
        obtain ⟨c₀, hc₀⟩ := hsupp1
        by_contra hnz
        have hvars : ∀ x : Fin n, m x ≠ 0 → x = c₀ := fun x hx => by
          have hmem := mem_supported.mp hc₀ (Finset.mem_coe.mpr
            ((mem_vars_iff_mem_support x).mpr
              ⟨m, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hx⟩))
          exact Set.mem_singleton_iff.mp hmem
        have hk1_eq : k₁ = c₀ := hvars k₁ (by omega)
        have hk2_eq : k₂ = c₀ := hvars k₂ (by have := t.isLt; omega)
        exact hne (hk1_eq.trans hk2_eq.symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hupper : ∀ i t : Fin (M - 1), t < i →
      (affineSubst (A : Matrix _ _ F) b (charPOrbitPoly F p L G)).coeff (rMon i + cMon t) = 0 := by
    intro i t hti
    rw [hcoeff_main i t (le_of_lt hti), map_pow]
    apply coeff_eq_zero_of_totalDegree_lt
    have hdeg_j := (MvPolynomial.totalDegree_pow _ D).trans
      (Nat.mul_le_mul_left _ (totalDegree_affineSubst_X_le (A : Matrix _ _ F) b j))
    set m := rMon i + cMon t
    have hm_deg : (m.sum fun _ e => e) = D + (i.val - t.val) := by
      rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)]
      have hsum : ∑ x : Fin n, m x = m k₁ + m k₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin n))) (fun x _ hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [m, rMon, cMon, Ne.symm hx.1, Ne.symm hx.2])]
        exact Finset.sum_pair hne
      rw [hsum]
      simp only [m, rMon, cMon, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, add_zero, zero_add]
      have h1 : t.val + 1 ≤ D := by have := t.isLt; omega
      have h2 : t.val < i.val := hti
      omega
    have : t.val < i.val := hti
    omega
  have hdiag : ∀ i : Fin (M - 1),
      (affineSubst (A : Matrix _ _ F) b (charPOrbitPoly F p L G)).coeff (rMon i + cMon i) ≠ 0 := by
    intro i
    rw [hcoeff_main i i le_rfl, map_pow, affineSubst_X]
    have his : i.val + 1 ≤ D := by have := i.isLt; omega
    have hilt : i.val + 1 < p ^ L := by have := i.isLt; omega
    dsimp only [rMon, cMon]
    rw [coeff_affineForm_pow_two_vars (fun c => (A : Matrix _ _ F) j c) (b j) hne his]
    exact mul_ne_zero
      (mul_ne_zero (choose_charPExp_cast_ne_zero F hilt) (pow_ne_zero _ hk1))
      (pow_ne_zero _ hk2)
  exact (card_le_nisanRank_of_upperTriangular _ S rMon cMon hrSupp hcSupp hupper hdiag).trans
    (nisanRank_le_roWidthInOrder hn hf_ne σ cutIdx)

end LucasAndCharPPoly

end Papers.arxiv_2509_13238
