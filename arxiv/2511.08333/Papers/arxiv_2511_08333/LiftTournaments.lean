module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333,
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.Defs
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2511_08333.AlmostTransitive
import Papers.arxiv_2511_08333.AlmostTransitivePower
import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.TournamentJoins

/-!
# Construction of Lift Tournaments of Types I and II

Formalization of Section 6.5 (`pro:polySum`, `pro:tournyP`, `lem:Tt1ffp1`,
`lem:inductiveTLiftConst`, and `lem:Tt2`) of `arXiv:2511.08333v1` under standard Lean axioms,
together with isomorphism invariance and existence on `Fin n` for lift tournaments of types I and
II, and the genuine-carrier counterexample showing `pro:polySum` requires ascending polynomial
coefficients.

## Main declarations

- `Papers.«arxiv-2511.08333».isLiftTournamentTypeI_of_iso`,
  `Papers.«arxiv-2511.08333».isLiftTournamentTypeII_of_iso`: invariance of lift-tournament
  properties under digraph isomorphism.
- `Papers.«arxiv-2511.08333».ratModTwoPow_polySum`,
  `Papers.«arxiv-2511.08333».pro_polySum_descending_counterexample`: repaired ascending-coefficient
  polynomial congruence (`\label{pro:polySum}`) and descending-coefficient counterexample.
- `Papers.«arxiv-2511.08333».knuth_finite_difference_pow`,
  `Papers.«arxiv-2511.08333».exists_almostTransitiveJoin_powerSum_modEq`: Knuth finite-difference
  identity and almost-transitive join power-sum congruence (`\label{pro:tournyP}`).
- `Papers.«arxiv-2511.08333».exists_almostTransitiveJoin_liftTournamentTypeI_succ`,
  `Papers.«arxiv-2511.08333».isLiftTournamentTypeI_two_copies`,
  `Papers.«arxiv-2511.08333».exists_liftTournamentTypeI`: constructions and existence of
  $(e, f)$-lift tournaments of type I (`\label{lem:Tt1ffp1}`, `\label{lem:inductiveTLiftConst}`).
- `Papers.«arxiv-2511.08333».exists_almostTransitiveJoin_liftTournamentTypeII`,
  `Papers.«arxiv-2511.08333».exists_liftTournamentTypeII`: construction and existence of $e$-lift
  tournaments of type II for even $e \ge 6$ (`\label{lem:Tt2}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L1436-1448` (`\label{pro:polySum}`): `ratModTwoPow_polySum` (and
    `pro_polySum_descending_counterexample`).
  - `L1453-1504` (`\label{pro:tournyP}`): `knuth_finite_difference_pow`,
    `exists_almostTransitiveJoin_powerSum_modEq`.
  - `L1508-1528` (`\label{lem:Tt1ffp1}`): `exists_almostTransitiveJoin_liftTournamentTypeI_succ`.
  - `L1532-1542` (`\label{lem:inductiveTLiftConst}`): `isLiftTournamentTypeI_two_copies`,
    `exists_liftTournamentTypeI`.
  - `L1547-1616` (`\label{lem:Tt2}`): `exists_almostTransitiveJoin_liftTournamentTypeII`,
    `exists_liftTournamentTypeII`.

## Formalization notes

- `pro:polySum` (`paper.tex:1438, 1446`) writes $f$ for $e$ and uses $\mathsf{c}_t(p)$ for the
  ascending coefficient `[x^t] p(x)` (`p.coeff t`); `pro_polySum_descending_counterexample` refutes
  the literal descending `polyTopCoeff` formula at $e = 4, m = 2, p(x) = x$.
- `lem:inductiveTLiftConst` (`paper.tex:1541`) writes modulo $2^{e-k}$ instead of $2^{e+1-k}$ in
  its proof prose, and `lem:Tt2` (`paper.tex:1572, 1599`) writes $+1$ in place of $-1$ modulo
  $2^e$; both statements hold as stated.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Local $2$-adic, binomial, and digraph-isomorphism helpers -/

private lemma twoAdicValRat_intCast_ge_iff (z : ℤ) (e : ℕ) :
    ((e : ℤ) : WithTop ℤ) ≤ twoAdicValRat (z : ℚ) ↔ (2 : ℤ) ^ e ∣ z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hz : z = 0
  · subst hz; simp
  · rw [twoAdicValRat_of_ne_zero (Int.cast_ne_zero.mpr hz), WithTop.coe_le_coe,
      padicValRat.of_int, Int.ofNat_le]
    simpa [hz] using (padicValInt_dvd_iff (p := 2) e z).symm

private lemma ratModTwoPow_intCast_iff (z₁ z₂ : ℤ) (e : ℕ) :
    RatModTwoPow (z₁ : ℚ) (z₂ : ℚ) e ↔ z₁ ≡ z₂ [ZMOD (2 : ℤ) ^ e] := by
  rw [ratModTwoPow_def, show (z₁ : ℚ) - (z₂ : ℚ) = ((z₁ - z₂ : ℤ) : ℚ) by push_cast; ring,
    twoAdicValRat_intCast_ge_iff, Int.modEq_iff_dvd, dvd_sub_comm]

private lemma twoAdicValRat_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : WithTop ℤ)
    (hf : ∀ i ∈ s, b ≤ twoAdicValRat (f i)) :
    b ≤ twoAdicValRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (le_min (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))).trans (min_le_twoAdicValRat_add _ _)

private lemma modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private lemma padicValNat_two_factorial_mono {a b : ℕ} (hab : a ≤ b) :
    padicValNat 2 a.factorial ≤ padicValNat 2 b.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero b)).mp
    (dvd_trans (pow_multiplicity_dvd 2 a.factorial) (Nat.factorial_dvd_factorial hab))

private lemma padicValNat_two_factorial_succ (k : ℕ) :
    padicValNat 2 (k + 1).factorial = padicValNat 2 k.factorial + padicValNat 2 (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorial_succ, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), Nat.succ_eq_add_one]
  omega

private lemma exists_odd_factor_two (n : ℕ) (hn : n ≠ 0) :
    ∃ q : ℕ, n = 2 ^ padicValNat 2 n * q ∧ ¬ 2 ∣ q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ordCompl[2] n, ?_, Nat.not_dvd_ordCompl Nat.prime_two hn⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

private lemma two_pow_dvd_of_two_pow_mul_dvd {k : ℕ} {q z : ℤ} (hq : ¬ (2 : ℤ) ∣ q) (s : ℕ)
    (h : (2 : ℤ) ^ (s + k) ∣ (2 : ℤ) ^ s * (q * z)) :
    (2 : ℤ) ^ k ∣ z := by
  rw [pow_add] at h
  have h1 : (2 : ℤ) ^ k ∣ q * z :=
    (mul_dvd_mul_iff_left (pow_ne_zero s (by norm_num : (2 : ℤ) ≠ 0))).mp h
  exact (Int.prime_two.coprime_iff_not_dvd.mpr hq).pow_left.dvd_of_dvd_mul_left h1

private lemma nat_dvd_descFactorial (n r : ℕ) (hr : 1 ≤ r) : n ∣ n.descFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · rw [Nat.descFactorial_succ]
      exact dvd_mul_of_dvd_right (ih (Nat.pos_of_ne_zero hr0)) _

private lemma two_pow_dvd_choose_of_dvd {n r e m : ℕ} (hr1 : 1 ≤ r)
    (hm : e + padicValNat 2 r.factorial ≤ m) (hdvd : (2 : ℤ) ^ m ∣ (n : ℤ)) :
    (2 : ℤ) ^ e ∣ (n.choose r : ℤ) := by
  have hn_dvd : (n : ℤ) ∣ (r.factorial : ℤ) * (n.choose r : ℤ) := by
    have hnat : n ∣ r.factorial * n.choose r := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact nat_dvd_descFactorial n r hr1
    exact_mod_cast hnat
  have hm_dvd : (2 : ℤ) ^ (padicValNat 2 r.factorial + e) ∣
      (r.factorial : ℤ) * (n.choose r : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (dvd_trans hdvd hn_dvd)
  rcases exists_odd_factor_two r.factorial (Nat.factorial_ne_zero r) with ⟨q, hq_eq, hq_odd⟩
  have hqZ : (r.factorial : ℤ) = (2 : ℤ) ^ padicValNat 2 r.factorial * (q : ℤ) := by
    exact_mod_cast hq_eq
  rw [hqZ, mul_assoc] at hm_dvd
  exact two_pow_dvd_of_two_pow_mul_dvd (by exact_mod_cast hq_odd) _ hm_dvd

private lemma two_pow_dvd_sub_of_newton_modEq {p : ℤ[X]} {e M K : ℕ} (he : 1 ≤ e)
    (hKM : K + padicValNat 2 e.factorial ≤ M) (z c : ℤ)
    (hnew : intPolyPowerSum p e ≡
      -(e : ℤ) * z [ZMOD (2 : ℤ) ^ (M - padicValNat 2 (e - 1).factorial)])
    (hpow : intPolyPowerSum p e ≡ -(e : ℤ) * c [ZMOD (2 : ℤ) ^ M]) :
    (2 : ℤ) ^ K ∣ z - c := by
  have hcon : -(e : ℤ) * z ≡ -(e : ℤ) * c
      [ZMOD (2 : ℤ) ^ (M - padicValNat 2 (e - 1).factorial)] :=
    hnew.symm.trans (hpow.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.sub_le _ _)))
  have hdvd_mul : (2 : ℤ) ^ (M - padicValNat 2 (e - 1).factorial) ∣ (e : ℤ) * (z - c) := by
    have h1 := Int.modEq_iff_dvd.mp hcon
    rwa [show -(e : ℤ) * c - -(e : ℤ) * z = (e : ℤ) * (z - c) by ring] at h1
  rcases exists_odd_factor_two e (by omega) with ⟨q, hq_eq, hq_odd⟩
  have hqZ : (e : ℤ) = (2 : ℤ) ^ padicValNat 2 e * (q : ℤ) := by exact_mod_cast hq_eq
  have hfac_split : padicValNat 2 e.factorial =
      padicValNat 2 (e - 1).factorial + padicValNat 2 e := by
    have he_eq : e = (e - 1) + 1 := by omega
    conv_lhs => rw [he_eq]
    rw [padicValNat_two_factorial_succ (e - 1), ← he_eq]
  rw [hqZ, mul_assoc] at hdvd_mul
  exact two_pow_dvd_of_two_pow_mul_dvd (by exact_mod_cast hq_odd) (padicValNat 2 e)
    (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_mul)

private lemma polyTopCoeff_charpoly_adjMatrix_one_of_isLoopless {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless) :
    polyTopCoeff (D.adjMatrix ℤ).charpoly 1 = 0 := by
  let A := D.adjMatrix ℤ
  have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic A) (le_refl 1)
  have htr : intPolyPowerSum A.charpoly 1 = 0 := by
    rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
    change ∑ v : V, A v v = 0
    exact sum_eq_zero fun v _ ↦ Digraph.adjMatrix_apply_of_not_adj (hD v)
  rw [htr, show Icc 1 (1 - 1) = ∅ by simp, sum_empty, zero_add, Nat.cast_one, one_mul] at hnew
  linarith

private lemma reindex_adjMatrix_of_digraphIso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) :
    Matrix.reindex φ.toEquiv φ.toEquiv (D₁.adjMatrix ℤ) = D₂.adjMatrix ℤ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    Digraph.adjMatrix_apply]
  have hadj : D₁.Adj (φ.symm u) (φ.symm v) ↔ D₂.Adj u v := φ.symm.map_rel_iff
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hadj.mp h1) h2
  · exact absurd (hadj.mpr h2) h1
  · rfl

private noncomputable def digraphOnFin {V : Type*} [Fintype V] (D : Digraph V) :
    Digraph (Fin (Fintype.card V)) :=
  let φ := Fintype.equivFin V
  ⟨fun u v ↦ D.Adj (φ.symm u) (φ.symm v)⟩

private noncomputable def digraphIsoFin {V : Type*} [Fintype V] (D : Digraph V) :
    D.Iso (digraphOnFin D) where
  toEquiv := Fintype.equivFin V
  map_rel_iff' := fun {u v} ↦ by simp [digraphOnFin]

/-- Digraph isomorphisms preserve `IsLiftTournamentTypeI`. -/
theorem isLiftTournamentTypeI_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    {e f : ℕ} (hD₁ : IsLiftTournamentTypeI D₁ e f) :
    IsLiftTournamentTypeI D₂ e f := by
  rw [isLiftTournamentTypeI_def] at hD₁ ⊢
  have hchar : (D₂.adjMatrix ℤ).charpoly = (D₁.adjMatrix ℤ).charpoly := by
    rw [← reindex_adjMatrix_of_digraphIso φ, Matrix.charpoly_reindex]
  have hwalk : ∀ k, walkSum (D₂.adjMatrix ℤ) k = walkSum (D₁.adjMatrix ℤ) k := fun k ↦ by
    rw [← reindex_adjMatrix_of_digraphIso φ, walkSum_reindex]
  rcases hD₁ with ⟨ht, hf1, hfe, h1a, h1b⟩
  exact ⟨φ.isTournament_iff.mp ht, hf1, hfe, fun k hk ↦ by rw [hwalk k]; exact h1a k hk,
    fun k hk ↦ by rw [hchar]; exact h1b k hk⟩

/-- Digraph isomorphisms preserve `IsLiftTournamentTypeII`. -/
theorem isLiftTournamentTypeII_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    {e : ℕ} (hD₁ : IsLiftTournamentTypeII D₁ e) :
    IsLiftTournamentTypeII D₂ e := by
  rw [isLiftTournamentTypeII_def] at hD₁ ⊢
  have hchar : (D₂.adjMatrix ℤ).charpoly = (D₁.adjMatrix ℤ).charpoly := by
    rw [← reindex_adjMatrix_of_digraphIso φ, Matrix.charpoly_reindex]
  have hwalk : ∀ k, walkSum (D₂.adjMatrix ℤ) k = walkSum (D₁.adjMatrix ℤ) k := fun k ↦ by
    rw [← reindex_adjMatrix_of_digraphIso φ, walkSum_reindex]
  rcases hD₁ with ⟨ht, he2, h2a, h2b1, h2b2, h2c⟩
  exact ⟨φ.isTournament_iff.mp ht, he2, fun k hk ↦ by rw [hwalk k]; exact h2a k hk,
    by rw [hwalk (e - 2)]; exact h2b1, by rw [hwalk (e - 1)]; exact h2b2,
    fun k hk1 hk2 ↦ by rw [hchar]; exact h2c k hk1 hk2⟩

/-- Digraph isomorphisms preserve and reflect `IsLiftTournamentTypeI`. -/
theorem isLiftTournamentTypeI_iff_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    (e f : ℕ) :
    IsLiftTournamentTypeI D₁ e f ↔ IsLiftTournamentTypeI D₂ e f :=
  ⟨isLiftTournamentTypeI_of_iso φ, isLiftTournamentTypeI_of_iso φ.symm⟩

/-- Digraph isomorphisms preserve and reflect `IsLiftTournamentTypeII`. -/
theorem isLiftTournamentTypeII_iff_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂)
    (e : ℕ) :
    IsLiftTournamentTypeII D₁ e ↔ IsLiftTournamentTypeII D₂ e :=
  ⟨isLiftTournamentTypeII_of_iso φ, isLiftTournamentTypeII_of_iso φ.symm⟩

/-! ### Proposition (`pro:polySum`): Polynomial Congruence and Counterexample -/

/-- Repaired Proposition (`\label{pro:polySum}`, `paper.tex:1436-1448`): if
$\sum_{i=0}^{e-2} a_i i^t \equiv c_t \pmod{2^m}$ for all $0 \le t \le e - 2$, then for every
$p \in \mathbb{Q}[X]$ of degree at most $e - 2$ with coefficient $2$-adic valuation at least
$v \ge -m$, $\sum_{i=0}^{e-2} a_i p(i) \equiv \sum_{t=0}^{e-2} [x^t]p \cdot c_t \pmod{2^{m+v}}$
using ascending coefficients `p.coeff t`. -/
theorem ratModTwoPow_polySum {e m : ℕ} (he : 2 ≤ e) (a : Fin (e - 1) → ℕ) (c : ℕ → ℤ)
    (p : ℚ[X]) (hp : p.natDegree ≤ e - 2) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ polyMinTwoVal p) (_hvm : -(m : ℤ) ≤ v)
    (hcongr : ∀ t ∈ range (e - 1),
      (∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) ≡ c t [ZMOD (2 : ℤ) ^ m]) :
    RatModTwoPow
      (∑ i : Fin (e - 1), (a i : ℚ) * p.eval (i : ℚ))
      (∑ t ∈ range (e - 1), p.coeff t * (c t : ℚ))
      ((m : ℤ) + v) := by
  have heval :
      (∑ i : Fin (e - 1), (a i : ℚ) * p.eval (i : ℚ)) -
        (∑ t ∈ range (e - 1), p.coeff t * (c t : ℚ)) =
      ∑ t ∈ range (e - 1),
        p.coeff t * (((∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) - c t : ℤ) : ℚ) := by
    have hp_sum : ∀ i : Fin (e - 1),
        p.eval (i : ℚ) = ∑ t ∈ range (e - 1), p.coeff t * (i : ℚ) ^ t := fun i ↦
      Polynomial.eval_eq_sum_range' (by omega : p.natDegree < e - 1) (i : ℚ)
    simp_rw [hp_sum, mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    have hmul :
        (∑ i : Fin (e - 1), (a i : ℚ) * (p.coeff t * (i : ℚ) ^ t)) =
          p.coeff t * ∑ i : Fin (e - 1), (a i : ℚ) * (i : ℚ) ^ t := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [hmul, ← mul_sub]
    congr 1
    push_cast
    rfl
  rw [ratModTwoPow_def, heval]
  refine twoAdicValRat_sum_ge _ _ _ fun t ht ↦ ?_
  have hpt : (v : WithTop ℤ) ≤ twoAdicValRat (p.coeff t) := hv.trans (polyMinTwoVal_le_coeff p t)
  have hdvd : (2 : ℤ) ^ m ∣ (∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) - c t :=
    Int.modEq_iff_dvd.mp (hcongr t ht).symm
  have hct : ((m : ℤ) : WithTop ℤ) ≤
      twoAdicValRat (((∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) - c t : ℤ) : ℚ) :=
    (twoAdicValRat_intCast_ge_iff _ m).mpr hdvd
  rw [twoAdicValRat_mul, WithTop.coe_add]
  calc
    ((m : ℤ) : WithTop ℤ) + (v : WithTop ℤ) = (v : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) :=
      add_comm _ _
    _ ≤ twoAdicValRat (p.coeff t) +
        twoAdicValRat (((∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) - c t : ℤ) : ℚ) :=
      add_le_add hpt hct

/-- Genuine-carrier counterexample showing that `\label{pro:polySum}` fails if $\mathsf{c}_t(p)$
is interpreted as the descending coefficient `polyTopCoeff p t`: for $e = 4$, $m = 2$,
$a = (0, 0, 1)$, $c_t = 2^t$, and $p(x) = x$, the ascending sum congruence holds with
$\nu_{\min}(x) = 0 \ge -2$, yet $\sum a_i p(i) = 2 \not\equiv 1 = \sum \mathsf{c}_t(x) c_t
\pmod{2^{2+0}}$. -/
theorem pro_polySum_descending_counterexample :
    let e : ℕ := 4
    let m : ℕ := 2
    let a : Fin (e - 1) → ℕ := ![0, 0, 1]
    let c : ℕ → ℤ := fun t ↦ (2 : ℤ) ^ t
    let p : ℚ[X] := X
    2 ≤ e ∧ p.natDegree ≤ e - 2 ∧
      (-((m : ℤ)) : WithTop ℤ) ≤ polyMinTwoVal p ∧
      (∀ t ∈ range (e - 1),
        (∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) ≡ c t [ZMOD (2 : ℤ) ^ m]) ∧
      polyMinTwoVal p = (0 : WithTop ℤ) ∧
      ∑ i : Fin (e - 1), (a i : ℚ) * p.eval (i : ℚ) = 2 ∧
      ∑ t ∈ range (e - 1), polyTopCoeff p t * (c t : ℚ) = 1 ∧
      ¬ RatModTwoPow
          (∑ i : Fin (e - 1), (a i : ℚ) * p.eval (i : ℚ))
          (∑ t ∈ range (e - 1), polyTopCoeff p t * (c t : ℚ))
          ((m : ℤ) + 0) := by
  intro e m a c p
  have hdeg : p.natDegree = 1 := by simp [p]
  have hmin : polyMinTwoVal p = (0 : WithTop ℤ) := by
    rw [polyMinTwoVal_def, hdeg, show range (1 + 1) = ({0, 1} : Finset ℕ) by decide,
      Finset.inf_insert, Finset.inf_singleton]
    have hc0 : polyTopCoeff p 0 = 1 := by simp [p]
    have hc1 : polyTopCoeff p 1 = 0 := by simp [p, polyTopCoeff_of_le]
    rw [hc0, hc1, twoAdicValRat_zero, min_top_right, twoAdicValRat_of_ne_zero one_ne_zero]
    simp
  have hlhs : ∑ i : Fin (e - 1), (a i : ℚ) * p.eval (i : ℚ) = 2 := by
    dsimp only [e, a, p]
    rw [Fin.sum_univ_three]
    simp
  have hrhs : ∑ t ∈ range (e - 1), polyTopCoeff p t * (c t : ℚ) = 1 := by
    dsimp only [e, c, p]
    rw [show range (4 - 1) = ({0, 1, 2} : Finset ℕ) by decide, sum_insert (by decide),
      sum_pair (by decide)]
    have hc0 : polyTopCoeff (X : ℚ[X]) 0 = 1 := by simp
    have hc1 : polyTopCoeff (X : ℚ[X]) 1 = 0 := by simp [polyTopCoeff_of_le]
    have hc2 : polyTopCoeff (X : ℚ[X]) 2 = 0 :=
      polyTopCoeff_of_gt (by simp)
    rw [hc0, hc1, hc2]
    norm_num
  refine ⟨by decide, by rw [hdeg]; decide, ?_, ?_, hmin, hlhs, hrhs, ?_⟩
  · rw [hmin]; exact WithTop.coe_le_coe.mpr (by decide)
  · intro t ht
    rw [show range (4 - 1) = ({0, 1, 2} : Finset ℕ) by decide, mem_insert, mem_insert,
      mem_singleton] at ht
    dsimp only [e, m, a, c]
    rcases ht with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;> simp
  · rw [hlhs, hrhs, ratModTwoPow_def, show (2 : ℚ) - 1 = 1 by norm_num,
      twoAdicValRat_of_ne_zero one_ne_zero, padicValRat.one]
    norm_num

/-! ### Knuth Identity and Proposition (`pro:tournyP`) -/

/-- Knuth finite-difference identity: $\sum_{i=0}^N (-1)^{N-i} \binom{N}{i} i^t$ equals
$N!$ if $t = N$ and $0$ if $0 \le t < N$. -/
theorem knuth_finite_difference_pow (N t : ℕ) (ht : t ≤ N) :
    ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (i : ℤ) ^ t =
      if t = N then (N.factorial : ℤ) else 0 := by
  induction N generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp
  | succ N ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hbin :
          (∑ i ∈ range (N + 2),
              (-1 : ℤ) ^ (N + 1 - i) * ((N + 1).choose i : ℤ) * (i : ℤ) ^ 0) =
            (1 + (-1 : ℤ)) ^ (N + 1) := by
        rw [add_pow]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [pow_zero, mul_one]
        ring
      rw [hbin]
      simp
    · rw [sum_range_succ']
      have h0 : (-1 : ℤ) ^ (N + 1 - 0) * ((N + 1).choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ t = 0 := by
        simp [zero_pow ht0]
      rw [h0, add_zero]
      have h1 :
          (∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N + 1 - (i + 1)) * ((N + 1).choose (i + 1) : ℤ) *
              ((i + 1 : ℕ) : ℤ) ^ t) =
            (∑ i ∈ range (N + 1),
              (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * ((i : ℤ) + 1) ^ t) +
              ∑ i ∈ range (N + 1),
                (-1 : ℤ) ^ (N - i) * (N.choose (i + 1) : ℤ) * ((i : ℤ) + 1) ^ t := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [show N + 1 - (i + 1) = N - i by omega, Nat.choose_succ_succ, Nat.cast_add,
          Nat.cast_add, Nat.cast_one]
        ring
      have h2 :
          (∑ i ∈ range (N + 1),
              (-1 : ℤ) ^ (N - i) * (N.choose (i + 1) : ℤ) * ((i : ℤ) + 1) ^ t) =
            -(∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (i : ℤ) ^ t) := by
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        conv_rhs => rw [sum_range_succ']
        have hz : (-1 : ℤ) ^ (N - 0) * (N.choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ t = 0 := by
          simp [zero_pow ht0]
        rw [hz, add_zero, ← sum_neg_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_range] at hi
        rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ]
        push_cast
        ring
      have hdiff :
          (∑ i ∈ range (N + 1),
              (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (((i : ℤ) + 1) ^ t - (i : ℤ) ^ t)) =
            ∑ s ∈ range t, (t.choose s : ℤ) *
              ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (i : ℤ) ^ s := by
        have hpow : ∀ i : ℕ,
            ((i : ℤ) + 1) ^ t - (i : ℤ) ^ t = ∑ s ∈ range t, (t.choose s : ℤ) * (i : ℤ) ^ s :=
          fun i ↦ by
            rw [add_pow, sum_range_succ]
            simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
            exact sum_congr rfl fun s _ ↦ by ring
        calc
          (∑ i ∈ range (N + 1),
              (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (((i : ℤ) + 1) ^ t - (i : ℤ) ^ t))
              = ∑ i ∈ range (N + 1),
                  ∑ s ∈ range t, (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) *
                    ((t.choose s : ℤ) * (i : ℤ) ^ s) :=
                  sum_congr rfl fun i _ ↦ by rw [hpow, mul_sum]
          _ = ∑ s ∈ range t,
                ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) *
                  ((t.choose s : ℤ) * (i : ℤ) ^ s) := Finset.sum_comm
          _ = _ := by
              refine sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              exact sum_congr rfl fun i _ ↦ by ring
      have hrec :
          (∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N + 1 - (i + 1)) * ((N + 1).choose (i + 1) : ℤ) *
              ((i + 1 : ℕ) : ℤ) ^ t) =
            ∑ s ∈ range t, (t.choose s : ℤ) *
              ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (i : ℤ) ^ s := by
        rw [h1, h2, ← sub_eq_add_neg, ← sum_sub_distrib]
        convert hdiff using 2 with i _
        ring
      rw [hrec]
      have hsub :
          (∑ s ∈ range t, (t.choose s : ℤ) *
              ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) * (i : ℤ) ^ s) =
            ∑ s ∈ range t, (t.choose s : ℤ) * (if s = N then (N.factorial : ℤ) else 0) :=
        sum_congr rfl fun s hs ↦ by rw [ih s (by rw [mem_range] at hs; omega)]
      rw [hsub]
      by_cases hteq : t = N + 1
      · subst hteq
        rw [ite_eq_left rfl, sum_eq_single N]
        · rw [ite_eq_left rfl, show (N + 1).choose N = N + 1 by
            rw [← Nat.choose_symm (Nat.le_succ N), show N + 1 - N = 1 by omega,
              Nat.choose_one_right], Nat.factorial_succ]
          push_cast
          ring
        · intro s _ hsN; simp [hsN]
        · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self N)) hnot
      · rw [ite_eq_right hteq]
        refine sum_eq_zero fun s hs ↦ ?_
        rw [mem_range] at hs
        rw [ite_eq_right (by omega), mul_zero]

private def negPartWithTop (x : WithTop ℤ) : ℕ :=
  match x with
  | ⊤ => 0
  | (z : ℤ) => (-z).toNat

private lemma neg_negPartWithTop_le (x : WithTop ℤ) :
    ((-(negPartWithTop x : ℤ) : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe z => exact WithTop.coe_le_coe.mpr (by simp [negPartWithTop]; omega)

/-- Proposition (`\label{pro:tournyP}`, `paper.tex:1453-1504`): for every integer $e \ge 4$, there
exists a multiplicity tuple $a \in \mathbb{N}^{e-1}$ such that the iterated join
$\Gamma = \bigoplus_{t=0}^{e-2} a_t T_t$ satisfies the power-sum congruences modulo
$2^{e + 1 + \nu_2((e+2)!)}$ for all $1 \le k \le e$. -/
theorem exists_almostTransitiveJoin_powerSum_modEq {e : ℕ} (he : 4 ≤ e) :
    ∃ a : Fin (e - 1) → ℕ,
      let Γ := tournamentIndexedJoin a
        (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ))
      let M := e + 1 + padicValNat 2 (e + 2).factorial
      ∀ k ∈ Icc 1 e,
        intPolyPowerSum (walkPoly Γ e) k ≡
          (if k = e then (if Even e then 0 else -2 * (e : ℤ)) else 0)
            [ZMOD (2 : ℤ) ^ M] ∧
        intPolyPowerSum (Γ.adjMatrix ℤ).charpoly k ≡
          (if k = e then (e : ℤ) else 0) [ZMOD (2 : ℤ) ^ M] := by
  let K : ℕ := e + 1 + padicValNat 2 (e + 2).factorial
  let fsup : ℕ → ℕ := fun k ↦
    max (negPartWithTop (polyMinTwoVal (almostTransitiveCharPowerPoly k)))
      (negPartWithTop (polyMinTwoVal (almostTransitiveWalkPowerPoly k)))
  let v : ℕ := (Icc 1 e).sup fsup
  let M : ℕ := K + v
  let a : Fin (e - 1) → ℕ := fun i ↦
    (((-1 : ℤ) ^ (e - 2 - (i : ℕ)) * ((e - 2).choose (i : ℕ) : ℤ)) % (2 : ℤ) ^ M).toNat
  let Γ := tournamentIndexedJoin a (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ))
  let c : ℕ → ℤ := fun t ↦ if t = e - 2 then ((e - 2).factorial : ℤ) else 0
  have ha_cast : ∀ i : Fin (e - 1),
      (a i : ℤ) =
        ((-1 : ℤ) ^ (e - 2 - (i : ℕ)) * ((e - 2).choose (i : ℕ) : ℤ)) % (2 : ℤ) ^ M :=
    fun i ↦ Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_ne_zero M (by norm_num)))
  have hcongr : ∀ t ∈ range (e - 1),
      (∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) ≡ c t [ZMOD (2 : ℤ) ^ M] := by
    intro t ht
    rw [mem_range] at ht
    have hsum_mod :
        (∑ i : Fin (e - 1), (a i : ℤ) * (i : ℤ) ^ t) ≡
          ∑ i : Fin (e - 1),
            (-1 : ℤ) ^ (e - 2 - (i : ℕ)) * ((e - 2).choose (i : ℕ) : ℤ) * (i : ℤ) ^ t
          [ZMOD (2 : ℤ) ^ M] := by
      refine modEq_sum univ fun i _ ↦ (Int.ModEq.mul_right ((i : ℤ) ^ t) ?_)
      rw [ha_cast i, Int.ModEq, Int.emod_emod]
    have hkn :
        (∑ i : Fin (e - 1),
            (-1 : ℤ) ^ (e - 2 - (i : ℕ)) * ((e - 2).choose (i : ℕ) : ℤ) * (i : ℤ) ^ t) =
          c t := by
      rw [show e - 1 = (e - 2) + 1 by omega, Fin.sum_univ_eq_sum_range
        (fun i ↦ (-1 : ℤ) ^ (e - 2 - i) * ((e - 2).choose i : ℤ) * (i : ℤ) ^ t)]
      exact knuth_finite_difference_pow (e - 2) t (by omega)
    exact hkn ▸ hsum_mod
  have hfac_ne : (((e - 2).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc_sum : ∀ q : ℚ[X],
      ∑ t ∈ range (e - 1), q.coeff t * (c t : ℚ) =
        q.coeff (e - 2) * (((e - 2).factorial : ℕ) : ℚ) := fun q ↦ by
    rw [sum_eq_single (e - 2)]
    · simp [c]
    · intro t _ hte; simp [c, hte]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  refine ⟨a, fun k hk ↦ ?_⟩
  have hk' := mem_Icc.mp hk
  have hv_le : (-(v : ℤ) : WithTop ℤ) ≤
      min (polyMinTwoVal (almostTransitiveCharPowerPoly k))
        (polyMinTwoVal (almostTransitiveWalkPowerPoly k)) := by
    have h1 : negPartWithTop (polyMinTwoVal (almostTransitiveCharPowerPoly k)) ≤ v :=
      (le_max_left _ _).trans (Finset.le_sup (f := fsup) hk)
    have h2 : negPartWithTop (polyMinTwoVal (almostTransitiveWalkPowerPoly k)) ≤ v :=
      (le_max_right _ _).trans (Finset.le_sup (f := fsup) hk)
    exact le_min
      ((WithTop.coe_le_coe.mpr (Int.neg_le_neg (Int.ofNat_le.mpr h1))).trans
        (neg_negPartWithTop_le _))
      ((WithTop.coe_le_coe.mpr (Int.neg_le_neg (Int.ofNat_le.mpr h2))).trans
        (neg_negPartWithTop_le _))
  have hwalk_deg : (almostTransitiveWalkPowerPoly k).natDegree ≤ e - 2 :=
    (intPolyPowerSum_walkPoly_almostTransitive_poly (by omega : 3 ≤ e) hk'.1 hk'.2).2.1
  have hwalk_mod := ratModTwoPow_polySum (by omega : 2 ≤ e) a c
    (almostTransitiveWalkPowerPoly k) hwalk_deg (hv_le.trans (min_le_right _ _))
    (by dsimp [M]; omega) hcongr
  have hwalk_lhs :
      ∑ i : Fin (e - 1), (a i : ℚ) * (almostTransitiveWalkPowerPoly k).eval (i : ℚ) =
        (intPolyPowerSum (walkPoly Γ e) k : ℚ) := by
    rw [intPolyPowerSum_walkPoly_tournamentIndexedJoin a _ hk'.1 hk'.2, Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_natCast, eval_almostTransitiveWalkPowerPoly hk'.1 hk'.2]
  have hwalk_rhs :
      (almostTransitiveWalkPowerPoly k).coeff (e - 2) * (((e - 2).factorial : ℕ) : ℚ) =
        ((if k = e then (if Even e then 0 else -2 * (e : ℤ)) else 0 : ℤ) : ℚ) := by
    by_cases hke : k = e
    · subst k
      rw [ite_eq_left rfl]
      by_cases heven : Even e
      · rw [ite_eq_left heven]
        have hlt := natDegree_almostTransitiveWalkPowerPoly_even_le he heven
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, Int.cast_zero]
      · rw [ite_eq_right heven]
        have hodd : Odd e := Nat.not_even_iff_odd.mp heven
        have hst := natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd (by omega) hodd
        have hcoeff : (almostTransitiveWalkPowerPoly e).coeff (e - 2) =
            -2 * (e : ℚ) / (((e - 2).factorial : ℕ) : ℚ) := by
          have hd := hst.1
          have hl := hst.2 he
          rw [← hd, coeff_natDegree, hl, hd]
        rw [hcoeff, div_mul_cancel₀ _ hfac_ne]
        push_cast
        ring
    · rw [ite_eq_right hke]
      have hlt : (almostTransitiveWalkPowerPoly k).natDegree < e - 2 := by
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
        · rw [almostTransitiveWalkPowerPoly_one,
            show (-X - C 2 : ℚ[X]) = C (-1 : ℚ) * X + C (-2 : ℚ) by simp; ring,
            natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
          omega
        · rw [almostTransitiveWalkPowerPoly_two, natDegree_X_add_C]; omega
        · rw [almostTransitiveWalkPowerPoly_three,
            show (-C 7 * X - C 2 : ℚ[X]) = C (-7 : ℚ) * X + C (-2 : ℚ) by simp; ring,
            natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
          omega
        · have hkm2 := (intPolyPowerSum_walkPoly_almostTransitive_poly
            (by omega : 3 ≤ k) hk'.1 (le_refl k)).2.1
          omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul, Int.cast_zero]
  rw [hc_sum, hwalk_lhs, hwalk_rhs, show (M : ℤ) + -(v : ℤ) = (K : ℤ) by dsimp [M]; omega]
    at hwalk_mod
  have hchar_deg : (almostTransitiveCharPowerPoly k).natDegree ≤ e - 2 := by
    rcases eq_or_lt_of_le hk'.1 with rfl | hk2
    · simp
    · exact (natDegree_almostTransitiveCharPowerPoly_le hk2).trans (by omega)
  have hchar_mod := ratModTwoPow_polySum (by omega : 2 ≤ e) a c
    (almostTransitiveCharPowerPoly k) hchar_deg (hv_le.trans (min_le_left _ _))
    (by dsimp [M]; omega) hcongr
  have hchar_lhs :
      ∑ i : Fin (e - 1), (a i : ℚ) * (almostTransitiveCharPowerPoly k).eval (i : ℚ) =
        (intPolyPowerSum (Γ.adjMatrix ℤ).charpoly k : ℚ) := by
    rw [intPolyPowerSum_charpoly_tournamentIndexedJoin a _, Int.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_natCast, eval_almostTransitiveCharPowerPoly k]
  have hchar_rhs :
      (almostTransitiveCharPowerPoly k).coeff (e - 2) * (((e - 2).factorial : ℕ) : ℚ) =
        ((if k = e then (e : ℤ) else 0 : ℤ) : ℚ) := by
    by_cases hke : k = e
    · subst k
      rw [ite_eq_left rfl]
      have hst := natDegree_and_leadingCoeff_almostTransitiveCharPowerPoly (by omega : 3 ≤ e)
      rw [polyTopCoeff_zero_right, ← coeff_natDegree, hst.1] at hst
      rw [hst.2, div_mul_cancel₀ _ hfac_ne]
      norm_cast
    · rw [ite_eq_right hke]
      have hlt : (almostTransitiveCharPowerPoly k).natDegree < e - 2 := by
        rcases eq_or_lt_of_le hk'.1 with rfl | hk2
        · simp; omega
        · exact (natDegree_almostTransitiveCharPowerPoly_le hk2).trans_lt (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul, Int.cast_zero]
  rw [hc_sum, hchar_lhs, hchar_rhs, show (M : ℤ) + -(v : ℤ) = (K : ℤ) by dsimp [M]; omega]
    at hchar_mod
  exact ⟨(ratModTwoPow_intCast_iff _ _ K).mp hwalk_mod,
    (ratModTwoPow_intCast_iff _ _ K).mp hchar_mod⟩

/-! ### Lift Tournaments of Types I and II (`lem:Tt1ffp1`, `lem:inductiveTLiftConst`, `lem:Tt2`) -/

/-- Lemma (`\label{lem:Tt1ffp1}`, `paper.tex:1508-1528`): for every even integer $e \ge 4$,
there exists $a \in \mathbb{N}^{e-1}$ such that $\bigoplus_{t=0}^{e-2} a_t T_t$ is an
$(e + 1, e)$-lift tournament of type I. -/
theorem exists_almostTransitiveJoin_liftTournamentTypeI_succ {e : ℕ} (he : 4 ≤ e)
    (heven : Even e) :
    ∃ a : Fin (e - 1) → ℕ,
      IsLiftTournamentTypeI
        (tournamentIndexedJoin a (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ)))
        (e + 1) e := by
  rcases exists_almostTransitiveJoin_powerSum_modEq he with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  let Γ := tournamentIndexedJoin a (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ))
  let A := Γ.adjMatrix ℤ
  let M : ℕ := e + 1 + padicValNat 2 (e + 2).factorial
  have htourn : Γ.IsTournament :=
    isTournament_tournamentIndexedJoin a fun _ ↦ isTournament_almostTransitiveTournament _
  have hwalk_pow : ∀ k ∈ Icc 1 (e - 1),
      (2 : ℤ) ^ M ∣ intPolyPowerSum (walkPoly Γ e) k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    have hmod := (ha k (mem_Icc.mpr ⟨hk'.1, by omega⟩)).1
    rw [ite_eq_right (by omega)] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have hwalk_link := monic_polyTopCoeff_dvd_and_powerSum_congr (monic_walkPoly Γ e)
    (by omega : 1 ≤ e) (by omega : e < M) hwalk_pow
  have hchar_pow : ∀ k ∈ Icc 1 (e - 1),
      (2 : ℤ) ^ M ∣ intPolyPowerSum A.charpoly k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    have hmod := (ha k (mem_Icc.mpr ⟨hk'.1, by omega⟩)).2
    rw [ite_eq_right (by omega)] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have hchar_link := monic_polyTopCoeff_dvd_and_powerSum_congr (Matrix.charpoly_monic A)
    (by omega : 1 ≤ e) (by omega : e < M) hchar_pow
  have hfac_e_le : padicValNat 2 e.factorial ≤ padicValNat 2 (e + 2).factorial :=
    padicValNat_two_factorial_mono (by omega)
  have hwalk_prefix : ∀ k ∈ Icc 0 (e - 2), (2 : ℤ) ^ (e + 1) ∣ walkSum A k := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hdvd := hwalk_link.1 (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [polyTopCoeff_walkPoly Γ (by omega) (by omega), Nat.add_sub_cancel] at hdvd
    have hfac_le := padicValNat_two_factorial_mono (by omega : k + 1 ≤ e + 2)
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by dsimp [M]; omega)) hdvd
  have hwalk_em1 : (2 : ℤ) ^ (e + 1) ∣ walkSum A (e - 1) := by
    have hmod := (ha e (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    rw [ite_eq_left rfl, ite_eq_left heven] at hmod
    have hnew := hwalk_link.2
    rw [polyTopCoeff_walkPoly Γ (by omega) le_rfl] at hnew
    simpa using two_pow_dvd_sub_of_newton_modEq (by omega : 1 ≤ e) (by dsimp [M]; omega)
      (walkSum A (e - 1)) 0 hnew (by simpa using hmod)
  have hchar_prefix : ∀ k ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e + 1) ∣ polyTopCoeff A.charpoly k := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hfac_le := padicValNat_two_factorial_mono (by omega : k ≤ e + 2)
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by dsimp [M]; omega)) (hchar_link.1 k hk)
  have hchar_e : (2 : ℤ) ^ (e + 1) ∣ polyTopCoeff A.charpoly e + 1 := by
    have hmod := (ha e (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
    rw [ite_eq_left rfl] at hmod
    simpa [sub_neg_eq_add] using two_pow_dvd_sub_of_newton_modEq (by omega : 1 ≤ e)
      (by dsimp [M]; omega) (polyTopCoeff A.charpoly e) (-1) hchar_link.2 (by simpa using hmod)
  let V := Σ t : Fin (e - 1), Fin (a t) × Fin ((t : ℕ) + 2)
  let n : ℕ := Fintype.card V
  have hn_dvd : (2 : ℤ) ^ M ∣ (n : ℤ) := by
    have h1 := hwalk_link.1 1 (mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    rw [polyTopCoeff_walkPoly Γ (le_refl 1) (by omega), Nat.sub_self, walkSum_zero] at h1
    simpa [M, V, n, show padicValNat 2 1 = 0 by rw [Nat.padicValNat_def]; simp] using h1
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq0 : n = 0 := by omega
    have hchar_deg : A.charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; exact hn_eq0
    have hc_e : polyTopCoeff A.charpoly e = 0 := polyTopCoeff_of_gt (by rw [hchar_deg]; omega)
    rw [hc_e, zero_add] at hchar_e
    have h2 : (2 : ℤ) ^ (e + 1) ≤ 1 := Int.le_of_dvd one_pos hchar_e
    have hpow4 : (4 : ℤ) ≤ (2 : ℤ) ^ (e + 1) := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    omega
  have hn_ge : e + 1 ≤ n := by
    have h2n : 2 ^ M ∣ n := by exact_mod_cast hn_dvd
    have hle : 2 ^ M ≤ n := Nat.le_of_dvd hn_pos h2n
    have he_lt : e < 2 ^ e := Nat.lt_two_pow_self
    have hpow_le : 2 ^ e ≤ 2 ^ M := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [M]; omega)
    omega
  have hwalk_e : (2 : ℤ) ∣ walkSum A e := by
    let Γfin := digraphOnFin Γ
    let ψ : Γ.Iso Γfin := digraphIsoFin Γ
    let B := Γfin.adjMatrix ℤ
    let Mfin := pmOneMatrixOfDigraph Γfin
    have hB_char : B.charpoly = A.charpoly := by
      dsimp [B]; rw [← reindex_adjMatrix_of_digraphIso ψ, Matrix.charpoly_reindex]
    have hB_walk : ∀ k, walkSum B k = walkSum A k := fun k ↦ by
      dsimp [B]; rw [← reindex_adjMatrix_of_digraphIso ψ, walkSum_reindex]
    have hMfin_mem : Mfin ∈ skewUnitDiagPmOneMatrices n :=
      pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices (ψ.isTournament_iff.mp htourn)
    have hMfin_unit : Mfin ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hMfin_mem).1
    have hodd_e1 : Odd (e + 1) := by rcases heven with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    have hakeq := polyTopCoeff_charpoly_skew_odd hMfin_mem
      (mem_Icc.mpr ⟨by omega, hn_ge⟩) hodd_e1
    have hchoose_dvd : (2 : ℤ) ^ (e + 1) ∣ (n.choose (e + 1) : ℤ) := by
      have hfac_e1 := padicValNat_two_factorial_mono (by omega : e + 1 ≤ e + 2)
      exact two_pow_dvd_choose_of_dvd (by omega : 1 ≤ e + 1) (by dsimp [M]; omega) hn_dvd
    have hMe_dvd : (2 : ℤ) ^ e ∣ polyTopCoeff Mfin.charpoly e := by
      rw [show Mfin = pmOneMatrixOfDigraph Γfin from rfl,
        polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γfin (by omega : 1 ≤ e)]
      refine dvd_add ?_ ?_
      · have hpow : (-2 : ℤ) ^ e = (2 : ℤ) ^ e * (-1 : ℤ) ^ e := by
          rw [show (-2 : ℤ) = 2 * (-1 : ℤ) by norm_num, mul_pow]
        rw [hpow, mul_assoc]; exact dvd_mul_right _ _
      · have hsum : (2 : ℤ) ∣ ∑ j ∈ Icc 1 e,
            polyTopCoeff B.charpoly (e - j) * walkSum B (j - 1) := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          rw [mem_Icc] at hj
          refine dvd_mul_of_dvd_right ?_ _
          rw [hB_walk]
          rcases eq_or_lt_of_le (show j - 1 ≤ e - 1 by omega) with hj_eq | hj_lt
          · rw [hj_eq]; exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e + 1)) hwalk_em1
          · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e + 1))
              (hwalk_prefix (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
        rcases hsum with ⟨s, hs⟩
        rw [hs, show (-1 : ℤ) ^ e * (2 : ℤ) ^ (e - 1) * (2 * s) =
          (2 : ℤ) ^ e * ((-1 : ℤ) ^ e * s) by
            rw [show (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 1) * 2 by
              conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]]; ring]
        exact dvd_mul_right _ _
    have hMprefix_dvd : ∀ i ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e + 1) ∣ polyTopCoeff Mfin.charpoly i := by
      intro i hi
      have hi' := mem_Icc.mp hi
      rw [show Mfin = pmOneMatrixOfDigraph Γfin from rfl,
        polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γfin hi'.1]
      refine dvd_add (dvd_mul_of_dvd_right (hB_char ▸ hchar_prefix i hi) _) ?_
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj ↦ ?_) _
      have hj' := mem_Icc.mp hj
      rw [hB_walk]
      exact dvd_mul_of_dvd_right (hwalk_prefix (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)) _
    have hMe1_dvd : (2 : ℤ) ^ (e + 1) ∣ polyTopCoeff Mfin.charpoly (e + 1) := by
      rw [hakeq, dvd_neg]
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [mem_range] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [Nat.sub_zero, Nat.choose_symm hn_ge, polyTopCoeff_charpoly_unitDiag_zero hMfin_unit,
          mul_one]
        exact hchoose_dvd
      · rcases eq_or_lt_of_le (show i ≤ e by omega) with hie | hile
        · rw [hie]
          have hne : 2 ∣ n - e := by
            have hn2 : (2 : ℤ) ∣ (n : ℤ) :=
              dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ M)) hn_dvd
            have hn_even : Even n := even_iff_two_dvd.mpr (by exact_mod_cast hn2)
            rcases hn_even with ⟨a1, ha1⟩; rcases heven with ⟨a2, ha2⟩; omega
          have hch : (n - e).choose (n - (e + 1)) = n - e := by
            rw [show n - e = (n - (e + 1)) + 1 by omega, Nat.choose_succ_self_right]
          rw [hch, pow_succ']
          exact mul_dvd_mul (by exact_mod_cast hne) hMe_dvd
        · exact dvd_mul_of_dvd_right (hMprefix_dvd i (mem_Icc.mpr ⟨by omega, by omega⟩)) _
    rw [show Mfin = pmOneMatrixOfDigraph Γfin from rfl,
      polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γfin (by omega : 1 ≤ e + 1)] at hMe1_dvd
    have hpow2e1 : (2 : ℤ) ^ (e + 1) ∣ (-2 : ℤ) ^ (e + 1) * polyTopCoeff B.charpoly (e + 1) := by
      rw [show (-2 : ℤ) = 2 * (-1 : ℤ) by norm_num, mul_pow, mul_assoc]
      exact dvd_mul_right _ _
    have hsplit :
        (∑ j ∈ Icc 1 (e + 1), polyTopCoeff B.charpoly (e + 1 - j) * walkSum B (j - 1)) =
          walkSum A e + ∑ j ∈ Icc 1 e, polyTopCoeff B.charpoly (e + 1 - j) * walkSum B (j - 1) := by
      rw [show Icc 1 (e + 1) = insert (e + 1) (Icc 1 e) by
        ext j; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), Nat.sub_self,
        Nat.add_sub_cancel, polyTopCoeff_monic_zero (Matrix.charpoly_monic B), one_mul, hB_walk]
    have hsum_dvd : (2 : ℤ) ^ (e + 1) ∣
        (-1 : ℤ) ^ (e + 1) * (2 : ℤ) ^ e *
          ∑ j ∈ Icc 1 e, polyTopCoeff B.charpoly (e + 1 - j) * walkSum B (j - 1) := by
      have hd2 : (2 : ℤ) ∣ ∑ j ∈ Icc 1 e,
          polyTopCoeff B.charpoly (e + 1 - j) * walkSum B (j - 1) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        rw [mem_Icc] at hj
        refine dvd_mul_of_dvd_right ?_ _
        rw [hB_walk]
        rcases eq_or_lt_of_le (show j - 1 ≤ e - 1 by omega) with hj_eq | hj_lt
        · rw [hj_eq]; exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e + 1)) hwalk_em1
        · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e + 1))
            (hwalk_prefix (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
      rcases hd2 with ⟨s, hs⟩
      rw [hs, show (-1 : ℤ) ^ (e + 1) * (2 : ℤ) ^ e * (2 * s) =
        (2 : ℤ) ^ (e + 1) * ((-1 : ℤ) ^ (e + 1) * s) by rw [pow_succ]; ring]
      exact dvd_mul_right _ _
    have hrem_dvd : (2 : ℤ) ^ (e + 1) ∣ (-1 : ℤ) ^ (e + 1) * (2 : ℤ) ^ e * walkSum A e := by
      have h1 := dvd_sub hMe1_dvd hpow2e1
      rw [add_sub_cancel_left, hsplit, mul_add] at h1
      exact (dvd_add_left hsum_dvd).mp h1
    rw [show (-1 : ℤ) ^ (e + 1) * (2 : ℤ) ^ e * walkSum A e =
      (2 : ℤ) ^ e * ((-1 : ℤ) ^ (e + 1) * walkSum A e) by ring, pow_succ] at hrem_dvd
    have h2 : (2 : ℤ) ∣ (-1 : ℤ) ^ (e + 1) * walkSum A e :=
      (mul_dvd_mul_iff_left (pow_ne_zero e (by norm_num : (2 : ℤ) ≠ 0))).mp hrem_dvd
    simpa [hodd_e1.neg_one_pow] using h2
  rw [isLiftTournamentTypeI_def]
  refine ⟨htourn, by omega, le_rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [mem_Icc] at hk
    rcases (by omega : k ≤ e - 2 ∨ k = e - 1 ∨ k = e) with hk1 | rfl | rfl
    · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e + 1 - k ≤ e + 1))
        (hwalk_prefix k (mem_Icc.mpr ⟨hk.1, hk1⟩))
    · exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e + 1 - (e - 1) ≤ e + 1)) hwalk_em1
    · rw [Nat.add_sub_cancel_left, pow_one]; exact hwalk_e
  · rw [mem_Icc] at hk
    rcases eq_or_lt_of_le (by omega : k ≤ e) with hke | hlt
    · rw [hke, ite_eq_left rfl, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, pow_one,
        Int.modEq_iff_dvd]
      have h2 := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e + 1)) hchar_e
      rw [pow_one] at h2
      rcases h2 with ⟨s, hs⟩
      refine ⟨1 - s, ?_⟩
      change 1 - polyTopCoeff A.charpoly e = 2 * (1 - s)
      linarith
    · rw [ite_eq_right (by omega), Int.modEq_zero_iff_dvd]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e + 1 - k ≤ e + 1))
        (hchar_prefix k (mem_Icc.mpr ⟨hk.1, by omega⟩))

private noncomputable def twoCopiesEquivSum (V : Type*) : V ⊕ V ≃ Fin 2 × V where
  toFun
    | .inl v => ⟨0, v⟩
    | .inr v => ⟨1, v⟩
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv
    | .inl _ => by simp
    | .inr _ => by simp
  right_inv p := by
    rcases p with ⟨i, v⟩
    fin_cases i <;> simp

private noncomputable def tournamentJoin_self_iso_tournamentCopies_two {V : Type*} (D : Digraph V) :
    (tournamentJoin D D).Iso (tournamentCopies 2 D) where
  toEquiv := twoCopiesEquivSum V
  map_rel_iff' := fun {x y} ↦ by
    rcases x with u | u <;> rcases y with v | v <;>
      simp [twoCopiesEquivSum, tournamentCopies_adj]

private theorem walkSum_tournamentCopies_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) :
    walkSum ((tournamentCopies 2 D).adjMatrix ℤ) k =
      2 * walkSum (D.adjMatrix ℤ) k +
        ∑ i ∈ Icc 1 k, walkSum (D.adjMatrix ℤ) (i - 1) * walkSum (D.adjMatrix ℤ) (k - i) := by
  rw [← reindex_adjMatrix_of_digraphIso (tournamentJoin_self_iso_tournamentCopies_two D),
    walkSum_reindex, walkSum_tournamentJoin_any]
  ring

/-- Lemma (`\label{lem:inductiveTLiftConst}`, `paper.tex:1532-1542`): if $\Gamma$ is an
$(e, f)$-lift tournament of type I, then $2\Gamma$ is an $(e + 1, f)$-lift tournament of
type I. -/
theorem isLiftTournamentTypeI_two_copies {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {e f : ℕ} (hD : IsLiftTournamentTypeI D e f) :
    IsLiftTournamentTypeI (tournamentCopies 2 D) (e + 1) f := by
  rw [isLiftTournamentTypeI_def] at hD ⊢
  rcases hD with ⟨htourn, hf1, hfe, h1a, h1b⟩
  refine ⟨isTournament_tournamentCopies 2 htourn, hf1, by omega, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [mem_Icc] at hk
    rw [walkSum_tournamentCopies_two]
    refine dvd_add ?_ ?_
    · rcases eq_or_lt_of_le hk.2 with rfl | hlt
      · rw [Nat.add_sub_cancel_left, pow_one]; exact dvd_mul_right 2 _
      · rw [show e + 1 - k = (e - k) + 1 by omega, pow_succ']
        exact mul_dvd_mul_left 2 (h1a k (mem_Icc.mpr ⟨hk.1, by omega⟩))
    · refine Finset.dvd_sum fun j hj ↦ ?_
      rw [mem_Icc] at hj
      have h1 := h1a (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have h2 := h1a (k - j) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hmul := mul_dvd_mul h1 h2
      rw [← pow_add] at hmul
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e + 1 - k ≤ (e - (j - 1)) + (e - (k - j))))
        hmul
  · rw [mem_Icc] at hk
    let p := (D.adjMatrix ℤ).charpoly
    have hp_mon : p.Monic := Matrix.charpoly_monic _
    have hcoeff : polyTopCoeff ((tournamentCopies 2 D).adjMatrix ℤ).charpoly k =
        ∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      rw [charpoly_tournamentCopies, sq]
      exact polyTopCoeff_mul_of_natDegree_add (hp_mon.natDegree_mul hp_mon) k
    have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    have hsum_split :
        (∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff p (k - j)) =
          2 * polyTopCoeff p k +
            ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      rw [hrange]
      rcases eq_or_ne k 1 with rfl | hk1
      · have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
        rw [show Icc 1 (1 - 1) = ∅ by simp, insert_empty_eq, sum_insert h01, sum_singleton]
        simp [polyTopCoeff_monic_zero hp_mon]; ring
      · have hk2 : 2 ≤ k := by omega
        have h0_mem : (0 : ℕ) ∉ insert k (Icc 1 (k - 1)) := by
          simp only [mem_insert, mem_Icc, not_or]; omega
        have hk_mem : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
        rw [sum_insert h0_mem, sum_insert hk_mem]
        simp [polyTopCoeff_monic_zero hp_mon]; ring
    have hc1 : polyTopCoeff p 1 = 0 :=
      polyTopCoeff_charpoly_adjMatrix_one_of_isLoopless htourn.isLoopless
    have hmid : (2 : ℤ) ^ (e + 1 - k) ∣
        ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [mem_Icc] at hj
      by_cases hj1 : j = 1
      · subst hj1; rw [hc1, zero_mul]; exact dvd_zero _
      · by_cases hkj1 : k - j = 1
        · rw [hkj1, hc1, mul_zero]; exact dvd_zero _
        · have hdvd_i : ∀ i ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e - i - 1) ∣ polyTopCoeff p i := by
            intro i hi; have hi' := mem_Icc.mp hi; have hmod := h1b i hi
            by_cases hif : i = f
            · subst hif; rw [ite_eq_left rfl] at hmod
              exact (hmod.of_dvd (pow_dvd_pow (2 : ℤ)
                (by omega : e - i - 1 ≤ e - i))).dvd_iff.mpr (dvd_refl _)
            · rw [ite_eq_right hif, Int.modEq_zero_iff_dvd] at hmod
              exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - i - 1 ≤ e - i)) hmod
          have hmul := mul_dvd_mul (hdvd_i j (mem_Icc.mpr ⟨by omega, by omega⟩))
            (hdvd_i (k - j) (mem_Icc.mpr ⟨by omega, by omega⟩))
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega :
            e + 1 - k ≤ (e - j - 1) + (e - (k - j) - 1))) hmul
    have hlead : 2 * polyTopCoeff p k ≡
        (if k = f then (2 : ℤ) ^ (e + 1 - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e + 1 - k)] := by
      by_cases hke : k = e
      · subst hke; have hkf : k ≠ f := by omega
        rw [ite_eq_right hkf, show k + 1 - k = 1 by omega, pow_one]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _)
      · have hmod := h1b k (mem_Icc.mpr ⟨hk.1, by omega⟩)
        rw [Int.modEq_iff_dvd] at hmod ⊢
        rw [show (2 : ℤ) ^ (e + 1 - k) = 2 * (2 : ℤ) ^ (e - k) by rw [← pow_succ']; congr 1; omega]
        by_cases hkf : k = f
        · subst hkf; rw [ite_eq_left rfl] at hmod ⊢
          rw [show (2 : ℤ) ^ (e + 1 - k - 1) - 2 * polyTopCoeff p k =
              2 * ((2 : ℤ) ^ (e - k - 1) - polyTopCoeff p k) by
            rw [show e + 1 - k - 1 = (e - k - 1) + 1 by omega, pow_succ']; ring]
          exact mul_dvd_mul_left 2 hmod
        · rw [ite_eq_right hkf] at hmod ⊢; rw [zero_sub, dvd_neg] at hmod ⊢
          exact mul_dvd_mul_left 2 hmod
    rw [hcoeff, hsum_split]
    simpa using hlead.add (Int.modEq_zero_iff_dvd.mpr hmid)

/-- Existence of an $(e, f)$-lift tournament of type I on `Fin n` for all even $f \ge 4$ and
$e \ge f + 1$. -/
theorem exists_liftTournamentTypeI {e f : ℕ} (hf : 4 ≤ f) (hfeven : Even f) (hef : f + 1 ≤ e) :
    ∃ n : ℕ, ∃ D : Digraph (Fin n), IsLiftTournamentTypeI D e f := by
  have hdiff : ∀ d : ℕ, ∃ V : Type, ∃ (_ : Fintype V) (_ : DecidableEq V)
      (D : Digraph V), IsLiftTournamentTypeI D (f + 1 + d) f := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      rcases exists_almostTransitiveJoin_liftTournamentTypeI_succ hf hfeven with ⟨a, ha⟩
      exact ⟨_, inferInstance, inferInstance, _, ha⟩
    | succ d ih =>
      rcases ih with ⟨V, _, _, D, hD⟩
      exact ⟨_, inferInstance, inferInstance, tournamentCopies 2 D,
        isLiftTournamentTypeI_two_copies hD⟩
  rcases hdiff (e - (f + 1)) with ⟨V, _, _, D, hD⟩
  rw [show f + 1 + (e - (f + 1)) = e by omega] at hD
  exact ⟨Fintype.card V, digraphOnFin D, isLiftTournamentTypeI_of_iso (digraphIsoFin D) hD⟩

private theorem isTournament_directedPathDigraph_one : (directedPathDigraph 1).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i h ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  simp only [directedPathDigraph_adj] at h
  omega

private theorem adjMatrix_directedPathDigraph_one :
    (directedPathDigraph 1).adjMatrix ℤ = 0 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.zero_apply]
  exact Digraph.adjMatrix_apply_of_not_adj (isTournament_directedPathDigraph_one.isLoopless 0)

private theorem charpoly_directedPathDigraph_one :
    ((directedPathDigraph 1).adjMatrix ℤ).charpoly = X := by
  rw [adjMatrix_directedPathDigraph_one, Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix_apply_eq]

private theorem walkSum_directedPathDigraph_one (k : ℕ) :
    walkSum ((directedPathDigraph 1).adjMatrix ℤ) k = if k = 0 then 1 else 0 := by
  rw [adjMatrix_directedPathDigraph_one]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0, walkSum_zero_matrix (Nat.pos_of_ne_zero hk0)]

private noncomputable def indexedJoinPadZeroEquiv {m k : ℕ} (hk : m + 1 = k) (a' : Fin m → ℕ)
    (V : ℕ → Type*) :
    (Σ t : Fin m, Fin (a' t) × V (t : ℕ)) ≃
      Σ t : Fin k, Fin (if h : (t : ℕ) < m then a' ⟨t, h⟩ else 0) × V (t : ℕ) := by
  subst hk
  refine
    { toFun := fun ⟨t, r, v⟩ ↦ ⟨t.castSucc, ⟨r.1, by simp [t.isLt]⟩, v⟩
      invFun := fun ⟨t, r, v⟩ ↦
        Fin.lastCases (motive := fun t : Fin (m + 1) ↦
            Fin (if h : (t : ℕ) < m then a' ⟨t, h⟩ else 0) × V (t : ℕ) →
              Σ t : Fin m, Fin (a' t) × V (t : ℕ))
          (fun q ↦ Fin.elim0 (Fin.cast (by simp) q.1))
          (fun i q ↦ ⟨i, ⟨q.1.1, by simpa [i.isLt] using q.1.isLt⟩, q.2⟩) t (r, v)
      left_inv := fun ⟨t, r, v⟩ ↦ by simp
      right_inv := fun ⟨t, r, v⟩ ↦ by
        induction t using Fin.lastCases with
        | last => exact Fin.elim0 (Fin.cast (by simp) r)
        | cast i =>
          dsimp
          rw [Fin.lastCases_castSucc]
          exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext rfl) rfl)) }

private noncomputable def indexedJoinPadZeroIso {m k : ℕ} (hk : m + 1 = k) (a' : Fin m → ℕ)
    {V : ℕ → Type*} (D : ∀ j : ℕ, Digraph (V j)) :
    (tournamentIndexedJoin a' fun t : Fin m ↦ D (t : ℕ)).Iso
      (tournamentIndexedJoin (fun t : Fin k ↦ if h : (t : ℕ) < m then a' ⟨t, h⟩ else 0)
        fun t : Fin k ↦ D (t : ℕ)) := by
  subst hk
  refine { toEquiv := indexedJoinPadZeroEquiv rfl a' V, map_rel_iff' := fun {x y} ↦ ?_ }
  rcases x with ⟨t₁, r₁, v₁⟩
  rcases y with ⟨t₂, r₂, v₂⟩
  simp only [indexedJoinPadZeroEquiv, Equiv.coe_fn_mk, tournamentIndexedJoin_def, gt_iff_lt]
  rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with hlt | heq | hgt
  · have hnt : t₁ ≠ t₂ := fun h ↦ by subst h; omega
    have hnc : t₁.castSucc ≠ t₂.castSucc := fun h ↦ hnt (Fin.castSucc_injective m h)
    simp [-Fin.val_fin_lt, Fin.lt_def, Nat.not_lt.mpr hlt.le, hnt, hnc]
  · have ht : t₁ = t₂ := Fin.ext heq
    subst ht
    simp [-Fin.val_fin_lt, Fin.lt_def, Fin.ext_iff]
  · simp [-Fin.val_fin_lt, Fin.lt_def, hgt]

/-- Lemma (`\label{lem:Tt2}`, `paper.tex:1547-1616`): for every even integer $e \ge 6$, there
exists $a \in \mathbb{N}^{e-1}$ such that $\bigoplus_{t=0}^{e-2} a_t T_t$ is an $e$-lift
tournament of type II. -/
theorem exists_almostTransitiveJoin_liftTournamentTypeII {e : ℕ} (he : 6 ≤ e) (heven : Even e) :
    ∃ a : Fin (e - 1) → ℕ,
      IsLiftTournamentTypeII
        (tournamentIndexedJoin a (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ)))
        e := by
  have he1 : 4 ≤ e - 1 := by omega
  rcases exists_almostTransitiveJoin_powerSum_modEq he1 with ⟨a', ha'⟩
  let a : Fin (e - 1) → ℕ :=
    fun t ↦ if h : (t : ℕ) < e - 1 - 1 then a' ⟨t, h⟩ else 0
  refine ⟨a, ?_⟩
  let Γ₀ := tournamentIndexedJoin a'
    (fun t : Fin (e - 1 - 1) ↦ almostTransitiveTournament (t : ℕ))
  let Γ := tournamentIndexedJoin a
    (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ))
  have hiso : Γ₀.Iso Γ :=
    indexedJoinPadZeroIso (by omega : e - 1 - 1 + 1 = e - 1) a' almostTransitiveTournament
  suffices hmain : IsLiftTournamentTypeII Γ₀ e from isLiftTournamentTypeII_of_iso hiso hmain
  let A := Γ₀.adjMatrix ℤ
  let m : ℕ := e - 1 + 1 + padicValNat 2 (e - 1 + 2).factorial
  have hm_eq : m = e + padicValNat 2 (e + 1).factorial := by
    dsimp [m]; rw [show e - 1 + 1 = e by omega, show e - 1 + 2 = e + 1 by omega]
  have hodd_em1 : Odd (e - 1) := by rcases heven with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
  have hndvd_em1 : ¬ (2 : ℤ) ∣ ((e - 1 : ℕ) : ℤ) := by
    rcases hodd_em1 with ⟨r, hr⟩; rw [hr]; omega
  have htourn : Γ₀.IsTournament :=
    isTournament_tournamentIndexedJoin a' fun _ ↦ isTournament_almostTransitiveTournament _
  have hwalk_pow : ∀ k ∈ Icc 1 (e - 1 - 1),
      (2 : ℤ) ^ m ∣ intPolyPowerSum (walkPoly Γ₀ (e - 1)) k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    have hmod := (ha' k (mem_Icc.mpr ⟨hk'.1, by omega⟩)).1
    rw [ite_eq_right (by omega)] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have hwalk_link := monic_polyTopCoeff_dvd_and_powerSum_congr (monic_walkPoly Γ₀ (e - 1))
    (by omega : 1 ≤ e - 1) (by omega : e - 1 < m) hwalk_pow
  have hchar_pow : ∀ k ∈ Icc 1 (e - 1 - 1),
      (2 : ℤ) ^ m ∣ intPolyPowerSum A.charpoly k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    have hmod := (ha' k (mem_Icc.mpr ⟨hk'.1, by omega⟩)).2
    rw [ite_eq_right (by omega)] at hmod
    exact Int.modEq_zero_iff_dvd.mp hmod
  have hchar_link := monic_polyTopCoeff_dvd_and_powerSum_congr (Matrix.charpoly_monic A)
    (by omega : 1 ≤ e - 1) (by omega : e - 1 < m) hchar_pow
  have hfac_em1_le : padicValNat 2 (e - 1).factorial ≤ padicValNat 2 (e + 1).factorial :=
    padicValNat_two_factorial_mono (by omega)
  have hws : walkSum A (e - 1 - 1) = walkSum A (e - 2) := congrArg (walkSum A) (by omega)
  have hfac_eq : padicValNat 2 (e - 1 - 1).factorial = padicValNat 2 (e - 2).factorial :=
    congrArg (fun x : ℕ ↦ padicValNat 2 x.factorial) (by omega)
  have h2a : ∀ k : ℕ, k + 3 ≤ e → (2 : ℤ) ^ e ∣ walkSum A k := fun k hk ↦ by
    have hdvd := hwalk_link.1 (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [polyTopCoeff_walkPoly Γ₀ (by omega) (by omega), Nat.add_sub_cancel] at hdvd
    have hfac_le := padicValNat_two_factorial_mono (by omega : k + 1 ≤ e + 1)
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd
  have h2b1_dvd : (2 : ℤ) ^ e ∣ walkSum A (e - 2) - 2 := by
    have hmod := (ha' (e - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    rw [ite_eq_left rfl, ite_eq_right (Nat.not_even_iff_odd.mpr hodd_em1),
      show -2 * ((e - 1 : ℕ) : ℤ) = -((e - 1 : ℕ) : ℤ) * 2 by ring] at hmod
    have hnew := hwalk_link.2
    rw [polyTopCoeff_walkPoly Γ₀ (by omega) le_rfl, hws, hfac_eq] at hnew
    exact two_pow_dvd_sub_of_newton_modEq (by omega : 1 ≤ e - 1) (by omega)
      (walkSum A (e - 2)) 2 hnew hmod
  have h2b1 : walkSum A (e - 2) ≡ 2 [ZMOD 4] := by
    rw [Int.modEq_iff_dvd, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ e)) (dvd_sub_comm.mp h2b1_dvd)
  have h2c : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ e → (2 : ℤ) ^ e ∣ polyTopCoeff A.charpoly k :=
    fun k hk1 hk2 ↦ by
      have hfac_le := padicValNat_two_factorial_mono (by omega : k ≤ e + 1)
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega))
        (hchar_link.1 k (mem_Icc.mpr ⟨hk1, by omega⟩))
  have hchar_em1 : (2 : ℤ) ^ e ∣ polyTopCoeff A.charpoly (e - 1) + 1 := by
    have hmod := (ha' (e - 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
    rw [ite_eq_left rfl] at hmod
    simpa [sub_neg_eq_add] using two_pow_dvd_sub_of_newton_modEq (by omega : 1 ≤ e - 1) (by omega)
      (polyTopCoeff A.charpoly (e - 1)) (-1) (hfac_eq ▸ hchar_link.2) (by simpa using hmod)
  let V := Σ t : Fin (e - 1 - 1), Fin (a' t) × Fin ((t : ℕ) + 2)
  let n : ℕ := Fintype.card V
  have hn_dvd : (2 : ℤ) ^ m ∣ (n : ℤ) := by
    have h1 := hwalk_link.1 1 (mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    rw [polyTopCoeff_walkPoly Γ₀ (le_refl 1) (by omega), Nat.sub_self, walkSum_zero] at h1
    simpa [V, n, show padicValNat 2 1 = 0 by rw [Nat.padicValNat_def]; simp] using h1
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq0 : n = 0 := by omega
    have hdeg : A.charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; exact hn_eq0
    have hc : polyTopCoeff A.charpoly (e - 1) = 0 :=
      polyTopCoeff_of_gt (by rw [hdeg]; omega)
    rw [hc, zero_add] at hchar_em1
    have h2 := Int.le_of_dvd one_pos hchar_em1
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ e := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    omega
  have hn_ge : e ≤ n := by
    have h2n : 2 ^ m ∣ n := by exact_mod_cast hn_dvd
    have hle : 2 ^ m ≤ n := Nat.le_of_dvd hn_pos h2n
    have he_lt : e < 2 ^ e := Nat.lt_two_pow_self
    have hpow_le : 2 ^ e ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  let Γ' := tournamentJoin (directedPathDigraph 1) Γ₀
  let V' := Fin 1 ⊕ V
  let n' : ℕ := Fintype.card V'
  have hn'_eq : n' = 1 + n := by simp [n', V', n]
  have htourn' : Γ'.IsTournament :=
    isTournament_tournamentJoin isTournament_directedPathDigraph_one htourn
  let Γ'fin := digraphOnFin Γ'
  let ψ : Γ'.Iso Γ'fin := digraphIsoFin Γ'
  let A' := Γ'.adjMatrix ℤ
  let M' := pmOneMatrixOfDigraph Γ'fin
  have hM'_mem : M' ∈ skewUnitDiagPmOneMatrices n' :=
    pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices (ψ.isTournament_iff.mp htourn')
  have hM'_unit : M' ∈ unitDiagPmOneMatrices n' :=
    mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM'_mem).1
  have hM'_char : ∀ k : ℕ, polyTopCoeff M'.charpoly k =
      polyTopCoeff (pmOneMatrixOfDigraph Γ').charpoly k := fun k ↦ by
    have hre : Matrix.reindex ψ.toEquiv ψ.toEquiv (pmOneMatrixOfDigraph Γ') = M' := by
      classical
      ext u v
      simp [M', Γ'fin, pmOneMatrixOfDigraph_apply, digraphOnFin, ψ, digraphIsoFin]
    rw [← hre, Matrix.charpoly_reindex]
  have hA'_char : ∀ k : ℕ, polyTopCoeff A'.charpoly k = polyTopCoeff A.charpoly k := fun k ↦ by
    change polyTopCoeff ((tournamentJoin (directedPathDigraph 1) Γ₀).adjMatrix ℤ).charpoly k = _
    rw [charpoly_adjMatrix_tournamentJoin, charpoly_directedPathDigraph_one, mul_comm,
      ← pow_one (X : ℤ[X]), polyTopCoeff_mul_X_pow (Matrix.charpoly_monic A).ne_zero]
  have hwalk'_zero : walkSum A' 0 = (n' : ℤ) := walkSum_zero A'
  have hwalk'_pos : ∀ k : ℕ, 1 ≤ k → walkSum A' k = walkSum A k + walkSum A (k - 1) := by
    intro k hk1
    change walkSum ((tournamentJoin (directedPathDigraph 1) Γ₀).adjMatrix ℤ) k = _
    rw [walkSum_tournamentJoin_any, walkSum_directedPathDigraph_one k,
      ite_eq_right (by omega : k ≠ 0), zero_add]
    have hsum1 : ∑ i ∈ Icc 1 k,
        walkSum ((directedPathDigraph 1).adjMatrix ℤ) (i - 1) * walkSum A (k - i) =
          walkSum A (k - 1) := by
      rw [sum_eq_single 1]
      · simp
      · intro i hi hi1
        rw [mem_Icc] at hi
        rw [walkSum_directedPathDigraph_one (i - 1), ite_eq_right (by omega), zero_mul]
      · intro hnot; exact absurd (mem_Icc.mpr ⟨le_refl 1, hk1⟩) hnot
    rw [hsum1]
  have h2_walk_em2 : (2 : ℤ) ∣ walkSum A (e - 2) := by
    rcases dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) h2b1_dvd with ⟨s, hs⟩
    exact ⟨s + 1, by linarith⟩
  have hwalk'_even : ∀ k ∈ Icc 1 (e - 2), (2 : ℤ) ∣ walkSum A' k := fun k hk ↦ by
    rw [mem_Icc] at hk
    rw [hwalk'_pos k hk.1]
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · exact dvd_add h2_walk_em2
        (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) (h2a (e - 3) (by omega)))
    · exact dvd_add (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) (h2a k (by omega)))
        (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) (h2a (k - 1) (by omega)))
  have hM'_prefix : ∀ k ∈ Icc 2 (e - 2), (2 : ℤ) ^ e ∣ polyTopCoeff M'.charpoly k := fun k hk ↦ by
    have hk' := mem_Icc.mp hk
    rw [hM'_char k, polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γ' (by omega)]
    refine dvd_add (dvd_mul_of_dvd_right (hA'_char k ▸ h2c k (by omega) (by omega)) _) ?_
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj ↦ ?_) _
    rw [mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hj1
    · rw [Nat.sub_self, hA'_char]
      exact dvd_mul_of_dvd_left (h2c (k - 1) (by omega) (by omega)) _
    · refine dvd_mul_of_dvd_right ?_ _
      rw [hwalk'_pos (j - 1) (by omega)]
      exact dvd_add (h2a (j - 1) (by omega)) (h2a (j - 2) (by omega))
  have hM'_em1 : (2 : ℤ) ^ e ∣ polyTopCoeff M'.charpoly (e - 1) := by
    rw [hM'_char (e - 1), polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γ' (by omega)]
    have hws' : walkSum A' (e - 1 - 1) = walkSum A' (e - 2) := congrArg (walkSum A') (by omega)
    have hsplit :
        (∑ j ∈ Icc 1 (e - 1), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1)) =
          walkSum A' (e - 2) +
            ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1) := by
      rw [show Icc 1 (e - 1) = insert (e - 1) (Icc 1 (e - 2)) by
        ext j; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp only [mem_Icc]; omega),
        Nat.sub_self, hws', polyTopCoeff_monic_zero (Matrix.charpoly_monic A'), one_mul]
    have htail_dvd : (2 : ℤ) ^ e ∣
        ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hj1
      · have hA'c : polyTopCoeff A'.charpoly (e - 1 - 1) = polyTopCoeff A'.charpoly (e - 2) :=
          congrArg (polyTopCoeff A'.charpoly) (by omega)
        rw [hA'c, hA'_char]
        exact dvd_mul_of_dvd_left (h2c (e - 2) (by omega) (by omega)) _
      · refine dvd_mul_of_dvd_right ?_ _
        rw [hwalk'_pos (j - 1) (by omega)]
        exact dvd_add (h2a (j - 1) (by omega)) (h2a (j - 2) (by omega))
    have hneg1 : (-1 : ℤ) ^ (e - 1) = -1 := hodd_em1.neg_one_pow
    have hneg2 : (-2 : ℤ) ^ (e - 1) = -((2 : ℤ) ^ (e - 1)) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, hneg1]; ring
    have hterm1 : (2 : ℤ) ^ e ∣
        (-2 : ℤ) ^ (e - 1) * polyTopCoeff A'.charpoly (e - 1) - (2 : ℤ) ^ (e - 1) := by
      rw [hneg2, hA'_char,
        show -(2 : ℤ) ^ (e - 1) * polyTopCoeff A.charpoly (e - 1) - (2 : ℤ) ^ (e - 1) =
          -(2 : ℤ) ^ (e - 1) * (polyTopCoeff A.charpoly (e - 1) + 1) by ring]
      exact dvd_mul_of_dvd_right hchar_em1 _
    have h4_sub : (4 : ℤ) ∣
        (walkSum A' (e - 2) +
          ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1)) - 2 := by
      have hA'w : walkSum A' (e - 2) - 2 =
          (walkSum A (e - 2) - 2) + walkSum A (e - 3) := by
        rw [hwalk'_pos (e - 2) (by omega), show e - 2 - 1 = e - 3 by omega]; ring
      have h4_w : (4 : ℤ) ∣ walkSum A' (e - 2) - 2 := by
        rw [hA'w]
        exact dvd_add (dvd_sub_comm.mp (Int.modEq_iff_dvd.mp h2b1))
          (dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ e by
            rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega))
            (h2a (e - 3) (by omega)))
      have h4_tail : (4 : ℤ) ∣
          ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1) :=
        dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ e by
          rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) htail_dvd
      have hadd_eq : ∀ u v : ℤ, (u + v) - 2 = (u - 2) + v := fun _ _ ↦ by ring
      rw [hadd_eq]
      exact dvd_add h4_w h4_tail
    have hterm2 : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e - 2) *
        ((walkSum A' (e - 2) +
          ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1)) - 2) := by
      have hpow_e2 : (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 2) * 4 := by
        rw [show e = (e - 2) + 2 by omega, pow_add]; norm_num
      rw [hpow_e2]
      exact mul_dvd_mul_left _ h4_sub
    have hpow_2e : (2 : ℤ) ^ (e - 2) * 2 = (2 : ℤ) ^ (e - 1) := by
      rw [← pow_succ]; congr 1; omega
    have hpow_em2 : (2 : ℤ) ^ (e - 1 - 1) = (2 : ℤ) ^ (e - 2) :=
      congrArg (fun x : ℕ ↦ (2 : ℤ) ^ x) (by omega)
    rw [hsplit, hneg1, hpow_em2]
    change (2 : ℤ) ^ e ∣
      (-2 : ℤ) ^ (e - 1) * polyTopCoeff A'.charpoly (e - 1) +
        -1 * (2 : ℤ) ^ (e - 2) * (walkSum A' (e - 2) +
          ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1))
    rw [show (-2 : ℤ) ^ (e - 1) * polyTopCoeff A'.charpoly (e - 1) +
        -1 * (2 : ℤ) ^ (e - 2) * (walkSum A' (e - 2) +
          ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1)) =
        ((-2 : ℤ) ^ (e - 1) * polyTopCoeff A'.charpoly (e - 1) - (2 : ℤ) ^ (e - 1)) -
          (2 : ℤ) ^ (e - 2) * ((walkSum A' (e - 2) +
            ∑ j ∈ Icc 1 (e - 2), polyTopCoeff A'.charpoly (e - 1 - j) * walkSum A' (j - 1)) - 2) by
      linear_combination -hpow_2e]
    exact dvd_sub hterm1 hterm2
  have hM'_e_mod :
      polyTopCoeff M'.charpoly e ≡ (2 : ℤ) ^ (e - 1) * (1 + walkSum A (e - 1))
        [ZMOD (2 : ℤ) ^ e] := by
    rw [hM'_char e, polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γ' (by omega), heven.neg_one_pow,
      one_mul]
    have h1 : (-2 : ℤ) ^ e * polyTopCoeff A'.charpoly e ≡ 0 [ZMOD (2 : ℤ) ^ e] := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, heven.neg_one_pow, one_mul]
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hsplit :
        (∑ j ∈ Icc 1 e, polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1)) =
          polyTopCoeff A'.charpoly (e - 1) * walkSum A' 0 +
            walkSum A' (e - 1) +
            ∑ j ∈ Icc 2 (e - 1), polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1) := by
      have hIcc : Icc 1 e = insert 1 (insert e (Icc 2 (e - 1))) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
        sum_insert (by simp only [mem_Icc]; omega), Nat.sub_self e,
        polyTopCoeff_monic_zero (Matrix.charpoly_monic A'), one_mul]
      ring
    have hsum_mod :
        ∑ j ∈ Icc 1 e, polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1) ≡
          1 + walkSum A (e - 1) [ZMOD 2] := by
      rw [hsplit]
      have hA0 : polyTopCoeff A'.charpoly (e - 1) * walkSum A' 0 ≡ 1 [ZMOD 2] := by
        rw [hA'_char, hwalk'_zero, hn'_eq]
        have hch2 : polyTopCoeff A.charpoly (e - 1) ≡ 1 [ZMOD 2] := by
          rcases hchar_em1 with ⟨q, hq⟩
          rcases pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e) with ⟨r, hr⟩
          rw [hr, pow_one] at hq
          rw [Int.modEq_iff_dvd]; exact ⟨1 - r * q, by linarith⟩
        have hn'2 : (1 + (n : ℤ)) ≡ 1 [ZMOD 2] := by
          have h2 : (2 : ℤ) ∣ (n : ℤ) := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ m)) hn_dvd
          rw [Int.modEq_iff_dvd]; rcases h2 with ⟨s, hs⟩; exact ⟨-s, by linarith⟩
        simpa using hch2.mul hn'2
      have hAe : walkSum A' (e - 1) ≡ walkSum A (e - 1) [ZMOD 2] := by
        rw [hwalk'_pos (e - 1) (by omega), hws]
        rcases h2_walk_em2 with ⟨s, hs⟩
        rw [Int.modEq_iff_dvd]; exact ⟨-s, by linarith⟩
      have hmid2 :
          ∑ j ∈ Icc 2 (e - 1), polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1) ≡
            0 [ZMOD 2] := by
        refine Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun j hj ↦ ?_)
        rw [mem_Icc] at hj
        exact dvd_mul_of_dvd_right (hwalk'_even (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)) _
      simpa using (hA0.add hAe).add hmid2
    have hmul : (2 : ℤ) ^ (e - 1) *
        ∑ j ∈ Icc 1 e, polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1) ≡
          (2 : ℤ) ^ (e - 1) * (1 + walkSum A (e - 1)) [ZMOD (2 : ℤ) ^ e] := by
      rcases Int.modEq_iff_dvd.mp hsum_mod with ⟨s, hs⟩
      rw [Int.modEq_iff_dvd, show (2 : ℤ) ^ (e - 1) * (1 + walkSum A (e - 1)) -
        (2 : ℤ) ^ (e - 1) * ∑ j ∈ Icc 1 e,
          polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1) =
        (2 : ℤ) ^ (e - 1) * (1 + walkSum A (e - 1) -
          ∑ j ∈ Icc 1 e, polyTopCoeff A'.charpoly (e - j) * walkSum A' (j - 1)) by ring, hs,
        show (2 : ℤ) ^ (e - 1) * (2 * s) = (2 : ℤ) ^ e * s by
          rw [show (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 1) * 2 by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]]; ring]
      exact dvd_mul_right _ _
    simpa using h1.add hmul
  have hn_even : Even n := by
    have h2 : (2 : ℤ) ∣ (n : ℤ) := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ m)) hn_dvd
    exact even_iff_two_dvd.mpr (by exact_mod_cast h2)
  have hodd_n' : Odd n' := by rcases hn_even with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hodd_e1 : Odd (e + 1) := by rcases heven with ⟨r, rfl⟩; exact ⟨r, by omega⟩
  have hrel := polyTopCoeff_charpoly_skew_odd_modEq hM'_mem
    (mem_Icc.mpr ⟨by omega, (by omega : e + 1 ≤ n')⟩) hodd_e1 hodd_n'
  have hn'sub : n' - (e + 1) + 1 = n' - e := by omega
  rw [Nat.add_sub_cancel, hn'sub] at hrel
  have hchoose_e : (2 : ℤ) ^ e ∣ (n.choose e : ℤ) :=
    two_pow_dvd_choose_of_dvd (by omega : 1 ≤ e)
      (by have := padicValNat_two_factorial_mono (by omega : e ≤ e + 1); omega) hn_dvd
  have hchoose_e1 : (2 : ℤ) ^ e ∣ (n'.choose (e + 1) : ℤ) := by
    rw [hn'_eq, add_comm 1 n, Nat.choose_succ_succ]
    push_cast
    exact dvd_add hchoose_e
      (two_pow_dvd_choose_of_dvd (by omega : 1 ≤ e + 1) (by rw [hm_eq]) hn_dvd)
  have hsum_range_dvd : (2 : ℤ) ^ e ∣
      ∑ i ∈ range e, ((n' - i).choose (n' - (e + 1)) : ℤ) * polyTopCoeff M'.charpoly i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [mem_range] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i ≤ e - 1)) with rfl | rfl | hi2
    · rw [Nat.sub_zero, Nat.choose_symm (by omega : e + 1 ≤ n'),
        polyTopCoeff_charpoly_unitDiag_zero hM'_unit, mul_one]
      exact hchoose_e1
    · rw [hn'_eq, show 1 + n - 1 = n by omega, show 1 + n - (e + 1) = n - e by omega,
        Nat.choose_symm hn_ge, polyTopCoeff_charpoly_unitDiag_one hM'_unit]
      exact dvd_mul_of_dvd_left hchoose_e _
    · rcases eq_or_lt_of_le hi2.2 with rfl | hlt
      · exact dvd_mul_of_dvd_right hM'_em1 _
      · exact dvd_mul_of_dvd_right (hM'_prefix i (mem_Icc.mpr ⟨hi2.1, by omega⟩)) _
  have hMe_dvd : (2 : ℤ) ^ e ∣ polyTopCoeff M'.charpoly e := by
    have hmul_dvd : (2 : ℤ) ^ e ∣ ((n' - e : ℕ) : ℤ) * polyTopCoeff M'.charpoly e := by
      have hsub := hrel.sub (Int.modEq_zero_iff_dvd.mpr hsum_range_dvd)
      simpa using Int.modEq_zero_iff_dvd.mp hsub
    have hndvd_ne : ¬ (2 : ℤ) ∣ ((n' - e : ℕ) : ℤ) := by
      rcases hodd_n' with ⟨a1, ha1⟩; rcases heven with ⟨a2, ha2⟩; omega
    exact (Int.prime_two.coprime_iff_not_dvd.mpr hndvd_ne).pow_left.dvd_of_dvd_mul_left hmul_dvd
  have h2b2 : walkSum A (e - 1) ≡ 1 [ZMOD 2] := by
    have hpow_dvd : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e - 1) * (1 + walkSum A (e - 1)) :=
      Int.modEq_zero_iff_dvd.mp (hM'_e_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hMe_dvd))
    have hpow_e : (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 1) * 2 := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [hpow_e] at hpow_dvd
    have h2 : (2 : ℤ) ∣ 1 + walkSum A (e - 1) :=
      (mul_dvd_mul_iff_left (pow_ne_zero (e - 1) (by norm_num : (2 : ℤ) ≠ 0))).mp hpow_dvd
    rw [Int.modEq_iff_dvd]
    rcases h2 with ⟨s, hs⟩
    exact ⟨1 - s, by linarith⟩
  rw [isLiftTournamentTypeII_def]
  exact ⟨htourn, by omega, h2a, h2b1, h2b2, h2c⟩

/-- Existence of an $e$-lift tournament of type II on `Fin n` for every even integer $e \ge 6$. -/
theorem exists_liftTournamentTypeII {e : ℕ} (he : 6 ≤ e) (heven : Even e) :
    ∃ n : ℕ, ∃ D : Digraph (Fin n), IsLiftTournamentTypeII D e := by
  rcases exists_almostTransitiveJoin_liftTournamentTypeII he heven with ⟨a, ha⟩
  let Γ := tournamentIndexedJoin a (fun t : Fin (e - 1) ↦ almostTransitiveTournament (t : ℕ))
  exact ⟨Fintype.card (Σ t : Fin (e - 1), Fin (a t) × Fin ((t : ℕ) + 2)), digraphOnFin Γ,
    isLiftTournamentTypeII_of_iso (digraphIsoFin Γ) ha⟩

end Papers.arxiv_2511_08333
