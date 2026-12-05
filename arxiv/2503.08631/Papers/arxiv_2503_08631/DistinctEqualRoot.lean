module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.IndefiniteOrbits
public import Papers.arxiv_2503_08631.EqualCurvatures
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Distinct-Curvature Case i ($q = c_3$), Family Pairs I/II, and Proposition 7

This module formalizes Section 4 Case i) Part 2 ($q = c_3$) of Wolfdieter Lang,
*On Positive Integer Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under
standard Lean axioms: Lemma 8, Example 7 ($s = 119$), Lemmata 11–14, Definition 3, Example 8
($s = 17$), Note 2, Corollary 3, Proposition 7, the complete Case i) primitive $DS$-triple
bijection (`caseIPrimitiveTriplesOfS`), and the Table 2 gap at $c_3 = 8$.

## Main declarations

* `indefRpaf_neg_sq_not_isGaussReduced`, `indefRpaf_neg_sq_reaches_principal`,
  `sqCongruenceRoots_two_sq_nonempty_iff`, `indefRpaf_neg_sq_conjugate_pairs`:
  non-reducedness, reduction to $F_p = [1, 2, -1]$, conjugate pairing, and even positive count of
  `rpapf`s for $k = -s^2$ (Lemma 8).
* `example_7_s_119`, `example_8_s_17`:
  explicit verification of congruence roots, `rpapf`s, $\mathbf{R}(t)$-chains, Equation (39)
  vectors, fundamental solutions, and primitive $DS$-triples for $s = 119$ and $s = 17$.
* `pellNegSq_ratio_lt_sqrt_two`, `posFundProperIndefSolutions_sq_lt`,
  `lemma_11_ratio_and_ppfs`, `existsUnique_family_orbit_of_pellNegSq`,
  `cor_3_lower_bound`, `cor_3_lower_bound_and_sharpness`:
  ratio bound $|X| / Y < \sqrt{2}$, fundamental box $0 < \widehat{X} < \widehat{Y} < s$,
  unique Family I/II orbit decomposition, and sharp lower bound
  $\lceil s / \sqrt{2} \rceil \le Y$ (Lemmata 11–14, Definition 3, Note 2, Corollary 3).
* `pellNegSq_one_classification`, `posFundProperIndefSolutions_sq_of_even`,
  `posFundProperIndefSolutions_sq_nonempty_iff`, `card_posFundProperIndefSolutions_sq`,
  `prop_7_pell_neg_sq_classification`, `improper_pellNegSq_divisors`:
  complete characterization and exact count $2^{P_1(s) + P_7(s) - 1}$ of proper solutions of
  $X^2 - 2 Y^2 = -s^2$ with $0 < X < Y$ (Proposition 7).
* `caseIPrimitiveTriplesOfS`, `caseIPrimitiveTriplesOfS_eq_image`,
  `caseI_primitive_dsTriple_iff`, `caseI_primitive_dsTriple_iff_ppfs`,
  `card_caseIPrimitiveTriplesOfS`, `table2_c3_eight_empty`:
  finite fiber and complete bijection between Case i) primitive $DS$-triples and positive proper
  fundamental solutions, exact count, and Table 2 verification at $c_3 = 8$.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 4, Lemma 8 (lines 578–596): `indefRpaf_neg_sq_not_isGaussReduced`,
  `indefRpaf_neg_sq_reaches_principal`, `sqCongruenceRoots_two_sq_nonempty_iff`,
  `indefRpaf_neg_sq_conjugate_pairs`.
* Section 4, Example 7 (lines 598–600): `example_7_s_119`.
* Section 4, Lemma 11 (lines 635–659): `pellNegSq_ratio_lt_sqrt_two`,
  `posFundProperIndefSolutions_sq_lt`, `lemma_11_ratio_and_ppfs`.
* Section 4, Definition 3, Example 8, Lemmata 12–14, Note 2, Corollary 3 (lines 662–746):
  `existsUnique_family_orbit_of_pellNegSq`, `example_8_s_17`, `cor_3_lower_bound`,
  `cor_3_lower_bound_and_sharpness`.
* Section 4, Proposition 7, Table 3, and Table 2 `c_3 = 8` (lines 497–502, 748–774, 1437):
  `pellNegSq_one_classification`, `posFundProperIndefSolutions_sq_of_even`,
  `posFundProperIndefSolutions_sq_nonempty_iff`, `card_posFundProperIndefSolutions_sq`,
  `prop_7_pell_neg_sq_classification`, `improper_pellNegSq_divisors`,
  `caseIPrimitiveTriplesOfS`, `caseIPrimitiveTriplesOfS_eq_image`,
  `caseI_primitive_dsTriple_iff`, `caseI_primitive_dsTriple_iff_ppfs`,
  `card_caseIPrimitiveTriplesOfS`, `table2_c3_eight_empty`.
-/

public section

namespace Papers.arxiv_2503_08631

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

private theorem neg_sq_natCast (s : ℕ) : -(s : ℤ) ^ 2 = -((s ^ 2 : ℕ) : ℤ) := by
  push_cast; ring

private theorem indefRpaf_eq_mk {D k : ℤ} {j : ℕ} (c : ℤ) (hk : k ≠ 0)
    (hc : (j : ℤ) ^ 2 - D = k * c) : indefRpaf D k j = ⟨k, 2 * (j : ℤ), c⟩ := by
  ext <;> simp only [indefRpaf_a, indefRpaf_b, indefRpaf_c]
  rw [hc, Int.mul_ediv_cancel_left _ hk]

private theorem neg_matrixBSL_inv_eq : (-matrixBSL)⁻¹ = -matrixBSL⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])

private theorem neg_matrixBSL_conj_eq :
    (-matrixBSL) * (-matrixAutoSL) * (-matrixBSL)⁻¹ = matrixAutoPrimeSL := by
  rw [neg_matrixBSL_inv_eq, matrixAutoPrimeSL_def]
  simp [mul_neg, neg_mul]

/-! ### Lemma 8: Representative Parallel Primitive Forms for $k = -s^2$ -/

/-- **Lemma 8a** (`DescartesSteiner.tex`, lines 581, 589–591): for every $s \ge 2$ and every
congruence root $j \in \mathrm{sqCongruenceRoots}\ 2\ (s^2)$, the representative parallel form
$F_{pa}(2, -s^2, j)$ is not Gauss-reduced. -/
theorem indefRpaf_neg_sq_not_isGaussReduced {s j : ℕ} (hs : 2 ≤ s)
    (hj : j ∈ sqCongruenceRoots 2 (s ^ 2)) :
    ¬ (indefRpaf 2 (-(s : ℤ) ^ 2) j).IsGaussReduced := by
  intro hred
  set f := indefRpaf 2 (-(s : ℤ) ^ 2) j
  have hdvd_nat : ((s ^ 2 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 - 2) := (mem_sqCongruenceRoots.mp hj).2
  have hdvd : (-(s : ℤ) ^ 2) ∣ ((j : ℤ) ^ 2 - 2) := by
    rw [neg_sq_natCast]; exact neg_dvd.mpr hdvd_nat
  have hsq_lt := hred.sq_abs_add_abs_lt
  have hdisc : f.discrim = 8 := by simpa using discrim_indefRpaf hdvd
  rw [hdisc] at hsq_lt
  have hac_abs : |f.a * f.c| < 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg f.a, abs_nonneg f.c, sq_nonneg (|f.a| - |f.c|)]
  have hac_eq : f.a * f.c = (j : ℤ) ^ 2 - 2 := by
    dsimp [f]
    rw [indefRpaf_a, indefRpaf_c]
    exact Int.mul_ediv_cancel' hdvd
  rw [hac_eq] at hac_abs
  have hj_lt : j < 2 := by
    by_contra! hge
    have : (2 : ℤ) ≤ (j : ℤ) ^ 2 - 2 := by
      have hjZ : (2 : ℤ) ≤ j := by exact_mod_cast hge
      nlinarith
    rw [abs_of_nonneg (by omega)] at hac_abs
    omega
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · norm_num at hac_abs
  · have h1 : ((s ^ 2 : ℕ) : ℤ) ∣ -1 := by simpa using hdvd_nat
    have := Int.le_of_dvd (by decide) (dvd_neg.mp h1)
    have : s ^ 2 ≥ 4 := by nlinarith
    omega

/-- **Lemma 8b** (`DescartesSteiner.tex`, lines 583, 593–594): every
$F \in \mathrm{indefRpapfs}\ 2\ (-s^2)$ reaches the principal reduced form $F_p = [1, 2, -1]$
via a chain of right-neighbor $\mathbf{R}(t)$-transformations (nonempty when $s \ge 2$). -/
theorem indefRpaf_neg_sq_reaches_principal {s : ℕ} {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ indefRpapfs 2 (-(s : ℤ) ^ 2)) :
    ∃ ts : List ℤ, rightNeighborChain f ts = principalIndefForm2 ∧ (2 ≤ s → ts ≠ []) := by
  have himg := (indefRpapfs_two_neg_eq_image (a := s ^ 2)).1
  rw [← neg_sq_natCast] at himg
  rw [himg, Finset.mem_image] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  have hdvd : (-(s : ℤ) ^ 2) ∣ ((j : ℤ) ^ 2 - 2) := by
    rw [neg_sq_natCast]; exact neg_dvd.mpr (mem_sqCongruenceRoots.mp hj).2
  have hdisc : (indefRpaf 2 (-(s : ℤ) ^ 2) j).discrim = 8 := by
    simpa using discrim_indefRpaf hdvd
  obtain ⟨ts, hts, hne⟩ := exists_rightNeighborChain_principalIndefForm2 hdisc
  refine ⟨ts, hts, fun hs2 ↦ hne fun heq ↦ ?_⟩
  exact indefRpaf_neg_sq_not_isGaussReduced hs2 hj (heq ▸ isGaussReduced_principalIndefForm2)

/-- Solvability criterion for $j^2 \equiv 2 \pmod{s^2}$ ($s \ge 2$): nonempty iff $s$ is odd and
every prime factor of $s$ satisfies $p \equiv 1$ or $7 \pmod 8$. -/
theorem sqCongruenceRoots_two_sq_nonempty_iff {s : ℕ} (hs : 2 ≤ s) :
    (sqCongruenceRoots 2 (s ^ 2)).Nonempty ↔
      Odd s ∧ ∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := by
  rw [sqCongruenceRoots_two_nonempty_iff (by nlinarith : 1 ≤ s ^ 2),
    Nat.primeFactors_pow s two_ne_zero]
  constructor
  · rintro ⟨h4, hfac⟩
    have hodd : Odd s := by
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | hodd
      · exact (h4 ⟨k ^ 2, by ring⟩).elim
      · exact hodd
    refine ⟨hodd, fun p hp ↦ hfac p hp ?_⟩
    rintro rfl
    have h2s : 2 ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hmod := Nat.odd_iff.mp hodd
    omega
  · rintro ⟨hodd, hfac⟩
    refine ⟨fun h4 ↦ ?_, fun p hp _ ↦ hfac p hp⟩
    have h2 : 2 ∣ s ^ 2 := dvd_trans ⟨2, by ring⟩ h4
    have h2s : 2 ∣ s := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    have hmod := Nat.odd_iff.mp hodd
    omega

/-- **Lemma 8c** (`DescartesSteiner.tex`, lines 585, 596): for $s \ge 3$ with $s^2$ solvable,
roots $j \in \mathrm{sqCongruenceRoots}\ 2\ (s^2)$ pair into distinct conjugates $j$ and
$s^2 - j$, yielding distinct `rpapf`s, and the total count
$|\mathrm{indefRpapfs}\ 2\ (-s^2)| = 2^{P_1(s) + P_7(s)}$ is positive and even. -/
theorem indefRpaf_neg_sq_conjugate_pairs {s : ℕ} (hs : 3 ≤ s)
    (hsol : (sqCongruenceRoots 2 (s ^ 2)).Nonempty) :
    (∀ j ∈ sqCongruenceRoots 2 (s ^ 2),
        s ^ 2 - j ∈ sqCongruenceRoots 2 (s ^ 2) ∧ j ≠ s ^ 2 - j ∧
          indefRpaf 2 (-(s : ℤ) ^ 2) j ≠ indefRpaf 2 (-(s : ℤ) ^ 2) (s ^ 2 - j)) ∧
      (indefRpapfs 2 (-(s : ℤ) ^ 2)).card =
        2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s) ∧
      0 < (indefRpapfs 2 (-(s : ℤ) ^ 2)).card ∧
      Even (indefRpapfs 2 (-(s : ℤ) ^ 2)).card := by
  have hs2 : 3 ≤ s ^ 2 := by nlinarith
  have hpair : ∀ j ∈ sqCongruenceRoots 2 (s ^ 2),
      s ^ 2 - j ∈ sqCongruenceRoots 2 (s ^ 2) ∧ j ≠ s ^ 2 - j ∧
        indefRpaf 2 (-(s : ℤ) ^ 2) j ≠ indefRpaf 2 (-(s : ℤ) ^ 2) (s ^ 2 - j) := by
    intro j hj
    obtain ⟨hj0, hne⟩ := pos_and_ne_sub_of_mem_sqCongruenceRoots (Or.inl rfl) hs2 hj
    refine ⟨sub_mem_sqCongruenceRoots hj hj0, hne, fun hform ↦ hne ?_⟩
    have hb := congrArg BinaryQuadraticForm.b hform
    simp only [indefRpaf_b] at hb
    omega
  have himg := (indefRpapfs_two_neg_eq_image (a := s ^ 2)).2
  rw [← neg_sq_natCast] at himg
  have hcard : (indefRpapfs 2 (-(s : ℤ) ^ 2)).card =
      2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s) := by
    rw [himg, card_sqCongruenceRoots_two_of_nonempty (by omega) hsol,
      primeFactorsMod8Count_pow (by decide : 0 < 2),
      primeFactorsMod8Count_pow (by decide : 0 < 2)]
  have hfac := ((sqCongruenceRoots_two_sq_nonempty_iff (by omega)).mp hsol).2
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
  have hp_mem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hps, by omega⟩
  have hP_pos : 1 ≤ primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s := by
    have hcnt (r : ℕ) (hr : p % 8 = r) : 0 < primeFactorsMod8Count r s := by
      rw [primeFactorsMod8Count_def, Finset.card_pos]
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hr⟩⟩
    rcases hfac p hp_mem with h1 | h7
    · exact Nat.le_add_right_of_le (hcnt 1 h1)
    · exact Nat.le_add_left_of_le (hcnt 7 h7)
  have hev : Even (2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s)) := by
    set k := primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s
    rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact ⟨2 ^ (k - 1), by ring⟩
  exact ⟨hpair, hcard, by rw [hcard]; positivity, hcard ▸ hev⟩

/-! ### Example 7 ($s = 119$) and Step Helpers -/

private theorem rnForm_step (a b c t b' c' : ℤ) (hb : -b + 2 * c * t = b')
    (hc : a - b * t + c * t ^ 2 = c') :
    rightNeighborForm ⟨a, b, c⟩ t = ⟨c, b', c'⟩ := by
  subst hb hc; rw [rightNeighborForm_eq_mk]

private theorem rnProd_inv_step (t : ℤ) (ts : List ℤ) (x y x' y' : ℤ) (hx : t * x + y = x')
    (hy : -x = y') :
    (((rightNeighborProdSL (t :: ts) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] =
      (((rightNeighborProdSL ts : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x', y'] := by
  have hmul : (((rightNeighborProdSL (t :: ts) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      (((rightNeighborProdSL ts : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (((rightNeighborSL t : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [rightNeighborProdSL_cons, mul_inv_rev, SpecialLinearGroup.coe_mul]
  rw [hmul, ← Matrix.mulVec_mulVec]; congr 1; rw [coe_rightNeighborSL_inv]; subst hx hy
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem eq39_negB_base (x y x' : ℤ) (hx : x + y = x') :
    ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((((rightNeighborProdSL ([] : List ℤ) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y]) = ![x', y] := by
  rw [rightNeighborProdSL_nil, inv_one, SpecialLinearGroup.coe_one, Matrix.one_mulVec,
    coe_neg_matrixBSL]
  subst hx; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem sqCongruenceRoots_mod_dvd {m p j : ℕ} (hp : (p : ℤ) ∣ m)
    (hd : (m : ℤ) ∣ ((j : ℤ) ^ 2 - 2)) :
    (((j % p : ℕ) : ℤ) ^ 2 - 2) % p = 0 := by
  have hpj : (p : ℤ) ∣ ((j : ℤ) ^ 2 - 2) := dvd_trans hp hd
  have hdiv : (j : ℤ) = (p : ℤ) * (j / p : ℕ) + (j % p : ℕ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  have hdiff : ((j : ℤ) ^ 2 - 2) - (((j % p : ℕ) : ℤ) ^ 2 - 2) =
      (p : ℤ) * ((j / p : ℕ) * ((j : ℤ) + (j % p : ℕ))) := by
    rw [hdiv]; ring
  exact Int.emod_eq_zero_of_dvd (by
    simpa using dvd_sub hpj ⟨(j / p : ℕ) * ((j : ℤ) + (j % p : ℕ)), hdiff⟩)

private theorem sqCongruenceRoots_two_289 :
    sqCongruenceRoots 2 289 = {45, 244} := by
  have h17 : ∀ m ∈ Finset.range 17, ((m : ℤ) ^ 2 - 2) % 17 = 0 → m = 6 ∨ m = 11 := by decide
  have hq6 : ∀ q ∈ Finset.range 17,
      (((17 * q + 6 : ℕ) : ℤ) ^ 2 - 2) % 289 = 0 → q = 14 := by decide
  have hq11 : ∀ q ∈ Finset.range 17,
      (((17 * q + 11 : ℕ) : ℤ) ^ 2 - 2) % 289 = 0 → q = 2 := by decide
  ext j
  rw [mem_sqCongruenceRoots, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, hd⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
  have h17' := h17 (j % 17) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (sqCongruenceRoots_mod_dvd ⟨17, by norm_num⟩ hd)
  have hq_lt : j / 17 < 17 := by omega
  rcases h17' with h6 | h11
  · have hj_eq : 17 * (j / 17) + 6 = j := by omega
    have hq_mem : (((17 * (j / 17) + 6 : ℕ) : ℤ) ^ 2 - 2) % 289 = 0 := by
      rw [hj_eq]; exact Int.emod_eq_zero_of_dvd hd
    have hq_val := hq6 (j / 17) (Finset.mem_range.mpr hq_lt) hq_mem
    right; omega
  · have hj_eq : 17 * (j / 17) + 11 = j := by omega
    have hq_mem : (((17 * (j / 17) + 11 : ℕ) : ℤ) ^ 2 - 2) % 289 = 0 := by
      rw [hj_eq]; exact Int.emod_eq_zero_of_dvd hd
    have hq_val := hq11 (j / 17) (Finset.mem_range.mpr hq_lt) hq_mem
    left; omega

private theorem sqCongruenceRoots_two_14161 :
    sqCongruenceRoots 2 14161 = {2068, 3224, 10937, 12093} := by
  have h49 : ∀ m ∈ Finset.range 49, ((m : ℤ) ^ 2 - 2) % 49 = 0 → m = 10 ∨ m = 39 := by decide
  have h289 : ∀ m ∈ Finset.range 289, ((m : ℤ) ^ 2 - 2) % 289 = 0 → m = 45 ∨ m = 244 := by
    intro m hm hmod
    have hmem : m ∈ sqCongruenceRoots 2 289 :=
      mem_sqCongruenceRoots.mpr ⟨Finset.mem_range.mp hm, Int.dvd_of_emod_eq_zero hmod⟩
    rw [sqCongruenceRoots_two_289, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  ext j
  rw [mem_sqCongruenceRoots]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, hd⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
  have h49' := h49 (j % 49) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (sqCongruenceRoots_mod_dvd ⟨289, by norm_num⟩ hd)
  have h289' := h289 (j % 289) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (sqCongruenceRoots_mod_dvd ⟨49, by norm_num⟩ hd)
  rcases h49' with h49' | h49' <;> rcases h289' with h289' | h289'
  · have : j = 2068 := by omega
    simp [this]
  · have : j = 10937 := by omega
    simp [this]
  · have : j = 3224 := by omega
    simp [this]
  · have : j = 12093 := by omega
    simp [this]

/-- **Example 7** (`DescartesSteiner.tex`, lines 598–600): for $s = 119 = 7 \cdot 17$
($k = -14161$), the congruence $j^2 \equiv 2 \pmod{14161}$ has $4$ roots
`{2068, 3224, 10937, 12093}` yielding $4$ `rpapf`s reducing to $[1, 2, -1]$, Equation (39)
fundamental vectors `(41, 89)`, `(-41, 89)`, `(79, 101)`, and `(-79, 101)`, positive proper
fundamental solutions `{(41, 89), (79, 101)}`, and primitive $DS$-triples `[24, 65, 104]`
($q = 104$) and `[11, 90, 110]` ($q = 110$). -/
theorem example_7_s_119 :
    sqCongruenceRoots 2 14161 = {2068, 3224, 10937, 12093} ∧
      indefRpapfs 2 (-14161) =
        {⟨-14161, 4136, -302⟩, ⟨-14161, 24186, -10327⟩,
          ⟨-14161, 6448, -734⟩, ⟨-14161, 21874, -8447⟩} ∧
      rightNeighborChain (indefRpaf 2 (-14161) 2068) [-6, 2, 2, 2, 2, 2, 3, 1] =
        principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-14161) 12093) [-1, 6, 7, 2, 2] =
        principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-14161) 3224) [-4, 3, 3, 2, 2, 2, 1] =
        principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-14161) 10937) [-1, 4, 2, 3, 5, 2] =
        principalIndefForm2 ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL)
          (rightNeighborProdSL [-6, 2, 2, 2, 2, 2, 3, 1]) 0 = ![41, 89] ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL)
          (rightNeighborProdSL [-1, 6, 7, 2, 2]) 0 = ![-41, 89] ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL)
          (rightNeighborProdSL [-4, 3, 3, 2, 2, 2, 1]) 0 = ![79, 101] ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL)
          (rightNeighborProdSL [-1, 4, 2, 3, 5, 2]) 0 = ![-79, 101] ∧
      posFundProperIndefSolutions 14161 = {(41, 89), (79, 101)} ∧
      IsPrimitiveDSTriple 24 65 104 ∧ dsRoot 24 65 104 = 104 ∧
      IsPrimitiveDSTriple 11 90 110 ∧ dsRoot 11 90 110 = 110 := by
  have himg := indefRpapfs_two_neg_eq_image (a := 14161)
  norm_num at himg
  have hrp : indefRpapfs 2 (-14161) =
      {⟨-14161, 4136, -302⟩, ⟨-14161, 24186, -10327⟩,
        ⟨-14161, 6448, -734⟩, ⟨-14161, 21874, -8447⟩} := by
    rw [himg.1, sqCongruenceRoots_two_14161]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [indefRpaf_eq_mk (-302) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-734) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-8447) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-10327) (by norm_num) (by norm_num)]
    norm_num
    ext f; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hpos : posFundProperIndefSolutions 14161 = {(41, 89), (79, 101)} := by
    let S : Finset (ℕ × ℕ) := {(41, 89), (79, 101)}
    have hsub : S ⊆ posFundProperIndefSolutions 14161 := by
      intro p hp
      rw [mem_posFundProperIndefSolutions]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by norm_num⟩
    have hsol : (fundProperIndefSolutions 14161).Nonempty :=
      ⟨(41, 89), mem_fundProperIndefSolutions.mpr
        ⟨Int.isCoprime_iff_gcd_eq_one.mpr (by decide), by decide, by decide, by norm_num⟩⟩
    have hcard := (card_posFundProperIndefSolutions (a := 14161) (by decide) hsol).2.2
    have h1 : primeFactorsMod8Count 1 14161 = 1 := by
      rw [show (14161 : ℕ) = 7 ^ 2 * 17 ^ 2 by decide,
        primeFactorsMod8Count_mul_of_coprime (by decide),
        primeFactorsMod8Count_pow (by decide), primeFactorsMod8Count_pow (by decide),
        primeFactorsMod8Count_prime_of_ne (by decide) (by decide),
        primeFactorsMod8Count_prime_of_eq (by decide) (by decide)]
    have h7 : primeFactorsMod8Count 7 14161 = 1 := by
      rw [show (14161 : ℕ) = 7 ^ 2 * 17 ^ 2 by decide,
        primeFactorsMod8Count_mul_of_coprime (by decide),
        primeFactorsMod8Count_pow (by decide), primeFactorsMod8Count_pow (by decide),
        primeFactorsMod8Count_prime_of_eq (by decide) (by decide),
        primeFactorsMod8Count_prime_of_ne (by decide) (by decide)]
    rw [h1, h7] at hcard
    have hcardS : S.card = 2 := by decide
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcardS]; norm_num)).symm
  refine ⟨sqCongruenceRoots_two_14161, hrp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpos,
    IsPrimitiveDSTriple.of_dsQuadSum_eq_sq (by decide) (by decide) (by decide)
      (by rw [dsQuadSum_def]; norm_num : dsQuadSum 24 65 104 = 104 ^ 2) (by decide),
    dsRoot_eq_of_dsQuadSum_eq_sq (by decide),
    IsPrimitiveDSTriple.of_dsQuadSum_eq_sq (by decide) (by decide) (by decide)
      (by rw [dsQuadSum_def]; norm_num : dsQuadSum 11 90 110 = 110 ^ 2) (by decide),
    dsRoot_eq_of_dsQuadSum_eq_sq (by decide)⟩
  · rw [indefRpaf_eq_mk (-302) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-512) (-217) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-356) (-146) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-228) (-89) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-128) (-46) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-56) (-17) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-12) (-2) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 0 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-10327) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-3532) (-302) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-92) (-7) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-6) (-1) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-734) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-576) (-113) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-102) (-23) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-36) (-14) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-20) (-7) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-8) (-2) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 0 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-8447) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-4980) (-734) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-892) (-271) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-192) (-34) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-12) (-1) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-6) [2, 2, 2, 2, 2, 3, 1] 1 0 (-6) (-1) rfl rfl,
      rnProd_inv_step 2 [2, 2, 2, 2, 3, 1] (-6) (-1) (-13) 6 rfl rfl,
      rnProd_inv_step 2 [2, 2, 2, 3, 1] (-13) 6 (-20) 13 rfl rfl,
      rnProd_inv_step 2 [2, 2, 3, 1] (-20) 13 (-27) 20 rfl rfl,
      rnProd_inv_step 2 [2, 3, 1] (-27) 20 (-34) 27 rfl rfl,
      rnProd_inv_step 2 [3, 1] (-34) 27 (-41) 34 rfl rfl,
      rnProd_inv_step 3 [1] (-41) 34 (-89) 41 rfl rfl,
      rnProd_inv_step 1 [] (-89) 41 (-48) 89 rfl rfl,
      eq39_negB_base (-48) 89 41 rfl]
  · rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-1) [6, 7, 2, 2] 1 0 (-1) (-1) rfl rfl,
      rnProd_inv_step 6 [7, 2, 2] (-1) (-1) (-7) 1 rfl rfl,
      rnProd_inv_step 7 [2, 2] (-7) 1 (-48) 7 rfl rfl,
      rnProd_inv_step 2 [2] (-48) 7 (-89) 48 rfl rfl,
      rnProd_inv_step 2 [] (-89) 48 (-130) 89 rfl rfl,
      eq39_negB_base (-130) 89 (-41) rfl]
  · rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-4) [3, 3, 2, 2, 2, 1] 1 0 (-4) (-1) rfl rfl,
      rnProd_inv_step 3 [3, 2, 2, 2, 1] (-4) (-1) (-13) 4 rfl rfl,
      rnProd_inv_step 3 [2, 2, 2, 1] (-13) 4 (-35) 13 rfl rfl,
      rnProd_inv_step 2 [2, 2, 1] (-35) 13 (-57) 35 rfl rfl,
      rnProd_inv_step 2 [2, 1] (-57) 35 (-79) 57 rfl rfl,
      rnProd_inv_step 2 [1] (-79) 57 (-101) 79 rfl rfl,
      rnProd_inv_step 1 [] (-101) 79 (-22) 101 rfl rfl,
      eq39_negB_base (-22) 101 79 rfl]
  · rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-1) [4, 2, 3, 5, 2] 1 0 (-1) (-1) rfl rfl,
      rnProd_inv_step 4 [2, 3, 5, 2] (-1) (-1) (-5) 1 rfl rfl,
      rnProd_inv_step 2 [3, 5, 2] (-5) 1 (-9) 5 rfl rfl,
      rnProd_inv_step 3 [5, 2] (-9) 5 (-22) 9 rfl rfl,
      rnProd_inv_step 5 [2] (-22) 9 (-101) 22 rfl rfl,
      rnProd_inv_step 2 [] (-101) 22 (-180) 101 rfl rfl,
      eq39_negB_base (-180) 101 (-79) rfl]

/-! ### Lemmata 11–14, Definition 3, Example 8, Note 2, and Corollary 3 -/

/-- **Lemma 11a** (`DescartesSteiner.tex`, lines 638–641): any real solution of
$X^2 - 2 Y^2 = -s^2$ ($s \ge 1$, $Y > 0$) satisfies $|X| / Y < \sqrt{2}$ with exact ratio
identities. -/
theorem pellNegSq_ratio_lt_sqrt_two {X Y : ℝ} {s : ℕ} (hs : 1 ≤ s) (hY : 0 < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -(s : ℝ) ^ 2) :
    |X| / Y = Real.sqrt 2 * Real.sqrt (1 - 1 / 2 * ((s : ℝ) / Y) ^ 2) ∧
      |X| / Y < Real.sqrt 2 ∧
      (X ≠ 0 → |X| / Y = Real.sqrt 2 / Real.sqrt (1 + ((s : ℝ) / X) ^ 2)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  obtain ⟨h1, h2, h3⟩ := pellNeg_ratio_lt_sqrt_two hs_pos hY heq
  refine ⟨?_, h2, fun hX ↦ ?_⟩
  · convert h1 using 3; ring
  · convert h3 hX using 3; ring

/-- **Lemma 11b** (`DescartesSteiner.tex`, lines 642–645): every positive proper fundamental
solution $(\widehat{X}, \widehat{Y}) \in \mathrm{posFundProperIndefSolutions}(s^2)$ satisfies
$0 < \widehat{X} < \widehat{Y} < s$. -/
theorem posFundProperIndefSolutions_sq_lt {s : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ posFundProperIndefSolutions (s ^ 2)) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < s := by
  obtain ⟨hp1, hlt, _, heq⟩ := mem_posFundProperIndefSolutions.mp hp
  have hp_lt_R := fundProperIndefSolutions_lt_sqrt (a := s ^ 2) (X := p.1) (Y := p.2)
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hlt)
    (by exact_mod_cast heq) (Nat.cast_pos.mpr (hp1.trans hlt))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg s)] at hp_lt_R
  exact ⟨hp1, hlt, by exact_mod_cast hp_lt_R⟩

/-- **Lemma 11** (`DescartesSteiner.tex`, lines 635–659): combined ratio bound $|X| / Y < \sqrt{2}$
and fundamental solution box $0 < \widehat{X} < \widehat{Y} < s$ ($s \ge 2$). -/
theorem lemma_11_ratio_and_ppfs {s : ℕ} (hs : 2 ≤ s) :
    (∀ X Y : ℝ, 0 < Y → X ^ 2 - 2 * Y ^ 2 = -(s : ℝ) ^ 2 →
      |X| / Y = Real.sqrt 2 * Real.sqrt (1 - 1 / 2 * ((s : ℝ) / Y) ^ 2) ∧
        |X| / Y < Real.sqrt 2 ∧
        (X ≠ 0 → |X| / Y = Real.sqrt 2 / Real.sqrt (1 + ((s : ℝ) / X) ^ 2))) ∧
      ∀ p ∈ posFundProperIndefSolutions (s ^ 2), 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < s :=
  ⟨fun _ _ hY heq ↦ pellNegSq_ratio_lt_sqrt_two (by omega) hY heq,
    fun _ hp ↦ posFundProperIndefSolutions_sq_lt hp⟩

/-- **Definition 3 and Lemmata 12–14 / Note 2** (`DescartesSteiner.tex`, lines 662–746): for
$s \ge 2$, every proper solution $(X, Y)$ of $X^2 - 2 Y^2 = -s^2$ with $Y > 0$ lies in either
`familyIOrbit p.1 p.2 i` or `familyIIOrbit p.1 p.2 i` for a unique
$p \in \mathrm{posFundProperIndefSolutions}(s^2)$ and unique $i \in \mathbb{Z}$, with conjugate
symmetry, unique $0 < X < Y$ at Family I $i = 0$, and strictly increasing $X_i$. -/
theorem existsUnique_family_orbit_of_pellNegSq {s : ℕ} (hs : 2 ≤ s) {X Y : ℤ}
    (hcop : IsCoprime X Y) (hY : 0 < Y) (heq : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    (∃! pair : ℤ × (ℕ × ℕ), pair.2 ∈ posFundProperIndefSolutions (s ^ 2) ∧
        (![X, Y] = familyIOrbit pair.2.1 pair.2.2 pair.1 ∨
          ![X, Y] = familyIIOrbit pair.2.1 pair.2.2 pair.1)) ∧
      (∀ p ∈ posFundProperIndefSolutions (s ^ 2),
        (∀ i : ℤ, familyIIOrbit p.1 p.2 i 0 = -familyIOrbit p.1 p.2 (-i) 0 ∧
          familyIIOrbit p.1 p.2 i 1 = familyIOrbit p.1 p.2 (-i) 1) ∧
        (∀ i : ℤ, 0 < familyIOrbit p.1 p.2 i 0 ∧
          familyIOrbit p.1 p.2 i 0 < familyIOrbit p.1 p.2 i 1 ↔ i = 0) ∧
        (∀ i : ℤ, ¬ (0 < familyIIOrbit p.1 p.2 i 0 ∧
          familyIIOrbit p.1 p.2 i 0 < familyIIOrbit p.1 p.2 i 1)) ∧
        StrictMono (fun i : ℤ ↦ familyIOrbit p.1 p.2 i 0) ∧
        StrictMono (fun i : ℤ ↦ familyIIOrbit p.1 p.2 i 0)) := by
  have ha2 : 2 ≤ s ^ 2 := by nlinarith
  have ha3 : 3 ≤ s ^ 2 := by nlinarith
  have heq' : X ^ 2 - 2 * Y ^ 2 = -((s ^ 2 : ℕ) : ℤ) := by rw [← neg_sq_natCast]; exact heq
  obtain ⟨⟨i, q⟩, ⟨hq_mem, hvec⟩, huniq⟩ :=
    existsUnique_zpow_fundProperIndefSolutions ha2 hcop hY heq'
  have hsol : (fundProperIndefSolutions (s ^ 2)).Nonempty := ⟨q, hq_mem⟩
  have hq0_ne : q.1 ≠ 0 := (card_posFundProperIndefSolutions ha3 hsol).1 q hq_mem
  have hq_mem' := mem_fundProperIndefSolutions.mp hq_mem
  have hq_pos : 0 < q.2 := hq_mem'.2.2.1
  have hq_abs : |q.1| < q.2 := hq_mem'.2.1
  have hq_cop : IsCoprime q.1 q.2 := hq_mem'.1
  have hq_eq : q.1 ^ 2 - 2 * q.2 ^ 2 = -((s ^ 2 : ℕ) : ℤ) := hq_mem'.2.2.2
  have hp_mem : (q.1.natAbs, q.2.natAbs) ∈ posFundProperIndefSolutions (s ^ 2) := by
    rw [mem_posFundProperIndefSolutions]
    refine ⟨Int.natAbs_pos.mpr hq0_ne, ?_, Int.isCoprime_iff_gcd_eq_one.mp hq_cop, ?_⟩
    · zify; rw [abs_of_pos hq_pos]; exact hq_abs
    · dsimp only; rw [Int.natAbs_sq, Int.natAbs_sq]; exact hq_eq
  have hex : ∃ pair : ℤ × (ℕ × ℕ), pair.2 ∈ posFundProperIndefSolutions (s ^ 2) ∧
      (![X, Y] = familyIOrbit pair.2.1 pair.2.2 pair.1 ∨
        ![X, Y] = familyIIOrbit pair.2.1 pair.2.2 pair.1) := by
    refine ⟨(i, (q.1.natAbs, q.2.natAbs)), hp_mem, ?_⟩
    rcases lt_or_gt_of_ne hq0_ne with hneg | hpos
    · right
      rw [familyIIOrbit_def, Int.ofNat_natAbs_of_nonpos hneg.le,
        Int.natAbs_of_nonneg hq_pos.le, neg_neg]
      exact hvec
    · left
      rw [familyIOrbit_def, Int.natAbs_of_nonneg hpos.le, Int.natAbs_of_nonneg hq_pos.le]
      exact hvec
  have huniq_pair : ∃! pair : ℤ × (ℕ × ℕ), pair.2 ∈ posFundProperIndefSolutions (s ^ 2) ∧
      (![X, Y] = familyIOrbit pair.2.1 pair.2.2 pair.1 ∨
        ![X, Y] = familyIIOrbit pair.2.1 pair.2.2 pair.1) := by
    obtain ⟨pair, hpair⟩ := hex
    refine ⟨pair, hpair, ?_⟩
    rintro ⟨j, p⟩ ⟨hp_p, hbr⟩
    have hq_pos_mem (p₀ : ℕ × ℕ) (hp₀ : p₀ ∈ posFundProperIndefSolutions (s ^ 2)) :
        ((p₀.1 : ℤ), (p₀.2 : ℤ)) ∈ fundProperIndefSolutions (s ^ 2) := by
      obtain ⟨_, hlt, hcop_p, heq_p⟩ := mem_posFundProperIndefSolutions.mp hp₀
      rw [mem_fundProperIndefSolutions]; dsimp only
      refine ⟨Nat.isCoprime_iff_coprime.mpr hcop_p, ?_, by omega, by exact_mod_cast heq_p⟩
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hlt
    have hq_neg_mem (p₀ : ℕ × ℕ) (hp₀ : p₀ ∈ posFundProperIndefSolutions (s ^ 2)) :
        (-(p₀.1 : ℤ), (p₀.2 : ℤ)) ∈ fundProperIndefSolutions (s ^ 2) := by
      obtain ⟨_, hlt, hcop_p, heq_p⟩ := mem_posFundProperIndefSolutions.mp hp₀
      rw [mem_fundProperIndefSolutions]; dsimp only
      refine ⟨(Nat.isCoprime_iff_coprime.mpr hcop_p).neg_left, ?_, by omega, ?_⟩
      · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hlt
      · linear_combination (by exact_mod_cast heq_p :
          ((p₀.1 : ℤ) ^ 2 - 2 * (p₀.2 : ℤ) ^ 2 = -((s ^ 2 : ℕ) : ℤ)))
    have h1 : ∃ sig : ℤ × ℤ, (pair.1, sig) = (i, q) ∧
        (sig = ((pair.2.1 : ℤ), (pair.2.2 : ℤ)) ∨
          sig = (-(pair.2.1 : ℤ), (pair.2.2 : ℤ))) := by
      rcases hpair.2 with hI | hII
      · rw [familyIOrbit_def] at hI
        exact ⟨_, huniq (pair.1, (pair.2.1, pair.2.2)) ⟨hq_pos_mem _ hpair.1, hI⟩, Or.inl rfl⟩
      · rw [familyIIOrbit_def] at hII
        exact ⟨_, huniq (pair.1, (-(pair.2.1 : ℤ), pair.2.2)) ⟨hq_neg_mem _ hpair.1, hII⟩,
          Or.inr rfl⟩
    have h2 : ∃ sig : ℤ × ℤ, (j, sig) = (i, q) ∧
        (sig = ((p.1 : ℤ), (p.2 : ℤ)) ∨ sig = (-(p.1 : ℤ), (p.2 : ℤ))) := by
      rcases hbr with hI | hII
      · rw [familyIOrbit_def] at hI
        exact ⟨_, huniq (j, (p.1, p.2)) ⟨hq_pos_mem _ hp_p, hI⟩, Or.inl rfl⟩
      · rw [familyIIOrbit_def] at hII
        exact ⟨_, huniq (j, (-(p.1 : ℤ), p.2)) ⟨hq_neg_mem _ hp_p, hII⟩, Or.inr rfl⟩
    obtain ⟨s1, hs1_eq, hs1_or⟩ := h1
    obtain ⟨s2, hs2_eq, hs2_or⟩ := h2
    have hpair_eq := hs2_eq.trans hs1_eq.symm
    have hj_eq : j = pair.1 := congrArg Prod.fst hpair_eq
    have hs_eq : s2 = s1 := congrArg Prod.snd hpair_eq
    have hp_snd : (p.2 : ℤ) = (pair.2.2 : ℤ) := by
      rcases hs1_or with rfl | rfl <;> rcases hs2_or with rfl | rfl <;>
        exact congrArg Prod.snd hs_eq
    have hp_fst : (p.1 : ℤ) = (pair.2.1 : ℤ) := by
      have hp1_pos : 0 < p.1 := (mem_posFundProperIndefSolutions.mp hp_p).1
      have hpair1_pos : 0 < pair.2.1 := (mem_posFundProperIndefSolutions.mp hpair.1).1
      have hf := congrArg Prod.fst hs_eq
      rcases hs1_or with rfl | rfl <;> rcases hs2_or with rfl | rfl <;> dsimp at hf <;> omega
    exact Prod.ext hj_eq (Prod.ext (Int.ofNat.inj hp_fst) (Int.ofNat.inj hp_snd))
  refine ⟨huniq_pair, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hlt, _, heq_p⟩ := mem_posFundProperIndefSolutions.mp hp
  have hX' : (0 : ℤ) < p.1 := by exact_mod_cast hp1
  have hXY' : (p.1 : ℤ) < p.2 := by exact_mod_cast hlt
  have hY' : (0 : ℤ) < p.2 := by omega
  have hneg' : (p.1 : ℤ) ^ 2 - 2 * (p.2 : ℤ) ^ 2 < 0 := by
    have : (p.1 : ℤ) ^ 2 < (p.2 : ℤ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨fun i ↦ familyIIOrbit_eq_neg_fst_familyIOrbit p.1 p.2 i, fun i ↦ ?_, fun i ↦ ?_,
    familyIOrbit_strictMono_fst hY' hneg', familyIIOrbit_strictMono_fst hY' hneg'⟩
  · refine ⟨fun ⟨h0, h01⟩ ↦ ?_, fun hi ↦ (familyIOrbit_regions hX' hXY' i).1 hi⟩
    rcases lt_trichotomy i 0 with hlt_i | rfl | hgt_i
    · have := (familyIOrbit_regions hX' hXY' i).2.2 hlt_i; omega
    · rfl
    · have := (familyIOrbit_regions hX' hXY' i).2.1 hgt_i; omega
  · rintro ⟨h0, h01⟩
    rcases lt_trichotomy i 0 with hlt_i | rfl | hgt_i
    · have := (familyIIOrbit_regions hX' hXY' i).2.2 hlt_i; omega
    · have := (familyIIOrbit_regions hX' hXY' 0).1 rfl; omega
    · have := (familyIIOrbit_regions hX' hXY' i).2.1 hgt_i; omega

/-- **Example 8** (`DescartesSteiner.tex`, lines 669–671): for $s = 17$ ($k = -289$), the
congruence roots are `{45, 244}`, the two conjugate `rpapf`s `[-289, 488, -206]` and
`[-289, 90, -7]` reduce via `[-1, 6, 2, 1]` and `[-6, 2, 2]` to $[1, 2, -1]$, producing Family I
`ppfs` `(7, 13)` and Family II `(-7, 13)` (with $i = 1$ solution `(31, 25)`), and primitive
$DS$-triple `[3, 10, 15]`. -/
theorem example_8_s_17 :
    sqCongruenceRoots 2 289 = {45, 244} ∧
      indefRpapfs 2 (-289) = {⟨-289, 90, -7⟩, ⟨-289, 488, -206⟩} ∧
      rightNeighborChain (indefRpaf 2 (-289) 244) [-1, 6, 2, 1] = principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-289) 45) [-6, 2, 2] = principalIndefForm2 ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [-1, 6, 2, 1]) 0 =
        ![7, 13] ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [-6, 2, 2]) 0 =
        ![-7, 13] ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [-6, 2, 2]) 1 =
        ![31, 25] ∧
      familyIOrbit 7 13 0 = ![7, 13] ∧
      familyIIOrbit 7 13 0 = ![-7, 13] ∧
      familyIIOrbit 7 13 1 = ![31, 25] ∧
      posFundProperIndefSolutions 289 = {(7, 13)} ∧
      IsPrimitiveDSTriple 3 10 15 ∧ dsRoot 3 10 15 = 15 := by
  have himg := indefRpapfs_two_neg_eq_image (a := 289)
  norm_num at himg
  have hrp : indefRpapfs 2 (-289) = {⟨-289, 90, -7⟩, ⟨-289, 488, -206⟩} := by
    rw [himg.1, sqCongruenceRoots_two_289]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [indefRpaf_eq_mk (-7) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-206) (by norm_num) (by norm_num)]
    norm_num
  have hpos : posFundProperIndefSolutions 289 = {(7, 13)} := by
    have hsub : {(7, 13)} ⊆ posFundProperIndefSolutions 289 := by
      intro p hp
      rw [Finset.mem_singleton] at hp; subst hp
      exact mem_posFundProperIndefSolutions.mpr ⟨by decide, by decide, by decide, by norm_num⟩
    have hsol : (fundProperIndefSolutions 289).Nonempty :=
      ⟨(7, 13), mem_fundProperIndefSolutions.mpr
        ⟨Int.isCoprime_iff_gcd_eq_one.mpr (by decide), by decide, by decide, by norm_num⟩⟩
    have hcard := (card_posFundProperIndefSolutions (a := 289) (by decide) hsol).2.2
    have h1 : primeFactorsMod8Count 1 289 = 1 := by
      rw [show (289 : ℕ) = 17 ^ 2 by decide, primeFactorsMod8Count_pow (by decide),
        primeFactorsMod8Count_prime_of_eq (by decide) (by decide)]
    have h7 : primeFactorsMod8Count 7 289 = 0 := by
      rw [show (289 : ℕ) = 17 ^ 2 by decide, primeFactorsMod8Count_pow (by decide),
        primeFactorsMod8Count_prime_of_ne (by decide) (by decide)]
    rw [h1, h7] at hcard
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm
  have heq39_II0 :
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [-6, 2, 2]) 0 =
        ![-7, 13] := by
    rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-6) [2, 2] 1 0 (-6) (-1) rfl rfl,
      rnProd_inv_step 2 [2] (-6) (-1) (-13) 6 rfl rfl,
      rnProd_inv_step 2 [] (-13) 6 (-20) 13 rfl rfl,
      eq39_negB_base (-20) 13 (-7) rfl]
  have heq39_II1 :
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [-6, 2, 2]) 1 =
        ![31, 25] := by
    rw [eq39Vector_two_eq_matrixAutoPrimeSL neg_matrixBSL_conj_eq, heq39_II0, zpow_one,
      matrixAutoPrimeSL_mulVec]
    norm_num
  refine ⟨sqCongruenceRoots_two_289, hrp, ?_, ?_, ?_, heq39_II0, heq39_II1,
    familyIOrbit_zero 7 13, familyIIOrbit_zero 7 13, ?_, hpos,
    IsPrimitiveDSTriple.of_dsQuadSum_eq_sq (by decide) (by decide) (by decide)
      (by rw [dsQuadSum_def]; norm_num : dsQuadSum 3 10 15 = 15 ^ 2) (by decide),
    dsRoot_eq_of_dsQuadSum_eq_sq (by decide)⟩
  · rw [indefRpaf_eq_mk (-206) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-76) (-7) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-8) (-2) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 0 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-7) (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ (-6) (-1) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step (-1) [6, 2, 1] 1 0 (-1) (-1) rfl rfl,
      rnProd_inv_step 6 [2, 1] (-1) (-1) (-7) 1 rfl rfl,
      rnProd_inv_step 2 [1] (-7) 1 (-13) 7 rfl rfl,
      rnProd_inv_step 1 [] (-13) 7 (-6) 13 rfl rfl,
      eq39_negB_base (-6) 13 7 rfl]
  · rw [familyIIOrbit_one]; norm_num

private theorem ceil_div_sqrt_two_eq {s Y : ℕ} (hY : 1 ≤ Y)
    (hlo : 2 * (Y - 1) ^ 2 < s ^ 2) (hhi : s ^ 2 ≤ 2 * Y ^ 2) :
    ⌈(s : ℝ) / Real.sqrt 2⌉ = (Y : ℤ) := by
  rw [Int.ceil_eq_iff]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hloR : 2 * ((Y : ℝ) - 1) ^ 2 < (s : ℝ) ^ 2 := by
    exact_mod_cast (by zify [hY] at hlo ⊢; exact hlo)
  have hhiR : (s : ℝ) ^ 2 ≤ 2 * (Y : ℝ) ^ 2 := by exact_mod_cast hhi
  have hY1_nn : (0 : ℝ) ≤ (Y : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have h1 : ((Y : ℝ) - 1) * Real.sqrt 2 < s := by
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : (s : ℝ) ≤ (Y : ℝ) * Real.sqrt 2 := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg s),
      ← Real.sqrt_sq (mul_nonneg hY_nn (Real.sqrt_nonneg 2)), mul_pow, hsq2]
    exact Real.sqrt_le_sqrt (by linarith)
  push_cast
  exact ⟨(lt_div_iff₀ hsqrt_pos).mpr h1, (div_le_iff₀ hsqrt_pos).mpr h2⟩

/-- **Corollary 3** (`DescartesSteiner.tex`, lines 724–728): any integer solution $(X, Y)$ of
$X^2 - 2 Y^2 = -s^2$ ($s \ge 1$, $Y > 0$) satisfies $\lceil s / \sqrt{2} \rceil \le Y$. -/
theorem cor_3_lower_bound {s : ℕ} {X Y : ℤ} (hs : 1 ≤ s) (hY : 0 < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    ⌈(s : ℝ) / Real.sqrt 2⌉ ≤ Y :=
  pellNegSq_snd_ge_ceil_div_sqrt (pellNegSq_ne_zero hs heq).1 hY heq

/-- **Corollary 3 with sharpness** (`DescartesSteiner.tex`, lines 724–731): the bound
$\lceil s / \sqrt{2} \rceil \le Y$ holds generally and is attained at
$(s, Y) \in \{(7, 5), (17, 13), (23, 17), (41, 29)\}$. -/
theorem cor_3_lower_bound_and_sharpness :
    (∀ {s : ℕ} {X Y : ℤ}, 1 ≤ s → 0 < Y → X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2 →
      ⌈(s : ℝ) / Real.sqrt 2⌉ ≤ Y) ∧
    ((1 : ℤ) ^ 2 - 2 * 5 ^ 2 = -(7 : ℤ) ^ 2 ∧ ⌈(7 : ℝ) / Real.sqrt 2⌉ = 5) ∧
    ((7 : ℤ) ^ 2 - 2 * 13 ^ 2 = -(17 : ℤ) ^ 2 ∧ ⌈(17 : ℝ) / Real.sqrt 2⌉ = 13) ∧
    ((7 : ℤ) ^ 2 - 2 * 17 ^ 2 = -(23 : ℤ) ^ 2 ∧ ⌈(23 : ℝ) / Real.sqrt 2⌉ = 17) ∧
    ((1 : ℤ) ^ 2 - 2 * 29 ^ 2 = -(41 : ℤ) ^ 2 ∧ ⌈(41 : ℝ) / Real.sqrt 2⌉ = 29) :=
  ⟨fun hs hY heq ↦ cor_3_lower_bound hs hY heq,
    ⟨by norm_num, ceil_div_sqrt_two_eq (by decide) (by decide) (by decide)⟩,
    ⟨by norm_num, ceil_div_sqrt_two_eq (by decide) (by decide) (by decide)⟩,
    ⟨by norm_num, ceil_div_sqrt_two_eq (by decide) (by decide) (by decide)⟩,
    ⟨by norm_num, ceil_div_sqrt_two_eq (by decide) (by decide) (by decide)⟩⟩

/-! ### Proposition 7 and Complete Case i) Primitive $DS$-Triple Bijection -/

/-- Edge case $s = 1$ of Proposition 7 (`DescartesSteiner.tex`, lines 501, 751–753): $(1, 1)$ is
the unique positive solution of $X^2 - 2 Y^2 = -1$ with $X \le Y$, `posFundProperIndefSolutions 1
= ∅`, and the `rpapf` $[-1, 0, 2]$ reduces via $(0, -1, 2)$ to $[1, 2, -1]$ giving $(1, 1)$ at
$i = 1$. -/
theorem pellNegSq_one_classification :
    ((1 : ℤ) ^ 2 - 2 * 1 ^ 2 = -1 ∧ IsCoprime (1 : ℤ) 1) ∧
      posFundProperIndefSolutions 1 = ∅ ∧
      fundProperIndefSolutions 1 = ∅ ∧
      (∀ X Y : ℤ, 0 < X → 0 < Y → X ^ 2 - 2 * Y ^ 2 = -1 →
        Y ≤ X ∧ (X = Y ↔ X = 1 ∧ Y = 1)) ∧
      rightNeighborChain (indefRpaf 2 (-1) 0) [0, -1, 2] = principalIndefForm2 ∧
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [0, -1, 2]) 1 = ![1, 1] := by
  have hle : ∀ X Y : ℤ, 0 < X → 0 < Y → X ^ 2 - 2 * Y ^ 2 = -1 →
      Y ≤ X ∧ (X = Y ↔ X = 1 ∧ Y = 1) := by
    intro X Y hX hY heq
    have hYX : Y ≤ X := by
      by_contra! hlt
      exact sq_sub_two_mul_sq_eq_neg_one_no_ordered.2 X Y hX hlt heq
    refine ⟨hYX, ⟨fun hxy ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩⟩
    subst hxy
    have hX2 : X ^ 2 = 1 := by linarith
    have : X ≤ 1 := by nlinarith
    omega
  have heq0 :
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [0, -1, 2]) 0 = ![-1, 1] := by
    rw [eq39Vector_zero, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      rnProd_inv_step 0 [-1, 2] 1 0 0 (-1) rfl rfl,
      rnProd_inv_step (-1) [2] 0 (-1) (-1) 0 rfl rfl,
      rnProd_inv_step 2 [] (-1) 0 (-2) 1 rfl rfl,
      eq39_negB_base (-2) 1 (-1) rfl]
  have heq_s1 :
      eq39Vector (-matrixBSL) (-matrixAutoSL) (rightNeighborProdSL [0, -1, 2]) 1 = ![1, 1] := by
    rw [eq39Vector_two_eq_matrixAutoPrimeSL neg_matrixBSL_conj_eq, heq0, zpow_one,
      matrixAutoPrimeSL_mulVec]
    norm_num
  refine ⟨sq_sub_two_mul_sq_eq_neg_one_no_ordered.1, ?_, ?_, hle, ?_, heq_s1⟩
  · ext ⟨X, Y⟩
    simp only [mem_posFundProperIndefSolutions, Finset.notMem_empty, iff_false, not_and]
    intro hX hXY _ heq
    exact sq_sub_two_mul_sq_eq_neg_one_no_ordered.2 X Y (by exact_mod_cast hX)
      (by exact_mod_cast hXY) (by exact_mod_cast heq)
  · ext ⟨X, Y⟩
    simp only [mem_fundProperIndefSolutions, Finset.notMem_empty, iff_false, not_and]
    intro _ hlt hY heq
    norm_num at heq
    have hX2 : X ^ 2 < Y ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hY])
    have hY2 : Y ^ 2 < 1 := by linarith
    have hY1 : 1 ≤ Y := by omega
    nlinarith
  · rw [indefRpaf_eq_mk 2 (by norm_num) (by norm_num), rightNeighborChain_cons,
      rnForm_step _ _ _ _ 0 (-1) rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 1 rfl rfl, rightNeighborChain_cons,
      rnForm_step _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]

/-- Even $s$ admits no proper solution to $X^2 - 2 Y^2 = -s^2$ (Proposition 7). -/
theorem posFundProperIndefSolutions_sq_of_even {s : ℕ} (hs : Even s) :
    posFundProperIndefSolutions (s ^ 2) = ∅ := by
  ext ⟨X, Y⟩
  simp only [mem_posFundProperIndefSolutions, Finset.notMem_empty, iff_false, not_and]
  intro _ _ hcop heq
  have hodd := (pellNegSq_odd_of_isCoprime (by rw [← neg_sq_natCast] at heq; exact heq)
    (Nat.isCoprime_iff_coprime.mpr hcop)).1
  exact Nat.not_even_iff_odd.mpr hodd hs

/-- Existence criterion for positive ordered proper solutions of $X^2 - 2 Y^2 = -s^2$ ($s \ge 2$,
Proposition 7): nonempty iff $s$ is odd and every prime factor of $s$ is $\equiv 1$ or
$7 \pmod 8$. -/
theorem posFundProperIndefSolutions_sq_nonempty_iff {s : ℕ} (hs : 2 ≤ s) :
    (posFundProperIndefSolutions (s ^ 2)).Nonempty ↔
      Odd s ∧ ∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := by
  have ha2 : 2 ≤ s ^ 2 := by nlinarith
  have ha3 : 3 ≤ s ^ 2 := by nlinarith
  rw [← sqCongruenceRoots_two_sq_nonempty_iff hs]
  constructor
  · rintro ⟨⟨X, Y⟩, hp⟩
    obtain ⟨hX, hXY, hcop, heq⟩ := mem_posFundProperIndefSolutions.mp hp
    have hF : (fundProperIndefSolutions (s ^ 2)).Nonempty := by
      refine ⟨((X : ℤ), (Y : ℤ)), mem_fundProperIndefSolutions.mpr ?_⟩
      dsimp only
      exact ⟨Nat.isCoprime_iff_coprime.mpr hcop,
        by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hXY,
        by omega, by exact_mod_cast heq⟩
    rw [← Finset.card_pos, ← (card_fundProperIndefSolutions_eq_card_sqCongruenceRoots ha2).1]
    exact Finset.card_pos.mpr hF
  · intro hsol
    have hF : (fundProperIndefSolutions (s ^ 2)).Nonempty := by
      rw [← Finset.card_pos, (card_fundProperIndefSolutions_eq_card_sqCongruenceRoots ha2).1]
      exact Finset.card_pos.mpr hsol
    rw [← Finset.card_pos, (card_posFundProperIndefSolutions ha3 hF).2.2]
    positivity

/-- Exact count of positive ordered proper solutions of $X^2 - 2 Y^2 = -s^2$ for solvable
$s \ge 2$ (Proposition 7). -/
theorem card_posFundProperIndefSolutions_sq {s : ℕ} (hs : 2 ≤ s)
    (hsol : (posFundProperIndefSolutions (s ^ 2)).Nonempty) :
    1 ≤ primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s ∧
      (posFundProperIndefSolutions (s ^ 2)).card =
        2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s - 1) := by
  obtain ⟨⟨X, Y⟩, hp⟩ := hsol
  obtain ⟨hX, hXY, hcop, heq⟩ := mem_posFundProperIndefSolutions.mp hp
  have hF : (fundProperIndefSolutions (s ^ 2)).Nonempty := by
    refine ⟨((X : ℤ), (Y : ℤ)), mem_fundProperIndefSolutions.mpr ?_⟩
    dsimp only
    exact ⟨Nat.isCoprime_iff_coprime.mpr hcop,
      by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hXY,
      by omega, by exact_mod_cast heq⟩
  have hcard := card_posFundProperIndefSolutions (a := s ^ 2) (by nlinarith) hF
  rw [primeFactorsMod8Count_pow (by decide : 0 < 2),
    primeFactorsMod8Count_pow (by decide : 0 < 2)] at hcard
  exact ⟨hcard.2.1, hcard.2.2⟩

/-- **Proposition 7** (`DescartesSteiner.tex`, lines 497–502, 748–772): complete classification and
count $2^{P_1(s) + P_7(s) - 1}$ of proper solutions of $X^2 - 2 Y^2 = -s^2$ with $0 < X < Y$. -/
theorem prop_7_pell_neg_sq_classification :
    (((1 : ℤ) ^ 2 - 2 * 1 ^ 2 = -1 ∧ IsCoprime (1 : ℤ) 1) ∧
        posFundProperIndefSolutions 1 = ∅ ∧
        ∀ X Y : ℤ, 0 < X → 0 < Y → X ^ 2 - 2 * Y ^ 2 = -1 →
          Y ≤ X ∧ (X = Y ↔ X = 1 ∧ Y = 1)) ∧
      (∀ s : ℕ, Even s → posFundProperIndefSolutions (s ^ 2) = ∅) ∧
      (∀ s : ℕ, 2 ≤ s →
        ((posFundProperIndefSolutions (s ^ 2)).Nonempty ↔
          Odd s ∧ ∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        ((posFundProperIndefSolutions (s ^ 2)).Nonempty →
          (posFundProperIndefSolutions (s ^ 2)).card =
            2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s - 1))) :=
  ⟨⟨pellNegSq_one_classification.1, pellNegSq_one_classification.2.1,
      pellNegSq_one_classification.2.2.2.1⟩,
    fun _ hs ↦ posFundProperIndefSolutions_sq_of_even hs,
    fun _ hs ↦ ⟨posFundProperIndefSolutions_sq_nonempty_iff hs,
      fun hsol ↦ (card_posFundProperIndefSolutions_sq hs hsol).2⟩⟩

/-- Improper solutions of $X^2 - 2 Y^2 = -s^2$ with $0 < X < Y$ (`gcd X Y > 1`) arise only from
composite $s$ having a prime divisor $p \equiv 1$ or $7 \pmod 8$ (Proposition 7 remark, line 500).
-/
theorem improper_pellNegSq_divisors {X Y s : ℕ} (hX : 0 < X) (hXY : X < Y)
    (heq : (X : ℤ) ^ 2 - 2 * (Y : ℤ) ^ 2 = -(s : ℤ) ^ 2) (hg : 1 < X.gcd Y) :
    ¬ s.Prime ∧ ∃ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := by
  set g := X.gcd Y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Y hX
  obtain ⟨Xh, hXh⟩ := Nat.gcd_dvd_left X Y
  obtain ⟨Yh, hYh⟩ := Nat.gcd_dvd_right X Y
  have hXY_sq : (X : ℤ) ^ 2 < (Y : ℤ) ^ 2 := by
    have : (0 : ℤ) ≤ X := by positivity
    have : (X : ℤ) < Y := by exact_mod_cast hXY
    nlinarith
  have hs_pos : 0 < s := by
    by_contra! h0
    have : s = 0 := by omega
    subst this
    have hY_pos : (0 : ℤ) < Y := by exact_mod_cast (hX.trans hXY)
    norm_num at heq; nlinarith
  have hg2_dvd : g ^ 2 ∣ s ^ 2 := by
    have hZ : (g : ℤ) ^ 2 * (2 * (Yh : ℤ) ^ 2 - (Xh : ℤ) ^ 2) = (s : ℤ) ^ 2 := by
      have hX' : (X : ℤ) = (g : ℤ) * Xh := by exact_mod_cast hXh
      have hY' : (Y : ℤ) = (g : ℤ) * Yh := by exact_mod_cast hYh
      rw [hX', hY'] at heq; linear_combination -heq
    have hnn : 0 ≤ 2 * (Yh : ℤ) ^ 2 - (Xh : ℤ) ^ 2 := by
      have : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
      have : (0 : ℤ) ≤ (s : ℤ) ^ 2 := by positivity
      nlinarith
    refine Int.natCast_dvd_natCast.mp ⟨(2 * (Yh : ℤ) ^ 2 - (Xh : ℤ) ^ 2).toNat, ?_⟩
    push_cast; rw [Int.toNat_of_nonneg hnn]; exact hZ.symm
  obtain ⟨sh, hsh⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hg2_dvd
  have hsh_pos : 0 < sh := by
    by_contra! h0
    have : sh = 0 := by omega
    subst this; rw [mul_zero] at hsh; omega
  have hXh_pos : 0 < Xh := Nat.pos_of_mul_pos_left (hXh ▸ hX)
  have hYh_gt : Xh < Yh := by
    have hXY' : g * Xh < g * Yh := by rw [← hXh, ← hYh]; exact hXY
    exact Nat.lt_of_mul_lt_mul_left hXY'
  have hcop : Xh.Coprime Yh := by
    have hgcd := Nat.gcd_mul_left g Xh Yh
    rw [← hXh, ← hYh] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.symm.trans (Nat.mul_one g).symm)
  have heqh : (Xh : ℤ) ^ 2 - 2 * (Yh : ℤ) ^ 2 = -(sh : ℤ) ^ 2 := by
    have hgZ : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
    have hX' : (X : ℤ) = (g : ℤ) * Xh := by exact_mod_cast hXh
    have hY' : (Y : ℤ) = (g : ℤ) * Yh := by exact_mod_cast hYh
    have hs' : (s : ℤ) = (g : ℤ) * sh := by exact_mod_cast hsh
    rw [hX', hY', hs'] at heq
    nlinarith
  have hp_mem : (Xh, Yh) ∈ posFundProperIndefSolutions (sh ^ 2) :=
    mem_posFundProperIndefSolutions.mpr ⟨hXh_pos, hYh_gt, hcop, by push_cast; exact heqh⟩
  have hsh_ne1 : sh ≠ 1 := by
    rintro rfl
    rw [one_pow, pellNegSq_one_classification.2.1] at hp_mem
    simp at hp_mem
  have hsh_ge2 : 2 ≤ sh := by omega
  have hfac := ((posFundProperIndefSolutions_sq_nonempty_iff hsh_ge2).mp ⟨(Xh, Yh), hp_mem⟩).2
  have hnot_prime : ¬ s.Prime := fun hsp ↦ by
    rcases hsp.eq_one_or_self_of_dvd g ⟨sh, hsh⟩ with hg1 | hgs
    · omega
    · have : sh = 1 := by nlinarith
      exact hsh_ne1 this
  obtain ⟨p, hp, hpsh⟩ := Nat.exists_prime_and_dvd hsh_ne1
  have hp_sh : p ∈ sh.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpsh, hsh_pos.ne'⟩
  have hp_s : p ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpsh ⟨g, by rw [mul_comm, ← hsh]⟩, hs_pos.ne'⟩
  exact ⟨hnot_prime, p, hp_s, hfac p hp_sh⟩

/-- Finite set of primitive Case i) ($q = c_3$) $DS$-triples $(c_1, c_2, c_3)$ associated with
a given parameter $s \in \mathbb{N}$ via $(c_2 - c_1)^2 - 2 (c_1 + c_2)^2 = -s^2$. -/
def caseIPrimitiveTriplesOfS (s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico 1 s) ×ˢ (Finset.Ico 1 s) ×ˢ (Finset.Ico 1 s)).filter
    (fun t ↦ IsPrimitiveDSTriple t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      dsRoot t.1 t.2.1 t.2.2 = t.2.2 ∧
      ((t.2.1 : ℤ) - t.1) ^ 2 - 2 * ((t.1 : ℤ) + t.2.1) ^ 2 = -(s : ℤ) ^ 2)

/-- Defining formula for `caseIPrimitiveTriplesOfS`. -/
theorem caseIPrimitiveTriplesOfS_def (s : ℕ) :
    caseIPrimitiveTriplesOfS s =
      ((Finset.Ico 1 s) ×ˢ (Finset.Ico 1 s) ×ˢ (Finset.Ico 1 s)).filter
        (fun t ↦ IsPrimitiveDSTriple t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          dsRoot t.1 t.2.1 t.2.2 = t.2.2 ∧
          ((t.2.1 : ℤ) - t.1) ^ 2 - 2 * ((t.1 : ℤ) + t.2.1) ^ 2 = -(s : ℤ) ^ 2) := by
  rfl

/-- Membership characterization for `caseIPrimitiveTriplesOfS` in terms of `IsPrimitiveDSTriple`
and the diagonalized Pell equation. -/
theorem mem_caseIPrimitiveTriplesOfS {s : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ caseIPrimitiveTriplesOfS s ↔
      IsPrimitiveDSTriple t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        dsRoot t.1 t.2.1 t.2.2 = t.2.2 ∧
        ((t.2.1 : ℤ) - t.1) ^ 2 - 2 * ((t.1 : ℤ) + t.2.1) ^ 2 = -(s : ℤ) ^ 2 := by
  rw [caseIPrimitiveTriplesOfS_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Ico, Finset.mem_Ico]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hprim, h12, h23, hroot, hpell⟩
    have ht1 : 0 < t.1 := hprim.isDSTriple.pos₁
    obtain ⟨_, s', hs'_pos, hs', h2q⟩ := (isPrimitiveDSTriple_caseI_iff ht1 h12).mp ⟨hprim, hroot⟩
    have hs'_sq : (s' : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
      have hid := pellDiag_sub_two_mul_add_sq (t.1 : ℤ) (t.2.1 : ℤ)
      have hs'Z : (t.1 : ℤ) ^ 2 + 6 * t.1 * t.2.1 + t.2.1 ^ 2 = (s' : ℤ) ^ 2 := by
        exact_mod_cast hs'
      linarith
    have hs_eq : s = s' := by
      have : (s : ℤ) = (s' : ℤ) := by nlinarith
      exact_mod_cast this
    subst hs_eq
    have hlt_s : t.1 + t.2.1 < s := by
      have hXY : (t.1 : ℤ) + t.2.1 < (s : ℤ) := by
        have h1 : ((t.2.1 : ℤ) - t.1) ^ 2 < ((t.1 : ℤ) + t.2.1) ^ 2 := by
          have : (0 : ℤ) < (t.2.1 : ℤ) - t.1 := by omega
          nlinarith
        have : ((t.1 : ℤ) + t.2.1) ^ 2 < (s : ℤ) ^ 2 := by linarith
        nlinarith
      exact_mod_cast hXY
    refine ⟨⟨⟨ht1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      hprim, h12, h23, hroot, hpell⟩

/-- Arithmetic membership characterization for `caseIPrimitiveTriplesOfS`. -/
@[simp, grind =]
theorem mem_caseIPrimitiveTriplesOfS_iff {s : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ caseIPrimitiveTriplesOfS s ↔
      0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1.Coprime t.2.1 ∧
        0 < s ∧ t.1 ^ 2 + 6 * t.1 * t.2.1 + t.2.1 ^ 2 = s ^ 2 ∧ 2 * t.2.2 = t.1 + t.2.1 + s := by
  rw [mem_caseIPrimitiveTriplesOfS]
  constructor
  · rintro ⟨hprim, h12, h23, hroot, hpell⟩
    obtain ⟨hcop, s', hs'_pos, hs', h2q⟩ :=
      (isPrimitiveDSTriple_caseI_iff hprim.isDSTriple.pos₁ h12).mp ⟨hprim, hroot⟩
    have hs_eq : s = s' := by
      have hid := pellDiag_sub_two_mul_add_sq (t.1 : ℤ) (t.2.1 : ℤ)
      have hs'Z : (t.1 : ℤ) ^ 2 + 6 * t.1 * t.2.1 + t.2.1 ^ 2 = (s' : ℤ) ^ 2 := by
        exact_mod_cast hs'
      have : (s : ℤ) ^ 2 = (s' : ℤ) ^ 2 := by linarith
      exact_mod_cast (by nlinarith : (s : ℤ) = (s' : ℤ))
    subst hs_eq
    exact ⟨hprim.isDSTriple.pos₁, h12, h23, hcop, hs'_pos, hs', h2q⟩
  · rintro ⟨ht1, h12, h23, hcop, hs_pos, hs, h2q⟩
    obtain ⟨hprim, hroot⟩ :=
      (isPrimitiveDSTriple_caseI_iff ht1 h12).mpr ⟨hcop, s, hs_pos, hs, h2q⟩
    have hpell : ((t.2.1 : ℤ) - t.1) ^ 2 - 2 * ((t.1 : ℤ) + t.2.1) ^ 2 = -(s : ℤ) ^ 2 := by
      have hsZ : (t.1 : ℤ) ^ 2 + 6 * t.1 * t.2.1 + t.2.1 ^ 2 = (s : ℤ) ^ 2 := by
        exact_mod_cast hs
      linear_combination -hsZ
    exact ⟨hprim, h12, h23, hroot, hpell⟩

/-- Explicit bijection image representation of `caseIPrimitiveTriplesOfS s` in terms of
`posFundProperIndefSolutions (s ^ 2)`. -/
theorem caseIPrimitiveTriplesOfS_eq_image (s : ℕ) :
    caseIPrimitiveTriplesOfS s =
      (posFundProperIndefSolutions (s ^ 2)).image
        (fun p ↦ ((p.2 - p.1) / 2, (p.2 + p.1) / 2, (p.2 + s) / 2)) := by
  ext ⟨c₁, c₂, c₃⟩
  rw [mem_caseIPrimitiveTriplesOfS_iff, Finset.mem_image]
  constructor
  · rintro ⟨hc1, h12, h23, hcop, hs_pos, hs, h2q⟩
    dsimp only at hc1 h12 h23 hcop hs h2q
    have hpell : ((c₂ : ℤ) - c₁) ^ 2 - 2 * ((c₁ : ℤ) + c₂) ^ 2 = -(s : ℤ) ^ 2 := by
      have hsZ : (c₁ : ℤ) ^ 2 + 6 * c₁ * c₂ + c₂ ^ 2 = (s : ℤ) ^ 2 := by exact_mod_cast hs
      linear_combination -hsZ
    have hcopZ := (coprime_iff_isCoprime_pellDiag rfl rfl hpell).mp hcop
    have hcop_p : (c₂ - c₁).Coprime (c₁ + c₂) := by
      rw [← Nat.isCoprime_iff_coprime]; push_cast [h12.le]; exact hcopZ
    have hpell_p :
        ((c₂ - c₁ : ℕ) : ℤ) ^ 2 - 2 * ((c₁ + c₂ : ℕ) : ℤ) ^ 2 = -((s ^ 2 : ℕ) : ℤ) := by
      push_cast [h12.le]; exact hpell
    refine ⟨(c₂ - c₁, c₁ + c₂),
      mem_posFundProperIndefSolutions.mpr ⟨by omega, by omega, hcop_p, hpell_p⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨⟨X, Y⟩, hp, hmk⟩
    obtain ⟨hX, hXY, hcop, heq⟩ := mem_posFundProperIndefSolutions.mp hp
    dsimp only at hX hXY hcop heq
    have hs_pos : 0 < s := by
      by_contra! h0
      have : s = 0 := by omega
      subst this
      have hY_pos : (0 : ℤ) < Y := by exact_mod_cast (hX.trans hXY)
      have hsq : (X : ℤ) ^ 2 < (Y : ℤ) ^ 2 := by
        have : (0 : ℤ) ≤ X := by positivity
        have : (X : ℤ) < Y := by exact_mod_cast hXY
        nlinarith
      norm_num at heq; nlinarith
    have heq' : (X : ℤ) ^ 2 - 2 * (Y : ℤ) ^ 2 = -(s : ℤ) ^ 2 := by
      rw [neg_sq_natCast]; exact heq
    obtain ⟨hodd_s, hodd_X, hodd_Y⟩ :=
      pellNegSq_odd_of_isCoprime heq' (Nat.isCoprime_iff_coprime.mpr hcop)
    have hev_sub : 2 ∣ Y - X := by
      rw [Int.odd_iff] at hodd_X hodd_Y
      have : (Y - X) % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hev_add : 2 ∣ Y + X := by
      rw [Int.odd_iff] at hodd_X hodd_Y
      have : (Y + X) % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hev_qs : 2 ∣ Y + s := by
      rw [Int.odd_iff] at hodd_Y
      obtain ⟨k, rfl⟩ := hodd_s
      have : (Y + (2 * k + 1)) % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hc1_eq : c₁ = (Y - X) / 2 := (congrArg Prod.fst hmk).symm
    have hc2_eq : c₂ = (Y + X) / 2 := (congrArg (Prod.fst ∘ Prod.snd) hmk).symm
    have hc3_eq : c₃ = (Y + s) / 2 := (congrArg (Prod.snd ∘ Prod.snd) hmk).symm
    have h2c1 : 2 * c₁ = Y - X := by rw [hc1_eq]; exact Nat.mul_div_cancel' hev_sub
    have h2c2 : 2 * c₂ = Y + X := by rw [hc2_eq]; exact Nat.mul_div_cancel' hev_add
    have h2c3 : 2 * c₃ = Y + s := by rw [hc3_eq]; exact Nat.mul_div_cancel' hev_qs
    have hc1_pos : 0 < c₁ := by omega
    have hc12 : c₁ < c₂ := by omega
    have hX_eq : (X : ℤ) = (c₂ : ℤ) - c₁ := by omega
    have hY_eq : (Y : ℤ) = (c₁ : ℤ) + c₂ := by omega
    have hsq : c₁ ^ 2 + 6 * c₁ * c₂ + c₂ ^ 2 = s ^ 2 := by
      have hZ : (c₁ : ℤ) ^ 2 + 6 * c₁ * c₂ + c₂ ^ 2 = (s : ℤ) ^ 2 := by
        rw [hX_eq, hY_eq] at heq'; linear_combination -heq'
      exact_mod_cast hZ
    have h2q : 2 * c₃ = c₁ + c₂ + s := by omega
    have hcop_c : c₁.Coprime c₂ :=
      (coprime_iff_gcd_pellDiag hX_eq hY_eq heq').mpr (by exact_mod_cast hcop)
    exact ⟨hc1_pos, hc12, lt_of_caseI_quad hc1_pos hc12 hsq h2q, hcop_c, hs_pos, hsq, h2q⟩

/-- Exact cardinality equality `(caseIPrimitiveTriplesOfS s).card =
(posFundProperIndefSolutions (s ^ 2)).card` for all $s \in \mathbb{N}$. -/
theorem card_caseIPrimitiveTriplesOfS_eq (s : ℕ) :
    (caseIPrimitiveTriplesOfS s).card = (posFundProperIndefSolutions (s ^ 2)).card := by
  rw [caseIPrimitiveTriplesOfS_eq_image]
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  obtain ⟨_, hlt1, hcop1, heq1⟩ := mem_posFundProperIndefSolutions.mp hp₁
  obtain ⟨_, hlt2, hcop2, heq2⟩ := mem_posFundProperIndefSolutions.mp hp₂
  obtain ⟨_, hX1, hY1⟩ := pellNegSq_odd_of_isCoprime
    (by rw [← neg_sq_natCast] at heq1; exact heq1) (Nat.isCoprime_iff_coprime.mpr hcop1)
  obtain ⟨_, hX2, hY2⟩ := pellNegSq_odd_of_isCoprime
    (by rw [← neg_sq_natCast] at heq2; exact heq2) (Nat.isCoprime_iff_coprime.mpr hcop2)
  rw [Int.odd_iff] at hX1 hY1 hX2 hY2
  have hev1 : 2 ∣ p₁.2 - p₁.1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hev2 : 2 ∣ p₂.2 - p₂.1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hev1' : 2 ∣ p₁.2 + p₁.1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hev2' : 2 ∣ p₂.2 + p₂.1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hf := congrArg Prod.fst heq
  have hg := congrArg (Prod.fst ∘ Prod.snd) heq
  dsimp at hf hg
  have hsub : p₁.2 - p₁.1 = p₂.2 - p₂.1 := by
    rw [← Nat.mul_div_cancel' hev1, ← Nat.mul_div_cancel' hev2, hf]
  have hadd : p₁.2 + p₁.1 = p₂.2 + p₂.1 := by
    rw [← Nat.mul_div_cancel' hev1', ← Nat.mul_div_cancel' hev2', hg]
  ext <;> omega

/-- Complete classification of primitive Case i) ($q = c_3$) $DS$-triples via
`caseIPrimitiveTriplesOfS s` with $s \ge 3$ odd and prime factors $\equiv 1, 7 \pmod 8$. -/
theorem caseI_primitive_dsTriple_iff (c₁ c₂ c₃ : ℕ) :
    (IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ dsRoot c₁ c₂ c₃ = c₃) ↔
      ∃ s : ℕ, 3 ≤ s ∧ Odd s ∧ (∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        (c₁, c₂, c₃) ∈ caseIPrimitiveTriplesOfS s := by
  constructor
  · rintro ⟨hprim, h12, h23, hroot⟩
    obtain ⟨hcop, s, hs_pos, hs, h2q⟩ :=
      (isPrimitiveDSTriple_caseI_iff hprim.isDSTriple.pos₁ h12).mp ⟨hprim, hroot⟩
    have hmem : (c₁, c₂, c₃) ∈ caseIPrimitiveTriplesOfS s :=
      mem_caseIPrimitiveTriplesOfS_iff.mpr ⟨hprim.isDSTriple.pos₁, h12, h23, hcop, hs_pos, hs, h2q⟩
    have hnonempty : (posFundProperIndefSolutions (s ^ 2)).Nonempty := by
      rw [← Finset.card_pos, ← card_caseIPrimitiveTriplesOfS_eq]
      exact Finset.card_pos.mpr ⟨(c₁, c₂, c₃), hmem⟩
    have hs_ne1 : s ≠ 1 := by
      rintro rfl
      rw [one_pow, pellNegSq_one_classification.2.1] at hnonempty
      simp at hnonempty
    have hs2 : 2 ≤ s := by omega
    obtain ⟨hodd, hfac⟩ := (posFundProperIndefSolutions_sq_nonempty_iff hs2).mp hnonempty
    have hs3 : 3 ≤ s := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact ⟨s, hs3, hodd, hfac, hmem⟩
  · rintro ⟨s, _, _, _, hmem⟩
    obtain ⟨hprim, h12, h23, hroot, _⟩ := mem_caseIPrimitiveTriplesOfS.mp hmem
    exact ⟨hprim, h12, h23, hroot⟩

/-- Complete classification of primitive Case i) ($q = c_3$) $DS$-triples directly in terms of
positive proper fundamental solutions $P \in \mathrm{posFundProperIndefSolutions}(s^2)$. -/
theorem caseI_primitive_dsTriple_iff_ppfs (c₁ c₂ c₃ : ℕ) :
    (IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ dsRoot c₁ c₂ c₃ = c₃) ↔
      ∃ s : ℕ, 3 ≤ s ∧ Odd s ∧ (∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        ∃ p ∈ posFundProperIndefSolutions (s ^ 2),
          c₁ = (p.2 - p.1) / 2 ∧ c₂ = (p.2 + p.1) / 2 ∧ c₃ = (p.2 + s) / 2 := by
  rw [caseI_primitive_dsTriple_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [caseIPrimitiveTriplesOfS_eq_image, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hmk⟩
    exact ⟨p, hp, (congrArg Prod.fst hmk).symm, (congrArg (Prod.fst ∘ Prod.snd) hmk).symm,
      (congrArg (Prod.snd ∘ Prod.snd) hmk).symm⟩
  · rintro ⟨p, hp, rfl, rfl, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- Exact cardinality $2^{P_1(s) + P_7(s) - 1}$ of primitive Case i) ($q = c_3$) $DS$-triples for
any solvable $s \ge 2$ whose prime factors all satisfy $p \equiv 1$ or $7 \pmod 8$. -/
theorem card_caseIPrimitiveTriplesOfS {s : ℕ} (hs : 2 ≤ s)
    (hfac : ∀ p ∈ s.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    (caseIPrimitiveTriplesOfS s).card =
      2 ^ (primeFactorsMod8Count 1 s + primeFactorsMod8Count 7 s - 1) := by
  have hodd : Odd s := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have h2 : 2 ∈ s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hnot.two_dvd, by omega⟩
    rcases hfac 2 h2 with h1 | h7 <;> omega
  have hsol : (posFundProperIndefSolutions (s ^ 2)).Nonempty :=
    (posFundProperIndefSolutions_sq_nonempty_iff hs).mpr ⟨hodd, hfac⟩
  rw [card_caseIPrimitiveTriplesOfS_eq]
  exact (card_posFundProperIndefSolutions_sq hs hsol).2

/-- **Table 2 gap at $c_3 = 8$** (`DescartesSteiner.tex`, line 1437): there is no distinct
primitive $DS$-triple $[c_1, c_2, 8]$ ($0 < c_1 < c_2 < 8$). -/
theorem table2_c3_eight_empty :
    ∀ c₁ c₂ : ℕ, c₁ < c₂ → c₂ < 8 → ¬ IsPrimitiveDSTriple c₁ c₂ 8 := by
  intro c₁ c₂ hc₁₂ hc₂
  have h : ∀ a ∈ Finset.range 8, ∀ b ∈ Finset.range 8, a < b → ¬ IsPrimitiveDSTriple a b 8 := by
    decide
  exact h c₁ (Finset.mem_range.mpr (hc₁₂.trans hc₂)) c₂ (Finset.mem_range.mpr hc₂) hc₁₂

end Papers.arxiv_2503_08631

end
