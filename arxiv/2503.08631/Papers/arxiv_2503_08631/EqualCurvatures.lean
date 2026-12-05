module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PythagoreanTriples
public import Papers.arxiv_2503_08631.Basic
import Mathlib.Tactic.Positivity

/-!
# Equal-Curvature Descartes–Steiner Triples and Primitive Pythagorean Triples

This module formalizes the first part of Section 3 of Wolfdieter Lang, *On Positive Integer
Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under standard Lean axioms. It
establishes the complete bidirectional classification of primitive positive integer
Descartes–Steiner ($DS$) triples having two equal curvatures ($[c, c, d]$ or $[c, d, d]$) via
primitive Pythagorean triples parametrized by opposite-parity coprime pairs
$(n, m) \in \mathcal{M}$.

## Main declarations

* `IsPythagoreanParam`, `isPythagoreanParam_iff`, `isPythagoreanParam_iff_neg_one_pow`,
  `pythagoreanParamFiber`, `mem_pythagoreanParamFiber_iff`, `card_pythagoreanParamFiber`:
  the parameter set $\mathcal{M} = \{(n, m) \in \mathbb{N}_+^2 \mid n > m,\, \gcd(n, m) = 1,\,
  (-1)^{n+m} = -1\}$, its finite fibers for fixed $n$, and the totient count $\varphi(2 n) / 2$
  for $n \ge 2$.
* `IsPrimitiveDSTriple.pythagoreanTriple_of_left_eq`, `IsPrimitiveDSTriple.coprime_left_eq`,
  `IsPrimitiveDSTriple.pythagoreanTriple_of_right_eq`, `IsPrimitiveDSTriple.coprime_right_eq`:
  reduction of primitive $[c, c, d]$ and $[c, d, d]$ $DS$-triples to pairwise coprime Pythagorean
  triples $(q, d, c + d)$ and $(q, c, c + d)$.
* `isPrimitiveDSTriple_left_eq_iff`, `isPrimitiveDSTriple_left_eq_iff_real`,
  `existsUnique_param_of_left_eq`, `existsUnique_param_of_left_eq_real`,
  `isPrimitiveDSTriple_right_eq_iff`, `isPrimitiveDSTriple_right_eq_iff_real`,
  `existsUnique_param_of_right_eq`, `existsUnique_param_of_right_eq_real`:
  complete Type I and Type II parametrizations of primitive $[c, c, d]$ and $[c, d, d]$ triples
  (in both integer $3 m^2 \lessgtr n^2$ and real $\sqrt{3}\, m \lessgtr n$ forms) with explicit
  formulas for $q$, $c_{4,+}$, and $c_{4,-}$ and unique parameter recovery.
* `IsPythagoreanParam.not_both_right_eq`, `IsPythagoreanParam.regime_cases`,
  `example_param_11_2_right`, `example_param_11_2_left`:
  impossibility of a single primitive Pythagorean triple generating two $[c, d, d]$ triples, three
  mutually exclusive parameter regimes, and the $(n, m) = (11, 2)$ benchmark.
* `triangularNum`, `isPrimitiveDSTriple_one_one_four_triangular`,
  `isPrimitiveDSTriple_two_two_four_sq_sub_one`:
  infinite Type I $[1, 1, 4 T(n - 1)]$ and Type II $[2, 2, 4 k^2 - 1]$ families.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`, Section 3, lines 316–392):

* Definition 2, Equation (29), and totient count (lines 318–322):
  `IsPythagoreanParam`, `isPythagoreanParam_iff`, `isPythagoreanParam_iff_neg_one_pow`,
  `pythagoreanParamFiber`, `mem_pythagoreanParamFiber_iff`, `card_pythagoreanParamFiber`.
* Equation (30) and Lemma 1 (lines 330–347):
  `IsPrimitiveDSTriple.pythagoreanTriple_of_left_eq`, `IsPrimitiveDSTriple.coprime_left_eq`,
  `IsPrimitiveDSTriple.pythagoreanTriple_of_right_eq`, `IsPrimitiveDSTriple.coprime_right_eq`.
* Proposition 4 (lines 324–365):
  `IsPythagoreanParam.typeI_left`, `IsPythagoreanParam.typeI_right`,
  `IsPythagoreanParam.typeII_left`, `IsPythagoreanParam.typeII_left_of_sqrt`,
  `IsPythagoreanParam.typeII_right`, `IsPythagoreanParam.typeII_right_of_sqrt`,
  `isPrimitiveDSTriple_left_eq_iff`, `isPrimitiveDSTriple_left_eq_iff_real`,
  `existsUnique_param_of_left_eq`, `existsUnique_param_of_left_eq_real`,
  `isPrimitiveDSTriple_right_eq_iff`, `isPrimitiveDSTriple_right_eq_iff_real`,
  `existsUnique_param_of_right_eq`, `existsUnique_param_of_right_eq_real`.
* Corollary 1, Example 2, and Note 1 (lines 367–392):
  `IsPythagoreanParam.not_both_right_eq`, `IsPythagoreanParam.not_both_right_eq_real`,
  `IsPythagoreanParam.regime_cases`, `IsPythagoreanParam.regime_cases_real`,
  `example_param_11_2_right`, `example_param_11_2_left`,
  `triangularNum`, `isPrimitiveDSTriple_one_one_four_triangular`,
  `isPrimitiveDSTriple_two_two_four_sq_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_08631

/-! ### Pythagorean parameter set $\mathcal{M}$ and totient fiber count -/

/-- Ordered positive integer pairs $(n, m)$ with $0 < m < n$, $\gcd(n, m) = 1$, and $n + m$ odd,
parametrizing primitive Pythagorean triples. -/
def IsPythagoreanParam (n m : ℕ) : Prop :=
  0 < m ∧ m < n ∧ n.Coprime m ∧ Odd (n + m)

@[simp, grind =]
theorem isPythagoreanParam_iff (n m : ℕ) :
    IsPythagoreanParam n m ↔ 0 < m ∧ m < n ∧ n.Coprime m ∧ Odd (n + m) := by
  rfl

/-- Decidability of `IsPythagoreanParam`. -/
instance instDecidableIsPythagoreanParam (n m : ℕ) : Decidable (IsPythagoreanParam n m) :=
  decidable_of_iff (0 < m ∧ m < n ∧ n.Coprime m ∧ Odd (n + m))
    (isPythagoreanParam_iff n m).symm

/-- Equivalence between `IsPythagoreanParam n m` and the sign formulation
$(-1)^{n + m} = -1$ with $0 < m < n$ and $\gcd(n, m) = 1$. -/
theorem isPythagoreanParam_iff_neg_one_pow (n m : ℕ) :
    IsPythagoreanParam n m ↔
      0 < m ∧ m < n ∧ n.gcd m = 1 ∧ (-1 : ℤ) ^ (n + m) = -1 := by
  rw [isPythagoreanParam_iff, Nat.Coprime]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · exact Odd.neg_one_pow
  · intro hpow
    rcases Nat.even_or_odd (n + m) with hev | hodd
    · rw [hev.neg_one_pow] at hpow
      omega
    · exact hodd

/-- Positivity $0 < m$ of the second entry in `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.pos_right {n m : ℕ} (h : IsPythagoreanParam n m) : 0 < m :=
  h.1

/-- Strict inequality $m < n$ in `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.lt {n m : ℕ} (h : IsPythagoreanParam n m) : m < n :=
  h.2.1

/-- Lower bound $2 \le n$ for the first entry in `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.two_le_left {n m : ℕ} (h : IsPythagoreanParam n m) : 2 ≤ n := by
  have hm := h.pos_right
  have hlt := h.lt
  omega

/-- Coprimality $\gcd(n, m) = 1$ in `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.coprime {n m : ℕ} (h : IsPythagoreanParam n m) : n.Coprime m :=
  h.2.2.1

/-- Opposite parity condition `Odd (n + m)` in `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.odd_add {n m : ℕ} (h : IsPythagoreanParam n m) : Odd (n + m) :=
  h.2.2.2

/-- For `IsPythagoreanParam n m`, the difference $n - m$ is odd. -/
theorem IsPythagoreanParam.odd_sub {n m : ℕ} (h : IsPythagoreanParam n m) : Odd (n - m) := by
  have hlt := h.lt
  have hodd := h.odd_add
  rw [Nat.odd_iff] at hodd ⊢
  omega

/-- For `IsPythagoreanParam n m`, the sum of squares $n^2 + m^2$ is odd. -/
theorem IsPythagoreanParam.odd_sq_add_sq {n m : ℕ} (h : IsPythagoreanParam n m) :
    Odd (n ^ 2 + m ^ 2) := by
  rcases h.odd_add with ⟨k, hk⟩
  rw [Nat.odd_iff]
  have hparity : (n + m) % 2 = 1 := by omega
  rcases Nat.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hm : m = 2 * (m / 2) + 1 := by omega
    rw [hm]; ring_nf; omega
  · have hm : m = 2 * (m / 2) := by omega
    rw [hm]; ring_nf; omega

/-- For `IsPythagoreanParam n m`, the difference of squares $n^2 - m^2$ is odd. -/
theorem IsPythagoreanParam.odd_sq_sub_sq {n m : ℕ} (h : IsPythagoreanParam n m) :
    Odd (n ^ 2 - m ^ 2) := by
  have hle : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h.lt.le 2
  have hsum : (n ^ 2 - m ^ 2) + 2 * m ^ 2 = n ^ 2 + m ^ 2 := by omega
  have hodd := h.odd_sq_add_sq
  rw [Nat.odd_iff] at hodd ⊢
  omega

/-- Finite fiber $\{m \in [1, n) \mid \gcd(n, m) = 1 \text{ and } n + m \text{ odd}\}$ of second
entries paired with a fixed first entry $n$. -/
def pythagoreanParamFiber (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun m ↦ n.Coprime m ∧ Odd (n + m))

/-- Defining formula for `pythagoreanParamFiber`. -/
theorem pythagoreanParamFiber_def (n : ℕ) :
    pythagoreanParamFiber n = (Finset.Ico 1 n).filter (fun m ↦ n.Coprime m ∧ Odd (n + m)) := by
  rfl

@[simp, grind =]
theorem mem_pythagoreanParamFiber_iff {n m : ℕ} :
    m ∈ pythagoreanParamFiber n ↔ IsPythagoreanParam n m := by
  rw [pythagoreanParamFiber_def, Finset.mem_filter, Finset.mem_Ico, isPythagoreanParam_iff]
  exact ⟨fun ⟨⟨hm1, hmn⟩, hcop, hodd⟩ ↦ ⟨hm1, hmn, hcop, hodd⟩,
    fun ⟨hm0, hmn, hcop, hodd⟩ ↦ ⟨⟨hm0, hmn⟩, hcop, hodd⟩⟩

private theorem card_Ico_one_coprime {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.Ico 1 n).filter (n.Coprime ·)).card = Nat.totient n := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hlt⟩, hcop⟩
    exact ⟨hlt, hcop⟩
  · rintro ⟨hlt, hcop⟩
    refine ⟨⟨?_, hlt⟩, hcop⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.coprime_zero_right] at hcop
      omega
    · omega

/-- For every integer $n \ge 2$, the number of $m$ satisfying `IsPythagoreanParam n m` equals
$\varphi(2 n) / 2$. -/
theorem card_pythagoreanParamFiber {n : ℕ} (hn : 2 ≤ n) :
    (pythagoreanParamFiber n).card = Nat.totient (2 * n) / 2 := by
  let S : Finset ℕ := (Finset.Ico 1 n).filter (n.Coprime ·)
  have hS_card : S.card = Nat.totient n := card_Ico_one_coprime hn
  have hfib_eq : pythagoreanParamFiber n = S.filter (fun m ↦ Odd (n + m)) := by
    ext m
    simp only [pythagoreanParamFiber_def, S, Finset.mem_filter]
    tauto
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · rw [Nat.totient_two_mul_of_even hn_even, Nat.mul_div_right _ (by decide : 0 < 2), ← hS_card,
      hfib_eq]
    congr 1
    ext m
    simp only [S, Finset.mem_filter, and_iff_left_iff_imp]
    rintro ⟨_, hcop⟩
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · exfalso
      have hdvd : 2 ∣ n.gcd m := Nat.dvd_gcd hn_even.two_dvd hm_even.two_dvd
      rw [hcop.gcd_eq_one] at hdvd
      omega
    · exact hn_even.add_odd hm_odd
  · rw [Nat.totient_two_mul_of_odd hn_odd]
    let S_pos : Finset ℕ := S.filter (fun m ↦ Odd (n + m))
    let S_neg : Finset ℕ := S.filter (fun m ↦ ¬ Odd (n + m))
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [S_pos, S_neg, Finset.mem_filter] at hm₁ hm₂
      exact hm₂.2 hm₁.2
    have hunion : S_pos ∪ S_neg = S := by
      ext m
      simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
      by_cases ho : Odd (n + m) <;> tauto
    have hpart : S_pos.card + S_neg.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbij : S_pos.card = S_neg.card := by
      refine Finset.card_bij (fun m _ ↦ n - m) ?_ ?_ ?_
      · intro m hm
        simp only [S_pos, S_neg, S, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
        rcases hm with ⟨⟨⟨hm1, hmn⟩, hcop⟩, hodd_nm⟩
        refine ⟨⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_right hmn.le).mpr hcop⟩, ?_⟩
        have hodd_n := hn_odd
        rw [Nat.odd_iff] at hodd_n hodd_nm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [S_pos, S, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
        omega
      · intro b hb
        simp only [S_pos, S_neg, S, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
        rcases hb with ⟨⟨⟨hb1, hbn⟩, hcop⟩, hnot_odd⟩
        refine ⟨n - b, ⟨⟨⟨by omega, by omega⟩,
          (Nat.coprime_self_sub_right hbn.le).mpr hcop⟩, ?_⟩, by omega⟩
        have hodd_n := hn_odd
        rw [Nat.odd_iff] at hodd_n hnot_odd ⊢
        omega
    rw [hfib_eq]
    change S_pos.card = Nat.totient n / 2
    omega

/-! ### Reduction of $[c, c, d]$ and $[c, d, d]$ triples to primitive Pythagorean triples -/

/-- For any $DS$-triple of the form $[c, c, d]$, strict inequality $c < d$ holds automatically. -/
theorem IsDSTriple.lt_of_left_eq {c d : ℕ} (h : IsDSTriple c c d) : c < d :=
  lt_of_le_of_ne h.le₂₃ fun heq ↦ not_isDSTriple_same c (heq ▸ h)

/-- For any $DS$-triple of the form $[c, d, d]$, strict inequality $c < d$ holds automatically. -/
theorem IsDSTriple.lt_of_right_eq {c d : ℕ} (h : IsDSTriple c d d) : c < d :=
  lt_of_le_of_ne h.le₁₂ fun heq ↦ not_isDSTriple_same d (heq ▸ h)

/-- Strict inequality $c < d$ for a primitive $DS$-triple $[c, c, d]$. -/
theorem IsPrimitiveDSTriple.lt_of_left_eq {c d : ℕ} (h : IsPrimitiveDSTriple c c d) : c < d :=
  h.isDSTriple.lt_of_left_eq

/-- Strict inequality $c < d$ for a primitive $DS$-triple $[c, d, d]$. -/
theorem IsPrimitiveDSTriple.lt_of_right_eq {c d : ℕ} (h : IsPrimitiveDSTriple c d d) : c < d :=
  h.isDSTriple.lt_of_right_eq

/-- Coprimality $\gcd(c, d) = 1$ for a primitive $DS$-triple $[c, c, d]$. -/
theorem IsPrimitiveDSTriple.coprime_of_left_eq {c d : ℕ} (h : IsPrimitiveDSTriple c c d) :
    c.Coprime d := by
  have hgcd := h.gcd_eq_one
  rwa [Nat.gcd_self] at hgcd

/-- Coprimality $\gcd(c, d) = 1$ for a primitive $DS$-triple $[c, d, d]$. -/
theorem IsPrimitiveDSTriple.coprime_of_right_eq {c d : ℕ} (h : IsPrimitiveDSTriple c d d) :
    c.Coprime d := by
  have hgcd := h.gcd_eq_one
  rwa [Nat.gcd_assoc, Nat.gcd_self] at hgcd

/-- Pythagorean square identity $q^2 + d^2 = (c + d)^2$ (Equation (30)) for any $DS$-triple
$[c, c, d]$. -/
theorem IsDSTriple.dsRoot_sq_add_sq_left_eq {c d : ℕ} (h : IsDSTriple c c d) :
    dsRoot c c d ^ 2 + d ^ 2 = (c + d) ^ 2 := by
  rw [h.dsRoot_sq, dsQuadSum_eq_left]
  ring

/-- Pythagorean square identity $q^2 + c^2 = (c + d)^2$ for any $DS$-triple $[c, d, d]$. -/
theorem IsDSTriple.dsRoot_sq_add_sq_right_eq {c d : ℕ} (h : IsDSTriple c d d) :
    dsRoot c d d ^ 2 + c ^ 2 = (c + d) ^ 2 := by
  rw [h.dsRoot_sq, dsQuadSum_eq_right]
  ring

/-- Every primitive $DS$-triple $[c, c, d]$ yields a Pythagorean triple $(q, d, c + d)$. -/
theorem IsPrimitiveDSTriple.pythagoreanTriple_of_left_eq {c d : ℕ}
    (h : IsPrimitiveDSTriple c c d) :
    PythagoreanTriple (dsRoot c c d : ℤ) (d : ℤ) ((c + d : ℕ) : ℤ) := by
  have hsq := h.isDSTriple.dsRoot_sq_add_sq_left_eq
  change (dsRoot c c d : ℤ) * dsRoot c c d + (d : ℤ) * d = ((c + d : ℕ) : ℤ) * ((c + d : ℕ) : ℤ)
  exact_mod_cast (by simpa only [sq] using hsq)

/-- Pairwise coprimality of $(q, d, c + d)$ for any primitive $DS$-triple $[c, c, d]$ (Lemma 1,
first part). -/
theorem IsPrimitiveDSTriple.coprime_left_eq {c d : ℕ} (h : IsPrimitiveDSTriple c c d) :
    (dsRoot c c d).Coprime d ∧ d.Coprime (c + d) ∧ (dsRoot c c d).Coprime (c + d) := by
  have hqd : (dsRoot c c d).Coprime d := by
    by_contra hnot
    obtain ⟨p, hp, hpq, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hpq2 : p ∣ c ^ 2 + 2 * c * d := by
      rw [← dsQuadSum_eq_left, ← h.isDSTriple.dsRoot_sq, sq]
      exact dvd_mul_of_dvd_left hpq _
    have hp2cd : p ∣ 2 * c * d := dvd_mul_of_dvd_right hpd (2 * c)
    have hpc2 : p ∣ c ^ 2 := (Nat.dvd_add_left hp2cd).mp hpq2
    have hpc : p ∣ c := hp.dvd_of_dvd_pow hpc2
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpc hpd h.coprime_of_left_eq
  have hpt := h.pythagoreanTriple_of_left_eq
  have hgcd_int : Int.gcd (dsRoot c c d : ℤ) (d : ℤ) = 1 := hqd
  have hdz : d.Coprime (c + d) := hpt.coprime_of_coprime hgcd_int
  have hqz : (dsRoot c c d).Coprime (c + d) :=
    hpt.symm.coprime_of_coprime (by rwa [Int.gcd_comm])
  exact ⟨hqd, hdz, hqz⟩

/-- Every primitive $DS$-triple $[c, d, d]$ yields a Pythagorean triple $(q, c, c + d)$. -/
theorem IsPrimitiveDSTriple.pythagoreanTriple_of_right_eq {c d : ℕ}
    (h : IsPrimitiveDSTriple c d d) :
    PythagoreanTriple (dsRoot c d d : ℤ) (c : ℤ) ((c + d : ℕ) : ℤ) := by
  have hsq := h.isDSTriple.dsRoot_sq_add_sq_right_eq
  change (dsRoot c d d : ℤ) * dsRoot c d d + (c : ℤ) * c = ((c + d : ℕ) : ℤ) * ((c + d : ℕ) : ℤ)
  exact_mod_cast (by simpa only [sq] using hsq)

/-- Pairwise coprimality of $(q, c, c + d)$ for any primitive $DS$-triple $[c, d, d]$ (Lemma 1,
second part). -/
theorem IsPrimitiveDSTriple.coprime_right_eq {c d : ℕ} (h : IsPrimitiveDSTriple c d d) :
    (dsRoot c d d).Coprime c ∧ c.Coprime (c + d) ∧ (dsRoot c d d).Coprime (c + d) := by
  have hqc : (dsRoot c d d).Coprime c := by
    by_contra hnot
    obtain ⟨p, hp, hpq, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hpq2 : p ∣ 2 * c * d + d ^ 2 := by
      rw [← dsQuadSum_eq_right, ← h.isDSTriple.dsRoot_sq, sq]
      exact dvd_mul_of_dvd_left hpq _
    have hp2cd : p ∣ 2 * c * d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpc 2) d
    have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right hp2cd).mp hpq2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpc hpd h.coprime_of_right_eq
  have hpt := h.pythagoreanTriple_of_right_eq
  have hgcd_int : Int.gcd (dsRoot c d d : ℤ) (c : ℤ) = 1 := hqc
  have hcz : c.Coprime (c + d) := hpt.coprime_of_coprime hgcd_int
  have hqz : (dsRoot c d d).Coprime (c + d) :=
    hpt.symm.coprime_of_coprime (by rwa [Int.gcd_comm])
  exact ⟨hqc, hcz, hqz⟩

/-! ### Complete classification of $[c, c, d]$ and $[c, d, d]$ primitive $DS$-triples -/

/-- Boundary exclusion $n^2 + m^2 \ne 4 n m$ for any `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.sq_add_sq_ne_four_mul {n m : ℕ} (h : IsPythagoreanParam n m) :
    n ^ 2 + m ^ 2 ≠ 4 * n * m := by
  intro heq
  have hev : Even (n ^ 2 + m ^ 2) := ⟨2 * n * m, by linarith⟩
  exact (Nat.not_even_iff_odd.mpr h.odd_sq_add_sq) hev

/-- Boundary exclusion $3 m^2 \ne n^2$ for any `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.three_mul_sq_ne_sq {n m : ℕ} (h : IsPythagoreanParam n m) :
    3 * m ^ 2 ≠ n ^ 2 := by
  intro heq
  have hcop : (n ^ 2).Coprime (m ^ 2) := h.coprime.pow 2 2
  have hdvd : m ^ 2 ∣ n ^ 2 := ⟨3, by linarith⟩
  have hm1 : m ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd (dvd_refl _) hdvd)
  have hn3 : IsSquare 3 := ⟨n, by rw [← sq, ← heq, hm1, mul_one]⟩
  exact Nat.prime_three.not_isSquare hn3

/-- Real boundary exclusion $\sqrt{3}\, m \ne n$ for any `IsPythagoreanParam n m`. -/
theorem IsPythagoreanParam.sqrt_three_mul_ne {n m : ℕ} (h : IsPythagoreanParam n m) :
    Real.sqrt 3 * (m : ℝ) ≠ (n : ℝ) := by
  intro heq
  apply h.three_mul_sq_ne_sq
  apply Nat.cast_injective (R := ℝ)
  push_cast
  calc
    3 * (m : ℝ) ^ 2 = Real.sqrt 3 ^ 2 * (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = (Real.sqrt 3 * (m : ℝ)) ^ 2 := by ring
    _ = (n : ℝ) ^ 2 := by rw [heq]

/-- Equivalence between $\sqrt{3}\, m < n$ in `ℝ` and $3 m^2 < n^2$ for natural numbers. -/
theorem sqrt_three_mul_lt_iff (n m : ℕ) :
    Real.sqrt 3 * (m : ℝ) < (n : ℝ) ↔ 3 * m ^ 2 < n ^ 2 := by
  rw [← sq_lt_sq₀ (by positivity) (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast Iff.rfl

/-- Equivalence between $n < \sqrt{3}\, m$ in `ℝ` and $n^2 < 3 m^2$ for natural numbers. -/
theorem lt_sqrt_three_mul_iff (n m : ℕ) :
    (n : ℝ) < Real.sqrt 3 * (m : ℝ) ↔ n ^ 2 < 3 * m ^ 2 := by
  rw [← sq_lt_sq₀ (Nat.cast_nonneg n) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast Iff.rfl

private theorem IsPythagoreanParam.coprime_typeI {n m : ℕ} (h : IsPythagoreanParam n m) :
    ((n - m) ^ 2).Coprime (2 * n * m) := by
  have hc2 : (n - m).Coprime 2 := h.odd_sub.coprime_two_right
  have hcn : (n - m).Coprime n := (Nat.coprime_self_sub_left h.lt.le).mpr h.coprime.symm
  have hcm : (n - m).Coprime m := by
    apply Nat.eq_one_of_dvd_one
    rw [← h.coprime.gcd_eq_one]
    have hd_sub : (n - m).gcd m ∣ n - m := Nat.gcd_dvd_left _ _
    have hd_m : (n - m).gcd m ∣ m := Nat.gcd_dvd_right _ _
    have hd_n : (n - m).gcd m ∣ n := by
      conv_rhs => rw [← Nat.sub_add_cancel h.lt.le]
      exact dvd_add hd_sub hd_m
    exact Nat.dvd_gcd hd_n hd_m
  exact ((hc2.mul_right hcn).mul_right hcm).pow_left 2

private theorem IsPythagoreanParam.coprime_typeII {n m : ℕ} (h : IsPythagoreanParam n m) :
    (2 * m ^ 2).Coprime (n ^ 2 - m ^ 2) := by
  have hc2 : Nat.Coprime 2 (n ^ 2 - m ^ 2) := h.odd_sq_sub_sq.coprime_two_left
  have hle : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h.lt.le 2
  have hcm : (m ^ 2).Coprime (n ^ 2 - m ^ 2) := by
    apply Nat.eq_one_of_dvd_one
    have hcop2 : (n ^ 2).gcd (m ^ 2) = 1 := h.coprime.pow 2 2
    rw [← hcop2]
    have hd_m : (m ^ 2).gcd (n ^ 2 - m ^ 2) ∣ m ^ 2 := Nat.gcd_dvd_left _ _
    have hd_sub : (m ^ 2).gcd (n ^ 2 - m ^ 2) ∣ n ^ 2 - m ^ 2 := Nat.gcd_dvd_right _ _
    have hd_n : (m ^ 2).gcd (n ^ 2 - m ^ 2) ∣ n ^ 2 := by
      conv_rhs => rw [← Nat.sub_add_cancel hle]
      exact dvd_add hd_sub hd_m
    exact Nat.dvd_gcd hd_n hd_m
  exact hc2.mul_left hcm

private theorem dsQuadSum_typeI_left {n m : ℕ} (hle : m ≤ n) :
    dsQuadSum ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) = (n ^ 2 - m ^ 2) ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  rw [dsQuadSum_eq_left]
  push_cast [hle, hle2]
  ring

private theorem dsQuadSum_typeII_left {n m : ℕ} (hle : m ≤ n) :
    dsQuadSum (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) = (2 * n * m) ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  rw [dsQuadSum_eq_left]
  push_cast [hle2]
  ring

private theorem sub_sq_lt_two_mul_iff {n m : ℕ} (hle : m ≤ n) :
    (n - m) ^ 2 < 2 * n * m ↔ n ^ 2 + m ^ 2 < 4 * n * m := by
  have hid : ((n - m : ℕ) : ℤ) ^ 2 - 2 * (n : ℤ) * m =
      ((n : ℤ) ^ 2 + m ^ 2) - 4 * n * m := by
    rw [Nat.cast_sub hle]
    ring
  zify
  constructor <;> intro h <;> linarith

private theorem two_mul_lt_sub_sq_iff {n m : ℕ} (hle : m ≤ n) :
    2 * n * m < (n - m) ^ 2 ↔ 4 * n * m < n ^ 2 + m ^ 2 := by
  have hid : ((n - m : ℕ) : ℤ) ^ 2 - 2 * (n : ℤ) * m =
      ((n : ℤ) ^ 2 + m ^ 2) - 4 * n * m := by
    rw [Nat.cast_sub hle]
    ring
  zify
  constructor <;> intro h <;> linarith

/-- Type I $[c, c, d]$ parametrization: when `IsPythagoreanParam n m` and $n^2 + m^2 < 4 n m$,
$[(n - m)^2, (n - m)^2, 2 n m]$ is a primitive $DS$-triple with $q = n^2 - m^2$,
$c_{4,+} = 2 n (2 n - m)$, and $c_{4,-} = 2 m (2 m - n)$. -/
theorem IsPythagoreanParam.typeI_left {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : n ^ 2 + m ^ 2 < 4 * n * m) :
    IsPrimitiveDSTriple ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) ∧
      (n - m) ^ 2 < 2 * n * m ∧
      dsRoot ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) = n ^ 2 - m ^ 2 ∧
      fourthCurvaturePlus ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) =
        2 * (n : ℤ) * (2 * n - m) ∧
      fourthCurvatureMinus ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) =
        2 * (m : ℤ) * (2 * m - n) := by
  have hle : m ≤ n := h.lt.le
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  have hcd : (n - m) ^ 2 < 2 * n * m := (sub_sq_lt_two_mul_iff hle).mpr hlt
  have hpos : 0 < (n - m) ^ 2 := pow_pos (Nat.sub_pos_of_lt h.lt) 2
  have hq : dsQuadSum ((n - m) ^ 2) ((n - m) ^ 2) (2 * n * m) = (n ^ 2 - m ^ 2) ^ 2 :=
    dsQuadSum_typeI_left hle
  have hgcd : (((n - m) ^ 2).gcd ((n - m) ^ 2)).gcd (2 * n * m) = 1 := by
    rw [Nat.gcd_self]
    exact h.coprime_typeI
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hpos le_rfl hcd.le hq hgcd, hcd,
    dsRoot_eq_of_dsQuadSum_eq_sq hq, ?_, ?_⟩
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle, hle2]
    ring
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle, hle2]
    ring

/-- Type I $[c, d, d]$ parametrization: when `IsPythagoreanParam n m` and $4 n m < n^2 + m^2$,
$[2 n m, (n - m)^2, (n - m)^2]$ is a primitive $DS$-triple with $q = n^2 - m^2$,
$c_{4,+} = 2 n (2 n - m)$, and $c_{4,-} = 2 m (2 m - n)$. -/
theorem IsPythagoreanParam.typeI_right {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : 4 * n * m < n ^ 2 + m ^ 2) :
    IsPrimitiveDSTriple (2 * n * m) ((n - m) ^ 2) ((n - m) ^ 2) ∧
      2 * n * m < (n - m) ^ 2 ∧
      dsRoot (2 * n * m) ((n - m) ^ 2) ((n - m) ^ 2) = n ^ 2 - m ^ 2 ∧
      fourthCurvaturePlus (2 * n * m) ((n - m) ^ 2) ((n - m) ^ 2) =
        2 * (n : ℤ) * (2 * n - m) ∧
      fourthCurvatureMinus (2 * n * m) ((n - m) ^ 2) ((n - m) ^ 2) =
        2 * (m : ℤ) * (2 * m - n) := by
  have hle : m ≤ n := h.lt.le
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  have hcd : 2 * n * m < (n - m) ^ 2 := (two_mul_lt_sub_sq_iff hle).mpr hlt
  have hpos : 0 < 2 * n * m :=
    Nat.mul_pos (Nat.mul_pos (by decide) (lt_trans h.pos_right h.lt)) h.pos_right
  have hq : dsQuadSum (2 * n * m) ((n - m) ^ 2) ((n - m) ^ 2) = (n ^ 2 - m ^ 2) ^ 2 := by
    rw [dsQuadSum_comm₁₃]
    exact dsQuadSum_typeI_left hle
  have hgcd : ((2 * n * m).gcd ((n - m) ^ 2)).gcd ((n - m) ^ 2) = 1 := by
    rw [Nat.gcd_assoc, Nat.gcd_self, Nat.gcd_comm]
    exact h.coprime_typeI
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hpos hcd.le le_rfl hq hgcd, hcd,
    dsRoot_eq_of_dsQuadSum_eq_sq hq, ?_, ?_⟩
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle, hle2]
    ring
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle, hle2]
    ring

/-- Type II $[c, c, d]$ parametrization: when `IsPythagoreanParam n m` and $3 m^2 < n^2$,
$[2 m^2, 2 m^2, n^2 - m^2]$ is a primitive $DS$-triple with $q = 2 n m$,
$c_{4,+} = (n + m)(n + 3 m)$, and $c_{4,-} = (n - m)(n - 3 m)$. -/
theorem IsPythagoreanParam.typeII_left {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : 3 * m ^ 2 < n ^ 2) :
    IsPrimitiveDSTriple (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) ∧
      2 * m ^ 2 < n ^ 2 - m ^ 2 ∧
      dsRoot (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) = 2 * n * m ∧
      fourthCurvaturePlus (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) =
        ((n : ℤ) + m) * (n + 3 * m) ∧
      fourthCurvatureMinus (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) =
        ((n : ℤ) - m) * (n - 3 * m) := by
  have hle : m ≤ n := h.lt.le
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  have hcd : 2 * m ^ 2 < n ^ 2 - m ^ 2 := by omega
  have hpos : 0 < 2 * m ^ 2 := Nat.mul_pos (by decide) (pow_pos h.pos_right 2)
  have hq : dsQuadSum (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) = (2 * n * m) ^ 2 :=
    dsQuadSum_typeII_left hle
  have hgcd : ((2 * m ^ 2).gcd (2 * m ^ 2)).gcd (n ^ 2 - m ^ 2) = 1 := by
    rw [Nat.gcd_self]
    exact h.coprime_typeII
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hpos le_rfl hcd.le hq hgcd, hcd,
    dsRoot_eq_of_dsQuadSum_eq_sq hq, ?_, ?_⟩
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle2]
    ring
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle2]
    ring

/-- Real-inequality form of Type II $[c, c, d]$ parametrization under $\sqrt{3}\, m < n$. -/
theorem IsPythagoreanParam.typeII_left_of_sqrt {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : Real.sqrt 3 * (m : ℝ) < (n : ℝ)) :
    IsPrimitiveDSTriple (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) ∧
      2 * m ^ 2 < n ^ 2 - m ^ 2 ∧
      dsRoot (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) = 2 * n * m ∧
      fourthCurvaturePlus (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) =
        ((n : ℤ) + m) * (n + 3 * m) ∧
      fourthCurvatureMinus (2 * m ^ 2) (2 * m ^ 2) (n ^ 2 - m ^ 2) =
        ((n : ℤ) - m) * (n - 3 * m) :=
  h.typeII_left ((sqrt_three_mul_lt_iff n m).mp hlt)

/-- Type II $[c, d, d]$ parametrization: when `IsPythagoreanParam n m` and $n^2 < 3 m^2$,
$[n^2 - m^2, 2 m^2, 2 m^2]$ is a primitive $DS$-triple with $q = 2 n m$,
$c_{4,+} = (n + m)(n + 3 m)$, and $c_{4,-} = (n - m)(n - 3 m)$. -/
theorem IsPythagoreanParam.typeII_right {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : n ^ 2 < 3 * m ^ 2) :
    IsPrimitiveDSTriple (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) ∧
      n ^ 2 - m ^ 2 < 2 * m ^ 2 ∧
      dsRoot (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) = 2 * n * m ∧
      fourthCurvaturePlus (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) =
        ((n : ℤ) + m) * (n + 3 * m) ∧
      fourthCurvatureMinus (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) =
        ((n : ℤ) - m) * (n - 3 * m) := by
  have hle : m ≤ n := h.lt.le
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
  have hcd : n ^ 2 - m ^ 2 < 2 * m ^ 2 := by omega
  have hlt2 : m ^ 2 < n ^ 2 := Nat.pow_lt_pow_left h.lt two_ne_zero
  have hpos : 0 < n ^ 2 - m ^ 2 := Nat.sub_pos_of_lt hlt2
  have hq : dsQuadSum (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) = (2 * n * m) ^ 2 := by
    rw [dsQuadSum_comm₁₃]
    exact dsQuadSum_typeII_left hle
  have hgcd : ((n ^ 2 - m ^ 2).gcd (2 * m ^ 2)).gcd (2 * m ^ 2) = 1 := by
    rw [Nat.gcd_assoc, Nat.gcd_self, Nat.gcd_comm]
    exact h.coprime_typeII
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hpos hcd.le le_rfl hq hgcd, hcd,
    dsRoot_eq_of_dsQuadSum_eq_sq hq, ?_, ?_⟩
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle2]
    ring
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]
    push_cast [hle2]
    ring

/-- Real-inequality form of Type II $[c, d, d]$ parametrization under $n < \sqrt{3}\, m$. -/
theorem IsPythagoreanParam.typeII_right_of_sqrt {n m : ℕ} (h : IsPythagoreanParam n m)
    (hlt : (n : ℝ) < Real.sqrt 3 * (m : ℝ)) :
    IsPrimitiveDSTriple (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) ∧
      n ^ 2 - m ^ 2 < 2 * m ^ 2 ∧
      dsRoot (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) = 2 * n * m ∧
      fourthCurvaturePlus (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) =
        ((n : ℤ) + m) * (n + 3 * m) ∧
      fourthCurvatureMinus (n ^ 2 - m ^ 2) (2 * m ^ 2) (2 * m ^ 2) =
        ((n : ℤ) - m) * (n - 3 * m) :=
  h.typeII_right ((lt_sqrt_three_mul_iff n m).mp hlt)

/-- Positive natural primitive Pythagorean classification over `IsPythagoreanParam`. -/
private theorem nat_primitive_pythagorean_classification {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ))
    (hcop : x.Coprime y) :
    ∃ n m : ℕ, IsPythagoreanParam n m ∧ z = n ^ 2 + m ^ 2 ∧
      ((x = n ^ 2 - m ^ 2 ∧ y = 2 * n * m) ∨ (x = 2 * n * m ∧ y = n ^ 2 - m ^ 2)) := by
  have hz_pos : 0 < (z : ℤ) := by
    have hz2 : 0 < (z : ℤ) * z := by
      rw [← hpt.eq]
      positivity
    rcases lt_trichotomy (z : ℤ) 0 with hneg | h0 | hpos
    · exact absurd hneg (not_lt.mpr (Nat.cast_nonneg z))
    · rw [h0, mul_zero] at hz2
      exact absurd hz2 (lt_irrefl 0)
    · exact hpos
  obtain ⟨u, v, huv, hz_eq, hgcd, hpar⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hcop⟩
  have hz_pos_br : (z : ℤ) = u ^ 2 + v ^ 2 := by
    rcases hz_eq with h1 | h2
    · exact h1
    · exfalso
      have hnn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
      linarith
  let n : ℕ := u.natAbs
  let m : ℕ := v.natAbs
  have hu2 : (n : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
  have hv2 : (m : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
  have huv_pos : 0 < 2 * u * v := by
    rcases huv with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
    · have : 0 < (y : ℤ) := Nat.cast_pos.mpr hy
      linarith
    · have : 0 < (x : ℤ) := Nat.cast_pos.mpr hx
      linarith
  have hv_lt_u : v ^ 2 < u ^ 2 := by
    rcases huv with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
    · have : 0 < (x : ℤ) := Nat.cast_pos.mpr hx
      linarith
    · have : 0 < (y : ℤ) := Nat.cast_pos.mpr hy
      linarith
  have h2nm : (2 * n * m : ℤ) = 2 * u * v := by
    rcases Int.natAbs_eq u with hu | hu <;> rcases Int.natAbs_eq v with hv | hv
    · rw [hu, hv]
    · exfalso; rw [hu, hv] at huv_pos
      nlinarith [Nat.cast_nonneg (α := ℤ) n, Nat.cast_nonneg (α := ℤ) m]
    · exfalso; rw [hu, hv] at huv_pos
      nlinarith [Nat.cast_nonneg (α := ℤ) n, Nat.cast_nonneg (α := ℤ) m]
    · rw [hu, hv]; ring
  have hm_pos : 0 < m := by
    by_contra hm0
    have hv0 : v = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_not_pos hm0)
    rw [hv0] at huv_pos
    omega
  have hmn_lt : m < n := by
    have hsq_lt : m ^ 2 < n ^ 2 := by
      exact_mod_cast (by linarith : (m : ℤ) ^ 2 < (n : ℤ) ^ 2)
    nlinarith
  have hnm_cop : n.Coprime m := hgcd
  have hnm_odd : Odd (n + m) := by
    rw [Nat.odd_iff]
    have hu_mod : (n : ℤ) % 2 = u % 2 := by
      rcases Int.natAbs_eq u with hu | hu <;> omega
    have hv_mod : (m : ℤ) % 2 = v % 2 := by
      rcases Int.natAbs_eq v with hv | hv <;> omega
    omega
  have hparam : IsPythagoreanParam n m := ⟨hm_pos, hmn_lt, hnm_cop, hnm_odd⟩
  have hz_nat : z = n ^ 2 + m ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    linarith
  have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn_lt.le 2
  refine ⟨n, m, hparam, hz_nat, ?_⟩
  rcases huv with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
  · left
    constructor
    · apply Nat.cast_injective (R := ℤ)
      push_cast [hle2]
      linarith
    · apply Nat.cast_injective (R := ℤ)
      push_cast
      linarith
  · right
    constructor
    · apply Nat.cast_injective (R := ℤ)
      push_cast
      linarith
    · apply Nat.cast_injective (R := ℤ)
      push_cast [hle2]
      linarith

/-- Complete bidirectional classification of primitive $DS$-triples of type $[c, c, d]$
(Proposition 4, integer form). -/
theorem isPrimitiveDSTriple_left_eq_iff (c d : ℕ) :
    IsPrimitiveDSTriple c c d ↔
      ∃ n m : ℕ, IsPythagoreanParam n m ∧
        ((n ^ 2 + m ^ 2 < 4 * n * m ∧ c = (n - m) ^ 2 ∧ d = 2 * n * m) ∨
          (3 * m ^ 2 < n ^ 2 ∧ c = 2 * m ^ 2 ∧ d = n ^ 2 - m ^ 2)) := by
  constructor
  · intro h
    have hlt_cd : c < d := h.lt_of_left_eq
    obtain ⟨n, m, hparam, hz, ⟨_, hd⟩ | ⟨_, hd⟩⟩ :=
      nat_primitive_pythagorean_classification h.isDSTriple.dsRoot_pos h.isDSTriple.pos₃
        h.pythagoreanTriple_of_left_eq h.coprime_left_eq.1
    · refine ⟨n, m, hparam, Or.inl ?_⟩
      have hc : c = (n - m) ^ 2 := by
        apply Nat.cast_injective (R := ℤ)
        have hle : m ≤ n := hparam.lt.le
        have hz' : (c : ℤ) + d = (n : ℤ) ^ 2 + m ^ 2 := by exact_mod_cast hz
        have hd' : (d : ℤ) = 2 * (n : ℤ) * m := by exact_mod_cast hd
        push_cast [hle]
        linarith
      rw [hc, hd] at hlt_cd
      exact ⟨(sub_sq_lt_two_mul_iff hparam.lt.le).mp hlt_cd, hc, hd⟩
    · refine ⟨n, m, hparam, Or.inr ?_⟩
      have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hparam.lt.le 2
      have hc : c = 2 * m ^ 2 := by omega
      rw [hc, hd] at hlt_cd
      exact ⟨by omega, hc, hd⟩
  · rintro ⟨n, m, hparam, ⟨hlt, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩⟩
    · exact (hparam.typeI_left hlt).1
    · exact (hparam.typeII_left hlt).1

/-- Complete bidirectional classification of primitive $DS$-triples of type $[c, c, d]$ stated with
the real inequality $\sqrt{3}\, m < n$ for Type II (Proposition 4). -/
theorem isPrimitiveDSTriple_left_eq_iff_real (c d : ℕ) :
    IsPrimitiveDSTriple c c d ↔
      ∃ n m : ℕ, IsPythagoreanParam n m ∧
        ((n ^ 2 + m ^ 2 < 4 * n * m ∧ c = (n - m) ^ 2 ∧ d = 2 * n * m) ∨
          (Real.sqrt 3 * (m : ℝ) < (n : ℝ) ∧ c = 2 * m ^ 2 ∧ d = n ^ 2 - m ^ 2)) := by
  rw [isPrimitiveDSTriple_left_eq_iff]
  refine exists_congr fun n ↦ exists_congr fun m ↦ and_congr_right fun _ ↦
    or_congr_right (and_congr_left fun _ ↦ (sqrt_three_mul_lt_iff n m).symm)

private theorem param_eq_of_typeI {n₁ m₁ n₂ m₂ : ℕ} (h₁ : IsPythagoreanParam n₁ m₁)
    (h₂ : IsPythagoreanParam n₂ m₂) (hsub : (n₁ - m₁) ^ 2 = (n₂ - m₂) ^ 2)
    (hmul : 2 * n₁ * m₁ = 2 * n₂ * m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have hdiff : n₁ - m₁ = n₂ - m₂ := Nat.pow_left_injective two_ne_zero hsub
  have hsum_sq : (n₁ + m₁) ^ 2 = (n₂ + m₂) ^ 2 := by
    have hid₁ : (n₁ + m₁) ^ 2 = (n₁ - m₁) ^ 2 + 2 * (2 * n₁ * m₁) := by
      zify [h₁.lt.le]; ring
    have hid₂ : (n₂ + m₂) ^ 2 = (n₂ - m₂) ^ 2 + 2 * (2 * n₂ * m₂) := by
      zify [h₂.lt.le]; ring
    rw [hid₁, hid₂, hsub, hmul]
  have hsum : n₁ + m₁ = n₂ + m₂ := Nat.pow_left_injective two_ne_zero hsum_sq
  have hlt₁ := h₁.lt
  have hlt₂ := h₂.lt
  omega

private theorem param_eq_of_typeII {n₁ m₁ n₂ m₂ : ℕ} (h₁ : IsPythagoreanParam n₁ m₁)
    (h₂ : IsPythagoreanParam n₂ m₂) (hm2 : 2 * m₁ ^ 2 = 2 * m₂ ^ 2)
    (hdiff : n₁ ^ 2 - m₁ ^ 2 = n₂ ^ 2 - m₂ ^ 2) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have hm_sq : m₁ ^ 2 = m₂ ^ 2 := by omega
  have hm : m₁ = m₂ := Nat.pow_left_injective two_ne_zero hm_sq
  have hle₁ : m₁ ^ 2 ≤ n₁ ^ 2 := Nat.pow_le_pow_left h₁.lt.le 2
  have hle₂ : m₂ ^ 2 ≤ n₂ ^ 2 := Nat.pow_le_pow_left h₂.lt.le 2
  have hn_sq : n₁ ^ 2 = n₂ ^ 2 := by omega
  exact ⟨Nat.pow_left_injective two_ne_zero hn_sq, hm⟩

/-- Every primitive $DS$-triple $[c, c, d]$ has a unique generating pair `(n, m) : ℕ × ℕ` in
$\mathcal{M}$. -/
theorem existsUnique_param_of_left_eq {c d : ℕ} (h : IsPrimitiveDSTriple c c d) :
    ∃! p : ℕ × ℕ, IsPythagoreanParam p.1 p.2 ∧
      ((p.1 ^ 2 + p.2 ^ 2 < 4 * p.1 * p.2 ∧ c = (p.1 - p.2) ^ 2 ∧ d = 2 * p.1 * p.2) ∨
        (3 * p.2 ^ 2 < p.1 ^ 2 ∧ c = 2 * p.2 ^ 2 ∧ d = p.1 ^ 2 - p.2 ^ 2)) := by
  obtain ⟨n, m, hp, hbr⟩ := (isPrimitiveDSTriple_left_eq_iff c d).mp h
  refine ⟨(n, m), ⟨hp, hbr⟩, ?_⟩
  rintro ⟨n', m'⟩ ⟨hp', hbr'⟩
  rcases hbr with ⟨_, hc, hd⟩ | ⟨_, hc, hd⟩ <;>
    rcases hbr' with ⟨_, hc', hd'⟩ | ⟨_, hc', hd'⟩
  · obtain ⟨rfl, rfl⟩ := param_eq_of_typeI hp' hp (hc'.symm.trans hc) (hd'.symm.trans hd)
    rfl
  · exfalso
    have hev : Even (n' ^ 2 - m' ^ 2) := ⟨n * m, by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hp'.odd_sq_sub_sq) hev
  · exfalso
    have hev : Even (n ^ 2 - m ^ 2) := ⟨n' * m', by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hp.odd_sq_sub_sq) hev
  · obtain ⟨rfl, rfl⟩ := param_eq_of_typeII hp' hp (hc'.symm.trans hc) (hd'.symm.trans hd)
    rfl

/-- Unique parameter recovery for a primitive $DS$-triple $[c, c, d]$ stated with the real Type II
inequality $\sqrt{3}\, m < n$. -/
theorem existsUnique_param_of_left_eq_real {c d : ℕ} (h : IsPrimitiveDSTriple c c d) :
    ∃! p : ℕ × ℕ, IsPythagoreanParam p.1 p.2 ∧
      ((p.1 ^ 2 + p.2 ^ 2 < 4 * p.1 * p.2 ∧ c = (p.1 - p.2) ^ 2 ∧ d = 2 * p.1 * p.2) ∨
        (Real.sqrt 3 * (p.2 : ℝ) < (p.1 : ℝ) ∧ c = 2 * p.2 ^ 2 ∧ d = p.1 ^ 2 - p.2 ^ 2)) := by
  simpa only [sqrt_three_mul_lt_iff] using existsUnique_param_of_left_eq h

/-- Complete bidirectional classification of primitive $DS$-triples of type $[c, d, d]$
(Proposition 4, integer form). -/
theorem isPrimitiveDSTriple_right_eq_iff (c d : ℕ) :
    IsPrimitiveDSTriple c d d ↔
      ∃ n m : ℕ, IsPythagoreanParam n m ∧
        ((4 * n * m < n ^ 2 + m ^ 2 ∧ c = 2 * n * m ∧ d = (n - m) ^ 2) ∨
          (n ^ 2 < 3 * m ^ 2 ∧ c = n ^ 2 - m ^ 2 ∧ d = 2 * m ^ 2)) := by
  constructor
  · intro h
    have hlt_cd : c < d := h.lt_of_right_eq
    obtain ⟨n, m, hparam, hz, ⟨_, hc⟩ | ⟨_, hc⟩⟩ :=
      nat_primitive_pythagorean_classification h.isDSTriple.dsRoot_pos h.isDSTriple.pos₁
        h.pythagoreanTriple_of_right_eq h.coprime_right_eq.1
    · refine ⟨n, m, hparam, Or.inl ?_⟩
      have hd : d = (n - m) ^ 2 := by
        apply Nat.cast_injective (R := ℤ)
        have hle : m ≤ n := hparam.lt.le
        have hz' : (c : ℤ) + d = (n : ℤ) ^ 2 + m ^ 2 := by exact_mod_cast hz
        have hc' : (c : ℤ) = 2 * (n : ℤ) * m := by exact_mod_cast hc
        push_cast [hle]
        linarith
      rw [hc, hd] at hlt_cd
      exact ⟨(two_mul_lt_sub_sq_iff hparam.lt.le).mp hlt_cd, hc, hd⟩
    · refine ⟨n, m, hparam, Or.inr ?_⟩
      have hle2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hparam.lt.le 2
      have hd : d = 2 * m ^ 2 := by omega
      rw [hc, hd] at hlt_cd
      exact ⟨by omega, hc, hd⟩
  · rintro ⟨n, m, hparam, ⟨hlt, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩⟩
    · exact (hparam.typeI_right hlt).1
    · exact (hparam.typeII_right hlt).1

/-- Complete bidirectional classification of primitive $DS$-triples of type $[c, d, d]$ stated with
the real inequality $n < \sqrt{3}\, m$ for Type II (Proposition 4). -/
theorem isPrimitiveDSTriple_right_eq_iff_real (c d : ℕ) :
    IsPrimitiveDSTriple c d d ↔
      ∃ n m : ℕ, IsPythagoreanParam n m ∧
        ((4 * n * m < n ^ 2 + m ^ 2 ∧ c = 2 * n * m ∧ d = (n - m) ^ 2) ∨
          ((n : ℝ) < Real.sqrt 3 * (m : ℝ) ∧ c = n ^ 2 - m ^ 2 ∧ d = 2 * m ^ 2)) := by
  rw [isPrimitiveDSTriple_right_eq_iff]
  refine exists_congr fun n ↦ exists_congr fun m ↦ and_congr_right fun _ ↦
    or_congr_right (and_congr_left fun _ ↦ (lt_sqrt_three_mul_iff n m).symm)

/-- Every primitive $DS$-triple $[c, d, d]$ has a unique generating pair `(n, m) : ℕ × ℕ` in
$\mathcal{M}$. -/
theorem existsUnique_param_of_right_eq {c d : ℕ} (h : IsPrimitiveDSTriple c d d) :
    ∃! p : ℕ × ℕ, IsPythagoreanParam p.1 p.2 ∧
      ((4 * p.1 * p.2 < p.1 ^ 2 + p.2 ^ 2 ∧ c = 2 * p.1 * p.2 ∧ d = (p.1 - p.2) ^ 2) ∨
        (p.1 ^ 2 < 3 * p.2 ^ 2 ∧ c = p.1 ^ 2 - p.2 ^ 2 ∧ d = 2 * p.2 ^ 2)) := by
  obtain ⟨n, m, hp, hbr⟩ := (isPrimitiveDSTriple_right_eq_iff c d).mp h
  refine ⟨(n, m), ⟨hp, hbr⟩, ?_⟩
  rintro ⟨n', m'⟩ ⟨hp', hbr'⟩
  rcases hbr with ⟨_, hc, hd⟩ | ⟨_, hc, hd⟩ <;>
    rcases hbr' with ⟨_, hc', hd'⟩ | ⟨_, hc', hd'⟩
  · obtain ⟨rfl, rfl⟩ := param_eq_of_typeI hp' hp (hd'.symm.trans hd) (hc'.symm.trans hc)
    rfl
  · exfalso
    have hev : Even (n' ^ 2 - m' ^ 2) := ⟨n * m, by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hp'.odd_sq_sub_sq) hev
  · exfalso
    have hev : Even (n ^ 2 - m ^ 2) := ⟨n' * m', by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hp.odd_sq_sub_sq) hev
  · obtain ⟨rfl, rfl⟩ := param_eq_of_typeII hp' hp (hd'.symm.trans hd) (hc'.symm.trans hc)
    rfl

/-- Unique parameter recovery for a primitive $DS$-triple $[c, d, d]$ stated with the real Type II
inequality $n < \sqrt{3}\, m$. -/
theorem existsUnique_param_of_right_eq_real {c d : ℕ} (h : IsPrimitiveDSTriple c d d) :
    ∃! p : ℕ × ℕ, IsPythagoreanParam p.1 p.2 ∧
      ((4 * p.1 * p.2 < p.1 ^ 2 + p.2 ^ 2 ∧ c = 2 * p.1 * p.2 ∧ d = (p.1 - p.2) ^ 2) ∨
        ((p.1 : ℝ) < Real.sqrt 3 * (p.2 : ℝ) ∧ c = p.1 ^ 2 - p.2 ^ 2 ∧ d = 2 * p.2 ^ 2)) := by
  simpa only [lt_sqrt_three_mul_iff] using existsUnique_param_of_right_eq h

/-! ### Exclusion of double $[c, d, d]$ pairs, concrete benchmark, and infinite families -/

/-- No pair `(n, m)` in $\mathcal{M}$ simultaneously satisfies $4 n m < n^2 + m^2$ and
$n^2 < 3 m^2$; hence a primitive Pythagorean triple never produces two primitive $DS$-triples of
type $[c, d, d]$ (Corollary 1). -/
theorem IsPythagoreanParam.not_both_right_eq {n m : ℕ} (h : IsPythagoreanParam n m) :
    ¬ (4 * n * m < n ^ 2 + m ^ 2 ∧ n ^ 2 < 3 * m ^ 2) := by
  rintro ⟨hI, hII⟩
  have hm := h.pos_right
  have hlt := h.lt
  nlinarith

/-- Real-inequality form of Corollary 1: no `(n, m)` in $\mathcal{M}$ satisfies both
$4 n m < n^2 + m^2$ and $n < \sqrt{3}\, m$. -/
theorem IsPythagoreanParam.not_both_right_eq_real {n m : ℕ} (h : IsPythagoreanParam n m) :
    ¬ (4 * n * m < n ^ 2 + m ^ 2 ∧ (n : ℝ) < Real.sqrt 3 * (m : ℝ)) := by
  rw [lt_sqrt_three_mul_iff]
  exact h.not_both_right_eq

/-- Every `IsPythagoreanParam n m` falls into one of three regimes (Corollary 1): both associated
primitive $DS$-triples have type $[c, c, d]$, Type I has $[c, c, d]$ while Type II has $[c, d, d]$,
or Type I has $[c, d, d]$ while Type II has $[c, c, d]$. -/
theorem IsPythagoreanParam.regime_cases {n m : ℕ} (h : IsPythagoreanParam n m) :
    (n ^ 2 + m ^ 2 < 4 * n * m ∧ 3 * m ^ 2 < n ^ 2) ∨
      (n ^ 2 + m ^ 2 < 4 * n * m ∧ n ^ 2 < 3 * m ^ 2) ∨
      (4 * n * m < n ^ 2 + m ^ 2 ∧ 3 * m ^ 2 < n ^ 2) := by
  have hneI := h.sq_add_sq_ne_four_mul
  have hneII := h.three_mul_sq_ne_sq
  have hnot := h.not_both_right_eq
  omega

/-- Real-inequality form of `IsPythagoreanParam.regime_cases` (Corollary 1). -/
theorem IsPythagoreanParam.regime_cases_real {n m : ℕ} (h : IsPythagoreanParam n m) :
    (n ^ 2 + m ^ 2 < 4 * n * m ∧ Real.sqrt 3 * (m : ℝ) < (n : ℝ)) ∨
      (n ^ 2 + m ^ 2 < 4 * n * m ∧ (n : ℝ) < Real.sqrt 3 * (m : ℝ)) ∨
      (4 * n * m < n ^ 2 + m ^ 2 ∧ Real.sqrt 3 * (m : ℝ) < (n : ℝ)) := by
  rw [sqrt_three_mul_lt_iff, lt_sqrt_three_mul_iff]
  exact h.regime_cases

/-- Concrete Type I $[c, d, d]$ benchmark $[44, 81, 81]$ generated by $(n, m) = (11, 2)$
(Example 2), with $q = 117$, $c_{4,-} = -28$, $c_{4,+} = 440$, and primitive Pythagorean triple
$(117, 44, 125)$. -/
theorem example_param_11_2_right :
    IsPythagoreanParam 11 2 ∧ 4 * 11 * 2 < 11 ^ 2 + 2 ^ 2 ∧
      IsPrimitiveDSTriple 44 81 81 ∧ dsRoot 44 81 81 = 117 ∧
      fourthCurvatureMinus 44 81 81 = -28 ∧ fourthCurvaturePlus 44 81 81 = 440 ∧
      PythagoreanTriple 117 44 125 := by
  have hp : IsPythagoreanParam 11 2 := by decide
  have hI := hp.typeI_right (by decide)
  refine ⟨hp, by decide, ?_, ?_, ?_, ?_, by rfl⟩
  · simpa using hI.1
  · simpa using hI.2.2.1
  · simpa using hI.2.2.2.2
  · simpa using hI.2.2.2.1

/-- Companion Type II $[c, c, d]$ benchmark $[8, 8, 117]$ generated by the same pair
$(n, m) = (11, 2)$ (Example 2), satisfying $2 \sqrt{3} < 11$, with $q = 44$, $c_{4,-} = 45$,
$c_{4,+} = 221$, and Pythagorean triple $(44, 117, 125)$. -/
theorem example_param_11_2_left :
    IsPythagoreanParam 11 2 ∧ 2 * Real.sqrt 3 < 11 ∧ 3 * 2 ^ 2 < 11 ^ 2 ∧
      IsPrimitiveDSTriple 8 8 117 ∧ dsRoot 8 8 117 = 44 ∧
      fourthCurvatureMinus 8 8 117 = 45 ∧ fourthCurvaturePlus 8 8 117 = 221 ∧
      PythagoreanTriple 44 117 125 := by
  have hp : IsPythagoreanParam 11 2 := by decide
  have hsq : 3 * 2 ^ 2 < 11 ^ 2 := by decide
  have hreal : 2 * Real.sqrt 3 < 11 := by
    have h' : Real.sqrt 3 * (2 : ℕ) < (11 : ℕ) := (sqrt_three_mul_lt_iff 11 2).mpr hsq
    push_cast at h'
    linarith
  have hII := hp.typeII_left hsq
  refine ⟨hp, hreal, hsq, ?_, ?_, ?_, ?_, by rfl⟩
  · simpa using hII.1
  · simpa using hII.2.2.1
  · simpa using hII.2.2.2.2
  · simpa using hII.2.2.2.1

/-- Triangular number $T(k) = k (k + 1) / 2$. -/
@[expose]
def triangularNum (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Defining formula for `triangularNum`. -/
theorem triangularNum_def (k : ℕ) : triangularNum k = k * (k + 1) / 2 := by
  rfl

@[simp, grind =]
theorem triangularNum_zero : triangularNum 0 = 0 := by
  rfl

@[simp, grind =]
theorem triangularNum_one : triangularNum 1 = 1 := by
  rfl

@[simp, grind =]
theorem two_mul_triangularNum (k : ℕ) : 2 * triangularNum k = k * (k + 1) := by
  rw [triangularNum_def]
  have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  exact Nat.mul_div_cancel' hev

/-- Step recurrence $T(k + 1) = T(k) + (k + 1)$ for triangular numbers. -/
theorem triangularNum_succ (k : ℕ) : triangularNum (k + 1) = triangularNum k + (k + 1) := by
  have h1 := two_mul_triangularNum (k + 1)
  have h2 := two_mul_triangularNum k
  linarith

/-- Consecutive pairs $(n, n - 1)$ belong to $\mathcal{M}$ for all $n \ge 2$. -/
theorem isPythagoreanParam_sub_one {n : ℕ} (hn : 2 ≤ n) :
    IsPythagoreanParam n (n - 1) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hcop : (n - 1 + 1).Coprime (n - 1) := by simp
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hcop
  · rw [Nat.odd_iff]
    omega

/-- Infinite Type I $[1, 1, 4 T(n - 1)]$ family generated by $(n, m) = (n, n - 1)$ for $n \ge 2$
(Note 1), with $q = 2 n - 1$, $c_{4,+} = 4 T(n)$, and $c_{4,-} = 4 T(n - 2)$. -/
theorem isPrimitiveDSTriple_one_one_four_triangular {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 + (n - 1) ^ 2 < 4 * n * (n - 1) ∧
      IsPrimitiveDSTriple 1 1 (4 * triangularNum (n - 1)) ∧
      dsRoot 1 1 (4 * triangularNum (n - 1)) = 2 * n - 1 ∧
      fourthCurvaturePlus 1 1 (4 * triangularNum (n - 1)) = 4 * (triangularNum n : ℤ) ∧
      fourthCurvatureMinus 1 1 (4 * triangularNum (n - 1)) =
        4 * (triangularNum (n - 2) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hk2 : k + 2 - 2 = k := by omega
  rw [hk1, hk2]
  have hp : IsPythagoreanParam (k + 2) (k + 1) := by
    simpa only [hk1] using isPythagoreanParam_sub_one (n := k + 2) (by omega)
  have hlt : (k + 2) ^ 2 + (k + 1) ^ 2 < 4 * (k + 2) * (k + 1) := by nlinarith
  have hI := hp.typeI_left hlt
  have hsub0 : (k + 2) - (k + 1) = 1 := by omega
  have hsub1 : ((k + 2) - (k + 1)) ^ 2 = 1 := by rw [hsub0]; rfl
  have hd_eq : 2 * (k + 2) * (k + 1) = 4 * triangularNum (k + 1) := by
    have ht := two_mul_triangularNum (k + 1)
    linarith
  have hq_eq : (k + 2) ^ 2 - (k + 1) ^ 2 = 2 * (k + 2) - 1 := by
    zify [show (k + 1) ^ 2 ≤ (k + 2) ^ 2 by nlinarith, show 1 ≤ 2 * (k + 2) by omega]
    ring
  have hcp_eq : 2 * ((k + 2 : ℕ) : ℤ) * (2 * (k + 2 : ℕ) - (k + 1 : ℕ)) =
      4 * (triangularNum (k + 2) : ℤ) := by
    have ht : (2 * triangularNum (k + 2) : ℤ) = ((k + 2 : ℕ) : ℤ) * (k + 3 : ℕ) := by
      exact_mod_cast two_mul_triangularNum (k + 2)
    push_cast at ht ⊢
    linarith
  have hcm_eq : 2 * ((k + 1 : ℕ) : ℤ) * (2 * (k + 1 : ℕ) - (k + 2 : ℕ)) =
      4 * (triangularNum k : ℤ) := by
    have ht : (2 * triangularNum k : ℤ) = (k : ℤ) * (k + 1) := by
      exact_mod_cast two_mul_triangularNum k
    push_cast at ht ⊢
    linarith
  rw [hsub1, hd_eq] at hI
  exact ⟨hlt, hI.1, hI.2.2.1.trans hq_eq, hI.2.2.2.1.trans hcp_eq, hI.2.2.2.2.trans hcm_eq⟩

/-- Pairs $(2 k, 1)$ belong to $\mathcal{M}$ for all $k \ge 1$. -/
theorem isPythagoreanParam_two_mul_one {k : ℕ} (hk : 1 ≤ k) :
    IsPythagoreanParam (2 * k) 1 :=
  ⟨by decide, by omega, Nat.coprime_one_right _, ⟨k, rfl⟩⟩

/-- Infinite Type II $[2, 2, 4 k^2 - 1]$ family generated by $(n, m) = (2 k, 1)$ for $k \ge 1$
(Note 1), with $q = 4 k$, $c_{4,+} = (2 k + 1)(2 k + 3)$, and $c_{4,-} = (2 k - 1)(2 k - 3)$. -/
theorem isPrimitiveDSTriple_two_two_four_sq_sub_one {k : ℕ} (hk : 1 ≤ k) :
    3 * 1 ^ 2 < (2 * k) ^ 2 ∧
      IsPrimitiveDSTriple 2 2 (4 * k ^ 2 - 1) ∧
      dsRoot 2 2 (4 * k ^ 2 - 1) = 4 * k ∧
      fourthCurvaturePlus 2 2 (4 * k ^ 2 - 1) = (2 * (k : ℤ) + 1) * (2 * k + 3) ∧
      fourthCurvatureMinus 2 2 (4 * k ^ 2 - 1) = (2 * (k : ℤ) - 1) * (2 * k - 3) := by
  have hp := isPythagoreanParam_two_mul_one hk
  have hlt : 3 * 1 ^ 2 < (2 * k) ^ 2 := by nlinarith
  have hII := hp.typeII_left hlt
  have hc_eq : 2 * 1 ^ 2 = 2 := by rfl
  have hd_eq : (2 * k) ^ 2 - 1 ^ 2 = 4 * k ^ 2 - 1 := by
    have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [h4, one_pow]
  rw [hc_eq, hd_eq] at hII
  refine ⟨hlt, hII.1, hII.2.2.1.trans (by ring), ?_, ?_⟩
  · rw [hII.2.2.2.1]; push_cast; ring
  · rw [hII.2.2.2.2]; push_cast; ring

end Papers.arxiv_2503_08631

end
