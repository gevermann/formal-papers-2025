module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2509_05897.Defs

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Guillera $q$-Wilf--Zeilberger Pair and Polynomial Identities (Section 4)

Formalization of the Guillera $q$-WZ pair $(F, G)$, diagonal companion $H$, and `EKHAD` seed
objects from Section 4 (*$q$-analogues of Guillera's formulas*) of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Bivariate $q$-WZ pair `(guilleraF, guilleraG)` and companion `guilleraH`**:
   the explicit $q$-WZ pair under the substitution $q \mapsto s^2$ with $(1 - s^{2n})^3$
   cancelled in `guilleraG` so `guilleraG 0 k s` is regular at $n = 0$, together with the
   `EKHAD` seed objects (`guilleraEKHADSeed`, `guilleraEKHADP1`, `guilleraEKHADP2`,
   `guilleraEKHADG`).
2. **Exact $q$-WZ difference equation (`guillera_wz_eq`, `isWZPair_guillera`)**:
   proof that $F(n+1, k; s^2) - F(n, k; s^2) = G(n, k+1; s^2) - G(n, k; s^2)$ for all
   $n \in \mathbb{N}$ and complex $k$ with $\lVert s^{2k} \rVert \le 1$ whenever
   $0 < \lVert s \rVert < 1$, together with the integer-order specialization
   `guilleraKPoch_natCast`.

## Main declarations

* `Papers.arxiv_2509_05897.guilleraNPoch`, `Papers.arxiv_2509_05897.guilleraKPoch`,
  `Papers.arxiv_2509_05897.guilleraTau`: building blocks of the Guillera $q$-WZ pair.
* `Papers.arxiv_2509_05897.guilleraF`, `Papers.arxiv_2509_05897.guilleraG`,
  `Papers.arxiv_2509_05897.guilleraH`: explicit $q$-WZ pair and diagonal companion.
* `Papers.arxiv_2509_05897.guilleraEKHADSeed`, `Papers.arxiv_2509_05897.guilleraEKHADP1`,
  `Papers.arxiv_2509_05897.guilleraEKHADP2`, `Papers.arxiv_2509_05897.guilleraEKHADG`:
  `EKHAD` seed and recurrence polynomial coefficients.
* `Papers.arxiv_2509_05897.guilleraF_zero_left`,
  `Papers.arxiv_2509_05897.guilleraKPoch_natCast`,
  `Papers.arxiv_2509_05897.guillera_wz_eq`, `Papers.arxiv_2509_05897.isWZPair_guillera`:
  vanishing at $n = 0$, integer-$k$ finite product specialization, and exact $q$-WZ difference
  equation.

## Source correspondence

* Section 4 (`\eqref{EKHADqGuillera}`): `guilleraEKHADSeed`, `guilleraEKHADP1`,
  `guilleraEKHADP2`, `guilleraEKHADG`.
* Section 4: `guilleraF`, `guilleraG`, `guilleraTau`,
  `guillera_wz_eq`, `isWZPair_guillera`.
* Section 4: `guilleraH`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Explicit Guillera $q$-WZ pair and `EKHAD`-normalization -/

section GuilleraWZPair

/-- Finite $n$-index $q$-Pochhammer factor
$\left[\begin{smallmatrix} s, s, s \\ -1, -1, -1, -s, -s, -s, s^2, s^2, s^2, s^2, s^2
\end{smallmatrix} \mid s^2\right]_n \left[\begin{smallmatrix} s^{-1}, s \end{smallmatrix}
\mid s^4\right]_n$ in `guilleraF` and `guilleraG`. -/
noncomputable def guilleraNPoch (n : ℕ) (s : ℂ) : ℂ :=
  (TauCeti.qPochhammer s (s ^ 2) n ^ 3 /
    (TauCeti.qPochhammer (-1) (s ^ 2) n ^ 3 * TauCeti.qPochhammer (-s) (s ^ 2) n ^ 3 *
      TauCeti.qPochhammer (s ^ 2) (s ^ 2) n ^ 5)) *
    (TauCeti.qPochhammer s⁻¹ (s ^ 4) n * TauCeti.qPochhammer s (s ^ 4) n)

/-- Complex-order $k$-index $q$-Pochhammer factor
$\left[\begin{smallmatrix} s, s, s \\ s^{3 - 4n}, s^{2 + 2n}, s^{2 + 2n}
\end{smallmatrix} \mid s^2\right]_k$. -/
noncomputable def guilleraKPoch (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  ((TauCeti.qPochhammerInf s (s ^ 2) /
      TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2)) ^ 3) /
    ((TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) /
        TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ)) * s ^ (2 * k)) (s ^ 2)) *
      (TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) /
        TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * s ^ (2 * k)) (s ^ 2)) ^ 2)

/-- The 14-term certificate polynomial $\tau(n, k; s)$ from Section 4 under $q \mapsto s^2$. -/
noncomputable def guilleraTau (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  -3 * s ^ (2 * k + ((4 * n + 1 : ℕ) : ℂ)) - 3 * s ^ (2 * k + ((6 * n + 2 : ℕ) : ℂ)) +
    s ^ (2 * k + ((8 * n + 1 : ℕ) : ℂ)) - 2 * s ^ (2 * k + ((8 * n + 3 : ℕ) : ℂ)) +
    3 * s ^ (2 * k + ((10 * n + 2 : ℕ) : ℂ)) + 3 * s ^ (2 * k + ((12 * n + 3 : ℕ) : ℂ)) +
    s ^ (2 * k + ((14 * n + 4 : ℕ) : ℂ)) + 3 * s ^ (2 * n + 1) + 3 * s ^ (4 * n + 2) -
    2 * s ^ (6 * n + 1) + s ^ (6 * n + 3) - 3 * s ^ (8 * n + 2) -
    3 * s ^ (10 * n + 3) + 1

/-- The $F$-component of the Guillera $q$-WZ pair (Section 4) under $q \mapsto s^2$. -/
noncomputable def guilleraF (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  8 * s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (s + 1) ^ 5 * (1 - s ^ (2 * n)) ^ 3 /
      ((1 - s) ^ 3 * s) *
    guilleraNPoch n s * guilleraKPoch n k s

/-- The $G$-component of the Guillera $q$-WZ pair (Section 4) under $q \mapsto s^2$, with
$(1 - s^{2n})^3$ cancelled between $R(n, k; s^2)$ and $F(n, k; s^2)$ so `guilleraG 0 k s` is
regular at $n = 0$. -/
noncomputable def guilleraG (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  8 * s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (s + 1) ^ 5 /
      ((1 - s) ^ 3 * s * (1 + s ^ (2 * n)) ^ 3) *
    guilleraNPoch n s * guilleraKPoch n k s *
    (s ^ (1 - 2 * k) * (s ^ (2 * k + 2) - s ^ (4 * n + 1)) /
      (s ^ 3 * (1 + s ^ (2 * n + 1)) ^ 3) * guilleraTau n k s)

/-- Diagonal WZ companion `guilleraH n k s = guilleraF (n + 1) (n + k) s + guilleraG n (n + k) s`.
-/
noncomputable def guilleraH (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  guilleraF (n + 1) ((n : ℂ) + k) s + guilleraG n ((n : ℂ) + k) s

/-- Unnormalized `EKHAD` input seed `\eqref{EKHADqGuillera}` under $q \mapsto s^2$. -/
noncomputable def guilleraEKHADSeed (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n => s ^ (2 * k) * guilleraKPoch n k s

/-- Leading polynomial coefficient $p_1(n, s)$ in the first-order $q$-Zeilberger recurrence. -/
noncomputable def guilleraEKHADP1 (n : ℕ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    -s ^ (4 * n + 2) * (1 - s ^ (2 * n + 1)) ^ 3 * (1 - s ^ (4 * (n : ℤ) - 1)) *
      (1 - s ^ (4 * n + 1))

/-- Trailing polynomial coefficient $p_2(n, s)$ in the first-order $q$-Zeilberger recurrence. -/
noncomputable def guilleraEKHADP2 (n : ℕ) (s : ℂ) : ℂ :=
  (1 - s ^ (2 * n)) ^ 3 * (1 + s ^ (2 * n)) ^ 3 * (1 + s ^ (2 * n + 1)) ^ 3 *
    (1 - s ^ (2 * n + 2)) ^ 2

/-- Unnormalized `EKHAD` companion $\mathscr{G}(n, k; s)$ corresponding to `guilleraG`. -/
noncomputable def guilleraEKHADG (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    (-1 : ℂ) ^ (n + 1) * guilleraEKHADP2 n s *
      (∏ i ∈ Finset.Ico 1 n, guilleraEKHADP1 i s / guilleraEKHADP2 i s)⁻¹ *
      guilleraG n k s

/-- Definitional expansion of `guilleraNPoch`. -/
theorem guilleraNPoch_def (n : ℕ) (s : ℂ) :
    guilleraNPoch n s =
      (TauCeti.qPochhammer s (s ^ 2) n ^ 3 /
        (TauCeti.qPochhammer (-1) (s ^ 2) n ^ 3 * TauCeti.qPochhammer (-s) (s ^ 2) n ^ 3 *
          TauCeti.qPochhammer (s ^ 2) (s ^ 2) n ^ 5)) *
        (TauCeti.qPochhammer s⁻¹ (s ^ 4) n * TauCeti.qPochhammer s (s ^ 4) n) := by rfl

/-- Definitional expansion of `guilleraKPoch`. -/
theorem guilleraKPoch_def (n : ℕ) (k : ℂ) (s : ℂ) :
    guilleraKPoch n k s =
      ((TauCeti.qPochhammerInf s (s ^ 2) /
          TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2)) ^ 3) /
        ((TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) /
            TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ)) * s ^ (2 * k)) (s ^ 2)) *
          (TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) /
            TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * s ^ (2 * k)) (s ^ 2)) ^ 2) := by rfl

/-- Definitional expansion of `guilleraTau`. -/
theorem guilleraTau_def (n : ℕ) (k : ℂ) (s : ℂ) :
    guilleraTau n k s =
      -3 * s ^ (2 * k + ((4 * n + 1 : ℕ) : ℂ)) - 3 * s ^ (2 * k + ((6 * n + 2 : ℕ) : ℂ)) +
        s ^ (2 * k + ((8 * n + 1 : ℕ) : ℂ)) - 2 * s ^ (2 * k + ((8 * n + 3 : ℕ) : ℂ)) +
        3 * s ^ (2 * k + ((10 * n + 2 : ℕ) : ℂ)) + 3 * s ^ (2 * k + ((12 * n + 3 : ℕ) : ℂ)) +
        s ^ (2 * k + ((14 * n + 4 : ℕ) : ℂ)) + 3 * s ^ (2 * n + 1) + 3 * s ^ (4 * n + 2) -
        2 * s ^ (6 * n + 1) + s ^ (6 * n + 3) - 3 * s ^ (8 * n + 2) -
        3 * s ^ (10 * n + 3) + 1 := by rfl

/-- Definitional expansion of `guilleraF`. -/
theorem guilleraF_def (n : ℕ) (k : ℂ) (s : ℂ) :
    guilleraF n k s =
      8 * s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (s + 1) ^ 5 * (1 - s ^ (2 * n)) ^ 3 /
          ((1 - s) ^ 3 * s) *
        guilleraNPoch n s * guilleraKPoch n k s := by rfl

/-- Definitional expansion of `guilleraG`. -/
theorem guilleraG_def (n : ℕ) (k : ℂ) (s : ℂ) :
    guilleraG n k s =
      8 * s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (s + 1) ^ 5 /
          ((1 - s) ^ 3 * s * (1 + s ^ (2 * n)) ^ 3) *
        guilleraNPoch n s * guilleraKPoch n k s *
        (s ^ (1 - 2 * k) * (s ^ (2 * k + 2) - s ^ (4 * n + 1)) /
          (s ^ 3 * (1 + s ^ (2 * n + 1)) ^ 3) * guilleraTau n k s) := by rfl

/-- Definitional expansion of `guilleraH`. -/
theorem guilleraH_def (n : ℕ) (k : ℂ) (s : ℂ) :
    guilleraH n k s = guilleraF (n + 1) ((n : ℂ) + k) s + guilleraG n ((n : ℂ) + k) s := by rfl

/-- Definitional expansion of `guilleraEKHADSeed` at positive indices. -/
theorem guilleraEKHADSeed_succ (m : ℕ) (k : ℂ) (s : ℂ) :
    guilleraEKHADSeed (m + 1) k s = s ^ (2 * k) * guilleraKPoch (m + 1) k s := by rfl

/-- Definitional expansion of `guilleraEKHADSeed` at `0`. -/
@[simp]
theorem guilleraEKHADSeed_zero (k : ℂ) (s : ℂ) :
    guilleraEKHADSeed 0 k s = 0 := by rfl

/-- Definitional expansion of `guilleraEKHADP1` at positive indices. -/
theorem guilleraEKHADP1_succ (m : ℕ) (s : ℂ) :
    guilleraEKHADP1 (m + 1) s =
      -s ^ (4 * (m + 1) + 2) * (1 - s ^ (2 * (m + 1) + 1)) ^ 3 *
        (1 - s ^ (4 * ((m + 1 : ℕ) : ℤ) - 1)) * (1 - s ^ (4 * (m + 1) + 1)) := by rfl

/-- Definitional expansion of `guilleraEKHADP1` at `0`. -/
@[simp]
theorem guilleraEKHADP1_zero (s : ℂ) :
    guilleraEKHADP1 0 s = 0 := by rfl

/-- Definitional expansion of `guilleraEKHADP2`. -/
theorem guilleraEKHADP2_def (n : ℕ) (s : ℂ) :
    guilleraEKHADP2 n s =
      (1 - s ^ (2 * n)) ^ 3 * (1 + s ^ (2 * n)) ^ 3 * (1 + s ^ (2 * n + 1)) ^ 3 *
        (1 - s ^ (2 * n + 2)) ^ 2 := by rfl

/-- Definitional expansion of `guilleraEKHADG` at positive indices. -/
theorem guilleraEKHADG_succ (m : ℕ) (k : ℂ) (s : ℂ) :
    guilleraEKHADG (m + 1) k s =
      (-1 : ℂ) ^ (m + 1 + 1) * guilleraEKHADP2 (m + 1) s *
        (∏ i ∈ Finset.Ico 1 (m + 1), guilleraEKHADP1 i s / guilleraEKHADP2 i s)⁻¹ *
        guilleraG (m + 1) k s := by rfl

/-- Definitional expansion of `guilleraEKHADG` at `0`. -/
@[simp]
theorem guilleraEKHADG_zero (k : ℂ) (s : ℂ) :
    guilleraEKHADG 0 k s = 0 := by rfl

@[simp]
theorem guilleraF_zero_left (k : ℂ) (s : ℂ) : guilleraF 0 k s = 0 := by
  simp [guilleraF]

private lemma odd_zpow_ne_one {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m : ℤ) :
    s ^ (2 * m + 1) ≠ 1 := by
  intro h
  have hnorm : ‖s ^ (2 * m + 1)‖ = 1 := by rw [h, norm_one]
  rw [norm_zpow] at hnorm
  have hne : (2 * m + 1 : ℤ) ≠ 0 := by omega
  have hlt_or_gt : ‖s‖ ^ (2 * m + 1) ≠ 1 := by
    rcases lt_trichotomy (2 * m + 1) 0 with hneg | hzero | hpos
    · have hp : 0 < -(2 * m + 1) := by omega
      have h1 : ‖s‖ ^ (2 * m + 1) = (‖s‖ ^ (-(2 * m + 1)).toNat)⁻¹ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hp.le, ← zpow_neg]
        congr 1; omega
      rw [h1]
      exact inv_ne_one.mpr (pow_lt_one₀ hs0.le hs1 (by omega)).ne
    · exact absurd hzero hne
    · have h1 : ‖s‖ ^ (2 * m + 1) = ‖s‖ ^ (2 * m + 1).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
      rw [h1]
      exact (pow_lt_one₀ hs0.le hs1 (by omega)).ne
  exact hlt_or_gt hnorm

private lemma even_pos_pow_ne_one {s : ℂ} (hs1 : ‖s‖ < 1) {m : ℕ} (hm : 0 < m) :
    s ^ m ≠ 1 := by
  intro h
  have hnorm : ‖s ^ m‖ = 1 := by rw [h, norm_one]
  rw [norm_pow] at hnorm
  exact (pow_lt_one₀ (norm_nonneg s) hs1 hm.ne').ne hnorm

private lemma one_sub_pow_ne_zero {s : ℂ} (hs1 : ‖s‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - s ^ m ≠ 0 :=
  sub_ne_zero.mpr (even_pos_pow_ne_one hs1 hm).symm

private lemma one_add_pow_ne_zero {s : ℂ} (hs1 : ‖s‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + s ^ m ≠ 0 := by
  intro h
  have h1 : s ^ m = -1 := by linear_combination h
  have hnorm : ‖s ^ m‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  exact (pow_lt_one₀ (norm_nonneg s) hs1 hm.ne').ne hnorm

private lemma one_sub_odd_zpow_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m : ℤ) :
    1 - s ^ (2 * m + 1) ≠ 0 :=
  sub_ne_zero.mpr (odd_zpow_ne_one hs0 hs1 m).symm

private lemma guilleraNPoch_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) :
    guilleraNPoch n s ≠ 0 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  have hs4 : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by norm_num)
  rw [guilleraNPoch]
  refine mul_ne_zero (div_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
  · refine pow_ne_zero 3 (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_)
    have h1 : s ^ (2 * j + 1) = 1 := by
      rw [pow_succ', pow_mul]; exact h
    exact even_pos_pow_ne_one hs1 (by omega) h1
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine pow_ne_zero 3 (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_)
      have h1 : s ^ (2 * j) = -1 := by
        rw [pow_mul]
        calc (s ^ 2) ^ j = -(-1 * (s ^ 2) ^ j) := by ring
          _ = -1 := congrArg Neg.neg h
      cases j with
      | zero => simp at h1; norm_num at h1
      | succ j =>
        exact one_add_pow_ne_zero hs1 (by omega : 0 < 2 * (j + 1)) (by rw [h1]; ring)
    · refine pow_ne_zero 3 (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_)
      have h1 : s ^ (2 * j + 1) = -1 := by
        rw [pow_succ', pow_mul]
        calc s * (s ^ 2) ^ j = -(-s * (s ^ 2) ^ j) := by ring
          _ = -1 := congrArg Neg.neg h
      exact one_add_pow_ne_zero hs1 (by omega : 0 < 2 * j + 1) (by rw [h1]; ring)
    · refine pow_ne_zero 5 (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_)
      have h1 : s ^ (2 * (j + 1)) = 1 := by
        rw [show 2 * (j + 1) = 2 + 2 * j by ring, pow_add, pow_mul]; exact h
      exact even_pos_pow_ne_one hs1 (by omega) h1
  · refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
    have h1 : s ^ (4 * (j : ℤ) - 1) = 1 := by
      have hp : (s ^ 4) ^ j = s ^ (4 * (j : ℤ)) := by
        rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
      rw [hp, ← zpow_neg_one, ← zpow_add₀ hs_ne] at h
      convert h using 2; ring
    exact odd_zpow_ne_one hs0 hs1 (2 * (j : ℤ) - 1) (by convert h1 using 2; ring)
  · refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ ?_
    have h1 : s ^ (4 * j + 1) = 1 := by
      rw [pow_succ', pow_mul]; exact h
    exact even_pos_pow_ne_one hs1 (by omega) h1

/-- Agreement of `guilleraKPoch n (m : ℂ) s` with the finite $q$-Pochhammer ratio for `m : ℕ`
when `0 < ‖s‖ < 1`. -/
theorem guilleraKPoch_natCast {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n m : ℕ) :
    guilleraKPoch n (m : ℂ) s =
      TauCeti.qPochhammer s (s ^ 2) m ^ 3 /
        (TauCeti.qPochhammer (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) m *
          TauCeti.qPochhammer (s ^ (2 + 2 * n)) (s ^ 2) m ^ 2) := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  have h2m : s ^ (2 * ((m : ℕ) : ℂ)) = (s ^ 2) ^ m := by
    rw [show (2 : ℂ) * (m : ℂ) = ((2 * m : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
      pow_mul]
  have h1 : TauCeti.qPochhammerInf (s * (s ^ 2) ^ m) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right hs0.le (pow_le_one₀ (norm_nonneg _) hs2.le)).trans_lt hs1
  have h2 : TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ)) * (s ^ 2) ^ m) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hs2 fun j h ↦ ?_
    have hp1 : (s ^ 2) ^ m = s ^ (2 * (m : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
    have hp2 : (s ^ 2) ^ j = s ^ (2 * (j : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
    rw [hp1, hp2, ← zpow_add₀ hs_ne, ← zpow_add₀ hs_ne] at h
    exact odd_zpow_ne_one hs0 hs1 (1 - 2 * (n : ℤ) + (m : ℤ) + (j : ℤ))
      (by convert h using 2; ring)
  have h3 : TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * (s ^ 2) ^ m) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg hs0.le _)
      (pow_le_one₀ (norm_nonneg _) hs2.le)).trans_lt (pow_lt_one₀ hs0.le hs1 (by omega))
  rw [guilleraKPoch, h2m,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hs2 s m,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hs2 (s ^ (3 - 4 * (n : ℤ))) m,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hs2 (s ^ (2 + 2 * n)) m,
    mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h2, mul_div_cancel_right₀ _ h3]

private lemma qPochhammerInf_odd_zpow_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m : ℤ) :
    TauCeti.qPochhammerInf (s ^ (2 * m + 1)) (s ^ 2) ≠ 0 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  refine TauCeti.qPochhammerInf_ne_zero hs2 fun j h ↦ ?_
  have hp : (s ^ 2) ^ j = s ^ (2 * (j : ℤ)) := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
  rw [hp, ← zpow_add₀ hs_ne] at h
  exact odd_zpow_ne_one hs0 hs1 (m + (j : ℤ)) (by convert h using 2; ring)

private lemma guilleraKPoch_cleared {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraKPoch n k s =
      (TauCeti.qPochhammerInf s (s ^ 2) ^ 3 *
        TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ)) * s ^ (2 * k)) (s ^ 2) *
        TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * s ^ (2 * k)) (s ^ 2) ^ 2) /
      (TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2) ^ 3 *
        TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) *
        TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) ^ 2) := by
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  have h1 : TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul]
    nlinarith [norm_nonneg s]
  have h2 : TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) ≠ 0 := by
    convert qPochhammerInf_odd_zpow_ne_zero hs0 hs1 (1 - 2 * (n : ℤ)) using 2; ring
  have h3 : TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
  have h4 : TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * s ^ (2 * k)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) hk).trans_lt
      (pow_lt_one₀ hs0.le hs1 (by omega))
  rw [guilleraKPoch]
  field_simp [h1, h2, h3, h4]

private lemma guilleraKPoch_shift_k {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraKPoch n (k + 1) s *
        ((1 - s ^ (3 - 4 * (n : ℤ)) * s ^ (2 * k)) *
          (1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k)) ^ 2) =
      (1 - s * s ^ (2 * k)) ^ 3 * guilleraKPoch n k s := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  have h2k1 : s ^ (2 * (k + 1)) = s ^ (2 * k) * s ^ 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Complex.cpow_add _ _ hs_ne, Complex.cpow_two]
  have hk1 : ‖s ^ (2 * (k + 1))‖ ≤ 1 := by
    rw [h2k1, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hs2.le).trans hk
  have hs2n : s ^ (2 + 2 * n) = s ^ 2 * s ^ (2 * n) := by ring
  have hd1 : TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul]
    nlinarith [norm_nonneg s]
  have hd2 : TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) ≠ 0 := by
    convert qPochhammerInf_odd_zpow_ne_zero hs0 hs1 (1 - 2 * (n : ℤ)) using 2; ring
  have hd3 : TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
  have h1_ne : 1 - s * s ^ (2 * k) ≠ 0 := by
    intro h
    have hlt : ‖s * s ^ (2 * k)‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg s]
    have heq : s * s ^ (2 * k) = 1 := sub_eq_zero.mp h |>.symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [guilleraKPoch_cleared hs0 hs1 n hk1, guilleraKPoch_cleared hs0 hs1 n hk, h2k1,
    ← mul_assoc s, TauCeti.qPochhammerInf_eq_mul_shift hs2 (s * s ^ (2 * k)),
    ← mul_assoc (s ^ (3 - 4 * (n : ℤ))),
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (s ^ (3 - 4 * (n : ℤ)) * s ^ (2 * k)),
    ← mul_assoc (s ^ (2 + 2 * n)),
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (s ^ (2 + 2 * n) * s ^ (2 * k)), hs2n]
  field_simp [hd1, hd2, hd3, h1_ne]

private lemma guilleraKPoch_shift_n {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraKPoch (n + 1) k s *
        ((1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))) *
          (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ))) *
          (1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k)) ^ 2) =
      ((1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * s ^ (2 * k)) *
        (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) * s ^ (2 * k)) *
        (1 - s ^ 2 * s ^ (2 * n)) ^ 2) * guilleraKPoch n k s := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hs2 : ‖s ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hs1
  have ha1 : s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * s ^ 2 = s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast s 2, ← zpow_add₀ hs_ne]; congr 1; push_cast; ring
  have ha2 : s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) * s ^ 2 = s ^ (3 - 4 * (n : ℤ)) := by
    rw [← zpow_natCast s 2, ← zpow_add₀ hs_ne]; congr 1; push_cast; ring
  have hb1 : s ^ (2 + 2 * n) = s ^ 2 * s ^ (2 * n) := by ring
  have hb2 : s ^ (2 + 2 * (n + 1)) = s ^ 2 * s ^ (2 * n) * s ^ 2 := by ring
  have hd1 : TauCeti.qPochhammerInf (s * s ^ (2 * k)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul]
    nlinarith [norm_nonneg s]
  have hd2 : TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) ≠ 0 := by
    convert qPochhammerInf_odd_zpow_ne_zero hs0 hs1 (1 - 2 * (n : ℤ)) using 2; ring
  have hd3 : TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
  have h1_ne : 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 1) using 2
    push_cast; ring
  have h2_ne : 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 2) using 2
    push_cast; ring
  have h3_ne : 1 - s ^ 2 * s ^ (2 * n) ≠ 0 := by
    have hpow : s ^ 2 * s ^ (2 * n) = s ^ (2 * n + 2) := by ring
    rw [hpow]; exact one_sub_pow_ne_zero hs1 (by omega)
  set u1 : ℂ := s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))
  set u2 : ℂ := s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ))
  set w : ℂ := s ^ (2 * k)
  have hu1_shift : u1 * s ^ 2 = u2 := ha1
  have hu2_shift : u2 * s ^ 2 = s ^ (3 - 4 * (n : ℤ)) := ha2
  have hu1w_shift : u1 * w * s ^ 2 = u2 * w := by
    calc u1 * w * s ^ 2 = (u1 * s ^ 2) * w := by ring
      _ = u2 * w := by rw [hu1_shift]
  have hu2w_shift : u2 * w * s ^ 2 = s ^ (3 - 4 * (n : ℤ)) * w := by
    calc u2 * w * s ^ 2 = (u2 * s ^ 2) * w := by ring
      _ = s ^ (3 - 4 * (n : ℤ)) * w := by rw [hu2_shift]
  have hc1 : s ^ 2 * s ^ (2 * n) * s ^ 2 = s ^ 4 * s ^ (2 * n) := by ring
  have hc2 : s ^ 2 * s ^ (2 * n) * w * s ^ 2 = s ^ 4 * s ^ (2 * n) * w := by ring
  rw [guilleraKPoch_cleared hs0 hs1 (n + 1) hk, guilleraKPoch_cleared hs0 hs1 n hk]
  change (TauCeti.qPochhammerInf s (s ^ 2) ^ 3 *
      TauCeti.qPochhammerInf (u1 * w) (s ^ 2) *
      TauCeti.qPochhammerInf (s ^ (2 + 2 * (n + 1)) * w) (s ^ 2) ^ 2) /
    (TauCeti.qPochhammerInf (s * w) (s ^ 2) ^ 3 *
      TauCeti.qPochhammerInf u1 (s ^ 2) *
      TauCeti.qPochhammerInf (s ^ (2 + 2 * (n + 1))) (s ^ 2) ^ 2) *
    ((1 - u1) * (1 - u2) * (1 - s ^ 2 * s ^ (2 * n) * w) ^ 2) =
    ((1 - u1 * w) * (1 - u2 * w) * (1 - s ^ 2 * s ^ (2 * n)) ^ 2) *
    ((TauCeti.qPochhammerInf s (s ^ 2) ^ 3 *
      TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ)) * w) (s ^ 2) *
      TauCeti.qPochhammerInf (s ^ (2 + 2 * n) * w) (s ^ 2) ^ 2) /
    (TauCeti.qPochhammerInf (s * w) (s ^ 2) ^ 3 *
      TauCeti.qPochhammerInf (s ^ (3 - 4 * (n : ℤ))) (s ^ 2) *
      TauCeti.qPochhammerInf (s ^ (2 + 2 * n)) (s ^ 2) ^ 2))
  rw [TauCeti.qPochhammerInf_eq_mul_shift hs2 u1, hu1_shift,
    TauCeti.qPochhammerInf_eq_mul_shift hs2 u2, hu2_shift,
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (u1 * w), hu1w_shift,
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (u2 * w), hu2w_shift,
    hb1, hb2,
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (s ^ 2 * s ^ (2 * n)), hc1,
    TauCeti.qPochhammerInf_eq_mul_shift hs2 (s ^ 2 * s ^ (2 * n) * w), hc2]
  have hd4 : TauCeti.qPochhammerInf (s ^ 4 * s ^ (2 * n)) (s ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) (pow_le_one₀ hs0.le hs1.le)).trans_lt
      (pow_lt_one₀ hs0.le hs1 (by omega))
  field_simp [hd1, hd2, hd4, h1_ne, h2_ne, h3_ne]

private lemma guillera_fn1_rational (s x w : ℂ) (h1s2x : 1 - s ^ 2 * x ≠ 0) (np kp p2 : ℂ) :
    8 * (s ^ 2 * x ^ 2 * (w * p2)) * (s + 1) ^ 5 * (1 - s ^ 2 * x) ^ 3 / ((1 - s) ^ 3 * s) *
      (np * ((1 - s * x) ^ 3 * (1 - s⁻¹ * x ^ 2) * (1 - s * x ^ 2) /
        ((1 + x) ^ 3 * (1 + s * x) ^ 3 * (1 - s ^ 2 * x) ^ 5))) *
      ((1 - s⁻¹ * x⁻¹ ^ 2 * w) * (1 - s * x⁻¹ ^ 2 * w) * (1 - s ^ 2 * x) ^ 2 /
        ((1 - s⁻¹ * x⁻¹ ^ 2) * (1 - s * x⁻¹ ^ 2) * (1 - s ^ 2 * x * w) ^ 2) * kp) =
    (s ^ 2 * x ^ 2 * (1 - s * x) ^ 3 * (1 - s⁻¹ * x ^ 2) * (1 - s * x ^ 2) *
      (1 - s⁻¹ * x⁻¹ ^ 2 * w) * (1 - s * x⁻¹ ^ 2 * w) /
      ((1 + x) ^ 3 * (1 + s * x) ^ 3 *
        ((1 - s⁻¹ * x⁻¹ ^ 2) * (1 - s * x⁻¹ ^ 2) * (1 - s ^ 2 * x * w) ^ 2))) *
    (8 * w * p2 * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) * np * kp) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - s * x) ^ 3 * (1 - s⁻¹ * x ^ 2) * (1 - s * x ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - s⁻¹ * x⁻¹ ^ 2 * w) * (1 - s * x⁻¹ ^ 2 * w) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + x) ^ 3 * (1 + s * x) ^ 3 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d =
      (1 - s⁻¹ * x⁻¹ ^ 2) * (1 - s * x⁻¹ ^ 2) * (1 - s ^ 2 * x * w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (1 - s) ^ 3 * s := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (s + 1) ^ 5 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - s ^ 2 * x := ⟨_, rfl⟩
  rw [← hu] at h1s2x
  have hcancel : u ^ 5 / u ^ 5 = 1 := div_self (pow_ne_zero 5 h1s2x)
  have hcalc :
      8 * (s ^ 2 * x ^ 2 * (w * p2)) * f * u ^ 3 / e * (np * (a / (c * u ^ 5))) *
          (b * u ^ 2 / d * kp) =
        (s ^ 2 * x ^ 2 * a * b / (c * d)) * (8 * w * p2 * f / e * np * kp) := by
    calc
      8 * (s ^ 2 * x ^ 2 * (w * p2)) * f * u ^ 3 / e * (np * (a / (c * u ^ 5))) *
          (b * u ^ 2 / d * kp)
        = (s ^ 2 * x ^ 2 * a * b / (c * d)) * (8 * w * p2 * f / e * np * kp) * (u ^ 5 / u ^ 5) := by
            ring
      _ = (s ^ 2 * x ^ 2 * a * b / (c * d)) * (8 * w * p2 * f / e * np * kp) := by
            rw [hcancel, mul_one]
  rw [ha, hb, hc, hd, he, hf, hu] at hcalc
  simpa only [mul_assoc] using hcalc

private lemma guillera_wz_poly_id (s x w : ℂ) (hs : s ≠ 0) (hx : x ≠ 0) (hw : w ≠ 0)
    (h1x : 1 + x ≠ 0) (h1sx : 1 + s * x ≠ 0) (h1s2xw : 1 - s ^ 2 * x * w ≠ 0)
    (h1m4 : 1 - s⁻¹ * x⁻¹ ^ 2 ≠ 0) (h2m4 : 1 - s * x⁻¹ ^ 2 ≠ 0) :
    s ^ 2 * x ^ 2 * (1 - s * x) ^ 3 * (1 - s⁻¹ * x ^ 2) * (1 - s * x ^ 2) *
      (1 - s⁻¹ * x⁻¹ ^ 2 * w) * (1 - s * x⁻¹ ^ 2 * w) /
      ((1 + x) ^ 3 * (1 + s * x) ^ 3 *
        ((1 - s⁻¹ * x⁻¹ ^ 2) * (1 - s * x⁻¹ ^ 2) * (1 - s ^ 2 * x * w) ^ 2)) -
    (1 - x) ^ 3 =
    (1 - s * w) ^ 3 * (-s * x ^ 2) /
      (w * s ^ 2 * (1 - s ^ 2 * x * w) ^ 2 * (1 + x) ^ 3 * (1 + s * x) ^ 3) *
      (-3 * (s ^ 2 * w) * s * x ^ 2 - 3 * (s ^ 2 * w) * s ^ 2 * x ^ 3 +
      (s ^ 2 * w) * s * x ^ 4 - 2 * (s ^ 2 * w) * s ^ 3 * x ^ 4 +
      3 * (s ^ 2 * w) * s ^ 2 * x ^ 5 + 3 * (s ^ 2 * w) * s ^ 3 * x ^ 6 +
      (s ^ 2 * w) * s ^ 4 * x ^ 7 +
      3 * s * x + 3 * s ^ 2 * x ^ 2 - 2 * s * x ^ 3 + s ^ 3 * x ^ 3 -
      3 * s ^ 2 * x ^ 4 - 3 * s ^ 3 * x ^ 5 + 1) -
    (s ^ 2 * w - s * x ^ 2) / (w * s ^ 2 * (1 + x) ^ 3 * (1 + s * x) ^ 3) *
      (-3 * w * s * x ^ 2 - 3 * w * s ^ 2 * x ^ 3 + w * s * x ^ 4 - 2 * w * s ^ 3 * x ^ 4 +
      3 * w * s ^ 2 * x ^ 5 + 3 * w * s ^ 3 * x ^ 6 + w * s ^ 4 * x ^ 7 +
      3 * s * x + 3 * s ^ 2 * x ^ 2 - 2 * s * x ^ 3 + s ^ 3 * x ^ 3 -
      3 * s ^ 2 * x ^ 4 - 3 * s ^ 3 * x ^ 5 + 1) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1m4' : s * x ^ 2 - 1 ≠ 0 := fun h ↦ h1m4 (by
    have h' : s * x ^ 2 = 1 := sub_eq_zero.mp h
    rw [sub_eq_zero]; field_simp [hs, hx2]; rw [h'])
  have h2m4' : x ^ 2 - s ≠ 0 := fun h ↦ h2m4 (by
    have h' : x ^ 2 = s := sub_eq_zero.mp h
    rw [sub_eq_zero]; field_simp [hx2]; rw [h'])
  have hden_eq :
      (1 - s⁻¹ * x⁻¹ ^ 2) * (1 - s * x⁻¹ ^ 2) = (s * x ^ 2 - 1) * (x ^ 2 - s) / (s * x ^ 4) := by
    field_simp [hs, hx]
  rw [hden_eq]
  field_simp [hs, hx, hw, h1x, h1sx, h1s2xw, h1m4', h2m4']
  ring

private lemma guillera_wz_units {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    s ≠ 0 ∧ s ^ (2 * k) ≠ 0 ∧ 1 - s ≠ 0 ∧ 1 + s ^ (2 * n) ≠ 0 ∧
      1 + s * s ^ (2 * n) ≠ 0 ∧ 1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k) ≠ 0 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hz_ne : s ^ (2 * k) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hs_ne]; exact Complex.exp_ne_zero _
  have h1s_ne : 1 - s ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hs1; exact lt_irrefl 1 hs1
  have h1X_ne : 1 + s ^ (2 * n) ≠ 0 := by
    cases n with
    | zero => norm_num
    | succ m => exact one_add_pow_ne_zero hs1 (by omega)
  have h1sX_ne : 1 + s * s ^ (2 * n) ≠ 0 := by
    have hp : s * s ^ (2 * n) = s ^ (2 * n + 1) := by ring
    rw [hp]; exact one_add_pow_ne_zero hs1 (by omega)
  have h1s2Xz : 1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k) ≠ 0 := by
    intro h
    have hlt : ‖s ^ 2 * s ^ (2 * n) * s ^ (2 * k)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      have hle2 : ‖s ^ (2 * n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ hs0.le hs1.le
      have hXz : ‖s ^ (2 * n)‖ * ‖s ^ (2 * k)‖ ≤ 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) hk).trans hle2
      have hlt2 : ‖s‖ ^ 2 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
      nlinarith [norm_nonneg s, norm_nonneg (s ^ (2 * n)), norm_nonneg (s ^ (2 * k))]
    have heq : s ^ 2 * s ^ (2 * n) * s ^ (2 * k) = 1 := sub_eq_zero.mp h |>.symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  exact ⟨hs_ne, hz_ne, h1s_ne, h1X_ne, h1sX_ne, h1s2Xz⟩

private lemma guilleraG_shift_k_eq {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraG n (k + 1) s =
      ((1 - s * s ^ (2 * k)) ^ 3 * (-s * (s ^ (2 * n)) ^ 2) /
        (s ^ (2 * k) * s ^ 2 * (1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k)) ^ 2 *
          (1 + s ^ (2 * n)) ^ 3 * (1 + s * s ^ (2 * n)) ^ 3) * guilleraTau n (k + 1) s) *
      (8 * s ^ (2 * k) * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) *
        guilleraNPoch n s * guilleraKPoch n k s) := by
  obtain ⟨hs_ne, hz_ne, h1s_ne, h1X_ne, h1sX_ne, h1s2Xz⟩ := guillera_wz_units hs0 hs1 n hk
  let X : ℂ := s ^ (2 * n)
  let z : ℂ := s ^ (2 * k)
  change z ≠ 0 at hz_ne
  change 1 + X ≠ 0 at h1X_ne
  change 1 + s * X ≠ 0 at h1sX_ne
  change 1 - s ^ 2 * X * z ≠ 0 at h1s2Xz
  let B : ℂ := 8 * z * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) *
    guilleraNPoch n s * guilleraKPoch n k s
  change guilleraG n (k + 1) s =
    ((1 - s * z) ^ 3 * (-s * X ^ 2) /
      (z * s ^ 2 * (1 - s ^ 2 * X * z) ^ 2 * (1 + X) ^ 3 * (1 + s * X) ^ 3) *
      guilleraTau n (k + 1) s) * B
  have hpow1 : s ^ (2 * (k + 1) + ((2 * n ^ 2 : ℕ) : ℂ)) * s ^ (1 - 2 * (k + 1)) =
      s * s ^ (2 * n ^ 2) := by
    rw [← Complex.cpow_add _ _ hs_ne,
      show 2 * (k + 1) + ((2 * n ^ 2 : ℕ) : ℂ) + (1 - 2 * (k + 1)) =
        ((2 * n ^ 2 + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_succ']
  have hpow2 : s ^ (2 * (k + 1) + 2) = s ^ 4 * z := by
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, Complex.cpow_add _ _ hs_ne,
      show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    dsimp only [z]; ring
  have hpow3 : s ^ (4 * n + 1) = s * X ^ 2 := by
    rw [pow_succ', show 4 * n = 2 * n * 2 by ring, pow_mul]
  have hpow4 : s ^ (2 * n + 1) = s * X := by rw [pow_succ']
  have hshift := guilleraKPoch_shift_k hs0 hs1 n hk
  have hnum_fac : s ^ 4 * z - s * X ^ 2 =
      -s * X ^ 2 * (1 - s ^ (3 - 4 * (n : ℤ)) * z) := by
    have hexp : X ^ 2 * s ^ (3 - 4 * (n : ℤ)) = s ^ 3 := by
      dsimp only [X]
      rw [← pow_mul, ← zpow_natCast s (2 * n * 2), ← zpow_add₀ hs_ne, ← zpow_natCast s 3]
      congr 1; push_cast; ring
    calc
      s ^ 4 * z - s * X ^ 2 = -s * X ^ 2 + s * (X ^ 2 * s ^ (3 - 4 * (n : ℤ))) * z := by
        rw [hexp]; ring
      _ = -s * X ^ 2 * (1 - s ^ (3 - 4 * (n : ℤ)) * z) := by ring
  rw [guilleraG, hpow2, hpow3, hpow4, hnum_fac]
  have hprod : 8 * s ^ (2 * (k + 1) + ((2 * n ^ 2 : ℕ) : ℂ)) * (s + 1) ^ 5 /
        ((1 - s) ^ 3 * s * (1 + X) ^ 3) *
      guilleraNPoch n s * guilleraKPoch n (k + 1) s *
      (s ^ (1 - 2 * (k + 1)) * (-s * X ^ 2 * (1 - s ^ (3 - 4 * (n : ℤ)) * z)) /
        (s ^ 3 * (1 + s * X) ^ 3) * guilleraTau n (k + 1) s) =
      8 * (s ^ (2 * (k + 1) + ((2 * n ^ 2 : ℕ) : ℂ)) * s ^ (1 - 2 * (k + 1))) *
        (s + 1) ^ 5 / ((1 - s) ^ 3 * s * (1 + X) ^ 3) *
      guilleraNPoch n s * guilleraKPoch n (k + 1) s *
      ((-s * X ^ 2 * (1 - s ^ (3 - 4 * (n : ℤ)) * z)) /
        (s ^ 3 * (1 + s * X) ^ 3) * guilleraTau n (k + 1) s) := by ring
  rw [hprod, hpow1]
  calc
    8 * (s * s ^ (2 * n ^ 2)) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s * (1 + X) ^ 3) *
        guilleraNPoch n s * guilleraKPoch n (k + 1) s *
        (-s * X ^ 2 * (1 - s ^ (3 - 4 * (n : ℤ)) * z) / (s ^ 3 * (1 + s * X) ^ 3) *
          guilleraTau n (k + 1) s)
        = (8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) * guilleraNPoch n s) *
            (guilleraKPoch n (k + 1) s *
              ((1 - s ^ (3 - 4 * (n : ℤ)) * z) * (1 - s ^ 2 * X * z) ^ 2)) *
            (-s ^ 2 * X ^ 2 / (s ^ 3 * (1 + X) ^ 3 * (1 + s * X) ^ 3 * (1 - s ^ 2 * X * z) ^ 2) *
              guilleraTau n (k + 1) s) := by
          field_simp [hs_ne, h1s_ne, h1X_ne, h1sX_ne, h1s2Xz]
    _ = (8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) * guilleraNPoch n s) *
          ((1 - s * z) ^ 3 * guilleraKPoch n k s) *
          (-s ^ 2 * X ^ 2 / (s ^ 3 * (1 + X) ^ 3 * (1 + s * X) ^ 3 * (1 - s ^ 2 * X * z) ^ 2) *
            guilleraTau n (k + 1) s) := by rw [hshift]
    _ = ((1 - s * z) ^ 3 * (-s * X ^ 2) /
          (z * s ^ 2 * (1 - s ^ 2 * X * z) ^ 2 * (1 + X) ^ 3 * (1 + s * X) ^ 3) *
          guilleraTau n (k + 1) s) * B := by
        dsimp only [B]
        generalize X = x, z = w, guilleraNPoch n s = np, guilleraKPoch n k s = kp,
          s ^ (2 * n ^ 2) = p2, guilleraTau n (k + 1) s = tau at hz_ne h1X_ne h1sX_ne h1s2Xz ⊢
        field_simp [hs_ne, hz_ne, h1s_ne, h1X_ne, h1sX_ne, h1s2Xz]

private lemma guilleraF_succ_n_eq {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraF (n + 1) k s =
      (s ^ 2 * (s ^ (2 * n)) ^ 2 * (1 - s * s ^ (2 * n)) ^ 3 * (1 - s⁻¹ * (s ^ (2 * n)) ^ 2) *
        (1 - s * (s ^ (2 * n)) ^ 2) *
        (1 - s⁻¹ * (s ^ (2 * n))⁻¹ ^ 2 * s ^ (2 * k)) *
        (1 - s * (s ^ (2 * n))⁻¹ ^ 2 * s ^ (2 * k)) /
        ((1 + s ^ (2 * n)) ^ 3 * (1 + s * s ^ (2 * n)) ^ 3 *
          ((1 - s⁻¹ * (s ^ (2 * n))⁻¹ ^ 2) * (1 - s * (s ^ (2 * n))⁻¹ ^ 2) *
            (1 - s ^ 2 * s ^ (2 * n) * s ^ (2 * k)) ^ 2))) *
      (8 * s ^ (2 * k) * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) *
        guilleraNPoch n s * guilleraKPoch n k s) := by
  obtain ⟨hs_ne, _, _, h1X_ne, h1sX_ne, h1s2Xz_ne⟩ := guillera_wz_units hs0 hs1 n hk
  let X : ℂ := s ^ (2 * n)
  let z : ℂ := s ^ (2 * k)
  change 1 + X ≠ 0 at h1X_ne
  change 1 + s * X ≠ 0 at h1sX_ne
  change 1 - s ^ 2 * X * z ≠ 0 at h1s2Xz_ne
  let B : ℂ := 8 * z * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) *
    guilleraNPoch n s * guilleraKPoch n k s
  change guilleraF (n + 1) k s =
    (s ^ 2 * X ^ 2 * (1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) *
      (1 - s⁻¹ * X⁻¹ ^ 2 * z) * (1 - s * X⁻¹ ^ 2 * z) /
      ((1 + X) ^ 3 * (1 + s * X) ^ 3 *
        ((1 - s⁻¹ * X⁻¹ ^ 2) * (1 - s * X⁻¹ ^ 2) * (1 - s ^ 2 * X * z) ^ 2))) * B
  have h1s2X_ne : 1 - s ^ 2 * X ≠ 0 := by
    have hp : s ^ 2 * X = s ^ (2 * n + 2) := by dsimp only [X]; ring
    rw [hp]; exact one_sub_pow_ne_zero hs1 (by omega)
  have h3m4_ne : 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 1) using 2
    push_cast; ring
  have h5m4_ne : 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 2) using 2
    push_cast; ring
  have hNPoch_succ : guilleraNPoch (n + 1) s =
      guilleraNPoch n s *
        ((1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) /
          ((1 + X) ^ 3 * (1 + s * X) ^ 3 * (1 - s ^ 2 * X) ^ 5)) := by
    simp only [guilleraNPoch, TauCeti.qPochhammer_succ]
    have ha1 : 1 - s * (s ^ 2) ^ n = 1 - s * X := by dsimp only [X]; rw [← pow_mul]
    have ha2 : 1 - (-1 : ℂ) * (s ^ 2) ^ n = 1 + X := by dsimp only [X]; rw [← pow_mul]; ring
    have ha3 : 1 - (-s) * (s ^ 2) ^ n = 1 + s * X := by dsimp only [X]; rw [← pow_mul]; ring
    have ha4 : 1 - s ^ 2 * (s ^ 2) ^ n = 1 - s ^ 2 * X := by dsimp only [X]; rw [← pow_mul]
    have ha5 : 1 - s⁻¹ * (s ^ 4) ^ n = 1 - s⁻¹ * X ^ 2 := by
      dsimp only [X]; rw [← pow_mul, ← pow_mul]; congr 2; ring
    have ha6 : 1 - s * (s ^ 4) ^ n = 1 - s * X ^ 2 := by
      dsimp only [X]; rw [← pow_mul, ← pow_mul]; congr 2; ring
    rw [ha1, ha2, ha3, ha4, ha5, ha6]
    field_simp [h1X_ne, h1sX_ne, h1s2X_ne]
  have h1m4 : 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) = 1 - s⁻¹ * X⁻¹ ^ 2 := by
    congr 1; dsimp only [X]
    rw [← zpow_neg_one, ← zpow_natCast s (2 * n), ← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul,
      ← zpow_add₀ hs_ne]
    congr 1; push_cast; ring
  have h2m4 : 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) = 1 - s * X⁻¹ ^ 2 := by
    congr 1; dsimp only [X]
    rw [← zpow_natCast s (2 * n), ← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul,
      ← zpow_one_add₀ hs_ne]
    congr 1; push_cast; ring
  have h1m4z : 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * z = 1 - s⁻¹ * X⁻¹ ^ 2 * z := by
    rw [show 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * z =
      1 - (1 - (1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)))) * z by ring, h1m4]
    ring
  have h2m4z : 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) * z = 1 - s * X⁻¹ ^ 2 * z := by
    rw [show 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) * z =
      1 - (1 - (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)))) * z by ring, h2m4]
    ring
  have hpow : s ^ (2 * k + ((2 * (n + 1) ^ 2 : ℕ) : ℂ)) =
      s ^ 2 * X ^ 2 * (z * s ^ (2 * n ^ 2)) := by
    rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_natCast]
    have hexp : s ^ (2 * (n + 1) ^ 2) = s ^ 2 * X ^ 2 * s ^ (2 * n ^ 2) := by
      dsimp only [X]
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [hexp]; dsimp only [z]; ring
  have h1s2n1 : 1 - s ^ (2 * (n + 1)) = 1 - s ^ 2 * X := by
    dsimp only [X]; rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
  have hshift_n' := guilleraKPoch_shift_n hs0 hs1 n hk
  have hden_ne :
      (1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))) * (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ))) *
        (1 - s ^ 2 * X * z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3m4_ne h5m4_ne) (pow_ne_zero 2 h1s2Xz_ne)
  have hK_next : guilleraKPoch (n + 1) k s =
      ((1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * z) *
        (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) * z) * (1 - s ^ 2 * X) ^ 2) /
      ((1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ))) * (1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ))) *
        (1 - s ^ 2 * X * z) ^ 2) * guilleraKPoch n k s := by
    rw [div_mul_eq_mul_div]
    exact eq_div_of_mul_eq hden_ne hshift_n'
  rw [guilleraF, hpow, h1s2n1, hNPoch_succ, hK_next, h1m4, h2m4, h1m4z, h2m4z]
  dsimp only [B]
  exact guillera_fn1_rational s X z h1s2X_ne
    (guilleraNPoch n s) (guilleraKPoch n k s) (s ^ (2 * n ^ 2))

/-- The exact Wilf--Zeilberger difference equation
`guilleraF (n + 1) k s - guilleraF n k s = guilleraG n (k + 1) s - guilleraG n k s`
for all `n : ℕ` and complex `k` with `‖s ^ (2 * k)‖ ≤ 1` whenever `0 < ‖s‖ < 1`. -/
theorem guillera_wz_eq {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (hk : ‖s ^ (2 * k)‖ ≤ 1) :
    guilleraF (n + 1) k s - guilleraF n k s = guilleraG n (k + 1) s - guilleraG n k s := by
  obtain ⟨hs_ne, hz_ne, h1s_ne, h1X_ne, h1sX_ne, _⟩ := guillera_wz_units hs0 hs1 n hk
  let X : ℂ := s ^ (2 * n)
  let z : ℂ := s ^ (2 * k)
  change z ≠ 0 at hz_ne
  change 1 + X ≠ 0 at h1X_ne
  change 1 + s * X ≠ 0 at h1sX_ne
  let B : ℂ := 8 * z * s ^ (2 * n ^ 2) * (s + 1) ^ 5 / ((1 - s) ^ 3 * s) *
    guilleraNPoch n s * guilleraKPoch n k s
  have hFn : guilleraF n k s = (1 - X) ^ 3 * B := by
    have hpow : s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) = z * s ^ (2 * n ^ 2) := by
      rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_natCast]
    rw [guilleraF, hpow]
    dsimp only [X, B]; ring
  have htau0 : guilleraTau n k s =
      -3 * z * s * X ^ 2 - 3 * z * s ^ 2 * X ^ 3 + z * s * X ^ 4 - 2 * z * s ^ 3 * X ^ 4 +
      3 * z * s ^ 2 * X ^ 5 + 3 * z * s ^ 3 * X ^ 6 + z * s ^ 4 * X ^ 7 +
      3 * s * X + 3 * s ^ 2 * X ^ 2 - 2 * s * X ^ 3 + s ^ 3 * X ^ 3 -
      3 * s ^ 2 * X ^ 4 - 3 * s ^ 3 * X ^ 5 + 1 := by
    rw [guilleraTau]
    have hp : ∀ a b : ℕ, s ^ (2 * k + (((2 * a) * n + b : ℕ) : ℂ)) = z * s ^ b * X ^ a := by
      intro a b
      rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_natCast, pow_add,
        show 2 * a * n = 2 * n * a by ring, pow_mul]
      dsimp only [X, z]; ring
    have hq : ∀ a b : ℕ, s ^ ((2 * a) * n + b) = s ^ b * X ^ a := by
      intro a b
      rw [pow_add, show 2 * a * n = 2 * n * a by ring, pow_mul]
      dsimp only [X]; ring
    rw [hp 2 1, hp 3 2, hp 4 1, hp 4 3, hp 5 2, hp 6 3, hp 7 4,
      hq 1 1, hq 2 2, hq 3 1, hq 3 3, hq 4 2, hq 5 3]
    ring
  have htau1 : guilleraTau n (k + 1) s =
      -3 * (s ^ 2 * z) * s * X ^ 2 - 3 * (s ^ 2 * z) * s ^ 2 * X ^ 3 +
      (s ^ 2 * z) * s * X ^ 4 - 2 * (s ^ 2 * z) * s ^ 3 * X ^ 4 +
      3 * (s ^ 2 * z) * s ^ 2 * X ^ 5 + 3 * (s ^ 2 * z) * s ^ 3 * X ^ 6 +
      (s ^ 2 * z) * s ^ 4 * X ^ 7 +
      3 * s * X + 3 * s ^ 2 * X ^ 2 - 2 * s * X ^ 3 + s ^ 3 * X ^ 3 -
      3 * s ^ 2 * X ^ 4 - 3 * s ^ 3 * X ^ 5 + 1 := by
    rw [guilleraTau]
    have hp : ∀ a b : ℕ, s ^ (2 * (k + 1) + (((2 * a) * n + b : ℕ) : ℂ)) =
        (s ^ 2 * z) * s ^ b * X ^ a := by
      intro a b
      rw [show 2 * (k + 1) + (((2 * a) * n + b : ℕ) : ℂ) =
          2 * k + (((2 * a) * n + (b + 2) : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hs_ne, Complex.cpow_natCast, pow_add,
        show 2 * a * n = 2 * n * a by ring, pow_mul]
      dsimp only [X, z]; ring
    have hq : ∀ a b : ℕ, s ^ ((2 * a) * n + b) = s ^ b * X ^ a := by
      intro a b
      rw [pow_add, show 2 * a * n = 2 * n * a by ring, pow_mul]
      dsimp only [X]; ring
    rw [hp 2 1, hp 3 2, hp 4 1, hp 4 3, hp 5 2, hp 6 3, hp 7 4,
      hq 1 1, hq 2 2, hq 3 1, hq 3 3, hq 4 2, hq 5 3]
    ring
  have h1s2Xz_ne : 1 - s ^ 2 * X * z ≠ 0 := by
    intro h
    have hlt : ‖s ^ 2 * X * z‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      have hle2 : ‖X‖ ≤ 1 := by dsimp only [X]; rw [norm_pow]; exact pow_le_one₀ hs0.le hs1.le
      have hXz : ‖X‖ * ‖z‖ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg X) hk).trans hle2
      have hlt2 : ‖s‖ ^ 2 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
      nlinarith [norm_nonneg s, norm_nonneg X, norm_nonneg z]
    have heq : s ^ 2 * X * z = 1 := sub_eq_zero.mp h |>.symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hGn : guilleraG n k s =
      ((s ^ 2 * z - s * X ^ 2) / (z * s ^ 2 * (1 + X) ^ 3 * (1 + s * X) ^ 3) * guilleraTau n k s) *
        B := by
    have hpow1 : s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * s ^ (1 - 2 * k) = s * s ^ (2 * n ^ 2) := by
      rw [← Complex.cpow_add _ _ hs_ne,
        show 2 * k + ((2 * n ^ 2 : ℕ) : ℂ) + (1 - 2 * k) = ((2 * n ^ 2 + 1 : ℕ) : ℂ) by
          push_cast; ring,
        Complex.cpow_natCast, pow_succ']
    have hpow2 : s ^ (2 * k + 2) = s ^ 2 * z := by
      rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_two]; dsimp only [z]; ring
    have hpow3 : s ^ (4 * n + 1) = s * X ^ 2 := by
      rw [pow_succ', show 4 * n = 2 * n * 2 by ring, pow_mul]
    have hpow4 : s ^ (2 * n + 1) = s * X := by rw [pow_succ']
    rw [guilleraG, hpow2, hpow3, hpow4, show s ^ (2 * n) = X from rfl]
    obtain ⟨p1, hp1⟩ : ∃ p1, p1 = s ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) := ⟨_, rfl⟩
    obtain ⟨p2, hp2⟩ : ∃ p2, p2 = s ^ (1 - 2 * k) := ⟨_, rfl⟩
    obtain ⟨d1, hd1⟩ : ∃ d1, d1 = (1 - s) ^ 3 * s := ⟨_, rfl⟩
    obtain ⟨d2, hd2⟩ : ∃ d2, d2 = (1 + X) ^ 3 := ⟨_, rfl⟩
    obtain ⟨d3, hd3⟩ : ∃ d3, d3 = (1 + s * X) ^ 3 := ⟨_, rfl⟩
    obtain ⟨num, hnum⟩ : ∃ num, num = s ^ 2 * z - s * X ^ 2 := ⟨_, rfl⟩
    rw [← hp1, ← hp2] at hpow1 ⊢
    rw [← hd1, ← hd2, ← hd3, ← hnum]
    calc
      8 * p1 * (s + 1) ^ 5 / (d1 * d2) *
          guilleraNPoch n s * guilleraKPoch n k s *
          (p2 * num / (s ^ 3 * d3) * guilleraTau n k s)
        = (8 * (p1 * p2) * (s + 1) ^ 5 / d1 *
            guilleraNPoch n s * guilleraKPoch n k s) *
            (num / (s ^ 3 * d2 * d3) * guilleraTau n k s) := by ring
      _ = (num / (z * s ^ 2 * d2 * d3) * guilleraTau n k s) * B := by
          rw [hpow1]
          dsimp only [B]
          rw [← hd1]
          field_simp [hs_ne, hz_ne, h1s_ne]
  have hGn1 : guilleraG n (k + 1) s =
      ((1 - s * z) ^ 3 * (-s * X ^ 2) /
        (z * s ^ 2 * (1 - s ^ 2 * X * z) ^ 2 * (1 + X) ^ 3 * (1 + s * X) ^ 3) *
        guilleraTau n (k + 1) s) * B := guilleraG_shift_k_eq hs0 hs1 n hk
  have hFn1 :
      guilleraF (n + 1) k s =
        (s ^ 2 * X ^ 2 * (1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) *
          (1 - s⁻¹ * X⁻¹ ^ 2 * z) * (1 - s * X⁻¹ ^ 2 * z) /
          ((1 + X) ^ 3 * (1 + s * X) ^ 3 *
            ((1 - s⁻¹ * X⁻¹ ^ 2) * (1 - s * X⁻¹ ^ 2) * (1 - s ^ 2 * X * z) ^ 2))) * B :=
    guilleraF_succ_n_eq hs0 hs1 n hk
  have h1m4' : 1 - s⁻¹ * X⁻¹ ^ 2 ≠ 0 := by
    have h1m4 : 1 - s ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) = 1 - s⁻¹ * X⁻¹ ^ 2 := by
      congr 1; dsimp only [X]
      rw [← zpow_neg_one, ← zpow_natCast s (2 * n), ← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul,
        ← zpow_add₀ hs_ne]
      congr 1; push_cast; ring
    rw [← h1m4]
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 1) using 2
    push_cast; ring
  have h2m4' : 1 - s * X⁻¹ ^ 2 ≠ 0 := by
    have h2m4 : 1 - s ^ (5 - 4 * ((n + 1 : ℕ) : ℤ)) = 1 - s * X⁻¹ ^ 2 := by
      congr 1; dsimp only [X]
      rw [← zpow_natCast s (2 * n), ← zpow_neg, ← zpow_natCast _ 2, ← zpow_mul,
        ← zpow_one_add₀ hs_ne]
      congr 1; push_cast; ring
    rw [← h2m4]
    convert one_sub_odd_zpow_ne_zero hs0 hs1 (-2 * ((n + 1 : ℕ) : ℤ) + 2) using 2
    push_cast; ring
  rw [hFn1, hFn, hGn1, hGn, htau0, htau1]
  have hpoly := guillera_wz_poly_id s X z hs_ne (pow_ne_zero (2 * n) hs_ne) hz_ne
    h1X_ne h1sX_ne h1s2Xz_ne h1m4' h2m4'
  generalize hB : B = b
  clear hFn hGn hGn1 hFn1 hB B
  linear_combination b * hpoly

/-- `IsWZPair` instance on `ℕ × ℕ` for `(guilleraF, guilleraG)` when `0 < ‖s‖ < 1`. -/
theorem isWZPair_guillera {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    IsWZPair (fun n k : ℕ ↦ guilleraF n (k : ℂ) s) (fun n k : ℕ ↦ guilleraG n (k : ℂ) s) := by
  intro n k
  dsimp only
  rw [Nat.cast_add, Nat.cast_one]
  refine guillera_wz_eq hs0 hs1 n ?_
  rw [show (2 : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast, norm_pow]
  exact pow_le_one₀ hs0.le hs1.le

end GuilleraWZPair

end Papers.arxiv_2509_05897
