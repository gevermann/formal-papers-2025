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

/-!
# Ramanujan $q$-Wilf--Zeilberger Pair and `EKHAD`-Normalization (Section 3)

Formalization of the Ramanujan $q$-WZ pair $(F, G)$, diagonal companion $H$, exact $q$-WZ
difference equation, and `EKHAD`-normalization derivation from Section 3 of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Bivariate $q$-WZ pair `(ramanujanF, ramanujanG)` and companion `ramanujanH`**:
   the explicit $q$-WZ pair in variable `s` (corresponding to $q \mapsto q^2$, with $(1 - s^n)^2$
   cancelled in `ramanujanG` so `ramanujanG 0 k s` is regular at $n = 0$).
2. **Exact $q$-WZ difference equation (`ramanujanF_wz_diff`, `ramanujanF_wz_diff_ofReal`,
   `isWZPair_ramanujan`)**:
   proof that $F(n+1, k; s) - F(n, k; s) = G(n, k+1; s) - G(n, k; s)$ for all $n \in \mathbb{N}$
   and complex $k$ with $0 \le \mathrm{Re}(k)$ whenever $0 < \lVert s \rVert < 1$, together with the
   integer-order specialization `ramanujanKRatio_natCast`.
3. **`EKHAD`-normalization from `\eqref{qofPochammerk}` (`ramanujanSeed_zeilberger`,
   `ekhadNormalizeF_ramanujanSeed`, `ekhadNormalizeG_ramanujanSeed`,
   `isWZPair_ekhadNormalize_ramanujan`)**:
   verification that the seed $q^k \left[\begin{smallmatrix} q^{1/2}, q^{1/2} \\
   q^{3/2 - 2n}, q^{1+n} \end{smallmatrix} \mid q\right]_k$ satisfies the first-order
   $q$-Zeilberger recurrence and normalizes via `isWZPair_ekhadNormalize` to
   `(-ramanujanF, -ramanujanG)`.

## Main declarations

* `Papers.arxiv_2509_05897.ramanujanBaseCoeff`, `Papers.arxiv_2509_05897.ramanujanKRatio`,
  `Papers.arxiv_2509_05897.ramanujanRCofactor`: building blocks of the Ramanujan $q$-WZ pair.
* `Papers.arxiv_2509_05897.ramanujanF`, `Papers.arxiv_2509_05897.ramanujanG`,
  `Papers.arxiv_2509_05897.ramanujanH`: explicit $q$-WZ pair and diagonal companion.
* `Papers.arxiv_2509_05897.ramanujanF_zero_left`,
  `Papers.arxiv_2509_05897.ramanujanKRatio_natCast`,
  `Papers.arxiv_2509_05897.ramanujanF_wz_diff`,
  `Papers.arxiv_2509_05897.ramanujanF_wz_diff_ofReal`,
  `Papers.arxiv_2509_05897.isWZPair_ramanujan`: exact $q$-WZ difference equation and
  specializations.
* `Papers.arxiv_2509_05897.ramanujanSeedF`, `Papers.arxiv_2509_05897.ramanujanEkhadP₁`,
  `Papers.arxiv_2509_05897.ramanujanEkhadP₂`, `Papers.arxiv_2509_05897.ramanujanSeedG`,
  `Papers.arxiv_2509_05897.ekhadNormalizeF_ramanujanSeed`,
  `Papers.arxiv_2509_05897.ekhadNormalizeG_ramanujanSeed`,
  `Papers.arxiv_2509_05897.ramanujanSeed_zeilberger`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_ramanujan`: `EKHAD`-normalization from
  `\eqref{qofPochammerk}`.

## Source correspondence

* Section 3 (`\eqref{qofPochammerk}`): `ramanujanSeedF`, `ramanujanEkhadP₁`, `ramanujanEkhadP₂`,
  `ramanujanSeedG`, `ramanujanSeed_zeilberger`, `isWZPair_ekhadNormalize_ramanujan`.
* Section 3: `ramanujanF`, `ramanujanG`, `ramanujanF_wz_diff`,
  `isWZPair_ramanujan`.
* Section 3 (`\eqref{Hwithqdefinition}`): `ramanujanH`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### The $q$-WZ pair `(ramanujanF, ramanujanG)` and `EKHAD`-normalization -/

section RamanujanWZPair

/-- Common $n$-dependent Pochhammer product factor in `ramanujanF` and `ramanujanG`
(with $(1 - s^n)^2$ removed) written in variable `s` ($u = s^{1/2}$). -/
noncomputable def ramanujanBaseCoeff (n : ℕ) (s : ℂ) : ℂ :=
  let u : ℂ := s ^ (1 / 2 : ℂ)
  4 * (-1 : ℂ) ^ n * u ^ (3 * (n : ℤ) ^ 2 - 2) * ((1 + u) ^ 3 / (1 - u) ^ 2) *
    (TauCeti.qPochhammer u⁻¹ (s ^ 2) n * TauCeti.qPochhammer u (s ^ 2) n *
      TauCeti.qPochhammer u s n /
      (TauCeti.qPochhammer (-1) s n ^ 2 * TauCeti.qPochhammer (-u) s n ^ 2 *
        TauCeti.qPochhammer s s n ^ 3))

/-- Definitional expansion of `ramanujanBaseCoeff`. -/
theorem ramanujanBaseCoeff_def (n : ℕ) (s : ℂ) :
    ramanujanBaseCoeff n s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      4 * (-1 : ℂ) ^ n * u ^ (3 * (n : ℤ) ^ 2 - 2) * ((1 + u) ^ 3 / (1 - u) ^ 2) *
        (TauCeti.qPochhammer u⁻¹ (s ^ 2) n * TauCeti.qPochhammer u (s ^ 2) n *
          TauCeti.qPochhammer u s n /
          (TauCeti.qPochhammer (-1) s n ^ 2 * TauCeti.qPochhammer (-u) s n ^ 2 *
            TauCeti.qPochhammer s s n ^ 3)) := by
  rfl

/-- Analytic $k$-dependent ratio `(u; s)_k / (s^{n+1}; s)_k` in `ramanujanF` and `ramanujanG`. -/
noncomputable def ramanujanKRatio (n : ℕ) (w s : ℂ) : ℂ :=
  let u : ℂ := s ^ (1 / 2 : ℂ)
  (TauCeti.qPochhammerInf u s / TauCeti.qPochhammerInf (s ^ (n + 1)) s) *
    (TauCeti.qPochhammerInf (s ^ (n + 1) * w) s / TauCeti.qPochhammerInf (u * w) s)

/-- Definitional expansion of `ramanujanKRatio`. -/
theorem ramanujanKRatio_def (n : ℕ) (w s : ℂ) :
    ramanujanKRatio n w s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      (TauCeti.qPochhammerInf u s / TauCeti.qPochhammerInf (s ^ (n + 1)) s) *
        (TauCeti.qPochhammerInf (s ^ (n + 1) * w) s / TauCeti.qPochhammerInf (u * w) s) := by
  rfl

/-- Rational cofactor in `ramanujanG` after cancelling `(1 - s^n)^2` and `s^k`. -/
noncomputable def ramanujanRCofactor (n : ℕ) (w s : ℂ) : ℂ :=
  let u : ℂ := s ^ (1 / 2 : ℂ)
  ((s ^ (2 * n) - u * w) / (1 + s ^ n) ^ 2) *
    ((u * s ^ (2 * n) * w - 2 * u * s ^ n - s ^ (2 * n + 1) + u * s ^ (3 * n) +
        s ^ (4 * n + 1) + u * s ^ (5 * n + 1) - 1) /
      (2 * s ^ (n + 1) + u * s ^ (2 * n + 1) + u))

/-- Definitional expansion of `ramanujanRCofactor`. -/
theorem ramanujanRCofactor_def (n : ℕ) (w s : ℂ) :
    ramanujanRCofactor n w s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      ((s ^ (2 * n) - u * w) / (1 + s ^ n) ^ 2) *
        ((u * s ^ (2 * n) * w - 2 * u * s ^ n - s ^ (2 * n + 1) + u * s ^ (3 * n) +
            s ^ (4 * n + 1) + u * s ^ (5 * n + 1) - 1) /
          (2 * s ^ (n + 1) + u * s ^ (2 * n + 1) + u)) := by
  rfl

/-- Explicit $F$-entry `F(n, k; s)` of Campbell's $q$-WZ pair (Section 3, lines 728--735, in
variable `s` corresponding to $q \mapsto q^2$). -/
noncomputable def ramanujanF (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 =>
    let u : ℂ := s ^ (1 / 2 : ℂ)
    let w : ℂ := s ^ k
    ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 * w *
      (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
      ramanujanKRatio (m + 1) w s

/-- Explicit $G$-entry `G(n, k; s)` of Campbell's $q$-WZ pair (Section 3, lines 739--744, with
$(1 - s^n)^2$ cancelled so `ramanujanG 0 k s` is well-defined at $n = 0$). -/
noncomputable def ramanujanG (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  let u : ℂ := s ^ (1 / 2 : ℂ)
  let w : ℂ := s ^ k
  match n with
  | 0 =>
    ramanujanBaseCoeff 0 s * ((1 - u) / 4) *
      ((u * w - 2 * u - s + u + s + u * s - 1) / (2 * s + u * s + u)) *
      ramanujanKRatio 0 w s
  | m + 1 =>
    ramanujanBaseCoeff (m + 1) s *
      (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
      ramanujanKRatio (m + 1) w s * ramanujanRCofactor (m + 1) w s

/-- Companion diagonal function `H(n, k; s) = F(n + 1, n + k; s) + G(n, n + k; s)` (Section 3,
`\eqref{Hwithqdefinition}`, lines 882--884). -/
noncomputable def ramanujanH (n : ℕ) (k : ℂ) (s : ℂ) : ℂ :=
  ramanujanF (n + 1) ((n : ℂ) + k) s + ramanujanG n ((n : ℂ) + k) s

/-- At $n = 0$, `ramanujanF 0 k s` vanishes identically. -/
@[simp]
theorem ramanujanF_zero (k s : ℂ) : ramanujanF 0 k s = 0 := by rfl

/-- Definitional expansion of `ramanujanF` at positive indices. -/
theorem ramanujanF_succ (m : ℕ) (k s : ℂ) :
    ramanujanF (m + 1) k s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      let w : ℂ := s ^ k
      ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 * w *
        (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
          TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
        ramanujanKRatio (m + 1) w s := by
  rfl

/-- Definitional expansion of `ramanujanG` at `n = 0`. -/
theorem ramanujanG_zero (k s : ℂ) :
    ramanujanG 0 k s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      let w : ℂ := s ^ k
      ramanujanBaseCoeff 0 s * ((1 - u) / 4) *
        ((u * w - 2 * u - s + u + s + u * s - 1) / (2 * s + u * s + u)) *
        ramanujanKRatio 0 w s := by
  rfl

/-- Definitional expansion of `ramanujanG` at positive indices. -/
theorem ramanujanG_succ (m : ℕ) (k s : ℂ) :
    ramanujanG (m + 1) k s =
      let u : ℂ := s ^ (1 / 2 : ℂ)
      let w : ℂ := s ^ k
      ramanujanBaseCoeff (m + 1) s *
        (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
          TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
        ramanujanKRatio (m + 1) w s * ramanujanRCofactor (m + 1) w s := by
  rfl

/-- Definitional expansion of `ramanujanH`. -/
theorem ramanujanH_def (n : ℕ) (k s : ℂ) :
    ramanujanH n k s = ramanujanF (n + 1) ((n : ℂ) + k) s + ramanujanG n ((n : ℂ) + k) s := by
  rfl

private lemma u_sq_of_ne_zero {s : ℂ} (_hs0 : s ≠ 0) : (s ^ (1 / 2 : ℂ)) ^ 2 = s := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma u_ne_zero_of_ne_zero {s : ℂ} (hs0 : s ≠ 0) : s ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have h2 := u_sq_of_ne_zero hs0
  rw [h] at h2
  norm_num at h2
  exact hs0 h2.symm

private lemma norm_u_lt_one {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    ‖s ^ (1 / 2 : ℂ)‖ < 1 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have h2 : ‖s ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by
    rw [← norm_pow, u_sq_of_ne_zero hs_ne]; exact hs1
  nlinarith [norm_nonneg (s ^ (1 / 2 : ℂ))]

private lemma qPochhammer_half_int_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1)
    (a : ℤ) (m : ℕ) :
    TauCeti.qPochhammer ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1)) s m ≠ 0 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hu_ne : s ^ (1 / 2 : ℂ) ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  have hsq : ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1) * s ^ j) ^ 2 = s ^ (2 * (a + (j : ℤ)) + 1) := by
    have hsj : s ^ j = (s ^ (1 / 2 : ℂ)) ^ (2 * (j : ℤ)) := by
      calc s ^ j = ((s ^ (1 / 2 : ℂ)) ^ 2) ^ j := by rw [u_sq_of_ne_zero hs_ne]
        _ = (s ^ (1 / 2 : ℂ)) ^ (2 * j) := by rw [← pow_mul]
        _ = (s ^ (1 / 2 : ℂ)) ^ ((2 * j : ℕ) : ℤ) := (zpow_natCast _ _).symm
    have hs2 : s = (s ^ (1 / 2 : ℂ)) ^ (2 : ℤ) := (u_sq_of_ne_zero hs_ne).symm
    calc ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1) * s ^ j) ^ 2
        = ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1) * (s ^ (1 / 2 : ℂ)) ^ (2 * (j : ℤ))) ^ 2 := by rw [hsj]
      _ = ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1 + 2 * (j : ℤ))) ^ 2 := by rw [← zpow_add₀ hu_ne]
      _ = (s ^ (1 / 2 : ℂ)) ^ ((2 * a + 1 + 2 * (j : ℤ)) * (2 : ℤ)) := by
            rw [← zpow_natCast _ 2, ← zpow_mul]; rfl
      _ = ((s ^ (1 / 2 : ℂ)) ^ (2 : ℤ)) ^ (2 * (a + (j : ℤ)) + 1) := by
            rw [← zpow_mul]; congr 1; ring
      _ = s ^ (2 * (a + (j : ℤ)) + 1) := by rw [← hs2]
  have h1 : ((s ^ (1 / 2 : ℂ)) ^ (2 * a + 1) * s ^ j) ^ 2 = 1 := by rw [hj, one_pow]
  rw [hsq] at h1
  have habs := congrArg norm h1
  rw [norm_zpow, norm_one] at habs
  have hexp_ne : (2 * (a + (j : ℤ)) + 1) ≠ 0 := by omega
  rcases lt_trichotomy (2 * (a + (j : ℤ)) + 1) 0 with hlt | heq | hgt
  · have hpos : (0 : ℤ) < -(2 * (a + (j : ℤ)) + 1) := by omega
    have hgt1 : 1 < ‖s‖ ^ (2 * (a + (j : ℤ)) + 1) := by
      have hneg : ‖s‖ ^ (2 * (a + (j : ℤ)) + 1) = (‖s‖ ^ (-(2 * (a + (j : ℤ)) + 1)))⁻¹ := by
        rw [← zpow_neg]; congr 1; ring
      rw [hneg]
      have hlt1 : ‖s‖ ^ (-(2 * (a + (j : ℤ)) + 1)) < 1 := by
        lift -(2 * (a + (j : ℤ)) + 1) to ℕ using hpos.le with k hk
        rw [zpow_natCast]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      exact one_lt_inv₀ (zpow_pos hs0 _) |>.mpr hlt1
    linarith
  · exact hexp_ne heq
  · lift (2 * (a + (j : ℤ)) + 1) to ℕ using hgt.le with k hk
    rw [zpow_natCast] at habs
    have hlt1 : ‖s‖ ^ k < 1 := pow_lt_one₀ hs0.le hs1 (by omega)
    linarith

/-- At $k = 1/2$, `ramanujanG (n + 1) (1 / 2) s` vanishes for every $n \in \mathbb{N}$ and
$s \ne 0$. -/
theorem ramanujanG_succ_one_half {s : ℂ} (hs0 : s ≠ 0) (n : ℕ) :
    ramanujanG (n + 1) (1 / 2) s = 0 := by
  simp only [ramanujanG]
  set u : ℂ := s ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs0
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs0
  have harg : u ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * u = s ^ (-((2 * n : ℕ) : ℤ)) := by
    have h1 : u ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * u = u ^ (-(4 * (n : ℤ))) := by
      rw [← zpow_add_one₀ hu_ne]
      congr 1; push_cast; ring
    rw [h1, ← hu2, ← zpow_natCast u 2, ← zpow_mul]
    congr 1; push_cast; ring
  rw [harg, QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hs0 (by omega : 2 * n < 2 * n + 1),
    zero_div, mul_zero, zero_mul, zero_mul]

private lemma ramanujanKRatio_eq_shift_n {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) (w : ℂ) :
    ramanujanKRatio n w s =
      ((1 - s ^ (n + 1) * w) / (1 - s ^ (n + 1))) * ramanujanKRatio (n + 1) w s := by
  have hsn : ‖s ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (Nat.succ_ne_zero n)
  have h1s : 1 - s ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hsn; exact lt_irrefl 1 hsn
  have hshift_den : TauCeti.qPochhammerInf (s ^ (n + 1)) s =
      (1 - s ^ (n + 1)) * TauCeti.qPochhammerInf (s ^ (n + 1 + 1)) s := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hs1 (s ^ (n + 1)), ← pow_succ]
  have hshift_num : TauCeti.qPochhammerInf (s ^ (n + 1) * w) s =
      (1 - s ^ (n + 1) * w) * TauCeti.qPochhammerInf (s ^ (n + 1 + 1) * w) s := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hs1 (s ^ (n + 1) * w)]
    congr 2; rw [pow_succ]; ring
  simp only [ramanujanKRatio, hshift_den, hshift_num]
  field_simp [h1s]

private lemma ramanujanKRatio_succ_w_eq_shift_n {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ)
    {w : ℂ} (h1uw : 1 - s ^ (1 / 2 : ℂ) * w ≠ 0) :
    ramanujanKRatio n (s * w) s =
      ((1 - s ^ (1 / 2 : ℂ) * w) / (1 - s ^ (n + 1))) * ramanujanKRatio (n + 1) w s := by
  have hsn : ‖s ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (Nat.succ_ne_zero n)
  have h1s : 1 - s ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hsn; exact lt_irrefl 1 hsn
  have hshift_den1 : TauCeti.qPochhammerInf (s ^ (n + 1)) s =
      (1 - s ^ (n + 1)) * TauCeti.qPochhammerInf (s ^ (n + 1 + 1)) s := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hs1 (s ^ (n + 1)), ← pow_succ]
  have hshift_den2 : TauCeti.qPochhammerInf (s ^ (1 / 2 : ℂ) * w) s =
      (1 - s ^ (1 / 2 : ℂ) * w) * TauCeti.qPochhammerInf (s ^ (1 / 2 : ℂ) * (s * w)) s := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hs1 (s ^ (1 / 2 : ℂ) * w)]
    congr 2; ring
  have harg : s ^ (n + 1) * (s * w) = s ^ (n + 1 + 1) * w := by rw [pow_succ]; ring
  simp only [ramanujanKRatio, hshift_den1, hshift_den2, harg]
  field_simp [h1s, h1uw]

private lemma wz_rational_zero (Y w : ℂ) (hY : Y ≠ 0) (h1Y : 1 - Y ≠ 0)
    (h1Y2 : 1 - Y ^ 2 ≠ 0)
    (_hden1 : 2 * Y ^ 2 + Y ^ 3 + Y ≠ 0) :
    4 * (-1 : ℂ) * Y ^ 1 * ((1 + Y) ^ 3 / (1 - Y) ^ 2) * (1 - Y ^ 2) ^ 2 * w *
      ((1 - Y⁻¹) * (1 - Y) * (1 - Y) /
        ((1 - (-1)) ^ 2 * (1 - (-Y)) ^ 2 * (1 - Y ^ 2) ^ 3)) *
      ((1 - Y⁻¹ * w) / (1 - Y⁻¹)) - 0 =
    4 * 1 * Y ^ (-2 : ℤ) * ((1 + Y) ^ 3 / (1 - Y) ^ 2) * ((1 - Y) / 4) *
      ((Y * (Y ^ 2 * w) - 2 * Y - Y ^ 2 + Y + Y ^ 2 + Y ^ 3 - 1) / (2 * Y ^ 2 + Y ^ 3 + Y)) *
      ((1 - Y * w) / (1 - Y ^ 2)) -
    4 * 1 * Y ^ (-2 : ℤ) * ((1 + Y) ^ 3 / (1 - Y) ^ 2) * ((1 - Y) / 4) *
      ((Y * w - 2 * Y - Y ^ 2 + Y + Y ^ 2 + Y ^ 3 - 1) / (2 * Y ^ 2 + Y ^ 3 + Y)) *
      ((1 - Y ^ 2 * w) / (1 - Y ^ 2)) := by
  have h1pY : 1 + Y ≠ 0 := fun h ↦ by
    have hsq : 1 - Y ^ 2 = (1 - Y) * (1 + Y) := by ring
    rw [h, mul_zero] at hsq; exact h1Y2 hsq
  have hinv1 : 1 - Y⁻¹ = -(1 - Y) / Y := by field_simp [hY]; ring
  have hinvw : 1 - Y⁻¹ * w = (Y - w) / Y := by field_simp [hY]
  have h2 : (1 - (-1 : ℂ)) ^ 2 = 4 := by norm_num
  have h1negY : 1 - (-Y) = 1 + Y := by ring
  have hden1' : Y * (1 + Y) ^ 2 = 2 * Y ^ 2 + Y ^ 3 + Y := by ring
  rw [← hden1']
  rw [hinv1, hinvw, h2, h1negY]
  field_simp [hY, h1Y, h1pY, h1Y2]
  ring

private lemma wz_rational_succ (X Y w : ℂ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (h1X2 : 1 - X ^ 2 ≠ 0) (h1pX2 : 1 + X ^ 2 ≠ 0)
    (h1YX2 : 1 - Y * X ^ 2 ≠ 0) (h1pYX2 : 1 + Y * X ^ 2 ≠ 0)
    (h1Y2X2 : 1 - Y ^ 2 * X ^ 2 ≠ 0)
    (h1YmX4 : 1 - Y⁻¹ * X ^ (-4 : ℤ) ≠ 0) (h1YXm4 : 1 - Y * X ^ (-4 : ℤ) ≠ 0)
    (h1Y3Xm4w : 1 - Y ^ 3 * X ^ (-4 : ℤ) * w ≠ 0)
    (_hden : 2 * Y ^ 2 * X ^ 2 + Y ^ 3 * X ^ 4 + Y ≠ 0) :
    (-Y ^ 3 * X ^ 6 * (1 - Y⁻¹ * X ^ 4) * (1 - Y * X ^ 4) * (1 - Y * X ^ 2) /
      ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + Y * X ^ 2) ^ 2 * (1 - Y ^ 2 * X ^ 2))) *
    (((1 - Y⁻¹ * X ^ (-4 : ℤ) * w) * (1 - Y * X ^ (-4 : ℤ) * w)) /
      ((1 - Y⁻¹ * X ^ (-4 : ℤ)) * (1 - Y * X ^ (-4 : ℤ)))) * w -
    w * ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2)) =
    ((1 - Y * w) ^ 2 / ((1 - Y ^ 3 * X ^ (-4 : ℤ) * w) * (1 - Y ^ 2 * X ^ 2))) *
      (((X ^ 4 - Y * (Y ^ 2 * w)) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
        ((Y * X ^ 4 * (Y ^ 2 * w) - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
            Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) /
          (2 * Y ^ 2 * X ^ 2 + Y ^ 3 * X ^ 4 + Y))) -
    ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2)) *
      (((X ^ 4 - Y * w) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
        ((Y * X ^ 4 * w - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
            Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) /
          (2 * Y ^ 2 * X ^ 2 + Y ^ 3 * X ^ 4 + Y))) := by
  have hx4 : X ^ (-4 : ℤ) = (X ^ 4)⁻¹ := by norm_num [zpow_neg]
  rw [hx4] at h1YmX4 h1YXm4 h1Y3Xm4w ⊢
  have hX4 : X ^ 4 ≠ 0 := pow_ne_zero 4 hX
  have hnum1 : Y * X ^ 4 - 1 ≠ 0 := fun h ↦ h1YmX4 (by
    have hYX : Y * X ^ 4 = 1 := sub_eq_zero.mp h
    rw [sub_eq_zero]
    calc (1 : ℂ) = (Y * X ^ 4)⁻¹ := by rw [hYX, inv_one]
      _ = Y⁻¹ * (X ^ 4)⁻¹ := by field_simp [hY, hX4])
  have hnum2 : X ^ 4 - Y ≠ 0 := fun h ↦ h1YXm4 (by
    have hYX : X ^ 4 = Y := sub_eq_zero.mp h
    rw [sub_eq_zero, ← hYX, mul_inv_cancel₀ hX4])
  have hnum3 : X ^ 4 - Y ^ 3 * w ≠ 0 := fun h ↦ h1Y3Xm4w (by
    have hYX : X ^ 4 = Y ^ 3 * w := sub_eq_zero.mp h
    rw [sub_eq_zero]
    calc (1 : ℂ) = X ^ 4 * (X ^ 4)⁻¹ := (mul_inv_cancel₀ hX4).symm
      _ = Y ^ 3 * (X ^ 4)⁻¹ * w := by rw [hYX]; ring)
  have hfac1 : 1 - Y⁻¹ * (X ^ 4)⁻¹ = (Y * X ^ 4 - 1) / (Y * X ^ 4) := by
    field_simp [hY, hX4]
  have hfac2 : 1 - Y * (X ^ 4)⁻¹ = (X ^ 4 - Y) / X ^ 4 := by
    field_simp [hX4]
  have hfac3 : 1 - Y ^ 3 * (X ^ 4)⁻¹ * w = (X ^ 4 - Y ^ 3 * w) / X ^ 4 := by
    field_simp [hX4]
  have hfac4 : (1 - Y⁻¹ * (X ^ 4)⁻¹ * w) * (1 - Y * (X ^ 4)⁻¹ * w) =
      (Y * X ^ 4 - w) * (X ^ 4 - Y * w) / (Y * X ^ 8) := by
    field_simp [hY, hX4]
  have hden_fac : 2 * Y ^ 2 * X ^ 2 + Y ^ 3 * X ^ 4 + Y = Y * (1 + Y * X ^ 2) ^ 2 := by ring
  rw [hfac1, hfac2, hfac3, hfac4, hden_fac]
  set D : ℂ := Y * (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + Y * X ^ 2) ^ 2 *
    (1 - Y ^ 2 * X ^ 2) * (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w)
  have ht1 :
      (-Y ^ 3 * X ^ 6 * (1 - Y⁻¹ * X ^ 4) * (1 - Y * X ^ 4) * (1 - Y * X ^ 2) /
        ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + Y * X ^ 2) ^ 2 * (1 - Y ^ 2 * X ^ 2))) *
      (((Y * X ^ 4 - w) * (X ^ 4 - Y * w) / (Y * X ^ 8)) /
        (((Y * X ^ 4 - 1) / (Y * X ^ 4)) * ((X ^ 4 - Y) / X ^ 4))) * w =
      (-Y ^ 3 * X ^ 6 * (1 - Y⁻¹ * X ^ 4) * (1 - Y * X ^ 4) * (1 - Y * X ^ 2) *
        (Y * X ^ 4 - w) * (X ^ 4 - Y * w) * w * Y * (X ^ 4 - Y ^ 3 * w)) / D := by
    dsimp only [D]; field_simp [hY, hX, hX4, h1X2, h1pX2, h1pYX2, h1Y2X2, hnum1, hnum2, hnum3]
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hY (pow_ne_zero 2 h1X2)) (pow_ne_zero 2 h1pX2)) (pow_ne_zero 2 h1pYX2))
      h1Y2X2) hnum1) hnum2) hnum3
  have ht2 :
      w * ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2)) =
      (w * (1 - Y ^ 2 * X ^ 2 * w) * Y * (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 *
        (1 + Y * X ^ 2) ^ 2 * (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w)) / D := by
    rw [eq_div_iff hD_ne]; dsimp only [D]
    calc w * ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2)) *
          (Y * (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + Y * X ^ 2) ^ 2 *
            (1 - Y ^ 2 * X ^ 2) * (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w))
        = ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2) * (1 - Y ^ 2 * X ^ 2)) *
            (w * Y * (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + Y * X ^ 2) ^ 2 *
              (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w)) := by ring
      _ = w * (1 - Y ^ 2 * X ^ 2 * w) * Y * (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 *
            (1 + Y * X ^ 2) ^ 2 * (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w) := by
          rw [div_mul_cancel₀ _ h1Y2X2]; ring
  have ht3 :
      ((1 - Y * w) ^ 2 / (((X ^ 4 - Y ^ 3 * w) / X ^ 4) * (1 - Y ^ 2 * X ^ 2))) *
      (((X ^ 4 - Y * (Y ^ 2 * w)) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
        ((Y * X ^ 4 * (Y ^ 2 * w) - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
            Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) /
          (Y * (1 + Y * X ^ 2) ^ 2))) =
      ((1 - Y * w) ^ 2 * X ^ 4 * (X ^ 4 - Y * (Y ^ 2 * w)) *
        (Y * X ^ 4 * (Y ^ 2 * w) - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
          Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) * (Y * X ^ 4 - 1) * (X ^ 4 - Y)) / D := by
    dsimp only [D]; field_simp [hY, hX4, h1X2, h1pX2, h1pYX2, h1Y2X2, hnum1, hnum2, hnum3]
  have ht4 :
      ((1 - Y ^ 2 * X ^ 2 * w) / (1 - Y ^ 2 * X ^ 2)) *
      (((X ^ 4 - Y * w) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
        ((Y * X ^ 4 * w - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
            Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) /
          (Y * (1 + Y * X ^ 2) ^ 2))) =
      ((1 - Y ^ 2 * X ^ 2 * w) * (X ^ 4 - Y * w) *
        (Y * X ^ 4 * w - 2 * Y * X ^ 2 - Y ^ 2 * X ^ 4 + Y * X ^ 6 +
          Y ^ 2 * X ^ 8 + Y ^ 3 * X ^ 10 - 1) *
        (Y * X ^ 4 - 1) * (X ^ 4 - Y) * (X ^ 4 - Y ^ 3 * w)) / D := by
    dsimp only [D]; field_simp [hY, h1X2, h1pX2, h1pYX2, h1Y2X2, hnum1, hnum2, hnum3]
  rw [ht1, ht2, ht3, ht4, ← sub_div, ← sub_div]
  congr 1
  have h1mY : 1 - Y⁻¹ * X ^ 4 = (Y - X ^ 4) / Y := by field_simp [hY]
  rw [h1mY]
  field_simp [hY]
  ring

private lemma qPochhammer_succ_ratio {s : ℂ} (hs0 : s ≠ 0) (m : ℕ) (w : ℂ) :
    let u : ℂ := s ^ (1 / 2 : ℂ)
    TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w) s (2 * (m + 1) + 1) =
      (1 - u⁻¹ * (u ^ (m + 1)) ^ (-4 : ℤ) * w) * (1 - u * (u ^ (m + 1)) ^ (-4 : ℤ) * w) *
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) := by
  intro u
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs0
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs0
  have hpow4 : (u ^ (m + 1)) ^ (-4 : ℤ) = u ^ (((m + 1 : ℕ) : ℤ) * (-4 : ℤ)) := by
    rw [← zpow_natCast u (m + 1), ← zpow_mul]
  have hlen : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
  rw [hlen, TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left]
  have ha0 : u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w =
      u⁻¹ * (u ^ (m + 1)) ^ (-4 : ℤ) * w := by
    rw [hpow4, ← zpow_neg_one, ← zpow_add₀ hu_ne]
    congr 2; push_cast; ring
  have ha1 : u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w * s =
      u * (u ^ (m + 1)) ^ (-4 : ℤ) * w := by
    rw [hpow4, ← hu2, ← zpow_natCast u 2, mul_right_comm _ w _, ← zpow_add₀ hu_ne,
      ← zpow_one_add₀ hu_ne]
    congr 2; push_cast; ring
  have ha2 : u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w * s * s =
      u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w := by
    rw [← hu2, ← zpow_natCast u 2, mul_right_comm _ w _, ← zpow_add₀ hu_ne,
      mul_right_comm _ w _, ← zpow_add₀ hu_ne]
    congr 2
  rw [ha2, ha1, ha0]
  ring

private lemma qPochhammer_shift_w_ratio {s : ℂ} (hs0 : s ≠ 0) (m : ℕ) (w : ℂ) :
    let u : ℂ := s ^ (1 / 2 : ℂ)
    (1 - u ^ 3 * (u ^ (m + 1)) ^ (-4 : ℤ) * w) *
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w)) s (2 * m + 1) =
      (1 - u * w) *
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) := by
  intro u
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs0
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs0
  have hpow4 : (u ^ (m + 1)) ^ (-4 : ℤ) = u ^ (((m + 1 : ℕ) : ℤ) * (-4 : ℤ)) := by
    rw [← zpow_natCast u (m + 1), ← zpow_mul]
  have hshift : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w) =
      u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * s := by ring
  have hlast : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * s ^ (2 * m + 1) = u * w := by
    rw [← hu2, ← pow_mul, ← zpow_natCast u, mul_right_comm _ w _, ← zpow_add₀ hu_ne]
    conv_rhs => rw [← zpow_one u]
    congr 2; push_cast; ring
  have hfirst : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w =
      u ^ 3 * (u ^ (m + 1)) ^ (-4 : ℤ) * w := by
    rw [hpow4, ← zpow_natCast u 3, ← zpow_add₀ hu_ne]
    congr 2; push_cast; ring
  have hpoch :
      (1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) *
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * s) s (2 * m + 1) =
      TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) *
        (1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * s ^ (2 * m + 1)) := by
    rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
  rw [hshift, ← hlast, ← hfirst, hpoch, mul_comm]

private lemma ramanujanBaseCoeff_ratio_alg {x y : ℂ} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (h1X2 : 1 - x ^ 2 ≠ 0) (h1pX2 : 1 + x ^ 2 ≠ 0)
    (h1pYX2 : 1 + y * x ^ 2 ≠ 0) (h1Y2X2 : 1 - y ^ 2 * x ^ 2 ≠ 0) :
    (1 - y⁻¹ * x ^ 4) * (1 - y * x ^ 4) * (1 - y * x ^ 2) /
        ((1 + x ^ 2) ^ 2 * (1 + y * x ^ 2) ^ 2 * (1 - y ^ 2 * x ^ 2) ^ 3) *
      (1 - y ^ 2 * x ^ 2) ^ 2 =
    (y ^ 3 * x ^ 6 * (1 - y⁻¹ * x ^ 4) * (1 - y * x ^ 4) * (1 - y * x ^ 2) /
        ((1 - x ^ 2) ^ 2 * (1 + x ^ 2) ^ 2 * (1 + y * x ^ 2) ^ 2 * (1 - y ^ 2 * x ^ 2))) *
      ((1 - x ^ 2) ^ 2 / (y ^ 3 * x ^ 6)) := by
  field_simp [hx_ne, hy_ne, h1X2, h1pX2, h1pYX2, h1Y2X2]

private lemma ramanujanBaseCoeff_ratio {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m : ℕ) :
    let u : ℂ := s ^ (1 / 2 : ℂ)
    let X : ℂ := u ^ (m + 1)
    ramanujanBaseCoeff (m + 1 + 1) s * (1 - s ^ (m + 1 + 1)) ^ 2 =
      (-u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
        ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2))) *
        (ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2) := by
  intro u X
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hX_ne : X ≠ 0 := pow_ne_zero _ hu_ne
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
  have hX2 : X ^ 2 = s ^ (m + 1) := by dsimp only [X]; rw [← pow_mul, mul_comm, pow_mul, hu2]
  have hX4 : X ^ 4 = (s ^ 2) ^ (m + 1) := by
    have : X ^ 4 = (X ^ 2) ^ 2 := by ring
    rw [this, hX2, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
  have h1X2 : 1 - X ^ 2 ≠ 0 := by
    rw [hX2]; exact sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖s ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1pX2 : 1 + X ^ 2 ≠ 0 := by
    rw [hX2]; intro h
    have heq : s ^ (m + 1) = -1 := by linear_combination h
    have hlt : ‖s ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1pYX2 : 1 + u * X ^ 2 ≠ 0 := by
    intro h
    have heq : u * X ^ 2 = -1 := by linear_combination h
    have hlt : ‖u * X ^ 2‖ < 1 := by
      rw [norm_mul, hX2, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ hs0.le hs1.le)).trans_lt
        (norm_u_lt_one hs0 hs1)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1Y2X2 : 1 - u ^ 2 * X ^ 2 ≠ 0 := by
    rw [hu2, hX2, ← pow_succ']
    exact sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖s ^ (m + 1 + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hu_fold : s ^ (1 / 2 : ℂ) = u := rfl
  simp only [ramanujanBaseCoeff, hu_fold, pow_succ (-1 : ℂ) (m + 1)]
  rw [TauCeti.qPochhammer_succ u⁻¹ (s ^ 2) (m + 1),
    TauCeti.qPochhammer_succ u (s ^ 2) (m + 1),
    TauCeti.qPochhammer_succ u s (m + 1),
    TauCeti.qPochhammer_succ (-1) s (m + 1),
    TauCeti.qPochhammer_succ (-u) s (m + 1),
    TauCeti.qPochhammer_succ s s (m + 1)]
  have hexp : u ^ (3 * ((m + 1 + 1 : ℕ) : ℤ) ^ 2 - 2) =
      u ^ (3 * ((m + 1 : ℕ) : ℤ) ^ 2 - 2) * (u ^ 3 * X ^ 6) := by
    dsimp only [X]
    rw [← zpow_natCast u 3, ← zpow_natCast (u ^ (m + 1)) 6, ← zpow_natCast u (m + 1),
      ← zpow_mul, ← zpow_add₀ hu_ne, ← zpow_add₀ hu_ne]
    congr 1; push_cast; ring
  have h1s_next : 1 - s ^ (m + 1 + 1) = 1 - u ^ 2 * X ^ 2 := by rw [hu2, hX2, pow_succ']
  have h1s_curr : 1 - s ^ (m + 1) = 1 - X ^ 2 := by rw [hX2]
  have hf1 : 1 - u⁻¹ * (s ^ 2) ^ (m + 1) = 1 - u⁻¹ * X ^ 4 := by rw [hX4]
  have hf2 : 1 - u * (s ^ 2) ^ (m + 1) = 1 - u * X ^ 4 := by rw [hX4]
  have hf3 : 1 - u * s ^ (m + 1) = 1 - u * X ^ 2 := by rw [hX2]
  have hf4 : 1 - (-1 : ℂ) * s ^ (m + 1) = 1 + X ^ 2 := by rw [hX2]; ring
  have hf5 : 1 - (-u) * s ^ (m + 1) = 1 + u * X ^ 2 := by rw [hX2]; ring
  have hf6 : 1 - s * s ^ (m + 1) = 1 - u ^ 2 * X ^ 2 := by rw [← hX2, ← hu2]
  rw [hexp, h1s_next, h1s_curr, hf1, hf2, hf3, hf4, hf5, hf6]
  have halg := ramanujanBaseCoeff_ratio_alg hX_ne hu_ne h1X2 h1pX2 h1pYX2 h1Y2X2
  set A : ℂ :=
    4 * (-1 : ℂ) ^ (m + 1) * u ^ (3 * ((m + 1 : ℕ) : ℤ) ^ 2 - 2) * ((1 + u) ^ 3 / (1 - u) ^ 2)
  set P : ℂ :=
    TauCeti.qPochhammer u⁻¹ (s ^ 2) (m + 1) * TauCeti.qPochhammer u (s ^ 2) (m + 1) *
      TauCeti.qPochhammer u s (m + 1)
  set Q : ℂ :=
    TauCeti.qPochhammer (-1) s (m + 1) ^ 2 * TauCeti.qPochhammer (-u) s (m + 1) ^ 2 *
      TauCeti.qPochhammer s s (m + 1) ^ 3
  have hL :
      4 * ((-1 : ℂ) ^ (m + 1) * (-1)) *
          (u ^ (3 * ((m + 1 : ℕ) : ℤ) ^ 2 - 2) * (u ^ 3 * X ^ 6)) *
          ((1 + u) ^ 3 / (1 - u) ^ 2) *
          (TauCeti.qPochhammer u⁻¹ (s ^ 2) (m + 1) * (1 - u⁻¹ * X ^ 4) *
              (TauCeti.qPochhammer u (s ^ 2) (m + 1) * (1 - u * X ^ 4)) *
              (TauCeti.qPochhammer u s (m + 1) * (1 - u * X ^ 2)) /
            ((TauCeti.qPochhammer (-1) s (m + 1) * (1 + X ^ 2)) ^ 2 *
              (TauCeti.qPochhammer (-u) s (m + 1) * (1 + u * X ^ 2)) ^ 2 *
              (TauCeti.qPochhammer s s (m + 1) * (1 - u ^ 2 * X ^ 2)) ^ 3)) *
          (1 - u ^ 2 * X ^ 2) ^ 2 =
        (-A * (P / Q) * (u ^ 3 * X ^ 6)) *
          ((1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
              ((1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2) ^ 3) *
            (1 - u ^ 2 * X ^ 2) ^ 2) := by
    have hnum :
        TauCeti.qPochhammer u⁻¹ (s ^ 2) (m + 1) * (1 - u⁻¹ * X ^ 4) *
          (TauCeti.qPochhammer u (s ^ 2) (m + 1) * (1 - u * X ^ 4)) *
          (TauCeti.qPochhammer u s (m + 1) * (1 - u * X ^ 2)) =
        P * ((1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2)) := by
      dsimp only [P]; ring
    have hden :
        (TauCeti.qPochhammer (-1) s (m + 1) * (1 + X ^ 2)) ^ 2 *
          (TauCeti.qPochhammer (-u) s (m + 1) * (1 + u * X ^ 2)) ^ 2 *
          (TauCeti.qPochhammer s s (m + 1) * (1 - u ^ 2 * X ^ 2)) ^ 3 =
        Q * ((1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2) ^ 3) := by
      dsimp only [Q]; ring
    rw [hnum, hden, ← div_mul_div_comm]
    dsimp only [A]
    ring
  have hR :
      (-u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
          ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2))) *
        (A * (P / Q) * (1 - X ^ 2) ^ 2) =
      (-A * (P / Q) * (u ^ 3 * X ^ 6)) *
        ((u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
            ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2))) *
          ((1 - X ^ 2) ^ 2 / (u ^ 3 * X ^ 6))) := by
    field_simp [hu_ne, hX_ne]
  rw [hL, hR, halg]

private lemma ramanujanDen_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) :
    2 * s ^ (n + 1) + s ^ (1 / 2 : ℂ) * s ^ (2 * n + 1) + s ^ (1 / 2 : ℂ) ≠ 0 := by
  set u : ℂ := s ^ (1 / 2 : ℂ)
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
  have hfac : 2 * s ^ (n + 1) + u * s ^ (2 * n + 1) + u = u * (1 + u * s ^ n) ^ 2 := by
    calc 2 * s ^ (n + 1) + u * s ^ (2 * n + 1) + u
        = 2 * (s * s ^ n) + u * (s * (s ^ n) ^ 2) + u := by
            rw [pow_succ', pow_succ', mul_comm 2 n, pow_mul]
      _ = u * (1 + u * s ^ n) ^ 2 := by rw [← hu2]; ring
  rw [hfac]
  refine mul_ne_zero hu_ne (pow_ne_zero 2 fun h ↦ ?_)
  have heq : u * s ^ n = -1 := by linear_combination h
  have hlt : ‖u * s ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ hs0.le hs1.le)).trans_lt
      (norm_u_lt_one hs0 hs1)
  rw [heq, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Exact WZ difference equation `F(n + 1, k; s) - F(n, k; s) = G(n, k + 1; s) - G(n, k; s)`
for all `n : ℕ`, `0 < ‖s‖ < 1`, and `k : ℂ` with `0 ≤ k.re` (and nonvanishing denominator
`(s^{1/2 + k}; s)_∞ ≠ 0`, which holds automatically for `s : ℝ` with `0 < s < 1` or `k : ℕ`). -/
theorem ramanujanF_wz_diff {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) {k : ℂ}
    (_hk : 0 ≤ k.re)
    (huk : TauCeti.qPochhammerInf (s ^ (1 / 2 : ℂ) * s ^ k) s ≠ 0) :
    ramanujanF (n + 1) k s - ramanujanF n k s =
      ramanujanG n (k + 1) s - ramanujanG n k s := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  set u : ℂ := s ^ (1 / 2 : ℂ)
  set w : ℂ := s ^ k
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
  have hw_ne : w ≠ 0 := by
    dsimp only [w]; rw [Complex.cpow_def_of_ne_zero hs_ne]; exact Complex.exp_ne_zero _
  have hwk1 : s ^ (k + 1) = s * w := by
    dsimp only [w]; rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_one, mul_comm]
  have h1uw : 1 - u * w ≠ 0 := by
    intro h
    have h0 : TauCeti.qPochhammerInf (u * w) s = 0 := by
      rw [TauCeti.qPochhammerInf_def, h, zero_mul]
    exact huk h0
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖u‖ < 1 := norm_u_lt_one hs0 hs1
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hs1; exact lt_irrefl 1 hs1
  have h1s2 : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := norm_sq_lt_one_of_norm_lt_one hs1; rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  cases n with
  | zero =>
    have hden1 : 2 * s + u * s + u ≠ 0 := by
      simpa [u, pow_one] using ramanujanDen_ne_zero hs0 hs1 0
    simp only [ramanujanF, ramanujanG, ramanujanBaseCoeff, Nat.zero_add,
      TauCeti.qPochhammer_zero, hwk1]
    have hu_def : s ^ (1 / 2 : ℂ) = u := rfl
    have hw_def : s ^ k = w := rfl
    rw [hu_def, hw_def, ramanujanKRatio_eq_shift_n hs0 hs1 0 w,
      ramanujanKRatio_succ_w_eq_shift_n hs0 hs1 0 h1uw]
    set K1 := ramanujanKRatio 1 w s
    have hrat := wz_rational_zero u w hu_ne h1u (by rw [hu2]; exact h1s)
      (by rw [← hu2] at hden1; convert hden1 using 1; ring)
    have hLHS : 4 * (-1 : ℂ) ^ 1 * u ^ (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) *
          ((1 + u) ^ 3 / (1 - u) ^ 2) *
          (TauCeti.qPochhammer u⁻¹ (s ^ 2) 1 *
            TauCeti.qPochhammer u (s ^ 2) 1 *
            TauCeti.qPochhammer u s 1 /
            (TauCeti.qPochhammer (-1) s 1 ^ 2 * TauCeti.qPochhammer (-u) s 1 ^ 2 *
              TauCeti.qPochhammer s s 1 ^ 3)) *
          (1 - s ^ 1) ^ 2 * w *
          (TauCeti.qPochhammer (u ^ (3 - 4 * ((1 : ℕ) : ℤ)) * w) s (2 * 0 + 1) /
            TauCeti.qPochhammer (u ^ (3 - 4 * ((1 : ℕ) : ℤ))) s (2 * 0 + 1)) * K1 - 0 =
        (4 * (-1 : ℂ) * u ^ 1 * ((1 + u) ^ 3 / (1 - u) ^ 2) * (1 - u ^ 2) ^ 2 * w *
          ((1 - u⁻¹) * (1 - u) * (1 - u) /
            ((1 - (-1)) ^ 2 * (1 - (-u)) ^ 2 * (1 - u ^ 2) ^ 3)) *
          ((1 - u⁻¹ * w) / (1 - u⁻¹)) - 0) * K1 := by
      simp only [mul_zero, zero_add, TauCeti.qPochhammer_one, pow_one, ← hu2]
      have hexp1 : u ^ (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) = u ^ (1 : ℤ) := by congr 1
      have hexp2 : u ^ (3 - 4 * ((1 : ℕ) : ℤ)) = u⁻¹ := by
        rw [← zpow_neg_one]; congr 1
      rw [hexp1, hexp2, zpow_one]; ring
    have hRHS : 4 * (-1 : ℂ) ^ 0 * u ^ (3 * ((0 : ℕ) : ℤ) ^ 2 - 2) *
          ((1 + u) ^ 3 / (1 - u) ^ 2) *
          (1 * 1 * 1 / (1 ^ 2 * 1 ^ 2 * 1 ^ 3)) * ((1 - u) / 4) *
          ((u * (s * w) - 2 * u - s + u + s + u * s - 1) /
            (2 * s + u * s + u)) *
          (((1 - u * w) / (1 - s ^ 1)) * K1) -
        4 * (-1 : ℂ) ^ 0 * u ^ (3 * ((0 : ℕ) : ℤ) ^ 2 - 2) *
          ((1 + u) ^ 3 / (1 - u) ^ 2) *
          (1 * 1 * 1 / (1 ^ 2 * 1 ^ 2 * 1 ^ 3)) * ((1 - u) / 4) *
          ((u * w - 2 * u - s + u + s + u * s - 1) /
            (2 * s + u * s + u)) *
          (((1 - s ^ 1 * w) / (1 - s ^ 1)) * K1) =
        (4 * 1 * u ^ (-2 : ℤ) * ((1 + u) ^ 3 / (1 - u) ^ 2) * ((1 - u) / 4) *
          ((u * (u ^ 2 * w) - 2 * u - u ^ 2 + u + u ^ 2 + u ^ 3 - 1) /
            (2 * u ^ 2 + u ^ 3 + u)) * ((1 - u * w) / (1 - u ^ 2)) -
        4 * 1 * u ^ (-2 : ℤ) * ((1 + u) ^ 3 / (1 - u) ^ 2) * ((1 - u) / 4) *
          ((u * w - 2 * u - u ^ 2 + u + u ^ 2 + u ^ 3 - 1) /
            (2 * u ^ 2 + u ^ 3 + u)) * ((1 - u ^ 2 * w) / (1 - u ^ 2))) * K1 := by
      have hexp0 : u ^ (3 * ((0 : ℕ) : ℤ) ^ 2 - 2) = u ^ (-2 : ℤ) := by congr 1
      rw [hexp0, pow_one, ← hu2]; ring
    rw [hLHS, hRHS, hrat]
  | succ m =>
    set X : ℂ := u ^ (m + 1)
    have hX_ne : X ≠ 0 := pow_ne_zero _ hu_ne
    have hX2 : X ^ 2 = s ^ (m + 1) := by dsimp only [X]; rw [← pow_mul, mul_comm, pow_mul, hu2]
    have h1X2 : 1 - X ^ 2 ≠ 0 := by
      rw [hX2]; exact sub_ne_zero.mpr fun h ↦ by
        have hlt : ‖s ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1pX2 : 1 + X ^ 2 ≠ 0 := by
      rw [hX2]; intro h
      have heq : s ^ (m + 1) = -1 := by linear_combination h
      have hlt : ‖s ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1YX2 : 1 - u * X ^ 2 ≠ 0 := by
      intro h
      have heq : u * X ^ 2 = 1 := sub_eq_zero.mp h |>.symm
      have hlt : ‖u * X ^ 2‖ < 1 := by
        rw [norm_mul, hX2, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ hs0.le hs1.le)).trans_lt
          (norm_u_lt_one hs0 hs1)
      rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1pYX2 : 1 + u * X ^ 2 ≠ 0 := by
      intro h
      have heq : u * X ^ 2 = -1 := by linear_combination h
      have hlt : ‖u * X ^ 2‖ < 1 := by
        rw [norm_mul, hX2, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ hs0.le hs1.le)).trans_lt
          (norm_u_lt_one hs0 hs1)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1Y2X2 : 1 - u ^ 2 * X ^ 2 ≠ 0 := by
      rw [hu2, hX2, ← pow_succ']
      exact sub_ne_zero.mpr fun h ↦ by
        have hlt : ‖s ^ (m + 1 + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1YmX4 : 1 - u⁻¹ * X ^ (-4 : ℤ) ≠ 0 := by
      have ha : u⁻¹ * X ^ (-4 : ℤ) = u ^ (2 * (-2 * ((m + 1 : ℕ) : ℤ) - 1) + 1) := by
        dsimp only [X]; rw [← zpow_neg_one, ← zpow_natCast u, ← zpow_mul, ← zpow_add₀ hu_ne]
        congr 1; push_cast; ring
      rw [ha]
      have hne0 := TauCeti.qPochhammer_ne_zero_iff.mp
        (qPochhammer_half_int_ne_zero hs0 hs1 (-2 * ((m + 1 : ℕ) : ℤ) - 1) 1) 0 zero_lt_one
      simp only [pow_zero, mul_one] at hne0
      exact sub_ne_zero.mpr hne0.symm
    have h1YXm4 : 1 - u * X ^ (-4 : ℤ) ≠ 0 := by
      have ha : u * X ^ (-4 : ℤ) = u ^ (2 * (-2 * ((m + 1 : ℕ) : ℤ)) + 1) := by
        dsimp only [X]; rw [← zpow_natCast u, ← zpow_mul, ← zpow_one_add₀ hu_ne]
        congr 1; push_cast; ring
      rw [ha]
      have hne0 := TauCeti.qPochhammer_ne_zero_iff.mp
        (qPochhammer_half_int_ne_zero hs0 hs1 (-2 * ((m + 1 : ℕ) : ℤ)) 1) 0 zero_lt_one
      simp only [pow_zero, mul_one] at hne0
      exact sub_ne_zero.mpr hne0.symm
    have hden : 2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u ≠ 0 := by
      have hd := ramanujanDen_ne_zero hs0 hs1 (m + 1)
      have hrew : 2 * s ^ (m + 1 + 1) + u * s ^ (2 * (m + 1) + 1) + u =
          2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u := by
        have hs2m : s ^ (2 * (m + 1)) = X ^ 4 := by
          rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, ← hX2]; ring
        rw [pow_succ' s (2 * (m + 1)), hs2m, pow_succ' s (m + 1), ← hX2, ← hu2]; ring
      rwa [← hrew]
    have hF_succ : ∀ (j : ℕ) (z : ℂ), ramanujanF (j + 1) z s =
        ramanujanBaseCoeff (j + 1) s * (1 - s ^ (j + 1)) ^ 2 * s ^ z *
          (TauCeti.qPochhammer (u ^ (3 - 4 * ((j + 1 : ℕ) : ℤ)) * s ^ z) s (2 * j + 1) /
            TauCeti.qPochhammer (u ^ (3 - 4 * ((j + 1 : ℕ) : ℤ))) s (2 * j + 1)) *
          ramanujanKRatio (j + 1) (s ^ z) s := fun _ _ ↦ rfl
    have hG_succ : ∀ (j : ℕ) (z : ℂ), ramanujanG (j + 1) z s =
        ramanujanBaseCoeff (j + 1) s *
          (TauCeti.qPochhammer (u ^ (3 - 4 * ((j + 1 : ℕ) : ℤ)) * s ^ z) s (2 * j + 1) /
            TauCeti.qPochhammer (u ^ (3 - 4 * ((j + 1 : ℕ) : ℤ))) s (2 * j + 1)) *
          ramanujanKRatio (j + 1) (s ^ z) s * ramanujanRCofactor (j + 1) (s ^ z) s := fun _ _ ↦ rfl
    by_cases h1Y3Xm4w : 1 - u ^ 3 * X ^ (-4 : ℤ) * w = 0
    · have hpw0 : TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) = 0 := by
        rw [TauCeti.qPochhammer_succ_left]
        have hf0 : 1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w = 0 := by
          have : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w = u ^ 3 * X ^ (-4 : ℤ) * w := by
            dsimp only [X]; rw [← zpow_natCast u 3, ← zpow_natCast u, ← zpow_mul, ← zpow_add₀ hu_ne]
            congr 2; push_cast; ring
          rw [this]; exact h1Y3Xm4w
        rw [hf0, zero_mul]
      have hpw_next :
          TauCeti.qPochhammer
            (u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w) s (2 * (m + 1) + 1) = 0 := by
        rw [qPochhammer_succ_ratio hs_ne m w, hpw0, mul_zero]
      have hR_sw0 : ramanujanRCofactor (m + 1) (s * w) s = 0 := by
        simp only [ramanujanRCofactor]
        have hu_fold : s ^ (1 / 2 : ℂ) = u := rfl
        have hs2m : s ^ (2 * (m + 1)) = X ^ 4 := by
          rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, ← hX2]; ring
        have hX4_eq : u ^ 3 * w = X ^ 4 := by
          have h1 : u ^ 3 * X ^ (-4 : ℤ) * w = 1 := (sub_eq_zero.mp h1Y3Xm4w).symm
          calc u ^ 3 * w = u ^ 3 * (X ^ (-4 : ℤ) * X ^ (4 : ℤ)) * w := by
                rw [← zpow_add₀ hX_ne]; simp
            _ = (u ^ 3 * X ^ (-4 : ℤ) * w) * X ^ (4 : ℤ) := by ring
            _ = X ^ 4 := by rw [h1, one_mul]; norm_cast
        have hnum0 : s ^ (2 * (m + 1)) - s ^ (1 / 2 : ℂ) * (s * w) = 0 := by
          rw [hu_fold, hs2m, ← hu2, show u * (u ^ 2 * w) = u ^ 3 * w by ring, hX4_eq, sub_self]
        rw [hnum0, zero_div, zero_mul]
      rw [hF_succ (m + 1) k, hF_succ m k, hG_succ m (k + 1), hG_succ m k, hwk1,
        hpw0, hpw_next, hR_sw0]
      ring
    · have hden_poch1 :
          TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1) ≠ 0 := by
        have ha : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) =
            u ^ (2 * (1 - 2 * ((m + 1 : ℕ) : ℤ)) + 1) := by congr 1; ring
        rw [ha]; exact qPochhammer_half_int_ne_zero hs0 hs1 (1 - 2 * ((m + 1 : ℕ) : ℤ)) (2 * m + 1)
      have hden_poch_ratio :
          TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ))) s (2 * (m + 1) + 1) =
            (1 - u⁻¹ * X ^ (-4 : ℤ)) * (1 - u * X ^ (-4 : ℤ)) *
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1) := by
        have hq := qPochhammer_succ_ratio hs_ne m 1
        simpa only [mul_one] using hq
      have hR_rew : ∀ z : ℂ, ramanujanRCofactor (m + 1) z s =
          ((X ^ 4 - u * z) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
            ((u * X ^ 4 * z - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 +
                u ^ 2 * X ^ 8 + u ^ 3 * X ^ 10 - 1) /
              (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u)) * (1 - X ^ 2) ^ 2 := by
        intro z
        simp only [ramanujanRCofactor]
        have hu_fold : s ^ (1 / 2 : ℂ) = u := rfl
        have he1 : s ^ (2 * (m + 1)) = X ^ 4 := by
          rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, ← hX2]; ring
        have he2 : s ^ (m + 1) = X ^ 2 := hX2.symm
        have he3 : s ^ (2 * (m + 1) + 1) = u ^ 2 * X ^ 4 := by
          rw [pow_succ', he1, ← hu2]
        have he4 : s ^ (3 * (m + 1)) = X ^ 6 := by
          rw [show 3 * (m + 1) = (m + 1) * 3 by ring, pow_mul, ← hX2]; ring
        have he5 : s ^ (4 * (m + 1) + 1) = u ^ 2 * X ^ 8 := by
          rw [pow_succ', show 4 * (m + 1) = (m + 1) * 4 by ring, pow_mul, ← hX2, ← hu2]; ring
        have he6 : s ^ (5 * (m + 1) + 1) = u ^ 2 * X ^ 10 := by
          rw [pow_succ', show 5 * (m + 1) = (m + 1) * 5 by ring, pow_mul, ← hX2, ← hu2]; ring
        have he7 : 2 * s ^ (m + 1 + 1) + u * s ^ (2 * (m + 1) + 1) + u =
            2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u := by
          rw [pow_succ', he2, he3, ← hu2]; ring
        rw [hu_fold, he7, he1, he2, he3, he4, he5, he6]
        generalize X = x, u = y at h1X2 h1pX2 hden ⊢
        field_simp [h1X2, h1pX2, hden]
      have hR_rew_sw : ramanujanRCofactor (m + 1) (s * w) s =
          ((X ^ 4 - u * (u ^ 2 * w)) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
            ((u * X ^ 4 * (u ^ 2 * w) - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 +
                u ^ 2 * X ^ 8 + u ^ 3 * X ^ 10 - 1) /
              (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u)) * (1 - X ^ 2) ^ 2 := by
        rw [hR_rew (s * w), hu2]
      have hrat := wz_rational_succ X u w hX_ne hu_ne h1X2 h1pX2 h1YX2 h1pYX2 h1Y2X2
        h1YmX4 h1YXm4 h1Y3Xm4w hden
      rw [hF_succ (m + 1) k, hF_succ m k, hG_succ m (k + 1), hG_succ m k, hwk1]
      change ramanujanBaseCoeff (m + 1 + 1) s * (1 - s ^ (m + 1 + 1)) ^ 2 * w *
            (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ)) * w) s (2 * (m + 1) + 1) /
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 + 1 : ℕ) : ℤ))) s (2 * (m + 1) + 1)) *
            ramanujanKRatio (m + 1 + 1) w s -
          ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 * w *
            (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
            ramanujanKRatio (m + 1) w s =
        ramanujanBaseCoeff (m + 1) s *
            (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w)) s (2 * m + 1) /
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
            ramanujanKRatio (m + 1) (s * w) s * ramanujanRCofactor (m + 1) (s * w) s -
          ramanujanBaseCoeff (m + 1) s *
            (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1) /
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)) *
            ramanujanKRatio (m + 1) w s * ramanujanRCofactor (m + 1) w s
      have hu_fold : s ^ (1 / 2 : ℂ) = u := rfl
      rw [ramanujanKRatio_eq_shift_n hs0 hs1 (m + 1) w,
        ramanujanKRatio_succ_w_eq_shift_n hs0 hs1 (m + 1) (by rw [hu_fold]; exact h1uw),
        hu_fold,
        ramanujanBaseCoeff_ratio hs0 hs1 m, qPochhammer_succ_ratio hs_ne m w, hden_poch_ratio]
      set B := ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2
      set Pnum := TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) s (2 * m + 1)
      set Pden := TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1)
      set K := ramanujanKRatio (m + 1 + 1) w s
      have hs_eq1 : 1 - s ^ (m + 1 + 1) = 1 - u ^ 2 * X ^ 2 := by rw [pow_succ', ← hX2, ← hu2]
      have hs_eq2 : 1 - s ^ (m + 1 + 1) * w = 1 - u ^ 2 * X ^ 2 * w := by
        rw [pow_succ', ← hX2, ← hu2]
      have hbase_split : ramanujanBaseCoeff (m + 1) s = B / (1 - X ^ 2) ^ 2 := by
        dsimp only [B]; rw [← hX2, mul_div_cancel_right₀ _ (pow_ne_zero 2 h1X2)]
      have hshift_w := qPochhammer_shift_w_ratio hs_ne m w
      have hshift_w' :
          (1 - u ^ 3 * X ^ (-4 : ℤ) * w) *
              TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w)) s (2 * m + 1) =
            (1 - u * w) * Pnum := hshift_w
      have hLHS_fac :
          (-u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
              ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2))) *
            B * w *
            ((1 - u⁻¹ * X ^ (-4 : ℤ) * w) * (1 - u * X ^ (-4 : ℤ) * w) * Pnum /
              ((1 - u⁻¹ * X ^ (-4 : ℤ)) * (1 - u * X ^ (-4 : ℤ)) * Pden)) * K -
          B * w * (Pnum / Pden) * (((1 - s ^ (m + 1 + 1) * w) / (1 - s ^ (m + 1 + 1))) * K) =
          ((-u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
              ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2))) *
            (((1 - u⁻¹ * X ^ (-4 : ℤ) * w) * (1 - u * X ^ (-4 : ℤ) * w)) /
              ((1 - u⁻¹ * X ^ (-4 : ℤ)) * (1 - u * X ^ (-4 : ℤ)))) * w -
            w * ((1 - u ^ 2 * X ^ 2 * w) / (1 - u ^ 2 * X ^ 2))) *
            (B * (Pnum / Pden) * K) := by
        rw [hs_eq1, hs_eq2]
        have hpoch_split :
            ((1 - u⁻¹ * X ^ (-4 : ℤ) * w) * (1 - u * X ^ (-4 : ℤ) * w) * Pnum /
              ((1 - u⁻¹ * X ^ (-4 : ℤ)) * (1 - u * X ^ (-4 : ℤ)) * Pden)) =
            (((1 - u⁻¹ * X ^ (-4 : ℤ) * w) * (1 - u * X ^ (-4 : ℤ) * w)) /
              ((1 - u⁻¹ * X ^ (-4 : ℤ)) * (1 - u * X ^ (-4 : ℤ)))) * (Pnum / Pden) := by
          rw [div_mul_div_comm]
        rw [hpoch_split]
        ring
      have hRHS_fac :
          ramanujanBaseCoeff (m + 1) s *
            (TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w)) s (2 * m + 1) / Pden) *
            (((1 - u * w) / (1 - s ^ (m + 1 + 1))) * K) *
            ramanujanRCofactor (m + 1) (s * w) s -
          ramanujanBaseCoeff (m + 1) s * (Pnum / Pden) *
            (((1 - s ^ (m + 1 + 1) * w) / (1 - s ^ (m + 1 + 1))) * K) *
            ramanujanRCofactor (m + 1) w s =
          (((1 - u * w) ^ 2 / ((1 - u ^ 3 * X ^ (-4 : ℤ) * w) * (1 - u ^ 2 * X ^ 2))) *
              (((X ^ 4 - u * (u ^ 2 * w)) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
                ((u * X ^ 4 * (u ^ 2 * w) - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 +
                    u ^ 2 * X ^ 8 + u ^ 3 * X ^ 10 - 1) /
                  (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u))) -
            ((1 - u ^ 2 * X ^ 2 * w) / (1 - u ^ 2 * X ^ 2)) *
              (((X ^ 4 - u * w) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2)) *
                ((u * X ^ 4 * w - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 +
                    u ^ 2 * X ^ 8 + u ^ 3 * X ^ 10 - 1) /
                  (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u)))) *
            (B * (Pnum / Pden) * K) := by
        rw [hbase_split, hs_eq1, hs_eq2, hR_rew w, hR_rew_sw]
        have hP_sw :
            TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * (s * w)) s (2 * m + 1) =
              (1 - u * w) * Pnum / (1 - u ^ 3 * X ^ (-4 : ℤ) * w) :=
          eq_div_of_mul_eq h1Y3Xm4w (by rw [mul_comm]; exact hshift_w')
        rw [hP_sw]
        set Rsw : ℂ :=
          (X ^ 4 - u * (u ^ 2 * w)) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2) *
            ((u * X ^ 4 * (u ^ 2 * w) - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 +
                u ^ 2 * X ^ 8 + u ^ 3 * X ^ 10 - 1) /
              (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u))
        set Rw : ℂ :=
          (X ^ 4 - u * w) / ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2) *
            ((u * X ^ 4 * w - 2 * u * X ^ 2 - u ^ 2 * X ^ 4 + u * X ^ 6 + u ^ 2 * X ^ 8 +
                u ^ 3 * X ^ 10 - 1) /
              (2 * u ^ 2 * X ^ 2 + u ^ 3 * X ^ 4 + u))
        have h1X2sq : (1 - X ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1X2
        have htA :
            B / (1 - X ^ 2) ^ 2 * (((1 - u * w) * Pnum / (1 - u ^ 3 * X ^ (-4 : ℤ) * w)) / Pden) *
              ((1 - u * w) / (1 - u ^ 2 * X ^ 2) * K) * (Rsw * (1 - X ^ 2) ^ 2) =
            ((1 - u * w) ^ 2 / ((1 - u ^ 3 * X ^ (-4 : ℤ) * w) * (1 - u ^ 2 * X ^ 2)) * Rsw) *
              (B * (Pnum / Pden) * K) := by
          field_simp [h1X2sq]
        have htB :
            B / (1 - X ^ 2) ^ 2 * (Pnum / Pden) *
              ((1 - u ^ 2 * X ^ 2 * w) / (1 - u ^ 2 * X ^ 2) * K) * (Rw * (1 - X ^ 2) ^ 2) =
            ((1 - u ^ 2 * X ^ 2 * w) / (1 - u ^ 2 * X ^ 2) * Rw) * (B * (Pnum / Pden) * K) := by
          field_simp [h1X2sq]
        rw [htA, htB, ← sub_mul]
      rw [hLHS_fac, hRHS_fac, hrat]

/-- Exact WZ difference equation for real base `s ∈ (0, 1)` and all `k : ℂ` with `0 ≤ k.re`. -/
theorem ramanujanF_wz_diff_ofReal {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) {k : ℂ}
    (hk : 0 ≤ k.re) :
    ramanujanF (n + 1) k (s : ℂ) - ramanujanF n k (s : ℂ) =
      ramanujanG n (k + 1) (s : ℂ) - ramanujanG n k (s : ℂ) := by
  have hs_norm0 : 0 < ‖(s : ℂ)‖ := by rw [Complex.norm_of_nonneg hs0.le]; exact hs0
  have hs_norm1 : ‖(s : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hs0.le]; exact hs1
  refine ramanujanF_wz_diff hs_norm0 hs_norm1 n hk
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs_norm1 ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0,
    Complex.norm_cpow_eq_rpow_re_of_pos hs0, ← Real.rpow_add hs0]
  exact Real.rpow_lt_one hs0.le hs1 (by simp; linarith)

/-- `IsWZPair` instance on `ℕ × ℕ` for `(ramanujanF, ramanujanG)` when `0 < ‖s‖ < 1`. -/
theorem isWZPair_ramanujan {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    IsWZPair (fun n k : ℕ ↦ ramanujanF n (k : ℂ) s) (fun n k : ℕ ↦ ramanujanG n (k : ℂ) s) := by
  intro n k
  dsimp only
  rw [Nat.cast_add, Nat.cast_one]
  refine ramanujanF_wz_diff hs0 hs1 n (show (0 : ℝ) ≤ ((k : ℂ)).re by simp)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 ?_)
  rw [Complex.cpow_natCast, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs0.le hs1.le)).trans_lt
    (norm_u_lt_one hs0 hs1)

/-! #### `EKHAD`-normalization from the seed `\eqref{qofPochammerk}` -/

/-- Seed bivariate function `\mathscr{F}(n, k; s)` from `\eqref{qofPochammerk}` (lines 695--698,
in variable `s` corresponding to $q \mapsto q^2$). -/
noncomputable def ramanujanSeedF (n k : ℕ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | n =>
    let u : ℂ := s ^ (1 / 2 : ℂ)
    s ^ k * (TauCeti.qPochhammer u s k ^ 2 /
      (TauCeti.qPochhammer (u ^ (3 - 4 * (n : ℤ))) s k * TauCeti.qPochhammer (s ^ (1 + n)) s k))

/-- Left recurrence polynomial $p_1(n, s)$ produced by the $q$-Zeilberger algorithm on
`ramanujanSeedF`. -/
noncomputable def ramanujanEkhadP₁ (n : ℕ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | _ + 1 =>
    let u : ℂ := s ^ (1 / 2 : ℂ)
    u ^ (6 * n + 3) * (1 - u ^ (4 * (n : ℤ) - 1)) * (1 - u ^ (4 * n + 1)) * (1 - u ^ (2 * n + 1))

/-- Right recurrence polynomial $p_2(n, s)$ produced by the $q$-Zeilberger algorithm on
`ramanujanSeedF`. -/
noncomputable def ramanujanEkhadP₂ (n : ℕ) (s : ℂ) : ℂ :=
  let u : ℂ := s ^ (1 / 2 : ℂ)
  (1 - s ^ (2 * n)) ^ 2 * (1 + u ^ (2 * n + 1)) ^ 2 * (1 - s ^ (n + 1))

/-- Companion seed output `\mathscr{G}(n, k; s)` from the $q$-Zeilberger algorithm on
`ramanujanSeedF`. -/
noncomputable def ramanujanSeedG (n k : ℕ) (s : ℂ) : ℂ :=
  match n with
  | 0 => 0
  | m + 1 =>
    -(ramanujanEkhadP₂ (m + 1) s * ramanujanSeedF (m + 1) k s *
      (ramanujanRCofactor (m + 1) (s ^ k) s / (s ^ k * (1 - s ^ (m + 1)) ^ 2)))

private lemma ramanujanSeedF_eq_mul_F {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m k : ℕ) :
    ramanujanF (m + 1) (k : ℂ) s =
      ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 * ramanujanSeedF (m + 1) k s := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  set u : ℂ := s ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
  have hsn_lt : ‖s ^ (1 + (m + 1))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
  have hkr : ramanujanKRatio (m + 1) (s ^ (k : ℂ)) s =
      TauCeti.qPochhammer u s k / TauCeti.qPochhammer (s ^ (1 + (m + 1))) s k := by
    simp only [ramanujanKRatio, Complex.cpow_natCast]
    have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hs1 u k
    have h2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hs1 (s ^ (1 + (m + 1))) k
    have hden1 : TauCeti.qPochhammerInf (u * s ^ k) s ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 <| by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ hs0.le hs1.le)).trans_lt
          (norm_u_lt_one hs0 hs1)
    have hden2 : TauCeti.qPochhammerInf (s ^ (1 + (m + 1)) * s ^ k) s ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 <| by
        rw [norm_mul, norm_pow, norm_pow]
        have hsn_lt' : ‖s‖ ^ (1 + (m + 1)) < 1 := by simpa [norm_pow] using hsn_lt
        exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) (pow_le_one₀ hs0.le hs1.le)).trans_lt
          hsn_lt'
    have hden3 : TauCeti.qPochhammer (s ^ (1 + (m + 1))) s k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖s ^ (1 + (m + 1)) * s ^ j‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow]
        have hsn_lt' : ‖s‖ ^ (1 + (m + 1)) < 1 := by simpa [norm_pow] using hsn_lt
        exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) (pow_le_one₀ hs0.le hs1.le)).trans_lt
          hsn_lt'
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    rw [show 1 + (m + 1) = m + 1 + 1 by omega] at h2 hden2 hden3 ⊢
    rw [h1, h2]
    dsimp only [u] at hden1 ⊢
    field_simp [hden1, hden2, hden3]
    rw [mul_comm (s ^ k)]
    exact mul_div_cancel_right₀ _ hden2
  have hshift_comm :
      TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * s ^ k) s (2 * m + 1) *
          TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s k =
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1) *
          TauCeti.qPochhammer u s k := by
    have ha : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * s ^ (2 * m + 1) = u := by
      rw [← hu2, ← pow_mul, ← zpow_natCast u (2 * (2 * m + 1)), ← zpow_add₀ hu_ne,
        show (3 - 4 * ((m + 1 : ℕ) : ℤ)) + ((2 * (2 * m + 1) : ℕ) : ℤ) = 1 by push_cast; ring,
        zpow_one]
    have h1 := TauCeti.qPochhammer_add (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s k (2 * m + 1)
    have h2 := TauCeti.qPochhammer_add (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1) k
    rw [add_comm k (2 * m + 1)] at h1
    have h12 := h1.symm.trans h2
    rw [mul_comm, h12, ha]
  have hden_a : TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s (2 * m + 1) ≠ 0 := by
    have ha : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) =
        u ^ (2 * (1 - 2 * ((m + 1 : ℕ) : ℤ)) + 1) := by congr 1; ring
    rw [ha]; exact qPochhammer_half_int_ne_zero hs0 hs1 (1 - 2 * ((m + 1 : ℕ) : ℤ)) (2 * m + 1)
  have hden_b : TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) s k ≠ 0 := by
    have ha : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) =
        u ^ (2 * (1 - 2 * ((m + 1 : ℕ) : ℤ)) + 1) := by congr 1; ring
    rw [ha]; exact qPochhammer_half_int_ne_zero hs0 hs1 (1 - 2 * ((m + 1 : ℕ) : ℤ)) k
  have hden_c : TauCeti.qPochhammer (s ^ (1 + (m + 1))) s k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    have hlt : ‖s ^ (1 + (m + 1)) * s ^ j‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      have hsn_lt' : ‖s‖ ^ (1 + (m + 1)) < 1 := by simpa [norm_pow] using hsn_lt
      exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) (pow_le_one₀ hs0.le hs1.le)).trans_lt
        hsn_lt'
    rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hcomm : s ^ k * (s ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) =
      (s ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * s ^ k := mul_comm _ _
  dsimp only [u] at hshift_comm hden_a hden_b hkr
  simp only [ramanujanF, ramanujanSeedF]
  rw [hkr]
  simp only [Complex.cpow_natCast]
  field_simp [hden_a, hden_b, hden_c]
  rw [hcomm]
  linear_combination ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 *
    TauCeti.qPochhammer (s ^ (1 / 2 : ℂ)) s k * hshift_comm

private lemma ramanujanBaseCoeff_one {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    ramanujanBaseCoeff 1 s * (1 - s ^ 1) ^ 2 = 1 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  set u : ℂ := s ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖u‖ < 1 := norm_u_lt_one hs0 hs1
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1pu : 1 + u ≠ 0 := fun h ↦ by
    have heq : u = -1 := by linear_combination h
    have hlt : ‖u‖ < 1 := norm_u_lt_one hs0 hs1
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1u2 : 1 - u ^ 2 ≠ 0 := by
    rw [hu2]; exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hs1; exact lt_irrefl 1 hs1
  simp only [ramanujanBaseCoeff, TauCeti.qPochhammer_one, pow_one]
  have hexp : u ^ (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) = u := by
    have : (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) = 1 := rfl
    rw [this, zpow_one]
  rw [hexp]
  change 4 * (-1 : ℂ) * u * ((1 + u) ^ 3 / (1 - u) ^ 2) *
      ((1 - u⁻¹) * (1 - u) * (1 - u) /
        ((1 - (-1 : ℂ)) ^ 2 * (1 - (-u)) ^ 2 * (1 - s) ^ 3)) *
      (1 - s) ^ 2 = 1
  rw [← hu2]
  field_simp [hu_ne, h1u, h1pu, h1u2]
  ring

/-- `EKHAD`-normalization of `ramanujanSeedF` reproduces `-ramanujanF` for all `1 ≤ n`. -/
theorem ekhadNormalizeF_ramanujanSeed {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
      (fun i j ↦ ramanujanSeedF i j s) n k = -ramanujanF n (k : ℂ) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [ramanujanSeedF_eq_mul_F hs0 hs1 m k]
  suffices hprod :
      (-1 : ℂ) ^ (m + 1) *
          (∏ i ∈ Finset.Ico 1 (m + 1), ramanujanEkhadP₁ i s / ramanujanEkhadP₂ i s) =
        -(ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2) by
    simp only [ekhadNormalizeF_def, hprod]; ring
  induction m with
  | zero =>
    rw [ramanujanBaseCoeff_one hs0 hs1]
    simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), pow_succ (-1 : ℂ) (m + 1)]
    have hmul :
        (-1 : ℂ) ^ (m + 1) * -1 *
            ((∏ i ∈ Finset.Ico 1 (m + 1), ramanujanEkhadP₁ i s / ramanujanEkhadP₂ i s) *
              (ramanujanEkhadP₁ (m + 1) s / ramanujanEkhadP₂ (m + 1) s)) =
          ((-1 : ℂ) ^ (m + 1) *
            ∏ i ∈ Finset.Ico 1 (m + 1), ramanujanEkhadP₁ i s / ramanujanEkhadP₂ i s) *
            (-(ramanujanEkhadP₁ (m + 1) s / ramanujanEkhadP₂ (m + 1) s)) := by ring
    rw [hmul, ih, ramanujanBaseCoeff_ratio hs0 hs1 m]
    set u : ℂ := s ^ (1 / 2 : ℂ)
    set X : ℂ := u ^ (m + 1)
    have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
    have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
    have hu2 : u ^ 2 = s := u_sq_of_ne_zero hs_ne
    have hp_eq : ramanujanEkhadP₁ (m + 1) s / ramanujanEkhadP₂ (m + 1) s =
        u ^ 3 * X ^ 6 * (1 - u⁻¹ * X ^ 4) * (1 - u * X ^ 4) * (1 - u * X ^ 2) /
          ((1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2 * (1 - u ^ 2 * X ^ 2)) := by
      simp only [ramanujanEkhadP₁, ramanujanEkhadP₂]
      have he1 : u ^ (6 * (m + 1) + 3) = u ^ 3 * X ^ 6 := by
        dsimp only [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
      have he2 : u ^ (4 * ((m + 1 : ℕ) : ℤ) - 1) = u⁻¹ * X ^ 4 := by
        dsimp only [X]
        rw [← zpow_neg_one, ← zpow_natCast _ 4, ← zpow_natCast u (m + 1),
          ← zpow_mul, ← zpow_add₀ hu_ne]
        congr 1; push_cast; ring
      have he3 : u ^ (4 * (m + 1) + 1) = u * X ^ 4 := by
        dsimp only [X]; rw [← pow_mul, ← pow_succ']; congr 1; omega
      have he4 : u ^ (2 * (m + 1) + 1) = u * X ^ 2 := by
        dsimp only [X]; rw [← pow_mul, ← pow_succ']; congr 1; omega
      have he5 : (1 - s ^ (2 * (m + 1))) ^ 2 = (1 - X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 := by
        have : s ^ (2 * (m + 1)) = X ^ 4 := by
          dsimp only [X]; rw [← hu2, ← pow_mul, ← pow_mul]; congr 1; omega
        rw [this]; ring
      have he6 : s ^ (m + 1 + 1) = u ^ 2 * X ^ 2 := by
        dsimp only [X]; rw [← hu2, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      rw [he1, he2, he3, he4, he5, he6]
    rw [hp_eq]; ring

private lemma ramanujanEkhadP₂_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) : ramanujanEkhadP₂ n s ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set u : ℂ := s ^ (1 / 2 : ℂ)
  simp only [ramanujanEkhadP₂]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 2 ?_)) ?_
  · exact sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖s ^ (2 * (m + 1))‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  · intro h
    change 1 + u ^ (2 * (m + 1) + 1) = 0 at h
    have heq : u ^ (2 * (m + 1) + 1) = -1 := by linear_combination h
    have hlt : ‖u ^ (2 * (m + 1) + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) (norm_u_lt_one hs0 hs1) (by omega)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  · exact sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖s ^ (m + 1 + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- `EKHAD`-normalization of `ramanujanSeedG` reproduces `-ramanujanG` for all `1 ≤ n`. -/
theorem ekhadNormalizeG_ramanujanSeed {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (_hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeG (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
      (fun i j ↦ ramanujanSeedG i j s) n k = -ramanujanG n (k : ℂ) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hp2_ne : ramanujanEkhadP₂ (m + 1) s ≠ 0 :=
    ramanujanEkhadP₂_ne_zero hs0 hs1 (by omega : 1 ≤ m + 1)
  have h1s_ne : 1 - s ^ (m + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖s ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hsk_ne : s ^ k ≠ 0 := pow_ne_zero k hs_ne
  have hF_rel := ekhadNormalizeF_ramanujanSeed hs0 hs1 (by omega : 1 ≤ m + 1) k
  rw [ramanujanSeedF_eq_mul_F hs0 hs1 m k] at hF_rel
  simp only [ekhadNormalizeF_def, ekhadNormalizeG_def, ramanujanSeedG, Nat.succ_eq_add_one]
    at hF_rel ⊢
  have hdiv : -(ramanujanEkhadP₂ (m + 1) s * ramanujanSeedF (m + 1) k s *
        (ramanujanRCofactor (m + 1) (s ^ k) s / (s ^ k * (1 - s ^ (m + 1)) ^ 2))) /
        ramanujanEkhadP₂ (m + 1) s =
      -(ramanujanSeedF (m + 1) k s * ramanujanRCofactor (m + 1) (s ^ k) s /
        (s ^ k * (1 - s ^ (m + 1)) ^ 2)) := by
    field_simp [hp2_ne]
  rw [hdiv]
  have hG_eq : ramanujanG (m + 1) (k : ℂ) s =
      (ramanujanBaseCoeff (m + 1) s * (1 - s ^ (m + 1)) ^ 2 * ramanujanSeedF (m + 1) k s) *
        (ramanujanRCofactor (m + 1) (s ^ k) s / (s ^ k * (1 - s ^ (m + 1)) ^ 2)) := by
    rw [← ramanujanSeedF_eq_mul_F hs0 hs1 m k]
    simp only [ramanujanF, ramanujanG, Complex.cpow_natCast]
    field_simp [hsk_ne, h1s_ne]
  rw [hG_eq]
  rw [pow_succ' (-1 : ℂ) (m + 1)]
  linear_combination (ramanujanRCofactor (m + 1) (s ^ k) s /
    (s ^ k * (1 - s ^ (m + 1)) ^ 2)) * hF_rel

/-- First-order $q$-Zeilberger recurrence satisfied by the seed `(ramanujanSeedF, ramanujanSeedG)`
and polynomial coefficients `(ramanujanEkhadP₁, ramanujanEkhadP₂)` for `1 ≤ n`. -/
theorem ramanujanSeed_zeilberger {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    ramanujanEkhadP₁ n s * ramanujanSeedF (n + 1) k s +
        ramanujanEkhadP₂ n s * ramanujanSeedF n k s =
      ramanujanSeedG n (k + 1) s - ramanujanSeedG n k s := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  set u : ℂ := s ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := u_ne_zero_of_ne_zero hs_ne
  have hp2_ne : ramanujanEkhadP₂ n s ≠ 0 := ramanujanEkhadP₂_ne_zero hs0 hs1 hn
  have hprod_ne : (-1 : ℂ) ^ (n + 1) *
      (∏ i ∈ Finset.Ico 1 n, ramanujanEkhadP₁ i s / ramanujanEkhadP₂ i s) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    refine div_ne_zero ?_ (ramanujanEkhadP₂_ne_zero hs0 hs1 (by omega : 1 ≤ m + 1))
    simp only [ramanujanEkhadP₁]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu_ne) ?_) ?_) ?_
    · have ha : u ^ (4 * ((m + 1 : ℕ) : ℤ) - 1) = u ^ (2 * (2 * (m : ℤ) + 1) + 1) := by
        congr 1; push_cast; ring
      rw [ha]
      have hne0 := TauCeti.qPochhammer_ne_zero_iff.mp
        (qPochhammer_half_int_ne_zero hs0 hs1 (2 * (m : ℤ) + 1) 1) 0 zero_lt_one
      simp only [pow_zero, mul_one] at hne0
      exact sub_ne_zero.mpr hne0.symm
    · exact sub_ne_zero.mpr fun h ↦ by
        have hlt : ‖u ^ (4 * (m + 1) + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) (norm_u_lt_one hs0 hs1) (by omega)
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    · exact sub_ne_zero.mpr fun h ↦ by
        have hlt : ‖u ^ (2 * (m + 1) + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) (norm_u_lt_one hs0 hs1) (by omega)
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hF_n := ekhadNormalizeF_ramanujanSeed hs0 hs1 hn k
  have hF_n1 := ekhadNormalizeF_ramanujanSeed hs0 hs1 (by omega : 1 ≤ n + 1) k
  have hG_k := ekhadNormalizeG_ramanujanSeed hs0 hs1 hn k
  have hG_k1 := ekhadNormalizeG_ramanujanSeed hs0 hs1 hn (k + 1)
  have hWZ := isWZPair_ramanujan hs0 hs1 n k
  have hnorm_eq :
      ekhadNormalizeF (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
          (fun i j ↦ ramanujanSeedF i j s) (n + 1) k -
        ekhadNormalizeF (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
          (fun i j ↦ ramanujanSeedF i j s) n k =
      ekhadNormalizeG (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
          (fun i j ↦ ramanujanSeedG i j s) n (k + 1) -
        ekhadNormalizeG (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
          (fun i j ↦ ramanujanSeedG i j s) n k := by
    dsimp only at hWZ
    rw [hF_n1, hF_n, hG_k1, hG_k, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_one] at hWZ
    linear_combination -hWZ
  simp only [ekhadNormalizeF_def, ekhadNormalizeG_def, Finset.prod_Ico_succ_top hn,
    pow_succ (-1 : ℂ) n] at hnorm_eq
  set P := ∏ i ∈ Finset.Ico 1 n, ramanujanEkhadP₁ i s / ramanujanEkhadP₂ i s
  have halg :
      ((-1 : ℂ) ^ n * -1 * P) *
          ((ramanujanEkhadP₁ n s * ramanujanSeedF (n + 1) k s +
            ramanujanEkhadP₂ n s * ramanujanSeedF n k s) / ramanujanEkhadP₂ n s) =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((ramanujanSeedG n (k + 1) s - ramanujanSeedG n k s) / ramanujanEkhadP₂ n s) := by
    have h1 :
        (-1 : ℂ) ^ n * -1 * (P * (ramanujanEkhadP₁ n s / ramanujanEkhadP₂ n s)) *
            ramanujanSeedF (n + 1) k s -
          (-1 : ℂ) ^ n * P * ramanujanSeedF n k s =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((ramanujanEkhadP₁ n s * ramanujanSeedF (n + 1) k s +
            ramanujanEkhadP₂ n s * ramanujanSeedF n k s) / ramanujanEkhadP₂ n s) := by
      field_simp [hp2_ne]; ring
    have h2 :
        (-1 : ℂ) ^ n * -1 * P * (ramanujanSeedG n (k + 1) s / ramanujanEkhadP₂ n s) -
          (-1 : ℂ) ^ n * -1 * P * (ramanujanSeedG n k s / ramanujanEkhadP₂ n s) =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((ramanujanSeedG n (k + 1) s - ramanujanSeedG n k s) / ramanujanEkhadP₂ n s) := by
      ring
    rw [← h1, ← h2]
    exact hnorm_eq
  have hdiv_eq := mul_left_cancel₀ hprod_ne halg
  exact (div_left_inj₀ hp2_ne).mp hdiv_eq

/-- Application of `isWZPair_ekhadNormalize` to `(ramanujanSeedF, ramanujanSeedG)` yielding the
$q$-WZ difference equation for `1 ≤ n`. -/
theorem isWZPair_ekhadNormalize_ramanujan {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
        (fun i j ↦ ramanujanSeedF i j s) (n + 1) k -
      ekhadNormalizeF (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
        (fun i j ↦ ramanujanSeedF i j s) n k =
    ekhadNormalizeG (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
        (fun i j ↦ ramanujanSeedG i j s) n (k + 1) -
      ekhadNormalizeG (fun i ↦ ramanujanEkhadP₁ i s) (fun i ↦ ramanujanEkhadP₂ i s)
        (fun i j ↦ ramanujanSeedG i j s) n k := by
  refine isWZPair_ekhadNormalize (fun i j ↦ ?_)
    (fun _ hi ↦ ramanujanEkhadP₂_ne_zero hs0 hs1 hi) hn k
  by_cases hi : 1 ≤ i
  · exact ramanujanSeed_zeilberger hs0 hs1 hi j
  · obtain rfl : i = 0 := by omega
    simp [ramanujanEkhadP₁, ramanujanSeedF, ramanujanSeedG]

end RamanujanWZPair

end Papers.arxiv_2509_05897
