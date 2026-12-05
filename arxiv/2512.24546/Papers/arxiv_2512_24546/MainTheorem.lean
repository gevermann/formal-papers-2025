module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.IsomorphismCriterion
public import Papers.arxiv_2512_24546.KernelCount

/-!
# Main Theorem: Group Zeta Equality Criterion for Split Metacyclic $p$-Groups

This module completes the proof of Theorem 3.6 (`thm:metap=2主結果`) for $p = 2$ and combines parts
(I), (II), and (III) into Theorem 1.1 (`thm:metamaintheorem`) of Yuto Nogata, *"Non-isomorphic
metacyclic $p$-groups of split type with the same group zeta function"* (`arXiv:2512.24546`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.twoExponentEi_eq_enat`: extended-valuation form of Equation (3.11)
  valid for every odd integer $k$ (including $k = -1$, where $v_2(k + 1) = \infty$).
* `Papers.arxiv_2512_24546.groupZeta_two_eq_iff_of_lt`: **Theorem 3.6(1)** (`thm:metap=2主結果`),
  proving that for $p = 2$ and $1 \le n < m$, $\zeta_{G(2, m, n, k_1)} = \zeta_{G(2, m, n, k_2)}$
  if and only if either $v_2(k_1 + 1) = v_2(k_2 + 1) \le m - n$ or
  $\min\{v_2(k_1 + 1), v_2(k_2 + 1)\} > m - n$.
* `Papers.arxiv_2512_24546.groupZeta_two_eq_of_le`: **Theorem 3.6(2)** (`thm:metap=2主結果`),
  proving that for $p = 2$ and $1 \le m \le n$, $\zeta_{G(2, m, n, k_1)} = \zeta_{G(2, m, n, k_2)}$
  for all valid parameters $k_1, k_2$.
* `Papers.arxiv_2512_24546.mainTheorem_part1`,
  `Papers.arxiv_2512_24546.mainTheorem_part3`,
  `Papers.arxiv_2512_24546.mainTheorem`: **Theorem 1.1** (`thm:metamaintheorem`), characterizing
  validity (I), isomorphism (II), and group zeta function equality (III) for $G(p, m, n, k)$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 1, Theorem 1.1: `mainTheorem_part1`,
    `mainTheorem_part2` (in `IsomorphismCriterion.lean`), `mainTheorem_part3`, `mainTheorem`.
  * Section 3, Equations (3.11)–(3.13) and Theorem 3.6:
    `twoExponentEi_eq_enat`, `twoExponentEi_eq_of_ge_sub_enat`,
    `twoExponentEi_eq_of_lt_sub_enat`, `groupZeta_two_eq_iff_of_lt`,
    `groupZeta_two_eq_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Extended $2$-Adic Formula for $E_i(k)$ (Equations (3.11)–(3.13)) -/

private lemma odd_of_two_pow_modEq_one {m n : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : (k : ZMod (2 ^ m)) ^ (2 ^ n) = 1) : Odd k := by
  rcases Int.even_or_odd k with ⟨c, hc⟩ | hk_odd
  · exfalso
    have h2_dvd_k : (2 : ℤ) ∣ k := ⟨c, by omega⟩
    have h2_dvd_pow : (2 : ℤ) ∣ k ^ (2 ^ n) :=
      dvd_pow h2_dvd_k (pow_ne_zero n (by decide))
    have h2m_dvd : ((2 ^ m : ℕ) : ℤ) ∣ k ^ (2 ^ n) - 1 := by
      have h1 := (ZMod.intCast_eq_intCast_iff (k ^ (2 ^ n)) 1 (2 ^ m)).mp (by simpa using hk)
      exact Int.modEq_iff_dvd.mp h1.symm
    have h2_dvd_sub : (2 : ℤ) ∣ k ^ (2 ^ n) - 1 :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega : m ≠ 0))) h2m_dvd
    have h2_dvd_one : (2 : ℤ) ∣ 1 := by
      have hsub := dvd_sub h2_dvd_pow h2_dvd_sub
      rwa [sub_sub_cancel] at hsub
    omega
  · exact hk_odd

private lemma one_le_extPadicVal_two_add_one {k : ℤ} (hk : Odd k) :
    (1 : ℕ∞) ≤ extPadicVal 2 (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.cast_one, le_extPadicVal_iff_dvd]
  obtain ⟨c, rfl⟩ := hk
  exact ⟨c + 1, by ring⟩

private lemma toNat_min_natCast (a b : ℕ) : (min (a : ℕ∞) (b : ℕ∞)).toNat = min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_left h]
  · rw [min_eq_right (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_right h]

private lemma twoSubThreshold_eq_one_of_two_le_add_one {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk : Odd k)
    (hge : (2 : ℕ∞) ≤ extPadicVal 2 (k + 1)) :
    (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat = 1 := by
  have hv := (padicValInt_two_sub_one_eq_one_of_two_le_add_one hk hge).1
  have hne : k - 1 ≠ 0 := by
    intro hk1
    have hkeq : k = 1 := sub_eq_zero.mp hk1
    subst hkeq
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval2 : extPadicVal 2 ((1 : ℤ) + 1) = (1 : ℕ∞) := by
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num,
        extPadicVal_of_ne_zero 2 (by decide : ((2 : ℕ) : ℤ) ≠ 0), padicValInt.of_nat,
        Nat.multiplicity_self (by decide : 1 < 2), Nat.cast_one]
    rw [hval2] at hge
    simp at hge
  rw [extPadicVal_of_ne_zero 2 hne, hv, Nat.cast_one]
  have hm1 : (1 : ℕ∞) ≤ (m : ℕ∞) := Nat.cast_le.mpr hm
  rw [min_eq_right hm1, ENat.toNat_one]

/-- Extended-valuation form of **Equation (3.11)** (`eq:Eij-cases2`) valid for every odd integer
$k$ (including $k = -1$, where $v_2(k + 1) = \top$). -/
theorem twoExponentEi_eq_enat {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) {k : ℤ} (hk : Odd k) :
    twoExponentEi m n i k =
      if ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) then
        min (m - i) n
      else
        (min ((m - i : ℕ) : ℕ∞) (extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞))).toNat := by
  by_cases hk1 : k + 1 = 0
  · have hkeq : k = -1 := by linarith
    subst hkeq
    have hval_sub : extPadicVal 2 ((-1 : ℤ) - 1) = (1 : ℕ∞) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (-1 : ℤ) - 1 = -2 by norm_num, extPadicVal_neg,
        extPadicVal_of_ne_zero 2 (by decide : (2 : ℤ) ≠ 0)]
      have h2 : padicValInt 2 (2 : ℤ) = 1 := by
        change padicValInt 2 ((2 : ℕ) : ℤ) = 1
        rw [padicValInt.of_nat]
        exact Nat.multiplicity_self (by decide : 1 < 2)
      rw [h2, Nat.cast_one]
    have hval_add : extPadicVal 2 ((-1 : ℤ) + 1) = ⊤ := by
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, extPadicVal_zero]
    rw [hval_sub, hval_add, top_add, min_top_right, ENat.toNat_natCast]
    have : NeZero (2 ^ (m - i)) := ⟨pow_ne_zero (m - i) (by decide)⟩
    have h1_lt : 1 < 2 ^ (m - i) := Nat.one_lt_pow (by omega) (by decide)
    have : Fact (1 < 2 ^ (m - i)) := ⟨h1_lt⟩
    rw [twoExponentEi_def, twoExponentEij_def]
    dsimp only
    rw [Nat.sub_self, pow_zero, pow_one]
    rcases eq_or_lt_of_le (show 1 ≤ m - i by omega) with hmi1 | hmi2
    · rw [← hmi1]
      simp only [Nat.cast_one, le_refl, ↓reduceIte]
      have hval1 : ((-1 : ℤ) : ZMod (2 ^ 1)).val = 1 := by decide
      rw [hval1]
      have hmod1 : (1 : ℕ) ≡ 1 [MOD 2 ^ 1] := rfl
      simp only [hmod1, ↓reduceIte]
    · have hnle : ¬ (((m - i : ℕ) : ℕ∞) ≤ (1 : ℕ∞)) := by
        rw [← Nat.cast_one, Nat.cast_le]
        omega
      have hcast_neg : ((-1 : ℤ) : ZMod (2 ^ (m - i))).val = 2 ^ (m - i) - 1 := by
        have hsucc : 2 ^ (m - i) = (2 ^ (m - i) - 1).succ := by omega
        push_cast
        rw [hsucc]
        exact ZMod.val_neg_one (2 ^ (m - i) - 1)
      simp only [hnle, ↓reduceIte, hcast_neg]
      have h4_le : 4 ≤ 2 ^ (m - i) :=
        le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m - i))
      have hnmod : ¬ (2 ^ (m - i) - 1 ≡ 1 [MOD 2 ^ (m - i)]) := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1_lt]
        omega
      simp only [hnmod, ↓reduceIte]
      have hsub1 : ((2 ^ (m - i) - 1 : ℕ) : ℤ) + 1 = ((2 ^ (m - i) : ℕ) : ℤ) := by
        have hpos : 1 ≤ 2 ^ (m - i) := Nat.one_le_pow (m - i) 2 (by decide)
        omega
      rw [hsub1]
      have hpad : padicValInt 2 ((2 ^ (m - i) : ℕ) : ℤ) = m - i := by
        rw [padicValInt.of_nat]
        exact Nat.multiplicity_prime_pow (m - i)
      rw [hpad]
      exact min_eq_left (by omega)
  · rw [twoExponentEi_eq hi hn hk hk1, extPadicVal_of_ne_zero 2 hk1]
    split_ifs with hle
    · rfl
    · rw [← Nat.cast_add, toNat_min_natCast]
      congr 1
      omega

/-- Extended-valuation form of **Equation (3.13)** (first branch) valid for every odd $k$. -/
theorem twoExponentEi_eq_of_ge_sub_enat {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) {k : ℤ} (hk : Odd k)
    (hge : m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat ≤ i) :
    twoExponentEi m n i k = min (m - i) n := by
  have hle_mi : ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) := by
    rcases le_total (m : ℕ∞) (extPadicVal 2 (k - 1)) with hle | hle
    · rw [min_eq_left hle, ENat.toNat_natCast] at hge
      exact le_trans (Nat.cast_le.mpr (by omega)) hle
    · have hfin : extPadicVal 2 (k - 1) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
      have hcoe : ((extPadicVal 2 (k - 1)).toNat : ℕ∞) = extPadicVal 2 (k - 1) :=
        ENat.natCast_toNat hfin
      rw [min_eq_right hle] at hge
      rw [← hcoe, Nat.cast_le]
      omega
  rw [twoExponentEi_eq_enat hi hn hk]
  simp only [hle_mi, ↓reduceIte]

/-- Extended-valuation form of **Equation (3.13)** (second branch) valid for every odd $k$. -/
theorem twoExponentEi_eq_of_lt_sub_enat {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) {k : ℤ} (hk : Odd k)
    (hlt : i < m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat) :
    twoExponentEi m n i k =
      (min ((m - i : ℕ) : ℕ∞) (extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞))).toNat := by
  have hnle : ¬ ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k - 1) := by
    intro hle_mi
    rcases le_total (m : ℕ∞) (extPadicVal 2 (k - 1)) with hle | hle
    · rw [min_eq_left hle, ENat.toNat_natCast] at hlt
      omega
    · have hfin : extPadicVal 2 (k - 1) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
      have hcoe : ((extPadicVal 2 (k - 1)).toNat : ℕ∞) = extPadicVal 2 (k - 1) :=
        ENat.natCast_toNat hfin
      rw [min_eq_right hle] at hlt
      rw [← hcoe, Nat.cast_le] at hle_mi
      omega
  rw [twoExponentEi_eq_enat hi hn hk]
  simp only [hnle, ↓reduceIte]

/-! ### 2. Case Analysis for Theorem 3.6 (`thm:metap=2主結果`) -/

private lemma twoExponentEi_eq_min_of_s2_eq_one {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n)
    {k : ℤ} (hk : Odd k) (hs2 : extPadicVal 2 (k + 1) = 1) :
    twoExponentEi m n i k = min (m - i) n := by
  by_cases hge : m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat ≤ i
  · exact twoExponentEi_eq_of_ge_sub_enat hi hn hk hge
  · have hlt : i < m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat := by omega
    rw [twoExponentEi_eq_of_lt_sub_enat hi hn hk hlt, hs2]
    have h1n : (1 : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) = (n : ℕ∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hn]
    rw [h1n, toNat_min_natCast]

private lemma twoExponentEi_eq_of_two_le_s2_le {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) (hnm : n < m)
    {k : ℤ} (hk : Odd k) (hlo : (2 : ℕ∞) ≤ extPadicVal 2 (k + 1))
    (_hhi : extPadicVal 2 (k + 1) ≤ ((m - n : ℕ) : ℕ∞)) :
    twoExponentEi m n i k =
      if i = m - 1 then 1
      else (min ((m - i : ℕ) : ℕ∞) (extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞))).toNat := by
  have hm : 1 ≤ m := by omega
  have hc : (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat = 1 :=
    twoSubThreshold_eq_one_of_two_le_add_one hm hk hlo
  by_cases him : i = m - 1
  · simp only [him, ↓reduceIte]
    rw [twoExponentEi_eq_of_ge_sub_enat (by omega) hn hk (by omega)]
    omega
  · simp only [him, ↓reduceIte]
    exact twoExponentEi_eq_of_lt_sub_enat hi hn hk (by omega)

private lemma twoExponentE0_of_two_le_s2_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {k : ℤ} (hk : Odd k) (hlo : (2 : ℕ∞) ≤ extPadicVal 2 (k + 1))
    (hhi : extPadicVal 2 (k + 1) ≤ ((m - n : ℕ) : ℕ∞)) :
    twoExponentEi m n 0 k = (extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞)).toNat ∧
      n + 1 ≤ twoExponentEi m n 0 k ∧ twoExponentEi m n 0 k ≤ m - 1 := by
  have hm2 : 2 ≤ m := by omega
  have h0m1 : (0 : ℕ) ≠ m - 1 := by omega
  have heq := twoExponentEi_eq_of_two_le_s2_le (by omega : 0 < m) hn hnm hk hlo hhi
  simp only [h0m1, ↓reduceIte, Nat.sub_zero] at heq
  have hfin : extPadicVal 2 (k + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (m - n)) hhi
  lift extPadicVal 2 (k + 1) to ℕ using hfin with s
  norm_cast at hlo hhi
  rw [← Nat.cast_add, toNat_min_natCast] at heq
  rw [← Nat.cast_add, ENat.toNat_natCast, heq]
  exact ⟨by omega, by omega, by omega⟩

private lemma twoExponentEi_eq_sub_of_sub_lt_s2 {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) (hnm : n < m)
    {k : ℤ} (hk : Odd k) (hlt_s2 : ((m - n : ℕ) : ℕ∞) < extPadicVal 2 (k + 1)) :
    twoExponentEi m n i k = m - i := by
  have hm : 1 ≤ m := by omega
  have hlo2 : (2 : ℕ∞) ≤ extPadicVal 2 (k + 1) := by
    have hstep : ((m - n + 1 : ℕ) : ℕ∞) ≤ extPadicVal 2 (k + 1) :=
      Order.add_one_le_of_lt hlt_s2
    have h2le : (2 : ℕ∞) ≤ ((m - n + 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_two, Nat.cast_le]
      omega
    exact le_trans h2le hstep
  have hc : (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat = 1 :=
    twoSubThreshold_eq_one_of_two_le_add_one hm hk hlo2
  by_cases him : i = m - 1
  · rw [twoExponentEi_eq_of_ge_sub_enat hi hn hk (by omega)]
    omega
  · rw [twoExponentEi_eq_of_lt_sub_enat hi hn hk (by omega)]
    have hm_le : (m : ℕ∞) ≤ extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞) := by
      have hstep : ((m - n + 1 : ℕ) : ℕ∞) ≤ extPadicVal 2 (k + 1) :=
        Order.add_one_le_of_lt hlt_s2
      calc (m : ℕ∞) = ((m - n + 1 + (n - 1) : ℕ) : ℕ∞) := by congr 1; omega
        _ = ((m - n + 1 : ℕ) : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) := Nat.cast_add _ _
        _ ≤ extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞) := add_le_add_left hstep _
    have hmi_le : ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞) :=
      le_trans (Nat.cast_le.mpr (by omega)) hm_le
    rw [min_eq_left hmi_le, ENat.toNat_natCast]

private lemma twoExponentEi_eq_sub_of_le {m n i : ℕ} (hi : i < m) (hn : 1 ≤ n) (hmn : m ≤ n)
    {k : ℤ} (hk : Odd k) :
    twoExponentEi m n i k = m - i := by
  by_cases hge : m - (min (m : ℕ∞) (extPadicVal 2 (k - 1))).toNat ≤ i
  · rw [twoExponentEi_eq_of_ge_sub_enat hi hn hk hge]
    omega
  · rw [twoExponentEi_eq_of_lt_sub_enat hi hn hk (by omega)]
    have h1 := one_le_extPadicVal_two_add_one hk
    have hmi_le : ((m - i : ℕ) : ℕ∞) ≤ extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞) := by
      calc ((m - i : ℕ) : ℕ∞) ≤ ((1 + (n - 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
        _ = (1 : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
        _ ≤ extPadicVal 2 (k + 1) + ((n - 1 : ℕ) : ℕ∞) := add_le_add_left h1 _
    rw [min_eq_left hmi_le, ENat.toNat_natCast]

/-! ### 3. Theorem 3.6 (`thm:metap=2主結果`) and Main Theorem 1.1 (`thm:metamaintheorem`) -/

/-- **Theorem 3.6(1) & Theorem 1.1(III)(2)** (`arXiv:2512.24546`, `thm:metap=2主結果`):
for $p = 2$, integers $1 \le n < m$, and $k_1, k_2 \in \mathbb{Z}$ satisfying
$k_r^{2^n} \equiv 1 \pmod{2^m}$,
$$\zeta_{G(2, m, n, k_1)} = \zeta_{G(2, m, n, k_2)} \iff
  \bigl(v_2(k_1 + 1) = v_2(k_2 + 1) \le m - n\bigr) \lor
  \bigl(m - n < \min\{v_2(k_1 + 1), v_2(k_2 + 1)\}\bigr).$$ -/
theorem groupZeta_two_eq_iff_of_lt {m n : ℕ} (_hm : 1 ≤ m) (hn : 1 ≤ n) (hnm : n < m)
    {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (2 ^ m)) ^ (2 ^ n) = 1)
    (hk₂ : (k₂ : ZMod (2 ^ m)) ^ (2 ^ n) = 1) :
    groupZeta (SplitMetacyclicPresentation 2 m n k₁) =
      groupZeta (SplitMetacyclicPresentation 2 m n k₂) ↔
      (extPadicVal 2 (k₁ + 1) = extPadicVal 2 (k₂ + 1) ∧
        extPadicVal 2 (k₁ + 1) ≤ ((m - n : ℕ) : ℕ∞)) ∨
      ((m - n : ℕ) : ℕ∞) < min (extPadicVal 2 (k₁ + 1)) (extPadicVal 2 (k₂ + 1)) := by
  have hiff : groupZeta (SplitMetacyclicPresentation 2 m n k₁) =
      groupZeta (SplitMetacyclicPresentation 2 m n k₂) ↔
      ∀ i < m, twoExponentEi m n i k₁ = twoExponentEi m n i k₂ :=
    groupZeta_two_eq_iff_twoExponentEi_eq (by omega) hn hk₁ hk₂
  rw [hiff, lt_min_iff]
  have hk₁_odd : Odd k₁ := odd_of_two_pow_modEq_one (by omega) hk₁
  have hk₂_odd : Odd k₂ := odd_of_two_pow_modEq_one (by omega) hk₂
  have hs₁_ge1 : (1 : ℕ∞) ≤ extPadicVal 2 (k₁ + 1) := one_le_extPadicVal_two_add_one hk₁_odd
  have hs₂_ge1 : (1 : ℕ∞) ≤ extPadicVal 2 (k₂ + 1) := one_le_extPadicVal_two_add_one hk₂_odd
  constructor
  · intro hall
    have hE0 : twoExponentEi m n 0 k₁ = twoExponentEi m n 0 k₂ := hall 0 (by omega)
    by_cases hgt₁ : ((m - n : ℕ) : ℕ∞) < extPadicVal 2 (k₁ + 1)
    · right
      have hE0₁ : twoExponentEi m n 0 k₁ = m := by
        simpa using twoExponentEi_eq_sub_of_sub_lt_s2 (by omega : 0 < m) hn hnm hk₁_odd hgt₁
      refine ⟨hgt₁, ?_⟩
      by_contra hnlt₂
      have hle₂ : extPadicVal 2 (k₂ + 1) ≤ ((m - n : ℕ) : ℕ∞) := not_lt.mp hnlt₂
      rcases eq_or_lt_of_le hs₂_ge1 with hs₂1 | hs₂2
      · have hE0₂ : twoExponentEi m n 0 k₂ = n := by
          rw [twoExponentEi_eq_min_of_s2_eq_one (by omega : 0 < m) hn hk₂_odd hs₂1.symm]
          omega
        omega
      · have h2le₂ : (2 : ℕ∞) ≤ extPadicVal 2 (k₂ + 1) := Order.add_one_le_of_lt hs₂2
        have ⟨_, _, hE0₂_le⟩ := twoExponentE0_of_two_le_s2_le hn hnm hk₂_odd h2le₂ hle₂
        omega
    · left
      have hle₁ : extPadicVal 2 (k₁ + 1) ≤ ((m - n : ℕ) : ℕ∞) := not_lt.mp hgt₁
      have hle₂ : extPadicVal 2 (k₂ + 1) ≤ ((m - n : ℕ) : ℕ∞) := by
        by_contra hgt₂
        have hE0₂ : twoExponentEi m n 0 k₂ = m := by
          simpa using twoExponentEi_eq_sub_of_sub_lt_s2 (by omega : 0 < m) hn hnm hk₂_odd
            (not_le.mp hgt₂)
        rcases eq_or_lt_of_le hs₁_ge1 with hs₁1 | hs₁2
        · have hE0₁ : twoExponentEi m n 0 k₁ = n := by
            rw [twoExponentEi_eq_min_of_s2_eq_one (by omega : 0 < m) hn hk₁_odd hs₁1.symm]
            omega
          omega
        · have h2le₁ : (2 : ℕ∞) ≤ extPadicVal 2 (k₁ + 1) := Order.add_one_le_of_lt hs₁2
          have ⟨_, _, hE0₁_le⟩ := twoExponentE0_of_two_le_s2_le hn hnm hk₁_odd h2le₁ hle₁
          omega
      rcases eq_or_lt_of_le hs₁_ge1 with hs₁1 | hs₁2
      · have hE0₁ : twoExponentEi m n 0 k₁ = n := by
          rw [twoExponentEi_eq_min_of_s2_eq_one (by omega : 0 < m) hn hk₁_odd hs₁1.symm]
          omega
        rcases eq_or_lt_of_le hs₂_ge1 with hs₂1 | hs₂2
        · exact ⟨hs₁1.symm.trans hs₂1, hle₁⟩
        · have h2le₂ : (2 : ℕ∞) ≤ extPadicVal 2 (k₂ + 1) := Order.add_one_le_of_lt hs₂2
          have ⟨_, hE0₂_ge, _⟩ := twoExponentE0_of_two_le_s2_le hn hnm hk₂_odd h2le₂ hle₂
          omega
      · have h2le₁ : (2 : ℕ∞) ≤ extPadicVal 2 (k₁ + 1) := Order.add_one_le_of_lt hs₁2
        have ⟨hE0₁_eq, hE0₁_ge, _⟩ := twoExponentE0_of_two_le_s2_le hn hnm hk₁_odd h2le₁ hle₁
        rcases eq_or_lt_of_le hs₂_ge1 with hs₂1 | hs₂2
        · have hE0₂ : twoExponentEi m n 0 k₂ = n := by
            rw [twoExponentEi_eq_min_of_s2_eq_one (by omega : 0 < m) hn hk₂_odd hs₂1.symm]
            omega
          omega
        · have h2le₂ : (2 : ℕ∞) ≤ extPadicVal 2 (k₂ + 1) := Order.add_one_le_of_lt hs₂2
          have ⟨hE0₂_eq, _, _⟩ := twoExponentE0_of_two_le_s2_le hn hnm hk₂_odd h2le₂ hle₂
          have hfin₁ : extPadicVal 2 (k₁ + 1) ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top (m - n)) hle₁
          have hfin₂ : extPadicVal 2 (k₂ + 1) ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top (m - n)) hle₂
          lift extPadicVal 2 (k₁ + 1) to ℕ using hfin₁ with s₁
          lift extPadicVal 2 (k₂ + 1) to ℕ using hfin₂ with s₂
          rw [← Nat.cast_add, ENat.toNat_natCast] at hE0₁_eq hE0₂_eq
          have hs_eq : s₁ = s₂ := by omega
          exact ⟨congrArg Nat.cast hs_eq, hle₁⟩
  · rintro (⟨hseq, hle₁⟩ | ⟨hgt₁, hgt₂⟩) i hi
    · have hle₂ : extPadicVal 2 (k₂ + 1) ≤ ((m - n : ℕ) : ℕ∞) := hseq ▸ hle₁
      rcases eq_or_lt_of_le hs₁_ge1 with hs₁1 | hs₁2
      · rw [twoExponentEi_eq_min_of_s2_eq_one hi hn hk₁_odd hs₁1.symm,
          twoExponentEi_eq_min_of_s2_eq_one hi hn hk₂_odd (hs₁1.trans hseq).symm]
      · have h2le₁ : (2 : ℕ∞) ≤ extPadicVal 2 (k₁ + 1) := Order.add_one_le_of_lt hs₁2
        have h2le₂ : (2 : ℕ∞) ≤ extPadicVal 2 (k₂ + 1) := hseq ▸ h2le₁
        rw [twoExponentEi_eq_of_two_le_s2_le hi hn hnm hk₁_odd h2le₁ hle₁,
          twoExponentEi_eq_of_two_le_s2_le hi hn hnm hk₂_odd h2le₂ hle₂, hseq]
    · rw [twoExponentEi_eq_sub_of_sub_lt_s2 hi hn hnm hk₁_odd hgt₁,
        twoExponentEi_eq_sub_of_sub_lt_s2 hi hn hnm hk₂_odd hgt₂]

/-- **Theorem 3.6(2) & Theorem 1.1(III)(3)** (`arXiv:2512.24546`, `thm:metap=2主結果`):
for $p = 2$, integers $1 \le m \le n$, and any $k_1, k_2 \in \mathbb{Z}$ satisfying
$k_r^{2^n} \equiv 1 \pmod{2^m}$,
$$\zeta_{G(2, m, n, k_1)} = \zeta_{G(2, m, n, k_2)}.$$ -/
theorem groupZeta_two_eq_of_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n)
    {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (2 ^ m)) ^ (2 ^ n) = 1)
    (hk₂ : (k₂ : ZMod (2 ^ m)) ^ (2 ^ n) = 1) :
    groupZeta (SplitMetacyclicPresentation 2 m n k₁) =
      groupZeta (SplitMetacyclicPresentation 2 m n k₂) := by
  have hiff : groupZeta (SplitMetacyclicPresentation 2 m n k₁) =
      groupZeta (SplitMetacyclicPresentation 2 m n k₂) ↔
      ∀ i < m, twoExponentEi m n i k₁ = twoExponentEi m n i k₂ :=
    groupZeta_two_eq_iff_twoExponentEi_eq hm hn hk₁ hk₂
  rw [hiff]
  intro i hi
  have hk₁_odd : Odd k₁ := odd_of_two_pow_modEq_one hm hk₁
  have hk₂_odd : Odd k₂ := odd_of_two_pow_modEq_one hm hk₂
  rw [twoExponentEi_eq_sub_of_le hi hn hmn hk₁_odd,
    twoExponentEi_eq_sub_of_le hi hn hmn hk₂_odd]

/-- **Main Theorem, Part (I)** (`arXiv:2512.24546`, Section 1, `thm:metamaintheorem`):
for a prime $p$ and integers $m, n \ge 1$, the presentation $G(p, m, n, k)$ defines a valid
finite metacyclic $p$-group of split type (of order $p^{m+n}$, isomorphic to
$(\mathbb{Z}/p^m\mathbb{Z}) \rtimes (\mathbb{Z}/p^n\mathbb{Z})$) if and only if
$k^{p^n} \equiv 1 \pmod{p^m}$. -/
theorem mainTheorem_part1 {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℤ) :
    IsValidSplitPresentation p m n k ↔ (k : ZMod (p ^ m)) ^ (p ^ n) = 1 :=
  isValidSplitPresentation_iff hp hm hn k

/-- **Main Theorem, Part (III)** (`arXiv:2512.24546`, Section 1, `thm:metamaintheorem`):
for a prime $p$, integers $m, n \ge 1$, and $k_1, k_2 \in \mathbb{Z}$ satisfying
$k_r^{p^n} \equiv 1 \pmod{p^m}$, characterizes $\zeta_{G(p, m, n, k_1)} = \zeta_{G(p, m, n, k_2)}$
across all three regimes:
1. $p$ odd: always holds;
2. $p = 2$ and $n < m$: holds iff $v_2(k_1 + 1) = v_2(k_2 + 1) \le m - n$ or
   $\min\{v_2(k_1 + 1), v_2(k_2 + 1)\} > m - n$;
3. $p = 2$ and $n \ge m$: always holds. -/
theorem mainTheorem_part3 {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk₂ : (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    (p ≠ 2 →
      groupZeta (SplitMetacyclicPresentation p m n k₁) =
        groupZeta (SplitMetacyclicPresentation p m n k₂)) ∧
    (p = 2 → n < m →
      (groupZeta (SplitMetacyclicPresentation p m n k₁) =
        groupZeta (SplitMetacyclicPresentation p m n k₂) ↔
        (extPadicVal 2 (k₁ + 1) = extPadicVal 2 (k₂ + 1) ∧
          extPadicVal 2 (k₁ + 1) ≤ ((m - n : ℕ) : ℕ∞)) ∨
        ((m - n : ℕ) : ℕ∞) < min (extPadicVal 2 (k₁ + 1)) (extPadicVal 2 (k₂ + 1)))) ∧
    (p = 2 → m ≤ n →
      groupZeta (SplitMetacyclicPresentation p m n k₁) =
        groupZeta (SplitMetacyclicPresentation p m n k₂)) := by
  refine ⟨fun hp2 ↦ groupZeta_splitMetacyclic_eq_of_odd_prime hp hp2 hm hn hk₁ hk₂, ?_, ?_⟩
  · rintro rfl hnm
    exact groupZeta_two_eq_iff_of_lt hm hn hnm hk₁ hk₂
  · rintro rfl hmn
    exact groupZeta_two_eq_of_le hm hn hmn hk₁ hk₂

/-- **Main Theorem** (`arXiv:2512.24546`, Section 1, Theorem 1.1 `thm:metamaintheorem`):
complete characterization of validity (I), isomorphism (II), and group zeta function equality
(III) for the family $G(p, m, n, k)$ of split metacyclic $p$-groups. -/
theorem mainTheorem {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ k : ℤ, IsValidSplitPresentation p m n k ↔ (k : ZMod (p ^ m)) ^ (p ^ n) = 1) ∧
    (∀ {k₁ k₂ : ℤ},
      (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1 → (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1 →
      (Nonempty (SplitMetacyclicPresentation p m n k₁ ≃* SplitMetacyclicPresentation p m n k₂) ↔
        ∃ v : (ZMod (p ^ n))ˣ,
          (k₂ : ZMod (p ^ m)) = (k₁ : ZMod (p ^ m)) ^ (v : ZMod (p ^ n)).val)) ∧
    (∀ {k₁ k₂ : ℤ},
      (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1 → (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1 →
      (p ≠ 2 →
        groupZeta (SplitMetacyclicPresentation p m n k₁) =
          groupZeta (SplitMetacyclicPresentation p m n k₂)) ∧
      (p = 2 → n < m →
        (groupZeta (SplitMetacyclicPresentation p m n k₁) =
          groupZeta (SplitMetacyclicPresentation p m n k₂) ↔
          (extPadicVal 2 (k₁ + 1) = extPadicVal 2 (k₂ + 1) ∧
            extPadicVal 2 (k₁ + 1) ≤ ((m - n : ℕ) : ℕ∞)) ∨
          ((m - n : ℕ) : ℕ∞) < min (extPadicVal 2 (k₁ + 1)) (extPadicVal 2 (k₂ + 1)))) ∧
      (p = 2 → m ≤ n →
        groupZeta (SplitMetacyclicPresentation p m n k₁) =
          groupZeta (SplitMetacyclicPresentation p m n k₂))) :=
  ⟨mainTheorem_part1 hp hm hn,
   fun hk₁ hk₂ ↦ mainTheorem_part2 hp hm hn hk₁ hk₂,
   fun hk₁ hk₂ ↦ mainTheorem_part3 hp hm hn hk₁ hk₂⟩

end Papers.arxiv_2512_24546
