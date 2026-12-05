module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atanu Manna, Suvra Kanti Chakraborty,
   "Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures",
   arXiv:2510.18907 (v1), https://arxiv.org/abs/2510.18907v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Modular Sequences for Multi-Loop Hridaya Kolam

Formalizes Section 2.1 ("Defining generating sequences") of Manna and Chakraborty,
*Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures*
(`arXiv:2510.18907v1`).

## Main declarations

- `Papers.arxiv_2510_18907.kolamModDot`: 1-indexed dot-level sequence
  $a_k^{(r)} \in \{1, \dots, m\}$ defined by $a_k^{(r)} = (k n + r) \bmod m$ with
  $0 \bmod m$ replaced by $m$.
- `Papers.arxiv_2510_18907.kolamResDot`: 0-indexed residue sequence
  $(k n + r) \bmod m \in \{0, \dots, m - 1\}$.
- `Papers.arxiv_2510_18907.kolamCycleLen`: fundamental cycle length $\ell = m / \gcd(m, n)$.
- `Papers.arxiv_2510_18907.kolamFirstCycle`: truncated first cycle
  $S^{(r)} = [a_0^{(r)}, a_1^{(r)}, \dots, a_{\ell - 1}^{(r)}]$.
- `Papers.arxiv_2510_18907.kolamClosedCycle`: closed cycle
  $[a_0^{(r)}, a_1^{(r)}, \dots, a_{\ell - 1}^{(r)}, a_0^{(r)}]$ terminating upon return to
  $a_0^{(r)}$.
- `Papers.arxiv_2510_18907.kolamModDot_eq_iff`: exact periodicity characterization
  $a_k^{(r)} = a_{k'}^{(r)} \iff \ell \mid (k : \mathbb{Z}) - k'$.

## Source correspondence

- `main.tex`, Section 2.1 (lines 117–137):
  definitions of $a_k^{(r)}$ and $S^{(r)} = [a_0^{(r)}, a_1^{(r)}, \dots, a_t^{(r)}]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_18907

/-- The 0-indexed residue sequence $a_k^{(r)} \equiv k n + r \pmod m$ taking values in
$\{0, 1, \dots, m - 1\}$ when $0 < m$. -/
@[expose] def kolamResDot (m n r k : ℕ) : ℕ :=
  (k * n + r) % m

/-- Unfolding lemma for `kolamResDot`. -/
theorem kolamResDot_def (m n r k : ℕ) :
    kolamResDot m n r k = (k * n + r) % m :=
  rfl

/-- Function-level unfolding lemma for `kolamResDot m n r`. -/
theorem kolamResDot_eq_fun (m n r : ℕ) :
    kolamResDot m n r = fun k => (k * n + r) % m :=
  rfl

/-- The 1-indexed modular dot-level sequence $a_k^{(r)} \in \{1, 2, \dots, m\}$ defined by
setting $a_k^{(r)} = (k n + r) \bmod m$ when $(k n + r) \not\equiv 0 \pmod m$ and
$a_k^{(r)} = m$ when $(k n + r) \equiv 0 \pmod m$. -/
@[expose] def kolamModDot (m n r k : ℕ) : ℕ :=
  if (k * n + r) % m = 0 then m else (k * n + r) % m

/-- Unfolding lemma for `kolamModDot`. -/
theorem kolamModDot_def (m n r k : ℕ) :
    kolamModDot m n r k = if (k * n + r) % m = 0 then m else (k * n + r) % m :=
  rfl

/-- Function-level unfolding lemma for `kolamModDot m n r`. -/
theorem kolamModDot_eq_fun (m n r : ℕ) :
    kolamModDot m n r = fun k => if (k * n + r) % m = 0 then m else (k * n + r) % m :=
  rfl

/-- The fundamental dot-level period $\ell = m / \gcd(m, n)$ of each modular sequence. -/
@[expose] def kolamCycleLen (m n : ℕ) : ℕ :=
  m / Nat.gcd m n

/-- Unfolding lemma for `kolamCycleLen`. -/
theorem kolamCycleLen_def (m n : ℕ) :
    kolamCycleLen m n = m / Nat.gcd m n :=
  rfl

/-- The truncated generating sequence $S^{(r)} = [a_0^{(r)}, a_1^{(r)}, \dots, a_{\ell - 1}^{(r)}]$
of length $\ell = m / \gcd(m, n)$, terminated just before repeating $a_0^{(r)}$. -/
@[expose] def kolamFirstCycle (m n r : ℕ) : List ℕ :=
  (List.range (kolamCycleLen m n)).map (kolamModDot m n r)

/-- Unfolding lemma for `kolamFirstCycle`. -/
theorem kolamFirstCycle_def (m n r : ℕ) :
    kolamFirstCycle m n r = (List.range (kolamCycleLen m n)).map (kolamModDot m n r) :=
  rfl

/-- The closed generating sequence $[a_0^{(r)}, a_1^{(r)}, \dots, a_{\ell - 1}^{(r)}, a_0^{(r)}]$
explicitly recording the return to the initial dot level $a_0^{(r)}$. -/
@[expose] def kolamClosedCycle (m n r : ℕ) : List ℕ :=
  kolamFirstCycle m n r ++ [kolamModDot m n r 0]

/-- Unfolding lemma for `kolamClosedCycle`. -/
theorem kolamClosedCycle_def (m n r : ℕ) :
    kolamClosedCycle m n r = kolamFirstCycle m n r ++ [kolamModDot m n r 0] :=
  rfl

/-! ### Basic bounds and modular congruences -/

/-- Each 0-indexed residue value lies strictly below $m$ whenever $0 < m$. -/
theorem kolamResDot_lt {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamResDot m n r k < m :=
  Nat.mod_lt _ hm

/-- Each 1-indexed dot level satisfies $1 \le a_k^{(r)}$ whenever $0 < m$. -/
theorem one_le_kolamModDot {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    1 ≤ kolamModDot m n r k := by
  rw [kolamModDot_def]
  split_ifs with h0
  · exact hm
  · exact Nat.pos_of_ne_zero h0

/-- Each 1-indexed dot level satisfies $a_k^{(r)} \le m$ whenever $0 < m$. -/
theorem kolamModDot_le {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamModDot m n r k ≤ m := by
  rw [kolamModDot_def]
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Nat.mod_lt _ hm)

/-- Reducing $a_k^{(r)}$ modulo $m$ recovers the 0-indexed residue `(k * n + r) % m`. -/
@[simp]
theorem kolamModDot_mod_self (m n r k : ℕ) :
    kolamModDot m n r k % m = kolamResDot m n r k := by
  rw [kolamModDot_def, kolamResDot_def]
  split_ifs with h0
  · simp [h0]
  · exact Nat.mod_mod _ m

/-- In `ZMod m`, the 1-indexed dot level $a_k^{(r)}$ equals $(k n + r : \mathrm{ZMod}\ m)$. -/
@[simp]
theorem kolamModDot_zmod (m n r k : ℕ) :
    (kolamModDot m n r k : ZMod m) = (k * n + r : ZMod m) := by
  rw [kolamModDot_def]
  split_ifs with h0
  · have hdvd : m ∣ k * n + r := Nat.dvd_of_mod_eq_zero h0
    have hz : ((k * n + r : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz ⊢
    simp [hz]
  · have hcast : ((kolamResDot m n r k : ℕ) : ZMod m) = ((k * n + r : ℕ) : ZMod m) :=
      ZMod.natCast_mod (k * n + r) m
    push_cast at hcast
    exact hcast

/-- Two 1-indexed dot levels $a_k^{(r)}$ and $a_{k'}^{(r)}$ are equal if and only if their
0-indexed residues are equal. -/
theorem kolamModDot_eq_iff_kolamResDot_eq (m n r k k' : ℕ) :
    kolamModDot m n r k = kolamModDot m n r k' ↔
      kolamResDot m n r k = kolamResDot m n r k' := by
  constructor
  · intro h
    have hm := congrArg (· % m) h
    simpa only [kolamModDot_mod_self] using hm
  · intro h
    rw [kolamModDot_def, kolamModDot_def, ← kolamResDot_def, ← kolamResDot_def, h]

/-! ### Cycle length and periodicity -/

/-- For positive $m$, the cycle length $\ell = m / \gcd(m, n)$ is positive. -/
theorem kolamCycleLen_pos {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 < kolamCycleLen m n := by
  rw [kolamCycleLen_def]
  exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm)

/-- Multiplying $\gcd(m, n)$ by $\ell = m / \gcd(m, n)$ recovers $m$. -/
theorem gcd_mul_kolamCycleLen (m n : ℕ) :
    Nat.gcd m n * kolamCycleLen m n = m :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)

/-- Two indices $k, k' \in \mathbb{N}$ yield the same residue in `kolamResDot m n r` if and only if
$\ell = m / \gcd(m, n)$ divides $(k : \mathbb{Z}) - k'$. -/
theorem kolamResDot_eq_iff {m : ℕ} (hm : 0 < m) (n r k k' : ℕ) :
    kolamResDot m n r k = kolamResDot m n r k' ↔
      ((kolamCycleLen m n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) := by
  set d := Nat.gcd m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hm
  set m₁ := m / d
  set n₁ := n / d
  have hm_eq : m = d * m₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = d * n₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hcop : Nat.Coprime m₁ n₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  rw [kolamCycleLen_def, kolamResDot_def, kolamResDot_def, ← Nat.ModEq, ← Int.natCast_modEq_iff]
  rw [Int.modEq_iff_dvd]
  push_cast
  have hsub : ((k' : ℤ) * (n : ℤ) + (r : ℤ)) - ((k : ℤ) * (n : ℤ) + (r : ℤ)) =
      -(((k : ℤ) - (k' : ℤ)) * (n : ℤ)) := by ring
  rw [hsub, dvd_neg, hm_eq, hn_eq]
  push_cast
  have hmul : (d : ℤ) * (m₁ : ℤ) ∣ ((k : ℤ) - (k' : ℤ)) * ((d : ℤ) * (n₁ : ℤ)) ↔
      (m₁ : ℤ) ∣ ((k : ℤ) - (k' : ℤ)) * (n₁ : ℤ) := by
    have hrearr : ((k : ℤ) - (k' : ℤ)) * ((d : ℤ) * (n₁ : ℤ)) =
        (d : ℤ) * (((k : ℤ) - (k' : ℤ)) * (n₁ : ℤ)) := by ring
    rw [hrearr]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hd_pos.ne')
  rw [hmul]
  have hm1_eq : ((d * m₁) / Nat.gcd (d * m₁) (d * n₁) : ℤ) = (m₁ : ℤ) := by
    exact_mod_cast (show (d * m₁) / Nat.gcd (d * m₁) (d * n₁) = m₁ by rw [← hm_eq, ← hn_eq])
  rw [hm1_eq]
  constructor
  · intro hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hcop.dvd_of_dvd_mul_right hd
  · intro hd
    exact dvd_mul_of_dvd_left hd _

/-- Two indices $k, k' \in \mathbb{N}$ yield the same 1-indexed dot level in `kolamModDot m n r`
if and only if $\ell = m / \gcd(m, n)$ divides $(k : \mathbb{Z}) - k'$. -/
theorem kolamModDot_eq_iff {m : ℕ} (hm : 0 < m) (n r k k' : ℕ) :
    kolamModDot m n r k = kolamModDot m n r k' ↔
      ((kolamCycleLen m n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) := by
  rw [kolamModDot_eq_iff_kolamResDot_eq, kolamResDot_eq_iff hm]

/-- Each modular sequence $a_k^{(r)}$ is periodic with period $\ell = m / \gcd(m, n)$. -/
theorem kolamModDot_periodic {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamModDot m n r (k + kolamCycleLen m n) = kolamModDot m n r k := by
  rw [kolamModDot_eq_iff hm]
  refine ⟨1, ?_⟩
  push_cast
  ring

/-- Each 0-indexed residue sequence is periodic with period $\ell = m / \gcd(m, n)$. -/
theorem kolamResDot_periodic {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamResDot m n r (k + kolamCycleLen m n) = kolamResDot m n r k := by
  rw [kolamResDot_eq_iff hm]
  refine ⟨1, ?_⟩
  push_cast
  ring

/-- The length of the truncated generating sequence $S^{(r)}$ equals $\ell = m / \gcd(m, n)$. -/
@[simp]
theorem kolamFirstCycle_length (m n r : ℕ) :
    (kolamFirstCycle m n r).length = kolamCycleLen m n := by
  simp [kolamFirstCycle_def]

/-- The first $\ell = m / \gcd(m, n)$ values $[a_0^{(r)}, \dots, a_{\ell - 1}^{(r)}]$ are
pairwise distinct. -/
theorem kolamFirstCycle_nodup {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    (kolamFirstCycle m n r).Nodup := by
  rw [kolamFirstCycle_def, List.nodup_map_iff_inj_on List.nodup_range]
  intro k hk k' hk' heq
  rw [List.mem_range] at hk hk'
  rw [kolamModDot_eq_iff hm] at heq
  obtain ⟨q, hq⟩ := heq
  set ℓ : ℤ := (kolamCycleLen m n : ℤ)
  have hlt : -ℓ < (k : ℤ) - (k' : ℤ) ∧ (k : ℤ) - (k' : ℤ) < ℓ := by
    constructor <;> omega
  have hq0 : q = 0 := by nlinarith
  subst hq0
  omega

/-- The generating sequence closes at step $\ell = m / \gcd(m, n)$: $a_\ell^{(r)} = a_0^{(r)}$. -/
theorem kolamFirstCycle_closes {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    kolamModDot m n r (kolamCycleLen m n) = kolamModDot m n r 0 := by
  simpa using kolamModDot_periodic hm n r 0

end Papers.arxiv_2510_18907
