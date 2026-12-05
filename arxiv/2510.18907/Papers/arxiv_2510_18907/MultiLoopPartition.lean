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

public import Papers.arxiv_2510_18907.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Loop Partition of Dot Levels via Modular Sequences

Formalizes Section 2.2 (Proposition 1 and Remarks 1–2) together with Examples 1 and 2 of Section 2.1
from Manna and Chakraborty, *Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime
Dot--Arm Structures* (`arXiv:2510.18907v1`).

## Main declarations

- `Papers.arxiv_2510_18907.kolamResOrbit`: finite set of 0-indexed residues in
  $\{0, \dots, m - 1\}$ visited by sequence $a_k^{(r)}$.
- `Papers.arxiv_2510_18907.kolamModOrbit`: finite set of 1-indexed dot levels in
  $\{1, \dots, m\}$ visited by sequence $a_k^{(r)}$.
- `Papers.arxiv_2510_18907.prop1_residue_partition`: Proposition 1 on $\{0, 1, \dots, m - 1\}$,
  showing the $d = \gcd(m, n)$ modular sequences are pairwise disjoint, each of size $m / d$,
  and partition $\{0, 1, \dots, m - 1\}$.
- `Papers.arxiv_2510_18907.prop1_dotLevel_partition`: Proposition 1 on 1-indexed dot levels
  $\{1, 2, \dots, m\}$.
- `Papers.arxiv_2510_18907.prop1_disjoint_loop_count`: exact count $d = \gcd(m, n)$ of distinct
  disjoint dot-level orbits.
- `Papers.arxiv_2510_18907.remark1_not_divides_nondegenerate` and
  `Papers.arxiv_2510_18907.remark2_divides_degenerate`: non-degeneracy ($m \nmid n$) versus
  constant-level degeneracy ($m \mid n$).
- `Papers.arxiv_2510_18907.example1_m4_n6` and `Papers.arxiv_2510_18907.example2_m6_n4`:
  exact cycle decompositions for $(m, n) = (4, 6)$ and $(m, n) = (6, 4)$.

## Source correspondence

- `main.tex`, Example 1 (lines 139–170), Example 2 (lines 172–201),
  Proposition 1 (lines 208–269), Remark 1 (lines 287–289), Remark 2 (lines 290–292).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_18907

/-- The finite set of 0-indexed residues $\{a_k^{(r)} \bmod m : 0 \le k < \ell\}$ visited by
residue class $r$. -/
def kolamResOrbit (m n r : ℕ) : Finset ℕ :=
  (Finset.range (kolamCycleLen m n)).image (kolamResDot m n r)

/-- Unfolding lemma for `kolamResOrbit`. -/
theorem kolamResOrbit_def (m n r : ℕ) :
    kolamResOrbit m n r = (Finset.range (kolamCycleLen m n)).image (kolamResDot m n r) := by
  unfold kolamResOrbit
  rfl

/-- The finite set of 1-indexed vertical dot levels $\{a_k^{(r)} : 0 \le k < \ell\} \subseteq
\{1, \dots, m\}$ visited by residue class $r$. -/
def kolamModOrbit (m n r : ℕ) : Finset ℕ :=
  (Finset.range (kolamCycleLen m n)).image (kolamModDot m n r)

/-- Unfolding lemma for `kolamModOrbit`. -/
theorem kolamModOrbit_def (m n r : ℕ) :
    kolamModOrbit m n r = (Finset.range (kolamCycleLen m n)).image (kolamModDot m n r) := by
  unfold kolamModOrbit
  rfl

/-! ### Orbit membership, residue congruence modulo $\gcd(m, n)$, and disjointness -/

/-- Every term `kolamResDot m n r k` ($k \in \mathbb{N}$) belongs to `kolamResOrbit m n r`. -/
theorem kolamResDot_mem_kolamResOrbit {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamResDot m n r k ∈ kolamResOrbit m n r := by
  rw [kolamResOrbit_def, Finset.mem_image]
  refine ⟨k % kolamCycleLen m n, Finset.mem_range.mpr (Nat.mod_lt k (kolamCycleLen_pos hm n)), ?_⟩
  rw [kolamResDot_eq_iff hm]
  refine ⟨-(k / kolamCycleLen m n : ℤ), ?_⟩
  have h := Nat.div_add_mod k (kolamCycleLen m n)
  zify [Nat.mod_le k (kolamCycleLen m n)] at h ⊢
  linarith

/-- Every term `kolamModDot m n r k` ($k \in \mathbb{N}$) belongs to `kolamModOrbit m n r`. -/
theorem kolamModDot_mem_kolamModOrbit {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamModDot m n r k ∈ kolamModOrbit m n r := by
  rw [kolamModOrbit_def, Finset.mem_image]
  refine ⟨k % kolamCycleLen m n, Finset.mem_range.mpr (Nat.mod_lt k (kolamCycleLen_pos hm n)), ?_⟩
  rw [kolamModDot_eq_iff hm]
  refine ⟨-(k / kolamCycleLen m n : ℤ), ?_⟩
  have h := Nat.div_add_mod k (kolamCycleLen m n)
  zify [Nat.mod_le k (kolamCycleLen m n)] at h ⊢
  linarith

/-- Every residue $a_k^{(r)} \bmod m$ is congruent to $r$ modulo $d = \gcd(m, n)$. -/
theorem kolamResDot_mod_gcd (m n r k : ℕ) :
    kolamResDot m n r k % Nat.gcd m n = r % Nat.gcd m n := by
  rw [kolamResDot_def, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m n)]
  obtain ⟨n₁, hn₁⟩ := Nat.gcd_dvd_right m n
  have hmul : k * n + r = Nat.gcd m n * (k * n₁) + r := by
    conv_lhs => rw [hn₁]
    ring
  rw [hmul, Nat.mul_add_mod]

/-- Every 1-indexed dot level $a_k^{(r)}$ is congruent to $r$ modulo $d = \gcd(m, n)$. -/
theorem kolamModDot_mod_gcd (m n r k : ℕ) :
    kolamModDot m n r k % Nat.gcd m n = r % Nat.gcd m n := by
  rw [← Nat.mod_mod_of_dvd (kolamModDot m n r k) (Nat.gcd_dvd_left m n), kolamModDot_mod_self]
  exact kolamResDot_mod_gcd m n r k

/-- Distinct residue classes $r_1 \ne r_2 \in \{0, \dots, \gcd(m, n) - 1\}$ generate pairwise
disjoint 0-indexed residue orbits. -/
theorem kolamResOrbit_disjoint (m n : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < Nat.gcd m n) (hr₂ : r₂ < Nat.gcd m n) (hne : r₁ ≠ r₂) :
    Disjoint (kolamResOrbit m n r₁) (kolamResOrbit m n r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [kolamResOrbit_def, Finset.mem_image] at hx₁ hx₂
  obtain ⟨k₁, _, rfl⟩ := hx₁
  obtain ⟨k₂, _, hk₂⟩ := hx₂
  have hmod := congrArg (· % Nat.gcd m n) hk₂
  rw [kolamResDot_mod_gcd, kolamResDot_mod_gcd, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  exact hne hmod.symm

/-- Distinct residue classes $r_1 \ne r_2 \in \{0, \dots, \gcd(m, n) - 1\}$ generate pairwise
disjoint 1-indexed dot-level orbits. -/
theorem kolamModOrbit_disjoint (m n : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < Nat.gcd m n) (hr₂ : r₂ < Nat.gcd m n) (hne : r₁ ≠ r₂) :
    Disjoint (kolamModOrbit m n r₁) (kolamModOrbit m n r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [kolamModOrbit_def, Finset.mem_image] at hx₁ hx₂
  obtain ⟨k₁, _, rfl⟩ := hx₁
  obtain ⟨k₂, _, hk₂⟩ := hx₂
  have hmod := congrArg (· % Nat.gcd m n) hk₂
  rw [kolamModDot_mod_gcd, kolamModDot_mod_gcd, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  exact hne hmod.symm

/-- Each 0-indexed residue orbit `kolamResOrbit m n r` has exact cardinality
$\ell = m / \gcd(m, n)$. -/
theorem card_kolamResOrbit {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    (kolamResOrbit m n r).card = kolamCycleLen m n := by
  rw [kolamResOrbit_def, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro k hk k' hk' heq
    rw [Finset.coe_range, Set.mem_Iio] at hk hk'
    rw [kolamResDot_eq_iff hm] at heq
    obtain ⟨q, hq⟩ := heq
    set ℓ : ℤ := (kolamCycleLen m n : ℤ)
    have hlt : -ℓ < (k : ℤ) - (k' : ℤ) ∧ (k : ℤ) - (k' : ℤ) < ℓ := by
      constructor <;> omega
    have hq0 : q = 0 := by nlinarith
    subst hq0
    omega

/-- Each 1-indexed dot-level orbit `kolamModOrbit m n r` has exact cardinality
$\ell = m / \gcd(m, n)$. -/
theorem card_kolamModOrbit {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    (kolamModOrbit m n r).card = kolamCycleLen m n := by
  rw [kolamModOrbit_def, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro k hk k' hk' heq
    rw [Finset.coe_range, Set.mem_Iio] at hk hk'
    rw [kolamModDot_eq_iff hm] at heq
    obtain ⟨q, hq⟩ := heq
    set ℓ : ℤ := (kolamCycleLen m n : ℤ)
    have hlt : -ℓ < (k : ℤ) - (k' : ℤ) ∧ (k : ℤ) - (k' : ℤ) < ℓ := by
      constructor <;> omega
    have hq0 : q = 0 := by nlinarith
    subst hq0
    omega

/-! ### Proposition 1: Partition of dot levels into $d = \gcd(m, n)$ disjoint loops -/

/-- **Proposition 1 (0-indexed residue partition)**: For positive $m$ and $n$ (in particular when
$d = \gcd(m, n) > 1$), the $d$ modular sequences indexed by $r \in \{0, 1, \dots, d - 1\}$ divide
$\{0, 1, \dots, m - 1\}$ into $d$ pairwise disjoint orbits each of cardinality $m / d$. -/
theorem prop1_residue_partition {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∀ r₁ ∈ Finset.range (Nat.gcd m n), ∀ r₂ ∈ Finset.range (Nat.gcd m n),
      r₁ ≠ r₂ → Disjoint (kolamResOrbit m n r₁) (kolamResOrbit m n r₂)) ∧
    (∀ r ∈ Finset.range (Nat.gcd m n), (kolamResOrbit m n r).card = m / Nat.gcd m n) ∧
    (Finset.range (Nat.gcd m n)).biUnion (kolamResOrbit m n) = Finset.range m := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    exact kolamResOrbit_disjoint m n (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
  · intro r _
    rw [card_kolamResOrbit hm, kolamCycleLen_def]
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨r, _, hxr⟩ := hx
      rw [kolamResOrbit_def, Finset.mem_image] at hxr
      obtain ⟨k, _, rfl⟩ := hxr
      exact Finset.mem_range.mpr (kolamResDot_lt hm n r k)
    · have hdisj : Set.PairwiseDisjoint ↑(Finset.range (Nat.gcd m n)) (kolamResOrbit m n) := by
        intro r₁ hr₁ r₂ hr₂ hne
        exact kolamResOrbit_disjoint m n
          (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
      rw [Finset.card_biUnion hdisj]
      simp only [card_kolamResOrbit hm, Finset.sum_const, Finset.card_range, smul_eq_mul,
        gcd_mul_kolamCycleLen, le_rfl]

/-- **Proposition 1 (1-indexed vertical dot-level partition)**: For positive $m$ and $n$ (in
particular when $d = \gcd(m, n) > 1$), the $d$ modular sequences divide the vertical dot levels
$\{1, 2, \dots, m\}$ into $d$ pairwise disjoint orbits each of cardinality $m / d$. -/
theorem prop1_dotLevel_partition {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∀ r₁ ∈ Finset.range (Nat.gcd m n), ∀ r₂ ∈ Finset.range (Nat.gcd m n),
      r₁ ≠ r₂ → Disjoint (kolamModOrbit m n r₁) (kolamModOrbit m n r₂)) ∧
    (∀ r ∈ Finset.range (Nat.gcd m n), (kolamModOrbit m n r).card = m / Nat.gcd m n) ∧
    (Finset.range (Nat.gcd m n)).biUnion (kolamModOrbit m n) = Finset.Icc 1 m := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hne
    exact kolamModOrbit_disjoint m n (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
  · intro r _
    rw [card_kolamModOrbit hm, kolamCycleLen_def]
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨r, _, hxr⟩ := hx
      rw [kolamModOrbit_def, Finset.mem_image] at hxr
      obtain ⟨k, _, rfl⟩ := hxr
      exact Finset.mem_Icc.mpr ⟨one_le_kolamModDot hm n r k, kolamModDot_le hm n r k⟩
    · have hdisj : Set.PairwiseDisjoint ↑(Finset.range (Nat.gcd m n)) (kolamModOrbit m n) := by
        intro r₁ hr₁ r₂ hr₂ hne
        exact kolamModOrbit_disjoint m n
          (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
      rw [Finset.card_biUnion hdisj]
      simp only [card_kolamModOrbit hm, Finset.sum_const, Finset.card_range, smul_eq_mul,
        gcd_mul_kolamCycleLen, Nat.card_Icc, Nat.add_sub_cancel, le_rfl]

/-- **Proposition 1 (Number of disjoint loops)**: The total number of distinct disjoint dot-level
loops produced by $r \in \{0, 1, \dots, \gcd(m, n) - 1\}$ equals $d = \gcd(m, n)$. -/
theorem prop1_disjoint_loop_count {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((Finset.range (Nat.gcd m n)).image (kolamModOrbit m n)).card = Nat.gcd m n := by
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hdisj := kolamModOrbit_disjoint m n
      (Finset.mem_coe.mp hr₁ |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hr₂ |> Finset.mem_range.mp) hne
    rw [heq, disjoint_self] at hdisj
    have hcard := congrArg Finset.card hdisj
    simp only [card_kolamModOrbit hm, Finset.bot_eq_empty, Finset.card_empty] at hcard
    exact (kolamCycleLen_pos hm n).ne' hcard

/-! ### Remarks 1 and 2: Non-degeneracy ($m \nmid n$) vs. constant-level degeneracy ($m \mid n$) -/

/-- **Remark 2 (Degenerate case $m \mid n$)**: When $0 < m$ and $m \mid n$, we have
$\gcd(m, n) = m$ and $\ell = 1$, so every generating sequence $a_k^{(r)}$ stays fixed at
a single constant vertical dot level for all $k \in \mathbb{N}$. -/
theorem remark2_divides_degenerate {m n : ℕ} (hm : 0 < m) (hdvd : m ∣ n) :
    Nat.gcd m n = m ∧
    kolamCycleLen m n = 1 ∧
    ∀ r k : ℕ, kolamModDot m n r k = kolamModDot m n r 0 := by
  have hgcd : Nat.gcd m n = m := Nat.gcd_eq_left hdvd
  have hℓ : kolamCycleLen m n = 1 := by
    rw [kolamCycleLen_def, hgcd, Nat.div_self hm]
  refine ⟨hgcd, hℓ, ?_⟩
  intro r k
  rw [kolamModDot_eq_iff hm, hℓ]
  exact one_dvd _

/-- **Remark 1 (Non-degenerate multi-loop regime)**: When $0 < m$ and $m \nmid n$, each cycle has
period $\ell = m / \gcd(m, n) \ge 2$ and consecutive steps strictly change vertical dot levels
($a_{k + 1}^{(r)} \ne a_k^{(r)}$ for all $k$). -/
theorem remark1_not_divides_nondegenerate {m n : ℕ} (hm : 0 < m) (hndvd : ¬ m ∣ n) :
    2 ≤ kolamCycleLen m n ∧
    ∀ r k : ℕ, kolamModDot m n r (k + 1) ≠ kolamModDot m n r k := by
  have hℓ_pos : 0 < kolamCycleLen m n := kolamCycleLen_pos hm n
  have hℓ_ne1 : kolamCycleLen m n ≠ 1 := by
    intro h1
    have hm_eq : m = Nat.gcd m n := by
      have hmul := gcd_mul_kolamCycleLen m n
      rw [h1, mul_one] at hmul
      exact hmul.symm
    have hdvd : m ∣ n := by
      rw [hm_eq]
      exact Nat.gcd_dvd_right m n
    exact hndvd hdvd
  have hℓ_ge2 : 2 ≤ kolamCycleLen m n := by omega
  refine ⟨hℓ_ge2, ?_⟩
  intro r k heq
  rw [kolamModDot_eq_iff hm] at heq
  have hsub : ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by push_cast; ring
  rw [hsub, Int.ofNat_dvd_left] at heq
  have hle := Nat.le_of_dvd zero_lt_one heq
  omega

/-! ### Examples 1 and 2 (Section 2.1) -/

/-- **Example 1**: For $(m, n) = (4, 6)$, $\gcd(4, 6) = 2$, $S^{(0)} = [4, 2]$ (closed cycle
$[4, 2, 4]$), $S^{(1)} = [1, 3]$ (closed cycle $[1, 3, 1]$), and the two dot-level orbits
$\{4, 2\}$ and $\{1, 3\}$ partition $\{1, 2, 3, 4\}$. -/
theorem example1_m4_n6 :
    Nat.gcd 4 6 = 2 ∧
    kolamFirstCycle 4 6 0 = [4, 2] ∧
    kolamClosedCycle 4 6 0 = [4, 2, 4] ∧
    kolamFirstCycle 4 6 1 = [1, 3] ∧
    kolamClosedCycle 4 6 1 = [1, 3, 1] ∧
    Disjoint (kolamModOrbit 4 6 0) (kolamModOrbit 4 6 1) ∧
    kolamModOrbit 4 6 0 ∪ kolamModOrbit 4 6 1 = Finset.Icc 1 4 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide
  · simp only [kolamClosedCycle_def, kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]
    decide
  · simp only [kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide
  · simp only [kolamClosedCycle_def, kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]
    decide
  · exact kolamModOrbit_disjoint 4 6 (by decide) (by decide) (by decide)
  · simp only [kolamModOrbit_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide

/-- **Example 2**: For $(m, n) = (6, 4)$, $\gcd(6, 4) = 2$, $S^{(0)} = [6, 4, 2]$ (closed cycle
$[6, 4, 2, 6]$), $S^{(1)} = [1, 5, 3]$ (closed cycle $[1, 5, 3, 1]$), and the two dot-level orbits
$\{6, 4, 2\}$ and $\{1, 5, 3\}$ partition $\{1, 2, 3, 4, 5, 6\}$. -/
theorem example2_m6_n4 :
    Nat.gcd 6 4 = 2 ∧
    kolamFirstCycle 6 4 0 = [6, 4, 2] ∧
    kolamClosedCycle 6 4 0 = [6, 4, 2, 6] ∧
    kolamFirstCycle 6 4 1 = [1, 5, 3] ∧
    kolamClosedCycle 6 4 1 = [1, 5, 3, 1] ∧
    Disjoint (kolamModOrbit 6 4 0) (kolamModOrbit 6 4 1) ∧
    kolamModOrbit 6 4 0 ∪ kolamModOrbit 6 4 1 = Finset.Icc 1 6 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide
  · simp only [kolamClosedCycle_def, kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]
    decide
  · simp only [kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide
  · simp only [kolamClosedCycle_def, kolamFirstCycle_def, kolamCycleLen_def, kolamModDot_eq_fun]
    decide
  · exact kolamModOrbit_disjoint 6 4 (by decide) (by decide) (by decide)
  · simp only [kolamModOrbit_def, kolamCycleLen_def, kolamModDot_eq_fun]; decide

end Papers.arxiv_2510_18907
