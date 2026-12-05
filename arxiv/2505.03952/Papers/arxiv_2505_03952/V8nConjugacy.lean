module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_03952.CayleySumGraph
public import Papers.arxiv_2505_03952.V8nStructure

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Conjugacy Classes and Normal Subsets of $V_{8n}$

This module develops element commutation identities, explicit conjugation formulas, conjugacy
classes, and the canonical normal subsets $Y_1, Y_2, X_0, Z, Z'$ of $V_{8n}$ under standard Lean
axioms (`arXiv:2505.03952v1`), building on `V8nStructure` and `CayleySumGraph`:

* **Element commutation identities** (`v8nB_zpow_mul_v8nA_zpow`, `v8nA_zpow_mul_v8nB_zpow_comm`):
  the four parity cases expressing $a^i b^j$ as a product $b^{\pm j} a^{\pm i}$.
* **Conjugation formulas and conjugacy classes** (`v8nElem_conj`, `conjClassV8n`,
  `isNormalSubset_iff_conjClassV8n_subset`): exact conjugation action on normal-form elements and
  explicit computation of every conjugacy class in $V_{8n}$ for odd $n$.
* **Canonical normal subsets and partition** (`v8nY1`, `v8nY2`, `v8nX0`, `v8nZ`, `v8nZPrime`,
  `v8nGroup_partition`): membership, disjointness, normality (`IsNormalSubset`), and cardinalities.

## Main declarations

* `Papers.arxiv_2505_03952.v8nA_zpow_mul_v8nB_zpow_comm`: four-case commutation formula.
* `Papers.arxiv_2505_03952.conjClassV8n`,
  `Papers.arxiv_2505_03952.isNormalSubset_iff_conjClassV8n_subset`: conjugacy classes and
  conjugacy-class characterization of normal subsets.
* `Papers.arxiv_2505_03952.v8nY1`, `Papers.arxiv_2505_03952.v8nY2`,
  `Papers.arxiv_2505_03952.v8nX0`, `Papers.arxiv_2505_03952.v8nZ`,
  `Papers.arxiv_2505_03952.v8nZPrime`: canonical normal subsets of $V_{8n}$.
* `Papers.arxiv_2505_03952.natCard_v8nY1`, `Papers.arxiv_2505_03952.natCard_v8nY2`,
  `Papers.arxiv_2505_03952.natCard_v8nZ`, `Papers.arxiv_2505_03952.natCard_v8nX0`,
  `Papers.arxiv_2505_03952.natCard_v8nZPrime`: cardinalities of canonical normal subsets.

## Source correspondence

* Section 3 (`main.tex`, lines 365–385, Examples 11–12): normal
  sets $X, Y_1, Y_2, Z, Z'$ of $V_{8n}$ for odd $n$.
* Section 4 Appendix (`main.tex`, lines 470–506): element
  commutation laws and conjugacy classes of $V_{8n}$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952
private theorem mod4_cases' (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem mod2_cases' (q : ZMod 2) : q = 0 ∨ q = 1 := by
  rcases q with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

private theorem exists_v8nElem (n : ℕ) (g : V8nGroup n) :
    ∃ (u : ZMod (2 * n)) (v : ZMod 4), g = v8nElem n u v :=
  v8nGroup_cases (P := fun g => ∃ u v, g = v8nElem n u v) (fun u v => ⟨u, v, rfl⟩) g

/-! ### Commutation identities between $a^i$ and $b^j$ -/

/-- Normal form for the product $b^j a^i$ in $V_{8n}$. -/
theorem v8nB_zpow_mul_v8nA_zpow (n : ℕ) (i j : ℤ) :
    v8nB n ^ j * v8nA n ^ i =
      v8nElem n (v8nSign (j : ZMod 2) (i : ZMod (2 * n)))
        ((j : ZMod 4) + v8nHalfTurn ((j : ZMod 2) * (i : ZMod 2))) := by
  rw [v8nB_zpow, v8nA_zpow, v8nElem_mul]
  simp

/-- The four-case commutation relation for $a^i b^j$ in $V_{8n}$:
* $i$ odd, $j$ even $\implies a^i b^j = b^{-j} a^i$;
* $i$ odd, $j$ odd $\implies a^i b^j = b^{-j} a^{-i}$;
* $i$ even, $j$ even $\implies a^i b^j = b^j a^i$;
* $i$ even, $j$ odd $\implies a^i b^j = b^j a^{-i}$. -/
theorem v8nA_zpow_mul_v8nB_zpow_comm (n : ℕ) (i j : ℤ) :
    v8nA n ^ i * v8nB n ^ j =
      if Odd i ∧ Even j then v8nB n ^ (-j) * v8nA n ^ i
      else if Odd i ∧ Odd j then v8nB n ^ (-j) * v8nA n ^ (-i)
      else if Even i ∧ Even j then v8nB n ^ j * v8nA n ^ i
      else v8nB n ^ j * v8nA n ^ (-i) := by
  have hi_iff : (i : ZMod 2) = 1 ↔ Odd i := ZMod.intCast_eq_one_iff_odd
  have hj_iff : (j : ZMod 2) = 1 ↔ Odd j := ZMod.intCast_eq_one_iff_odd
  have h0_of_even : ∀ k : ℤ, Even k → (k : ZMod 2) = 0 := by
    rintro k ⟨m, rfl⟩; simp [CharTwo.add_self_eq_zero]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨hi_odd, hj_even⟩
    have hi1 : (i : ZMod 2) = 1 := hi_iff.mpr hi_odd
    have hj0 : (j : ZMod 2) = 0 := h0_of_even j hj_even
    rw [v8nA_zpow_mul_v8nB_zpow, v8nB_zpow_mul_v8nA_zpow, v8nElem_inj]
    have hj4 : v8nMod4Parity (j : ZMod 4) = 0 := by rw [v8nMod4Parity_intCast, hj0]
    rcases (v8nMod4Parity_eq_zero_iff (j : ZMod 4)).mp hj4 with hj_eq | hj_eq
    · simp [Int.cast_neg, hj0, hi1, hj_eq]
    · simp only [Int.cast_neg, hj0, ZMod.neg_eq_self_mod_two, v8nSign_zero, zero_mul,
        v8nHalfTurn_zero, add_zero, hj_eq, true_and]
      decide
  · rcases h2 with ⟨hi_odd, hj_odd⟩
    have hi1 : (i : ZMod 2) = 1 := hi_iff.mpr hi_odd
    have hj1 : (j : ZMod 2) = 1 := hj_iff.mpr hj_odd
    rw [v8nA_zpow_mul_v8nB_zpow, v8nB_zpow_mul_v8nA_zpow, v8nElem_inj]
    have hj4 : v8nMod4Parity (j : ZMod 4) = 1 := by rw [v8nMod4Parity_intCast, hj1]
    rcases (v8nMod4Parity_eq_one_iff (j : ZMod 4)).mp hj4 with hj_eq | hj_eq <;>
      simp only [Int.cast_neg, hj1, hi1, ZMod.neg_eq_self_mod_two, v8nSign_one, neg_neg,
        mul_one, v8nHalfTurn_one, hj_eq, true_and] <;>
      decide
  · rcases h3 with ⟨hi_even, hj_even⟩
    have hi0 : (i : ZMod 2) = 0 := h0_of_even i hi_even
    have hj0 : (j : ZMod 2) = 0 := h0_of_even j hj_even
    rw [v8nA_zpow_mul_v8nB_zpow, v8nB_zpow_mul_v8nA_zpow, v8nElem_inj]
    simp [hi0, hj0]
  · have hi_even : Even i := by
      rcases Int.even_or_odd i with he | ho
      · exact he
      · exfalso
        rcases Int.even_or_odd j with hje | hjo
        · exact h1 ⟨ho, hje⟩
        · exact h2 ⟨ho, hjo⟩
    have hj_odd : Odd j := by
      rcases Int.even_or_odd j with hje | hjo
      · exact absurd ⟨hi_even, hje⟩ h3
      · exact hjo
    have hi0 : (i : ZMod 2) = 0 := h0_of_even i hi_even
    have hj1 : (j : ZMod 2) = 1 := hj_iff.mpr hj_odd
    rw [v8nA_zpow_mul_v8nB_zpow, v8nB_zpow_mul_v8nA_zpow, v8nElem_inj]
    simp [Int.cast_neg, hi0, hj1]

/-! ### Conjugation action and conjugacy classes of $V_{8n}$ -/

/-- Exact conjugation formula `(v8nElem n u v)⁻¹ * v8nElem n i j * v8nElem n u v` in
`V8nGroup n`. -/
theorem v8nElem_conj (n : ℕ) (u i : ZMod (2 * n)) (v j : ZMod 4) :
    (v8nElem n u v)⁻¹ * v8nElem n i j * v8nElem n u v =
      v8nElem n
        (v8nSign (v8nMod4Parity v) (i + (-1 + v8nSign (v8nMod4Parity j) 1) * u))
        (j + v8nHalfTurn (v8nMod4Parity v * v8nParity n i +
          v8nMod4Parity j * v8nParity n u)) := by
  have hpar_inv : v8nMod4Parity (-v + v8nHalfTurn (v8nMod4Parity v * v8nParity n u)) =
      v8nMod4Parity v := by
    rw [v8nMod4Parity_add, v8nMod4Parity_neg, v8nMod4Parity_v8nHalfTurn, add_zero]
  have hpar_mid : v8nMod4Parity
      (-v + v8nHalfTurn (v8nMod4Parity v * v8nParity n u) + j +
        v8nHalfTurn (v8nMod4Parity v * v8nParity n i)) =
      v8nMod4Parity v + v8nMod4Parity j := by
    rw [v8nMod4Parity_add, v8nMod4Parity_v8nHalfTurn, add_zero, v8nMod4Parity_add, hpar_inv]
  rw [v8nElem_inv, v8nElem_mul, v8nElem_mul, v8nElem_inj]
  constructor
  · rw [hpar_inv, hpar_mid]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;>
      rcases mod2_cases' (v8nMod4Parity j) with hj | hj <;>
      simp only [hv, hj, v8nSign_zero, v8nSign_one, CharTwo.add_self_eq_zero,
        add_zero, zero_add] <;>
      ring
  · rw [hpar_inv, hpar_mid, add_mul, v8nHalfTurn_add, v8nHalfTurn_add]
    have h2v : v8nHalfTurn (v8nMod4Parity v * v8nParity n u) +
        v8nHalfTurn (v8nMod4Parity v * v8nParity n u) = 0 := by
      rw [← v8nHalfTurn_add, CharTwo.add_self_eq_zero, v8nHalfTurn_zero]
    calc
      -v + v8nHalfTurn (v8nMod4Parity v * v8nParity n u) + j +
          v8nHalfTurn (v8nMod4Parity v * v8nParity n i) + v +
          (v8nHalfTurn (v8nMod4Parity v * v8nParity n u) +
            v8nHalfTurn (v8nMod4Parity j * v8nParity n u))
        = (-v + v) + j + (v8nHalfTurn (v8nMod4Parity v * v8nParity n u) +
            v8nHalfTurn (v8nMod4Parity v * v8nParity n u)) +
            (v8nHalfTurn (v8nMod4Parity v * v8nParity n i) +
              v8nHalfTurn (v8nMod4Parity j * v8nParity n u)) := by ring
      _ = j + (v8nHalfTurn (v8nMod4Parity v * v8nParity n i) +
            v8nHalfTurn (v8nMod4Parity j * v8nParity n u)) := by
          rw [neg_add_cancel, zero_add, h2v, add_zero]

/-- The conjugacy class `{g⁻¹ * x * g | g : V8nGroup n}` of `x` in `V8nGroup n`. -/
def conjClassV8n {n : ℕ} (x : V8nGroup n) : Set (V8nGroup n) :=
  {y | ∃ g : V8nGroup n, g⁻¹ * x * g = y}

/-- Unfolding definition of `conjClassV8n`. -/
theorem conjClassV8n_def {n : ℕ} (x : V8nGroup n) :
    conjClassV8n x = {y | ∃ g : V8nGroup n, g⁻¹ * x * g = y} := by rfl

/-- Membership characterization for `conjClassV8n`. -/
@[simp]
theorem mem_conjClassV8n_iff {n : ℕ} {x y : V8nGroup n} :
    y ∈ conjClassV8n x ↔ ∃ g : V8nGroup n, g⁻¹ * x * g = y := by rfl

/-- Every element lies in its own conjugacy class. -/
theorem self_mem_conjClassV8n {n : ℕ} (x : V8nGroup n) : x ∈ conjClassV8n x :=
  ⟨1, by simp⟩

/-- Every conjugacy class in `V8nGroup n` is a normal subset. -/
theorem isNormalSubset_conjClassV8n {n : ℕ} (x : V8nGroup n) :
    IsNormalSubset (conjClassV8n x) := by
  rw [isNormalSubset_iff]
  rintro g _ ⟨h, rfl⟩
  exact ⟨h * g, by group⟩

/-- A subset of $V_{8n}$ is normal if and only if it contains the conjugacy class of each of its
elements. -/
theorem isNormalSubset_iff_conjClassV8n_subset {n : ℕ} {X : Set (V8nGroup n)} :
    IsNormalSubset X ↔ ∀ x ∈ X, conjClassV8n x ⊆ X := by
  rw [isNormalSubset_iff]
  refine ⟨?_, fun h g x hx => h x hx ⟨g, rfl⟩⟩
  rintro hX x hx _ ⟨g, rfl⟩
  exact hX g x hx

/-- Conjugacy class of the identity element `1` in `V8nGroup n`. -/
theorem conjClassV8n_one (n : ℕ) : conjClassV8n (1 : V8nGroup n) = {1} := by
  ext y; simp [eq_comm]

/-- Conjugacy class of the central involution `b^2` in `V8nGroup n`. -/
theorem conjClassV8n_b_sq (n : ℕ) :
    conjClassV8n (v8nElem n 0 2) = {v8nElem n 0 2} := by
  ext y; constructor
  · rintro ⟨g, rfl⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj]; simp
  · rintro rfl; exact self_mem_conjClassV8n _

/-- Conjugacy class of `a^i` for even `i` in `V8nGroup n`. -/
theorem conjClassV8n_even_a_zero (n : ℕ) {i : ZMod (2 * n)} (hi : v8nParity n i = 0) :
    conjClassV8n (v8nElem n i 0) = {v8nElem n i 0, v8nElem n (-i) 0} := by
  ext y; constructor
  · rintro ⟨g, rfl⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hi]
  · rintro (rfl | rfl)
    · exact self_mem_conjClassV8n _
    · refine ⟨v8nElem n 0 1, ?_⟩; rw [v8nElem_conj]; simp [hi]

/-- Conjugacy class of `a^i b^2` for even `i` in `V8nGroup n`. -/
theorem conjClassV8n_even_a_two (n : ℕ) {i : ZMod (2 * n)} (hi : v8nParity n i = 0) :
    conjClassV8n (v8nElem n i 2) = {v8nElem n i 2, v8nElem n (-i) 2} := by
  ext y; constructor
  · rintro ⟨g, rfl⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hi]
  · rintro (rfl | rfl)
    · exact self_mem_conjClassV8n _
    · refine ⟨v8nElem n 0 1, ?_⟩; rw [v8nElem_conj]; simp [hi]

/-- Conjugacy class of `a^i` for odd `i` in `V8nGroup n`. -/
theorem conjClassV8n_odd_a_zero (n : ℕ) {i : ZMod (2 * n)} (hi : v8nParity n i = 1) :
    conjClassV8n (v8nElem n i 0) = {v8nElem n i 0, v8nElem n (-i) 2} := by
  ext y; constructor
  · rintro ⟨g, rfl⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hi]
  · rintro (rfl | rfl)
    · exact self_mem_conjClassV8n _
    · refine ⟨v8nElem n 0 1, ?_⟩; rw [v8nElem_conj]; simp [hi]

/-- Conjugacy class of `a^i b^2` for odd `i` in `V8nGroup n`. -/
theorem conjClassV8n_odd_a_two (n : ℕ) {i : ZMod (2 * n)} (hi : v8nParity n i = 1) :
    conjClassV8n (v8nElem n i 2) = {v8nElem n i 2, v8nElem n (-i) 0} := by
  ext y; constructor
  · rintro ⟨g, rfl⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv
    · simp [hv, hi]
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      right
      rw [v8nElem_inj]
      refine ⟨by simp [hv], ?_⟩
      simp only [hv, v8nMod4Parity_two, hi, mul_one, zero_mul, add_zero, v8nHalfTurn_one]
      decide
  · rintro (rfl | rfl)
    · exact self_mem_conjClassV8n _
    · refine ⟨v8nElem n 0 1, ?_⟩
      rw [v8nElem_conj, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_one, v8nMod4Parity_two, hi, mul_one, zero_mul, add_zero,
        v8nHalfTurn_one]
      decide

/-! ### Canonical normal subsets $Y_1, Y_2, X_0, Z, Z'$ -/

/-- Conjugacy class $Y_1 = \{a^j b^k \mid j \text{ odd},\, k \in \{1, 3\}\}$ of size $2n$. -/
def v8nY1 (n : ℕ) : Set (V8nGroup n) :=
  {g | ∃ (i : ZMod (2 * n)) (j : ZMod 4),
    v8nParity n i = 1 ∧ (j = 1 ∨ j = 3) ∧ g = v8nElem n i j}

/-- Conjugacy class $Y_2 = \{a^j b^k \mid j \text{ even},\, k \in \{1, 3\}\}$ of size $2n$. -/
def v8nY2 (n : ℕ) : Set (V8nGroup n) :=
  {g | ∃ (i : ZMod (2 * n)) (j : ZMod 4),
    v8nParity n i = 0 ∧ (j = 1 ∨ j = 3) ∧ g = v8nElem n i j}

/-- Normal subset $X_0 = Y_1 \cup Y_2 = \langle a \rangle b \cup \langle a \rangle b^3$ of size
$4n$. -/
def v8nX0 (n : ℕ) : Set (V8nGroup n) :=
  v8nY1 n ∪ v8nY2 n

theorem v8nX0_def (n : ℕ) : v8nX0 n = v8nY1 n ∪ v8nY2 n := by rfl

/-- Normal subset $Z = \{a^i b^k \mid i \text{ odd},\, k \in \{0, 2\}\}$ of size $2n$. -/
def v8nZ (n : ℕ) : Set (V8nGroup n) :=
  {g | ∃ (i : ZMod (2 * n)) (j : ZMod 4),
    v8nParity n i = 1 ∧ (j = 0 ∨ j = 2) ∧ g = v8nElem n i j}

/-- Normal subset $Z' = \{a^i b^k \mid i \text{ even},\, k \in \{0, 2\}\} \setminus \{1\}$ of size
$2n - 1$: `{a^(2r), a^(2r) b^2 | 1 ≤ r ≤ n - 1} ∪ {b^2}`. -/
def v8nZPrime (n : ℕ) : Set (V8nGroup n) :=
  {g | ∃ (i : ZMod (2 * n)) (j : ZMod 4),
    v8nParity n i = 0 ∧ (j = 0 ∨ j = 2) ∧ (i ≠ 0 ∨ j ≠ 0) ∧ g = v8nElem n i j}

@[simp]
theorem mem_v8nY1_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nY1 n ↔ v8nParity n i = 1 ∧ (j = 1 ∨ j = 3) :=
  ⟨by rintro ⟨i', j', hi', hj', heq⟩; obtain ⟨rfl, rfl⟩ := v8nElem_inj.mp heq; exact ⟨hi', hj'⟩,
   fun ⟨hi, hj⟩ => ⟨i, j, hi, hj, rfl⟩⟩

@[simp]
theorem mem_v8nY2_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nY2 n ↔ v8nParity n i = 0 ∧ (j = 1 ∨ j = 3) :=
  ⟨by rintro ⟨i', j', hi', hj', heq⟩; obtain ⟨rfl, rfl⟩ := v8nElem_inj.mp heq; exact ⟨hi', hj'⟩,
   fun ⟨hi, hj⟩ => ⟨i, j, hi, hj, rfl⟩⟩

@[simp]
theorem mem_v8nX0_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nX0 n ↔ j = 1 ∨ j = 3 := by
  rw [v8nX0, Set.mem_union, mem_v8nY1_iff, mem_v8nY2_iff]
  rcases mod2_cases' (v8nParity n i) with hi | hi <;> simp [hi]

@[simp]
theorem mem_v8nZ_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nZ n ↔ v8nParity n i = 1 ∧ (j = 0 ∨ j = 2) :=
  ⟨by rintro ⟨i', j', hi', hj', heq⟩; obtain ⟨rfl, rfl⟩ := v8nElem_inj.mp heq; exact ⟨hi', hj'⟩,
   fun ⟨hi, hj⟩ => ⟨i, j, hi, hj, rfl⟩⟩

@[simp]
theorem mem_v8nZPrime_iff (n : ℕ) (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nZPrime n ↔
      v8nParity n i = 0 ∧ (j = 0 ∨ j = 2) ∧ (i ≠ 0 ∨ j ≠ 0) :=
  ⟨by rintro ⟨i', j', hi', hj', hne, heq⟩; obtain ⟨rfl, rfl⟩ := v8nElem_inj.mp heq
      exact ⟨hi', hj', hne⟩,
   fun ⟨hi, hj, hne⟩ => ⟨i, j, hi, hj, hne, rfl⟩⟩

theorem one_notMem_v8nY1 (n : ℕ) : (1 : V8nGroup n) ∉ v8nY1 n := by
  rw [← v8nElem_zero_zero n, mem_v8nY1_iff]
  simp only [v8nParity_zero]
  decide

theorem one_notMem_v8nY2 (n : ℕ) : (1 : V8nGroup n) ∉ v8nY2 n := by
  rw [← v8nElem_zero_zero n, mem_v8nY2_iff]
  simp only [v8nParity_zero, true_and]
  decide

theorem one_notMem_v8nX0 (n : ℕ) : (1 : V8nGroup n) ∉ v8nX0 n := by
  rw [← v8nElem_zero_zero n, mem_v8nX0_iff]
  decide

theorem one_notMem_v8nZ (n : ℕ) : (1 : V8nGroup n) ∉ v8nZ n := by
  rw [← v8nElem_zero_zero n, mem_v8nZ_iff]
  simp only [v8nParity_zero]
  decide

theorem one_notMem_v8nZPrime (n : ℕ) : (1 : V8nGroup n) ∉ v8nZPrime n := by
  rw [← v8nElem_zero_zero n, mem_v8nZPrime_iff]
  simp

theorem disjoint_v8nY1_v8nY2 (n : ℕ) : Disjoint (v8nY1 n) (v8nY2 n) := by
  rw [Set.disjoint_left]
  refine v8nGroup_cases (fun i j h1 h2 => ?_)
  rw [mem_v8nY1_iff] at h1
  rw [mem_v8nY2_iff] at h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

theorem disjoint_v8nX0_v8nZ (n : ℕ) : Disjoint (v8nX0 n) (v8nZ n) := by
  rw [Set.disjoint_left]
  refine v8nGroup_cases (fun i j h1 h2 => ?_)
  rw [mem_v8nX0_iff] at h1
  rw [mem_v8nZ_iff] at h2
  rcases h1 with rfl | rfl <;> rcases h2.2 with h | h <;> exact absurd h (by decide)

theorem disjoint_v8nX0_v8nZPrime (n : ℕ) : Disjoint (v8nX0 n) (v8nZPrime n) := by
  rw [Set.disjoint_left]
  refine v8nGroup_cases (fun i j h1 h2 => ?_)
  rw [mem_v8nX0_iff] at h1
  rw [mem_v8nZPrime_iff] at h2
  rcases h1 with rfl | rfl <;> rcases h2.2.1 with h | h <;> exact absurd h (by decide)

theorem disjoint_v8nZ_v8nZPrime (n : ℕ) : Disjoint (v8nZ n) (v8nZPrime n) := by
  rw [Set.disjoint_left]
  refine v8nGroup_cases (fun i j h1 h2 => ?_)
  rw [mem_v8nZ_iff] at h1
  rw [mem_v8nZPrime_iff] at h2
  rw [h1.1] at h2
  exact absurd h2.1 (by decide)

private lemma conjClassV8n_odd_b_aux {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) {j : ZMod 4}
    (hj : j = 1 ∨ j = 3) (q : ZMod 2) (hi : v8nParity n i = q) (S : Set (V8nGroup n))
    (hS : ∀ i' j', v8nElem n i' j' ∈ S ↔ v8nParity n i' = q ∧ (j' = 1 ∨ j' = 3)) :
    conjClassV8n (v8nElem n i j) = S := by
  have hn0 : NeZero n := ⟨hn.pos.ne'⟩
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have hj_par : v8nMod4Parity j = 1 := (v8nMod4Parity_eq_one_iff j).mpr hj
  have hsurj : ∀ (d : ZMod (2 * n)) (r : ZMod 2), v8nParity n d = 0 →
      ∃ u : ZMod (2 * n), (-1 + v8nSign (v8nMod4Parity j) 1) * u = d ∧ v8nParity n u = r := by
    intro d r hd
    rw [hj_par, v8nSign_one]
    have hneg_even : v8nParity n (-d) = 0 := by rw [v8nParity_neg, hd]
    rw [v8nParity_eq_zero_iff] at hneg_even
    rcases hneg_even with ⟨m, hm⟩
    let u0 : ZMod (2 * n) := (m : ZMod (2 * n))
    have hu0 : (-1 + -1 : ZMod (2 * n)) * u0 = d := by
      have h2m : (2 : ZMod (2 * n)) * u0 = -d := by
        calc
          (2 : ZMod (2 * n)) * (m : ZMod (2 * n)) = ((m + m : ℕ) : ZMod (2 * n)) := by
            push_cast; ring
          _ = (((-d).val : ℕ) : ZMod (2 * n)) := by rw [hm]
          _ = -d := ZMod.natCast_zmod_val (-d)
      calc
        (-1 + -1 : ZMod (2 * n)) * u0 = -((2 : ZMod (2 * n)) * u0) := by ring
        _ = -(-d) := by rw [h2m]
        _ = d := neg_neg d
    by_cases hr : v8nParity n u0 = r
    · exact ⟨u0, hu0, hr⟩
    · refine ⟨u0 + n, ?_, ?_⟩
      · calc
          (-1 + -1 : ZMod (2 * n)) * (u0 + n) =
              (-1 + -1) * u0 + -(((2 * n : ℕ) : ZMod (2 * n))) := by push_cast; ring
          _ = d := by rw [hu0, ZMod.natCast_self, neg_zero, add_zero]
      · rw [v8nParity_add, v8nParity_natCast_of_odd hn]
        rcases mod2_cases' (v8nParity n u0) with hu0_p | hu0_p <;>
          rcases mod2_cases' r with rfl | rfl <;>
          rw [hu0_p] at hr ⊢ <;>
          first | exact absurd rfl hr | decide
  have h2u : ∀ u : ZMod (2 * n), v8nParity n ((-1 + -1 : ZMod (2 * n)) * u) = 0 := fun u => by
    rw [map_mul, show v8nParity n (-1 + -1) = 0 by
      rw [map_add, map_neg, v8nParity_one, ZMod.neg_eq_self_mod_two]; decide, zero_mul]
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  ext y
  refine v8nGroup_cases (P := fun y => y ∈ conjClassV8n (v8nElem n i j) ↔ y ∈ S)
    (fun i' j' => ?_) y
  rw [hS]
  constructor
  · rintro ⟨g, hg⟩
    rcases exists_v8nElem n g with ⟨u, v, rfl⟩
    rw [v8nElem_conj, hj_par, v8nSign_one, v8nElem_inj] at hg
    rcases hg with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hi, h2u u]
    · rcases hj with rfl | rfl <;>
        rcases mod2_cases'
          (v8nMod4Parity v * v8nParity n i + 1 * v8nParity n u) with hq | hq <;>
        simp only [hq, v8nHalfTurn_zero, v8nHalfTurn_one] <;> decide
  · rintro ⟨hi', hj'⟩
    have hd_even : v8nParity n (i' - i) = 0 := by
      rw [v8nParity_sub, hi', hi, CharTwo.add_self_eq_zero]
    let r : ZMod 2 := if j' = j then 0 else 1
    obtain ⟨u, hu_eq, hu_par⟩ := hsurj (i' - i) r hd_even
    refine ⟨v8nElem n u 0, ?_⟩
    rw [v8nElem_conj, v8nElem_inj]
    refine ⟨by simp [hu_eq], ?_⟩
    simp only [v8nMod4Parity_zero, zero_mul, zero_add, hj_par, one_mul, hu_par]
    rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
    · simp only [r, ite_eq_left_iff.mpr (fun h => absurd rfl h), v8nHalfTurn_zero, add_zero]
    · simp only [r, ite_eq_right_iff.mpr (fun h => absurd h h31), v8nHalfTurn_one]; decide
    · simp only [r, ite_eq_right_iff.mpr (fun h => absurd h h13), v8nHalfTurn_one]; decide
    · simp only [r, ite_eq_left_iff.mpr (fun h => absurd rfl h), v8nHalfTurn_zero, add_zero]

/-- For odd $n$, any element $a^i b^k$ ($k \in \{1, 3\}$) has conjugacy class $Y_1$ if $i$ is odd
and $Y_2$ if $i$ is even. -/
theorem conjClassV8n_odd_b {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) {j : ZMod 4}
    (hj : j = 1 ∨ j = 3) :
    conjClassV8n (v8nElem n i j) =
      if v8nParity n i = 1 then v8nY1 n else v8nY2 n := by
  rcases mod2_cases' (v8nParity n i) with hi0 | hi1
  · rw [ite_eq_right_iff.mpr (fun h => by rw [hi0] at h; exact absurd h (by decide))]
    exact conjClassV8n_odd_b_aux hn i hj 0 hi0 (v8nY2 n) (mem_v8nY2_iff n)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hi1 h)]
    exact conjClassV8n_odd_b_aux hn i hj 1 hi1 (v8nY1 n) (mem_v8nY1_iff n)

private lemma isNormalSubset_odd_b_parity (n : ℕ) (q : ZMod 2) (S : Set (V8nGroup n))
    (hS : ∀ i j, v8nElem n i j ∈ S ↔ v8nParity n i = q ∧ (j = 1 ∨ j = 3)) :
    IsNormalSubset S := by
  rw [isNormalSubset_iff]
  intro g x hx
  rcases exists_v8nElem n g with ⟨u, v, rfl⟩
  rcases exists_v8nElem n x with ⟨i, j, rfl⟩
  rw [hS] at hx
  rcases hx with ⟨hi, hj⟩
  have hj_par : v8nMod4Parity j = 1 := (v8nMod4Parity_eq_one_iff j).mpr hj
  rw [v8nElem_conj, hS]
  refine ⟨?_, ?_⟩
  · have h2 : v8nParity n ((-1 + v8nSign (v8nMod4Parity j) 1) * u) = 0 := by
      rw [hj_par, v8nSign_one, map_mul, show v8nParity n (-1 + -1) = 0 by
        rw [map_add, map_neg, v8nParity_one, ZMod.neg_eq_self_mod_two]; decide, zero_mul]
    rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hi, h2]
  · rw [hj_par]
    rcases mod2_cases' (v8nMod4Parity v * v8nParity n i + 1 * v8nParity n u) with hq | hq <;>
      rw [hq] <;> rcases hj with rfl | rfl <;>
      simp only [v8nHalfTurn_zero, v8nHalfTurn_one] <;> decide

/-- `v8nY1 n` is a normal subset of `V8nGroup n`. -/
theorem isNormalSubset_v8nY1 (n : ℕ) : IsNormalSubset (v8nY1 n) :=
  isNormalSubset_odd_b_parity n 1 (v8nY1 n) (mem_v8nY1_iff n)

/-- `v8nY2 n` is a normal subset of `V8nGroup n`. -/
theorem isNormalSubset_v8nY2 (n : ℕ) : IsNormalSubset (v8nY2 n) :=
  isNormalSubset_odd_b_parity n 0 (v8nY2 n) (mem_v8nY2_iff n)

/-- `v8nX0 n` is a normal subset of `V8nGroup n`. -/
theorem isNormalSubset_v8nX0 (n : ℕ) : IsNormalSubset (v8nX0 n) :=
  (isNormalSubset_v8nY1 n).union (isNormalSubset_v8nY2 n)

/-- `v8nZ n` is a normal subset of `V8nGroup n`. -/
theorem isNormalSubset_v8nZ (n : ℕ) : IsNormalSubset (v8nZ n) := by
  rw [isNormalSubset_iff]
  intro g x hx
  rcases exists_v8nElem n g with ⟨u, v, rfl⟩
  rcases exists_v8nElem n x with ⟨i, j, rfl⟩
  rw [mem_v8nZ_iff] at hx
  rcases hx with ⟨hi, hj⟩
  have hj_par : v8nMod4Parity j = 0 := (v8nMod4Parity_eq_zero_iff j).mpr hj
  rw [v8nElem_conj, mem_v8nZ_iff]
  refine ⟨?_, ?_⟩
  · rcases mod2_cases' (v8nMod4Parity v) with hv | hv <;> simp [hv, hj_par, hi]
  · rcases hj with rfl | rfl <;>
      rcases mod2_cases' (v8nMod4Parity v) with hv | hv
    · simp [hv]
    · simp only [hv, hi, v8nMod4Parity_zero, mul_one, zero_mul, add_zero, zero_add,
        v8nHalfTurn_one]; decide
    · simp [hv]
    · simp only [hv, hi, v8nMod4Parity_two, mul_one, zero_mul, add_zero, v8nHalfTurn_one]; decide

/-- `v8nZPrime n` is a normal subset of `V8nGroup n`. -/
theorem isNormalSubset_v8nZPrime (n : ℕ) : IsNormalSubset (v8nZPrime n) := by
  have heq : v8nZPrime n =
      ((v8nAbelianMaxSubgroup n : Set (V8nGroup n)) \ v8nZ n) \ {1} := by
    ext g
    refine v8nGroup_cases (P := fun g => g ∈ v8nZPrime n ↔
        g ∈ ((v8nAbelianMaxSubgroup n : Set (V8nGroup n)) \ v8nZ n) \ {1})
      (fun i j => ?_) g
    simp only [mem_v8nZPrime_iff, Set.mem_sdiff, SetLike.mem_coe, mem_v8nAbelianMaxSubgroup_iff,
      mem_v8nZ_iff, Set.mem_singleton_iff, ← v8nElem_zero_zero n, v8nElem_inj]
    rcases mod2_cases' (v8nParity n i) with hi | hi <;>
      rcases mod4_cases' j with rfl | rfl | rfl | rfl
    all_goals simp only [hi]; tauto
  rw [heq]
  exact ((isNormalSubset_coe_subgroup (v8nAbelianMaxSubgroup n)).sdiff
    (isNormalSubset_v8nZ n)).erase_one

/-- For any normal subset $X \subseteq V_{8n}$ (with $n$ odd), if $X$ meets $Y_1$ then
$Y_1 \subseteq X$. -/
theorem v8nY1_subset_of_nonempty_inter {n : ℕ} (hn : Odd n) {X : Set (V8nGroup n)}
    (hX : IsNormalSubset X) (h : (X ∩ v8nY1 n).Nonempty) :
    v8nY1 n ⊆ X := by
  rcases h with ⟨x, hxX, hxY1⟩
  rcases exists_v8nElem n x with ⟨i, j, rfl⟩
  rw [mem_v8nY1_iff] at hxY1
  have hcc := conjClassV8n_odd_b hn i hxY1.2
  rw [ite_eq_left_iff.mpr (fun hne => absurd hxY1.1 hne)] at hcc
  rw [← hcc]; exact isNormalSubset_iff_conjClassV8n_subset.mp hX _ hxX

/-- For any normal subset $X \subseteq V_{8n}$ (with $n$ odd), if $X$ meets $Y_2$ then
$Y_2 \subseteq X$. -/
theorem v8nY2_subset_of_nonempty_inter {n : ℕ} (hn : Odd n) {X : Set (V8nGroup n)}
    (hX : IsNormalSubset X) (h : (X ∩ v8nY2 n).Nonempty) :
    v8nY2 n ⊆ X := by
  rcases h with ⟨x, hxX, hxY2⟩
  rcases exists_v8nElem n x with ⟨i, j, rfl⟩
  rw [mem_v8nY2_iff] at hxY2
  have hcc := conjClassV8n_odd_b hn i hxY2.2
  have hne1 : v8nParity n i ≠ 1 := by rw [hxY2.1]; decide
  rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 hne1)] at hcc
  rw [← hcc]; exact isNormalSubset_iff_conjClassV8n_subset.mp hX _ hxX

/-! ### Cardinalities of $Y_1, Y_2, X_0, Z, Z'$ -/

private lemma card_parity_filter (n : ℕ) [NeZero n] (q : ZMod 2) :
    (Finset.univ.filter (fun i : ZMod (2 * n) => v8nParity n i = q)).card = n := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  let f : Fin n → ZMod (2 * n) := fun k => ((2 * k.val + q.val : ℕ) : ZMod (2 * n))
  have hf_inj : Function.Injective f := fun a b hab => by
    have hq_lt : q.val < 2 := q.val_lt
    have hlt_a : 2 * a.val + q.val < 2 * n := by omega
    have hlt_b : 2 * b.val + q.val < 2 * n := by omega
    have hval := congrArg ZMod.val hab
    change (((2 * a.val + q.val : ℕ) : ZMod (2 * n))).val =
      (((2 * b.val + q.val : ℕ) : ZMod (2 * n))).val at hval
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hval
    ext; omega
  have heq : Finset.univ.filter (fun i : ZMod (2 * n) => v8nParity n i = q) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, f]
    rcases mod2_cases' q with rfl | rfl
    · simp only [ZMod.val_zero, add_zero, v8nParity_eq_zero_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hk_lt : k < n := by have := i.val_lt; omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        dsimp only []
        have h2k : 2 * k = i.val := by omega
        rw [h2k, ZMod.natCast_zmod_val]
      · rintro ⟨k, rfl⟩
        have hlt_k : 2 * k.val < 2 * n := by omega
        rw [ZMod.val_natCast_of_lt hlt_k]; exact ⟨k.val, by omega⟩
    · simp only [ZMod.val_one, v8nParity_eq_one_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hk_lt : k < n := by have := i.val_lt; omega
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        dsimp only []; rw [← hk, ZMod.natCast_zmod_val]
      · rintro ⟨k, rfl⟩
        have hlt_k : 2 * k.val + 1 < 2 * n := by omega
        rw [ZMod.val_natCast_of_lt hlt_k]; exact ⟨k.val, rfl⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma natCard_coord_box (n : ℕ) [NeZero n] (q : ZMod 2) (j₁ j₂ : ZMod 4) (hjne : j₁ ≠ j₂)
    (S : Set (V8nGroup n))
    (hS : ∀ (i : ZMod (2 * n)) (j : ZMod 4),
      v8nElem n i j ∈ S ↔ v8nParity n i = q ∧ (j = j₁ ∨ j = j₂)) :
    Nat.card S = 2 * n := by
  have h2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  classical
  let P : ZMod (2 * n) × ZMod 4 → Prop := fun p => v8nParity n p.1 = q ∧ (p.2 = j₁ ∨ p.2 = j₂)
  have hS' : ∀ p : ZMod (2 * n) × ZMod 4, v8nNormalFormEquiv n p ∈ S ↔ P p := fun ⟨i, j⟩ => by
    rw [v8nNormalFormEquiv_apply]; exact hS i j
  have hequiv : {p : ZMod (2 * n) × ZMod 4 // P p} ≃ S :=
    { toFun := fun ⟨p, hp⟩ => ⟨v8nNormalFormEquiv n p, (hS' p).mpr hp⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨(v8nNormalFormEquiv n).symm g, (hS' _).mp (by rw [Equiv.apply_symm_apply]; exact hg)⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext ((v8nNormalFormEquiv n).symm_apply_apply p)
      right_inv := fun ⟨g, _⟩ => Subtype.ext ((v8nNormalFormEquiv n).apply_symm_apply g) }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let A : Finset (ZMod (2 * n)) := Finset.univ.filter (fun i => v8nParity n i = q)
  let B : Finset (ZMod 4) := {j₁, j₂}
  have hfilter : Finset.univ.filter P = A ×ˢ B := by ext ⟨i, j⟩; simp [P, A, B]
  rw [hfilter, Finset.card_product, card_parity_filter n q, Finset.card_pair hjne, mul_comm]

theorem natCard_v8nY1 (n : ℕ) [NeZero n] : Nat.card (v8nY1 n) = 2 * n :=
  natCard_coord_box n 1 1 3 (by decide) (v8nY1 n) (mem_v8nY1_iff n)

theorem natCard_v8nY2 (n : ℕ) [NeZero n] : Nat.card (v8nY2 n) = 2 * n :=
  natCard_coord_box n 0 1 3 (by decide) (v8nY2 n) (mem_v8nY2_iff n)

theorem natCard_v8nZ (n : ℕ) [NeZero n] : Nat.card (v8nZ n) = 2 * n :=
  natCard_coord_box n 1 0 2 (by decide) (v8nZ n) (mem_v8nZ_iff n)

theorem natCard_v8nX0 (n : ℕ) [NeZero n] : Nat.card (v8nX0 n) = 4 * n := by
  rw [v8nX0, Nat.card_coe_set_eq, Set.ncard_union_eq (disjoint_v8nY1_v8nY2 n),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, natCard_v8nY1, natCard_v8nY2]
  omega

theorem natCard_v8nZPrime (n : ℕ) [NeZero n] : Nat.card (v8nZPrime n) = 2 * n - 1 := by
  let S : Set (V8nGroup n) :=
    {g | ∃ (i : ZMod (2 * n)) (j : ZMod 4),
      v8nParity n i = 0 ∧ (j = 0 ∨ j = 2) ∧ g = v8nElem n i j}
  have hS_mem : ∀ (i : ZMod (2 * n)) (j : ZMod 4),
      v8nElem n i j ∈ S ↔ v8nParity n i = 0 ∧ (j = 0 ∨ j = 2) := fun i j =>
    ⟨by rintro ⟨i', j', hi', hj', heq⟩; obtain ⟨rfl, rfl⟩ := v8nElem_inj.mp heq; exact ⟨hi', hj'⟩,
     fun ⟨hi, hj⟩ => ⟨i, j, hi, hj, rfl⟩⟩
  have hS_card : Nat.card S = 2 * n :=
    natCard_coord_box n 0 0 2 (by decide) S hS_mem
  have hZPrime_eq : (insert (1 : V8nGroup n) (v8nZPrime n) : Set (V8nGroup n)) = S := by
    ext g
    refine v8nGroup_cases (P := fun g => g ∈ insert (1 : V8nGroup n) (v8nZPrime n) ↔ g ∈ S)
      (fun i j => ?_) g
    rw [Set.mem_insert_iff, ← v8nElem_zero_zero n, v8nElem_inj, mem_v8nZPrime_iff, hS_mem]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hi, hj, _⟩)
      · exact ⟨v8nParity_zero n, Or.inl rfl⟩
      · exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      by_cases h00 : i = 0 ∧ j = 0
      · exact Or.inl h00
      · exact Or.inr ⟨hi, hj, not_and_or.mp h00⟩
  have hcard_ins : Nat.card (insert (1 : V8nGroup n) (v8nZPrime n) : Set (V8nGroup n)) =
      Nat.card (v8nZPrime n) + 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (one_notMem_v8nZPrime n),
      ← Nat.card_coe_set_eq]
  rw [hZPrime_eq, hS_card] at hcard_ins; omega

theorem v8nGroup_partition (n : ℕ) :
    (Set.univ : Set (V8nGroup n)) =
      ({1} : Set (V8nGroup n)) ∪ v8nZPrime n ∪ v8nZ n ∪ v8nY1 n ∪ v8nY2 n := by
  ext g
  refine v8nGroup_cases (P := fun g => g ∈ (Set.univ : Set (V8nGroup n)) ↔
      g ∈ ({1} : Set (V8nGroup n)) ∪ v8nZPrime n ∪ v8nZ n ∪ v8nY1 n ∪ v8nY2 n)
    (fun i j => ?_) g
  simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, mem_v8nZPrime_iff, mem_v8nZ_iff, mem_v8nY1_iff,
    mem_v8nY2_iff]
  rcases mod2_cases' (v8nParity n i) with hi | hi <;>
    rcases mod4_cases' j with rfl | rfl | rfl | rfl
  · by_cases hi0 : i = 0
    · left; left; left; left; exact ⟨hi0, rfl⟩
    · left; left; left; right; exact ⟨hi, Or.inl rfl, Or.inl hi0⟩
  · right; exact ⟨hi, Or.inl rfl⟩
  · left; left; left; right; exact ⟨hi, Or.inr rfl, Or.inr (by decide)⟩
  · right; exact ⟨hi, Or.inr rfl⟩
  · left; left; right; exact ⟨hi, Or.inl rfl⟩
  · left; right; exact ⟨hi, Or.inl rfl⟩
  · left; left; right; exact ⟨hi, Or.inr rfl⟩
  · left; right; exact ⟨hi, Or.inr rfl⟩

end Papers.arxiv_2505_03952
