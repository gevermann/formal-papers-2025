module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2506_00093.MainTheorem

import Mathlib.Tactic.Linarith

/-!
# Alternative 0-Indexed Sequence $h_m^{(0)}$ and $a_{\mathrm{0-idx}}$

This module formalizes Section 7 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- The 0-indexed $k$-appearance sequence $h_m^{(0)}(x) = h(x + 1)$ (`hZeroIdx m x`), satisfying
  $h_m^{(0)}(0) = 0$ and having each integer $k \ge 0$ appear $m k + 1$ times, with explicit floor
  formula $\left\lfloor \frac{m - 2 + \sqrt{(m - 2)^2 + 8 m x}}{2m} \right\rfloor$ for $m \ge 1$.
- The 0-indexed sequence $a_{\mathrm{0-idx}}(n) = n - h_m^{(0)}(n)$ (`aZeroIdx m n`), satisfying
  $a_{\mathrm{0-idx}}(0) = 0$ and $a_{\mathrm{0-idx}}(1) = 0$ (for $m \ge 1$).
- The shift relation $a_{\mathrm{0-idx}}(n) = a_{\mathrm{sol}}(n + 1) - 1$ and the proof that
  $a_{\mathrm{0-idx}}$ is the unique solution on $\mathbb{N}$ to the nested recurrence
  $a(n + 1) = n - a^{(m)}(n) + a^{(m + 1)}(n)$ with initial condition $a(0) = 0$.

## Main declarations

- `Arxiv250600093.hZeroIdx`, `Arxiv250600093.hZeroIdx_def`, `Arxiv250600093.hZeroIdx_zero`,
  `Arxiv250600093.hZeroIdx_one`, `Arxiv250600093.hSeq_eq_hZeroIdx_sub_one`,
  `Arxiv250600093.hZeroIdx_encard`, `Arxiv250600093.hZeroIdx_eq_natFloor`
- `Arxiv250600093.aZeroIdx`, `Arxiv250600093.aZeroIdx_def`, `Arxiv250600093.aZeroIdx_zero`,
  `Arxiv250600093.aZeroIdx_one`, `Arxiv250600093.aZeroIdx_eq_aSol_succ_sub_one`
- `Arxiv250600093.aZeroIdx_recurrence`, `Arxiv250600093.eq_aZeroIdx_of_recurrence`

## Source correspondence

- `nested_V4.tex`, Section 7:
  - $h_m^{(0)}(x)$ and $h(n) = h_m^{(0)}(n - 1)$: `hZeroIdx`, `hZeroIdx_zero`,
    `hZeroIdx_one`, `hSeq_eq_hZeroIdx_sub_one`, `hZeroIdx_eq_natFloor`.
  - $a_{\mathrm{0-idx}}(n) = n - h_m^{(0)}(n)$ and $a(0) = 0$ recurrence: `aZeroIdx`,
    `aZeroIdx_zero`, `aZeroIdx_one`, `aZeroIdx_eq_aSol_succ_sub_one`, `aZeroIdx_recurrence`,
    `eq_aZeroIdx_of_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section ZeroIndexed

/-- The 0-indexed $k$-appearance sequence $h_m^{(0)}(x) = h(x + 1)$ with $h_m^{(0)}(0) = 0$
in which each integer $k \ge 0$ appears $m k + 1$ times. -/
def hZeroIdx (m x : ℕ) : ℕ :=
  hSeq m (x + 1)

/-- Defining formula for `hZeroIdx`. -/
theorem hZeroIdx_def (m x : ℕ) : hZeroIdx m x = hSeq m (x + 1) := rfl

/-- Initial value $h_m^{(0)}(0) = 0$. -/
@[simp, grind =]
theorem hZeroIdx_zero (m : ℕ) : hZeroIdx m 0 = 0 := by
  simp [hZeroIdx_def]

/-- Evaluation $h_m^{(0)}(1) = 1$ for $m \ge 1$. -/
@[simp, grind =]
theorem hZeroIdx_one {m : ℕ} (hm : 1 ≤ m) : hZeroIdx m 1 = 1 := by
  rw [hZeroIdx_def]
  refine (hSeq_eq_iff (by decide)).2 ?_
  rw [tStar_one, tStar_succ, tStar_one]
  omega

/-- Shift identity $h(n) = h_m^{(0)}(n - 1)$ for $n \ge 1$. -/
theorem hSeq_eq_hZeroIdx_sub_one {m n : ℕ} (hn : 1 ≤ n) :
    hSeq m n = hZeroIdx m (n - 1) := by
  rw [hZeroIdx_def, Nat.sub_add_cancel hn]

/-- Monotonicity of $h_m^{(0)}$ on $\mathbb{N}$. -/
theorem hZeroIdx_mono (m : ℕ) : Monotone (hZeroIdx m) :=
  fun _ _ hle ↦ hSeq_le_of_le (by omega) (by omega)

/-- Strict bound $h_m^{(0)}(x) \le x$ for all $x \in \mathbb{N}$. -/
theorem hZeroIdx_le (m x : ℕ) : hZeroIdx m x ≤ x := by
  rw [hZeroIdx_def]
  exact Nat.lt_succ_iff.mp (hSeq_lt (by omega))

/-- Multiplicity property: each $k \ge 0$ appears exactly $m k + 1$ times in $h_m^{(0)}$. -/
theorem hZeroIdx_encard (m k : ℕ) :
    ({x : ℕ | hZeroIdx m x = k} : Set ℕ).encard = (m * k + 1 : ℕ∞) := by
  have himg : (fun n ↦ n - 1) '' {n : ℕ | 1 ≤ n ∧ hSeq m n = k} = {x : ℕ | hZeroIdx m x = k} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, hZeroIdx_def]
    constructor
    · rintro ⟨n, ⟨hn, hnk⟩, rfl⟩
      rwa [Nat.sub_add_cancel hn]
    · intro hxk
      exact ⟨x + 1, ⟨by omega, hxk⟩, by omega⟩
  rw [← himg, Set.InjOn.encard_image (f := fun n : ℕ ↦ n - 1) (fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 : 1 ≤ n₁ := hn₁.1
    have h2 : 1 ≤ n₂ := hn₂.1
    dsimp only at heq
    omega)]
  exact (hSeq_isAppearanceSeq m).2.2 k

/-- Explicit floor formula for $h_m^{(0)}(x)$ when $m \ge 1$:
$h_m^{(0)}(x) = \left\lfloor \frac{m - 2 + \sqrt{(m - 2)^2 + 8 m x}}{2m} \right\rfloor$. -/
theorem hZeroIdx_eq_natFloor {m : ℕ} (hm : 1 ≤ m) (x : ℕ) :
    hZeroIdx m x =
      Nat.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * (x : ℝ))) / (2 * (m : ℝ))) := by
  rw [hZeroIdx_def, hSeq_eq_natFloor hm (by omega)]
  push_cast
  ring_nf

/-- The 0-indexed sequence $a_{\mathrm{0-idx}}(n) = n - h_m^{(0)}(n)$. -/
def aZeroIdx (m n : ℕ) : ℕ :=
  n - hZeroIdx m n

/-- Defining formula for `aZeroIdx`. -/
theorem aZeroIdx_def (m n : ℕ) : aZeroIdx m n = n - hZeroIdx m n := rfl

/-- Initial value $a_{\mathrm{0-idx}}(0) = 0$. -/
@[simp, grind =]
theorem aZeroIdx_zero (m : ℕ) : aZeroIdx m 0 = 0 := by
  simp [aZeroIdx_def]

/-- Value $a_{\mathrm{0-idx}}(1) = 0$ for $m \ge 1$. -/
@[simp, grind =]
theorem aZeroIdx_one {m : ℕ} (hm : 1 ≤ m) : aZeroIdx m 1 = 0 := by
  rw [aZeroIdx_def, hZeroIdx_one hm]

/-- Upper bound $a_{\mathrm{0-idx}}(n) \le n$. -/
theorem aZeroIdx_le (m n : ℕ) : aZeroIdx m n ≤ n := by
  rw [aZeroIdx_def]
  exact Nat.sub_le n (hZeroIdx m n)

/-- Shift identity $a_{\mathrm{0-idx}}(n) = a_{\mathrm{sol}}(n + 1) - 1$. -/
theorem aZeroIdx_eq_aSol_succ_sub_one (m n : ℕ) :
    aZeroIdx m n = aSol m (n + 1) - 1 := by
  rw [aZeroIdx_def, hZeroIdx_def, aSol_def]
  have hlt := hSeq_lt (m := m) (n := n + 1) (by omega)
  omega

/-- Iterated shift identity $a_{\mathrm{0-idx}}^{(j)}(n) = a_{\mathrm{sol}}^{(j)}(n + 1) - 1$. -/
theorem iterate_aZeroIdx_eq_iterate_aSol_succ_sub_one (m j n : ℕ) :
    (aZeroIdx m)^[j] n = (aSol m)^[j] (n + 1) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h1 : 1 ≤ (aSol m)^[j] (n + 1) := one_le_iterate_aSol m j (by omega)
    rw [aZeroIdx_eq_aSol_succ_sub_one, Nat.sub_add_cancel h1]

/-- For $m \ge 1$, $a_{\mathrm{0-idx}}$ satisfies the nested recurrence
$a(n + 1) = n - a^{(m)}(n) + a^{(m + 1)}(n)$ for all $n \in \mathbb{N}$ with $a(0) = 0$. -/
theorem aZeroIdx_recurrence {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    aZeroIdx m (n + 1) = n - (aZeroIdx m)^[m] n + (aZeroIdx m)^[m + 1] n := by
  rw [aZeroIdx_eq_aSol_succ_sub_one, iterate_aZeroIdx_eq_iterate_aSol_succ_sub_one,
    iterate_aZeroIdx_eq_iterate_aSol_succ_sub_one]
  have hsol := (aSol_satisfiesNestedRecurrence hm).2 (n + 1) (by omega)
  have h1 : 1 ≤ (aSol m)^[m] (n + 1) := one_le_iterate_aSol m m (by omega)
  have hle : (aSol m)^[m] (n + 1) ≤ n + 1 := iterate_aSol_le m m (n + 1)
  have h1' : 1 ≤ (aSol m)^[m + 1] (n + 1) := one_le_iterate_aSol m (m + 1) (by omega)
  have h1_succ : 1 ≤ aSol m (n + 1 + 1) := one_le_aSol (by omega)
  omega

private lemma iterate_aZeroIdx_le (m r n : ℕ) : (aZeroIdx m)^[r] n ≤ n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (aZeroIdx_le m _) ih

/-- Uniqueness for the $a(0) = 0$ initial condition: any sequence $a : \mathbb{N} \to \mathbb{N}$
with $a(0) = 0$ satisfying $a(n + 1) = n - a^{(m)}(n) + a^{(m + 1)}(n)$ for all $n \in \mathbb{N}$
equals `aZeroIdx m`. -/
theorem eq_aZeroIdx_of_recurrence {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha0 : a 0 = 0) (harec : ∀ n : ℕ, a (n + 1) = n - a^[m] n + a^[m + 1] n) :
    ∀ n : ℕ, a n = aZeroIdx m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [ha0, aZeroIdx_zero]
    | succ k =>
      have hiter : ∀ r : ℕ, a^[r] k = (aZeroIdx m)^[r] k := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr]
          exact ih _ (Nat.lt_succ_of_le (iterate_aZeroIdx_le m r k))
      rw [harec k, aZeroIdx_recurrence hm k, hiter m, hiter (m + 1)]

end ZeroIndexed

end Arxiv250600093
