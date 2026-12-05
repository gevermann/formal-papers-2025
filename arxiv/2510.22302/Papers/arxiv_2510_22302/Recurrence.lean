module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.RootBranches
public import Papers.arxiv_2510_22302.InitialConditions

/-!
# Section 3.3 Recursive Relations: Lemma 2, Theorem 1, and Errata Counterexamples

Formalizes Section 3.3 Lemma 2 (`\label{lem_2}`, items `(i)`–`(viii)`) and Theorem 1
(`\label{theorem_1}`, items `(i)`–`(viii)`) of Naveed Ahmed Azam and Seemab Hayat,
*"Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and Multiple
Edges"* (`arXiv:2510.22302v1`), inside `namespace Papers.arxiv_2510_22302` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 2 and Theorem 1 (`Lemma2AndTheorem1`)**: all eight case specializations
   `lemma2_i`–`lemma2_viii` (with repaired bound $\min\{s - yg, g - 1\}_{\le}$) and
   `theorem1_i`–`theorem1_viii` (with repaired shifted factor $w(f, g, h; y - 1)$ and
   $\min\{s - yg, g - 1\}_{\le}$), generalized from $3 \le n$, $g \le s$, $h + k \le m$ to all
   $n, s, m \in \mathbb{N}$.
2. **Errata counterexamples (`Counterexamples`)**: concrete refutations
   `counterexample_lemma2_iii_m_sub_yg` (of the $\min\{m - yg, g - 1\}_{\le}$ typo in Lemma 2 and
   Theorem 1), `counterexample_theorem1_unshifted_w` (of unshifted $w(f, g, h; y)$ in Theorem 1),
   and `counterexample_lemma2_proof_count_two` (of the Lemma 2 proof claim $p(2, s, m) = 1$ for
   $s \ge 1, m \ge 1$).
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Lemma 2 and Theorem 1 -/

section Lemma2AndTheorem1

private theorem sum_combinationsWithRep_eq_div {n s m f g h k : ℕ} (F : ℕ → ℕ) :
    ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y * F y =
      ∑ y ∈ validYRange n s m f g h k,
        ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
          F y :=
  Finset.sum_congr rfl fun _ hy ↦ by
    rw [← combinationsWithRep_eq_mul_div f g h (mem_validYRange_iff.mp hy).1.1]

/-- **Lemma 2(i)**: case $g = 0, h = 0, k = 0$, generalizing $3 \le n$, $g \le s$, and
$h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem lemma2_i {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh0 : h = 0) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      countLeLeLeLe (n - y * f) s m (min (n - y * f - 1) (f - 1)) s m m := by
  subst hg0; subst hh0; subst hk0; simp [countEqEqEqEq_eq_sum_validYRange hf]

/-- **Lemma 2(ii)**: case $g \ge 1, h \ge 1, k = 0$, with repaired bound
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem lemma2_ii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqLeLe (n - y * f) (s - y * g) (m - y * h) f g
          (min (m - y * h) (h - 1)) (m - y * h) +
        countEqLeLeLe (n - y * f) (s - y * g) (m - y * h) f
          (min (s - y * g) (g - 1)) (m - y * h) (m - y * h) +
        countLeLeLeLe (n - y * f) (s - y * g) (m - y * h)
          (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * h) (m - y * h)) := by
  subst hk0; simp [countEqEqEqEq_eq_sum_validYRange hf, hg, hh]

/-- **Lemma 2(iii)**: case $g \ge 1, h = 0, k = 0$, with repaired bound
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem lemma2_iii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh0 : h = 0) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqLeLeLe (n - y * f) (s - y * g) m f (min (s - y * g) (g - 1)) m m +
        countLeLeLeLe (n - y * f) (s - y * g) m
          (min (n - y * f - 1) (f - 1)) (s - y * g) m m) := by
  subst hh0; subst hk0; simp [countEqEqEqEq_eq_sum_validYRange hf, hg]

/-- **Lemma 2(iv)**: case $g = 0, h \ge 1, k = 0$, generalizing $3 \le n$, $g \le s$, and
$h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem lemma2_iv {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh : 1 ≤ h) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqLeLe (n - y * f) s (m - y * h) f g (min (m - y * h) (h - 1)) (m - y * h) +
        countLeLeLeLe (n - y * f) s (m - y * h)
          (min (n - y * f - 1) (f - 1)) s (m - y * h) (m - y * h)) := by
  subst hg0; subst hk0; simp [countEqEqEqEq_eq_sum_validYRange hf, hh]

/-- **Lemma 2(v)**: case $g = 0, h = 0, k \ge 1$, generalizing $3 \le n$, $g \le s$, and
$h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem lemma2_v {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh0 : h = 0) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqEqLe (n - y * f) s (m - y * k) f g h (min (m - y * k) (k - 1)) +
        countLeLeLeLe (n - y * f) s (m - y * k)
          (min (n - y * f - 1) (f - 1)) s (m - y * k) (m - y * k)) := by
  subst hg0; subst hh0; simp [countEqEqEqEq_eq_sum_validYRange hf, hk]

/-- **Lemma 2(vi)**: case $g \ge 1, h = 0, k \ge 1$, with repaired bound
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem lemma2_vi {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh0 : h = 0) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqEqLe (n - y * f) (s - y * g) (m - y * k) f g h (min (m - y * k) (k - 1)) +
        countEqLeLeLe (n - y * f) (s - y * g) (m - y * k) f
          (min (s - y * g) (g - 1)) (m - y * k) (m - y * k) +
        countLeLeLeLe (n - y * f) (s - y * g) (m - y * k)
          (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * k) (m - y * k)) := by
  subst hh0; simp [countEqEqEqEq_eq_sum_validYRange hf, hg, hk]

/-- **Lemma 2(vii)**: case $g = 0, h \ge 1, k \ge 1$, generalizing $3 \le n$, $g \le s$, and
$h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem lemma2_vii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqEqLe (n - y * f) s (m - y * (h + k)) f g h (min (m - y * (h + k)) (k - 1)) +
        countEqEqLeLe (n - y * f) s (m - y * (h + k)) f g
          (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) +
        countLeLeLeLe (n - y * f) s (m - y * (h + k))
          (min (n - y * f - 1) (f - 1)) s (m - y * (h + k)) (m - y * (h + k))) := by
  subst hg0; simp [countEqEqEqEq_eq_sum_validYRange hf, hh, hk]

/-- **Lemma 2(viii)**: case $g \ge 1, h \ge 1, k \ge 1$, with repaired bound
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem lemma2_viii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k, combinationsWithRep f g h y *
      (countEqEqEqLe (n - y * f) (s - y * g) (m - y * (h + k)) f g h
          (min (m - y * (h + k)) (k - 1)) +
        countEqEqLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f g
          (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) +
        countEqLeLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f
          (min (s - y * g) (g - 1)) (m - y * (h + k)) (m - y * (h + k)) +
        countLeLeLeLe (n - y * f) (s - y * g) (m - y * (h + k))
          (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * (h + k)) (m - y * (h + k))) := by
  simp [countEqEqEqEq_eq_sum_validYRange hf, hg, hh, hk]

/-- **Theorem 1(i)**: case $g = 0, h = 0, k = 0$, with repaired shifted factor
$w(f, g, h; y - 1)$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem theorem1_i {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh0 : h = 0) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        countLeLeLeLe (n - y * f) s m (min (n - y * f - 1) (f - 1)) s m m :=
  (lemma2_i hf hg0 hh0 hk0).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(ii)**: case $g \ge 1, h \ge 1, k = 0$, with repaired $w(f, g, h; y - 1)$ and
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem theorem1_ii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqLeLe (n - y * f) (s - y * g) (m - y * h) f g
            (min (m - y * h) (h - 1)) (m - y * h) +
          countEqLeLeLe (n - y * f) (s - y * g) (m - y * h) f
            (min (s - y * g) (g - 1)) (m - y * h) (m - y * h) +
          countLeLeLeLe (n - y * f) (s - y * g) (m - y * h)
            (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * h) (m - y * h)) :=
  (lemma2_ii hf hg hh hk0).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(iii)**: case $g \ge 1, h = 0, k = 0$, with repaired $w(f, g, h; y - 1)$ and
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem theorem1_iii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh0 : h = 0) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqLeLeLe (n - y * f) (s - y * g) m f (min (s - y * g) (g - 1)) m m +
          countLeLeLeLe (n - y * f) (s - y * g) m
            (min (n - y * f - 1) (f - 1)) (s - y * g) m m) :=
  (lemma2_iii hf hg hh0 hk0).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(iv)**: case $g = 0, h \ge 1, k = 0$, with repaired $w(f, g, h; y - 1)$,
generalizing $3 \le n$, $g \le s$, and $h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem theorem1_iv {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh : 1 ≤ h) (hk0 : k = 0) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqLeLe (n - y * f) s (m - y * h) f g (min (m - y * h) (h - 1)) (m - y * h) +
          countLeLeLeLe (n - y * f) s (m - y * h)
            (min (n - y * f - 1) (f - 1)) s (m - y * h) (m - y * h)) :=
  (lemma2_iv hf hg0 hh hk0).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(v)**: case $g = 0, h = 0, k \ge 1$, with repaired $w(f, g, h; y - 1)$,
generalizing $3 \le n$, $g \le s$, and $h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem theorem1_v {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh0 : h = 0) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqEqLe (n - y * f) s (m - y * k) f g h (min (m - y * k) (k - 1)) +
          countLeLeLeLe (n - y * f) s (m - y * k)
            (min (n - y * f - 1) (f - 1)) s (m - y * k) (m - y * k)) :=
  (lemma2_v hf hg0 hh0 hk).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(vi)**: case $g \ge 1, h = 0, k \ge 1$, with repaired $w(f, g, h; y - 1)$ and
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem theorem1_vi {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh0 : h = 0) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqEqLe (n - y * f) (s - y * g) (m - y * k) f g h (min (m - y * k) (k - 1)) +
          countEqLeLeLe (n - y * f) (s - y * g) (m - y * k) f
            (min (s - y * g) (g - 1)) (m - y * k) (m - y * k) +
          countLeLeLeLe (n - y * f) (s - y * g) (m - y * k)
            (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * k) (m - y * k)) :=
  (lemma2_vi hf hg hh0 hk).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(vii)**: case $g = 0, h \ge 1, k \ge 1$, with repaired $w(f, g, h; y - 1)$,
generalizing $3 \le n$, $g \le s$, and $h + k \le m$ to all $n, s, m \in \mathbb{N}$. -/
theorem theorem1_vii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg0 : g = 0) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqEqLe (n - y * f) s (m - y * (h + k)) f g h (min (m - y * (h + k)) (k - 1)) +
          countEqEqLeLe (n - y * f) s (m - y * (h + k)) f g
            (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) +
          countLeLeLeLe (n - y * f) s (m - y * (h + k))
            (min (n - y * f - 1) (f - 1)) s (m - y * (h + k)) (m - y * (h + k))) :=
  (lemma2_vii hf hg0 hh hk).trans (sum_combinationsWithRep_eq_div _)

/-- **Theorem 1(viii)**: case $g \ge 1, h \ge 1, k \ge 1$, with repaired $w(f, g, h; y - 1)$ and
$\min\{s - yg, g - 1\}_{\le}$, generalizing $3 \le n$, $g \le s$, $h + k \le m$ to `n s m : ℕ`. -/
theorem theorem1_viii {n s m f g h k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    countEqEqEqEq n s m f g h k = ∑ y ∈ validYRange n s m f g h k,
      ((combinationsWithRep f g h (y - 1) * (countLeLeLeLe f g h (f - 1) g h h + y - 1)) / y) *
        (countEqEqEqLe (n - y * f) (s - y * g) (m - y * (h + k)) f g h
            (min (m - y * (h + k)) (k - 1)) +
          countEqEqLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f g
            (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) +
          countEqLeLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f
            (min (s - y * g) (g - 1)) (m - y * (h + k)) (m - y * (h + k)) +
          countLeLeLeLe (n - y * f) (s - y * g) (m - y * (h + k))
            (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * (h + k)) (m - y * (h + k))) :=
  (lemma2_viii hf hg hh hk).trans (sum_combinationsWithRep_eq_div _)

end Lemma2AndTheorem1

/-! ### 2. Errata Counterexamples -/

section Counterexamples

/-- **Refutation of the $\min\{m - yg, g - 1\}_{\le}$ typo in Lemma 2 and Theorem 1 (cases
(ii), (iii), (vi), (viii))**: over $\mathbb{Z}$ at $(3, 2, 0, 1, 1, 0, 0)$ with $y = 1$,
$\min(m - yg, g - 1) = -1 < 0$ while `countEqLeLeLe 2 1 0 1 0 0 0 = 1`; over $\mathbb{N}$ at
$(3, 3, 0, 1, 2, 0, 0)$, `countEqEqEqEq 3 3 0 1 2 0 0 = 2` whereas the unedited sum is
$1 \ne 2$. -/
theorem counterexample_lemma2_iii_m_sub_yg :
    1 ∈ validYRange 3 2 0 1 1 0 0 ∧ min ((0 : ℤ) - 1 * 1) (1 - 1) = -1 ∧
      countEqLeLeLe 2 1 0 1 0 0 0 = 1 ∧ countEqEqEqEq 3 3 0 1 2 0 0 = 2 ∧
      (∑ y ∈ validYRange 3 3 0 1 2 0 0, combinationsWithRep 1 2 0 y *
        (countEqLeLeLe (3 - y * 1) (3 - y * 2) 0 1 (min (0 - y * 2) (2 - 1)) 0 0 +
          countLeLeLeLe (3 - y * 1) (3 - y * 2) 0 (min (3 - y * 1 - 1) (1 - 1))
            (3 - y * 2) 0 0)) = 1 ∧
      countEqEqEqEq 3 3 0 1 2 0 0 ≠
        ∑ y ∈ validYRange 3 3 0 1 2 0 0, combinationsWithRep 1 2 0 y *
          (countEqLeLeLe (3 - y * 1) (3 - y * 2) 0 1 (min (0 - y * 2) (2 - 1)) 0 0 +
            countLeLeLeLe (3 - y * 1) (3 - y * 2) 0 (min (3 - y * 1 - 1) (1 - 1))
              (3 - y * 2) 0 0) := by
  have h3 : countEqLeLeLe 2 1 0 1 0 0 0 = 1 := by rw [countEqLeLeLe_two_one_m, Nat.zero_min]
  have hY : validYRange 3 3 0 1 2 0 0 = {1} := by
    ext y; rw [mem_validYRange_iff_mul_le (by decide), Finset.mem_singleton]; omega
  have hw : combinationsWithRep 1 2 0 1 = 1 := by
    rw [combinationsWithRep_one, ← count_eq_countLeLeLeLe, count_one_zero]
  have h21 : countEqLeLeLe 2 1 0 1 1 0 0 = 2 := by rw [countEqLeLeLe_two_one_m, min_self]
  have h20 : countLeLeLeLe 2 1 0 0 1 0 0 = 0 := lemma4_i_eq_zero_of_two_le (by decide) 1 0 1 0 0
  have h4 : countEqEqEqEq 3 3 0 1 2 0 0 = 2 := by
    rw [lemma2_iii (by decide) (by decide) rfl rfl, hY, Finset.sum_singleton]
    change combinationsWithRep 1 2 0 1 *
      (countEqLeLeLe 2 1 0 1 1 0 0 + countLeLeLeLe 2 1 0 0 1 0 0) = 2
    rw [hw, h21, h20]
  have h5 : (∑ y ∈ validYRange 3 3 0 1 2 0 0, combinationsWithRep 1 2 0 y *
      (countEqLeLeLe (3 - y * 1) (3 - y * 2) 0 1 (min (0 - y * 2) (2 - 1)) 0 0 +
        countLeLeLeLe (3 - y * 1) (3 - y * 2) 0 (min (3 - y * 1 - 1) (1 - 1))
          (3 - y * 2) 0 0)) = 1 := by
    rw [hY, Finset.sum_singleton]
    change combinationsWithRep 1 2 0 1 *
      (countEqLeLeLe 2 1 0 1 0 0 0 + countLeLeLeLe 2 1 0 0 1 0 0) = 1
    rw [hw, h3, h20]
  have hy1 : 1 ∈ validYRange 3 2 0 1 1 0 0 := (mem_validYRange_iff_mul_le (by decide)).mpr
    (by decide)
  exact ⟨hy1, by decide, h3, h4, h5, by omega⟩

/-- **Refutation of the unshifted $w(f, g, h; y)$ typo in Theorem 1(i)–(viii)**: at
$(f, g, h, y) = (2, 1, 0, 1)$, $w(2, 1, 0; 1) = 2$, whereas the unshifted factor equals
$4 \ne 2$, and at $(3, 1, 0, 2, 1, 0, 0)$, `countEqEqEqEq 3 1 0 2 1 0 0 = 2` whereas the
unedited Theorem 1(iii) sum evaluates to $4 \ne 2$. -/
theorem counterexample_theorem1_unshifted_w :
    combinationsWithRep 2 1 0 1 = 2 ∧
      combinationsWithRep 2 1 0 1 * ((countLeLeLeLe 2 1 0 1 1 0 0 + 1 - 1) / 1) = 4 ∧
      combinationsWithRep 2 1 0 1 ≠
        combinationsWithRep 2 1 0 1 * ((countLeLeLeLe 2 1 0 1 1 0 0 + 1 - 1) / 1) ∧
      countEqEqEqEq 3 1 0 2 1 0 0 = 2 ∧
      (∑ y ∈ validYRange 3 1 0 2 1 0 0, combinationsWithRep 2 1 0 y *
        ((countLeLeLeLe 2 1 0 1 1 0 0 + y - 1) / y) *
        (countEqLeLeLe (3 - y * 2) (1 - y * 1) 0 2 (min (1 - y * 1) (1 - 1)) 0 0 +
          countLeLeLeLe (3 - y * 2) (1 - y * 1) 0 (min (3 - y * 2 - 1) (2 - 1))
            (1 - y * 1) 0 0)) = 4 ∧
      countEqEqEqEq 3 1 0 2 1 0 0 ≠
        ∑ y ∈ validYRange 3 1 0 2 1 0 0, combinationsWithRep 2 1 0 y *
          ((countLeLeLeLe 2 1 0 1 1 0 0 + y - 1) / y) *
          (countEqLeLeLe (3 - y * 2) (1 - y * 1) 0 2 (min (1 - y * 1) (1 - 1)) 0 0 +
            countLeLeLeLe (3 - y * 2) (1 - y * 1) 0 (min (3 - y * 2 - 1) (2 - 1))
              (1 - y * 1) 0 0) := by
  have hp2 : countLeLeLeLe 2 1 0 1 1 0 0 = 2 := by
    rw [countLeLeLeLe_two_one_m 1 0 1 0, min_self]
  have hw : combinationsWithRep 2 1 0 1 = 2 := by rw [combinationsWithRep_one, hp2]
  have hmul : combinationsWithRep 2 1 0 1 * ((countLeLeLeLe 2 1 0 1 1 0 0 + 1 - 1) / 1) = 4 := by
    rw [hw, hp2]
  have hY : validYRange 3 1 0 2 1 0 0 = {1} := by
    ext y; rw [mem_validYRange_iff_mul_le (by decide), Finset.mem_singleton]; omega
  have hr1 : countEqLeLeLe 1 0 0 2 0 0 0 = 0 := (lemma4_vi (by decide : 1 ≤ 2)).2.2.2
  have hr2 : countLeLeLeLe 1 0 0 0 0 0 0 = 1 := countLeLeLeLe_one_zero 0 0 0 0
  have hcnt : countEqEqEqEq 3 1 0 2 1 0 0 = 2 := by
    rw [lemma2_iii (by decide) (by decide) rfl rfl, hY, Finset.sum_singleton]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.min_self, Nat.zero_min, hw, hr1, hr2]
  have hsum : (∑ y ∈ validYRange 3 1 0 2 1 0 0, combinationsWithRep 2 1 0 y *
      ((countLeLeLeLe 2 1 0 1 1 0 0 + y - 1) / y) *
      (countEqLeLeLe (3 - y * 2) (1 - y * 1) 0 2 (min (1 - y * 1) (1 - 1)) 0 0 +
        countLeLeLeLe (3 - y * 2) (1 - y * 1) 0 (min (3 - y * 2 - 1) (2 - 1))
          (1 - y * 1) 0 0)) = 4 := by
    rw [hY, Finset.sum_singleton]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.min_self, Nat.zero_min, hmul, hr1, hr2]
  exact ⟨hw, hmul, by omega, hcnt, hsum, by omega⟩

/-- **Refutation of the claim in the proof of Lemma 2 that $p(2, s, m) = 1$ for $s \ge 1$ and
$m \ge 1$**: at $(n, s, m) = (2, 1, 1)$, all bounds hold yet `count 2 1 1 = 2 ≠ 1` (more
generally, $p(2, s, m) = s + 1$ for all $s, m \in \mathbb{N}$). -/
theorem counterexample_lemma2_proof_count_two : count 2 1 1 = 2 ∧ count 2 1 1 ≠ 1 := by
  have h : count 2 1 1 = 2 := by
    rw [count_eq_countLeLeLeLe, show (2 : ℕ) - 1 = 1 from rfl, countLeLeLeLe_two_one_m, min_self]
  exact ⟨h, by omega⟩

end Counterexamples

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
