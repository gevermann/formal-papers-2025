module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun
   Duan, "Symbolic Neural Ordinary Differential Equations", arXiv:2503.08059 (v1),
   https://arxiv.org/abs/2503.08059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-Layer Dictionary Dimension and Multi-Index Counting for SNODEs

Formalizes Theorem `\ref{cal_S}` and the practical dictionary bound in Section 3.3 of
`arXiv:2503.08059v1`: the number of elements $S_d(d_s, q)$ in the first symbolic layer
$\bm{L}_1 = [\bm{u}, \bm{s}, \partial_{x_1}\bm{s}, \dots, \partial_{x_d}\bm{s},
\partial_{x_1 x_1}\bm{s}, \dots]^\top$ containing $d_u$ parameter components and all spatial
partial derivatives of a $d_s$-dimensional state $\bm{s}$ up to multi-index order $q$ in $d$
spatial dimensions.

## Main declarations

* `multiIndexSet`: The finite set of $d$-dimensional multi-indices $\alpha \in \mathbb{N}^d$ with
  total order $\sum_{j=1}^d \alpha_j \le q$.
* `card_multiIndexSet`: Exact stars-and-bars count
  $\lvert\mathrm{multiIndexSet}(d, q)\rvert = \binom{q + d}{d} = \mathrm{multichoose}(d + 1, q)$.
* `symNetInputDim`: Recursive formula $S_d(d_s, q)$ from Theorem `\ref{cal_S}`.
* `symNetInputDim_one`, `symNetInputDim_succ`: Base case $d = 1$ and recurrence $d > 1$ from
  Theorem `\ref{cal_S}`.
* `symNetInputDim_eq_choose`, `symNetInputDim_eq_card`: Closed-form equivalence
  $S_d(d_s, q) = d_s \binom{q + d}{d} + d_u = d_s \lvert\mathrm{multiIndexSet}(d, q)\rvert + d_u$.
* `symNetInputDim_le_of_le_three_four`: Practical bound $S_d(d_s, q) \le 35 d_s + d_u$ for
  $d \le 3$ and $q \le 4$ (with equality at $d = 3, q = 4$).

## Source correspondence

* Section 3.3, Theorem `\ref{cal_S}` and preceding bound ($d \le 3, q \le 4 \implies S_d \le
  35 d_s + d_u$), in
  `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2503.08059v1`).
-/

public section

namespace Papers.arxiv_2503_08059

/-- The finite set of `d`-dimensional multi-indices `α : Fin d → ℕ` of total order
`∑ j, α j ≤ q`. -/
def multiIndexSet (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (q + 1)).filter fun α ↦ ∑ j, α j ≤ q

@[simp, grind =]
lemma mem_multiIndexSet {d q : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexSet d q ↔ ∑ j, α j ≤ q := by
  simp only [multiIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : α j ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Hockey-stick binomial identity
`∑ i ∈ range (q + 1), choose (i + d) d = choose (q + d + 1) (d + 1)`. -/
lemma sum_range_choose_add (d q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), Nat.choose (i + d) d = Nat.choose (q + d + 1) (d + 1) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : q + 1 + d = q + d + 1 := by omega
    rw [h1, Nat.choose_succ_succ (q + d + 1) d, Nat.add_comm]

/-- Bijection decomposing `(d + 1)`-dimensional multi-indices of total order `≤ q` by their
leading coordinate `j ≤ q` and remaining `d`-dimensional multi-index of order `≤ q - j`. -/
private def multiIndexSuccEquiv (d q : ℕ) :
    (Σ j : Fin (q + 1), {β : Fin d → ℕ // β ∈ multiIndexSet d (q - j.1)}) ≃
      {α : Fin (d + 1) → ℕ // α ∈ multiIndexSet (d + 1) q} where
  toFun p := ⟨Fin.cons p.1.1 p.2.1, by
    rw [mem_multiIndexSet, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hβ := mem_multiIndexSet.mp p.2.2
    omega⟩
  invFun α := ⟨⟨α.1 0, by
    have hα := mem_multiIndexSet.mp α.2
    rw [Fin.sum_univ_succ] at hα
    omega⟩, ⟨Fin.tail α.1, by
    rw [mem_multiIndexSet]
    have hα := mem_multiIndexSet.mp α.2
    rw [Fin.sum_univ_succ] at hα
    exact Nat.le_sub_of_add_le' hα⟩⟩
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨β, hβ⟩⟩
    ext i
    · rfl
    · simp [Fin.tail]
  right_inv α := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl

/-- Exact cardinality of the multi-index set of order at most `q` in `d` variables:
`|(multiIndexSet d q)| = Nat.choose (q + d) d`. -/
theorem card_multiIndexSet (d q : ℕ) : (multiIndexSet d q).card = Nat.choose (q + d) d := by
  induction d generalizing q with
  | zero =>
    have huniv : multiIndexSet 0 q = Finset.univ := by
      ext α
      simp only [mem_multiIndexSet, Finset.mem_univ, iff_true]
      exact Nat.zero_le q
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ d ih =>
    have hcard := Fintype.card_congr (multiIndexSuccEquiv d q)
    rw [Fintype.card_coe, Fintype.card_sigma] at hcard
    simp only [Fintype.card_coe, ih] at hcard
    rw [← hcard]
    have hfin : (∑ x : Fin (q + 1), Nat.choose (q - x.1 + d) d) =
        ∑ i ∈ Finset.range (q + 1), Nat.choose (q - i + d) d :=
      Fin.sum_univ_eq_sum_range (fun i ↦ Nat.choose (q - i + d) d) (q + 1)
    rw [hfin]
    have hrefl : ∑ i ∈ Finset.range (q + 1), Nat.choose (q - i + d) d =
        ∑ i ∈ Finset.range (q + 1), Nat.choose (i + d) d := by
      refine Finset.sum_bij (fun i _ ↦ q - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        omega
      · intro b hb
        rw [Finset.mem_range] at hb
        refine ⟨q - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        rfl
    rw [hrefl, sum_range_choose_add]
    ring_nf

/-- Multichoose form of the multi-index count:
`|(multiIndexSet d q)| = Nat.multichoose (d + 1) q`. -/
theorem card_multiIndexSet_eq_multichoose (d q : ℕ) :
    (multiIndexSet d q).card = Nat.multichoose (d + 1) q := by
  rw [card_multiIndexSet, Nat.multichoose_eq]
  have h1 : d + 1 + q - 1 = q + d := by omega
  rw [h1, Nat.choose_symm_add]

/-- Recursive formula `S_d(d_s, q)` for the length of the first SymNet dictionary layer `L_1`
containing `d_u` parameter variables and all spatial partial derivatives up to order `q` of a
`d_s`-dimensional state variable in `d` spatial dimensions (Theorem `\ref{cal_S}`). -/
def symNetInputDim : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, ds, du, _ => ds + du
  | d + 1, ds, du, q =>
      (∑ i ∈ Finset.range (q + 1), (symNetInputDim d ds du i - du)) + du

/-- Base case `d = 1` of Theorem `\ref{cal_S}`: `S_1(d_s, q) = d_s (q + 1) + d_u`. -/
theorem symNetInputDim_one (ds du q : ℕ) :
    symNetInputDim 1 ds du q = ds * (q + 1) + du := by
  simp [symNetInputDim, Nat.mul_comm]

/-- Inductive recurrence `d > 1` of Theorem `\ref{cal_S}`:
`S_{d+1}(d_s, q) = ∑_{i=0}^q (S_d(d_s, i) - d_u) + d_u`. -/
theorem symNetInputDim_succ (d ds du q : ℕ) :
    symNetInputDim (d + 1) ds du q =
      (∑ i ∈ Finset.range (q + 1), (symNetInputDim d ds du i - du)) + du := by
  rfl

/-- Closed-form binomial expression for `S_d(d_s, q)`:
`S_d(d_s, q) = d_s * Nat.choose (q + d) d + d_u`. -/
theorem symNetInputDim_eq_choose (d ds du q : ℕ) :
    symNetInputDim d ds du q = ds * Nat.choose (q + d) d + du := by
  induction d generalizing q with
  | zero =>
    simp [symNetInputDim]
  | succ d ih =>
    rw [symNetInputDim_succ]
    simp only [ih, Nat.add_sub_cancel]
    rw [← Finset.mul_sum, sum_range_choose_add]
    ring_nf

/-- Exact equality between the recursive formula `S_d(d_s, q)` of Theorem `\ref{cal_S}` and the
actual dictionary cardinality `d_s * |(multiIndexSet d q)| + d_u`. -/
theorem symNetInputDim_eq_card (d ds du q : ℕ) :
    symNetInputDim d ds du q = ds * (multiIndexSet d q).card + du := by
  rw [symNetInputDim_eq_choose, card_multiIndexSet]

/-- At `d = 3` and `q = 4`, the first-layer dictionary dimension equals `35 * d_s + d_u`. -/
theorem symNetInputDim_three_four (ds du : ℕ) :
    symNetInputDim 3 ds du 4 = 35 * ds + du := by
  rw [symNetInputDim_eq_choose]
  have h35 : Nat.choose 7 3 = 35 := by decide
  rw [h35, Nat.mul_comm ds 35]

/-- Practical upper bound stated in Section 3.3: for `d ≤ 3` and `q ≤ 4`, the dimension of `L_1`
satisfies `S_d(d_s, q) ≤ 35 * d_s + d_u`. -/
theorem symNetInputDim_le_of_le_three_four {d ds du q : ℕ} (hd : d ≤ 3) (hq : q ≤ 4) :
    symNetInputDim d ds du q ≤ 35 * ds + du := by
  rw [symNetInputDim_eq_choose]
  have h1 : Nat.choose (q + d) d ≤ Nat.choose (4 + d) d :=
    Nat.choose_le_choose d (Nat.add_le_add_right hq d)
  have h2 : Nat.choose (4 + d) d ≤ 35 := by
    interval_cases d <;> decide
  have hle : Nat.choose (q + d) d ≤ 35 := h1.trans h2
  rw [Nat.mul_comm 35 ds]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left ds hle) du

end Papers.arxiv_2503_08059
