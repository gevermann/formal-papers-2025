module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08394.Treewidth

/-!
# Block-Size and Linear-Equality Complexity Bounds for LRPOP

This module formalizes Section 3.5 (`Complexity`) of *Global optimization of low-rank polynomials*
(`arXiv:2512.08394`, lines 589–630):

1. **Ambient vertex count and PSD block dimensions (Equation 19)**:
   - `card_liftedVar`: `Fintype.card (LiftedVar r n) = n * (r + 1)`.
   - `psdBlockDim`: cardinality `Fintype.card (BoundedDegreeIndex σ k)`
     (`= (Fintype.card σ + k).choose k`) of the moment/Gram matrix index set at order `k`.
   - `psdBlockDim_clique_le` and `psdBlockDim_columnBag_le`: whenever `|I_a| ≤ r + 2`, the PSD
     block size satisfies `s_a = Nat.choose (|I_a| + k) k ≤ Nat.choose (r + 2 + k) k`,
     independent of the number of variables `n`.
2. **Separator sizes and overlap equality counts (Equation 20)**:
   - `separatorSize_le_of_not_subset`: for two cliques `I_a, I_b` with `|I_a| ≤ r + 2` and
     `¬ (I_a ⊆ I_b)` (for instance, distinct maximal cliques of a chordal extension of width
     `r + 1`), the separator `S_{ab} = I_a ∩ I_b` has size at most `r + 1`.
   - `symmEntryCount` and `card_upperTriangular_eq_symmEntryCount`: a symmetric `s_h × s_h`
     restricted moment matrix has `s_h * (s_h + 1) / 2` independent entries.
   - `separatorBlockDim_le`, `separatorEqCount_le`, and `totalSeparatorEqCount_le`: per-separator
     moment block dimension `s_h ≤ Nat.choose (r + 1 + k) k`, per-separator equality count
     `≤ symmEntryCount (Nat.choose (r + 1 + k) k)`, and total separator equality count across a
     clique tree of `N ≤ n * (r + 1)` nodes.
3. **Lifting equality multiplier counts (Equation 21)**:
   - `liftingMulDim_le` and `totalLiftingEqCount_le`: for univariate factor degree `d` (`deg h_{l,i}
     ≤ d + 1`) and `|I_a| ≤ r + 2`, the number of clique monomials `q` with `deg(q h_{l,i}) ≤ 2 k`
     satisfies `t_h ≤ Nat.choose (r + 1 + 2 * k - d) (2 * k - d - 1)`, yielding at most
     `n * r * Nat.choose (r + 1 + 2 * k - d) (2 * k - d - 1)` lifting moment equalities across the
     `n * r` constraints `h_{l,i}`, and `≤ n * r * (r + 3)` at the minimal relaxation order
     `k = (d + 2) / 2`.

## Main declarations

- `Papers.«arxiv-2512.08394».card_liftedVar`.
- `Papers.«arxiv-2512.08394».psdBlockDim`,
  `Papers.«arxiv-2512.08394».psdBlockDim_eq_choose`,
  `Papers.«arxiv-2512.08394».psdBlockDim_clique_le`,
  `Papers.«arxiv-2512.08394».psdBlockDim_columnBag_le`.
- `Papers.«arxiv-2512.08394».separatorSize`,
  `Papers.«arxiv-2512.08394».separatorSize_le_of_not_subset`,
  `Papers.«arxiv-2512.08394».symmEntryCount`,
  `Papers.«arxiv-2512.08394».card_upperTriangular_eq_symmEntryCount`,
  `Papers.«arxiv-2512.08394».separatorBlockDim_le`,
  `Papers.«arxiv-2512.08394».separatorEqCount_le`,
  `Papers.«arxiv-2512.08394».totalSeparatorEqCount_le`.
- `Papers.«arxiv-2512.08394».liftingMulDim`,
  `Papers.«arxiv-2512.08394».liftingMulDim_le`,
  `Papers.«arxiv-2512.08394».totalLiftingEqCount_le`,
  `Papers.«arxiv-2512.08394».liftingMulDim_minimalOrder_le`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Section 3.5 (`lines 589–630`):
  - Ambient node count (`line 599`): `card_liftedVar`.
  - Equation (19) (`lines 594–599`): `psdBlockDim`, `psdBlockDim_eq_choose`,
    `psdBlockDim_clique_le`, `psdBlockDim_columnBag_le`.
  - Equation (20) (`lines 602–613`): `separatorSize`, `separatorSize_le_of_not_subset`,
    `symmEntryCount`, `card_upperTriangular_eq_symmEntryCount`, `separatorBlockDim_le`,
    `separatorEqCount_le`, `totalSeparatorEqCount_le`.
  - Equation (21) (`lines 616–628`): `liftingMulDim`, `liftingMulDim_le`,
    `totalLiftingEqCount_le`, `liftingMulDim_minimalOrder_le`.
-/

@[expose] public section

open Optimization.SumOfSquares

namespace Papers.arxiv_2512_08394

/-! ### Ambient Node Count and PSD Block Dimensions (Equation 19) -/

section PSDBlockDimension

/-- Total number of vertices of the low-rank correlative sparsity graph `G_{r,n}` is
`n * (r + 1)`. -/
theorem card_liftedVar (r n : ℕ) :
    Fintype.card (LiftedVar r n) = n * (r + 1) := by
  simp only [LiftedVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Dimension `s = Fintype.card (BoundedDegreeIndex σ k)` of the order-`k` moment/Gram PSD block
indexed by monomials of total degree at most `k` on variable set `σ`. -/
noncomputable def psdBlockDim (σ : Type*) [Fintype σ] (k : ℕ) : ℕ :=
  Fintype.card (BoundedDegreeIndex σ k)

/-- Definitional formula for `psdBlockDim`. -/
theorem psdBlockDim_def (σ : Type*) [Fintype σ] (k : ℕ) :
    psdBlockDim σ k = Fintype.card (BoundedDegreeIndex σ k) := rfl

/-- Exact binomial formula `psdBlockDim σ k = Nat.choose (Fintype.card σ + k) k`. -/
theorem psdBlockDim_eq_choose (σ : Type*) [Fintype σ] (k : ℕ) :
    psdBlockDim σ k = (Fintype.card σ + k).choose k := by
  rw [psdBlockDim_def, card_boundedDegreeIndex, Nat.add_comm, Nat.choose_symm_add]

/-- Monotonicity of `psdBlockDim σ k` with respect to the number of variables `Fintype.card σ`. -/
theorem psdBlockDim_mono_card {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hcard : Fintype.card σ ≤ Fintype.card τ) (k : ℕ) :
    psdBlockDim σ k ≤ psdBlockDim τ k := by
  rw [psdBlockDim_eq_choose, psdBlockDim_eq_choose]
  exact Nat.choose_le_choose k (Nat.add_le_add_right hcard k)

/-- **Section 3.5, Equation (19)**: for any clique `I_a : Finset σ` of cardinality at most `r + 2`,
the order-`k` moment/Gram PSD block dimension satisfies
`s_a = Nat.choose (I_a.card + k) k ≤ Nat.choose (r + 2 + k) k`, independent of `n`. -/
theorem psdBlockDim_clique_le {σ : Type*} {r k : ℕ} (I_a : Finset σ)
    (hcard : I_a.card ≤ r + 2) :
    psdBlockDim I_a k ≤ (r + 2 + k).choose k := by
  rw [psdBlockDim_eq_choose, Fintype.card_coe]
  exact Nat.choose_le_choose k (Nat.add_le_add_right hcard k)

/-- **Equation (19) on the column-elimination clique decomposition**: every bag `columnBag r n p`
has order-`k` PSD block dimension at most `Nat.choose (r + 2 + k) k`. -/
theorem psdBlockDim_columnBag_le (r n k : ℕ) (p : Fin n × Fin (r + 1)) :
    psdBlockDim (columnBag r n p) k ≤ (r + 2 + k).choose k :=
  psdBlockDim_clique_le (columnBag r n p) (card_columnBag_le p)

end PSDBlockDimension

/-! ### Separator Sizes and Overlap Equality Counts (Equation 20) -/

section SeparatorComplexity

/-- Size `|A ∩ B|` of the separator between two cliques `A` and `B`. -/
def separatorSize {σ : Type*} [DecidableEq σ] (A B : Finset σ) : ℕ :=
  (A ∩ B).card

/-- Definitional formula for `separatorSize`. -/
theorem separatorSize_def {σ : Type*} [DecidableEq σ] (A B : Finset σ) :
    separatorSize A B = (A ∩ B).card := rfl

/-- If `A` has cardinality at most `r + 2` and `¬ (A ⊆ B)` (for example, `A` and `B` are distinct
maximal cliques of a chordal extension of width `r + 1`), then `separatorSize A B ≤ r + 1`. -/
theorem separatorSize_le_of_not_subset {σ : Type*} [DecidableEq σ] {r : ℕ} {A B : Finset σ}
    (hcard : A.card ≤ r + 2) (hnsub : ¬ A ⊆ B) :
    separatorSize A B ≤ r + 1 := by
  have hssub : A ∩ B ⊂ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_left, fun heq ↦ hnsub ?_⟩
    rw [← heq]
    exact Finset.inter_subset_right
  have hlt : (A ∩ B).card < A.card := Finset.card_lt_card hssub
  rw [separatorSize_def]
  omega

/-- Number `s * (s + 1) / 2` of independent entries in a symmetric `s × s` matrix. -/
def symmEntryCount (s : ℕ) : ℕ :=
  s * (s + 1) / 2

/-- Definitional formula for `symmEntryCount`. -/
theorem symmEntryCount_def (s : ℕ) :
    symmEntryCount s = s * (s + 1) / 2 := rfl

/-- Monotonicity of `symmEntryCount`. -/
theorem symmEntryCount_mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    symmEntryCount s₁ ≤ symmEntryCount s₂ := by
  rw [symmEntryCount_def, symmEntryCount_def]
  exact Nat.div_le_div_right (Nat.mul_le_mul hs (Nat.add_le_add_right hs 1))

private def upperTriangularStepEquiv (s : ℕ) :
    {p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2} ≃
      {p : Fin s × Fin s // p.1 ≤ p.2} ⊕ Fin (s + 1) where
  toFun p :=
    if hlast : p.1.2 = Fin.last s then
      Sum.inr p.1.1
    else
      have hj : p.1.2.val < s := by
        have hlt := p.1.2.isLt
        have hne : p.1.2.val ≠ s := fun hv ↦ hlast (Fin.ext hv)
        omega
      have hi : p.1.1.val < s := lt_of_le_of_lt p.2 hj
      Sum.inl ⟨(⟨p.1.1.val, hi⟩, ⟨p.1.2.val, hj⟩), p.2⟩
  invFun
    | .inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
    | .inr i => ⟨(i, Fin.last s), Fin.le_last i⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with hlast
    · subst hlast
      rfl
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · rfl
      · rfl
  right_inv x := by
    cases x with
    | inl q =>
      rcases q with ⟨⟨i, j⟩, hij⟩
      have hne : j.castSucc ≠ Fin.last s := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [hne]
    | inr i =>
      simp

/-- The number of upper-triangular pairs `(i, j)` with `i ≤ j` in `Fin s × Fin s` equals
`symmEntryCount s = s * (s + 1) / 2`. -/
theorem card_upperTriangular_eq_symmEntryCount (s : ℕ) :
    Fintype.card {p : Fin s × Fin s // p.1 ≤ p.2} = symmEntryCount s := by
  induction s with
  | zero =>
    simp [symmEntryCount_def]
  | succ k ih =>
    rw [Fintype.card_congr (upperTriangularStepEquiv k), Fintype.card_sum, ih,
      Fintype.card_fin, symmEntryCount_def, symmEntryCount_def]
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_right _ (by omega)]
    have hnum : (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) := by
      calc (k + 1) * (k + 1 + 1)
          = k * (k + 1) + 2 * (k + 1) := by ring
        _ = 2 * q + 2 * (k + 1) := by rw [hq]
        _ = 2 * (q + (k + 1)) := by ring
    rw [hnum, Nat.mul_div_right _ (by omega)]

/-- **Section 3.5, Equation (20) (Restricted moment block dimension)**: when a separator
`S_{ab} = A ∩ B` satisfies `separatorSize A B ≤ r + 1`, its order-`k` restricted moment matrix
dimension satisfies `s_h ≤ Nat.choose (r + 1 + k) k`. -/
theorem separatorBlockDim_le {σ : Type*} [DecidableEq σ] {r k : ℕ} {A B : Finset σ}
    (hsep : separatorSize A B ≤ r + 1) :
    psdBlockDim (A ∩ B : Finset σ) k ≤ (r + 1 + k).choose k := by
  rw [psdBlockDim_eq_choose, Fintype.card_coe]
  exact Nat.choose_le_choose k (Nat.add_le_add_right hsep k)

/-- **Section 3.5, Equation (20) (Per-separator scalar equality count)**: matching the symmetric
restricted moment matrix on `S_{ab} = A ∩ B` requires at most
`symmEntryCount (Nat.choose (r + 1 + k) k)` scalar equalities. -/
theorem separatorEqCount_le {σ : Type*} [DecidableEq σ] {r k : ℕ} {A B : Finset σ}
    (hsep : separatorSize A B ≤ r + 1) :
    symmEntryCount (psdBlockDim (A ∩ B : Finset σ) k) ≤
      symmEntryCount ((r + 1 + k).choose k) :=
  symmEntryCount_mono (separatorBlockDim_le hsep)

/-- **Section 3.5, Equation (20) (Total separator scalar equality count)**: across a clique tree
with `N ≤ n * (r + 1)` bags (`N - 1` edges) and separators of size at most `r + 1`, the total
number of separator consistency equalities is at most
`n * (r + 1) * symmEntryCount (Nat.choose (r + 1 + k) k)`. -/
theorem totalSeparatorEqCount_le {r n k N : ℕ} (hN : N ≤ n * (r + 1)) {s_h : ℕ}
    (hs : s_h ≤ (r + 1 + k).choose k) :
    (N - 1) * symmEntryCount s_h ≤ n * (r + 1) * symmEntryCount ((r + 1 + k).choose k) :=
  Nat.mul_le_mul ((Nat.sub_le N 1).trans hN) (symmEntryCount_mono hs)

end SeparatorComplexity

/-! ### Lifting Equality Multiplier Counts (Equation 21) -/

section LiftingEqualityComplexity

/-- Number `t_h = psdBlockDim σ (2 * k - (d + 1))` of monomial multipliers `q` supported on a
clique `σ` satisfying `deg(q * h_{l, i}) ≤ 2 * k` when `deg(h_{l, i}) = d + 1`. -/
noncomputable def liftingMulDim (σ : Type*) [Fintype σ] (k d : ℕ) : ℕ :=
  psdBlockDim σ (2 * k - (d + 1))

/-- Definitional formula for `liftingMulDim`. -/
theorem liftingMulDim_def (σ : Type*) [Fintype σ] (k d : ℕ) :
    liftingMulDim σ k d = psdBlockDim σ (2 * k - (d + 1)) := rfl

/-- **Section 3.5, Equation (21) (Per-constraint monomial multiplier count)**: for any clique
`I_a : Finset σ` of cardinality at most `r + 2`, univariate factor degree `d`, and relaxation
order `k`,
`t_h = Nat.choose (I_a.card + (2 * k - (d + 1))) (2 * k - (d + 1))`
is bounded above by `Nat.choose (r + 1 + 2 * k - d) (2 * k - d - 1)`.
(Note that strict degree inequality `deg(q * h_{l, i}) < 2 * k` produces at most as many
monomials and therefore satisfies the same upper bound.) -/
theorem liftingMulDim_le {σ : Type*} {r k d : ℕ} (I_a : Finset σ)
    (hcard : I_a.card ≤ r + 2) :
    liftingMulDim I_a k d ≤ (r + 1 + 2 * k - d).choose (2 * k - d - 1) := by
  rw [liftingMulDim_def, psdBlockDim_eq_choose, Fintype.card_coe]
  have hdeg_eq : 2 * k - (d + 1) = 2 * k - d - 1 := by omega
  rw [hdeg_eq]
  rcases lt_or_ge (2 * k) (d + 1) with hlt | hge
  · have hzero : 2 * k - d - 1 = 0 := by omega
    simp [hzero]
  · have htop : I_a.card + (2 * k - d - 1) ≤ r + 1 + 2 * k - d := by omega
    exact Nat.choose_le_choose _ htop

/-- **Section 3.5, Equation (21) (Total lifting equality count)**: across all `n * r` recursive
lifting equations `h_{l, i} = 0` (`l = 1, …, r`, `i = 1, …, n`), the total number of moment
lifting scalar equations is at most
`n * r * Nat.choose (r + 1 + 2 * k - d) (2 * k - d - 1)`. -/
theorem totalLiftingEqCount_le {σ : Type*} {r n k d : ℕ} (I_a : Finset σ)
    (hcard : I_a.card ≤ r + 2) :
    n * r * liftingMulDim I_a k d ≤ n * r * (r + 1 + 2 * k - d).choose (2 * k - d - 1) :=
  Nat.mul_le_mul_left (n * r) (liftingMulDim_le I_a hcard)

/-- **Minimal relaxation order scaling (`k = ⌈(d + 1) / 2⌉ = (d + 2) / 2`)**: at the minimal
relaxation order `k = (d + 2) / 2`, we have `2 * k - d - 1 ≤ 1`, so `t_h ≤ r + 3` and the total
number of lifting equalities is at most `n * r * (r + 3)` (`O(n r^2)`, hence `O(n r^3)`). -/
theorem liftingMulDim_minimalOrder_le {σ : Type*} {r d : ℕ} (I_a : Finset σ)
    (hcard : I_a.card ≤ r + 2) :
    liftingMulDim I_a ((d + 2) / 2) d ≤ r + 3 := by
  refine (liftingMulDim_le I_a hcard).trans ?_
  have hdeg : 2 * ((d + 2) / 2) - d - 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · rw [h0, Nat.choose_zero_right]
    omega
  · rw [h1, Nat.choose_one_right]
    omega

end LiftingEqualityComplexity

end Papers.arxiv_2512_08394
