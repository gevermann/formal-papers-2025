/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04234.BratteliSchurWeyl
public import Papers.arxiv_2509_04234.RedStructure
import Papers.arxiv_2509_04234.KernelExamples
import Mathlib.Tactic

/-!
# General Partition/Remark Wrappers, Symbolic Weyl Dimensions, and Small-(m, n) Checks

Formalizes remaining structural wrappers and Appendix B (`L653`, `L1715`, `L2492–2741`) of
Ramgoolam and Studziński (`arXiv:2509.04234v1`):

* Three-way disjoint partition of `BrauerTriple m n` into `IsExcluded N`, `IsUnmod m n N`, and
  `IsMod m n N` (`\eqref{DisjBRTmnN0}`, `\eqref{DisjBRTmnN}`), plus the `l = 1` empty-`Mod` lemma.
* Remark 1 (`L1715`): `2 * γ.k < l - 1` for `N`-excluded nodes at depth `1 ≤ d ≤ n`.
* General symbolic block-telescoping evaluator for `weylDim N γ hγ` via
  `TauCeti.weylDimension_eq_prod_prod_div`, proving closed-form symbolic polynomials in `N`.
* Exhaustiveness, `stableDim`, symbolic `weylDim`, `NstablePowerIds`, and `NunstablePowerIds`
  verifications for `(m, n) = (2, 1)`, `(2, 2)`, and `(3, 3)`, correcting minor typos in the
  source tables and lists (`L2558`, `L2637–2638`, `L2656`, `L2671`, `L2692–2705`, `L2717–2719`).
-/

public section

namespace Papers.arxiv_2509_04234

open TauCeti
open scoped Nat

/-! ### 1. General Partition, `l = 1`, Depth-`L ≤ m`, and Remark 1 Wrappers -/

section GeneralWrappers

theorem isExcluded_or_isUnmod_or_isMod (m n N : ℕ) (γ : BrauerTriple m n) :
    IsExcluded N γ ∨ IsUnmod m n N γ ∨ IsMod m n N γ :=
  if hγ : IsAdmissible N γ then
    Or.inr ((isAdmissible_iff_isUnmod_or_isMod m n N γ).mp hγ)
  else Or.inl ((not_isAdmissible_iff_isExcluded N γ).mp hγ)

theorem not_isUnmod_of_isExcluded {m n N : ℕ} {γ : BrauerTriple m n} (h : IsExcluded N γ) :
    ¬ IsUnmod m n N γ := fun hu ↦
  (not_isAdmissible_iff_isExcluded N γ).mpr h ((isUnmod_def m n N γ).mp hu).1

theorem not_isMod_of_isExcluded {m n N : ℕ} {γ : BrauerTriple m n} (h : IsExcluded N γ) :
    ¬ IsMod m n N γ := fun hm ↦
  (not_isAdmissible_iff_isExcluded N γ).mpr h ((isMod_def m n N γ).mp hm).1

theorem not_isMod_of_isUnmod {m n N : ℕ} {γ : BrauerTriple m n} (h : IsUnmod m n N γ) :
    ¬ IsMod m n N γ := fun hm ↦ by
  have h0 := ((isUnmod_def m n N γ).mp h).2; have hp := ((isMod_def m n N γ).mp hm).2
  omega

/-- Three-way disjoint partition `\eqref{DisjBRTmnN0}` / `\eqref{DisjBRTmnN}` (`L653`, `L2520`):
`BRT(m, n) = Excl(m, n, N) ⊔ Unmod(m, n, N) ⊔ Mod(m, n, N)`. -/
theorem brauerTriple_partition_three_way (m n N : ℕ) :
    (Finset.univ.filter (IsExcluded (m := m) (n := n) N) ∪
        Finset.univ.filter (IsUnmod m n N) ∪ Finset.univ.filter (IsMod m n N) = Finset.univ) ∧
      Disjoint (Finset.univ.filter (IsExcluded (m := m) (n := n) N))
        (Finset.univ.filter (IsUnmod m n N)) ∧
      Disjoint (Finset.univ.filter (IsExcluded (m := m) (n := n) N))
        (Finset.univ.filter (IsMod m n N)) ∧
      Disjoint (Finset.univ.filter (IsUnmod m n N)) (Finset.univ.filter (IsMod m n N)) := by
  refine ⟨?_, Finset.disjoint_filter.mpr fun γ _ ↦ not_isUnmod_of_isExcluded,
    Finset.disjoint_filter.mpr fun γ _ ↦ not_isMod_of_isExcluded,
    Finset.disjoint_filter.mpr fun γ _ ↦ not_isMod_of_isUnmod⟩
  ext γ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases isExcluded_or_isUnmod_or_isMod m n N γ with h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

/-- Disjoint union decomposition `\eqref{BRThat}` (`L661`, `L2521`):
`\widehat{BRT}(m, n, N) = Unmod(m, n, N) ⊔ Mod(m, n, N)`. -/
theorem hatBRT_partition_unmod_mod (m n N : ℕ) :
    Finset.univ.filter (IsUnmod m n N) ∪ Finset.univ.filter (IsMod m n N) =
      Finset.univ.filter (IsAdmissible (m := m) (n := n) N) := by
  ext γ; simp [isAdmissible_iff_isUnmod_or_isMod]

/-- Cardinality form of `\eqref{DisjBRTmnN0}` / `\eqref{DisjBRTmnN}`:
`|BRT(m, n)| = |Excl(m, n, N)| + |Unmod(m, n, N)| + |Mod(m, n, N)|`. -/
theorem card_brauerTriple_eq_add_unmod_mod (m n N : ℕ) :
    Fintype.card (BrauerTriple m n) =
      (Finset.univ.filter (IsExcluded (m := m) (n := n) N)).card +
        (Finset.univ.filter (IsUnmod m n N)).card + (Finset.univ.filter (IsMod m n N)).card := by
  obtain ⟨hun, h12, h13, h23⟩ := brauerTriple_partition_three_way m n N
  have hc := congrArg Finset.card hun
  rw [Finset.card_univ, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12] at hc
  exact hc.symm

/-- Remark 1 (`L1715`): for any `N`-excluded triple `γ` at depth `d ≥ 1` (`d ≤ n`) with
`N = m + n - l`, `2 * γ.k < l - 1`. -/
theorem two_mul_k_lt_sub_one_of_isExcluded {m n l d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {γ : BrauerTriple m (n - d)} (hγ : IsExcluded (m + n - l) γ) :
    2 * γ.k < l - 1 := by have := two_mul_k_lt_sub_of_isExcluded hdn hγ; omega

/-- For `l = 1` (`N = m + n - 1`), every admissible Brauer triple is unmodified (`L2529`). -/
theorem isUnmod_of_isAdmissible_sub_one {m n : ℕ} {γ : BrauerTriple m n}
    (hγ : IsAdmissible (m + n - 1) γ) : IsUnmod m n (m + n - 1) γ := by
  rw [isUnmod_def, deltaMod_def, Fintype.card_eq_zero_iff]
  refine ⟨hγ, ⟨fun ⟨p, hp⟩ ↦ hp ((isAdmissiblePath_def _ p).mpr fun i ↦ ?_)⟩⟩
  by_cases hi : (i : ℕ) < m + n
  · rw [isAdmissible_def]; have := ht_nodeAt_le m i (p i); omega
  · obtain rfl : i = Fin.last (m + n) := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    rw [bratteliPath_apply_last]; exact (isAdmissible_toNodeAtEnd m n (m + n - 1) γ).mpr hγ

theorem admissiblePathCount_sub_one_eq_stableDim {m n : ℕ} {γ : BrauerTriple m n}
    (hγ : IsAdmissible (m + n - 1) γ) :
    admissiblePathCount m n (m + n - 1) γ = stableDim γ :=
  admissiblePathCount_eq_stableDim_of_isUnmod (isUnmod_of_isAdmissible_sub_one hγ)

private theorem bratteliPath_pos_le_last {m L : ℕ} (hL : L ≤ m) {x : NodeAt m L}
    (p : BratteliPath m L x) :
    ∀ d (i : Fin (L + 1)), (i : ℕ) + d = L → (p i).pos ≤ x.pos ∧ (p i).neg = x.neg
  | 0, i, hi => by
    obtain rfl : i = Fin.last L := Fin.ext (by simp; omega)
    rw [bratteliPath_apply_last]; exact ⟨le_rfl, rfl⟩
  | d + 1, i, hi => by
    let i0 : Fin L := ⟨i, by omega⟩
    have he := (bratteliEdge_iff_lt (by dsimp [i0]; omega : (i0 : ℕ) < m) _ _).mp
      (bratteliPath_step_edge p i0)
    obtain ⟨hp, hn⟩ := bratteliPath_pos_le_last hL p d i0.succ (by dsimp [i0]; omega)
    rw [show i = i0.castSucc from Fin.ext rfl]
    exact ⟨he.2.2.1.trans hp, by rw [← he.2.1, hn]⟩

/-- For levels `L ≤ m`, every path to an `N`-admissible vertex `x : NodeAt m L` is automatically
`N`-admissible, so `admissiblePathCountAt N m L x = standardCount x.pos`. -/
theorem admissiblePathCountAt_of_le {N m L : ℕ} (hL : L ≤ m) {x : NodeAt m L}
    (hx : IsAdmissible N x) : admissiblePathCountAt N m L x = standardCount x.pos := by
  have hall : ∀ p : BratteliPath m L x, IsAdmissiblePath N p := fun p ↦
    (isAdmissiblePath_def N p).mpr fun i ↦ by
      obtain ⟨hp, hn⟩ := bratteliPath_pos_le_last hL p (L - i) i (by have := i.isLt; omega)
      have := YoungDiagram.colLen_le_of_le hp 0; rw [isAdmissible_def, ht_def] at hx ⊢
      rw [hn]; omega
  rw [admissiblePathCountAt_def, Fintype.card_congr (Equiv.subtypeUnivEquiv hall),
    ← pathCount_def, pathCount_of_le hL x]

end GeneralWrappers

/-! ### 2. Symbolic Weyl Dimension Block-Telescoping Evaluator -/

section SymbolicWeylDim

/-- Rational telescoping product over `Finset.Ico m (m + s)` for `1 ≤ m`:
`∏ k ∈ Ico m (m + s), (k + c) / k = (∏ j ∈ range c, (m + s + j)) / ∏ j ∈ range c, (m + j)`. -/
theorem prod_Ico_add_div_self {m : ℕ} (hm : 1 ≤ m) (s c : ℕ) :
    (∏ k ∈ Finset.Ico m (m + s), ((k : ℚ) + c) / (k : ℚ)) =
      (∏ j ∈ Finset.range c, ((m + s : ℚ) + j)) / (∏ j ∈ Finset.range c, ((m : ℚ) + j)) := by
  have qne (a b : ℕ) (h : 0 < a + b) : (a : ℚ) + b ≠ 0 :=
    (by exact_mod_cast h : (0 : ℚ) < (a : ℚ) + b).ne'
  induction c with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.prod_range_zero, div_one]
    exact Finset.prod_eq_one fun k hk ↦
      div_self (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega))
  | succ c ih =>
    have hsplit : (∏ k ∈ Finset.Ico m (m + s), ((k : ℚ) + (c + 1 : ℕ)) / (k : ℚ)) =
        ∏ k ∈ Finset.Ico m (m + s),
          (((k : ℚ) + c) / (k : ℚ)) * (((k : ℚ) + c + 1) / ((k : ℚ) + c)) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hk1 := (Finset.mem_Ico.mp hk).1
        have := qne k 0 (by omega); have := qne k c (by omega); push_cast; field_simp; ring
    have htel : (∏ k ∈ Finset.Ico m (m + s), ((k : ℚ) + c + 1) / ((k : ℚ) + c)) =
        ((m + s : ℚ) + c) / ((m : ℚ) + c) := by
      clear ih hsplit; induction s with
      | zero => simp [qne m c (by omega)]
      | succ s ihs =>
        rw [show m + (s + 1) = (m + s) + 1 by omega, Finset.prod_Ico_succ_top (by omega), ihs]
        have := qne m c (by omega)
        have : (m + s : ℚ) + c ≠ 0 := by rw [← Nat.cast_add]; exact qne (m + s) c (by omega)
        push_cast; field_simp; ring
    have hden_ne : (∏ j ∈ Finset.range c, ((m : ℚ) + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ qne m j (by omega)
    have hmc_ne := qne m c (by omega)
    rw [hsplit, Finset.prod_mul_distrib, ih, htel, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp
/-- Self-interaction product of a Young diagram `μ` across rows `0 ≤ i < j < μ.colLen 0`. -/
def shapeSelfProd (μ : YoungDiagram) : ℚ :=
  ∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.Ico (i + 1) (μ.colLen 0),
    ((μ.rowLen i : ℚ) - μ.rowLen j + ((j : ℚ) - i)) / ((j : ℚ) - i)
/-- Definitional expansion of `shapeSelfProd`. -/
theorem shapeSelfProd_def (μ : YoungDiagram) :
    shapeSelfProd μ = ∏ i ∈ Finset.range (μ.colLen 0), ∏ j ∈ Finset.Ico (i + 1) (μ.colLen 0),
      ((μ.rowLen i : ℚ) - μ.rowLen j + ((j : ℚ) - i)) / ((j : ℚ) - i) := by rfl
private theorem prod_fin_Ioi_eq_prod_range_Ico (N : ℕ) (f : ℕ → ℕ → ℚ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ i ∈ Finset.range N, ∏ j ∈ Finset.Ico (i + 1) N, f i j :=
  Finset.prod_bij (fun (i : Fin N) _ ↦ (i : ℕ)) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ Finset.prod_bij (fun (j : Fin N) _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Finset.mem_Ioi.mp hj, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
        Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Finset.mem_Ico.mp hj).1), rfl⟩) fun _ _ ↦ rfl
private theorem range_eq_Ico_zero (n : ℕ) : Finset.range n = Finset.Ico 0 n := by ext; simp
private theorem prod_range_split_three {N a b : ℕ} (hab : a + b ≤ N) (g : ℕ → ℚ) :
    (∏ i ∈ Finset.range N, g i) = (∏ i ∈ Finset.range a, g i) *
      (∏ i ∈ Finset.Ico a (N - b), g i) * (∏ i ∈ Finset.Ico (N - b) N, g i) := by
  rw [range_eq_Ico_zero, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega : N - b ≤ N),
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..),
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) (by omega : a ≤ N - b),
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..), ← range_eq_Ico_zero]
private theorem prod_Ico_split_three {N a b i : ℕ} (hab : a + b ≤ N) (g : ℕ → ℚ) :
    (∏ j ∈ Finset.Ico (i + 1) N, g j) =
      (∏ j ∈ Finset.Ico (i + 1) a, g j) * (∏ j ∈ Finset.Ico (max (i + 1) a) (N - b), g j) *
      (∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, g j) := by
  by_cases h1 : i + 1 ≤ a
  · rw [max_eq_right h1, max_eq_right (by omega : i + 1 ≤ N - b),
      ← Finset.Ico_union_Ico_eq_Ico (by omega) (by omega : N - b ≤ N),
      Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..),
      ← Finset.Ico_union_Ico_eq_Ico h1 (by omega : a ≤ N - b),
      Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..)]
  · rw [Finset.Ico_eq_empty_of_le (by omega : a ≤ i + 1), Finset.prod_empty, one_mul,
      max_eq_left (Nat.lt_of_not_le h1).le]
    by_cases h2 : i + 1 ≤ N - b
    · rw [max_eq_right h2, ← Finset.Ico_union_Ico_eq_Ico h2 (by omega),
        Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..)]
    · rw [Finset.Ico_eq_empty_of_le (by omega : N - b ≤ i + 1), Finset.prod_empty, one_mul,
        max_eq_left (Nat.lt_of_not_le h2).le]
private theorem prod_Ico_rev_range (N b : ℕ) (hb : b ≤ N) (g : ℕ → ℚ) :
    (∏ j ∈ Finset.Ico (N - b) N, g j) = ∏ r ∈ Finset.range b, g (N - 1 - r) :=
  Finset.prod_bij (fun j _ ↦ N - 1 - j)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun r hr ↦ ⟨N - 1 - r, Finset.mem_Ico.mpr
      (by rw [Finset.mem_range] at hr; omega), by rw [Finset.mem_range] at hr; omega⟩)
    fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 1; omega
private noncomputable def mixedWeightFun {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (i : ℕ) : ℚ :=
  if i < γ.pos.colLen 0 then (γ.pos.rowLen i : ℚ)
  else if i < N - γ.neg.colLen 0 then 0 else -(γ.neg.rowLen (N - 1 - i) : ℚ)
private theorem mixedWeightFun_top {m n N : ℕ} {γ : BrauerTriple m n} {i : ℕ}
    (hi : i < γ.pos.colLen 0) : mixedWeightFun N γ i = γ.pos.rowLen i := ite_eq_left hi
private theorem mixedWeightFun_mid {m n N : ℕ} {γ : BrauerTriple m n} {i : ℕ}
    (hi1 : γ.pos.colLen 0 ≤ i) (hi2 : i < N - γ.neg.colLen 0) : mixedWeightFun N γ i = 0 := by
  rw [mixedWeightFun, ite_eq_right (Nat.not_lt.mpr hi1), ite_eq_left hi2]
private theorem mixedWeightFun_bot {m n N : ℕ} {γ : BrauerTriple m n} {i : ℕ}
    (hi1 : γ.pos.colLen 0 + γ.neg.colLen 0 ≤ N) (hi2 : N - γ.neg.colLen 0 ≤ i) :
    mixedWeightFun N γ i = -(γ.neg.rowLen (N - 1 - i) : ℚ) := by
  rw [mixedWeightFun, ite_eq_right (by omega : ¬ i < γ.pos.colLen 0),
    ite_eq_right (Nat.not_lt.mpr hi2)]
private theorem mixedWeight_cast_rat {m n N : ℕ} (γ : BrauerTriple m n) (hγ : IsAdmissible N γ)
    (i : Fin N) : ((mixedWeight N γ hγ).1 i : ℚ) = mixedWeightFun N γ i := by
  rw [mixedWeight_apply, mixedWeightFun]; split_ifs <;> simp

/-- Master symbolic block-telescoping formula for `weylDim N γ hγ`: separates `Fin N` into
top (`< γ.pos.colLen 0`), middle (`γ.pos.colLen 0 ≤ i < N - γ.neg.colLen 0`), and bottom
(`N - γ.neg.colLen 0 ≤ i`) blocks, collapsing all `N`-dependent middle interactions via
`prod_Ico_add_div_self`. -/
theorem weylDim_cast_rat_eq_block_prod {m n N : ℕ} (γ : BrauerTriple m n)
    (hγ : IsAdmissible N γ) :
    (weylDim N γ hγ : ℚ) =
      shapeSelfProd γ.pos * shapeSelfProd γ.neg *
      (∏ i ∈ Finset.range (γ.pos.colLen 0),
        (∏ t ∈ Finset.range (γ.pos.rowLen i), ((N : ℚ) - γ.neg.colLen 0 - i + t)) /
        (∏ t ∈ Finset.range (γ.pos.rowLen i), (((γ.pos.colLen 0 - i : ℕ) : ℚ) + t))) *
      (∏ r ∈ Finset.range (γ.neg.colLen 0),
        (∏ t ∈ Finset.range (γ.neg.rowLen r), ((N : ℚ) - γ.pos.colLen 0 - r + t)) /
        (∏ t ∈ Finset.range (γ.neg.rowLen r), (((γ.neg.colLen 0 - r : ℕ) : ℚ) + t))) *
      (∏ i ∈ Finset.range (γ.pos.colLen 0),
        ∏ r ∈ Finset.range (γ.neg.colLen 0),
          ((γ.pos.rowLen i : ℚ) + γ.neg.rowLen r + ((N : ℚ) - 1 - r - i)) /
            ((N : ℚ) - 1 - r - i)) := by
  have hab : γ.pos.colLen 0 + γ.neg.colLen 0 ≤ N := isAdmissible_colLen_le hγ
  set a := γ.pos.colLen 0; set b := γ.neg.colLen 0
  let F : ℕ → ℕ → ℚ := fun i j ↦
    (mixedWeightFun N γ i - mixedWeightFun N γ j + ((j : ℚ) - i)) / ((j : ℚ) - i)
  have hmain : (weylDim N γ hγ : ℚ) =
      ∏ i ∈ Finset.range N, ∏ j ∈ Finset.Ico (i + 1) N, F i j := by
    rw [weylDim_def, TauCeti.weylDimension_eq_prod_prod_div]; simp_rw [mixedWeight_cast_rat]
    exact prod_fin_Ioi_eq_prod_range_Ico N F
  rw [hmain]; simp_rw [prod_Ico_split_three hab (F _), Finset.prod_mul_distrib,
    prod_range_split_three hab]
  have hempty {s : Finset ℕ} {g hlo : ℕ → ℕ} (hs : ∀ i ∈ s, g i ≤ hlo i) :
      (∏ i ∈ s, ∏ j ∈ Finset.Ico (hlo i) (g i), F i j) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [Finset.Ico_eq_empty_of_le (hs i hi), Finset.prod_empty]
  have hTT : (∏ i ∈ Finset.range a, ∏ j ∈ Finset.Ico (i + 1) a, F i j) = shapeSelfProd γ.pos :=
    shapeSelfProd_def γ.pos ▸ Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hj
      dsimp only [F]; rw [mixedWeightFun_top hi, mixedWeightFun_top hj.2]
  have hMM : (∏ i ∈ Finset.Ico a (N - b),
      ∏ j ∈ Finset.Ico (max (i + 1) a) (N - b), F i j) = 1 :=
    Finset.prod_eq_one fun i hi ↦ Finset.prod_eq_one fun j hj ↦ by
      rw [Finset.mem_Ico] at hi; rw [max_eq_left (by omega), Finset.mem_Ico] at hj
      have hjne : (j : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : j ≠ i))
      dsimp only [F]; rw [mixedWeightFun_mid hi.1 hi.2, mixedWeightFun_mid (by omega) hj.2]
      simp [div_self hjne]
  have hTM : (∏ i ∈ Finset.range a, ∏ j ∈ Finset.Ico (max (i + 1) a) (N - b), F i j) =
      ∏ i ∈ Finset.range a,
        (∏ t ∈ Finset.range (γ.pos.rowLen i), ((N : ℚ) - b - i + t)) /
        (∏ t ∈ Finset.range (γ.pos.rowLen i), (((a - i : ℕ) : ℚ) + t)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [max_eq_right (by omega : i + 1 ≤ a)]
    have hbij : (∏ j ∈ Finset.Ico a (N - b), F i j) =
        ∏ k ∈ Finset.Ico (a - i) ((a - i) + (N - a - b)),
          ((k : ℚ) + (γ.pos.rowLen i : ℕ)) / (k : ℚ) :=
      Finset.prod_bij (fun j _ ↦ j - i)
        (fun j hj ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k + i, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by omega⟩)
        fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; dsimp only [F]
          rw [mixedWeightFun_top hi, mixedWeightFun_mid hj.1 hj.2, Nat.cast_sub (by omega)]; ring
    rw [hbij, prod_Ico_add_div_self (by omega) (N - a - b) (γ.pos.rowLen i)]
    simp_rw [show ((a - i : ℕ) : ℚ) + ((N - a - b : ℕ) : ℚ) = (N : ℚ) - b - i by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring]
  have hMB : (∏ i ∈ Finset.Ico a (N - b), ∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, F i j) =
      ∏ r ∈ Finset.range b,
        (∏ t ∈ Finset.range (γ.neg.rowLen r), ((N : ℚ) - a - r + t)) /
        (∏ t ∈ Finset.range (γ.neg.rowLen r), (((b - r : ℕ) : ℚ) + t)) := by
    rw [show (∏ i ∈ Finset.Ico a (N - b), ∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, F i j) =
        ∏ i ∈ Finset.Ico a (N - b), ∏ j ∈ Finset.Ico (N - b) N, F i j from
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; rw [max_eq_right (by omega : i + 1 ≤ N - b)],
      Finset.prod_comm, prod_Ico_rev_range N b (by omega)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    have hbij : (∏ i ∈ Finset.Ico a (N - b), F i (N - 1 - r)) =
        ∏ k ∈ Finset.Ico (b - r) ((b - r) + (N - a - b)),
          ((k : ℚ) + (γ.neg.rowLen r : ℕ)) / (k : ℚ) :=
      Finset.prod_bij (fun i _ ↦ (N - 1 - r) - i)
        (fun i hi ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun k hk ↦ ⟨N - 1 - r - k, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega),
          by rw [Finset.mem_Ico] at hk; omega⟩)
        fun i hi ↦ by
          rw [Finset.mem_Ico] at hi; dsimp only [F]
          have hsub : ((N - 1 - r : ℕ) : ℚ) = (N : ℚ) - 1 - r := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rw [mixedWeightFun_mid hi.1 hi.2, mixedWeightFun_bot hab (by omega : N - b ≤ N - 1 - r),
            show N - 1 - (N - 1 - r) = r by omega, Nat.cast_sub (by omega : i ≤ N - 1 - r), hsub]
          ring
    rw [hbij, prod_Ico_add_div_self (by omega) (N - a - b) (γ.neg.rowLen r)]
    simp_rw [show ((b - r : ℕ) : ℚ) + ((N - a - b : ℕ) : ℚ) = (N : ℚ) - a - r by
      rw [← Nat.cast_add, show (b - r : ℕ) + (N - a - b) = N - a - r by omega,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]]
  have hTB : (∏ i ∈ Finset.range a, ∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, F i j) =
      ∏ i ∈ Finset.range a, ∏ r ∈ Finset.range b,
        ((γ.pos.rowLen i : ℚ) + γ.neg.rowLen r + ((N : ℚ) - 1 - r - i)) /
          ((N : ℚ) - 1 - r - i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [max_eq_right (by omega : i + 1 ≤ N - b),
        prod_Ico_rev_range N b (by omega)]
      refine Finset.prod_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
      have hbot := mixedWeightFun_bot hab (by omega : N - b ≤ N - 1 - r)
      dsimp only [F]; rw [mixedWeightFun_top hi, hbot, show N - 1 - (N - 1 - r) = r by omega,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hBB : (∏ i ∈ Finset.Ico (N - b) N, ∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, F i j) =
      shapeSelfProd γ.neg := by
    rw [show (∏ i ∈ Finset.Ico (N - b) N, ∏ j ∈ Finset.Ico (max (i + 1) (N - b)) N, F i j) =
        ∏ i ∈ Finset.Ico (N - b) N, ∏ j ∈ Finset.Ico (i + 1) N, F i j from
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; rw [max_eq_left (by omega : N - b ≤ i + 1)],
      shapeSelfProd_def, Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨N - 1 - p.2, N - 1 - p.1⟩)
      (fun p hp ↦ by rcases p with ⟨i, j⟩; simp_all [Finset.mem_sigma, Finset.mem_Ico]; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hp₁ hp₂
        have h1 : N - 1 - j₁ = N - 1 - j₂ := congrArg Sigma.fst h
        have h2 : N - 1 - i₁ = N - 1 - i₂ := congrArg (fun q : (_ : ℕ) × ℕ ↦ q.2) h
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega)))
      (fun r hr ↦ by
        rcases r with ⟨r₁, r₂⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hr ⊢
        exact ⟨⟨N - 1 - r₂, N - 1 - r₁⟩, by dsimp only; omega,
          Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩)
      fun p hp ↦ by
        rcases p with ⟨i, j⟩; simp only [Finset.mem_sigma, Finset.mem_Ico] at hp; dsimp only [F]
        rw [mixedWeightFun_bot hab hp.1.1, mixedWeightFun_bot hab (by omega : N - b ≤ j),
          Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hTT, hTM, hTB, hMM, hMB, hBB, hempty (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega),
    hempty (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega),
    hempty (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)]; ring

end SymbolicWeylDim

/-! ### 3. Small Young Diagrams, Exhaustiveness, and List-Based Bratteli DP -/

section SmallDiagramsAndDP

/-- Young diagram `[1]` of size `1`. -/
def yd1 : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
theorem yd1_def : yd1 = YoungDiagram.ofPartition (Nat.Partition.indiscrete 1) := by rfl
/-- Young diagram `[2]` of size `2`. -/
def yd2 : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)
theorem yd2_def : yd2 = YoungDiagram.ofPartition (Nat.Partition.indiscrete 2) := by rfl
/-- Young diagram `[1, 1]` of size `2`. -/
def yd11 : YoungDiagram := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)
theorem yd11_def : yd11 = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2) := by rfl
/-- Young diagram `[3]` of size `3`. -/
def yd3 : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)
theorem yd3_def : yd3 = YoungDiagram.ofPartition (Nat.Partition.indiscrete 3) := by rfl
/-- Young diagram `[2, 1]` of size `3`. -/
def yd21 : YoungDiagram := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
theorem yd21_def :
    yd21 = YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) := by rfl
/-- Young diagram `[1, 1, 1]` of size `3`. -/
def yd111 : YoungDiagram := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)
theorem yd111_def : yd111 = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3) := by rfl

private theorem sort_replicate_one_ge (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 :=
  List.eq_replicate_iff.mpr ⟨by rw [Multiset.length_sort, Multiset.card_replicate],
    fun _ hb ↦ Multiset.eq_of_mem_replicate ((Multiset.mem_sort (· ≥ ·)).mp hb)⟩
private theorem rowLen_indiscrete {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).rowLen i = if i = 0 then k else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts hk, Multiset.sort_singleton]
  rcases i with _ | i <;> rfl
private theorem colLen_zero_indiscrete {k : ℕ} (hk : k ≠ 0) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete k)).colLen 0 = 1 := by
  rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts hk,
    Multiset.card_singleton]
private theorem rowLen_ones (k i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).rowLen i =
      if i < k then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, sort_replicate_one_ge,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
private theorem colLen_zero_ones (k : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).colLen 0 = k := by
  rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate]
@[simp] theorem rowLen_yd1 (i : ℕ) : yd1.rowLen i = if i = 0 then 1 else 0 :=
  rowLen_indiscrete (by decide) i
@[simp] theorem colLen_zero_yd1 : yd1.colLen 0 = 1 := colLen_zero_indiscrete (by decide)
@[simp] theorem card_yd1 : yd1.card = 1 := by rw [yd1_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd1 : standardCount yd1 = 1 :=
  TauCeti.standardCount_eq_one_of_colLen_le_one colLen_zero_yd1.le
@[simp] theorem rowLen_yd2 (i : ℕ) : yd2.rowLen i = if i = 0 then 2 else 0 :=
  rowLen_indiscrete (by decide) i
@[simp] theorem colLen_zero_yd2 : yd2.colLen 0 = 1 := colLen_zero_indiscrete (by decide)
@[simp] theorem card_yd2 : yd2.card = 2 := by rw [yd2_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd2 : standardCount yd2 = 1 :=
  TauCeti.standardCount_eq_one_of_colLen_le_one colLen_zero_yd2.le
@[simp] theorem rowLen_yd11 (i : ℕ) : yd11.rowLen i = if i < 2 then 1 else 0 := rowLen_ones 2 i
@[simp] theorem colLen_zero_yd11 : yd11.colLen 0 = 2 := colLen_zero_ones 2
@[simp] theorem card_yd11 : yd11.card = 2 := by rw [yd11_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd11 : standardCount yd11 = 1 :=
  TauCeti.standardCount_eq_one_of_rowLen_le_one (by simp)
@[simp] theorem rowLen_yd3 (i : ℕ) : yd3.rowLen i = if i = 0 then 3 else 0 :=
  rowLen_indiscrete (by decide) i
@[simp] theorem colLen_zero_yd3 : yd3.colLen 0 = 1 := colLen_zero_indiscrete (by decide)
@[simp] theorem card_yd3 : yd3.card = 3 := by rw [yd3_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd3 : standardCount yd3 = 1 :=
  TauCeti.standardCount_eq_one_of_colLen_le_one colLen_zero_yd3.le
@[simp] theorem rowLen_yd21 (i : ℕ) :
    yd21.rowLen i = if i = 0 then 2 else if i = 1 then 1 else 0 := by
  rw [yd21_def, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rcases i with _ | _ | i <;> rfl
@[simp] theorem colLen_zero_yd21 : yd21.colLen 0 = 2 := by
  rw [yd21_def, YoungDiagram.colLen_zero_ofPartition,
    TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl
@[simp] theorem card_yd21 : yd21.card = 3 := by rw [yd21_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd21 : standardCount yd21 = 2 := by
  have hc : yd21.corners = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, YoungDiagram.mem_iff_lt_rowLen, rowLen_yd21]
    rcases i with _ | _ | i <;> simp; omega
  have h01 : yd21.IsCorner (0, 1) := YoungDiagram.mem_corners.mp (by rw [hc]; simp)
  have h10 : yd21.IsCorner (1, 0) := YoungDiagram.mem_corners.mp (by rw [hc]; simp)
  rw [TauCeti.standardCount_eq_sum_corners (by rw [card_yd21]; omega), hc, Finset.sum_pair
    (by decide), TauCeti.standardCount_eq_one_of_rowLen_le_one (by simp [h01.rowLen_erase]),
    TauCeti.standardCount_eq_one_of_colLen_le_one (by simp [h10.colLen_erase])]
@[simp] theorem rowLen_yd111 (i : ℕ) : yd111.rowLen i = if i < 3 then 1 else 0 := rowLen_ones 3 i
@[simp] theorem colLen_zero_yd111 : yd111.colLen 0 = 3 := colLen_zero_ones 3
@[simp] theorem card_yd111 : yd111.card = 3 := by rw [yd111_def, YoungDiagram.card_ofPartition]
@[simp] theorem standardCount_yd111 : standardCount yd111 = 1 :=
  TauCeti.standardCount_eq_one_of_rowLen_le_one (by simp)
private theorem rowLen3_yd :
    (yd1.rowLen 0 = 1 ∧ yd1.rowLen 1 = 0 ∧ yd1.rowLen 2 = 0) ∧
    (yd2.rowLen 0 = 2 ∧ yd2.rowLen 1 = 0 ∧ yd2.rowLen 2 = 0) ∧
    (yd11.rowLen 0 = 1 ∧ yd11.rowLen 1 = 1 ∧ yd11.rowLen 2 = 0) ∧
    (yd3.rowLen 0 = 3 ∧ yd3.rowLen 1 = 0 ∧ yd3.rowLen 2 = 0) ∧
    (yd21.rowLen 0 = 2 ∧ yd21.rowLen 1 = 1 ∧ yd21.rowLen 2 = 0) ∧
    (yd111.rowLen 0 = 1 ∧ yd111.rowLen 1 = 1 ∧ yd111.rowLen 2 = 1) ∧
    ((⊥ : YoungDiagram).rowLen 0 = 0 ∧ (⊥ : YoungDiagram).rowLen 1 = 0 ∧
      (⊥ : YoungDiagram).rowLen 2 = 0) := by simp
private theorem standardCount_bot : standardCount (⊥ : YoungDiagram) = 1 :=
  TauCeti.standardCount_eq_one_of_colLen_le_one (by simp)
private theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  have := card_delFirstCol_add_colLen μ; omega
private theorem eq_of_rowLen_three {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    (hν : ν.colLen 0 ≤ 3) (h0 : μ.rowLen 0 = ν.rowLen 0) (h1 : μ.rowLen 1 = ν.rowLen 1)
    (h2 : μ.rowLen 2 = ν.rowLen 2) : μ = ν := by
  apply YoungDiagram.rowLen_injective; funext i; rcases i with _ | _ | _ | i
  exacts [h0, h1, h2,
    by rw [μ.rowLen_eq_zero_of_colLen_le (by omega), ν.rowLen_eq_zero_of_colLen_le (by omega)]]
private theorem rowLen_sum_three {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3) :
    μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 := by
  rw [μ.card_eq_sum_range_rowLen hμ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
private theorem card_three_bounds {μ : YoungDiagram} (h : μ.card ≤ 3) :
    μ.colLen 0 ≤ 3 ∧ μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 ∧
      μ.rowLen 1 ≤ μ.rowLen 0 ∧ μ.rowLen 2 ≤ μ.rowLen 1 :=
  have hc := (colLen_zero_le_card μ).trans h
  ⟨hc, rowLen_sum_three hc, μ.rowLen_anti 0 1 (by omega), μ.rowLen_anti 1 2 (by omega)⟩
theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ := by
  ext c; have hc : μ.cells = ∅ := Finset.card_eq_zero.mp h
  have hc' : (⊥ : YoungDiagram).cells = ∅ := YoungDiagram.cells_bot; simp [hc, hc']
theorem eq_yd1_of_card_eq_one {μ : YoungDiagram} (h : μ.card = 1) : μ = yd1 := by
  obtain ⟨hc, hs, h01, h12⟩ := card_three_bounds (by omega : μ.card ≤ 3)
  refine eq_of_rowLen_three hc (by simp) ?_ ?_ ?_ <;> simp <;> omega
theorem eq_yd2_or_yd11_of_card_eq_two {μ : YoungDiagram} (h : μ.card = 2) :
    μ = yd2 ∨ μ = yd11 := by
  obtain ⟨hc, hs, h01, h12⟩ := card_three_bounds (by omega : μ.card ≤ 3)
  by_cases h0 : μ.rowLen 0 = 2
  · exact Or.inl (eq_of_rowLen_three hc (by simp) (by simp [h0]) (by simp; omega) (by simp; omega))
  · exact Or.inr
      (eq_of_rowLen_three hc (by simp) (by simp; omega) (by simp; omega) (by simp; omega))
theorem eq_yd3_or_yd21_or_yd111_of_card_eq_three {μ : YoungDiagram} (h : μ.card = 3) :
    μ = yd3 ∨ μ = yd21 ∨ μ = yd111 := by
  obtain ⟨hc, hs, h01, h12⟩ := card_three_bounds (by omega : μ.card ≤ 3)
  by_cases h0 : μ.rowLen 0 = 3
  · exact Or.inl (eq_of_rowLen_three hc (by simp) (by simp [h0]) (by simp; omega) (by simp; omega))
  · by_cases h0' : μ.rowLen 0 = 2
    · exact Or.inr (Or.inl (eq_of_rowLen_three hc (by simp)
        (by simp [h0']) (by simp; omega) (by simp; omega)))
    · exact Or.inr (Or.inr (eq_of_rowLen_three hc (by simp)
        (by simp; omega) (by simp; omega) (by simp; omega)))
private abbrev Sig3 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private def tripleSig {m n : ℕ} (γ : BrauerTriple m n) : Sig3 :=
  (γ.k, γ.pos.rowLen 0, γ.pos.rowLen 1, γ.pos.rowLen 2,
    γ.neg.rowLen 0, γ.neg.rowLen 1, γ.neg.rowLen 2)
private theorem tripleSig_toNodeAtEnd {m n : ℕ} (γ : BrauerTriple m n) :
    tripleSig (toNodeAtEnd m n γ) = tripleSig γ := by
  simp only [tripleSig, toNodeAtEnd_k, toNodeAtEnd_pos, toNodeAtEnd_neg]
private theorem le_iff_rowLen_three {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ 3) :
    μ ≤ ν ↔ μ.rowLen 0 ≤ ν.rowLen 0 ∧ μ.rowLen 1 ≤ ν.rowLen 1 ∧ μ.rowLen 2 ≤ ν.rowLen 2 := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  rcases i with _ | _ | _ | i
  exacts [h0, h1, h2, by rw [μ.rowLen_eq_zero_of_colLen_le (by omega)]; exact Nat.zero_le _]
/-- Exhaustive list-based step recurrence for `admissiblePathCountAt`. -/
theorem admissiblePathCountAt_succ_eq_sum_list {N m L : ℕ} {xs : List (NodeAt m L)}
    (hnodup : xs.Nodup) (hmem : ∀ x : NodeAt m L, IsAdmissible N x → x ∈ xs)
    (y : NodeAt m (L + 1)) :
    admissiblePathCountAt N m (L + 1) y = if IsAdmissible N y then
        (xs.map fun x ↦ if BratteliEdge m L x y then admissiblePathCountAt N m L x else 0).sum
      else 0 := by
  rw [admissiblePathCountAt_succ]
  by_cases hy : IsAdmissible N y
  · rw [ite_eq_left hy, ite_eq_left hy, ← List.sum_toFinset _ hnodup]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    by_cases hxadm : IsAdmissible N x
    · exact absurd (List.mem_toFinset.mpr (hmem x hxadm)) hx
    · rw [admissiblePathCountAt_eq_zero_of_not_isAdmissible hxadm, ite_self]
  · rw [ite_eq_right hy, ite_eq_right hy]
theorem weylDim_congr_shapes {m₁ n₁ m₂ n₂ N : ℕ} {γ₁ : BrauerTriple m₁ n₁}
    {γ₂ : BrauerTriple m₂ n₂} (hp : γ₁.pos = γ₂.pos) (hn : γ₁.neg = γ₂.neg)
    (h₁ : IsAdmissible N γ₁) (h₂ : IsAdmissible N γ₂) : weylDim N γ₁ h₁ = weylDim N γ₂ h₂ := by
  rw [weylDim_def, weylDim_def]; congr 1; ext i; rw [mixedWeight_apply, mixedWeight_apply, hp, hn]
private noncomputable def shapeBlockProd (N opp : ℕ) (μ : YoungDiagram) : ℚ :=
  shapeSelfProd μ * ∏ i ∈ Finset.range (μ.colLen 0),
    (∏ t ∈ Finset.range (μ.rowLen i), ((N : ℚ) - opp - i + t)) /
    (∏ t ∈ Finset.range (μ.rowLen i), (((μ.colLen 0 - i : ℕ) : ℚ) + t))
private noncomputable def shapeCrossProd (N : ℕ) (μ ν : YoungDiagram) : ℚ :=
  ∏ i ∈ Finset.range (μ.colLen 0), ∏ r ∈ Finset.range (ν.colLen 0),
    ((μ.rowLen i : ℚ) + ν.rowLen r + ((N : ℚ) - 1 - r - i)) / ((N : ℚ) - 1 - r - i)
private theorem weylDim_rat_eq_shapeProd {m n N : ℕ} (γ : BrauerTriple m n)
    (hγ : IsAdmissible N γ) : (weylDim N γ hγ : ℚ) =
      shapeBlockProd N (γ.neg.colLen 0) γ.pos * shapeBlockProd N (γ.pos.colLen 0) γ.neg *
      shapeCrossProd N γ.pos γ.neg := by
  rw [weylDim_cast_rat_eq_block_prod γ hγ, shapeBlockProd, shapeBlockProd, shapeCrossProd]; ring
private theorem nat_div_of_rat_eq_div {w num d : ℕ} (hd : 0 < d)
    (h : (w : ℚ) = (num : ℚ) / (d : ℚ)) : w = num / d := by
  have hmul : (w : ℚ) * d = num := by rw [h, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  rw [← (by exact_mod_cast hmul : w * d = num), Nat.mul_div_cancel _ hd]
private theorem weylDim_eq_div_of_rat {m n N num d : ℕ} (γ : BrauerTriple m n)
    (hγ : IsAdmissible N γ) (hd : 0 < d)
    (h : shapeBlockProd N (γ.neg.colLen 0) γ.pos * shapeBlockProd N (γ.pos.colLen 0) γ.neg *
      shapeCrossProd N γ.pos γ.neg = (num : ℚ) / (d : ℚ)) : weylDim N γ hγ = num / d :=
  nat_div_of_rat_eq_div hd (by rw [weylDim_rat_eq_shapeProd, h])
private theorem shapeCrossProd_comm (N : ℕ) (μ ν : YoungDiagram) :
    shapeCrossProd N μ ν = shapeCrossProd N ν μ := by
  rw [shapeCrossProd, shapeCrossProd, Finset.prod_comm]
  exact Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun i _ ↦ by ring
theorem weylDim_swap_shapes {m₁ n₁ m₂ n₂ N : ℕ} {γ₁ : BrauerTriple m₁ n₁}
    {γ₂ : BrauerTriple m₂ n₂} (hp : γ₁.pos = γ₂.neg) (hn : γ₁.neg = γ₂.pos)
    (h₁ : IsAdmissible N γ₁) (h₂ : IsAdmissible N γ₂) : weylDim N γ₁ h₁ = weylDim N γ₂ h₂ :=
  Nat.cast_injective (R := ℚ) <| by
    rw [weylDim_rat_eq_shapeProd γ₁ h₁, weylDim_rat_eq_shapeProd γ₂ h₂, hp, hn,
      shapeCrossProd_comm]; ring
private theorem shapeBlockProd_bot (N opp : ℕ) : shapeBlockProd N opp ⊥ = 1 := by
  simp [shapeBlockProd, shapeSelfProd_def]
private theorem shapeBlockProd_yd1 (N opp : ℕ) : shapeBlockProd N opp yd1 = (N : ℚ) - opp := by
  simp [shapeBlockProd, shapeSelfProd_def]
private theorem shapeBlockProd_yd2 (N opp : ℕ) :
    shapeBlockProd N opp yd2 = ((N : ℚ) - opp) * ((N : ℚ) - opp + 1) / 2 := by
  simp [shapeBlockProd, shapeSelfProd_def, Finset.prod_range_succ]; ring
private theorem shapeBlockProd_yd11 (N opp : ℕ) :
    shapeBlockProd N opp yd11 = ((N : ℚ) - opp) * ((N : ℚ) - opp - 1) / 2 := by
  simp [shapeBlockProd, shapeSelfProd_def, Finset.prod_range_succ,
    show Finset.Ico 1 2 = {1} by decide]
private theorem shapeBlockProd_yd3 (N opp : ℕ) : shapeBlockProd N opp yd3 =
    ((N : ℚ) - opp) * ((N : ℚ) - opp + 1) * ((N : ℚ) - opp + 2) / 6 := by
  simp [shapeBlockProd, shapeSelfProd_def, Finset.prod_range_succ]; ring
private theorem shapeBlockProd_yd21 (N opp : ℕ) : shapeBlockProd N opp yd21 =
    ((N : ℚ) - opp - 1) * ((N : ℚ) - opp) * ((N : ℚ) - opp + 1) / 3 := by
  simp [shapeBlockProd, shapeSelfProd_def, Finset.prod_range_succ,
    show Finset.Ico 1 2 = {1} by decide]; ring
private theorem shapeBlockProd_yd111 (N opp : ℕ) : shapeBlockProd N opp yd111 =
    ((N : ℚ) - opp) * ((N : ℚ) - opp - 1) * ((N : ℚ) - opp - 2) / 6 := by
  simp [shapeBlockProd, shapeSelfProd_def, Finset.prod_range_succ,
    show Finset.Ico 1 3 = {1, 2} by decide, show Finset.Ico 2 3 = {2} by decide]; ring
private def mkT {m n : ℕ} (k : ℕ) (pos neg : YoungDiagram)
    (hk : k ≤ min m n := by decide) (hp : pos.card = m - k := by simp)
    (hn : neg.card = n - k := by simp) : BrauerTriple m n := ⟨k, hk, pos, neg, hp, hn⟩
private theorem mkT_k {m n : ℕ} (k : ℕ) (pos neg : YoungDiagram) (hk hp hn) :
    (mkT (m := m) (n := n) k pos neg hk hp hn).k = k := rfl
private theorem mkT_pos {m n : ℕ} (k : ℕ) (pos neg : YoungDiagram) (hk hp hn) :
    (mkT (m := m) (n := n) k pos neg hk hp hn).pos = pos := rfl
private theorem mkT_neg {m n : ℕ} (k : ℕ) (pos neg : YoungDiagram) (hk hp hn) :
    (mkT (m := m) (n := n) k pos neg hk hp hn).neg = neg := rfl
private theorem adm_le {m n N k0 : ℕ} {γ : BrauerTriple m n} (h0 : ht γ = k0)
    (h : IsAdmissible N γ) : ∃ k, N = k + k0 :=
  Nat.exists_eq_add_of_le' (by simpa [isAdmissible_def, h0] using h)
private theorem sum_univ_eq_list_map {α : Type*} [Fintype α]
    {xs : List α} (hn : xs.Nodup) (hm : ∀ a : α, a ∈ xs) (f : α → ℕ) :
    (∑ a : α, f a) = (xs.map f).sum := by
  classical
  rw [← List.sum_toFinset f hn, Finset.eq_univ_iff_forall.mpr fun a ↦ List.mem_toFinset.mpr (hm a)]
private theorem card_eq_length_of_nodup_mem {α : Type*} [Fintype α]
    {xs : List α} (hn : xs.Nodup) (hm : ∀ a : α, a ∈ xs) : Fintype.card α = xs.length := by
  classical
  rw [← Finset.card_univ, ← Finset.eq_univ_iff_forall.mpr fun a ↦ List.mem_toFinset.mpr (hm a),
    List.toFinset_card_of_nodup hn]
private def bratteliEdgeBool3 (a b : Sig3) : Bool :=
  (Nat.beq b.1 a.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 &&
    Nat.beq a.2.2.2.1 b.2.2.2.1 && Nat.ble a.2.2.2.2.1 b.2.2.2.2.1 &&
    Nat.ble a.2.2.2.2.2.1 b.2.2.2.2.2.1 && Nat.ble a.2.2.2.2.2.2 b.2.2.2.2.2.2 &&
    Nat.beq (b.2.2.2.2.1 + b.2.2.2.2.2.1 + b.2.2.2.2.2.2)
      (a.2.2.2.2.1 + a.2.2.2.2.2.1 + a.2.2.2.2.2.2 + 1)) ||
  (Nat.beq b.1 (a.1 + 1) && Nat.beq a.2.2.2.2.1 b.2.2.2.2.1 &&
    Nat.beq a.2.2.2.2.2.1 b.2.2.2.2.2.1 && Nat.beq a.2.2.2.2.2.2 b.2.2.2.2.2.2 &&
    Nat.ble b.2.1 a.2.1 && Nat.ble b.2.2.1 a.2.2.1 && Nat.ble b.2.2.2.1 a.2.2.2.1 &&
    Nat.beq (a.2.1 + a.2.2.1 + a.2.2.2.1) (b.2.1 + b.2.2.1 + b.2.2.2.1 + 1))
private theorem eq_symm_iff_rowLen_three {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    (hν : ν.colLen 0 ≤ 3) :
    ν = μ ↔ μ.rowLen 0 = ν.rowLen 0 ∧ μ.rowLen 1 = ν.rowLen 1 ∧ μ.rowLen 2 = ν.rowLen 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ eq_of_rowLen_three hν hμ h0.symm h1.symm h2.symm⟩
private theorem bratteliEdge_ge_iff_bool3 {m L : ℕ} (hL : m ≤ L) (hm : m ≤ 3)
    (hn : L + 1 - m ≤ 3) (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔ bratteliEdgeBool3 (tripleSig a) (tripleSig b) = true := by
  have hap : a.pos.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [a.card_pos]; omega)
  have hbp : b.pos.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [b.card_pos]; omega)
  have han : a.neg.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [a.card_neg]; omega)
  have hbn : b.neg.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [b.card_neg]; omega)
  rw [bratteliEdge_iff_ge hL, eq_symm_iff_rowLen_three hap hbp, eq_symm_iff_rowLen_three han hbn,
    le_iff_rowLen_three han, le_iff_rowLen_three hbp, rowLen_sum_three hap, rowLen_sum_three hbp,
    rowLen_sum_three han, rowLen_sum_three hbn]
  simp only [bratteliEdgeBool3, tripleSig, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
    Nat.ble_eq, and_assoc]
private def shapeHt3 (r0 r1 r2 : ℕ) : ℕ :=
  if 0 < r2 then 3 else if 0 < r1 then 2 else if 0 < r0 then 1 else 0
private theorem colLen_zero_eq_shapeHt3 {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3) :
    μ.colLen 0 = shapeHt3 (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) := by
  have hm (i : ℕ) : 0 < μ.rowLen i ↔ i < μ.colLen 0 := by
    rw [← μ.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; rw [shapeHt3]; split_ifs <;> omega
private def sigHt (s : Sig3) : ℕ :=
  shapeHt3 s.2.1 s.2.2.1 s.2.2.2.1 + shapeHt3 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
private theorem isAdmissible_nodeAt_iff_sigHt {m L N : ℕ} (hm : m ≤ 3) (hn : L - m ≤ 3)
    (x : NodeAt m L) : IsAdmissible N x ↔ sigHt (tripleSig x) ≤ N := by
  have hp : x.pos.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [x.card_pos]; omega)
  have hq : x.neg.colLen 0 ≤ 3 := (colLen_zero_le_card _).trans (by rw [x.card_neg]; omega)
  rw [isAdmissible_def, ht_def, colLen_zero_eq_shapeHt3 hp, colLen_zero_eq_shapeHt3 hq,
    sigHt, tripleSig]
private def dpStep3 (N : ℕ) (prev : List (Sig3 × ℕ)) (y : Sig3) : ℕ :=
  if sigHt y ≤ N then (prev.map fun p ↦ if bratteliEdgeBool3 p.1 y then p.2 else 0).sum else 0
private theorem admissiblePathCountAt_succ_eq_dpStep3 {N m L : ℕ} (hL : m ≤ L)
    (hm : m ≤ 3) (hn : L + 1 - m ≤ 3) {xs : List (NodeAt m L)} (hnodup : xs.Nodup)
    (hmem : ∀ x : NodeAt m L, IsAdmissible N x → x ∈ xs) (y : NodeAt m (L + 1)) :
    admissiblePathCountAt N m (L + 1) y =
      dpStep3 N (xs.map fun x ↦ (tripleSig x, admissiblePathCountAt N m L x)) (tripleSig y) := by
  rw [admissiblePathCountAt_succ_eq_sum_list hnodup hmem y, dpStep3, List.map_map]
  have hy := isAdmissible_nodeAt_iff_sigHt hm hn y (N := N)
  by_cases hadm : IsAdmissible N y
  · rw [ite_eq_left hadm, ite_eq_left (hy.mp hadm)]; congr 1
    exact List.map_congr_left fun x _ ↦ by
      simp only [Function.comp_apply, bratteliEdge_ge_iff_bool3 hL hm hn]
  · rw [ite_eq_right hadm, ite_eq_right (fun h ↦ hadm (hy.mpr h))]
private theorem dp_step_map {N m L : ℕ} (hL : m ≤ L) (hm : m ≤ 3) (hn : L + 1 - m ≤ 3)
    {xs : List (NodeAt m L)} (hx : xs.Nodup) (hm1 : ∀ x : NodeAt m L, x ∈ xs)
    {v : List (Sig3 × ℕ)}
    (hv : (xs.map fun x ↦ (tripleSig x, admissiblePathCountAt N m L x)) = v)
    {ys : List (NodeAt m (L + 1))} {ss : List Sig3} (hss : ys.map tripleSig = ss) :
    (ys.map fun y ↦ (tripleSig y, admissiblePathCountAt N m (L + 1) y)) =
      ss.map fun s ↦ (s, dpStep3 N v s) := by
  subst hss; simp only [List.map_map]; exact List.map_congr_left fun y _ ↦ by
    dsimp only [Function.comp_apply]
    rw [admissiblePathCountAt_succ_eq_dpStep3 hL hm hn hx (fun x _ ↦ hm1 x), hv]
private theorem dp_step_end {N m n' : ℕ} (hm : m ≤ 3) (hn : n' + 1 ≤ 3)
    {xs : List (NodeAt m (m + n'))} (hx : xs.Nodup) (hm1 : ∀ x : NodeAt m (m + n'), x ∈ xs)
    {v : List (Sig3 × ℕ)}
    (hv : (xs.map fun x ↦ (tripleSig x, admissiblePathCountAt N m (m + n') x)) = v)
    {ys : List (BrauerTriple m (n' + 1))} {ss : List Sig3} (hss : ys.map tripleSig = ss) :
    ys.map (admissiblePathCount m (n' + 1) N) = ss.map (dpStep3 N v) := by
  subst hss; simp only [List.map_map]; exact List.map_congr_left fun γ _ ↦ by
    rw [← admissiblePathCountAt_end]; dsimp only [Function.comp_apply]
    exact (admissiblePathCountAt_succ_eq_dpStep3 (Nat.le_add_right m n') hm (by omega) hx
      (fun x _ ↦ hm1 x) _).trans (by rw [hv, tripleSig_toNodeAtEnd])
private theorem admissiblePathCountAt_le_eq_dp {N m : ℕ} (hm : m ≤ 3) (x : NodeAt m m) :
    admissiblePathCountAt N m m x = if sigHt (tripleSig x) ≤ N then standardCount x.pos else 0 := by
  have hiff := isAdmissible_nodeAt_iff_sigHt hm (by omega) x (N := N)
  by_cases hx : IsAdmissible N x
  · rw [admissiblePathCountAt_of_le le_rfl hx, ite_eq_left (hiff.mp hx)]
  · rw [admissiblePathCountAt_eq_zero_of_not_isAdmissible hx,
      ite_eq_right (fun h ↦ hx (hiff.mpr h))]
private theorem isUnmod_of_pathCount_eq {m n N : ℕ} {γ : BrauerTriple m n}
    (hγ : IsAdmissible N γ) (h : admissiblePathCount m n N γ = stableDim γ) : IsUnmod m n N γ :=
  (isUnmod_def m n N γ).mpr
    ⟨hγ, by have := admissiblePathCount_add_deltaMod_eq_stableDim m n N γ; omega⟩
private theorem isMod_of_pathCount_lt {m n N : ℕ} {γ : BrauerTriple m n}
    (hγ : IsAdmissible N γ) (h : admissiblePathCount m n N γ < stableDim γ) : IsMod m n N γ :=
  (isMod_def m n N γ).mpr
    ⟨hγ, by have := admissiblePathCount_add_deltaMod_eq_stableDim m n N γ; omega⟩
private theorem isAdmissible_mkT {m n N k : ℕ} {p q : YoungDiagram} {hk hp hn}
    (h : p.colLen 0 + q.colLen 0 ≤ N) : IsAdmissible N (mkT (m := m) (n := n) k p q hk hp hn) := by
  simpa [isAdmissible_def, ht_def, mkT_pos, mkT_neg] using h
private theorem isExcluded_mkT {m n N k : ℕ} {p q : YoungDiagram} {hk hp hn}
    (h : N < p.colLen 0 + q.colLen 0) : IsExcluded N (mkT (m := m) (n := n) k p q hk hp hn) := by
  simpa [isExcluded_def, ht_def, mkT_pos, mkT_neg] using h
private theorem forall_isExcluded {m n N : ℕ} {l : List (BrauerTriple m n)}
    (hl : (l.map ht).all (Nat.ble (N + 1)) = true) : ∀ γ ∈ l, IsExcluded N γ := fun γ h ↦
  (isExcluded_def N γ).mpr (Nat.ble_eq.mp (List.all_eq_true.mp hl (ht γ) (List.mem_map_of_mem h)))
private theorem forall_isUnmod_sub_one {m n : ℕ} {l : List (BrauerTriple m n)}
    (hl : (l.map ht).all (Nat.ble · (m + n - 1)) = true) :
    ∀ γ ∈ l, IsUnmod m n (m + n - 1) γ := fun γ h ↦
  isUnmod_of_isAdmissible_sub_one ((isAdmissible_def _ _).mpr
    (Nat.ble_eq.mp (List.all_eq_true.mp hl (ht γ) (List.mem_map_of_mem h))))
private theorem forall_isUnmod_of_eq {m n N : ℕ} {l : List (BrauerTriple m n)}
    (hl : (l.map fun γ ↦ Nat.ble (ht γ) N &&
      Nat.beq (admissiblePathCount m n N γ) (stableDim γ)).all id = true) :
    ∀ γ ∈ l, IsUnmod m n N γ := fun γ h ↦ by
  have hb := List.all_eq_true.mp hl _ (List.mem_map_of_mem h)
  simp only [id_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
  exact isUnmod_of_pathCount_eq ((isAdmissible_def N γ).mpr hb.1) hb.2
private theorem forall_isMod_of_lt {m n N : ℕ} {l : List (BrauerTriple m n)}
    (hl : (l.map fun γ ↦ Nat.ble (ht γ) N &&
      Nat.ble (admissiblePathCount m n N γ + 1) (stableDim γ)).all id = true) :
    ∀ γ ∈ l, IsMod m n N γ := fun γ h ↦ by
  have hb := List.all_eq_true.mp hl _ (List.mem_map_of_mem h)
  simp only [id_eq, Bool.and_eq_true, Nat.ble_eq] at hb
  exact isMod_of_pathCount_lt ((isAdmissible_def N γ).mpr hb.1) hb.2
private theorem weylDim_congr_val {m₁ n₁ m₂ n₂ N v : ℕ} {γ₁ : BrauerTriple m₁ n₁}
    {γ₂ : BrauerTriple m₂ n₂} (h₁ : IsAdmissible N γ₁) (hv : ∀ h₂, weylDim N γ₂ h₂ = v)
    (hp : γ₁.pos = γ₂.pos := by rfl) (hn : γ₁.neg = γ₂.neg := by rfl) : weylDim N γ₁ h₁ = v :=
  (weylDim_congr_shapes hp hn h₁ (by simpa [isAdmissible_def, ht_def, hp, hn] using h₁)).trans
    (hv _)
private theorem weylDim_swap_val {m₁ n₁ m₂ n₂ N v : ℕ} {γ₁ : BrauerTriple m₁ n₁}
    {γ₂ : BrauerTriple m₂ n₂} (h₁ : IsAdmissible N γ₁) (hv : ∀ h₂, weylDim N γ₂ h₂ = v)
    (hp : γ₁.pos = γ₂.neg := by rfl) (hn : γ₁.neg = γ₂.pos := by rfl) : weylDim N γ₁ h₁ = v :=
  (weylDim_swap_shapes hp hn h₁
    (by simpa [isAdmissible_def, ht_def, hp, hn, add_comm] using h₁)).trans (hv _)

end SmallDiagramsAndDP

/-! ### 4. Appendix B Case `(m, n) = (2, 1)` (`L2544–2585`) -/

section Case21

/-- Triple `γ₁ = (0, [2], [1]) ∈ BRT(2, 1)`. -/
def triple21_1 : BrauerTriple 2 1 := mkT 0 yd2 yd1
/-- Triple `γ₂ = (0, [1²], [1]) ∈ BRT(2, 1)`. -/
def triple21_2 : BrauerTriple 2 1 := mkT 0 yd11 yd1
/-- Triple `γ₃ = (1, [1], []) ∈ BRT(2, 1)` (correcting the source typo `(0, [], [])` at `L2558`). -/
def triple21_3 : BrauerTriple 2 1 := mkT 1 yd1 ⊥
/-- Exhaustive list of all Brauer triples in `BRT(2, 1)`. -/
def allTriples21 : List (BrauerTriple 2 1) := [triple21_1, triple21_2, triple21_3]

theorem allTriples21_nodup : allTriples21.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples21, List.map_cons, List.map_nil, tripleSig, triple21_1, triple21_2,
    triple21_3, mkT_k, mkT_pos, mkT_neg, rowLen3_yd]; norm_num
theorem mem_allTriples21 (γ : BrauerTriple 2 1) : γ ∈ allTriples21 := by
  simp only [allTriples21, List.mem_cons, List.mem_nil_iff, or_false]
  rcases hk : γ.k with _ | _ | k
  · rcases eq_yd2_or_yd11_of_card_eq_two (by rw [γ.card_pos, hk]) with hp | hp <;>
      simp [BrauerTriple.ext_iff, hk, hp, eq_yd1_of_card_eq_one (by rw [γ.card_neg, hk]),
        triple21_1, triple21_2, mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_yd1_of_card_eq_one (by rw [γ.card_pos, hk]),
      eq_bot_of_card_eq_zero (by rw [γ.card_neg, hk]), triple21_3, mkT_k, mkT_pos, mkT_neg]
  · have := γ.hk; omega
theorem card_brauerTriple_2_1 : Fintype.card (BrauerTriple 2 1) = 3 :=
  card_eq_length_of_nodup_mem allTriples21_nodup mem_allTriples21
theorem stableDim_triple21 :
    stableDim triple21_1 = 1 ∧ stableDim triple21_2 = 1 ∧ stableDim triple21_3 = 2 := by
  simp only [stableDim_eq_choose_mul_standardCount, triple21_1, triple21_2, triple21_3, mkT_k,
    mkT_pos, mkT_neg, standardCount_yd2, standardCount_yd11, standardCount_yd1, standardCount_bot]
  decide
theorem weylDim_triple21_1 {N : ℕ} (hγ : IsAdmissible N triple21_1) :
    weylDim N triple21_1 hγ = N * (N + 2) * (N - 1) / 2 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 2) (by simp [ht_def, triple21_1, mkT_pos, mkT_neg]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple21_1, mkT_pos, mkT_neg, shapeBlockProd_yd2, shapeBlockProd_yd1,
    shapeCrossProd, colLen_zero_yd2, colLen_zero_yd1, rowLen_yd2, rowLen_yd1,
    Finset.prod_range_one, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
  push_cast [show k + 2 - 1 = k + 1 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple21_2 {N : ℕ} (hγ : IsAdmissible N triple21_2) :
    weylDim N triple21_2 hγ = N * (N + 1) * (N - 2) / 2 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 3) (by simp [ht_def, triple21_2, mkT_pos, mkT_neg]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple21_2, mkT_pos, mkT_neg, shapeBlockProd_yd11, shapeBlockProd_yd1,
    shapeCrossProd, colLen_zero_yd11, colLen_zero_yd1, rowLen_yd11, rowLen_yd1,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  push_cast [show k + 3 - 2 = k + 1 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple21_3 {N : ℕ} (hγ : IsAdmissible N triple21_3) :
    weylDim N triple21_3 hγ = N := Nat.cast_injective (R := ℚ) <| by
  simp only [weylDim_rat_eq_shapeProd, triple21_3, mkT_pos, mkT_neg, shapeBlockProd_yd1,
    shapeBlockProd_bot, shapeCrossProd, colLen_zero_yd1, YoungDiagram.colLen_bot,
    Finset.prod_range_zero, Finset.prod_const_one, mul_one, Nat.cast_zero, sub_zero]

/-- Stable power identity `\eqref{NstablePowerIds}` for `(2, 1)` (`N ≥ 3`):
`N^3 = N(N+2)(N-1)/2 + N(N+1)(N-2)/2 + 2N`. -/
theorem case21_stable_identity {N : ℕ} (hN : 3 ≤ N) :
    N ^ 3 = N * (N + 2) * (N - 1) / 2 + N * (N + 1) * (N - 2) / 2 + 2 * N := by
  have h := NstablePowerIds (m := 2) (n := 1) (N := N) hN
  rw [sum_univ_eq_list_map allTriples21_nodup mem_allTriples21] at h
  simp only [allTriples21, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    weylDim_triple21_1, weylDim_triple21_2, weylDim_triple21_3, stableDim_triple21.1,
    stableDim_triple21.2.1, stableDim_triple21.2.2, Nat.reduceAdd, mul_one] at h; linarith
theorem case21_N2 :
    IsExcluded 2 triple21_2 ∧ IsUnmod 2 1 2 triple21_1 ∧ IsUnmod 2 1 2 triple21_3 ∧
      (∀ γ : BrauerTriple 2 1, ¬ IsMod 2 1 2 γ) ∧
      weylDim 2 triple21_1 (by simp [isAdmissible_def, ht_def, triple21_1, mkT_pos, mkT_neg]) *
        stableDim triple21_1 +
      weylDim 2 triple21_3 (by simp [isAdmissible_def, ht_def, triple21_3, mkT_pos, mkT_neg]) *
        stableDim triple21_3 = 4 + 4 ∧ (2 : ℕ) ^ 3 = 4 + 4 := by
  refine ⟨isExcluded_mkT (by simp), isUnmod_of_isAdmissible_sub_one (isAdmissible_mkT (by simp)),
    isUnmod_of_isAdmissible_sub_one (isAdmissible_mkT (by simp)), not_isMod_sub_one 2 1,
    ?_, by decide⟩
  rw [weylDim_triple21_1, weylDim_triple21_3, stableDim_triple21.1, stableDim_triple21.2.2]
private def allTriples20 : List (NodeAt 2 2) := [mkT 0 yd2 ⊥, mkT 0 yd11 ⊥]
private theorem allTriples20_nodup : allTriples20.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples20, List.map_cons, List.map_nil, tripleSig, mkT_k, mkT_pos, mkT_neg,
    rowLen3_yd]; norm_num
private theorem mem_allTriples20 (x : NodeAt 2 2) : x ∈ allTriples20 := by
  have hk : x.k = 0 := by have := x.hk; omega
  have hn := eq_bot_of_card_eq_zero (by rw [x.card_neg, hk])
  rcases eq_yd2_or_yd11_of_card_eq_two (by rw [x.card_pos, hk]; simp) with hp | hp <;>
    simp [allTriples20, BrauerTriple.ext_iff, hk, hp, hn, mkT_k, mkT_pos, mkT_neg]
private def vals20 (N : ℕ) : List (Sig3 × ℕ) :=
  [((0, 2, 0, 0, 0, 0, 0), if 1 ≤ N then 1 else 0),
   ((0, 1, 1, 0, 0, 0, 0), if 2 ≤ N then 1 else 0)]
private theorem vals20_eq (N : ℕ) :
    (allTriples20.map fun x ↦ (tripleSig x, admissiblePathCountAt N 2 2 x)) = vals20 N := by
  simp only [allTriples20, List.map_cons, List.map_nil,
    admissiblePathCountAt_le_eq_dp (N := N) (m := 2) (by decide), tripleSig, mkT_k, mkT_pos,
    mkT_neg, standardCount_yd2, standardCount_yd11, rowLen3_yd, vals20, sigHt, shapeHt3]; norm_num
private theorem admissiblePathCount_2_1_eq_dp (N : ℕ) (γ : BrauerTriple 2 1) :
    admissiblePathCount 2 1 N γ = dpStep3 N (vals20 N) (tripleSig γ) := by
  rw [← admissiblePathCountAt_end, admissiblePathCountAt_succ_eq_dpStep3 (le_refl 2) (by decide)
    (by decide) allTriples20_nodup (fun y _ ↦ mem_allTriples20 y), vals20_eq, tripleSig_toNodeAtEnd]
theorem case21_N1 :
    IsExcluded 1 triple21_1 ∧ IsExcluded 1 triple21_2 ∧
      admissiblePathCount 2 1 1 triple21_3 = 1 ∧ IsMod 2 1 1 triple21_3 ∧
      weylDim 1 triple21_3 (by simp [isAdmissible_def, ht_def, triple21_3, mkT_pos, mkT_neg]) *
        admissiblePathCount 2 1 1 triple21_3 = 1 * (2 - 1) ∧ (1 : ℕ) ^ 3 = 1 * (2 - 1) := by
  have hpc : admissiblePathCount 2 1 1 triple21_3 = 1 := by
    rw [admissiblePathCount_2_1_eq_dp]
    simp only [tripleSig, triple21_3, mkT_k, mkT_pos, mkT_neg, rowLen3_yd]; decide
  refine ⟨isExcluded_mkT (by simp), isExcluded_mkT (by simp), hpc,
    isMod_of_pathCount_lt (isAdmissible_mkT (by simp)) (by rw [hpc, stableDim_triple21.2.2]; omega),
    by rw [weylDim_triple21_3, hpc], by decide⟩

end Case21

/-! ### 5. Appendix B Case `(m, n) = (2, 2)` (`L2587–2640`) -/

section Case22

/-- Triple `γ₁ = (0, [2], [2]) ∈ BRT(2, 2)`. -/
def triple22_1 : BrauerTriple 2 2 := mkT 0 yd2 yd2
/-- Triple `γ₂ = (0, [2], [1²]) ∈ BRT(2, 2)`. -/
def triple22_2 : BrauerTriple 2 2 := mkT 0 yd2 yd11
/-- Triple `γ₃ = (0, [1²], [2]) ∈ BRT(2, 2)`. -/
def triple22_3 : BrauerTriple 2 2 := mkT 0 yd11 yd2
/-- Triple `γ₄ = (0, [1²], [1²]) ∈ BRT(2, 2)`. -/
def triple22_4 : BrauerTriple 2 2 := mkT 0 yd11 yd11
/-- Triple `γ₅ = (1, [1], [1]) ∈ BRT(2, 2)`. -/
def triple22_5 : BrauerTriple 2 2 := mkT 1 yd1 yd1
/-- Triple `γ₆ = (2, [], []) ∈ BRT(2, 2)`. -/
def triple22_6 : BrauerTriple 2 2 := mkT 2 ⊥ ⊥
/-- Exhaustive list of all Brauer triples in `BRT(2, 2)`. -/
def allTriples22 : List (BrauerTriple 2 2) :=
  [triple22_1, triple22_2, triple22_3, triple22_4, triple22_5, triple22_6]
theorem allTriples22_nodup : allTriples22.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples22, List.map_cons, List.map_nil, tripleSig, triple22_1, triple22_2,
    triple22_3, triple22_4, triple22_5, triple22_6, mkT_k, mkT_pos, mkT_neg, rowLen3_yd]; norm_num
theorem mem_allTriples22 (γ : BrauerTriple 2 2) : γ ∈ allTriples22 := by
  simp only [allTriples22, List.mem_cons, List.mem_nil_iff, or_false]
  rcases hk : γ.k with _ | _ | _ | k
  · rcases eq_yd2_or_yd11_of_card_eq_two (by rw [γ.card_pos, hk]) with hp | hp <;>
      rcases eq_yd2_or_yd11_of_card_eq_two (by rw [γ.card_neg, hk]) with hn | hn <;>
      simp [BrauerTriple.ext_iff, hk, hp, hn, triple22_1, triple22_2, triple22_3, triple22_4,
        mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_yd1_of_card_eq_one (by rw [γ.card_pos, hk]),
      eq_yd1_of_card_eq_one (by rw [γ.card_neg, hk]), triple22_5, mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_bot_of_card_eq_zero (by rw [γ.card_pos, hk]),
      eq_bot_of_card_eq_zero (by rw [γ.card_neg, hk]), triple22_6, mkT_k, mkT_pos, mkT_neg]
  · have := γ.hk; omega
theorem card_brauerTriple_2_2 : Fintype.card (BrauerTriple 2 2) = 6 :=
  card_eq_length_of_nodup_mem allTriples22_nodup mem_allTriples22
theorem stableDim_triple22 :
    stableDim triple22_1 = 1 ∧ stableDim triple22_2 = 1 ∧ stableDim triple22_3 = 1 ∧
      stableDim triple22_4 = 1 ∧ stableDim triple22_5 = 4 ∧ stableDim triple22_6 = 2 := by
  simp only [stableDim_eq_choose_mul_standardCount, triple22_1, triple22_2, triple22_3, triple22_4,
    triple22_5, triple22_6, mkT_k, mkT_pos, mkT_neg, standardCount_yd2, standardCount_yd11,
    standardCount_yd1, standardCount_bot]; decide
theorem weylDim_triple22_1 {N : ℕ} (hγ : IsAdmissible N triple22_1) :
    weylDim N triple22_1 hγ = N ^ 2 * (N - 1) * (N + 3) / 4 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 2) (by simp [ht_def, triple22_1, mkT_pos, mkT_neg]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple22_1, mkT_pos, mkT_neg, shapeBlockProd_yd2, shapeCrossProd, colLen_zero_yd2,
    rowLen_yd2, Finset.prod_range_one, ↓reduceIte, Nat.cast_ofNat]
  push_cast [show k + 2 - 1 = k + 1 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple22_2 {N : ℕ} (hγ : IsAdmissible N triple22_2) :
    weylDim N triple22_2 hγ = (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 3) (by simp [ht_def, triple22_2, mkT_pos, mkT_neg]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple22_2, mkT_pos, mkT_neg, shapeBlockProd_yd2, shapeBlockProd_yd11, shapeCrossProd,
    colLen_zero_yd2, colLen_zero_yd11, rowLen_yd2, rowLen_yd11, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, ↓reduceIte]
  push_cast [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  ring_nf; field_simp; ring
theorem weylDim_triple22_3 {N : ℕ} (hγ : IsAdmissible N triple22_3) :
    weylDim N triple22_3 hγ = (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 :=
  weylDim_swap_val hγ (@weylDim_triple22_2 N)
theorem weylDim_triple22_4 {N : ℕ} (hγ : IsAdmissible N triple22_4) :
    weylDim N triple22_4 hγ = N ^ 2 * (N - 3) * (N + 1) / 4 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 4) (by simp [ht_def, triple22_4, mkT_pos, mkT_neg]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple22_4, mkT_pos, mkT_neg, shapeBlockProd_yd11, shapeCrossProd, colLen_zero_yd11,
    rowLen_yd11, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  push_cast [show k + 4 - 3 = k + 1 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple22_5 {N : ℕ} (hγ : IsAdmissible N triple22_5) :
    weylDim N triple22_5 hγ = N ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 2) (by simp [ht_def, triple22_5, mkT_pos, mkT_neg]) hγ
  refine Nat.cast_injective (R := ℚ) ?_
  simp only [weylDim_rat_eq_shapeProd, triple22_5, mkT_pos, mkT_neg, shapeBlockProd_yd1,
    shapeCrossProd, colLen_zero_yd1, rowLen_yd1, Finset.prod_range_one, ↓reduceIte, Nat.cast_one]
  rw [show (k + 2) ^ 2 = (k + 1) * (k + 3) + 1 by ring, Nat.add_sub_cancel]
  push_cast; ring_nf; field_simp; ring
theorem weylDim_triple22_6 {N : ℕ} (hγ : IsAdmissible N triple22_6) :
    weylDim N triple22_6 hγ = 1 := Nat.cast_injective (R := ℚ) <| by
  simp only [weylDim_rat_eq_shapeProd, triple22_6, mkT_pos, mkT_neg, shapeBlockProd_bot,
    shapeCrossProd, YoungDiagram.colLen_bot, Finset.prod_range_zero, Finset.prod_const_one,
    mul_one, Nat.cast_one]

/-- Stable power identity `\eqref{stabid22}` (`N ≥ 4`). -/
theorem case22_stable_identity {N : ℕ} (hN : 4 ≤ N) :
    N ^ 4 = N ^ 2 * (N - 1) * (N + 3) / 4 + (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 +
      (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 + N ^ 2 * (N - 3) * (N + 1) / 4 +
      4 * (N ^ 2 - 1) + 2 := by
  have h := NstablePowerIds (m := 2) (n := 2) (N := N) hN
  rw [sum_univ_eq_list_map allTriples22_nodup mem_allTriples22] at h
  simp only [allTriples22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    weylDim_triple22_1, weylDim_triple22_2, weylDim_triple22_3, weylDim_triple22_4,
    weylDim_triple22_5, weylDim_triple22_6, stableDim_triple22.1, stableDim_triple22.2.1,
    stableDim_triple22.2.2.1, stableDim_triple22.2.2.2.1, stableDim_triple22.2.2.2.2.1,
    stableDim_triple22.2.2.2.2.2, Nat.reduceAdd, mul_one] at h; linarith
private def sigs21 : List Sig3 :=
  [(0, 2, 0, 0, 1, 0, 0), (0, 1, 1, 0, 1, 0, 0), (1, 1, 0, 0, 0, 0, 0)]
private def vals21 (N : ℕ) : List (Sig3 × ℕ) := sigs21.map fun s ↦ (s, dpStep3 N (vals20 N) s)
private def sigs22 : List Sig3 :=
  [(0, 2, 0, 0, 2, 0, 0), (0, 2, 0, 0, 1, 1, 0), (0, 1, 1, 0, 2, 0, 0),
   (0, 1, 1, 0, 1, 1, 0), (1, 1, 0, 0, 1, 0, 0), (2, 0, 0, 0, 0, 0, 0)]
private theorem pathCounts22_eq (N : ℕ) :
    allTriples22.map (admissiblePathCount 2 2 N) = sigs22.map (dpStep3 N (vals21 N)) :=
  dp_step_end (by decide) (by decide) allTriples21_nodup mem_allTriples21
    (dp_step_map (le_refl 2) (by decide) (by decide) allTriples20_nodup mem_allTriples20
      (vals20_eq N) (by simp [allTriples21, sigs21, tripleSig, triple21_1, triple21_2,
        triple21_3, mkT_k, mkT_pos, mkT_neg]))
    (by simp [allTriples22, sigs22, tripleSig, triple22_1, triple22_2, triple22_3, triple22_4,
      triple22_5, triple22_6, mkT_k, mkT_pos, mkT_neg])
theorem case22_N3 :
    IsExcluded 3 triple22_4 ∧
      IsUnmod 2 2 3 triple22_1 ∧ IsUnmod 2 2 3 triple22_2 ∧ IsUnmod 2 2 3 triple22_3 ∧
      IsUnmod 2 2 3 triple22_5 ∧ IsUnmod 2 2 3 triple22_6 ∧
      (∀ γ : BrauerTriple 2 2, ¬ IsMod 2 2 3 γ) ∧
      weylDim 3 triple22_1 (by simp [isAdmissible_def, ht_def, triple22_1, mkT_pos, mkT_neg]) *
        stableDim triple22_1 +
      weylDim 3 triple22_2 (by simp [isAdmissible_def, ht_def, triple22_2, mkT_pos, mkT_neg]) *
        stableDim triple22_2 +
      weylDim 3 triple22_3 (by simp [isAdmissible_def, ht_def, triple22_3, mkT_pos, mkT_neg]) *
        stableDim triple22_3 +
      weylDim 3 triple22_5 (by simp [isAdmissible_def, ht_def, triple22_5, mkT_pos, mkT_neg]) *
        stableDim triple22_5 +
      weylDim 3 triple22_6 (by simp [isAdmissible_def, ht_def, triple22_6, mkT_pos, mkT_neg]) *
        stableDim triple22_6 = 27 + 10 + 10 + 32 + 2 ∧ (3 : ℕ) ^ 4 = 27 + 10 + 10 + 32 + 2 := by
  have u {γ : BrauerTriple 2 2} (h : IsAdmissible 3 γ) := isUnmod_of_isAdmissible_sub_one h
  refine ⟨isExcluded_mkT (by simp), u (isAdmissible_mkT (by simp)), u (isAdmissible_mkT (by simp)),
    u (isAdmissible_mkT (by simp)), u (isAdmissible_mkT (by simp)), u (isAdmissible_mkT (by simp)),
    not_isMod_sub_one 2 2, ?_, by decide⟩
  rw [weylDim_triple22_1, weylDim_triple22_2, weylDim_triple22_3, weylDim_triple22_5,
    weylDim_triple22_6, stableDim_triple22.1, stableDim_triple22.2.1, stableDim_triple22.2.2.1,
    stableDim_triple22.2.2.2.2.1, stableDim_triple22.2.2.2.2.2]; decide
theorem case22_N2 :
    IsExcluded 2 triple22_2 ∧ IsExcluded 2 triple22_3 ∧ IsExcluded 2 triple22_4 ∧
      IsUnmod 2 2 2 triple22_1 ∧ IsUnmod 2 2 2 triple22_6 ∧
      admissiblePathCount 2 2 2 triple22_5 = 3 ∧ IsMod 2 2 2 triple22_5 ∧
      weylDim 2 triple22_1 (by simp [isAdmissible_def, ht_def, triple22_1, mkT_pos, mkT_neg]) *
        admissiblePathCount 2 2 2 triple22_1 +
      weylDim 2 triple22_5 (by simp [isAdmissible_def, ht_def, triple22_5, mkT_pos, mkT_neg]) *
        admissiblePathCount 2 2 2 triple22_5 +
      weylDim 2 triple22_6 (by simp [isAdmissible_def, ht_def, triple22_6, mkT_pos, mkT_neg]) *
        admissiblePathCount 2 2 2 triple22_6 = 5 + 9 + 2 ∧ (2 : ℕ) ^ 4 = 5 + 9 + 2 := by
  have hpc : allTriples22.map (admissiblePathCount 2 2 2) = [1, 0, 0, 0, 3, 2] := by
    rw [pathCounts22_eq]; decide
  simp only [allTriples22, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpc
  rcases hpc with ⟨p1, _, _, _, p5, p6⟩
  refine ⟨isExcluded_mkT (by simp), isExcluded_mkT (by simp), isExcluded_mkT (by simp),
    isUnmod_of_pathCount_eq (isAdmissible_mkT (by simp)) (by rw [p1, stableDim_triple22.1]),
    isUnmod_of_pathCount_eq (isAdmissible_mkT (by simp)) (by rw [p6, stableDim_triple22.2.2.2.2.2]),
    p5, isMod_of_pathCount_lt (isAdmissible_mkT (by simp))
      (by rw [p5, stableDim_triple22.2.2.2.2.1]; omega), ?_, by decide⟩
  rw [weylDim_triple22_1, weylDim_triple22_5, weylDim_triple22_6, p1, p5, p6]; decide

/-- Case `(2, 2)` at `N = 1` (`l = 3`), correcting the source typos `γ_7` and `1^3 = 1` at
`L2637–2638` to `γ_6 = (2, [], [])` and `1^4 = 1`. -/
theorem case22_N1 :
    IsExcluded 1 triple22_1 ∧ IsExcluded 1 triple22_2 ∧ IsExcluded 1 triple22_3 ∧
      IsExcluded 1 triple22_4 ∧ IsExcluded 1 triple22_5 ∧
      admissiblePathCount 2 2 1 triple22_6 = 1 ∧ IsMod 2 2 1 triple22_6 ∧
      weylDim 1 triple22_6 (by simp [isAdmissible_def, ht_def, triple22_6, mkT_pos, mkT_neg]) *
        admissiblePathCount 2 2 1 triple22_6 = 1 ∧ (1 : ℕ) ^ 4 = 1 := by
  have hpc : allTriples22.map (admissiblePathCount 2 2 1) = [0, 0, 0, 0, 0, 1] := by
    rw [pathCounts22_eq]; decide
  simp only [allTriples22, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpc
  rcases hpc with ⟨_, _, _, _, _, p6⟩
  refine ⟨isExcluded_mkT (by simp), isExcluded_mkT (by simp), isExcluded_mkT (by simp),
    isExcluded_mkT (by simp), isExcluded_mkT (by simp), p6,
    isMod_of_pathCount_lt (isAdmissible_mkT (by simp))
      (by rw [p6, stableDim_triple22.2.2.2.2.2]; omega), by rw [weylDim_triple22_6, p6], by decide⟩

end Case22

/-! ### 6. Appendix B Case `(m, n) = (3, 3)` (`L2643–2741`) -/

section Case33

/-- Triple `γ₁ = (0, [3], [3]) ∈ BRT(3, 3)`. -/
def triple33_1 : BrauerTriple 3 3 := mkT 0 yd3 yd3
/-- Triple `γ₂ = (0, [3], [2, 1]) ∈ BRT(3, 3)`. -/
def triple33_2 : BrauerTriple 3 3 := mkT 0 yd3 yd21
/-- Triple `γ₃ = (0, [3], [1³]) ∈ BRT(3, 3)` (correcting the `L2656` weight typo
`[3, 0^{N-3}, -1, -2]` to `[3, 0^{N-4}, -1, -1, -1]`). -/
def triple33_3 : BrauerTriple 3 3 := mkT 0 yd3 yd111
/-- Triple `γ₄ = (0, [2, 1], [3]) ∈ BRT(3, 3)`. -/
def triple33_4 : BrauerTriple 3 3 := mkT 0 yd21 yd3
/-- Triple `γ₅ = (0, [2, 1], [2, 1]) ∈ BRT(3, 3)`. -/
def triple33_5 : BrauerTriple 3 3 := mkT 0 yd21 yd21
/-- Triple `γ₆ = (0, [2, 1], [1³]) ∈ BRT(3, 3)`. -/
def triple33_6 : BrauerTriple 3 3 := mkT 0 yd21 yd111
/-- Triple `γ₇ = (0, [1³], [3]) ∈ BRT(3, 3)`. -/
def triple33_7 : BrauerTriple 3 3 := mkT 0 yd111 yd3
/-- Triple `γ₈ = (0, [1³], [2, 1]) ∈ BRT(3, 3)`. -/
def triple33_8 : BrauerTriple 3 3 := mkT 0 yd111 yd21
/-- Triple `γ₉ = (0, [1³], [1³]) ∈ BRT(3, 3)`. -/
def triple33_9 : BrauerTriple 3 3 := mkT 0 yd111 yd111
/-- Triple `γ₁₀ = (1, [2], [2]) ∈ BRT(3, 3)`. -/
def triple33_10 : BrauerTriple 3 3 := mkT 1 yd2 yd2
/-- Triple `γ₁₁ = (1, [2], [1²]) ∈ BRT(3, 3)`. -/
def triple33_11 : BrauerTriple 3 3 := mkT 1 yd2 yd11
/-- Triple `γ₁₂ = (1, [1²], [2]) ∈ BRT(3, 3)`. -/
def triple33_12 : BrauerTriple 3 3 := mkT 1 yd11 yd2
/-- Triple `γ₁₃ = (1, [1²], [1²]) ∈ BRT(3, 3)`. -/
def triple33_13 : BrauerTriple 3 3 := mkT 1 yd11 yd11
/-- Triple `γ₁₄ = (2, [1], [1]) ∈ BRT(3, 3)`. -/
def triple33_14 : BrauerTriple 3 3 := mkT 2 yd1 yd1
/-- Triple `γ₁₅ = (3, [], []) ∈ BRT(3, 3)` (correcting the `L2671` triple typo `(2, [], [])`). -/
def triple33_15 : BrauerTriple 3 3 := mkT 3 ⊥ ⊥
/-- Exhaustive list of all 15 Brauer triples in `BRT(3, 3)`. -/
def allTriples33 : List (BrauerTriple 3 3) :=
  [triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_6, triple33_7, triple33_8,
   triple33_9, triple33_10, triple33_11, triple33_12, triple33_13, triple33_14, triple33_15]
theorem allTriples33_nodup : allTriples33.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples33, List.map_cons, List.map_nil, tripleSig, triple33_1, triple33_2,
    triple33_3, triple33_4, triple33_5, triple33_6, triple33_7, triple33_8, triple33_9,
    triple33_10, triple33_11, triple33_12, triple33_13, triple33_14, triple33_15, mkT_k,
    mkT_pos, mkT_neg, rowLen3_yd]; norm_num
theorem mem_allTriples33 (γ : BrauerTriple 3 3) : γ ∈ allTriples33 := by
  simp only [allTriples33, List.mem_cons, List.mem_nil_iff, or_false]
  rcases hk : γ.k with _ | _ | _ | _ | k
  · rcases eq_yd3_or_yd21_or_yd111_of_card_eq_three (by rw [γ.card_pos, hk]) with p | p | p <;>
      rcases eq_yd3_or_yd21_or_yd111_of_card_eq_three (by rw [γ.card_neg, hk]) with n | n | n <;>
      simp [BrauerTriple.ext_iff, hk, p, n, triple33_1, triple33_2, triple33_3, triple33_4,
        triple33_5, triple33_6, triple33_7, triple33_8, triple33_9, mkT_k, mkT_pos, mkT_neg]
  · rcases eq_yd2_or_yd11_of_card_eq_two (by rw [γ.card_pos, hk]) with p | p <;>
      rcases eq_yd2_or_yd11_of_card_eq_two (by rw [γ.card_neg, hk]) with n | n <;>
      simp [BrauerTriple.ext_iff, hk, p, n, triple33_10, triple33_11, triple33_12, triple33_13,
        mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_yd1_of_card_eq_one (by rw [γ.card_pos, hk]),
      eq_yd1_of_card_eq_one (by rw [γ.card_neg, hk]), triple33_14, mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_bot_of_card_eq_zero (by rw [γ.card_pos, hk]),
      eq_bot_of_card_eq_zero (by rw [γ.card_neg, hk]), triple33_15, mkT_k, mkT_pos, mkT_neg]
  · have := γ.hk; omega
theorem card_brauerTriple_3_3 : Fintype.card (BrauerTriple 3 3) = 15 :=
  card_eq_length_of_nodup_mem allTriples33_nodup mem_allTriples33
private theorem ht_triple33 :
    ht triple33_1 = 2 ∧ ht triple33_2 = 3 ∧ ht triple33_3 = 4 ∧ ht triple33_4 = 3 ∧
      ht triple33_5 = 4 ∧ ht triple33_6 = 5 ∧ ht triple33_7 = 4 ∧ ht triple33_8 = 5 ∧
      ht triple33_9 = 6 ∧ ht triple33_10 = 2 ∧ ht triple33_11 = 3 ∧ ht triple33_12 = 3 ∧
      ht triple33_13 = 4 ∧ ht triple33_14 = 2 ∧ ht triple33_15 = 0 := by
  simp only [ht_def, triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_6,
    triple33_7, triple33_8, triple33_9, triple33_10, triple33_11, triple33_12, triple33_13,
    triple33_14, triple33_15, mkT_pos, mkT_neg, colLen_zero_yd3, colLen_zero_yd21,
    colLen_zero_yd111, colLen_zero_yd2, colLen_zero_yd11, colLen_zero_yd1,
    YoungDiagram.colLen_bot]; decide

/-- Mixed highest weight of `γ₃ = (0, [3], [1³])`: `[3, 0^{N-4}, -1, -1, -1]` (`L2656`). -/
theorem mixedWeight_triple33_3 {N : ℕ} (hγ : IsAdmissible N triple33_3) (i : Fin N) :
    (mixedWeight N triple33_3 hγ).1 i =
      if (i : ℕ) = 0 then 3 else if (i : ℕ) < N - 3 then 0 else -1 := by
  have hN : 4 ≤ N := by simpa [isAdmissible_def, ht_triple33] using hγ
  rw [mixedWeight_apply, triple33_3, mkT_pos, mkT_neg, colLen_zero_yd3, colLen_zero_yd111]
  rcases i with ⟨i, hi⟩; dsimp only; simp only [rowLen_yd3, rowLen_yd111]
  split_ifs <;> first | rfl | omega
theorem stableDim_triple33 :
    allTriples33.map stableDim = [1, 2, 1, 2, 4, 2, 1, 2, 1, 9, 9, 9, 9, 18, 6] := by
  simp only [allTriples33, List.map_cons, List.map_nil, stableDim_eq_choose_mul_standardCount,
    triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_6, triple33_7,
    triple33_8, triple33_9, triple33_10, triple33_11, triple33_12, triple33_13, triple33_14,
    triple33_15, mkT_k, mkT_pos, mkT_neg, standardCount_yd3, standardCount_yd21,
    standardCount_yd111, standardCount_yd2, standardCount_yd11, standardCount_yd1,
    standardCount_bot]; decide
theorem weylDim_triple33_1 {N : ℕ} (hγ : IsAdmissible N triple33_1) :
    weylDim N triple33_1 hγ = N ^ 2 * (N - 1) * (N + 1) ^ 2 * (N + 5) / 36 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 2) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_1, mkT_pos, mkT_neg, shapeBlockProd_yd3, shapeCrossProd, colLen_zero_yd3,
    rowLen_yd3, Finset.prod_range_one, ↓reduceIte]
  push_cast [show k + 2 - 1 = k + 1 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple33_2 {N : ℕ} (hγ : IsAdmissible N triple33_2) :
    weylDim N triple33_2 hγ = N ^ 2 * (N - 2) * (N - 1) * (N + 2) * (N + 4) / 18 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 3) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_2, mkT_pos, mkT_neg, shapeBlockProd_yd3, shapeBlockProd_yd21,
    shapeCrossProd, colLen_zero_yd3, colLen_zero_yd21, rowLen_yd3, rowLen_yd21,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ↓reduceIte]
  push_cast [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  ring_nf; field_simp; ring
theorem weylDim_triple33_3 {N : ℕ} (hγ : IsAdmissible N triple33_3) :
    weylDim N triple33_3 hγ =
      (N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3) / 36 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 4) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_3, mkT_pos, mkT_neg, shapeBlockProd_yd3, shapeBlockProd_yd111,
    shapeCrossProd, colLen_zero_yd3, colLen_zero_yd111, rowLen_yd3, rowLen_yd111,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ↓reduceIte]
  push_cast [show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 1 = k + 3 by omega]; ring_nf; field_simp; ring
theorem weylDim_triple33_4 {N : ℕ} (hγ : IsAdmissible N triple33_4) :
    weylDim N triple33_4 hγ = N ^ 2 * (N - 2) * (N - 1) * (N + 2) * (N + 4) / 18 :=
  weylDim_swap_val hγ (@weylDim_triple33_2 N)
theorem weylDim_triple33_5 {N : ℕ} (hγ : IsAdmissible N triple33_5) :
    weylDim N triple33_5 hγ = (N - 3) * (N - 1) ^ 2 * (N + 1) ^ 2 * (N + 3) / 9 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 4) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_5, mkT_pos, mkT_neg, shapeBlockProd_yd21, shapeCrossProd, colLen_zero_yd21,
    rowLen_yd21, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ↓reduceIte]
  push_cast [show k + 4 - 3 = k + 1 by omega, show k + 4 - 1 = k + 3 by omega]
  ring_nf; field_simp; ring
theorem weylDim_triple33_6 {N : ℕ} (hγ : IsAdmissible N triple33_6) :
    weylDim N triple33_6 hγ = N ^ 2 * (N - 4) * (N - 2) * (N + 1) * (N + 2) / 18 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 5) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_6, mkT_pos, mkT_neg, shapeBlockProd_yd21, shapeBlockProd_yd111,
    shapeCrossProd, colLen_zero_yd21, colLen_zero_yd111, rowLen_yd21, rowLen_yd111,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ↓reduceIte]
  push_cast [show k + 5 - 4 = k + 1 by omega, show k + 5 - 2 = k + 3 by omega]
  ring_nf; field_simp; ring
theorem weylDim_triple33_7 {N : ℕ} (hγ : IsAdmissible N triple33_7) :
    weylDim N triple33_7 hγ = (N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3) / 36 :=
  weylDim_swap_val hγ (@weylDim_triple33_3 N)
theorem weylDim_triple33_8 {N : ℕ} (hγ : IsAdmissible N triple33_8) :
    weylDim N triple33_8 hγ = N ^ 2 * (N - 4) * (N - 2) * (N + 1) * (N + 2) / 18 :=
  weylDim_swap_val hγ (@weylDim_triple33_6 N)
theorem weylDim_triple33_9 {N : ℕ} (hγ : IsAdmissible N triple33_9) :
    weylDim N triple33_9 hγ = N ^ 2 * (N - 5) * (N - 1) ^ 2 * (N + 1) / 36 := by
  obtain ⟨k, rfl⟩ := adm_le (k0 := 6) (by simp [ht_triple33]) hγ
  refine weylDim_eq_div_of_rat _ hγ (by decide) ?_
  simp only [triple33_9, mkT_pos, mkT_neg, shapeBlockProd_yd111, shapeCrossProd,
    colLen_zero_yd111, rowLen_yd111, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  push_cast [show k + 6 - 5 = k + 1 by omega, show k + 6 - 1 = k + 5 by omega]
  ring_nf; field_simp; ring
theorem weylDim_triple33_10 {N : ℕ} (hγ : IsAdmissible N triple33_10) :
    weylDim N triple33_10 hγ = N ^ 2 * (N - 1) * (N + 3) / 4 :=
  weylDim_congr_val hγ (@weylDim_triple22_1 N)
theorem weylDim_triple33_11 {N : ℕ} (hγ : IsAdmissible N triple33_11) :
    weylDim N triple33_11 hγ = (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 :=
  weylDim_congr_val hγ (@weylDim_triple22_2 N)
theorem weylDim_triple33_12 {N : ℕ} (hγ : IsAdmissible N triple33_12) :
    weylDim N triple33_12 hγ = (N - 2) * (N - 1) * (N + 1) * (N + 2) / 4 :=
  weylDim_congr_val hγ (@weylDim_triple22_3 N)
theorem weylDim_triple33_13 {N : ℕ} (hγ : IsAdmissible N triple33_13) :
    weylDim N triple33_13 hγ = N ^ 2 * (N - 3) * (N + 1) / 4 :=
  weylDim_congr_val hγ (@weylDim_triple22_4 N)
theorem weylDim_triple33_14 {N : ℕ} (hγ : IsAdmissible N triple33_14) :
    weylDim N triple33_14 hγ = N ^ 2 - 1 := weylDim_congr_val hγ (@weylDim_triple22_5 N)
theorem weylDim_triple33_15 {N : ℕ} (hγ : IsAdmissible N triple33_15) :
    weylDim N triple33_15 hγ = 1 := weylDim_congr_val hγ (@weylDim_triple22_6 N)
private theorem stableDim_triple33_vals :
    stableDim triple33_1 = 1 ∧ stableDim triple33_2 = 2 ∧ stableDim triple33_3 = 1 ∧
    stableDim triple33_4 = 2 ∧ stableDim triple33_5 = 4 ∧ stableDim triple33_6 = 2 ∧
    stableDim triple33_7 = 1 ∧ stableDim triple33_8 = 2 ∧ stableDim triple33_9 = 1 ∧
    stableDim triple33_10 = 9 ∧ stableDim triple33_11 = 9 ∧ stableDim triple33_12 = 9 ∧
    stableDim triple33_13 = 9 ∧ stableDim triple33_14 = 18 ∧ stableDim triple33_15 = 6 := by
  simpa [allTriples33] using stableDim_triple33

/-- Stable power identity `\eqref{NstablePowerIds}` for `(3, 3)` (`N ≥ 6`). -/
theorem case33_stable_identity {N : ℕ} (hN : 6 ≤ N) :
    N ^ 6 = N ^ 2 * (N - 1) * (N + 1) ^ 2 * (N + 5) / 36 +
      2 * (N ^ 2 * (N - 2) * (N - 1) * (N + 2) * (N + 4) / 18) +
      (N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3) / 36 +
      2 * (N ^ 2 * (N - 2) * (N - 1) * (N + 2) * (N + 4) / 18) +
      4 * ((N - 3) * (N - 1) ^ 2 * (N + 1) ^ 2 * (N + 3) / 9) +
      2 * (N ^ 2 * (N - 4) * (N - 2) * (N + 1) * (N + 2) / 18) +
      (N - 3) * (N - 2) * (N - 1) * (N + 1) * (N + 2) * (N + 3) / 36 +
      2 * (N ^ 2 * (N - 4) * (N - 2) * (N + 1) * (N + 2) / 18) +
      N ^ 2 * (N - 5) * (N - 1) ^ 2 * (N + 1) / 36 + 9 * (N ^ 2 * (N - 1) * (N + 3) / 4) +
      9 * ((N - 2) * (N - 1) * (N + 1) * (N + 2) / 4) +
      9 * ((N - 2) * (N - 1) * (N + 1) * (N + 2) / 4) +
      9 * (N ^ 2 * (N - 3) * (N + 1) / 4) + 18 * (N ^ 2 - 1) + 6 := by
  have h := NstablePowerIds (m := 3) (n := 3) (N := N) hN
  rw [sum_univ_eq_list_map allTriples33_nodup mem_allTriples33] at h
  simp only [allTriples33, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    weylDim_triple33_1, weylDim_triple33_2, weylDim_triple33_3, weylDim_triple33_4,
    weylDim_triple33_5, weylDim_triple33_6, weylDim_triple33_7, weylDim_triple33_8,
    weylDim_triple33_9, weylDim_triple33_10, weylDim_triple33_11, weylDim_triple33_12,
    weylDim_triple33_13, weylDim_triple33_14, weylDim_triple33_15, stableDim_triple33_vals,
    Nat.reduceAdd, mul_one] at h; linarith
private def allTriples30 : List (NodeAt 3 3) := [mkT 0 yd3 ⊥, mkT 0 yd21 ⊥, mkT 0 yd111 ⊥]
private theorem allTriples30_nodup : allTriples30.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples30, List.map_cons, List.map_nil, tripleSig, mkT_k, mkT_pos, mkT_neg,
    rowLen3_yd]; norm_num
private theorem mem_allTriples30 (x : NodeAt 3 3) : x ∈ allTriples30 := by
  have hk : x.k = 0 := by have := x.hk; omega
  have hn := eq_bot_of_card_eq_zero (by rw [x.card_neg, hk])
  rcases eq_yd3_or_yd21_or_yd111_of_card_eq_three (by rw [x.card_pos, hk]; simp) with
    p | p | p <;> simp [allTriples30, BrauerTriple.ext_iff, hk, p, hn, mkT_k, mkT_pos, mkT_neg]
private def allTriples31 : List (NodeAt 3 4) :=
  [mkT 0 yd3 yd1, mkT 0 yd21 yd1, mkT 0 yd111 yd1, mkT 1 yd2 ⊥, mkT 1 yd11 ⊥]
private theorem allTriples31_nodup : allTriples31.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples31, List.map_cons, List.map_nil, tripleSig, mkT_k, mkT_pos, mkT_neg,
    rowLen3_yd]; norm_num
private theorem mem_allTriples31 (x : NodeAt 3 4) : x ∈ allTriples31 := by
  simp only [allTriples31, List.mem_cons, List.mem_nil_iff, or_false]
  rcases hk : x.k with _ | _ | k
  · rcases eq_yd3_or_yd21_or_yd111_of_card_eq_three (by rw [x.card_pos, hk]; simp) with
      hp | hp | hp <;> simp [BrauerTriple.ext_iff, hk, hp,
        eq_yd1_of_card_eq_one (by rw [x.card_neg, hk]), mkT_k, mkT_pos, mkT_neg]
  · rcases eq_yd2_or_yd11_of_card_eq_two (by rw [x.card_pos, hk]; simp) with hp | hp <;>
      simp [BrauerTriple.ext_iff, hk, hp, eq_bot_of_card_eq_zero (by rw [x.card_neg, hk]),
        mkT_k, mkT_pos, mkT_neg]
  · have := x.hk; omega
private def allTriples32 : List (NodeAt 3 5) :=
  [mkT 0 yd3 yd2, mkT 0 yd3 yd11, mkT 0 yd21 yd2, mkT 0 yd21 yd11, mkT 0 yd111 yd2,
   mkT 0 yd111 yd11, mkT 1 yd2 yd1, mkT 1 yd11 yd1, mkT 2 yd1 ⊥]
private theorem allTriples32_nodup : allTriples32.Nodup := List.Nodup.of_map tripleSig <| by
  simp only [allTriples32, List.map_cons, List.map_nil, tripleSig, mkT_k, mkT_pos, mkT_neg,
    rowLen3_yd]; norm_num
private theorem mem_allTriples32 (x : NodeAt 3 5) : x ∈ allTriples32 := by
  simp only [allTriples32, List.mem_cons, List.mem_nil_iff, or_false]
  rcases hk : x.k with _ | _ | _ | k
  · rcases eq_yd3_or_yd21_or_yd111_of_card_eq_three (by rw [x.card_pos, hk]; simp) with
      hp | hp | hp <;> rcases eq_yd2_or_yd11_of_card_eq_two (by rw [x.card_neg, hk]) with
      hn | hn <;> simp [BrauerTriple.ext_iff, hk, hp, hn, mkT_k, mkT_pos, mkT_neg]
  · rcases eq_yd2_or_yd11_of_card_eq_two (by rw [x.card_pos, hk]; simp) with hp | hp <;>
      simp [BrauerTriple.ext_iff, hk, hp, eq_yd1_of_card_eq_one (by rw [x.card_neg, hk]),
        mkT_k, mkT_pos, mkT_neg]
  · simp [BrauerTriple.ext_iff, hk, eq_yd1_of_card_eq_one (by rw [x.card_pos, hk]; simp),
      eq_bot_of_card_eq_zero (by rw [x.card_neg, hk]), mkT_k, mkT_pos, mkT_neg]
  · have := x.hk; omega
private def vals30 (N : ℕ) : List (Sig3 × ℕ) :=
  [((0, 3, 0, 0, 0, 0, 0), if 1 ≤ N then 1 else 0),
   ((0, 2, 1, 0, 0, 0, 0), if 2 ≤ N then 2 else 0),
   ((0, 1, 1, 1, 0, 0, 0), if 3 ≤ N then 1 else 0)]
private def sigs31 : List Sig3 :=
  [(0, 3, 0, 0, 1, 0, 0), (0, 2, 1, 0, 1, 0, 0), (0, 1, 1, 1, 1, 0, 0),
   (1, 2, 0, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0, 0)]
private def sigs32 : List Sig3 :=
  [(0, 3, 0, 0, 2, 0, 0), (0, 3, 0, 0, 1, 1, 0), (0, 2, 1, 0, 2, 0, 0), (0, 2, 1, 0, 1, 1, 0),
   (0, 1, 1, 1, 2, 0, 0), (0, 1, 1, 1, 1, 1, 0), (1, 2, 0, 0, 1, 0, 0), (1, 1, 1, 0, 1, 0, 0),
   (2, 1, 0, 0, 0, 0, 0)]
private def sigs33 : List Sig3 :=
  [(0, 3, 0, 0, 3, 0, 0), (0, 3, 0, 0, 2, 1, 0), (0, 3, 0, 0, 1, 1, 1), (0, 2, 1, 0, 3, 0, 0),
   (0, 2, 1, 0, 2, 1, 0), (0, 2, 1, 0, 1, 1, 1), (0, 1, 1, 1, 3, 0, 0), (0, 1, 1, 1, 2, 1, 0),
   (0, 1, 1, 1, 1, 1, 1), (1, 2, 0, 0, 2, 0, 0), (1, 2, 0, 0, 1, 1, 0), (1, 1, 1, 0, 2, 0, 0),
   (1, 1, 1, 0, 1, 1, 0), (2, 1, 0, 0, 1, 0, 0), (3, 0, 0, 0, 0, 0, 0)]
private def vals31 (N : ℕ) : List (Sig3 × ℕ) := sigs31.map fun s ↦ (s, dpStep3 N (vals30 N) s)
private def vals32 (N : ℕ) : List (Sig3 × ℕ) := sigs32.map fun s ↦ (s, dpStep3 N (vals31 N) s)
private theorem vals30_eq (N : ℕ) :
    (allTriples30.map fun x ↦ (tripleSig x, admissiblePathCountAt N 3 3 x)) = vals30 N := by
  simp only [allTriples30, List.map_cons, List.map_nil,
    admissiblePathCountAt_le_eq_dp (N := N) (m := 3) (by decide), tripleSig, mkT_k, mkT_pos,
    mkT_neg, standardCount_yd3, standardCount_yd21, standardCount_yd111, rowLen3_yd, vals30,
    sigHt, shapeHt3]; norm_num
private theorem pathCounts33_eq (N : ℕ) :
    allTriples33.map (admissiblePathCount 3 3 N) = sigs33.map (dpStep3 N (vals32 N)) :=
  dp_step_end (by decide) (by decide) allTriples32_nodup mem_allTriples32
    (dp_step_map (by decide) (by decide) (by decide) allTriples31_nodup mem_allTriples31
      (dp_step_map (le_refl 3) (by decide) (by decide) allTriples30_nodup mem_allTriples30
        (vals30_eq N) (by simp [allTriples31, sigs31, tripleSig, mkT_k, mkT_pos, mkT_neg]))
      (by simp [allTriples32, sigs32, tripleSig, mkT_k, mkT_pos, mkT_neg]))
    (by simp [allTriples33, sigs33, tripleSig, triple33_1, triple33_2, triple33_3, triple33_4,
      triple33_5, triple33_6, triple33_7, triple33_8, triple33_9, triple33_10, triple33_11,
      triple33_12, triple33_13, triple33_14, triple33_15, mkT_k, mkT_pos, mkT_neg])
theorem case33_N5 :
    IsExcluded 5 triple33_9 ∧
      (∀ γ ∈ [triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_6,
        triple33_7, triple33_8, triple33_10, triple33_11, triple33_12, triple33_13,
        triple33_14, triple33_15], IsUnmod 3 3 5 γ) ∧
      (∀ γ : BrauerTriple 3 3, ¬ IsMod 3 3 5 γ) ∧
      [triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_6, triple33_7,
        triple33_8, triple33_10, triple33_11, triple33_12, triple33_13, triple33_14,
        triple33_15].map
          (fun γ ↦ if h : IsAdmissible 5 γ then (weylDim 5 γ h, stableDim γ) else (0, 0)) =
        [(1000, 1), (1050, 2), (224, 1), (1050, 2), (1024, 4), (175, 2), (224, 1),
         (175, 2), (200, 9), (126, 9), (126, 9), (75, 9), (24, 18), (1, 6)] ∧
      1000 + 2100 + 224 + 2100 + 4096 + 350 + 224 + 350 + 1800 + 1134 + 1134 + 675 + 432 + 6 =
        15625 ∧ (5 : ℕ) ^ 6 = 15625 := by
  refine ⟨by simp only [isExcluded_def, ht_triple33]; decide,
    forall_isUnmod_sub_one (by simp only [List.map_cons, List.map_nil, ht_triple33]; decide),
    not_isMod_sub_one 3 3, ?_, by decide, by decide⟩
  simp only [List.map_cons, List.map_nil, weylDim_triple33_1, weylDim_triple33_2,
    weylDim_triple33_3, weylDim_triple33_4, weylDim_triple33_5, weylDim_triple33_6,
    weylDim_triple33_7, weylDim_triple33_8, weylDim_triple33_10, weylDim_triple33_11,
    weylDim_triple33_12, weylDim_triple33_13, weylDim_triple33_14, weylDim_triple33_15,
    stableDim_triple33_vals, isAdmissible_def, ht_triple33]; decide

/-- Case `(3, 3)` at `N = 4` (`l = 2`), correcting `L2692` and `L2703` (which omitted `γ₅`,
whose `(weylDim, stableDim) = (175, 4)` appeared in `L2705`) and `L2705` (which listed only one
`45` term for `γ₁₁, γ₁₂`). -/
theorem case33_N4 :
    (∀ γ ∈ [triple33_6, triple33_8, triple33_9], IsExcluded 4 γ) ∧
      (∀ γ ∈ [triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_7,
        triple33_10, triple33_11, triple33_12, triple33_14, triple33_15], IsUnmod 3 3 4 γ) ∧
      IsMod 3 3 4 triple33_13 ∧ admissiblePathCount 3 3 4 triple33_13 = 8 ∧
      [triple33_1, triple33_2, triple33_3, triple33_4, triple33_5, triple33_7, triple33_10,
        triple33_11, triple33_12, triple33_13, triple33_14, triple33_15].map (fun γ ↦
          if h : IsAdmissible 4 γ then (weylDim 4 γ h, admissiblePathCount 3 3 4 γ) else (0, 0)) =
        [(300, 1), (256, 2), (35, 1), (256, 2), (175, 4), (35, 1),
         (84, 9), (45, 9), (45, 9), (20, 8), (15, 18), (1, 6)] ∧
      300 + 512 + 35 + 512 + 700 + 35 + 756 + 405 + 405 + 160 + 270 + 6 = 4096 ∧
      (4 : ℕ) ^ 6 = 4096 := by
  have hpc : allTriples33.map (admissiblePathCount 3 3 4) =
      [1, 2, 1, 2, 4, 0, 1, 0, 0, 9, 9, 9, 8, 18, 6] := by rw [pathCounts33_eq]; decide
  simp only [allTriples33, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpc
  rcases hpc with ⟨p1, p2, p3, p4, p5, _, p7, _, _, p10, p11, p12, p13, p14, p15⟩
  refine ⟨forall_isExcluded (by simp only [List.map_cons, List.map_nil, ht_triple33]; decide),
    forall_isUnmod_of_eq (by simp only [List.map_cons, List.map_nil, ht_triple33, p1, p2, p3, p4,
      p5, p7, p10, p11, p12, p14, p15, stableDim_triple33_vals]; decide),
    isMod_of_pathCount_lt (by simp only [isAdmissible_def, ht_triple33]; decide)
      (by rw [p13, stableDim_triple33_vals.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega),
    p13, ?_, by decide, by decide⟩
  simp only [List.map_cons, List.map_nil, weylDim_triple33_1, weylDim_triple33_2,
    weylDim_triple33_3, weylDim_triple33_4, weylDim_triple33_5, weylDim_triple33_7,
    weylDim_triple33_10, weylDim_triple33_11, weylDim_triple33_12, weylDim_triple33_13,
    weylDim_triple33_14, weylDim_triple33_15, p1, p2, p3, p4, p5, p7, p10, p11, p12, p13, p14,
    p15, isAdmissible_def, ht_triple33]; decide

/-- Case `(3, 3)` at `N = 3` (`l = 3`), correcting `L2717` (which omitted `γ₁₃` from the
excluded set) and `L2719` (`γ₃` typo for `γ₄`). -/
theorem case33_N3 :
    (∀ γ ∈ [triple33_3, triple33_5, triple33_6, triple33_7, triple33_8, triple33_9,
      triple33_13], IsExcluded 3 γ) ∧
      (∀ γ ∈ [triple33_1, triple33_2, triple33_4, triple33_10, triple33_15], IsUnmod 3 3 3 γ) ∧
      (∀ γ ∈ [triple33_11, triple33_12, triple33_14], IsMod 3 3 3 γ) ∧
      [triple33_1, triple33_2, triple33_4, triple33_10, triple33_11, triple33_12, triple33_14,
        triple33_15].map (fun γ ↦
          if h : IsAdmissible 3 γ then (weylDim 3 γ h, admissiblePathCount 3 3 3 γ) else (0, 0)) =
        [(64, 1), (35, 2), (35, 2), (27, 9), (10, 7), (10, 7), (8, 17), (1, 6)] ∧
      64 + 70 + 70 + 243 + 70 + 70 + 136 + 6 = 729 ∧ (3 : ℕ) ^ 6 = 729 := by
  have hpc : allTriples33.map (admissiblePathCount 3 3 3) =
      [1, 2, 0, 2, 0, 0, 0, 0, 0, 9, 7, 7, 0, 17, 6] := by rw [pathCounts33_eq]; decide
  simp only [allTriples33, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpc
  rcases hpc with ⟨p1, p2, _, p4, _, _, _, _, _, p10, p11, p12, _, p14, p15⟩
  refine ⟨forall_isExcluded (by simp only [List.map_cons, List.map_nil, ht_triple33]; decide),
    forall_isUnmod_of_eq (by simp only [List.map_cons, List.map_nil, ht_triple33, p1, p2, p4, p10,
      p15, stableDim_triple33_vals]; decide),
    forall_isMod_of_lt (by simp only [List.map_cons, List.map_nil, ht_triple33, p11, p12, p14,
      stableDim_triple33_vals]; decide),
    ?_, by decide, by decide⟩
  simp only [List.map_cons, List.map_nil, weylDim_triple33_1, weylDim_triple33_2,
    weylDim_triple33_4, weylDim_triple33_10, weylDim_triple33_11, weylDim_triple33_12,
    weylDim_triple33_14, weylDim_triple33_15, p1, p2, p4, p10, p11, p12, p14, p15,
    isAdmissible_def, ht_triple33]; decide
theorem case33_N2 :
    (∀ γ ∈ [triple33_2, triple33_3, triple33_4, triple33_5, triple33_6, triple33_7,
      triple33_8, triple33_9, triple33_11, triple33_12, triple33_13], IsExcluded 2 γ) ∧
      IsUnmod 3 3 2 triple33_1 ∧
      (∀ γ ∈ [triple33_10, triple33_14, triple33_15], IsMod 3 3 2 γ) ∧
      [triple33_1, triple33_10, triple33_14, triple33_15].map (fun γ ↦
          if h : IsAdmissible 2 γ then (weylDim 2 γ h, admissiblePathCount 3 3 2 γ) else (0, 0)) =
        [(7, 1), (5, 5), (3, 9), (1, 5)] ∧ 7 + 25 + 27 + 5 = 64 ∧ (2 : ℕ) ^ 6 = 64 := by
  have hpc : allTriples33.map (admissiblePathCount 3 3 2) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 9, 5] := by rw [pathCounts33_eq]; decide
  simp only [allTriples33, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpc
  rcases hpc with ⟨p1, _, _, _, _, _, _, _, _, p10, _, _, _, p14, p15⟩
  refine ⟨forall_isExcluded (by simp only [List.map_cons, List.map_nil, ht_triple33]; decide),
    isUnmod_of_pathCount_eq (by simp only [isAdmissible_def, ht_triple33]; decide)
      (by rw [p1, stableDim_triple33_vals.1]),
    forall_isMod_of_lt (by simp only [List.map_cons, List.map_nil, ht_triple33, p10, p14, p15,
      stableDim_triple33_vals]; decide),
    ?_, by decide, by decide⟩
  simp only [List.map_cons, List.map_nil, weylDim_triple33_1, weylDim_triple33_10,
    weylDim_triple33_14, weylDim_triple33_15, p1, p10, p14, p15,
    isAdmissible_def, ht_triple33]; decide

end Case33

end Papers.arxiv_2509_04234
