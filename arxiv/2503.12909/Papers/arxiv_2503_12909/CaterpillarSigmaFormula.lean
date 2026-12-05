module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Caterpillar $\sigma$-Irregularity Formulas and Spine-Permutation Separation

This module formalizes under standard Lean axioms the exact caterpillar $\sigma$-irregularity
formulas and uniform caterpillar evaluations from Sections 2 and 3.2 of Hamoud and Abdullah
(`arXiv:2503.12909`), together with the bilinear spine-permutation separation identity and
counterexamples documenting statement discrepancies in the source formulas.

## Main declarations

- **General caterpillar $\sigma$-irregularity and permutation separation**:
  `sigmaIrregularity_caterpillarGraph`, `sigmaIrregularity_caterpillarOfSpineDeg`,
  `sigmaIrregularity_caterpillarOfSpineDeg_erratum_upper_limit`, `sigmaPathBilinear`,
  `sigmaPathBilinear_def`, `sigmaPermInvariant`, `sigmaPermInvariant_def`,
  `sigmaPermInvariant_comp_perm`, `sigmaIrregularity_caterpillarOfSpineDeg_eq_invariant_sub`,
  `sigmaIrregularity_caterpillarOfSpineDeg_perm_le_iff`.
- **Uniform caterpillar $\sigma(C(n, m))$**:
  `sigmaIrregularity_caterpillarGraph_const_two`,
  `sigmaIrregularity_caterpillarGraph_const_of_three_le`,
  `sigmaIrregularity_uniform_caterpillar`,
  `sigmaIrregularity_caterpillarGraph_const_three_one_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
- Proposition 2.3 (`main.tex` L123–132): `sigmaIrregularity_caterpillarGraph_const_two`,
  `sigmaIrregularity_caterpillarGraph_const_of_three_le`,
  `sigmaIrregularity_uniform_caterpillar`,
  `sigmaIrregularity_caterpillarGraph_const_three_one_counterexample`.
- Theorem 3.9 (`\label{thm.sigma.hy}`, `main.tex` L660–665):
  `sigmaIrregularity_caterpillarGraph`, `sigmaIrregularity_caterpillarOfSpineDeg`,
  `sigmaIrregularity_caterpillarOfSpineDeg_erratum_upper_limit`.

## Formalization Notes

In `arXiv:2503.12909`:
1. Proposition 2.3 (`main.tex` L128) states $\sigma(C(n, m)) = 2m^3 + m - 2$ for $n \ge 2$, which
   evaluates to $1 \ne 8$ on $C(3, 1)$; the exact formula for $n \ge 3$ is
   $2m^3 + (n - 2)m(m + 1)^2 + 2$.
2. Theorem 3.9 (`\label{thm.sigma.hy}`, `main.tex` L663) writes $\sum_{i=1}^n (d_i - d_{i+1})^2$
   instead of $\sum_{i=1}^{n-1} (d_i - d_{i+1})^2$ (referencing out-of-range $d_{n+1}$; under
   zero-padding $d_{n+1} = 0$, it yields $14 \ne 10$ on $(3, 2, 2)$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. General Caterpillar $\sigma$-Irregularity and Permutation Separation -/

section GeneralFormula

private lemma sum_edgeFinset_caterpillarGraph {r : ℕ} (p : Fin r → ℕ)
    (f : (Fin r ⊕ (Σ i : Fin r, Fin (p i))) →
      (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℝ)
    (hf : ∀ u v, f u v = f v u) :
    ∑ e ∈ (SimpleGraph.caterpillarGraph p).edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      (∑ i : Fin (r - 1), f (.inl ⟨i.val, by omega⟩) (.inl ⟨i.val + 1, by omega⟩)) +
        ∑ i : Fin r, ∑ k : Fin (p i), f (.inl i) (.inr ⟨i, k⟩) := by
  let mapFn : Fin (r - 1) ⊕ (Σ i : Fin r, Fin (p i)) →
      Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i)))
    | .inl i => s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩)
    | .inr ⟨i, k⟩ => s(.inl i, .inr ⟨i, k⟩)
  have hbij : ∑ e ∈ (SimpleGraph.caterpillarGraph p).edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ x : Fin (r - 1) ⊕ (Σ i : Fin r, Fin (p i)), Sym2.lift ⟨f, hf⟩ (mapFn x) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ mapFn x) (fun x _ ↦ ?_) (fun x _ y _ hxy ↦ ?_)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · rcases x with i | ⟨i, k⟩
      · exact (SimpleGraph.caterpillarGraph p).mem_edgeFinset.mpr
          ((SimpleGraph.caterpillarGraph_adj_inl_inl (p := p)).mpr
            (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
      · exact (SimpleGraph.caterpillarGraph p).mem_edgeFinset.mpr
          ((SimpleGraph.caterpillarGraph_adj_inl_inr (p := p)).mpr rfl)
    · rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
      · simp only [mapFn, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at hxy
        rcases hxy with ⟨h1, _⟩ | ⟨_, _⟩
        · exact congrArg Sum.inl (Fin.ext h1)
        · omega
      · simp [mapFn] at hxy
      · simp [mapFn] at hxy
      · simp only [mapFn, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
          reduceCtorEq, and_false, or_false] at hxy
        rcases hxy with ⟨rfl, hkl⟩; exact congrArg Sum.inr (Sigma.ext rfl hkl.2)
    · induction e using Sym2.ind with | _ u v =>
      have huv : (SimpleGraph.caterpillarGraph p).Adj u v :=
        (SimpleGraph.caterpillarGraph p).mem_edgeFinset.mp he
      rcases u with a | ⟨a, k⟩ <;> rcases v with b | ⟨b, l⟩
      · rw [SimpleGraph.caterpillarGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at huv
        rcases huv with hab | hba
        · refine ⟨.inl ⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [mapFn, show (⟨a.val + 1, by omega⟩ : Fin r) = b from Fin.ext hab]
        · refine ⟨.inl ⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [mapFn, show (⟨b.val + 1, by omega⟩ : Fin r) = a from Fin.ext hba, Sym2.eq_swap]
      · rcases SimpleGraph.caterpillarGraph_adj_inl_inr.mp huv with rfl
        exact ⟨.inr ⟨a, l⟩, Finset.mem_univ _, rfl⟩
      · rcases SimpleGraph.caterpillarGraph_adj_inr_inl.mp huv with rfl
        exact ⟨.inr ⟨a, k⟩, Finset.mem_univ _, by simp [mapFn, Sym2.eq_swap]⟩
      · exact False.elim (SimpleGraph.caterpillarGraph_adj_inr_inr.mp huv)
  rw [hbij, Fintype.sum_sum_type, Fintype.sum_sigma]; rfl

/-- Exact $\sigma$-irregularity formula for any parameterized caterpillar
`SimpleGraph.caterpillarGraph p` with `2 ≤ r` spine vertices. -/
theorem sigmaIrregularity_caterpillarGraph {r : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ) :
    (SimpleGraph.caterpillarGraph p).sigmaIrregularity =
      (((SimpleGraph.caterpillarGraph p).degree (.inl ⟨r - 1, by omega⟩) : ℝ) - 1) ^ 3 +
        (((SimpleGraph.caterpillarGraph p).degree (.inl ⟨0, by omega⟩) : ℝ) - 1) ^ 3 +
        (∑ i : Fin (r - 1),
          (((SimpleGraph.caterpillarGraph p).degree (.inl ⟨i.val, by omega⟩) : ℝ) -
            ((SimpleGraph.caterpillarGraph p).degree (.inl ⟨i.val + 1, by omega⟩) : ℝ)) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          (((SimpleGraph.caterpillarGraph p).degree (.inl i) : ℝ) - 1) ^ 2 *
            (((SimpleGraph.caterpillarGraph p).degree (.inl i) : ℝ) - 2) := by
  let G := SimpleGraph.caterpillarGraph p
  rw [G.sigmaIrregularity_eq_sum_edgeFinset,
    sum_edgeFinset_caterpillarGraph p
      (fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2) (fun _ _ ↦ by ring)]
  have hleaf : ∀ i : Fin r,
      ∑ k : Fin (p i), ((G.degree (.inl i) : ℝ) - (G.degree (.inr ⟨i, k⟩) : ℝ)) ^ 2 =
        (p i : ℝ) * ((G.degree (.inl i) : ℝ) - 1) ^ 2 := fun i ↦ by
    have hconst : ∀ k : Fin (p i), ((G.degree (.inl i) : ℝ) -
        (G.degree (.inr ⟨i, k⟩) : ℝ)) ^ 2 = ((G.degree (.inl i) : ℝ) - 1) ^ 2 := fun k ↦ by
      rw [SimpleGraph.degree_caterpillarGraph_inr p i k, Nat.cast_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hleaf]
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨r - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hsplit : ∑ i : Fin r, (p i : ℝ) * ((G.degree (.inl i) : ℝ) - 1) ^ 2 =
      (p i₁ : ℝ) * ((G.degree (.inl i₁) : ℝ) - 1) ^ 2 +
        (p i₀ : ℝ) * ((G.degree (.inl i₀) : ℝ) - 1) ^ 2 +
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
          (p i : ℝ) * ((G.degree (.inl i) : ℝ) - 1) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
    ring
  have hfilt : (Finset.univ.erase i₀).erase i₁ =
      Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true,
      ne_eq, Fin.ext_iff, i₀, i₁]
    have := i.isLt; omega
  have hp0 : (p i₀ : ℝ) = (G.degree (.inl i₀) : ℝ) - 1 := by
    rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr (Or.inl rfl)]; push_cast; ring
  have hp1 : (p i₁ : ℝ) = (G.degree (.inl i₁) : ℝ) - 1 := by
    rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr (Or.inr (by simp [i₁]; omega))]
    push_cast; ring
  have hpi : ∀ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
      (p i : ℝ) * ((G.degree (.inl i) : ℝ) - 1) ^ 2 =
        ((G.degree (.inl i) : ℝ) - 1) ^ 2 * ((G.degree (.inl i) : ℝ) - 2) := fun i hi ↦ by
    obtain ⟨hi0, hir⟩ := (Finset.mem_filter.mp hi).2
    rw [SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir]; push_cast; ring
  rw [hsplit, hfilt, hp0, hp1, Finset.sum_congr rfl hpi]; ring

/-- Exact $\sigma$-irregularity formula for `caterpillarOfSpineDeg d` under `IsValidSpineDeg d`. -/
theorem sigmaIrregularity_caterpillarOfSpineDeg {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      ((d ⟨r - 1, by have := (isValidSpineDeg_iff.mp hd).1; omega⟩ : ℝ) - 1) ^ 3 +
        ((d ⟨0, by have := (isValidSpineDeg_iff.mp hd).1; omega⟩ : ℝ) - 1) ^ 3 +
        (∑ i : Fin (r - 1),
          ((d ⟨i.val, by have := (isValidSpineDeg_iff.mp hd).1; omega⟩ : ℝ) -
            (d ⟨i.val + 1, by have := (isValidSpineDeg_iff.mp hd).1; omega⟩ : ℝ)) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) ^ 2 * ((d i : ℝ) - 2) := by
  have hdeg : ∀ i : Fin r,
      (SimpleGraph.caterpillarGraph (spineLeafCount d)).degree (.inl i) = d i :=
    fun i ↦ hd.degree_caterpillarOfSpineDeg_inl i
  change (SimpleGraph.caterpillarGraph (spineLeafCount d)).sigmaIrregularity = _
  rw [sigmaIrregularity_caterpillarGraph (isValidSpineDeg_iff.mp hd).1 (spineLeafCount d)]
  simp_rw [hdeg]

/-- Counterexample showing that extending the spine-edge sum to `i : Fin r` with zero-padded
out-of-range value `d_r = 0` strictly exceeds `(caterpillarOfSpineDeg d).sigmaIrregularity` on
the valid non-increasing spine-degree sequence `d = ![3, 2, 2]`. -/
theorem sigmaIrregularity_caterpillarOfSpineDeg_erratum_upper_limit :
    let d : Fin 3 → ℕ := ![3, 2, 2]
    let dPad : ℕ → ℝ := fun k ↦ if h : k < 3 then (d ⟨k, h⟩ : ℝ) else 0
    let wrongFormula : ℝ :=
      ((d ⟨2, by decide⟩ : ℝ) - 1) ^ 3 + ((d ⟨0, by decide⟩ : ℝ) - 1) ^ 3 +
        (∑ i : Fin 3, (dPad i.val - dPad (i.val + 1)) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3),
          ((d i : ℝ) - 1) ^ 2 * ((d i : ℝ) - 2)
    IsValidSpineDeg d ∧ Antitone d ∧ (caterpillarOfSpineDeg d).IsTree ∧
      (caterpillarOfSpineDeg d).IsCaterpillar ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity = 10 ∧
      wrongFormula = 14 ∧
      (caterpillarOfSpineDeg d).sigmaIrregularity < wrongFormula := by
  dsimp only
  have hd : IsValidSpineDeg (![3, 2, 2] : Fin 3 → ℕ) :=
    isValidSpineDeg_of_two_le (by decide) fun i ↦ by fin_cases i <;> decide
  have hant : Antitone (![3, 2, 2] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hfilt : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3)) = {1} := by decide
  have hsig : (caterpillarOfSpineDeg (![3, 2, 2] : Fin 3 → ℕ)).sigmaIrregularity = 10 := by
    rw [sigmaIrregularity_caterpillarOfSpineDeg hd, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero, hfilt, Finset.sum_singleton]
    norm_num
  have hwrong : ((![3, 2, 2] : Fin 3 → ℕ) ⟨2, by decide⟩ - 1 : ℝ) ^ 3 +
        ((![3, 2, 2] : Fin 3 → ℕ) ⟨0, by decide⟩ - 1 : ℝ) ^ 3 +
        (∑ i : Fin 3,
          ((if h : i.val < 3 then ((![3, 2, 2] : Fin 3 → ℕ) ⟨i.val, h⟩ : ℝ) else 0) -
            (if h : i.val + 1 < 3 then
              ((![3, 2, 2] : Fin 3 → ℕ) ⟨i.val + 1, h⟩ : ℝ) else 0)) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3),
          ((![3, 2, 2] : Fin 3 → ℕ) i - 1 : ℝ) ^ 2 *
            ((![3, 2, 2] : Fin 3 → ℕ) i - 2 : ℝ) = 14 := by
    rw [Fin.sum_univ_three, hfilt, Finset.sum_singleton]; norm_num
  exact ⟨hd, hant, isTree_caterpillarOfSpineDeg _, isCaterpillar_caterpillarOfSpineDeg _,
    hsig, hwrong, by linarith⟩

/-- Bilinear spine-edge coupling $\sum_{i=0}^{r-2} x_i x_{i+1}$ for `x : Fin r → ℝ`. -/
def sigmaPathBilinear {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  ∑ i : Fin (r - 1), x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩

/-- Definitional expansion of `sigmaPathBilinear`. -/
theorem sigmaPathBilinear_def {r : ℕ} (x : Fin r → ℝ) :
    sigmaPathBilinear x = ∑ i : Fin (r - 1), x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩ := by
  rfl

/-- Permutation-invariant vertex potential
$\sum_{i=0}^{r-1} x_i^2 (x_i - 1) + 2 \sum_{i=0}^{r-1} x_i^2$. -/
def sigmaPermInvariant {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  (∑ i : Fin r, x i ^ 2 * (x i - 1)) + 2 * ∑ i : Fin r, x i ^ 2

/-- Definitional expansion of `sigmaPermInvariant`. -/
theorem sigmaPermInvariant_def {r : ℕ} (x : Fin r → ℝ) :
    sigmaPermInvariant x = (∑ i : Fin r, x i ^ 2 * (x i - 1)) + 2 * ∑ i : Fin r, x i ^ 2 := by
  rfl

/-- `sigmaPermInvariant` is invariant under spine permutations `π : Equiv.Perm (Fin r)`. -/
@[simp] theorem sigmaPermInvariant_comp_perm {r : ℕ} (x : Fin r → ℝ) (π : Equiv.Perm (Fin r)) :
    sigmaPermInvariant (x ∘ π) = sigmaPermInvariant x := by
  simp only [sigmaPermInvariant_def, Function.comp_apply]
  rw [Equiv.sum_comp π (fun i ↦ x i ^ 2 * (x i - 1)), Equiv.sum_comp π (fun i ↦ x i ^ 2)]

private lemma sum_sq_add_succ_path {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℝ) :
    ∑ i : Fin (r - 1), (x ⟨i.val, by omega⟩ ^ 2 + x ⟨i.val + 1, by omega⟩ ^ 2) =
      2 * (∑ i : Fin r, x i ^ 2) - x ⟨0, by omega⟩ ^ 2 - x ⟨r - 1, by omega⟩ ^ 2 := by
  have hsplit : (∑ i : Fin r, x i ^ 2) = ∑ i : Fin ((r - 1) + 1), x ⟨i.val, by omega⟩ ^ 2 :=
    Fintype.sum_equiv (finCongr (by omega : r = (r - 1) + 1)) _ _ fun _ ↦ rfl
  have h1 : ∑ i : Fin (r - 1), x ⟨i.val, by omega⟩ ^ 2 =
      (∑ i : Fin r, x i ^ 2) - x ⟨r - 1, by omega⟩ ^ 2 := by
    rw [hsplit, Fin.sum_univ_castSucc]
    have hlast : (⟨(Fin.last (r - 1)).val, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := rfl
    simp only [hlast, Fin.val_castSucc]; ring
  have h2 : ∑ i : Fin (r - 1), x ⟨i.val + 1, by omega⟩ ^ 2 =
      (∑ i : Fin r, x i ^ 2) - x ⟨0, by omega⟩ ^ 2 := by
    rw [hsplit, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]; ring
  rw [Finset.sum_add_distrib, h1, h2]; ring

/-- Permutation-separation identity: for `hd : IsValidSpineDeg d`, with `x i := (d i : ℝ) - 1`,
`(caterpillarOfSpineDeg d).sigmaIrregularity = sigmaPermInvariant x - 2 * sigmaPathBilinear x`. -/
theorem sigmaIrregularity_caterpillarOfSpineDeg_eq_invariant_sub {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) :
    let x : Fin r → ℝ := fun i ↦ (d i : ℝ) - 1
    (caterpillarOfSpineDeg d).sigmaIrregularity =
      sigmaPermInvariant x - 2 * sigmaPathBilinear x := by
  have hr : 2 ≤ r := (isValidSpineDeg_iff.mp hd).1
  dsimp only
  let x : Fin r → ℝ := fun i ↦ (d i : ℝ) - 1
  rw [sigmaIrregularity_caterpillarOfSpineDeg hd]
  have hsq : ∀ i : Fin (r - 1),
      ((d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)) ^ 2 =
        (x ⟨i.val, by omega⟩ ^ 2 + x ⟨i.val + 1, by omega⟩ ^ 2) -
          2 * (x ⟨i.val, by omega⟩ * x ⟨i.val + 1, by omega⟩) := fun i ↦ by dsimp [x]; ring
  simp_rw [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_add_succ_path hr x]
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨r - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hfilt : (Finset.univ.erase i₀).erase i₁ =
      Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true,
      ne_eq, Fin.ext_iff, i₀, i₁]
    have := i.isLt; omega
  have hinv_split : ∑ i : Fin r, x i ^ 2 * (x i - 1) =
      x i₁ ^ 2 * (x i₁ - 1) + x i₀ ^ 2 * (x i₀ - 1) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          x i ^ 2 * (x i - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩), hfilt]
    ring
  have hint : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
      ((d i : ℝ) - 1) ^ 2 * ((d i : ℝ) - 2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
        x i ^ 2 * (x i - 1) := Finset.sum_congr rfl fun i _ ↦ by dsimp [x]; ring
  rw [sigmaPermInvariant_def, sigmaPathBilinear_def, hinv_split, hint]
  have hx0 : x i₀ = (d ⟨0, by omega⟩ : ℝ) - 1 := rfl
  have hx1 : x i₁ = (d ⟨r - 1, by omega⟩ : ℝ) - 1 := rfl
  dsimp only [x]; rw [← hx0, ← hx1]; ring

/-- Comparing $\sigma$-irregularity across two spine permutations reduces to comparing
`sigmaPathBilinear` in the opposite direction. -/
theorem sigmaIrregularity_caterpillarOfSpineDeg_perm_le_iff {r : ℕ} (hr : 2 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i : Fin r, 2 ≤ d i) (π₁ π₂ : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ π₁)).sigmaIrregularity ≤
        (caterpillarOfSpineDeg (d ∘ π₂)).sigmaIrregularity ↔
      sigmaPathBilinear ((fun i ↦ (d i : ℝ) - 1) ∘ π₂) ≤
        sigmaPathBilinear ((fun i ↦ (d i : ℝ) - 1) ∘ π₁) := by
  have h1 := sigmaIrregularity_caterpillarOfSpineDeg_eq_invariant_sub
    (isValidSpineDeg_comp_perm hr hd π₁)
  have h2 := sigmaIrregularity_caterpillarOfSpineDeg_eq_invariant_sub
    (isValidSpineDeg_comp_perm hr hd π₂)
  dsimp only [Function.comp_apply] at h1 h2
  have hx1 : (fun i : Fin r ↦ ((d (π₁ i) : ℝ) - 1)) = (fun i ↦ (d i : ℝ) - 1) ∘ π₁ := rfl
  have hx2 : (fun i : Fin r ↦ ((d (π₂ i) : ℝ) - 1)) = (fun i ↦ (d i : ℝ) - 1) ∘ π₂ := rfl
  rw [hx1, sigmaPermInvariant_comp_perm] at h1
  rw [hx2, sigmaPermInvariant_comp_perm] at h2
  rw [h1, h2]; constructor <;> intro h <;> linarith

end GeneralFormula

/-! ### 2. Uniform Caterpillar $\sigma(C(n, m))$ -/

section UniformCaterpillar

/-- For `n = 2`, the uniform caterpillar $C(2, m)$ has $\sigma(C(2, m)) = 2 m^3$. -/
theorem sigmaIrregularity_caterpillarGraph_const_two (m : ℕ) :
    (SimpleGraph.caterpillarGraph (fun _ : Fin 2 ↦ m)).sigmaIrregularity = 2 * (m : ℝ) ^ 3 := by
  let p : Fin 2 → ℕ := fun _ ↦ m
  rw [sigmaIrregularity_caterpillarGraph (by decide : 2 ≤ 2) p]
  have hd0 : (SimpleGraph.caterpillarGraph p).degree (.inl ⟨0, by decide⟩) = m + 1 :=
    SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (Or.inl rfl)
  have hd1 : (SimpleGraph.caterpillarGraph p).degree (.inl ⟨1, by decide⟩) = m + 1 :=
    SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (Or.inr rfl)
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < i.val ∧ i.val + 1 < 2) = ∅ := by decide
  rw [Fin.sum_univ_one, hfilt, Finset.sum_empty]
  simp only [Nat.reduceSub, Fin.val_zero]; rw [hd0, hd1]; push_cast; ring

/-- Counterexample showing that the formula $2m^3 + m - 2$ fails on $C(3, 1)$, which is a
caterpillar tree with $\sigma(C(3, 1)) = 8 \ne 1$. -/
theorem sigmaIrregularity_caterpillarGraph_const_three_one_counterexample :
    let G := SimpleGraph.caterpillarGraph (fun _ : Fin 3 ↦ 1)
    G.IsTree ∧ G.IsCaterpillar ∧ G.sigmaIrregularity = 8 ∧
      G.sigmaIrregularity ≠ 2 * (1 : ℝ) ^ 3 + 1 - 2 := by
  let p : Fin 3 → ℕ := fun _ ↦ 1
  have hsig : (SimpleGraph.caterpillarGraph p).sigmaIrregularity = 8 := by
    rw [sigmaIrregularity_caterpillarGraph (by decide : 2 ≤ 3) p]
    have hd0 : (SimpleGraph.caterpillarGraph p).degree (.inl ⟨0, by decide⟩) = 2 :=
      SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (Or.inl rfl)
    have hd1 : (SimpleGraph.caterpillarGraph p).degree (.inl ⟨1, by decide⟩) = 3 :=
      SimpleGraph.degree_caterpillarGraph_inl_of_interior p (by decide) (by decide)
    have hd2 : (SimpleGraph.caterpillarGraph p).degree (.inl ⟨2, by decide⟩) = 2 :=
      SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (Or.inr rfl)
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3) = {1} := by decide
    rw [Fin.sum_univ_two, hfilt, Finset.sum_singleton]
    have h0' : (⟨(0 : Fin 2).val, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := rfl
    have h1a : (⟨(0 : Fin 2).val + 1, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := rfl
    have h1b : (⟨(1 : Fin 2).val, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := rfl
    have h2' : (⟨(1 : Fin 2).val + 1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := rfl
    have h1c : (1 : Fin 3) = ⟨1, by decide⟩ := rfl
    rw [h0', h1a, h1b, h2', h1c, hd0, hd1, hd2]; norm_num
  refine ⟨SimpleGraph.isTree_caterpillarGraph p (by decide),
    SimpleGraph.isCaterpillar_caterpillarGraph p (by decide), hsig, ?_⟩
  rw [hsig]; norm_num

/-- Exact $\sigma$-irregularity of the uniform caterpillar $C(n, m)$ for all `3 ≤ n` and `m : ℕ`:
$\sigma(C(n, m)) = 2 m^3 + (n - 2) m (m + 1)^2 + 2$. -/
theorem sigmaIrregularity_caterpillarGraph_const_of_three_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    (SimpleGraph.caterpillarGraph (fun _ : Fin n ↦ m)).sigmaIrregularity =
      2 * (m : ℝ) ^ 3 + ((n - 2 : ℕ) : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 2 + 2 := by
  let p : Fin n → ℕ := fun _ ↦ m
  let G := SimpleGraph.caterpillarGraph p
  have hn2 : 2 ≤ n := by omega
  rw [sigmaIrregularity_caterpillarGraph hn2 p]
  have hd0 : G.degree (.inl ⟨0, by omega⟩) = m + 1 :=
    SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hn2 (Or.inl rfl)
  have hdlast : G.degree (.inl ⟨n - 1, by omega⟩) = m + 1 :=
    SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hn2 (Or.inr (by dsimp; omega))
  have hdint : ∀ {i : Fin n}, 0 < i.val → i.val + 1 < n → G.degree (.inl i) = m + 2 :=
    fun hi0 hir ↦ SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir
  let e0 : Fin (n - 1) := ⟨0, by omega⟩
  let elast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have he0_val : e0.val = 0 := rfl
  have helast_val : elast.val = n - 2 := rfl
  have he01 : e0 ≠ elast := fun h ↦ by
    have hv := congrArg Fin.val h; rw [he0_val, helast_val] at hv; omega
  have hspine : ∑ i : Fin (n - 1),
      ((G.degree (.inl ⟨i.val, by omega⟩) : ℝ) -
        (G.degree (.inl ⟨i.val + 1, by omega⟩) : ℝ)) ^ 2 = 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0),
      ← Finset.add_sum_erase (Finset.univ.erase e0) _
        (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ elast⟩)]
    have ht0 : ((G.degree (.inl ⟨e0.val, by omega⟩) : ℝ) -
        (G.degree (.inl ⟨e0.val + 1, by omega⟩) : ℝ)) ^ 2 = 1 := by
      have h0 : (⟨e0.val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext he0_val
      have h1 : (⟨e0.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
      rw [h0, h1, hd0, hdint (i := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
      push_cast; ring
    have htlast : ((G.degree (.inl ⟨elast.val, by omega⟩) : ℝ) -
        (G.degree (.inl ⟨elast.val + 1, by omega⟩) : ℝ)) ^ 2 = 1 := by
      have hl : (⟨elast.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [helast_val]; omega)
      have hl0 : (⟨elast.val, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext helast_val
      rw [hl0, hl, hdint (i := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega), hdlast]
      push_cast; ring
    have hrest : ∑ i ∈ (Finset.univ.erase e0).erase elast,
        ((G.degree (.inl ⟨i.val, by omega⟩) : ℝ) -
          (G.degree (.inl ⟨i.val + 1, by omega⟩) : ℝ)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ elast := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : 0 < i.val := by by_contra hle; apply hi0; exact Fin.ext (by simp [e0]; omega)
      have hv1 : i.val ≠ n - 2 := fun h ↦ hi1 (Fin.ext (helast_val ▸ h))
      have hil : i.val + 1 < n := by have := i.isLt; omega
      rw [hdint (i := ⟨i.val, by omega⟩) (by dsimp; omega) (by dsimp; omega),
        hdint (i := ⟨i.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega), sub_self, sq,
        mul_zero]
    rw [ht0, htlast, hrest]; ring
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < i.val ∧ i.val + 1 < n)
  have hS_eq : S = (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      ne_eq, Fin.ext_iff]
    have := i.isLt; omega
  have hS_card : #S = n - 2 := by
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hS_sum : ∑ i ∈ S, (((G.degree (.inl i) : ℝ) - 1) ^ 2 * ((G.degree (.inl i) : ℝ) - 2)) =
      ((n - 2 : ℕ) : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 2 := by
    have hconst : ∀ i ∈ S, ((G.degree (.inl i) : ℝ) - 1) ^ 2 * ((G.degree (.inl i) : ℝ) - 2) =
          (m : ℝ) * ((m : ℝ) + 1) ^ 2 := fun i hi ↦ by
      obtain ⟨hi0, hir⟩ := (Finset.mem_filter.mp hi).2; rw [hdint hi0 hir]; push_cast; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS_card, nsmul_eq_mul]; ring
  rw [hd0, hdlast, hspine, hS_sum]; push_cast; ring

/-- Complete piecewise $\sigma$-irregularity formula for the uniform caterpillar $C(n, m)$ for
all `2 ≤ n` and `m : ℕ`. -/
theorem sigmaIrregularity_uniform_caterpillar {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (SimpleGraph.caterpillarGraph (fun _ : Fin n ↦ m)).sigmaIrregularity =
      if n = 2 then 2 * (m : ℝ) ^ 3
      else 2 * (m : ℝ) ^ 3 + ((n - 2 : ℕ) : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 2 + 2 := by
  split_ifs with h2
  · subst h2; exact sigmaIrregularity_caterpillarGraph_const_two m
  · exact sigmaIrregularity_caterpillarGraph_const_of_three_le (by omega) m

end UniformCaterpillar

end Papers.arxiv_2503_12909
