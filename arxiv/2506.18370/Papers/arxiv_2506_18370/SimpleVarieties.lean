module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18370.Khinchin
public import Papers.arxiv_2506_18370.RootedTrees
public import Papers.arxiv_2506_18370.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.TreeLukasiewicz.Series

import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Simple Varieties of Trees and Outdegree-Weighted Tree Sums

This module formalizes Section 5 of `arXiv:2506.18370` (Víctor J. Maciá, *"Galton-Watson
processes, simple varieties of trees and Khinchin families"*):

1. **Outdegree multiplicities and simple-variety tree weights (`main.tex:576-580`)**:
   the vertex-degree histogram $k_j(a)$ (`treeOutdegreeCount`), the handshake identities
   $\sum_{j=0}^{|a|-1} k_j(a) = |a|$ (`sum_treeOutdegreeCount`) and
   $\sum_{j=0}^{|a|-1} j k_j(a) = |a| - 1$ (`sum_mul_treeOutdegreeCount`), and the
   multiplicative tree weight $\omega(a) = \prod_{j=0}^\infty b_j^{k_j(a)}$ (`treeWeight`,
   `treeWeight_eq_prod_range`, `treeWeight_eq_tprod`).
2. **Proposition A (`propo: weights`, `main.tex:581-586`)**:
   $A_n = [X^n] g(X) = \sum_{a \in \mathcal{G}_n} \omega(a)$
   (`coeff_lagrangeSolution_eq_sum_treeWeight`).
3. **Forest weight identity (`main.tex:607`)**:
   $[X^n] g(X)^m = \sum_{(a_1, \dots, a_m) \in \mathcal{G}_n^{(m)}} \prod_{i=1}^m \omega(a_i)$
   (`coeff_lagrangeSolution_pow_eq_sum_forestWeight`).
4. **Eventual positivity modulo $Q_\psi$**:
   for every $\psi \in \mathcal{K}$, $A_n > 0$ for all sufficiently large
   $n \equiv 1 \pmod{Q_\psi}$ (`eventually_coeff_lagrangeSolution_pos_of_modEq`), established
   via the Frobenius–Schur submonoid theorem (`Nat.exists_mem_closure_of_ge`) and root-branching.

## Main declarations

- `Papers.arxiv_2506_18370.treeOutdegreeCount`,
  `Papers.arxiv_2506_18370.sum_treeOutdegreeCount`,
  `Papers.arxiv_2506_18370.sum_mul_treeOutdegreeCount`
- `Papers.arxiv_2506_18370.treeWeight`,
  `Papers.arxiv_2506_18370.treeWeight_eq_prod_range`,
  `Papers.arxiv_2506_18370.treeWeight_eq_tprod`
- `Papers.arxiv_2506_18370.coeff_lagrangeSolution_eq_sum_treeWeight`,
  `Papers.arxiv_2506_18370.coeff_lagrangeSolution_pow_eq_sum_forestWeight`,
  `Papers.arxiv_2506_18370.eventually_coeff_lagrangeSolution_pos_of_modEq`

## Source correspondence

- Section 5 (`main.tex:567-608`): `treeOutdegreeCount`,
  `sum_treeOutdegreeCount`, `sum_mul_treeOutdegreeCount`, `treeWeight`,
  `treeWeight_eq_prod_range`, `treeWeight_eq_tprod`,
  `coeff_lagrangeSolution_eq_sum_treeWeight`, `coeff_lagrangeSolution_pow_eq_sum_forestWeight`.
- Section 6.4 positivity (`main.tex:950, 975`):
  `eventually_coeff_lagrangeSolution_pos_of_modEq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_18370

open Filter PowerSeries ProbabilityTheory Set

/-! ### Outdegree Multiplicities and Tree Weights -/

section TreeWeights

/-- Outdegree multiplicity $k_j(V)$: the number of vertices in `V` with exactly `j` children. -/
def treeOutdegreeCount (V : Finset (List ℕ)) (j : ℕ) : ℕ :=
  (V.filter fun u ↦ treeOffspringCount V u = j).card

/-- Definitional unfolding of `treeOutdegreeCount`. -/
theorem treeOutdegreeCount_def (V : Finset (List ℕ)) (j : ℕ) :
    treeOutdegreeCount V j = (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  rw [treeOutdegreeCount]

/-- Pointwise evaluation of `treeOutdegreeCount`. -/
@[simp, grind =]
theorem treeOutdegreeCount_apply (V : Finset (List ℕ)) (j : ℕ) :
    treeOutdegreeCount V j = (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  rw [treeOutdegreeCount]

/-- Every vertex in `V` has strictly fewer than `V.card` children, so `treeOutdegreeCount V j = 0`
for `V.card ≤ j`. -/
theorem treeOutdegreeCount_eq_zero_of_card_le (V : Finset (List ℕ)) {j : ℕ} (hj : V.card ≤ j) :
    treeOutdegreeCount V j = 0 := by
  rw [treeOutdegreeCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu heq
  have hlt := treeOffspringCount_lt_card hu
  omega

/-- Vertex-count identity (`main.tex:644`):
$\sum_{j=0}^{|V|-1} k_j(V) = |V|$. -/
theorem sum_treeOutdegreeCount (V : Finset (List ℕ)) :
    ∑ j ∈ Finset.range V.card, treeOutdegreeCount V j = V.card := by
  have hmap : ∀ u ∈ V, treeOffspringCount V u ∈ Finset.range V.card := fun u hu ↦
    Finset.mem_range.mpr (treeOffspringCount_lt_card hu)
  have hcard := Finset.card_eq_sum_card_fiberwise (s := V) (t := Finset.range V.card)
    (f := fun u ↦ treeOffspringCount V u) hmap
  simp_rw [treeOutdegreeCount_apply]
  exact hcard.symm

/-- Total outdegree identity for rooted plane trees:
$\sum_{u \in V} k_u(V) = |V| - 1$. -/
theorem sum_treeOffspringCount_eq_card_sub_one {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    ∑ u ∈ V, treeOffspringCount V u = V.card - 1 := by
  have hstrong : ∀ n : ℕ, ∀ W : Finset (List ℕ), IsRootedOrderedTree W → W.card ≤ n →
      ∑ u ∈ W, treeOffspringCount W u = W.card - 1 := by
    intro n
    induction n with
    | zero =>
      intro W hW hcard
      have h1 := one_le_card_of_isRootedOrderedTree hW
      omega
    | succ n ih =>
      intro W hW hcard
      let k := treeOffspringCount W []
      let F : Fin k → Finset (List ℕ) := fun i ↦ treeSubtree W [(i : ℕ)]
      have hF : ∀ i : Fin k, IsRootedOrderedTree (F i) := (root_subtrees_props hW).1
      have hW_eq : W = treeBranch k F := eq_treeBranch_root hW
      have hcard_eq : W.card = 1 + ∑ i : Fin k, (F i).card := by
        conv_lhs => rw [hW_eq, card_treeBranch]
      have hsum_branch :
          ∑ u ∈ treeBranch k F, treeOffspringCount (treeBranch k F) u =
            k + ∑ i : Fin k, ∑ w ∈ F i, treeOffspringCount (F i) w := by
        nth_rw 1 [treeBranch_def]
        rw [Finset.sum_insert (by simp), treeOffspringCount_treeBranch_nil hF]
        congr 1
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (f := fun x ↦ treeOffspringCount (treeBranch k F) x)
            (g := fun w ↦ ((i : ℕ) :: w))
            fun _ _ _ _ h ↦ (List.cons.inj h).2]
          exact Finset.sum_congr rfl fun w _ ↦ treeOffspringCount_treeBranch_cons F i w
        · intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
          rcases Finset.mem_image.mp hu₁ with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp hu₂ with ⟨w₂, _, h⟩
          exact Fin.ext (List.cons.inj h).1.symm
      have hih : ∀ i : Fin k, ∑ w ∈ F i, treeOffspringCount (F i) w = (F i).card - 1 := by
        intro i
        have hle_sum : (F i).card ≤ ∑ j : Fin k, (F j).card :=
          Finset.single_le_sum (f := fun j : Fin k ↦ (F j).card) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        exact ih (F i) (hF i) (by omega)
      rw [hW_eq, hsum_branch]
      simp_rw [hih]
      have hsum_ones : ∑ i : Fin k, ((F i).card - 1 + 1) = ∑ i : Fin k, (F i).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := one_le_card_of_isRootedOrderedTree (hF i)
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin] at hsum_ones
      rw [← hW_eq, hcard_eq]
      omega
  exact hstrong V.card V hV le_rfl

/-- Edge-count identity (`main.tex:645`):
$\sum_{j=0}^{|V|-1} j k_j(V) = |V| - 1$. -/
theorem sum_mul_treeOutdegreeCount {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    ∑ j ∈ Finset.range V.card, j * treeOutdegreeCount V j = V.card - 1 := by
  have hmap : ∀ u ∈ V, treeOffspringCount V u ∈ Finset.range V.card := fun u hu ↦
    Finset.mem_range.mpr (treeOffspringCount_lt_card hu)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := V) (t := Finset.range V.card)
    (g := fun u ↦ treeOffspringCount V u) hmap (fun u ↦ treeOffspringCount V u)
  rw [sum_treeOffspringCount_eq_card_sub_one hV] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ u ∈ V.filter (fun u ↦ treeOffspringCount V u = j), treeOffspringCount V u =
      ∑ _u ∈ V.filter (fun u ↦ treeOffspringCount V u = j), j :=
    Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, treeOutdegreeCount_apply]

/-- Simple-variety tree weight $\omega(V) = \prod_{u \in V} b_{k_u(V)}$ with node weights
$b_j = [X^j]\psi$. -/
noncomputable def treeWeight (ψ : ℝ⟦X⟧) (V : Finset (List ℕ)) : ℝ :=
  orderedTreeWeight (fun j ↦ coeff j ψ) V

/-- Definitional unfolding of `treeWeight`. -/
theorem treeWeight_def (ψ : ℝ⟦X⟧) (V : Finset (List ℕ)) :
    treeWeight ψ V = orderedTreeWeight (fun j ↦ coeff j ψ) V := by
  rw [treeWeight]

/-- Nonnegativity of `treeWeight ψ V` when `ψ` has nonnegative coefficients. -/
theorem treeWeight_nonneg {ψ : ℝ⟦X⟧} (hψ : HasNonnegCoeffs ψ) (V : Finset (List ℕ)) :
    0 ≤ treeWeight ψ V := by
  rw [treeWeight_def, orderedTreeWeight_def]
  exact Finset.prod_nonneg fun u _ ↦ hψ.coeff_nonneg (treeOffspringCount V u)

/-- Weight of the single-node tree `{[]}` is $b_0 = [X^0]\psi$. -/
@[simp]
theorem treeWeight_singleton_nil (ψ : ℝ⟦X⟧) : treeWeight ψ {[]} = coeff 0 ψ := by
  rw [treeWeight_def, orderedTreeWeight_singleton_nil]

/-- Root-branching multiplicativity of `treeWeight`:
$\omega(\mathrm{treeBranch}\;k\;F) = b_k \prod_{i=0}^{k-1} \omega(F_i)$. -/
theorem treeWeight_treeBranch (ψ : ℝ⟦X⟧) {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    treeWeight ψ (treeBranch k F) = coeff k ψ * ∏ i : Fin k, treeWeight ψ (F i) := by
  simp only [treeWeight_def]
  exact orderedTreeWeight_treeBranch (fun j ↦ coeff j ψ) hF

/-- Finite product formula $\omega(V) = \prod_{j=0}^{|V|-1} b_j^{k_j(V)}$. -/
theorem treeWeight_eq_prod_range (ψ : ℝ⟦X⟧) (V : Finset (List ℕ)) :
    treeWeight ψ V =
      ∏ j ∈ Finset.range V.card, coeff j ψ ^ treeOutdegreeCount V j := by
  rw [treeWeight_def, orderedTreeWeight_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [treeOutdegreeCount_apply]

/-- Finitely supported product formula $\omega(V) = \prod^{\mathrm{fin}}_{j : \mathbb{N}}
b_j^{k_j(V)}$. -/
theorem treeWeight_eq_finprod (ψ : ℝ⟦X⟧) (V : Finset (List ℕ)) :
    treeWeight ψ V = ∏ᶠ j : ℕ, coeff j ψ ^ treeOutdegreeCount V j := by
  rw [treeWeight_def, orderedTreeWeight_eq_finprod]
  refine finprod_congr fun j ↦ ?_
  rw [treeOutdegreeCount_apply]

/-- Infinite product formula (`main.tex:578`):
$\omega(V) = \prod_{j=0}^\infty b_j^{k_j(V)}$. -/
theorem treeWeight_eq_tprod (ψ : ℝ⟦X⟧) (V : Finset (List ℕ)) :
    treeWeight ψ V = ∏' j : ℕ, coeff j ψ ^ treeOutdegreeCount V j := by
  rw [treeWeight_eq_prod_range, tprod_eq_prod]
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  rw [treeOutdegreeCount_eq_zero_of_card_le V hj, pow_zero]

end TreeWeights

/-! ### Section 5: Proposition A, Forest Powers, and Eventual Positivity -/

section PropositionA

/-- **Proposition A (`propo: weights`, `main.tex:581-586`)**: for any power series $\psi$ with
invertible constant term (in particular $\psi \in \mathcal{K}$),
$A_n = [X^n] g = \sum_{V \in \mathcal{G}_n} \omega(V)$. -/
theorem coeff_lagrangeSolution_eq_sum_treeWeight {ψ : ℝ⟦X⟧}
    (hψ₀ : IsUnit (constantCoeff ψ)) (n : ℕ) :
    coeff n (lagrangeSolution ψ) = ∑ V ∈ finsetRootedOrderedTrees n, treeWeight ψ V := by
  have hmk : PowerSeries.mk (fun j ↦ coeff j ψ) = ψ := by
    ext j
    rw [coeff_mk]
  have hmk₀ : IsUnit (constantCoeff (PowerSeries.mk fun j ↦ coeff j ψ)) := by
    simpa only [hmk] using hψ₀
  have hsum := sum_orderedTreeWeight_eq_coeff_lagrangeSeries (fun j ↦ coeff j ψ) hmk₀ n
  have hlag : lagrangeSeries (PowerSeries.mk fun j ↦ coeff j ψ) hmk₀ = lagrangeSeries ψ hψ₀ := by
    congr 1
  rw [hlag, ← lagrangeSolution_eq_lagrangeSeries hψ₀] at hsum
  refine hsum.symm.trans (Finset.sum_congr rfl fun V _ ↦ ?_)
  rw [treeWeight_def]

/-- Forest-weight identity (`main.tex:607`): for `m, n : ℕ`,
$[X^n] g^m = \sum_{F \in \mathcal{G}_n^{(m)}} \prod_{i=0}^{m-1} \omega(F_i)$. -/
theorem coeff_lagrangeSolution_pow_eq_sum_forestWeight {ψ : ℝ⟦X⟧}
    (hψ₀ : IsUnit (constantCoeff ψ)) (m n : ℕ) :
    coeff n (lagrangeSolution ψ ^ m) =
      ∑ F ∈ finsetRootedOrderedForests m n, ∏ i : Fin m, treeWeight ψ (F i) := by
  have hmk : PowerSeries.mk (fun j ↦ coeff j ψ) = ψ := by
    ext j
    rw [coeff_mk]
  have hmk₀ : IsUnit (constantCoeff (PowerSeries.mk fun j ↦ coeff j ψ)) := by
    simpa only [hmk] using hψ₀
  have hsum := sum_orderedForestWeight_eq_coeff_pow_lagrangeSeries (fun j ↦ coeff j ψ) hmk₀ m n
  have hlag : lagrangeSeries (PowerSeries.mk fun j ↦ coeff j ψ) hmk₀ = lagrangeSeries ψ hψ₀ := by
    congr 1
  rw [hlag, ← lagrangeSolution_eq_lagrangeSeries hψ₀] at hsum
  refine hsum.symm.trans (Finset.sum_congr rfl fun F _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [treeWeight_def]

/-- Eventual positivity of Lagrange coefficients along $n \equiv 1 \pmod{Q_\psi}$ for EVERY
$\psi \in \mathcal{K}$ (both $\mathcal{K}^\star$ and $\mathcal{K} \setminus \mathcal{K}^\star$). -/
theorem eventually_coeff_lagrangeSolution_pos_of_modEq {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    ∀ᶠ n : ℕ in Filter.atTop, n ≡ 1 [MOD ψ.coeffPeriod] →
      0 < coeff n (lagrangeSolution ψ) := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ coeff k ψ ≠ 0}
  have hgcd : Nat.setGcd S = ψ.coeffPeriod := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine dvd_coeffPeriod fun k hk1 hk0 ↦ ?_
      exact Nat.setGcd_dvd_of_mem ⟨hk1, hk0⟩
    · rw [Nat.dvd_setGcd_iff]
      intro k hk
      exact coeffPeriod_dvd_of_coeff_ne_zero ψ hk.1 hk.2
  let P : ℕ → Prop := fun m ↦
    ∃ V ∈ finsetRootedOrderedTrees (m + 1), 0 < treeWeight ψ V
  have hP0 : P 0 := by
    refine ⟨{[]}, ?_, ?_⟩
    · rw [zero_add, finsetRootedOrderedTrees_one]
      exact Finset.mem_singleton_self _
    · rw [treeWeight_singleton_nil]
      exact hψ.coeff_zero_pos
  have hPstep : ∀ (k : ℕ), k ∈ S → ∀ (m : ℕ), P m → P (m + k) := by
    rintro k ⟨hk1, hk0⟩ m ⟨V, hVmem, hVw⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨hVtree, hVcard⟩ := mem_finsetRootedOrderedTrees_iff.mp hVmem
    let F : Fin (k' + 1) → Finset (List ℕ) := Fin.cons V (fun _ ↦ {[]})
    have hFtree : ∀ i : Fin (k' + 1), IsRootedOrderedTree (F i) :=
      Fin.cases hVtree fun _ ↦ isRootedOrderedTree_singleton_nil
    refine ⟨treeBranch (k' + 1) F, mem_finsetRootedOrderedTrees_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact IsRootedOrderedTree.treeBranch hFtree
    · rw [card_treeBranch, Fin.sum_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ, Finset.card_singleton, Finset.sum_const,
        smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      omega
    · rw [treeWeight_treeBranch ψ hFtree, Fin.prod_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ, treeWeight_singleton_nil,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hkpos : 0 < coeff (k' + 1) ψ :=
        lt_of_le_of_ne (hψ.hasNonnegCoeffs.coeff_nonneg (k' + 1)) hk0.symm
      exact mul_pos hkpos (mul_pos hVw (pow_pos hψ.coeff_zero_pos k'))
  have hPclos : ∀ x ∈ AddSubmonoid.closure S, ∀ m : ℕ, P m → P (m + x) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem k hk => exact hPstep k hk
    | zero => intro m hm; simpa only [add_zero] using hm
    | add x y _ _ ihx ihy =>
      intro m hm
      rw [← add_assoc]
      exact ihy (m + x) (ihx m hm)
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn hmod ↦ ?_⟩
  have h1n : 1 ≤ n := by omega
  have hdvd : ψ.coeffPeriod ∣ n - 1 := by
    rw [Nat.modEq_iff_dvd] at hmod
    exact_mod_cast (by simpa [Int.natCast_sub h1n] using dvd_sub_comm.mp hmod :
      ((ψ.coeffPeriod : ℤ) ∣ ((n - 1 : ℕ) : ℤ)))
  have hm_clos : n - 1 ∈ AddSubmonoid.closure S := hN (n - 1) (by omega) (hgcd ▸ hdvd)
  obtain ⟨V, hVmem, hVw⟩ := hPclos (n - 1) hm_clos 0 hP0
  rw [zero_add, Nat.sub_add_cancel h1n] at hVmem
  rw [coeff_lagrangeSolution_eq_sum_treeWeight hψ.isUnit_constantCoeff n]
  exact hVw.trans_le (Finset.single_le_sum (fun W _ ↦ treeWeight_nonneg hψ.hasNonnegCoeffs W)
    hVmem)

end PropositionA

end Papers.arxiv_2506_18370
