module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2506_05861.CycleCorona
public import Papers.arxiv_2506_05861.Defs
public import Papers.arxiv_2506_05861.SpectralMatrix

import Mathlib.Topology.Order.IntermediateValue

/-!
# Girth-Three Cubic Graphs and the 3-Prism Characterization (`arXiv:2506.05861v1`)

This module formalizes the girth-3 case of Krystal Guo and Gordon F. Royle, *"Cubic graphs with
no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`), proving that two triangles sharing
an edge force eigenvalue `-1`, computing the characteristic polynomial and least eigenvalue bounds
of the `3 × 3` principal submatrix `girth3Submatrix`, and establishing both the quantitative
spectral dichotomy and the `3`-prism (`K₃ □ K₂`) uniqueness characterization.

## Main declarations

- `Papers.«arxiv-2506.05861».exists_adjEigenvalues_eq_neg_one_of_two_triangles`: two triangles
  sharing an edge in a cubic graph yield eigenvalue `-1` (`lem:twotri`).
- `Papers.«arxiv-2506.05861».girth3Submatrix`, `Papers.«arxiv-2506.05861».det_girth3Submatrix`,
  `Papers.«arxiv-2506.05861».charpoly_girth3Submatrix`: the `3 × 3` matrix `M_{SS}`, its
  determinant `-3`, and its characteristic polynomial `X^3 - 9X^2 + 13X + 3`.
- `Papers.«arxiv-2506.05861».girth3LeastEigenvalue`,
  `Papers.«arxiv-2506.05861».girth3LeastEigenvalue_mem_Icc`: least eigenvalue `τ' ∈ [-0.21, -0.20]`
  of `girth3Submatrix`.
- `Papers.«arxiv-2506.05861».nonempty_iso_threePrism_or_exists_adjEigenvalues_of_girth_three`:
  quantitative girth-3 spectral dichotomy (`lem:quant`).
- `Papers.«arxiv-2506.05861».nonempty_iso_threePrism_of_girth_three`: every connected cubic graph
  of girth `3` with no eigenvalues in `(-2, 0)` is isomorphic to `K₃ □ K₂` (`lem:g3-prism`).

## Source correspondence

- `girth3.tex` (`12-18`, `\label{lem:twotri}`):
  `exists_adjEigenvalues_eq_neg_one_of_two_triangles`.
- `girth3.tex` (`32-68`, `\label{lem:g3-prism}`, `\label{mymat}`): `girth3Submatrix`,
  `det_girth3Submatrix`, `nonempty_iso_threePrism_of_girth_three`.
- `girth3.tex` (`121-130`, `\label{lem:quant}`): `charpoly_girth3Submatrix`,
  `girth3LeastEigenvalue`, `nonempty_iso_threePrism_or_exists_adjEigenvalues_of_girth_three`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-! ### 1. Two Triangles Sharing an Edge (`lem:twotri`) -/

section TwoTriangles

private lemma neighborFinset_eq_of_degree_three_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hva, hvb, hvc]
  · rw [G.card_neighborFinset_eq_degree, hdeg]
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    exact hcard.ge

/-- Lemma `lem:twotri` (`girth3.tex:12-18`): if a finite cubic graph `G` contains two distinct
triangles `{a, b, c}` and `{a, b, d}` sharing the edge `{a, b}`, then `-1` is an eigenvalue of
`G` (and hence `G` fails `NoEigenvaluesInOpenNegTwoZero`). -/
theorem exists_adjEigenvalues_eq_neg_one_of_two_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {a b c d : V} (hcd : c ≠ d) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) :
    (∃ i : Fin (Fintype.card V), G.adjEigenvalues i = -1) ∧
      ¬ NoEigenvaluesInOpenNegTwoZero G := by
  have hna : G.neighborFinset a = {b, c, d} :=
    neighborFinset_eq_of_degree_three_of_subset (hreg a) hbc.ne hbd.ne hcd hab hac had
  have hnb : G.neighborFinset b = {a, c, d} :=
    neighborFinset_eq_of_degree_three_of_subset (hreg b) hac.ne had.ne hcd hab.symm hbc hbd
  let x : V → ℝ := fun z ↦ if z = a then 1 else if z = b then -1 else 0
  have hx : x ≠ 0 := by
    intro h0
    have hxa : x a = 0 := congrFun h0 a
    simp [x] at hxa
  have hmul : (G.adjMatrix ℝ) *ᵥ x = (-1 : ℝ) • x := by
    ext z
    have hsum : ((G.adjMatrix ℝ) *ᵥ x) z =
        (if G.Adj z a then (1 : ℝ) else 0) - (if G.Adj z b then (1 : ℝ) else 0) := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ w : V, G.adjMatrix ℝ z w * x w =
          (if w = a then if G.Adj z a then (1 : ℝ) else 0 else 0) +
          (if w = b then -(if G.Adj z b then (1 : ℝ) else 0) else 0) := by
        intro w
        by_cases hwa : w = a
        · subst hwa; simp [x, hab.ne, SimpleGraph.adjMatrix_apply]
        · by_cases hwb : w = b
          · subst hwb; simp [x, hwa, SimpleGraph.adjMatrix_apply]
          · simp [x, hwa, hwb]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hsum, Pi.smul_apply, smul_eq_mul]
    by_cases hza : z = a
    · subst hza; simp [x, hab]
    · by_cases hzb : z = b
      · subst hzb; simp [x, hza, hab.symm]
      · have hadj_eq : G.Adj z a ↔ G.Adj z b := by
          rw [G.adj_comm z a, G.adj_comm z b, ← SimpleGraph.mem_neighborFinset,
            ← SimpleGraph.mem_neighborFinset, hna, hnb]
          simp [hza, hzb]
        simp [x, hza, hzb, hadj_eq]
  exact neg_one_mem_range_adjEigenvalues_of_mulVec G hx hmul

end TwoTriangles

/-! ### 2. The `3 × 3` Girth-Three Submatrix and Its Least Eigenvalue -/

section SubmatrixSpectrum

/-- The `3 × 3` principal submatrix `M_{SS}` of `M(G)` arising from `S = {v, w, w'}` around a
triangle without an opposite triangle (`girth3.tex:56-65`). -/
def girth3Submatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, 3, 1], ![3, 3, 2], ![1, 2, 3]]

/-- Definitional expansion of `girth3Submatrix`. -/
theorem girth3Submatrix_def :
    girth3Submatrix = Matrix.of ![![3, 3, 1], ![3, 3, 2], ![1, 2, 3]] := rfl

/-- Entrywise evaluation of `girth3Submatrix`. -/
@[simp, grind =]
theorem girth3Submatrix_apply (i j : Fin 3) :
    girth3Submatrix i j = ![![(3 : ℝ), 3, 1], ![3, 3, 2], ![1, 2, 3]] i j := rfl

/-- `girth3Submatrix` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_girth3Submatrix : girth3Submatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The determinant of `girth3Submatrix` is `-3`. -/
theorem det_girth3Submatrix : girth3Submatrix.det = -3 := by
  rw [Matrix.det_fin_three]
  norm_num

/-- The monic characteristic polynomial of `girth3Submatrix` is `X ^ 3 - 9 * X ^ 2 + 13 * X + 3`.
-/
theorem charpoly_girth3Submatrix :
    girth3Submatrix.charpoly =
      Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 + 13 * Polynomial.X + 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true]
  rw [show girth3Submatrix 0 0 = 3 from rfl, show girth3Submatrix 0 1 = 3 from rfl,
    show girth3Submatrix 0 2 = 1 from rfl, show girth3Submatrix 1 0 = 3 from rfl,
    show girth3Submatrix 1 1 = 3 from rfl, show girth3Submatrix 1 2 = 2 from rfl,
    show girth3Submatrix 2 0 = 1 from rfl, show girth3Submatrix 2 1 = 2 from rfl,
    show girth3Submatrix 2 2 = 3 from rfl]
  simp only [Polynomial.C_ofNat, Polynomial.C_1]
  ring

/-- The least eigenvalue `τ'` of `girth3Submatrix`. -/
noncomputable def girth3LeastEigenvalue : ℝ :=
  isHermitian_girth3Submatrix.eigenvalues₀ ⟨2, by decide⟩

/-- Definitional expansion of `girth3LeastEigenvalue`. -/
theorem girth3LeastEigenvalue_def :
    girth3LeastEigenvalue = isHermitian_girth3Submatrix.eigenvalues₀ ⟨2, by decide⟩ := rfl

private lemma charpoly_girth3Submatrix_eq_prod :
    girth3Submatrix.charpoly =
      ∏ i : Fin 3,
        (Polynomial.X - Polynomial.C (isHermitian_girth3Submatrix.eigenvalues₀ i)) := by
  rw [isHermitian_girth3Submatrix.charpoly_eq]
  let e : Fin 3 ≃ Fin 3 := (Fintype.equivOfCardEq (Fintype.card_fin 3)).symm
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private lemma exists_root_girth3Charpoly_Ioo {a b : ℝ} (hab : a ≤ b)
    (ha : a ^ 3 - 9 * a ^ 2 + 13 * a + 3 < 0)
    (hb : 0 < b ^ 3 - 9 * b ^ 2 + 13 * b + 3) :
    ∃ r ∈ Set.Ioo a b, girth3Submatrix.charpoly.eval r = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 9 * x ^ 2 + 13 * x + 3
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have : Continuous f := by fun_prop
    exact this.continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hab hcont ⟨ha, hb⟩
  refine ⟨r, hr_mem, ?_⟩
  rw [charpoly_girth3Submatrix]
  simpa [f] using hr_eq

private lemma exists_root_girth3Charpoly_Ioo' {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < a ^ 3 - 9 * a ^ 2 + 13 * a + 3)
    (hb : b ^ 3 - 9 * b ^ 2 + 13 * b + 3 < 0) :
    ∃ r ∈ Set.Ioo a b, girth3Submatrix.charpoly.eval r = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 9 * x ^ 2 + 13 * x + 3
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have : Continuous f := by fun_prop
    exact this.continuousOn
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo' hab hcont ⟨hb, ha⟩
  refine ⟨r, hr_mem, ?_⟩
  rw [charpoly_girth3Submatrix]
  simpa [f] using hr_eq

/-- The least eigenvalue `τ'` of `girth3Submatrix` lies in `(-0.21, -0.20)`. -/
theorem girth3LeastEigenvalue_mem_Ioo :
    girth3LeastEigenvalue ∈ Set.Ioo (-0.21 : ℝ) (-0.20 : ℝ) := by
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ :=
    exists_root_girth3Charpoly_Ioo (a := -0.21) (b := -0.20) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ :=
    exists_root_girth3Charpoly_Ioo' (a := 2) (b := 3) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨r₀, hr₀_mem, hr₀_root⟩ :=
    exists_root_girth3Charpoly_Ioo (a := 7) (b := 8) (by norm_num)
      (by norm_num) (by norm_num)
  let e : Fin 3 → ℝ := isHermitian_girth3Submatrix.eigenvalues₀
  have hmem : ∀ r : ℝ, girth3Submatrix.charpoly.eval r = 0 → ∃ i : Fin 3, e i = r := by
    intro r hr
    rw [charpoly_girth3Submatrix_eq_prod, Polynomial.eval_prod] at hr
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  obtain ⟨i₂, hi₂⟩ := hmem r₂ hr₂_root
  obtain ⟨i₁, hi₁⟩ := hmem r₁ hr₁_root
  obtain ⟨i₀, hi₀⟩ := hmem r₀ hr₀_root
  have hant : Antitone e := isHermitian_girth3Submatrix.eigenvalues₀_antitone
  have h01 : i₀.val < i₁.val := by
    by_contra hle
    have hle' : i₁ ≤ i₀ := not_lt.mp hle
    have := hant hle'
    linarith [hi₀, hi₁, hr₀_mem.1, hr₁_mem.2]
  have h12 : i₁.val < i₂.val := by
    by_contra hle
    have hle' : i₂ ≤ i₁ := not_lt.mp hle
    have := hant hle'
    linarith [hi₁, hi₂, hr₁_mem.1, hr₂_mem.2]
  have hi₂_eq : i₂ = ⟨2, by decide⟩ := by
    apply Fin.ext
    change i₂.val = 2
    omega
  have he2 : girth3LeastEigenvalue = e i₂ := congrArg e hi₂_eq.symm
  rw [he2, hi₂]
  exact hr₂_mem

/-- Tight closed-interval enclosure `τ' ∈ [-0.21, -0.20]` for the least eigenvalue of
`girth3Submatrix`. -/
theorem girth3LeastEigenvalue_mem_Icc :
    girth3LeastEigenvalue ∈ Set.Icc (-0.21 : ℝ) (-0.20 : ℝ) :=
  ⟨girth3LeastEigenvalue_mem_Ioo.1.le, girth3LeastEigenvalue_mem_Ioo.2.le⟩

/-- The least eigenvalue `τ'` of `girth3Submatrix` satisfies `-1 < τ' < 0`. -/
theorem neg_one_lt_girth3LeastEigenvalue_and_lt_zero :
    -1 < girth3LeastEigenvalue ∧ girth3LeastEigenvalue < 0 :=
  ⟨by linarith [girth3LeastEigenvalue_mem_Ioo.1], by linarith [girth3LeastEigenvalue_mem_Ioo.2]⟩

/-- The eigenvalue `-1` lies in the quantitative interval
`[-1 - √(1 + τ'), -1 + √(1 + τ')]`. -/
theorem neg_one_mem_girth3QuantInterval :
    (-1 : ℝ) ∈ Set.Icc (-1 - Real.sqrt (1 + girth3LeastEigenvalue))
      (-1 + Real.sqrt (1 + girth3LeastEigenvalue)) := by
  have hnonneg : 0 ≤ Real.sqrt (1 + girth3LeastEigenvalue) := Real.sqrt_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- The quantitative closed interval `[-1 - √(1 + τ'), -1 + √(1 + τ')]` is contained in `(-2, 0)`.
-/
theorem girth3QuantInterval_subset_Ioo :
    Set.Icc (-1 - Real.sqrt (1 + girth3LeastEigenvalue))
        (-1 + Real.sqrt (1 + girth3LeastEigenvalue)) ⊆ Set.Ioo (-2 : ℝ) 0 := by
  intro x hx
  have hlt1 : Real.sqrt (1 + girth3LeastEigenvalue) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [neg_one_lt_girth3LeastEigenvalue_and_lt_zero.2]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SubmatrixSpectrum

/-! ### 3. The 3-Prism Characterization and Quantitative Girth-Three Lemma -/

section GirthThreeCharacterization

private lemma isRegularOfDegree_threePrism_local :
    (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 3 := by
  intro x
  rw [SimpleGraph.degree_boxProd, SimpleGraph.complete_graph_degree,
    SimpleGraph.complete_graph_degree]
  simp

private lemma adj_of_ne_zmod_three {V : Type*} {G : SimpleGraph V}
    (u : ZMod 3 → V) (hu_adj : ∀ t : ZMod 3, G.Adj (u t) (u (t + 1)))
    {i j : ZMod 3} (hij : i ≠ j) : G.Adj (u i) (u j) := by
  have hcase : j = i + 1 ∨ i = j + 1 := by
    revert i j
    decide
  rcases hcase with rfl | rfl
  · exact hu_adj i
  · exact (hu_adj j).symm

private lemma exists_third_zmod_three (i j : ZMod 3) (hij : i ≠ j) :
    ∃ k : ZMod 3, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

private lemma neighborFinset_cycle_zmod_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 3 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 3, G.Adj (u t) (u (t + 1)))
    {a b c : ZMod 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset (u b) =
      {u a, u c, thirdNeighbor G hreg le_rfl u hu_inj hu_adj b} := by
  have hprev_or_next : (b - 1 = a ∧ b + 1 = c) ∨ (b - 1 = c ∧ b + 1 = a) := by
    revert a b c
    decide
  ext w
  rw [SimpleGraph.mem_neighborFinset,
    adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor hreg le_rfl hu_inj hu_adj b w]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hprev_or_next with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; tauto

private lemma submatrix_girth3_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hgirth : (3 : ℕ∞) ≤ G.egirth) {u : ZMod 3 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 3, G.Adj (u t) (u (t + 1)))
    (hv_inj : Function.Injective (thirdNeighbor G hreg le_rfl u hu_inj hu_adj))
    {a b c : ZMod 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnadj : ¬ G.Adj (thirdNeighbor G hreg le_rfl u hu_inj hu_adj b)
      (thirdNeighbor G hreg le_rfl u hu_inj hu_adj c)) :
    ∃ ι : Fin 3 ↪ V, (mMatrix G).submatrix ι ι = girth3Submatrix := by
  let v := thirdNeighbor G hreg le_rfl u hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg le_rfl hgirth hu_inj hu_adj
  have hub_ne_uc : u b ≠ u c := fun h ↦ hbc (hu_inj h)
  have hub_ne_vc : u b ≠ v c := fun h ↦ hv_ext c ⟨b, h⟩
  have huc_ne_vc : u c ≠ v c := fun h ↦ hv_ext c ⟨c, h⟩
  let ιFun : Fin 3 → V := ![u b, u c, v c]
  let ι : Fin 3 ↪ V :=
    ⟨ιFun, fun x y hxy ↦ by
      fin_cases x <;> fin_cases y
      · rfl
      · exact absurd hxy hub_ne_uc
      · exact absurd hxy hub_ne_vc
      · exact absurd hxy hub_ne_uc.symm
      · rfl
      · exact absurd hxy huc_ne_vc
      · exact absurd hxy hub_ne_vc.symm
      · exact absurd hxy huc_ne_vc.symm
      · rfl⟩
  have hι : ∀ k : Fin 3, ι k = ιFun k := fun _ ↦ rfl
  refine ⟨ι, ?_⟩
  have hnb : G.neighborFinset (u b) = {u a, u c, v b} :=
    neighborFinset_cycle_zmod_three hreg hu_inj hu_adj hab hac hbc
  have hnc : G.neighborFinset (u c) = {u a, u b, v c} :=
    neighborFinset_cycle_zmod_three hreg hu_inj hu_adj hac hab hbc.symm
  have hu_not_v : ∀ i j : ZMod 3, i ≠ j → ¬ G.Adj (u j) (v i) := by
    intro i j hij hadj
    rw [cycle_adj_thirdNeighbor_iff_thirdNeighbor_eq hreg le_rfl hgirth hu_inj hu_adj] at hadj
    exact hij (hv_inj hadj).symm
  have h01 : mMatrix G (u b) (u c) = 3 := by
    have hadj : G.Adj (u b) (u c) := adj_of_ne_zmod_three u hu_adj hbc
    rw [mMatrix_apply_of_adj G hadj]
    have hinter : G.neighborFinset (u b) ∩ G.neighborFinset (u c) = {u a} := by
      rw [hnb, hnc]
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw1, hw2⟩
        rcases hw1 with rfl | rfl | rfl
        · rfl
        · rcases hw2 with h | h | h
          · exact absurd h (fun h' ↦ hac.symm (hu_inj h'))
          · exact absurd h (fun h' ↦ hbc.symm (hu_inj h'))
          · exact absurd h (fun h' ↦ hv_ext c ⟨c, h'⟩)
        · rcases hw2 with h | h | h
          · exact absurd h (fun h' ↦ hv_ext b ⟨a, h'.symm⟩)
          · exact absurd h (fun h' ↦ hv_ext b ⟨b, h'.symm⟩)
          · exact absurd h (fun h' ↦ hbc (hv_inj h'))
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]
    norm_num
  have h02 : mMatrix G (u b) (v c) = 1 := by
    have hnadj_bc : ¬ G.Adj (u b) (v c) := hu_not_v c b hbc.symm
    rw [mMatrix_apply_of_ne_of_not_adj G hub_ne_vc hnadj_bc]
    have hinter : G.neighborFinset (u b) ∩ G.neighborFinset (v c) = {u c} := by
      rw [hnb]
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hw, hvw⟩
        rcases hw with rfl | rfl | rfl
        · exact absurd hvw.symm (hu_not_v c a hac.symm)
        · rfl
        · exact absurd hvw.symm hnadj
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), (thirdNeighbor_adj hreg le_rfl hu_inj hu_adj c).symm⟩
    rw [hinter, Finset.card_singleton]
    norm_num
  have h12 : mMatrix G (u c) (v c) = 2 := by
    have hadj : G.Adj (u c) (v c) := thirdNeighbor_adj hreg le_rfl hu_inj hu_adj c
    rw [mMatrix_apply_of_adj G hadj]
    have hinter : G.neighborFinset (u c) ∩ G.neighborFinset (v c) = ∅ := by
      rw [hnc]
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
      intro hw hvw
      rcases hw with rfl | rfl | rfl
      · exact hu_not_v c a hac.symm hvw.symm
      · exact hu_not_v c b hbc.symm hvw.symm
      · exact G.loopless.irrefl (v c) hvw
    rw [hinter, Finset.card_empty]
    norm_num
  have hsymm : ∀ x y : V, mMatrix G y x = mMatrix G x y := (isHermitian_mMatrix G).apply
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, hι, ιFun, girth3Submatrix, hreg, h01, h02, h12, hsymm]

/-- Structural dichotomy for a connected finite cubic graph of girth `3`: either it contains two
triangles sharing an edge, it is isomorphic to the `3`-prism `K₃ □ K₂`, or `M(G)` contains
`girth3Submatrix` as a principal submatrix. -/
theorem girth_three_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (hgirth : G.girth = 3) :
    (∃ a b c d : V, c ≠ d ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a d ∧ G.Adj b d) ∨
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) ∨
      ∃ ι : Fin 3 ↪ V, (mMatrix G).submatrix ι ι = girth3Submatrix := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, heg, v₀, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have heg3 : (3 : ℕ∞) ≤ G.egirth := by
    rw [← heg, hgirth]; exact le_rfl
  have hlen3 : c.length = 3 := hlen.trans hgirth
  obtain ⟨_, u₀, hu₀_inj, hu₀_adj⟩ := exists_cycleMap_of_isCycle hc
  have htrans : ∀ (m g : ℕ) (h : m = g) [NeZero m] [NeZero g] (u : ZMod m → V),
      Function.Injective u → (∀ t : ZMod m, G.Adj (u t) (u (t + 1))) →
      ∃ u' : ZMod g → V, Function.Injective u' ∧ ∀ t : ZMod g, G.Adj (u' t) (u' (t + 1)) := by
    intro m g h hm hg u hinj hadj
    subst h
    exact ⟨u, hinj, hadj⟩
  have : NeZero c.length := ⟨by omega⟩
  obtain ⟨u, hu_inj, hu_adj⟩ := htrans c.length 3 hlen3 u₀ hu₀_inj hu₀_adj
  let v := thirdNeighbor G hreg le_rfl u hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg le_rfl heg3 hu_inj hu_adj
  by_cases hv_inj : Function.Injective v
  · right
    by_cases htri : G.Adj (v 0) (v 1) ∧ G.Adj (v 1) (v 2) ∧ G.Adj (v 2) (v 0)
    · left
      let f : Fin 3 × Fin 2 → V := fun p ↦ if p.2 = 0 then u p.1 else v p.1
      have hf_inj : Function.Injective f := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hfeq
        fin_cases j₁ <;> fin_cases j₂
        · change u i₁ = u i₂ at hfeq
          exact Prod.ext (hu_inj hfeq) rfl
        · change u i₁ = v i₂ at hfeq
          exact absurd ⟨i₁, hfeq⟩ (hv_ext i₂)
        · change v i₁ = u i₂ at hfeq
          exact absurd ⟨i₂, hfeq.symm⟩ (hv_ext i₁)
        · change v i₁ = v i₂ at hfeq
          exact Prod.ext (hv_inj hfeq) rfl
      have hf_hom : ∀ x y : Fin 3 × Fin 2,
          (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).Adj x y →
            G.Adj (f x) (f y) := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hxy
        rw [SimpleGraph.boxProd_adj] at hxy
        rcases hxy with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
        · fin_cases j₁
          · change G.Adj (u i₁) (u i₂)
            exact adj_of_ne_zmod_three u hu_adj hi
          · change G.Adj (v i₁) (v i₂)
            fin_cases i₁ <;> fin_cases i₂
            · exact absurd rfl hi
            · exact htri.1
            · exact htri.2.2.symm
            · exact htri.1.symm
            · exact absurd rfl hi
            · exact htri.2.1
            · exact htri.2.2
            · exact htri.2.1.symm
            · exact absurd rfl hi
        · fin_cases j₁ <;> fin_cases j₂
          · exact absurd rfl hj
          · change G.Adj (u i₁) (v i₁)
            exact thirdNeighbor_adj hreg le_rfl hu_inj hu_adj i₁
          · change G.Adj (v i₁) (u i₁)
            exact (thirdNeighbor_adj hreg le_rfl hu_inj hu_adj i₁).symm
          · exact absurd rfl hj
      obtain ⟨e⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
        (fun x ↦ by convert isRegularOfDegree_threePrism_local x) hreg hconn f hf_inj hf_hom
      exact ⟨e.symm⟩
    · right
      by_cases h01 : G.Adj (v 0) (v 1)
      · by_cases h12 : G.Adj (v 1) (v 2)
        · have h20 : ¬ G.Adj (v 2) (v 0) := fun h ↦ htri ⟨h01, h12, h⟩
          exact submatrix_girth3_of_not_adj hreg heg3 hu_inj hu_adj hv_inj
            (by decide : (1 : ZMod 3) ≠ 2) (by decide : (1 : ZMod 3) ≠ 0)
            (by decide : (2 : ZMod 3) ≠ 0) h20
        · exact submatrix_girth3_of_not_adj hreg heg3 hu_inj hu_adj hv_inj
            (by decide : (0 : ZMod 3) ≠ 1) (by decide : (0 : ZMod 3) ≠ 2)
            (by decide : (1 : ZMod 3) ≠ 2) h12
      · exact submatrix_girth3_of_not_adj hreg heg3 hu_inj hu_adj hv_inj
          (by decide : (2 : ZMod 3) ≠ 0) (by decide : (2 : ZMod 3) ≠ 1)
          (by decide : (0 : ZMod 3) ≠ 1) h01
  · left
    simp only [Function.Injective, not_forall, exists_prop] at hv_inj
    obtain ⟨i, j, hveq, hij⟩ := hv_inj
    obtain ⟨k, hki, hkj⟩ := exists_third_zmod_three i j hij
    refine ⟨u i, u j, u k, v i, fun h ↦ hv_ext i ⟨k, h⟩,
      adj_of_ne_zmod_three u hu_adj hij, adj_of_ne_zmod_three u hu_adj hki.symm,
      adj_of_ne_zmod_three u hu_adj hkj.symm,
      thirdNeighbor_adj hreg le_rfl hu_inj hu_adj i, ?_⟩
    rw [hveq]
    exact thirdNeighbor_adj hreg le_rfl hu_inj hu_adj j

private lemma eigenvalues₀_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Lemma `lem:quant` (`girth3.tex:121-130`): any connected finite cubic graph of girth `3` is
either isomorphic to the `3`-prism `K₃ □ K₂` or has an adjacency eigenvalue in the interval
`[-1 - √(1 + τ'), -1 + √(1 + τ')]`, where `τ' ≈ -0.201912` is the least root of
`x^3 - 9x^2 + 13x + 3`. -/
theorem nonempty_iso_threePrism_or_exists_adjEigenvalues_of_girth_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hgirth : G.girth = 3) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) ∨
      ∃ i : Fin (Fintype.card V),
        G.adjEigenvalues i ∈
          Set.Icc (-1 - Real.sqrt (1 + girth3LeastEigenvalue))
            (-1 + Real.sqrt (1 + girth3LeastEigenvalue)) := by
  rcases girth_three_structure G hreg hconn hgirth with
    ⟨a, b, c, d, hcd, hab, hac, hbc, had, hbd⟩ | hiso | ⟨ι, hsub⟩
  · right
    obtain ⟨⟨i, hi⟩, _⟩ :=
      exists_adjEigenvalues_eq_neg_one_of_two_triangles G hreg hcd hab hac hbc had hbd
    exact ⟨i, hi ▸ neg_one_mem_girth3QuantInterval⟩
  · exact Or.inl hiso
  · right
    have ⟨_, i, hi⟩ := exists_adjEigenvalues_in_Icc_of_submatrix G ι
    have heig : ((isHermitian_mMatrix G).submatrix ι).eigenvalues₀ ⟨2, by decide⟩ =
        girth3LeastEigenvalue := by
      have h := congrFun (eigenvalues₀_eq_of_eq ((isHermitian_mMatrix G).submatrix ι)
        isHermitian_girth3Submatrix hsub) ⟨2, by decide⟩
      simpa [girth3LeastEigenvalue_def] using h
    refine ⟨i, ?_⟩
    simpa [heig] using hi

/-- Direct determinant witness (`girth3.tex:55-65`): if `M(G)` has `girth3Submatrix` as a
principal submatrix, then `G` has an eigenvalue in `(-2, 0)`. -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_submatrix_eq_girth3Submatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ι : Fin 3 → V) (hsub : (mMatrix G).submatrix ι ι = girth3Submatrix) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth3Submatrix]
  norm_num

/-- Lemma `lem:g3-prism` (`girth3.tex:32-68`): the only connected finite cubic graph of girth `3`
with no eigenvalues in `(-2, 0)` is the `3`-prism `K₃ □ K₂`. -/
theorem nonempty_iso_threePrism_of_girth_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hgirth : G.girth = 3) (hno : NoEigenvaluesInOpenNegTwoZero G) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) := by
  rcases nonempty_iso_threePrism_or_exists_adjEigenvalues_of_girth_three G hreg hconn hgirth with
    hiso | ⟨i, hi⟩
  · exact hiso
  · exact absurd (girth3QuantInterval_subset_Ioo hi) (hno i)

end GirthThreeCharacterization

end Papers.arxiv_2506_05861
