module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2502_17704.FiniteComplexes
public import Papers.arxiv_2502_17704.FourIntervals
public import Papers.arxiv_2502_17704.ZigzagExtraction

/-!
# Concrete Paper Examples: `fig:prism`, `fig:lifted-cycle`, and Single-Vertex `K`

Concrete instantiations over `ℚ` of the main theorems from Tamal K. Dey, Tao Hou, and Dmitriy
Morozov, *Apex Representatives* (`arXiv:2502.17704v1`):

1. **`fig:prism` (`prismComplex`)**: Two-vertex, two-edge zigzag `Δ`-complex (`n = 18`) with
   `u : [1, 15]`, `v : [3, 17]`, `e₁ : [5, 9]`, `e₂ : [11, 13]`, realizing all four persistence
   quadrants (`ordinary_correct_chooseTime`, `relative_correct_chooseTime`,
   `extended_oo_correct_succ_chooseTime`, `extended_cc_correct_chooseTime`), three-map slice
   extraction, and odd/even zigzag compatibility.
2. **`fig:lifted-cycle` (`liftedCycleComplex`)**: Three-vertex, three-edge triangle (`n = 24`)
   with `u : [1, 21]`, `v : [3, 15]`, `w : [5, 23]`, `g : [7, 11]`, `h : [9, 13]`, `e : [17, 19]`,
   realizing the lifted closed-closed apex cycle `g + h - e` (`b = 11`, `d = 17`) both at the
   figure times `(11, 13, 17)` (yielding slices `v - u` on `[11, 13)` and `w - u` on `[13, 17)`)
   and via deterministic `chooseTime`.
3. **Single-vertex remark (`singleVertexComplex`, Section 6.4)**: Single vertex `v : [1, 3]` where
   `V[v̂] ∩ K = 0` (`zLazy = 0`) and lifting is bootstrapped solely by `wLazy = -v`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

/-! ### 1. Shared One-Dimensional Cone-Boundary and Ordered-List Helpers -/

section OneDimHelpers

private lemma vertSingle_horiz_zero {K : ZigzagDeltaComplex.{0}} (σ : K.Simplex 1) (t : ℤ)
    (τ : K.Simplex 0) (k : ℤ) (hmin : K.minTime τ ≤ k) (hmax : k + 1 ≤ K.maxTime τ) :
    vertSingle K ℚ σ t (PrismCell.horiz τ k hmin hmax) = 0 :=
  vertSingle_apply_horiz K ℚ σ t τ k hmin hmax

private lemma orderedSimplices_eq_singleton {K : ZigzagDeltaComplex.{0}}
    {z : K.Chain ℚ 1} {s f : ℤ} {t : K.Simplex 1 → ℤ} {a : K.Simplex 1}
    (hmem : ∀ τ : K.Simplex 1, τ ∈ orderedSimplices K ℚ z s f t ↔ τ = a) :
    orderedSimplices K ℚ z s f t = [a] := by
  have hnd := orderedSimplices_nodup K ℚ z s f t
  rcases hL : orderedSimplices K ℚ z s f t with _ | ⟨x, _ | ⟨y, L'⟩⟩
  · exfalso; have := (hmem a).2 rfl; rw [hL] at this; simp at this
  · have hx : x = a := (hmem x).1 (by rw [hL]; simp)
    subst hx; rfl
  · exfalso
    have hx : x = a := (hmem x).1 (by rw [hL]; simp)
    have hy : y = a := (hmem y).1 (by rw [hL]; simp)
    rw [hL, List.nodup_cons] at hnd
    exact hnd.1 (hx ▸ hy ▸ List.mem_cons_self ..)

private lemma orderedSimplices_eq_two_gt {K : ZigzagDeltaComplex.{0}}
    {z : K.Chain ℚ 1} {s f : ℤ} (hfs : f < s) {t : K.Simplex 1 → ℤ} {a b : K.Simplex 1}
    (ht : t b < t a)
    (hmem : ∀ τ : K.Simplex 1, τ ∈ orderedSimplices K ℚ z s f t ↔ τ = a ∨ τ = b) :
    orderedSimplices K ℚ z s f t = [a, b] := by
  have hnd := orderedSimplices_nodup K ℚ z s f t
  have hpw := pairwise_orderedSimplices_ge K ℚ z hfs t
  rcases hL : orderedSimplices K ℚ z s f t with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, L'⟩⟩⟩
  · exfalso; have := (hmem a).2 (Or.inl rfl); rw [hL] at this; simp at this
  · exfalso
    have ha := (hmem a).2 (Or.inl rfl)
    have hb := (hmem b).2 (Or.inr rfl)
    rw [hL, List.mem_singleton] at ha hb
    rw [ha, hb] at ht
    exact lt_irrefl _ ht
  · rw [hL, List.pairwise_cons] at hpw
    have hr := hpw.1 x₂ (List.mem_cons_self ..)
    have hx1 := (hmem x₁).1 (by rw [hL]; simp)
    have hx2 := (hmem x₂).1 (by rw [hL]; simp)
    rw [hL, List.nodup_cons] at hnd
    have hne : x₁ ≠ x₂ := fun h ↦ hnd.1 (h ▸ List.mem_cons_self ..)
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · omega
    · exact absurd rfl hne
  · exfalso
    have h1 := (hmem x₁).1 (by rw [hL]; simp)
    have h2 := (hmem x₂).1 (by rw [hL]; simp)
    have h3 := (hmem x₃).1 (by rw [hL]; simp)
    rw [hL] at hnd
    have h12 : x₁ ≠ x₂ := fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self ..)
    have h13 : x₁ ≠ x₃ := fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ by simp)
    have h23 : x₂ ≠ x₃ := fun h ↦
      (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (h ▸ List.mem_cons_self ..)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      first | exact h12 rfl | exact h13 rfl | exact h23 rfl

private lemma orderedSimplices_eq_three_gt {K : ZigzagDeltaComplex.{0}}
    {z : K.Chain ℚ 1} {s f : ℤ} (hfs : f < s) {t : K.Simplex 1 → ℤ} {a b c : K.Simplex 1}
    (hab : t b < t a) (hbc : t c < t b)
    (hmem : ∀ τ : K.Simplex 1,
      τ ∈ orderedSimplices K ℚ z s f t ↔ τ = a ∨ τ = b ∨ τ = c) :
    orderedSimplices K ℚ z s f t = [a, b, c] := by
  classical
  have hnd := orderedSimplices_nodup K ℚ z s f t
  have hpw := pairwise_orderedSimplices_ge K ℚ z hfs t
  have hsub : (orderedSimplices K ℚ z s f t).toFinset ⊆ ({a, b, c} : Finset (K.Simplex 1)) := by
    intro τ hτ
    rw [List.mem_toFinset] at hτ
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (hmem τ).1 hτ
  have hsup : ({a, b, c} : Finset (K.Simplex 1)) ⊆ (orderedSimplices K ℚ z s f t).toFinset := by
    intro τ hτ
    rw [List.mem_toFinset]
    exact (hmem τ).2 (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hτ)
  have hcard3 : ({a, b, c} : Finset (K.Simplex 1)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; rw [h] at hbc; exact lt_irrefl _ hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by rw [h] at hab; exact lt_irrefl _ hab,
        fun h ↦ by rw [h] at hab; exact lt_irrefl _ (hbc.trans hab)⟩
  have hlen : (orderedSimplices K ℚ z s f t).length = 3 := by
    rw [← List.toFinset_card_of_nodup hnd, Finset.Subset.antisymm hsub hsup, hcard3]
  rcases hL : orderedSimplices K ℚ z s f t with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, L'⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · have hL' : L' = [] := by
      rw [hL, List.length_cons, List.length_cons, List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hL'
    rw [hL] at hpw hnd
    have h12 : t x₂ ≤ t x₁ := (List.pairwise_cons.1 hpw).1 x₂ (by simp)
    have h13 : t x₃ ≤ t x₁ := (List.pairwise_cons.1 hpw).1 x₃ (by simp)
    have h23 : t x₃ ≤ t x₂ := (List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 x₃ (by simp)
    have hx₁ : x₁ = a := by
      rcases (hmem x₁).1 (by rw [hL]; simp) with h | h | h
      · exact h
      · exfalso
        have ha := (hmem a).2 (Or.inl rfl)
        rw [hL] at ha
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega
      · exfalso
        have ha := (hmem a).2 (Or.inl rfl)
        rw [hL] at ha
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega
    subst hx₁
    have hx₂ : x₂ = b := by
      have hne12 : x₁ ≠ x₂ := fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ by simp)
      rcases (hmem x₂).1 (by rw [hL]; simp) with h | h | h
      · exact absurd h.symm hne12
      · exact h
      · exfalso
        have hb := (hmem b).2 (Or.inr (Or.inl rfl))
        rw [hL] at hb
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> omega
    subst hx₂
    have hne13 : x₁ ≠ x₃ := fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ by simp)
    have hne23 : x₂ ≠ x₃ := fun h ↦
      (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (h ▸ by simp)
    rcases (hmem x₃).1 (by rw [hL]; simp) with h | h | h
    · exact absurd h.symm hne13
    · exact absurd h.symm hne23
    · subst h; rfl

end OneDimHelpers

/-! ### 2. `fig:prism`: Four Quadrants and Slice Extraction Over `ℚ` -/

section FigPrism

/-- Edge sources of `fig:prism`: both `e₁` (`0`) and `e₂` (`1`) start at vertex `u` (`0`). -/
@[expose] def prismSrc : Fin 2 → Fin 2 := ![0, 0]

/-- Edge targets of `fig:prism`: both `e₁` (`0`) and `e₂` (`1`) end at vertex `v` (`1`). -/
@[expose] def prismDst : Fin 2 → Fin 2 := ![1, 1]

/-- Vertex birth times of `fig:prism`: `u ↦ 1`, `v ↦ 3`. -/
@[expose] def prismMinV : Fin 2 → ℤ := ![1, 3]

/-- Vertex death times of `fig:prism`: `u ↦ 15`, `v ↦ 17`. -/
@[expose] def prismMaxV : Fin 2 → ℤ := ![15, 17]

/-- Edge birth times of `fig:prism`: `e₁ ↦ 5`, `e₂ ↦ 11`. -/
@[expose] def prismMinE : Fin 2 → ℤ := ![5, 11]

/-- Edge death times of `fig:prism`: `e₁ ↦ 9`, `e₂ ↦ 13`. -/
@[expose] def prismMaxE : Fin 2 → ℤ := ![9, 13]

/-- Zigzag `Δ`-complex of `fig:prism` (`n = 18`). -/
@[reducible, expose] def prismComplex : ZigzagDeltaComplex.{0} :=
  mkOneDimZigzag.{0} prismSrc prismDst 18 prismMinV prismMaxV prismMinE prismMaxE
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cone filtration ordering `[u, v, e₁, e₂, v̂, û, e₂^, e₁^]` for `fig:prism`. -/
@[expose] def prismOrder : ConeFiltrationOrder prismComplex 8 :=
  mkConeFiltrationOrder
    (fun i ↦ match i.1 with
      | 0 => ⟨0, .base (ULift.up 0)⟩
      | 1 => ⟨0, .base (ULift.up 1)⟩
      | 2 => ⟨1, .base (ULift.up 0)⟩
      | 3 => ⟨1, .base (ULift.up 1)⟩
      | 4 => ⟨1, .cone (ULift.up 1)⟩
      | 5 => ⟨1, .cone (ULift.up 0)⟩
      | 6 => ⟨2, .cone (ULift.up 1)⟩
      | _ => ⟨2, .cone (ULift.up 0)⟩)
    (fun
      | ⟨0, .base v⟩ => if v.down = 0 then 0 else 1
      | ⟨1, .base e⟩ => if e.down = 0 then 2 else 3
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => if v.down = 1 then 4 else 5
      | ⟨2, .cone e⟩ => if e.down = 1 then 6 else 7
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    (fun i ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
    (fun
      | ⟨0, .base v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨1, .base e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨2, .cone e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    ![false, false, false, false, true, true, true, true]
    ![1, 3, 5, 11, 0, 0, 0, 0] ![0, 0, 0, 0, 17, 15, 13, 9]
    (fun i ↦ by
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        first | exact ConeSimplex.isCone_base _ | exact ConeSimplex.isCone_cone _)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (by decide) (by decide) (by decide)

/-- Rational encoding of expected cone boundary matrix `D` for `fig:prism`. -/
@[expose] def prismDQ : Fin 8 → Fin 8 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [(0, (-1, 0)), (1, (1, 0))], [(0, (-1, 0)), (1, (1, 0))],
    [(1, (1, 0))], [(0, (1, 0))],
    [(3, (1, 0)), (4, (-1, 0)), (5, (1, 0))], [(2, (1, 0)), (4, (-1, 0)), (5, (1, 0))]]

/-- Rational encoding of expected reduced boundary matrix `R` for `fig:prism`. -/
@[expose] def prismRQ : Fin 8 → Fin 8 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [(0, (-1, 0)), (1, (1, 0))], [],
    [(0, (1, 0))], [],
    [(3, (1, 0)), (4, (-1, 0)), (5, (1, 0))], [(2, (1, 0)), (3, (-1, 0))]]

/-- Rational encoding of expected column-operations matrix `V` for `fig:prism`. -/
@[expose] def prismVQ : Fin 8 → Fin 8 → ℤ × ℕ :=
  sparseColMatQ ![
    [(0, (1, 0))], [(1, (1, 0))], [(2, (1, 0))], [(2, (-1, 0)), (3, (1, 0))],
    [(2, (-1, 0)), (4, (1, 0))], [(2, (1, 0)), (4, (-1, 0)), (5, (1, 0))],
    [(6, (1, 0))], [(6, (-1, 0)), (7, (1, 0))]]

/-- Expected reduced boundary matrix `R` for `fig:prism` over `ℚ`. -/
@[expose] def prismRExp : Matrix (Fin 8) (Fin 8) ℚ := qMatToField prismRQ

/-- Expected column-operations matrix `V` for `fig:prism` over `ℚ`. -/
@[expose] def prismVExp : Matrix (Fin 8) (Fin 8) ℚ := qMatToField prismVQ

/-- Verification of `(coneR, coneV) = (prismRExp, prismVExp)` for `fig:prism` over `ℚ`. -/
theorem prism_coneR_coneV_eq :
    coneR prismComplex ℚ prismOrder = prismRExp ∧
      coneV prismComplex ℚ prismOrder = prismVExp := by
  refine reduceMatrixPair_eq_of_coneMatQ_check prismOrder prismDQ prismRQ prismVQ
    (fun j ↦ ?_) (by decide) (by decide)
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 0) prismOrder prismDQ rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 1) prismOrder prismDQ rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 2) (iDst := 1) (iSrc := 0)
      prismOrder prismDQ rfl rfl rfl (boundary_oneDim_edge prismSrc prismDst 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 3) (iDst := 1) (iSrc := 0)
      prismOrder prismDQ rfl rfl rfl (boundary_oneDim_edge prismSrc prismDst 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 4) (iBase := 1)
      prismOrder prismDQ rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 5) (iBase := 0)
      prismOrder prismDQ rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 6) (iBase := 3) (iDst := 4) (iSrc := 5)
      prismOrder prismDQ rfl rfl rfl rfl (boundary_oneDim_edge prismSrc prismDst 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 7) (iBase := 2) (iDst := 4) (iSrc := 5)
      prismOrder prismDQ rfl rfl rfl rfl (boundary_oneDim_edge prismSrc prismDst 0) (by decide)

/-- `fig:prism` pair `(v, e₁)` realizes `ordinary_structure` and
`ordinary_correct_chooseTime` in `K̄(3, 5]`. -/
theorem prism_ordinary_witness :
    let z := coneBaseOut prismComplex ℚ 1
      (colToConeChain prismOrder ((coneV prismComplex ℚ prismOrder).col 2) 1)
    let pz := liftCycle prismComplex ℚ 0 z 5 3 (chooseTime prismComplex 3 5) 0
    prismComplex.IsBaseRelCycleOC ℚ 3 5 1 z ∧
      IsApexRepOC prismComplex ℚ 3 5 (by decide) 1 pz := by
  have hp : AlgebraicTopology.lowPivot? ((coneR prismComplex ℚ prismOrder).col 2) = some 1 :=
    lowPivot_col_eq_some_of_execQ prism_coneR_coneV_eq.1 (by decide)
  exact ⟨(ordinary_structure prismComplex ℚ prismOrder (coneR prismComplex ℚ prismOrder)
      (coneV prismComplex ℚ prismOrder)
      (coneBoundaryMatrix_mul_coneV_eq_coneR prismComplex ℚ prismOrder)
      (coneV_def prismComplex ℚ prismOrder ▸ AlgebraicTopology.isUpperTriangular_reduceMatrixV _)
      (fun k ↦ by rw [coneV_diag]; exact one_ne_zero) hp rfl rfl).1,
    ordinary_correct_chooseTime prismComplex ℚ prismOrder hp rfl rfl (by decide)⟩

/-- `fig:prism` pair `(û, e₂^)` realizes `relative_structure`, `relative_lazy_eq`, and
`relative_correct_chooseTime` in `K̄[13, 15)`. -/
theorem prism_relative_witness :
    let zLazy := coneBaseOut prismComplex ℚ 1
      (colToConeChain prismOrder ((coneR prismComplex ℚ prismOrder).col 6) 1)
    let pz := liftCycle prismComplex ℚ 0 zLazy 13 15 (chooseTime prismComplex 13 15) 0
    prismComplex.IsBaseRelCycleCO ℚ 13 15 1 zLazy ∧
      IsApexRepCO prismComplex ℚ 13 15 (by decide) 1 pz := by
  have hp : AlgebraicTopology.lowPivot? ((coneR prismComplex ℚ prismOrder).col 6) = some 5 :=
    lowPivot_col_eq_some_of_execQ prism_coneR_coneV_eq.1 (by decide)
  have hrel := (relative_structure prismComplex ℚ prismOrder (coneR prismComplex ℚ prismOrder)
      (coneV prismComplex ℚ prismOrder)
      (coneBoundaryMatrix_mul_coneV_eq_coneR prismComplex ℚ prismOrder)
      (coneV_def prismComplex ℚ prismOrder ▸ AlgebraicTopology.isUpperTriangular_reduceMatrixV _)
      (fun k ↦ by rw [coneV_diag]; exact one_ne_zero) hp rfl rfl).1
  have hlazy := (relative_lazy_eq prismComplex ℚ prismOrder hp rfl rfl).2
  rw [hlazy] at hrel
  exact ⟨hrel, relative_correct_chooseTime prismComplex ℚ prismOrder hp rfl rfl (by decide)⟩

/-- `fig:prism` pair `(e₂, e₁^)` realizes `extended_oo_structure`, `extended_oo_lazy_V_sup`,
and `extended_oo_correct_succ_chooseTime` in `K̄[9, 11]`, with extracted slices `z(9) = v - u`,
`z(10) = v - u`, and `z(11) = 0`, agreeing with `threeMapComposite_apply_eq_zigzagSliceRight_CC`
and `zigzagSlice_compatible_even_CC` at `i = 10`. -/
theorem prism_extended_oo_witness :
    let zLazy := coneBaseOut prismComplex ℚ 1
      (colToConeChain prismOrder ((coneR prismComplex ℚ prismOrder).col 7) 1)
    let pz := liftCycle prismComplex ℚ 0 zLazy 11 9 (chooseTime prismComplex 9 11) 0
    zLazy = Finsupp.single (ULift.up 0) 1 - Finsupp.single (ULift.up 1) 1 ∧
      IsApexRepCC prismComplex ℚ 9 11 1 pz ∧
      zigzagSliceRight prismComplex ℚ 0 pz 9 =
        Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight prismComplex ℚ 0 pz 10 =
        Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight prismComplex ℚ 0 pz 11 = 0 ∧
      ((zigzagExtractionMapCC prismComplex ℚ 9 9 11 0).hom
          (ChainSubcomplex.relHomologyClass bot_le
            (extended_oo_correct_succ_chooseTime prismComplex ℚ prismOrder
              (lowPivot_col_eq_some_of_execQ (j := 7) (i := 3) prism_coneR_coneV_eq.1
                (by decide))
              rfl rfl (by decide)).isRelCycle) =
        atTimeHomologyClass prismComplex ℚ 9
          (isRelCycle_zigzagSliceRight_CC prismComplex ℚ
            (extended_oo_correct_succ_chooseTime prismComplex ℚ prismOrder
              (lowPivot_col_eq_some_of_execQ (j := 7) (i := 3) prism_coneR_coneV_eq.1
                (by decide))
              rfl rfl (by decide)).isRelCycle)) ∧
      (atTimeHomologyClass prismComplex ℚ 10
          (isRelCycle_zigzagSliceRight_CC prismComplex ℚ
            (extended_oo_correct_succ_chooseTime prismComplex ℚ prismOrder
              (lowPivot_col_eq_some_of_execQ (j := 7) (i := 3) prism_coneR_coneV_eq.1
                (by decide))
              rfl rfl (by decide)).isRelCycle) =
        atTimeHomologyClass prismComplex ℚ 10
          (isRelCycle_zigzagSliceLeft_of_rel prismComplex ℚ
            (subdivideLinear_mem_splitPair_of_bot prismComplex ℚ 9)
            (extended_oo_correct_succ_chooseTime prismComplex ℚ prismOrder
              (lowPivot_col_eq_some_of_execQ (j := 7) (i := 3) prism_coneR_coneV_eq.1
                (by decide))
              rfl rfl (by decide)).isRelCycle)) := by
  have hp : AlgebraicTopology.lowPivot? ((coneR prismComplex ℚ prismOrder).col 7) = some 3 :=
    lowPivot_col_eq_some_of_execQ prism_coneR_coneV_eq.1 (by decide)
  have hapex := extended_oo_correct_succ_chooseTime prismComplex ℚ prismOrder hp rfl rfl (by decide)
  set zLazy := coneBaseOut prismComplex ℚ 1
    (colToConeChain prismOrder ((coneR prismComplex ℚ prismOrder).col 7) 1)
  have hz_eq : zLazy = Finsupp.single (ULift.up 0) (1 : ℚ) - Finsupp.single (ULift.up 1) 1 := by
    ext ⟨e⟩
    dsimp only [zLazy]
    rw [coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply, prism_coneR_coneV_eq.1]
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    have hi0 : prismOrder.equiv.symm ⟨1, .base (ULift.up 0)⟩ = 2 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : prismOrder.equiv.symm ⟨1, .base (ULift.up 1)⟩ = 3 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases e
    · have h0 : prismRExp 2 7 = (1 : ℚ) :=
        qMatToField_apply_eq_int (i := 2) (j := 7) prismRQ 1 (by decide)
      dsimp; rw [hi0, h0]; simp
    · have h1 : prismRExp 3 7 = (-1 : ℚ) :=
        qMatToField_apply_eq_int (i := 3) (j := 7) prismRQ (-1) (by decide)
      dsimp; rw [hi1, h1]; simp
  have ht_ord : orderedSimplices prismComplex ℚ zLazy 11 9 (chooseTime prismComplex 9 11) =
      [ULift.up 1, ULift.up 0] := by
    refine orderedSimplices_eq_two_gt (by decide) ?_ fun τ ↦ ?_
    · rw [chooseTime_def, chooseTime_def]; decide
    · rw [mem_orderedSimplices_iff, hz_eq]
      rcases τ with ⟨e⟩
      fin_cases e
      · simp only [Fin.isValue, Fin.zero_eta, Finsupp.mem_support_iff, Finsupp.coe_sub,
          Pi.sub_apply, Finsupp.single_eq_same, ne_eq, Int.reduceLE, inf_of_le_right,
          sup_of_le_left, or_true, iff_true]
        rw [Finsupp.single_eq_of_ne]
        · norm_num; rw [chooseTime_def]; decide
        · decide
      · simp only [Fin.isValue, Fin.mk_one, Finsupp.mem_support_iff, Finsupp.coe_sub,
          Pi.sub_apply, Finsupp.single_eq_same, ne_eq, Int.reduceLE, inf_of_le_right,
          sup_of_le_left, true_or, iff_true]
        rw [Finsupp.single_eq_of_ne]
        · norm_num; rw [chooseTime_def]; decide
        · decide
  have hslice_eval (k : ℤ) (hk : k = 9 ∨ k = 10 ∨ k = 11) :
      zigzagSliceRight prismComplex ℚ 0
        (liftCycle prismComplex ℚ 0 zLazy 11 9 (chooseTime prismComplex 9 11) 0) k =
        if k = 11 then 0 else Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1 := by
    rw [← liftCycleEasy_eq_liftCycle]
    ext ⟨v⟩
    rw [zigzagSliceRight_apply]
    have hl : liftCycleEasy prismComplex ℚ 0 zLazy 11 9 (chooseTime prismComplex 9 11) 0 =
        let st := [ULift.up (1 : Fin 2), ULift.up 0].foldl
          (liftStep prismComplex ℚ 0 zLazy (chooseTime prismComplex 9 11)) (0, 0, 11)
        st.1 + if st.2.2 = 9 then 0 else horizSegLift prismComplex ℚ st.2.2 9 0 st.2.1 := by
      rw [liftCycleEasy_def, liftCycleEasyState_def, ht_ord]
    have hct0 : chooseTime prismComplex 9 11 (p := 1) (ULift.up 0) = 9 := by
      rw [chooseTime_def]; rfl
    have hct1 : chooseTime prismComplex 9 11 (p := 1) (ULift.up 1) = 11 := by
      rw [chooseTime_def]; rfl
    have hbd0 : SemiSimplicialSet.boundary prismComplex.complex ℚ 0
        (Finsupp.single (ULift.up 0) 1) =
        Finsupp.single (ULift.up 1) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 :=
      boundary_oneDim_edge prismSrc prismDst 0
    have hbd1 : SemiSimplicialSet.boundary prismComplex.complex ℚ 0
        (Finsupp.single (ULift.up 1) 1) =
        Finsupp.single (ULift.up 1) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 :=
      boundary_oneDim_edge prismSrc prismDst 1
    have hz0 : zLazy (ULift.up 0) = 1 := by rw [hz_eq]; simp
    have hz1 : zLazy (ULift.up 1) = -1 := by rw [hz_eq]; simp
    split_ifs with hkv hk11
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hct1, hct0, hz1, hz0, hbd1, hbd0]
      simp only [ite_true, add_zero, zero_add, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
      rw [vertSingle_horiz_zero, vertSingle_horiz_zero]
      rcases hk11 with rfl
      fin_cases v <;> simp
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hct1, hct0, hz1, hz0, hbd1, hbd0]
      have hne11 : (11 : ℤ) ≠ 9 := by decide
      simp only [ite_false, ite_true, add_zero, zero_add, hne11, map_zero,
        Finsupp.add_apply, Finsupp.smul_apply, horizSegLift_apply_horiz, Finsupp.sub_apply,
        Finsupp.single_apply, smul_eq_mul]
      rw [vertSingle_horiz_zero, vertSingle_horiz_zero]
      rcases hk with rfl | rfl | rfl
      · fin_cases v <;> simp
      · fin_cases v <;> simp
      · contradiction
    · exfalso
      have hminV : prismComplex.minTime (p := 0) (ULift.up v) = prismMinV v := rfl
      have hmaxV : prismComplex.maxTime (p := 0) (ULift.up v) = prismMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl | rfl <;> fin_cases v <;> exact hkv ⟨by decide, by decide⟩
    · exfalso
      have hminV : prismComplex.minTime (p := 0) (ULift.up v) = prismMinV v := rfl
      have hmaxV : prismComplex.maxTime (p := 0) (ULift.up v) = prismMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl | rfl <;> fin_cases v <;> exact hkv ⟨by decide, by decide⟩
  refine ⟨hz_eq, hapex, ?_, ?_, ?_,
    threeMapComposite_apply_eq_zigzagSliceRight_CC prismComplex ℚ hapex.isRelCycle,
    zigzagSlice_compatible_even_CC prismComplex ℚ 5 hapex.isRelCycle⟩
  · simpa using hslice_eval 9 (Or.inl rfl)
  · simpa using hslice_eval 10 (Or.inr (Or.inl rfl))
  · simpa using hslice_eval 11 (Or.inr (Or.inr rfl))

/-- `fig:prism` pair `(u, v̂)` realizes `extended_cc_structure`, `extended_cc_lazy_structure`, and
`extended_cc_correct_chooseTime` in `K̄(1, 17)`, with extracted slices `z(4) = -u` and `z(5) = -v`
compatible at `i = 5` via `zigzagSlice_compatible_odd_OO`. -/
theorem prism_extended_cc_witness :
    let vCol := colToConeChain prismOrder ((coneV prismComplex ℚ prismOrder).col 4) 1
    let zLazy := coneBaseOut prismComplex ℚ 1 vCol
    let wLazy := - coneBaseOut prismComplex ℚ 0
      (colToConeChain prismOrder ((coneR prismComplex ℚ prismOrder).col 4) 0)
    let pz := liftCycle prismComplex ℚ 0 zLazy 1 17 (chooseTime prismComplex 1 17) wLazy
    zLazy = - Finsupp.single (ULift.up 0) 1 ∧
      wLazy = - Finsupp.single (ULift.up 0) 1 ∧
      IsApexRepOO prismComplex ℚ 1 17 1 pz ∧
      zigzagSliceRight prismComplex ℚ 0 pz 4 = - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight prismComplex ℚ 0 pz 5 = - Finsupp.single (ULift.up 1) 1 ∧
      ((atTimeHomologyMap prismComplex ℚ
          (prismComplex.atTime_even_le_succ 2 (by decide) (by decide)) 0).hom
          (atTimeHomologyClass prismComplex ℚ 4
            (isRelCycle_zigzagSliceRight_OO prismComplex ℚ (by decide) (by decide)
              (extended_cc_correct_chooseTime prismComplex ℚ prismOrder
                (lowPivot_col_eq_some_of_execQ (j := 4) (i := 0) prism_coneR_coneV_eq.1
                  (by decide))
                rfl rfl (by decide)).isRelCycle)) =
        (atTimeHomologyMap prismComplex ℚ
          (atTime_even_add_two_le_succ prismComplex 2 (by decide) (by decide)) 0).hom
          (atTimeHomologyClass prismComplex ℚ 6
            (isRelCycle_zigzagSliceRight_of_succ_eq prismComplex ℚ (by omega : (5 : ℤ) + 1 = 6)
              (subdivideLinear_mem_splitPair_of_sup prismComplex ℚ 5 (by decide) (by decide))
              (extended_cc_correct_chooseTime prismComplex ℚ prismOrder
                (lowPivot_col_eq_some_of_execQ (j := 4) (i := 0) prism_coneR_coneV_eq.1
                  (by decide))
                rfl rfl (by decide)).isRelCycle))) := by
  have hp : AlgebraicTopology.lowPivot? ((coneR prismComplex ℚ prismOrder).col 4) = some 0 :=
    lowPivot_col_eq_some_of_execQ prism_coneR_coneV_eq.1 (by decide)
  have hapex := extended_cc_correct_chooseTime prismComplex ℚ prismOrder hp rfl rfl (by decide)
  set zLazy := coneBaseOut prismComplex ℚ 1
    (colToConeChain prismOrder ((coneV prismComplex ℚ prismOrder).col 4) 1)
  set wLazy := - coneBaseOut prismComplex ℚ 0
    (colToConeChain prismOrder ((coneR prismComplex ℚ prismOrder).col 4) 0)
  have hz_eq : zLazy = - Finsupp.single (ULift.up 0) (1 : ℚ) := by
    ext ⟨e⟩
    dsimp only [zLazy]
    rw [coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply, prism_coneR_coneV_eq.2]
    simp only [Finsupp.neg_apply, Finsupp.single_apply]
    have hi0 : prismOrder.equiv.symm ⟨1, .base (ULift.up 0)⟩ = 2 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : prismOrder.equiv.symm ⟨1, .base (ULift.up 1)⟩ = 3 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases e
    · have h0 : prismVExp 2 4 = (-1 : ℚ) :=
        qMatToField_apply_eq_int (i := 2) (j := 4) prismVQ (-1) (by decide)
      dsimp; rw [hi0, h0]
    · have h1 : prismVExp 3 4 = (0 : ℚ) :=
        qMatToField_apply_eq_int (i := 3) (j := 4) prismVQ 0 (by decide)
      dsimp; rw [hi1, h1]
  have hw_eq : wLazy = - Finsupp.single (ULift.up 0) (1 : ℚ) := by
    ext ⟨v⟩
    dsimp only [wLazy]
    rw [Finsupp.neg_apply, coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply,
      prism_coneR_coneV_eq.1]
    simp only [Finsupp.neg_apply, Finsupp.single_apply]
    have hi0 : prismOrder.equiv.symm ⟨0, .base (ULift.up 0)⟩ = 0 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : prismOrder.equiv.symm ⟨0, .base (ULift.up 1)⟩ = 1 :=
      prismOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases v
    · have h0 : prismRExp 0 4 = (1 : ℚ) :=
        qMatToField_apply_eq_int (i := 0) (j := 4) prismRQ 1 (by decide)
      dsimp; rw [hi0, h0]
    · have h1 : prismRExp 1 4 = (0 : ℚ) :=
        qMatToField_apply_eq_int (i := 1) (j := 4) prismRQ 0 (by decide)
      dsimp; rw [hi1, h1]; simp
  have ht_ord : orderedSimplices prismComplex ℚ zLazy 1 17 (chooseTime prismComplex 1 17) =
      [ULift.up 0] := by
    refine orderedSimplices_eq_singleton fun τ ↦ ?_
    rw [mem_orderedSimplices_iff, hz_eq]
    rcases τ with ⟨e⟩
    fin_cases e <;> simp [chooseTime_def, prismMinE, prismMaxE]
  have hslice_eval (k : ℤ) (hk : k = 4 ∨ k = 5) :
      zigzagSliceRight prismComplex ℚ 0
        (liftCycle prismComplex ℚ 0 zLazy 1 17 (chooseTime prismComplex 1 17) wLazy) k =
        if k = 4 then - Finsupp.single (ULift.up 0) 1 else - Finsupp.single (ULift.up 1) 1 := by
    rw [← liftCycleEasy_eq_liftCycle]
    ext ⟨v⟩
    rw [zigzagSliceRight_apply]
    have hl : liftCycleEasy prismComplex ℚ 0 zLazy 1 17 (chooseTime prismComplex 1 17) wLazy =
        let st := [ULift.up (0 : Fin 2)].foldl
          (liftStep prismComplex ℚ 0 zLazy (chooseTime prismComplex 1 17)) (0, wLazy, 1)
        st.1 + if st.2.2 = 17 then 0 else horizSegLift prismComplex ℚ st.2.2 17 0 st.2.1 := by
      rw [liftCycleEasy_def, liftCycleEasyState_def, ht_ord]
    have hct0 : chooseTime prismComplex 1 17 (p := 1) (ULift.up 0) = 5 := by
      rw [chooseTime_def]; rfl
    have hbd0 : SemiSimplicialSet.boundary prismComplex.complex ℚ 0
        (Finsupp.single (ULift.up 0) 1) =
        Finsupp.single (ULift.up 1) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 :=
      boundary_oneDim_edge prismSrc prismDst 0
    have hz0 : zLazy (ULift.up 0) = -1 := by rw [hz_eq]; simp
    split_ifs with hkv hk4
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hct0, hz0, hbd0, hw_eq]
      have h15 : (1 : ℤ) ≠ 5 := by decide
      have h517 : (5 : ℤ) ≠ 17 := by decide
      simp only [h15, h517, ite_false, zero_add, Finsupp.add_apply, Finsupp.smul_apply,
        horizSegLift_apply_horiz, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.single_apply,
        smul_eq_mul]
      rw [vertSingle_horiz_zero]
      subst hk4; fin_cases v <;> simp
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hct0, hz0, hbd0, hw_eq]
      have h15 : (1 : ℤ) ≠ 5 := by decide
      have h517 : (5 : ℤ) ≠ 17 := by decide
      simp only [h15, h517, ite_false, zero_add, Finsupp.add_apply, Finsupp.smul_apply,
        horizSegLift_apply_horiz, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.single_apply,
        smul_eq_mul]
      rw [vertSingle_horiz_zero]
      rcases hk with rfl | rfl
      · contradiction
      · fin_cases v <;> simp
    · exfalso
      have hminV : prismComplex.minTime (p := 0) (ULift.up v) = prismMinV v := rfl
      have hmaxV : prismComplex.maxTime (p := 0) (ULift.up v) = prismMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl <;> fin_cases v <;> exact hkv ⟨by decide, by decide⟩
    · exfalso
      have hminV : prismComplex.minTime (p := 0) (ULift.up v) = prismMinV v := rfl
      have hmaxV : prismComplex.maxTime (p := 0) (ULift.up v) = prismMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl <;> fin_cases v <;> exact hkv ⟨by decide, by decide⟩
  refine ⟨hz_eq, hw_eq, hapex, ?_, ?_,
    zigzagSlice_compatible_odd_OO prismComplex ℚ 2 (by decide) (by decide) (by decide) (by decide)
      hapex.isRelCycle⟩
  · simpa using hslice_eval 4 (Or.inl rfl)
  · simpa using hslice_eval 5 (Or.inr rfl)

end FigPrism

/-! ### 3. `fig:lifted-cycle`: Lifting a Triangle Cycle Over `ℚ` -/

section FigLiftedCycle

/-- Edge sources of `fig:lifted-cycle`: `g: u → v`, `h: v → w`, `e: u → w`. -/
@[expose] def liftedCycleSrc : Fin 3 → Fin 3 := ![0, 1, 0]

/-- Edge targets of `fig:lifted-cycle`: `g: u → v`, `h: v → w`, `e: u → w`. -/
@[expose] def liftedCycleDst : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Vertex birth times of `fig:lifted-cycle`: `u ↦ 1`, `v ↦ 3`, `w ↦ 5`. -/
@[expose] def liftedCycleMinV : Fin 3 → ℤ := ![1, 3, 5]

/-- Vertex death times of `fig:lifted-cycle`: `u ↦ 21`, `v ↦ 15`, `w ↦ 23`. -/
@[expose] def liftedCycleMaxV : Fin 3 → ℤ := ![21, 15, 23]

/-- Edge birth times of `fig:lifted-cycle`: `g ↦ 7`, `h ↦ 9`, `e ↦ 17`. -/
@[expose] def liftedCycleMinE : Fin 3 → ℤ := ![7, 9, 17]

/-- Edge death times of `fig:lifted-cycle`: `g ↦ 11`, `h ↦ 13`, `e ↦ 19`. -/
@[expose] def liftedCycleMaxE : Fin 3 → ℤ := ![11, 13, 19]

/-- Zigzag `Δ`-complex of `fig:lifted-cycle` (`n = 24`). -/
@[reducible, expose] def liftedCycleComplex : ZigzagDeltaComplex.{0} :=
  mkOneDimZigzag.{0} liftedCycleSrc liftedCycleDst 24
    liftedCycleMinV liftedCycleMaxV liftedCycleMinE liftedCycleMaxE
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Cone filtration ordering `[u, v, w, g, h, e, ŵ, û, ê, v̂, ĥ, ĝ]` for
`fig:lifted-cycle`. -/
@[expose] def liftedCycleOrder : ConeFiltrationOrder liftedCycleComplex 12 :=
  mkConeFiltrationOrder
    (fun i ↦ match i.1 with
      | 0 => ⟨0, .base (ULift.up 0)⟩
      | 1 => ⟨0, .base (ULift.up 1)⟩
      | 2 => ⟨0, .base (ULift.up 2)⟩
      | 3 => ⟨1, .base (ULift.up 0)⟩
      | 4 => ⟨1, .base (ULift.up 1)⟩
      | 5 => ⟨1, .base (ULift.up 2)⟩
      | 6 => ⟨1, .cone (ULift.up 2)⟩
      | 7 => ⟨1, .cone (ULift.up 0)⟩
      | 8 => ⟨2, .cone (ULift.up 2)⟩
      | 9 => ⟨1, .cone (ULift.up 1)⟩
      | 10 => ⟨2, .cone (ULift.up 1)⟩
      | _ => ⟨2, .cone (ULift.up 0)⟩)
    (fun
      | ⟨0, .base v⟩ => match v.down with | 0 => 0 | 1 => 1 | 2 => 2
      | ⟨1, .base e⟩ => match e.down with | 0 => 3 | 1 => 4 | 2 => 5
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => match v.down with | 2 => 6 | 0 => 7 | 1 => 9
      | ⟨2, .cone e⟩ => match e.down with | 2 => 8 | 1 => 10 | 0 => 11
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    (fun i ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
    (fun
      | ⟨0, .base v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨1, .base e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => by rcases v with ⟨v⟩; fin_cases v <;> rfl
      | ⟨2, .cone e⟩ => by rcases e with ⟨e⟩; fin_cases e <;> rfl
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    ![false, false, false, false, false, false, true, true, true, true, true, true]
    ![1, 3, 5, 7, 9, 17, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 23, 21, 19, 15, 13, 11]
    (fun i ↦ by
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        first | exact ConeSimplex.isCone_base _ | exact ConeSimplex.isCone_cone _)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h <;> rfl)
    (by decide) (by decide) (by decide)

/-- Rational encoding of expected cone boundary matrix `D` for `fig:lifted-cycle`. -/
@[expose] def liftedCycleDQ : Fin 12 → Fin 12 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [],
    [(0, (-1, 0)), (1, (1, 0))], [(1, (-1, 0)), (2, (1, 0))], [(0, (-1, 0)), (2, (1, 0))],
    [(2, (1, 0))], [(0, (1, 0))], [(5, (1, 0)), (6, (-1, 0)), (7, (1, 0))],
    [(1, (1, 0))], [(4, (1, 0)), (6, (-1, 0)), (9, (1, 0))],
    [(3, (1, 0)), (7, (1, 0)), (9, (-1, 0))]]

/-- Rational encoding of expected reduced boundary matrix `R` for `fig:lifted-cycle`. -/
@[expose] def liftedCycleRQ : Fin 12 → Fin 12 → ℤ × ℕ :=
  sparseColMatQ ![
    [], [], [],
    [(0, (-1, 0)), (1, (1, 0))], [(1, (-1, 0)), (2, (1, 0))], [],
    [(0, (1, 0))], [], [(5, (1, 0)), (6, (-1, 0)), (7, (1, 0))],
    [], [(4, (1, 0)), (6, (-1, 0)), (9, (1, 0))], [(3, (1, 0)), (4, (1, 0)), (5, (-1, 0))]]

/-- Rational encoding of expected column-operations matrix `V` for `fig:lifted-cycle`. -/
@[expose] def liftedCycleVQ : Fin 12 → Fin 12 → ℤ × ℕ :=
  sparseColMatQ ![
    [(0, (1, 0))], [(1, (1, 0))], [(2, (1, 0))],
    [(3, (1, 0))], [(4, (1, 0))], [(3, (-1, 0)), (4, (-1, 0)), (5, (1, 0))],
    [(3, (-1, 0)), (4, (-1, 0)), (6, (1, 0))],
    [(3, (1, 0)), (4, (1, 0)), (6, (-1, 0)), (7, (1, 0))], [(8, (1, 0))],
    [(4, (1, 0)), (6, (-1, 0)), (9, (1, 0))], [(10, (1, 0))],
    [(8, (-1, 0)), (10, (1, 0)), (11, (1, 0))]]

/-- Expected reduced boundary matrix `R` for `fig:lifted-cycle` over `ℚ`. -/
@[expose] def liftedCycleRExp : Matrix (Fin 12) (Fin 12) ℚ := qMatToField liftedCycleRQ

/-- Expected column-operations matrix `V` for `fig:lifted-cycle` over `ℚ`. -/
@[expose] def liftedCycleVExp : Matrix (Fin 12) (Fin 12) ℚ := qMatToField liftedCycleVQ

/-- Verification of `(coneR, coneV) = (liftedCycleRExp, liftedCycleVExp)` for
`fig:lifted-cycle` over `ℚ`. -/
theorem liftedCycle_coneR_coneV_eq :
    coneR liftedCycleComplex ℚ liftedCycleOrder = liftedCycleRExp ∧
      coneV liftedCycleComplex ℚ liftedCycleOrder = liftedCycleVExp := by
  refine reduceMatrixPair_eq_of_coneMatQ_check liftedCycleOrder liftedCycleDQ
    liftedCycleRQ liftedCycleVQ (fun j ↦ ?_) (by decide) (by decide)
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 0) liftedCycleOrder liftedCycleDQ rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 1) liftedCycleOrder liftedCycleDQ rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_zero_q (j := 2) liftedCycleOrder liftedCycleDQ rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 3) (iDst := 1) (iSrc := 0)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 0) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 4) (iDst := 2) (iSrc := 1)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_base_edge_q (j := 5) (iDst := 2) (iSrc := 0)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 2) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 6) (iBase := 2)
      liftedCycleOrder liftedCycleDQ rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 7) (iBase := 0)
      liftedCycleOrder liftedCycleDQ rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 8) (iBase := 5) (iDst := 6) (iSrc := 7)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 2) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 9) (iBase := 1)
      liftedCycleOrder liftedCycleDQ rfl rfl (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 10) (iBase := 4) (iDst := 6) (iSrc := 9)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 1) (by decide)
  · exact coneBoundaryMatrix_twoDim_cone_edge_q (j := 11) (iBase := 3) (iDst := 9) (iSrc := 7)
      liftedCycleOrder liftedCycleDQ rfl rfl rfl rfl
      (boundary_oneDim_edge liftedCycleSrc liftedCycleDst 0) (by decide)

/-- Lifting times shown in `fig:lifted-cycle`: `g ↦ 11`, `h ↦ 13`, `e ↦ 17`. -/
@[expose] def liftedCycleFigT : liftedCycleComplex.Simplex 1 → ℤ :=
  fun e ↦ (![11, 13, 17] : Fin 3 → ℤ) e.down

/-- `fig:lifted-cycle` realizes `extended_oo_structure`, `extended_oo_lazy_V_sup`,
`extended_oo_correct_succ` (with the figure time choices `(11, 13, 17)` and slices `v - u` on
`[11, 13)` and `w - u` on `[13, 17)`), and `extended_oo_correct_succ_chooseTime`. -/
theorem liftedCycle_witness :
    let zLazy := coneBaseOut liftedCycleComplex ℚ 1
      (colToConeChain liftedCycleOrder ((coneR liftedCycleComplex ℚ liftedCycleOrder).col 11) 1)
    let pzFig := liftCycle liftedCycleComplex ℚ 0 zLazy 17 11 liftedCycleFigT 0
    let pzDet := liftCycle liftedCycleComplex ℚ 0 zLazy 17 11
      (chooseTime liftedCycleComplex 11 17) 0
    zLazy = Finsupp.single (ULift.up 0) 1 + Finsupp.single (ULift.up 1) 1 -
        Finsupp.single (ULift.up 2) 1 ∧
      IsApexRepCC liftedCycleComplex ℚ 11 17 1 pzFig ∧
      IsApexRepCC liftedCycleComplex ℚ 11 17 1 pzDet ∧
      zigzagSliceRight liftedCycleComplex ℚ 0 pzFig 11 =
        Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight liftedCycleComplex ℚ 0 pzFig 12 =
        Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight liftedCycleComplex ℚ 0 pzFig 13 =
        Finsupp.single (ULift.up 2) 1 - Finsupp.single (ULift.up 0) 1 ∧
      zigzagSliceRight liftedCycleComplex ℚ 0 pzFig 16 =
        Finsupp.single (ULift.up 2) 1 - Finsupp.single (ULift.up 0) 1 := by
  have hp :
      AlgebraicTopology.lowPivot? ((coneR liftedCycleComplex ℚ liftedCycleOrder).col 11) =
        some 5 :=
    lowPivot_col_eq_some_of_execQ liftedCycle_coneR_coneV_eq.1 (by decide)
  set zLazy := coneBaseOut liftedCycleComplex ℚ 1
    (colToConeChain liftedCycleOrder ((coneR liftedCycleComplex ℚ liftedCycleOrder).col 11) 1)
  have hz_eq : zLazy = Finsupp.single (ULift.up 0) (1 : ℚ) + Finsupp.single (ULift.up 1) 1 -
      Finsupp.single (ULift.up 2) 1 := by
    ext ⟨e⟩
    dsimp only [zLazy]
    rw [coneBaseOut_apply, colToConeChain_apply, Matrix.col_apply, liftedCycle_coneR_coneV_eq.1]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    have hi0 : liftedCycleOrder.equiv.symm ⟨1, .base (ULift.up 0)⟩ = 3 :=
      liftedCycleOrder.equiv.symm_apply_eq.mpr rfl
    have hi1 : liftedCycleOrder.equiv.symm ⟨1, .base (ULift.up 1)⟩ = 4 :=
      liftedCycleOrder.equiv.symm_apply_eq.mpr rfl
    have hi2 : liftedCycleOrder.equiv.symm ⟨1, .base (ULift.up 2)⟩ = 5 :=
      liftedCycleOrder.equiv.symm_apply_eq.mpr rfl
    fin_cases e
    · have h0 : liftedCycleRExp 3 11 = (1 : ℚ) :=
        qMatToField_apply_eq_int (i := 3) (j := 11) liftedCycleRQ 1 (by decide)
      dsimp; rw [hi0, h0]; simp
    · have h1 : liftedCycleRExp 4 11 = (1 : ℚ) :=
        qMatToField_apply_eq_int (i := 4) (j := 11) liftedCycleRQ 1 (by decide)
      dsimp; rw [hi1, h1]; simp
    · have h2 : liftedCycleRExp 5 11 = (-1 : ℚ) :=
        qMatToField_apply_eq_int (i := 5) (j := 11) liftedCycleRQ (-1) (by decide)
      dsimp; rw [hi2, h2]; simp
  have hapexFig : IsApexRepCC liftedCycleComplex ℚ 11 17 1
      (liftCycle liftedCycleComplex ℚ 0 zLazy 17 11 liftedCycleFigT 0) := by
    refine extended_oo_correct_succ liftedCycleComplex ℚ liftedCycleOrder hp rfl rfl (by decide)
      liftedCycleFigT ?_ ?_
    · dsimp only
      rintro ⟨e⟩ _ _
      fin_cases e <;> simp [ZigzagDeltaComplex.aliveAt_iff, liftedCycleFigT,
        liftedCycleMinE, liftedCycleMaxE]
    · dsimp only
      rintro ⟨e⟩ _ _ _
      fin_cases e <;> simp [liftedCycleFigT, liftedCycleMinE, liftedCycleMaxE]
  have hapexDet := extended_oo_correct_succ_chooseTime liftedCycleComplex ℚ liftedCycleOrder hp
    rfl rfl (by decide)
  have ht_ord : orderedSimplices liftedCycleComplex ℚ zLazy 17 11 liftedCycleFigT =
      [ULift.up 2, ULift.up 1, ULift.up 0] := by
    refine orderedSimplices_eq_three_gt (by decide) (by decide) (by decide) fun τ ↦ ?_
    rw [mem_orderedSimplices_iff, hz_eq]
    rcases τ with ⟨e⟩
    fin_cases e
    · simp only [Fin.isValue, Fin.zero_eta, Finsupp.mem_support_iff, Finsupp.coe_sub,
        Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, ne_eq, Int.reduceLE,
        inf_of_le_right, sup_of_le_left, or_true, iff_true]
      rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
      · norm_num; dsimp [liftedCycleFigT]; decide
      · decide
      · decide
    · simp only [Fin.isValue, Fin.mk_one, Finsupp.mem_support_iff, Finsupp.coe_sub,
        Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, ne_eq, Int.reduceLE,
        inf_of_le_right, sup_of_le_left, true_or, or_true, iff_true]
      rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
      · norm_num; dsimp [liftedCycleFigT]; decide
      · decide
      · decide
    · simp only [Fin.isValue, Fin.reduceFinMk, Finsupp.mem_support_iff, Finsupp.coe_sub,
        Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, ne_eq, Int.reduceLE,
        inf_of_le_right, sup_of_le_left, true_or, iff_true]
      rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
      · norm_num; dsimp [liftedCycleFigT]; decide
      · decide
      · decide
  have hslice_eval (k : ℤ) (hk : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 16) :
      zigzagSliceRight liftedCycleComplex ℚ 0
        (liftCycle liftedCycleComplex ℚ 0 zLazy 17 11 liftedCycleFigT 0) k =
        if k ≤ 12 then Finsupp.single (ULift.up 1) 1 - Finsupp.single (ULift.up 0) 1
        else Finsupp.single (ULift.up 2) 1 - Finsupp.single (ULift.up 0) 1 := by
    rw [← liftCycleEasy_eq_liftCycle]
    ext ⟨v⟩
    rw [zigzagSliceRight_apply]
    have hl : liftCycleEasy liftedCycleComplex ℚ 0 zLazy 17 11 liftedCycleFigT 0 =
        let st := [ULift.up (2 : Fin 3), ULift.up 1, ULift.up 0].foldl
          (liftStep liftedCycleComplex ℚ 0 zLazy liftedCycleFigT) (0, 0, 17)
        st.1 + if st.2.2 = 11 then 0 else horizSegLift liftedCycleComplex ℚ st.2.2 11 0 st.2.1 := by
      rw [liftCycleEasy_def, liftCycleEasyState_def, ht_ord]
    have hft0 : liftedCycleFigT (ULift.up 0) = 11 := rfl
    have hft1 : liftedCycleFigT (ULift.up 1) = 13 := rfl
    have hft2 : liftedCycleFigT (ULift.up 2) = 17 := rfl
    have hbd0 : SemiSimplicialSet.boundary liftedCycleComplex.complex ℚ 0
        (Finsupp.single (ULift.up 0) 1) =
        Finsupp.single (ULift.up 1) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 :=
      boundary_oneDim_edge liftedCycleSrc liftedCycleDst 0
    have hbd1 : SemiSimplicialSet.boundary liftedCycleComplex.complex ℚ 0
        (Finsupp.single (ULift.up 1) 1) =
        Finsupp.single (ULift.up 2) (1 : ℚ) - Finsupp.single (ULift.up 1) 1 :=
      boundary_oneDim_edge liftedCycleSrc liftedCycleDst 1
    have hbd2 : SemiSimplicialSet.boundary liftedCycleComplex.complex ℚ 0
        (Finsupp.single (ULift.up 2) 1) =
        Finsupp.single (ULift.up 2) (1 : ℚ) - Finsupp.single (ULift.up 0) 1 :=
      boundary_oneDim_edge liftedCycleSrc liftedCycleDst 2
    have hz0 : zLazy (ULift.up 0) = 1 := by rw [hz_eq]; simp
    have hz1 : zLazy (ULift.up 1) = 1 := by rw [hz_eq]; simp
    have hz2 : zLazy (ULift.up 2) = -1 := by rw [hz_eq]; simp
    split_ifs with hkv hk12
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hft2, hft1, hft0, hz2, hz1, hz0, hbd2, hbd1, hbd0]
      have h1713 : (17 : ℤ) ≠ 13 := by decide
      have h1311 : (13 : ℤ) ≠ 11 := by decide
      simp only [ite_true, h1713, h1311, ite_false, add_zero, zero_add, Finsupp.add_apply,
        Finsupp.smul_apply, horizSegLift_apply_horiz, Finsupp.sub_apply, Finsupp.single_apply,
        smul_eq_mul]
      rw [vertSingle_horiz_zero, vertSingle_horiz_zero, vertSingle_horiz_zero]
      rcases hk with rfl | rfl | rfl | rfl <;> first | omega | (fin_cases v <;> simp)
    · rw [hl]; simp only [List.foldl_cons, List.foldl_nil, liftStep_def]
      rw [hft2, hft1, hft0, hz2, hz1, hz0, hbd2, hbd1, hbd0]
      have h1713 : (17 : ℤ) ≠ 13 := by decide
      have h1311 : (13 : ℤ) ≠ 11 := by decide
      simp only [ite_true, h1713, h1311, ite_false, add_zero, zero_add, Finsupp.add_apply,
        Finsupp.smul_apply, horizSegLift_apply_horiz, Finsupp.sub_apply, Finsupp.single_apply,
        smul_eq_mul]
      rw [vertSingle_horiz_zero, vertSingle_horiz_zero, vertSingle_horiz_zero]
      rcases hk with rfl | rfl | rfl | rfl <;> first | omega | (fin_cases v <;> simp)
    · exfalso
      have hminV : liftedCycleComplex.minTime (p := 0) (ULift.up v) = liftedCycleMinV v := rfl
      have hmaxV : liftedCycleComplex.maxTime (p := 0) (ULift.up v) = liftedCycleMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl | rfl | rfl <;>
        first | omega | (fin_cases v <;> exact hkv ⟨by decide, by decide⟩)
    · have hminV : liftedCycleComplex.minTime (p := 0) (ULift.up v) = liftedCycleMinV v := rfl
      have hmaxV : liftedCycleComplex.maxTime (p := 0) (ULift.up v) = liftedCycleMaxV v := rfl
      rw [hminV, hmaxV] at hkv
      rcases hk with rfl | rfl | rfl | rfl
      · omega
      · omega
      · exfalso; fin_cases v <;> exact hkv ⟨by decide, by decide⟩
      · fin_cases v
        · exfalso; exact hkv ⟨by decide, by decide⟩
        · simp
        · exfalso; exact hkv ⟨by decide, by decide⟩
  refine ⟨hz_eq, hapexFig, hapexDet, ?_, ?_, ?_, ?_⟩
  · simpa using hslice_eval 11 (Or.inl rfl)
  · simpa using hslice_eval 12 (Or.inr (Or.inl rfl))
  · simpa using hslice_eval 13 (Or.inr (Or.inr (Or.inl rfl)))
  · simpa using hslice_eval 16 (Or.inr (Or.inr (Or.inr rfl)))

end FigLiftedCycle

/-! ### 4. Single-Vertex Remark (`sec:extended-cc`, `V[v̂] ∩ K = 0`) -/

section SingleVertexRemark

/-- Single-vertex zigzag `Δ`-complex `v : [1, 3]` (`n = 4`). -/
@[reducible, expose] def singleVertexComplex : ZigzagDeltaComplex.{0} :=
  mkOneDimZigzag.{0} Fin.elim0 Fin.elim0 4 ![1] ![3] Fin.elim0 Fin.elim0
    (by decide) (fun e ↦ Fin.elim0 e) (by decide) (fun e ↦ Fin.elim0 e) (fun e ↦ Fin.elim0 e)

/-- Vertex birth time in `singleVertexComplex`. -/
theorem singleVertexComplex_minTime (v : singleVertexComplex.Simplex 0) :
    singleVertexComplex.minTime v = 1 := by
  rcases v with ⟨v⟩; fin_cases v; rfl

/-- Vertex death time in `singleVertexComplex`. -/
theorem singleVertexComplex_maxTime (v : singleVertexComplex.Simplex 0) :
    singleVertexComplex.maxTime v = 3 := by
  rcases v with ⟨v⟩; fin_cases v; rfl

/-- Cone filtration ordering `[v, v̂]` for `singleVertexComplex`. -/
@[expose] def singleVertexOrder : ConeFiltrationOrder singleVertexComplex 2 :=
  mkConeFiltrationOrder
    (fun i ↦ match i.1 with
      | 0 => ⟨0, .base (ULift.up 0)⟩
      | _ => ⟨1, .cone (ULift.up 0)⟩)
    (fun
      | ⟨0, .base _⟩ => 0
      | ⟨1, .base e⟩ => Fin.elim0 e.down
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone _⟩ => 1
      | ⟨2, .cone e⟩ => Fin.elim0 e.down
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    (fun i ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)
    (fun
      | ⟨0, .base v⟩ => by rcases v with ⟨v⟩; fin_cases v; rfl
      | ⟨1, .base e⟩ => Fin.elim0 e.down
      | ⟨2, .base t⟩ => Fin.elim0 t.down
      | ⟨_ + 3, .base x⟩ => PEmpty.elim x
      | ⟨1, .cone v⟩ => by rcases v with ⟨v⟩; fin_cases v; rfl
      | ⟨2, .cone e⟩ => Fin.elim0 e.down
      | ⟨3, .cone t⟩ => Fin.elim0 t.down
      | ⟨_ + 4, .cone x⟩ => PEmpty.elim x)
    ![false, true] ![1, 0] ![0, 3]
    (fun i ↦ by
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        first | exact ConeSimplex.isCone_base _ | exact ConeSimplex.isCone_cone _)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h; rfl)
    (fun i _ _ h ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> cases h; rfl)
    (by decide) (by decide) (by decide)

/-- Verification of `V[v̂] ∩ K = 0` (`zLazy = 0`), `wLazy = -v`, and `IsApexRepOO` in `K̄(1, 3)` for
the single-vertex remark (`Section 6.4`). -/
theorem singleVertex_extended_cc_witness :
    let vCol :=
      colToConeChain singleVertexOrder ((coneV singleVertexComplex ℚ singleVertexOrder).col 1) 1
    let zLazy := coneBaseOut singleVertexComplex ℚ 1 vCol
    let wLazy := - coneBaseOut singleVertexComplex ℚ 0
      (colToConeChain singleVertexOrder ((coneR singleVertexComplex ℚ singleVertexOrder).col 1) 0)
    zLazy = 0 ∧
      wLazy = - Finsupp.single (ULift.up 0) 1 ∧
      IsApexRepOO singleVertexComplex ℚ 1 3 1
        (liftCycle singleVertexComplex ℚ 0 zLazy 1 3
          (chooseTime singleVertexComplex 1 3) wLazy) := by
  let D_q : Fin 2 → Fin 2 → ℤ × ℕ := sparseColMatQ ![[], [(0, (1, 0))]]
  let R_q : Fin 2 → Fin 2 → ℤ × ℕ := sparseColMatQ ![[], [(0, (1, 0))]]
  let V_q : Fin 2 → Fin 2 → ℤ × ℕ := sparseColMatQ ![[(0, (1, 0))], [(1, (1, 0))]]
  let R_exp : Matrix (Fin 2) (Fin 2) ℚ := qMatToField R_q
  let V_exp : Matrix (Fin 2) (Fin 2) ℚ := qMatToField V_q
  have hRV : coneR singleVertexComplex ℚ singleVertexOrder = R_exp ∧
      coneV singleVertexComplex ℚ singleVertexOrder = V_exp := by
    refine reduceMatrixPair_eq_of_coneMatQ_check singleVertexOrder D_q R_q V_q
      (fun j ↦ ?_) (by decide) (by decide)
    rcases j with ⟨j, hj⟩
    interval_cases j
    · exact coneBoundaryMatrix_twoDim_zero_q (j := 0) singleVertexOrder D_q rfl (by decide)
    · exact coneBoundaryMatrix_twoDim_cone_vert_q (j := 1) (iBase := 0)
        singleVertexOrder D_q rfl rfl (by decide)
  have hp :
      AlgebraicTopology.lowPivot? ((coneR singleVertexComplex ℚ singleVertexOrder).col 1) =
        some 0 :=
    lowPivot_col_eq_some_of_execQ hRV.1 (by decide)
  have hz0 : coneBaseOut singleVertexComplex ℚ 1
      (colToConeChain singleVertexOrder ((coneV singleVertexComplex ℚ singleVertexOrder).col 1) 1) =
      0 := by
    ext ⟨e⟩; exact Fin.elim0 e
  have hw0 : - coneBaseOut singleVertexComplex ℚ 0
      (colToConeChain singleVertexOrder ((coneR singleVertexComplex ℚ singleVertexOrder).col 1) 0) =
      - Finsupp.single (ULift.up 0) (1 : ℚ) := by
    refine Finsupp.ext fun ⟨v⟩ ↦ ?_
    have hv : v = 0 := Fin.eq_zero v
    subst hv
    rw [Finsupp.neg_apply, Finsupp.neg_apply, coneBaseOut_apply, colToConeChain_apply,
      Matrix.col_apply, hRV.1, Finsupp.single_eq_same]
    have hi0 : singleVertexOrder.equiv.symm ⟨0, .base (ULift.up 0)⟩ = 0 :=
      singleVertexOrder.equiv.symm_apply_eq.mpr rfl
    have h0 : R_exp 0 1 = (1 : ℚ) :=
      qMatToField_apply_eq_int (i := 0) (j := 1) R_q 1 (by decide)
    dsimp; rw [hi0, h0]
  exact ⟨hz0, hw0,
    extended_cc_correct_chooseTime singleVertexComplex ℚ singleVertexOrder hp rfl rfl (by decide)⟩

end SingleVertexRemark

end Papers.arxiv_2502_17704
