module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vibhu Dalal, "Formalising Propositional
   Information via Implication Hypergraphs", arXiv:2502.00186, https://arxiv.org/abs/2502.00186.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2502_00186.Defs
import Mathlib.Tactic

/-!
# Implication Hypergraphs and Propositional Information — Worked Examples and Counterexamples

Concrete finite implication hypergraph witnesses, worked matrix computations, orientation and
caption discrepancy witnesses, and converse counterexamples for Vibhu Dalal, *Formalising
Propositional Information via Implication Hypergraphs* (`arXiv:2502.00186`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00186.twoNodeImplication`: two-vertex minimal strict implication hypergraph
  with single hyperedge `({0}, {1})` and injective proposition assignment, contrasting
  head-normalized values `![ν, ν + ε]` with tail-normalized values `![ν + ε, ν]`.
- `Papers.arxiv_2502_00186.section3DisplayedMatrix`,
  `Papers.arxiv_2502_00186.figure1CaptionHypergraph`, and
  `Papers.arxiv_2502_00186.section3WorkedExample`: the displayed four-by-four matrix, the
  literal three-cycle caption hypergraph (whose head-normalized system is singular and admits no
  solution for `0 < ν` and `0 < ε`), and the acyclic four-vertex hypergraph whose tail-normalized
  adjacency matrix, sink-leaf indicator, and propositional information vector match the worked
  computation.
- `Papers.arxiv_2502_00186.remark3_1Matrix`, `Papers.arxiv_2502_00186.remark3_1Hypergraph`,
  and `Papers.arxiv_2502_00186.remark3_1TailHypergraph`: counterexample witnesses showing that
  the two-cycle necessary condition `0 ≤ ∑ j, A i j * A j i < 1` is not sufficient for
  well-definedness or configuredness under either normalization convention.
- `Papers.arxiv_2502_00186.remark3_2Matrix`, `Papers.arxiv_2502_00186.remark3_2Hypergraph`,
  and `Papers.arxiv_2502_00186.remark3_2TailHypergraph`: counterexample witnesses showing that
  vanishing of all positive-power diagonals `Matrix.diag (A ^ k) = 0` is not necessary for
  configuredness under either normalization convention.

## Source correspondence

- Motivating strict-implication principle (`main.tex`, lines 158–160, 357) vs formal matrix
  indexing: `twoNodeImplication`, `twoNodeImplication_propInfo`,
  `twoNodeImplication_propInfo_lt`, `twoNodeImplication_tailPropInfo`,
  `twoNodeImplication_tailPropInfo_lt`.
- Caption hypergraph (`\label{fig:impli_hyp}`, `main.tex`, line 118) and worked four-vertex
  calculation (`main.tex`, lines 178–186, 213–222): `section3DisplayedMatrix`,
  `figure1CaptionHypergraph`, `figure1CaptionHypergraph_adjMatrix_ne`,
  `figure1CaptionHypergraph_not_isUnit_adjMatrix_sub_one`,
  `figure1CaptionHypergraph_no_propInfoSolution`, `section3WorkedExample`,
  `section3WorkedExample_tailAdjMatrix`, `section3WorkedExample_sinkLeafVec`,
  `section3WorkedExample_tailPropInfo`, `section3WorkedExample_isTailConfigured`.
- Insufficiency of the two-cycle bound (`main.tex`, lines 259–295): `remark3_1Matrix`,
  `remark3_1Hypergraph`, `remark3_1Hypergraph_twoCycle_bounds`,
  `remark3_1Hypergraph_no_propInfoSolution`, `remark3_1TailHypergraph`,
  `remark3_1TailHypergraph_twoCycle_bounds`, `remark3_1TailHypergraph_not_isTailConfigured`.
- Non-necessity of zero power diagonals (`main.tex`, lines 329–349): `remark3_2Matrix`,
  `remark3_2Hypergraph`, `remark3_2Hypergraph_propInfo`, `remark3_2Hypergraph_isConfigured`,
  `remark3_2Hypergraph_diag_sq_ne_zero`, `remark3_2TailHypergraph`,
  `remark3_2TailHypergraph_tailPropInfo`, `remark3_2TailHypergraph_isTailConfigured`,
  `remark3_2TailHypergraph_diag_sq_ne_zero`.

## Formalization Notes

1. **Head vs tail normalization on a single strict implication**: On `twoNodeImplication`
   (`p_0 ⟹ p_1`, `p_1 ¬⟹ p_0`), the literal head-indexed equation assigns `I(p_0) = ν` and
   `I(p_1) = ν + ε > I(p_0)`, whereas the tail-normalized equation assigns `I(p_0) = ν + ε > ν =
   I(p_1)` in agreement with the motivating principles (`main.tex`, lines 158–160, 357).
2. **Worked four-vertex hypergraph caption vs displayed matrix**: In `arXiv:2502.00186`, the
   caption of `\label{fig:impli_hyp}` (`main.tex`, line 118) lists the third hyperedge as
   `({p_4}, {p_2})` rather than `({p_2}, {p_4})`. Under the literal caption hypergraph
   `figure1CaptionHypergraph`, `A - I` is singular and the propositional information system has no
   solution for `ν, ε > 0`. Replacing `({p_4}, {p_2})` with `({p_2}, {p_4})` in
   `section3WorkedExample` under tail normalization reproduces the displayed matrix, leaf vector
   `(0, 0, 0, 1)`, and closed-form values (`main.tex`, lines 180–185, 213–221).
3. **Realizability with distinct propositions in cyclic remarks**: Any implication hypergraph whose
   head-normalized adjacency matrix equals `remark3_1Matrix` or `remark3_2Matrix` forces two
   vertices to represent logically equivalent predicates, whereas the tail-normalized realizations
   `remark3_1TailHypergraph` and `remark3_2TailHypergraph` realize the same matrices with injective
   proposition assignments.
-/

public section

namespace Papers.arxiv_2502_00186

/-! ### Internal finite-hypergraph verification helpers -/

private lemma isMinimalStrict_ofFinset {V : Type*}
    {edges : Finset (Finset V × Finset V)} {S : Finset (V × V)}
    {hne : ∀ e ∈ edges, e.1.Nonempty ∧ e.2.Nonempty}
    (hS_mem : ∀ p ∈ S, ({p.1}, {p.2}) ∈ edges)
    (hS_only : ∀ e ∈ edges, e.1.card = 1 → e.2.card = 1 → ∃ p ∈ S, e = ({p.1}, {p.2}))
    (hirrefl : ∀ p ∈ S, p.1 ≠ p.2)
    (hstrict : ∀ p ∈ S, (p.2, p.1) ∉ S)
    (h2 : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.1 → (p.1, q.2) ∉ S)
    (h3 : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.2 = q.1 → q.2 ≠ r.1)
    (hsub : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 = e₂.2 → ¬ (e₁.1 ⊂ e₂.1)) :
    (DirectedHypergraph.ofFinset edges hne).IsMinimalStrict := by
  have hiff : ∀ v w : V, ({v}, {w}) ∈ edges ↔ (v, w) ∈ S := by
    intro v w; refine ⟨fun hvw ↦ ?_, fun hvw ↦ hS_mem (v, w) hvw⟩
    rcases hS_only ({v}, {w}) hvw (Finset.card_singleton v) (Finset.card_singleton w) with
      ⟨⟨a, b⟩, hab, hEq⟩
    rcases Prod.mk.inj hEq with ⟨ha, hb⟩
    rcases Finset.singleton_injective ha with rfl
    rcases Finset.singleton_injective hb with rfl
    exact hab
  rw [DirectedHypergraph.isMinimalStrict_iff]
  refine ⟨DirectedHypergraph.IsMinimal.of_no_three_step ?_ ?_ ?_ ?_, ?_⟩
  · intro v hv; rw [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, hiff] at hv
    exact hirrefl (v, v) hv rfl
  · intro v w u hvw hwu hvu
    rw [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, hiff] at hvw hwu hvu
    exact h2 (v, w) hvw (w, u) hwu rfl hvu
  · intro v w x y hvw hwx hxy
    rw [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, hiff] at hvw hwx hxy
    exact h3 (v, w) hvw (w, x) hwx (x, y) hxy rfl rfl
  · rw [DirectedHypergraph.ofFinset_def]
    rintro _ _ _ ⟨e₁, he₁, hEq₁⟩ hssub ⟨e₂, he₂, hEq₂⟩
    rcases Prod.mk.inj hEq₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hEq₂ with ⟨rfl, hhead⟩
    exact hsub e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂)
      (Finset.coe_inj.mp hhead.symm) (Finset.coe_ssubset.mp hssub)
  · rw [DirectedHypergraph.isStrict_ofFinset_iff]
    exact fun v w hvw hwv ↦ hstrict (v, w) ((hiff v w).mp hvw) ((hiff w v).mp hwv)

private lemma not_isUnit_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M.mulVec v = 0) : ¬ IsUnit M := by
  rintro ⟨u, rfl⟩
  let uInv : Matrix n n ℝ := ↑u⁻¹
  exact hv <| calc
    v = (1 : Matrix n n ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (uInv * (u : Matrix n n ℝ)).mulVec v := by rw [Units.inv_mul]
    _ = uInv.mulVec ((u : Matrix n n ℝ).mulVec v) := (Matrix.mulVec_mulVec v uInv _).symm
    _ = uInv.mulVec 0 := by rw [hMv]
    _ = 0 := Matrix.mulVec_zero uInv

private lemma prop_imp_of_adjMatrix_row_subset {Ω V : Type*} [Fintype V]
    (H : ImplicationHypergraph Ω V) {i j : V} (hpos : 0 < H.adjMatrix i j)
    {S : Set V} (hS : ∀ k : V, 0 < H.adjMatrix i k → k ∈ S)
    {ω : Ω} (hω : ∀ k ∈ S, H.prop k ω) : H.prop i ω := by
  rcases H.adjMatrix_pos_iff.mp hpos with ⟨e, he, hi, _⟩
  exact H.valid he ω (fun k hk ↦ hω k (hS k (H.adjMatrix_pos_iff.mpr ⟨e, he, hi, hk⟩))) i hi

private lemma isWellDefined_of_iff {Ω V : Type*} [Fintype V] {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} {v : V → ℝ} (h : ∀ I, H.IsPropInfoSolution ν ε I ↔ I = v) :
    H.IsWellDefined ν ε :=
  H.isWellDefined_iff.mpr ⟨v, (h v).mpr rfl, fun I hI ↦ (h I).mp hI⟩

private lemma isTailWellDefined_of_iff {Ω V : Type*} [Fintype V]
    {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {v : V → ℝ}
    (h : ∀ I, H.IsTailPropInfoSolution ν ε I ↔ I = v) : H.IsTailWellDefined ν ε :=
  H.isTailWellDefined_iff.mpr ⟨v, (h v).mpr rfl, fun I hI ↦ (h I).mp hI⟩

/-! ### Two-vertex strict implication and orientation comparison -/

private lemma twoNodeImplication_hne :
    ∀ e ∈ ({({0}, {1})} : Finset (Finset (Fin 2) × Finset (Fin 2))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Two-vertex implication hypergraph with single directed hyperedge `({0}, {1})` over `Fin 3`,
where vertex `0` holds at `{0}` and vertex `1` holds at `{0, 1}`. -/
def twoNodeImplication : ImplicationHypergraph (Fin 3) (Fin 2) where
  toDirectedHypergraph := DirectedHypergraph.ofFinset {({0}, {1})} twoNodeImplication_hne
  prop i ω := ω.val ≤ i.val
  valid := by
    intro _ he ω hT q hq; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    rcases Finset.mem_singleton.mp (Finset.mem_coe.mp he) with rfl
    have h0 : ω.val ≤ 0 := hT 0 (by simp)
    rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem twoNodeImplication_edges :
    twoNodeImplication.edges = {(({0} : Set (Fin 2)), ({1} : Set (Fin 2)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset {({0}, {1})} twoNodeImplication_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem twoNodeImplication_prop_iff (i : Fin 2) (ω : Fin 3) :
    twoNodeImplication.prop i ω ↔ ω.val ≤ i.val := Iff.rfl

/-- The two-vertex single-implication benchmark `twoNodeImplication` is minimal strict. -/
theorem twoNodeImplication_isMinimalStrict : twoNodeImplication.IsMinimalStrict := by
  rw [← twoNodeImplication.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(0, 1)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- The proposition assignment of `twoNodeImplication` is injective. -/
theorem twoNodeImplication_prop_injective : Function.Injective twoNodeImplication.prop := by
  intro i j hij; have h1 := congrFun hij 1; fin_cases i <;> fin_cases j <;> simp_all

/-- In `twoNodeImplication`, proposition `0` semantically entails proposition `1`, while
proposition `1` does not semantically entail proposition `0`. -/
theorem twoNodeImplication_semantic_strict :
    (∀ ω, twoNodeImplication.prop 0 ω → twoNodeImplication.prop 1 ω) ∧
      ¬ (∀ ω, twoNodeImplication.prop 1 ω → twoNodeImplication.prop 0 ω) := by
  refine ⟨fun ω h0 ↦ by simp only [twoNodeImplication_prop_iff] at h0 ⊢; omega, fun h ↦ ?_⟩
  have h10 := h 1 (by simp); simp at h10

/-- Head-normalized adjacency matrix of `twoNodeImplication`. -/
theorem twoNodeImplication_adjMatrix :
    twoNodeImplication.adjMatrix = Matrix.of ![![0, 0], ![1, 0]] := by
  ext i j; rw [← twoNodeImplication.adjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset {({0}, {1})} twoNodeImplication_hne).adjMatrix i j = _
  rw [DirectedHypergraph.adjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_singleton]

private lemma twoNodeImplication_mem_leafSet_iff (i : Fin 2) :
    i ∈ twoNodeImplication.leafSet ↔ i = 0 := by
  rw [← twoNodeImplication.leafSet_toDirectedHypergraph]
  change i ∈ (DirectedHypergraph.ofFinset _ twoNodeImplication_hne).leafSet ↔ i = 0
  rw [DirectedHypergraph.mem_leafSet_ofFinset_iff]; fin_cases i <;> simp

/-- Characterization of head-normalized propositional information solutions on
`twoNodeImplication`. -/
theorem twoNodeImplication_isPropInfoSolution_iff (ν ε : ℝ) (I : Fin 2 → ℝ) :
    twoNodeImplication.IsPropInfoSolution ν ε I ↔ I = ![ν, ν + ε] := by
  rw [twoNodeImplication.isPropInfoSolution_iff]
  simp only [twoNodeImplication_mem_leafSet_iff]
  constructor
  · rintro ⟨hnot, hmem⟩
    have hI0 : I 0 = ν := hmem 0 rfl
    have eq1 := hnot 1 (by decide)
    rw [twoNodeImplication_adjMatrix, Fin.sum_univ_two] at eq1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at eq1
    have hI1 : I 1 = ν + ε := by linarith
    ext i; fin_cases i <;> simp [hI0, hI1]
  · rintro rfl; refine ⟨fun i hi ↦ ?_, fun i hi ↦ by subst hi; simp⟩
    fin_cases i
    · exact (hi rfl).elim
    · rw [twoNodeImplication_adjMatrix, Fin.sum_univ_two]; simp

/-- Head-normalized propositional information on `twoNodeImplication` is well-defined. -/
theorem twoNodeImplication_isWellDefined (ν ε : ℝ) : twoNodeImplication.IsWellDefined ν ε :=
  isWellDefined_of_iff (twoNodeImplication_isPropInfoSolution_iff ν ε)

/-- Head-normalized propositional information vector of `twoNodeImplication`. -/
theorem twoNodeImplication_propInfo (ν ε : ℝ) :
    twoNodeImplication.propInfo ν ε = ![ν, ν + ε] :=
  (twoNodeImplication_isWellDefined ν ε).propInfo_eq_iff.mpr
    ((twoNodeImplication_isPropInfoSolution_iff ν ε _).mpr rfl)

/-- For `0 < ν` and `0 < ε`, `twoNodeImplication` is configured under head normalization. -/
theorem twoNodeImplication_isConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    twoNodeImplication.IsConfigured ν ε := by
  rw [twoNodeImplication.isConfigured_iff]
  refine ⟨twoNodeImplication_isWellDefined ν ε, fun i ↦ ?_⟩
  rw [twoNodeImplication_propInfo]; fin_cases i
  · exact hν
  · exact add_pos hν hε

/-- Under head normalization with `0 < ε`, the conclusion vertex `1` of `twoNodeImplication`
receives strictly larger propositional information than the premise vertex `0`. -/
theorem twoNodeImplication_propInfo_lt (ν : ℝ) {ε : ℝ} (hε : 0 < ε) :
    twoNodeImplication.propInfo ν ε 0 < twoNodeImplication.propInfo ν ε 1 := by
  rw [twoNodeImplication_propInfo]; simpa using hε

/-- Tail-normalized adjacency matrix of `twoNodeImplication`. -/
theorem twoNodeImplication_tailAdjMatrix :
    twoNodeImplication.tailAdjMatrix = Matrix.of ![![0, 1], ![0, 0]] := by
  ext i j; rw [← twoNodeImplication.tailAdjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset {({0}, {1})} twoNodeImplication_hne).tailAdjMatrix i j = _
  rw [DirectedHypergraph.tailAdjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_singleton]

private lemma twoNodeImplication_mem_sinkLeafSet_iff (i : Fin 2) :
    i ∈ twoNodeImplication.sinkLeafSet ↔ i = 1 := by
  rw [← twoNodeImplication.sinkLeafSet_toDirectedHypergraph]
  change i ∈ (DirectedHypergraph.ofFinset _ twoNodeImplication_hne).sinkLeafSet ↔ i = 1
  rw [DirectedHypergraph.mem_sinkLeafSet_ofFinset_iff]; fin_cases i <;> simp

/-- Characterization of tail-normalized propositional information solutions on
`twoNodeImplication`. -/
theorem twoNodeImplication_isTailPropInfoSolution_iff (ν ε : ℝ) (I : Fin 2 → ℝ) :
    twoNodeImplication.IsTailPropInfoSolution ν ε I ↔ I = ![ν + ε, ν] := by
  rw [twoNodeImplication.isTailPropInfoSolution_iff]
  simp only [twoNodeImplication_mem_sinkLeafSet_iff]
  constructor
  · rintro ⟨hnot, hmem⟩
    have hI1 : I 1 = ν := hmem 1 rfl
    have eq0 := hnot 0 (by decide)
    rw [twoNodeImplication_tailAdjMatrix, Fin.sum_univ_two] at eq0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at eq0
    have hI0 : I 0 = ν + ε := by linarith
    ext i; fin_cases i <;> simp [hI0, hI1]
  · rintro rfl; refine ⟨fun i hi ↦ ?_, fun i hi ↦ by subst hi; simp⟩
    fin_cases i
    · rw [twoNodeImplication_tailAdjMatrix, Fin.sum_univ_two]; simp
    · exact (hi rfl).elim

/-- Tail-normalized propositional information on `twoNodeImplication` is well-defined. -/
theorem twoNodeImplication_isTailWellDefined (ν ε : ℝ) :
    twoNodeImplication.IsTailWellDefined ν ε :=
  isTailWellDefined_of_iff (twoNodeImplication_isTailPropInfoSolution_iff ν ε)

/-- Tail-normalized propositional information vector of `twoNodeImplication`. -/
theorem twoNodeImplication_tailPropInfo (ν ε : ℝ) :
    twoNodeImplication.tailPropInfo ν ε = ![ν + ε, ν] :=
  (twoNodeImplication_isTailWellDefined ν ε).tailPropInfo_eq_iff.mpr
    ((twoNodeImplication_isTailPropInfoSolution_iff ν ε _).mpr rfl)

/-- For `0 < ν` and `0 < ε`, `twoNodeImplication` is configured under tail normalization. -/
theorem twoNodeImplication_isTailConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    twoNodeImplication.IsTailConfigured ν ε := by
  rw [twoNodeImplication.isTailConfigured_iff]
  refine ⟨twoNodeImplication_isTailWellDefined ν ε, fun i ↦ ?_⟩
  rw [twoNodeImplication_tailPropInfo]; fin_cases i
  · exact add_pos hν hε
  · exact hν

/-- Under tail normalization with `0 < ε`, the premise vertex `0` of `twoNodeImplication` receives
strictly larger propositional information than the conclusion vertex `1`. -/
theorem twoNodeImplication_tailPropInfo_lt (ν : ℝ) {ε : ℝ} (hε : 0 < ε) :
    twoNodeImplication.tailPropInfo ν ε 1 < twoNodeImplication.tailPropInfo ν ε 0 := by
  rw [twoNodeImplication_tailPropInfo]; simpa using hε

/-! ### Four-vertex worked example and three-cycle caption discrepancy -/

/-- Strictly upper-triangular `4 × 4` real matrix with nonzero entries `A 0 2 = 1 / 2`,
`A 1 2 = 1 / 2`, `A 1 3 = 1`, and `A 2 3 = 1`. -/
noncomputable def section3DisplayedMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1 / 2, 0], ![0, 0, 1 / 2, 1], ![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem section3DisplayedMatrix_def :
    section3DisplayedMatrix =
      Matrix.of ![![0, 0, 1 / 2, 0], ![0, 0, 1 / 2, 1], ![0, 0, 0, 1], ![0, 0, 0, 0]] := by rfl

@[simp, grind =] theorem section3DisplayedMatrix_apply (i j : Fin 4) :
    section3DisplayedMatrix i j =
      ![![0, 0, 1 / 2, 0], ![0, 0, 1 / 2, 1], ![0, 0, 0, 1], ![0, 0, 0, 0]] i j := by rfl

private lemma figure1CaptionHypergraph_hne :
    ∀ e ∈ ({({0, 1}, {2}), ({2}, {3}), ({3}, {1})} :
        Finset (Finset (Fin 4) × Finset (Fin 4))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Four-vertex implication hypergraph with hyperedges `({0, 1}, {2})`, `({2}, {3})`, and
`({3}, {1})`, realized over `Fin 4` with truth sets `{0, 1}`, `{0, 2, 3}`, `{0}`, and `{0, 2}`. -/
def figure1CaptionHypergraph : ImplicationHypergraph (Fin 4) (Fin 4) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({0, 1}, {2}), ({2}, {3}), ({3}, {1})}
      figure1CaptionHypergraph_hne
  prop
    | ⟨0, _⟩, ω => ω = 0 ∨ ω = 1
    | ⟨1, _⟩, ω => ω = 0 ∨ ω = 2 ∨ ω = 3
    | ⟨2, _⟩, ω => ω = 0
    | ⟨3, _⟩, ω => ω = 0 ∨ ω = 2
  valid := by
    intro _ he ω hT q hq; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have h0 := hT 0 (by simp); have h1 := hT 1 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h2 := hT 2 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h3 := hT 3 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem figure1CaptionHypergraph_edges :
    figure1CaptionHypergraph.edges =
      {(({0, 1} : Set (Fin 4)), ({2} : Set (Fin 4))),
        (({2} : Set (Fin 4)), ({3} : Set (Fin 4))),
        (({3} : Set (Fin 4)), ({1} : Set (Fin 4)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ figure1CaptionHypergraph_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem figure1CaptionHypergraph_prop_iff (i ω : Fin 4) :
    figure1CaptionHypergraph.prop i ω ↔
      (i = 0 ∧ (ω = 0 ∨ ω = 1)) ∨ (i = 1 ∧ (ω = 0 ∨ ω = 2 ∨ ω = 3)) ∨
        (i = 2 ∧ ω = 0) ∨ (i = 3 ∧ (ω = 0 ∨ ω = 2)) := by
  fin_cases i <;> fin_cases ω <;> simp [figure1CaptionHypergraph]

/-- The cyclic four-vertex hypergraph `figure1CaptionHypergraph` is minimal strict. -/
theorem figure1CaptionHypergraph_isMinimalStrict : figure1CaptionHypergraph.IsMinimalStrict := by
  rw [← figure1CaptionHypergraph.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(2, 3), (3, 1)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- The proposition assignment of `figure1CaptionHypergraph` is injective. -/
theorem figure1CaptionHypergraph_prop_injective :
    Function.Injective figure1CaptionHypergraph.prop := by
  intro i j hij; have h1 := congrFun hij 1; have h2 := congrFun hij 2; have h3 := congrFun hij 3
  fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit head-normalized adjacency matrix of `figure1CaptionHypergraph`. -/
theorem figure1CaptionHypergraph_adjMatrix :
    figure1CaptionHypergraph.adjMatrix =
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]] := by
  ext i j; rw [← figure1CaptionHypergraph.adjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ figure1CaptionHypergraph_hne).adjMatrix i j = _
  rw [DirectedHypergraph.adjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

/-- The head-normalized adjacency matrix of `figure1CaptionHypergraph` differs from
`section3DisplayedMatrix`. -/
theorem figure1CaptionHypergraph_adjMatrix_ne :
    figure1CaptionHypergraph.adjMatrix ≠ section3DisplayedMatrix := by
  intro hEq; have h02 := congrFun (congrFun hEq 0) 2
  rw [figure1CaptionHypergraph_adjMatrix] at h02; norm_num at h02

/-- The tail-normalized adjacency matrix of `figure1CaptionHypergraph` also differs from
`section3DisplayedMatrix`. -/
theorem figure1CaptionHypergraph_tailAdjMatrix_ne :
    figure1CaptionHypergraph.tailAdjMatrix ≠ section3DisplayedMatrix := by
  intro hEq; have h13 := congrFun (congrFun hEq 1) 3
  rw [← figure1CaptionHypergraph.tailAdjMatrix_toDirectedHypergraph] at h13
  change (DirectedHypergraph.ofFinset _ figure1CaptionHypergraph_hne).tailAdjMatrix 1 3 = _ at h13
  rw [DirectedHypergraph.tailAdjMatrix_ofFinset_apply] at h13
  simp [Finset.filter_insert, Finset.filter_singleton] at h13

/-- For `figure1CaptionHypergraph`, the matrix `adjMatrix - 1` is singular because `![0, 1, 1, 1]`
lies in its right kernel. -/
theorem figure1CaptionHypergraph_not_isUnit_adjMatrix_sub_one :
    ¬ IsUnit (figure1CaptionHypergraph.adjMatrix - 1) := by
  refine not_isUnit_of_mulVec_eq_zero (v := ![0, 1, 1, 1]) ?_ ?_
  · intro h0; have h1 := congrFun h0 1; norm_num at h1
  · ext i; rw [figure1CaptionHypergraph_adjMatrix]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma figure1CaptionHypergraph_mem_leafSet_iff (i : Fin 4) :
    i ∈ figure1CaptionHypergraph.leafSet ↔ i = 0 := by
  rw [← figure1CaptionHypergraph.leafSet_toDirectedHypergraph]
  change i ∈ (DirectedHypergraph.ofFinset _ figure1CaptionHypergraph_hne).leafSet ↔ i = 0
  rw [DirectedHypergraph.mem_leafSet_ofFinset_iff]; fin_cases i <;> simp

/-- When `0 < ν` and `0 < ε`, the head-normalized propositional information system of
`figure1CaptionHypergraph` admits no solution. -/
theorem figure1CaptionHypergraph_no_propInfoSolution {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ¬ ∃ I, figure1CaptionHypergraph.IsPropInfoSolution ν ε I := by
  rintro ⟨I, hI⟩; rw [figure1CaptionHypergraph.isPropInfoSolution_iff] at hI
  simp only [figure1CaptionHypergraph_mem_leafSet_iff] at hI
  rcases hI with ⟨hnot, hmem⟩
  have eq0 : I 0 = ν := hmem 0 rfl
  have eq1 := hnot 1 (by decide)
  have eq2 := hnot 2 (by decide)
  have eq3 := hnot 3 (by decide)
  rw [figure1CaptionHypergraph_adjMatrix, Fin.sum_univ_four] at eq1 eq2 eq3
  norm_num [Matrix.of_apply] at eq1 eq2 eq3; linarith

/-- Head-normalized propositional information on `figure1CaptionHypergraph` is not well-defined for
`0 < ν` and `0 < ε`. -/
theorem figure1CaptionHypergraph_not_isWellDefined {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ¬ figure1CaptionHypergraph.IsWellDefined ν ε := fun hwd ↦
  figure1CaptionHypergraph_no_propInfoSolution hν hε ⟨_, hwd.isPropInfoSolution⟩

/-- For `0 < ν` and `0 < ε`, `figure1CaptionHypergraph` is not configured under head
normalization. -/
theorem figure1CaptionHypergraph_not_isConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ¬ figure1CaptionHypergraph.IsConfigured ν ε := fun hcfg ↦
  figure1CaptionHypergraph_not_isWellDefined hν hε hcfg.isWellDefined

private lemma section3WorkedExample_hne :
    ∀ e ∈ ({({0, 1}, {2}), ({2}, {3}), ({1}, {3})} :
        Finset (Finset (Fin 4) × Finset (Fin 4))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Acyclic four-vertex implication hypergraph with hyperedges `({0, 1}, {2})`, `({2}, {3})`, and
`({1}, {3})`, realized over `Fin 4` with truth sets `{0, 1}`, `{0, 2}`, `{0}`, and `{0, 2, 3}`. -/
def section3WorkedExample : ImplicationHypergraph (Fin 4) (Fin 4) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({0, 1}, {2}), ({2}, {3}), ({1}, {3})}
      section3WorkedExample_hne
  prop
    | ⟨0, _⟩, ω => ω = 0 ∨ ω = 1
    | ⟨1, _⟩, ω => ω = 0 ∨ ω = 2
    | ⟨2, _⟩, ω => ω = 0
    | ⟨3, _⟩, ω => ω = 0 ∨ ω = 2 ∨ ω = 3
  valid := by
    intro _ he ω hT q hq; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have h0 := hT 0 (by simp); have h1 := hT 1 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h2 := hT 2 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h1 := hT 1 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem section3WorkedExample_edges :
    section3WorkedExample.edges =
      {(({0, 1} : Set (Fin 4)), ({2} : Set (Fin 4))),
        (({2} : Set (Fin 4)), ({3} : Set (Fin 4))),
        (({1} : Set (Fin 4)), ({3} : Set (Fin 4)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ section3WorkedExample_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem section3WorkedExample_prop_iff (i ω : Fin 4) :
    section3WorkedExample.prop i ω ↔
      (i = 0 ∧ (ω = 0 ∨ ω = 1)) ∨ (i = 1 ∧ (ω = 0 ∨ ω = 2)) ∨
        (i = 2 ∧ ω = 0) ∨ (i = 3 ∧ (ω = 0 ∨ ω = 2 ∨ ω = 3)) := by
  fin_cases i <;> fin_cases ω <;> simp [section3WorkedExample]

/-- The acyclic four-vertex hypergraph `section3WorkedExample` is minimal strict. -/
theorem section3WorkedExample_isMinimalStrict : section3WorkedExample.IsMinimalStrict := by
  rw [← section3WorkedExample.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(2, 3), (1, 3)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- The proposition assignment of `section3WorkedExample` is injective. -/
theorem section3WorkedExample_prop_injective :
    Function.Injective section3WorkedExample.prop := by
  intro i j hij; have h1 := congrFun hij 1; have h2 := congrFun hij 2; have h3 := congrFun hij 3
  fin_cases i <;> fin_cases j <;> simp_all

/-- The tail-normalized adjacency matrix of `section3WorkedExample` equals
`section3DisplayedMatrix`. -/
theorem section3WorkedExample_tailAdjMatrix :
    section3WorkedExample.tailAdjMatrix = section3DisplayedMatrix := by
  ext i j; rw [← section3WorkedExample.tailAdjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ section3WorkedExample_hne).tailAdjMatrix i j = _
  rw [DirectedHypergraph.tailAdjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

/-- For `section3WorkedExample`, the matrix `tailAdjMatrix - 1` is invertible. -/
theorem section3WorkedExample_isUnit_tailAdjMatrix_sub_one :
    IsUnit (section3WorkedExample.tailAdjMatrix - 1) := by
  let inv : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![-1, 0, -1 / 2, -1 / 2], ![0, -1, -1 / 2, -3 / 2], ![0, 0, -1, -1], ![0, 0, 0, -1]]
  refine ⟨⟨section3WorkedExample.tailAdjMatrix - 1, inv, ?_, ?_⟩, rfl⟩
  · ext i j; rw [section3WorkedExample_tailAdjMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [inv] <;> norm_num
  · ext i j; rw [section3WorkedExample_tailAdjMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [inv] <;> norm_num

private lemma section3WorkedExample_mem_sinkLeafSet_iff (i : Fin 4) :
    i ∈ section3WorkedExample.sinkLeafSet ↔ i = 3 := by
  rw [← section3WorkedExample.sinkLeafSet_toDirectedHypergraph]
  change i ∈ (DirectedHypergraph.ofFinset _ section3WorkedExample_hne).sinkLeafSet ↔ i = 3
  rw [DirectedHypergraph.mem_sinkLeafSet_ofFinset_iff]; fin_cases i <;> simp

/-- The sink-leaf indicator vector of `section3WorkedExample` equals `![0, 0, 0, 1]`. -/
theorem section3WorkedExample_sinkLeafVec :
    section3WorkedExample.sinkLeafVec = ![0, 0, 0, 1] := by
  ext i; fin_cases i
  · exact section3WorkedExample.sinkLeafVec_of_notMem
      (mt (section3WorkedExample_mem_sinkLeafSet_iff 0).mp (by decide))
  · exact section3WorkedExample.sinkLeafVec_of_notMem
      (mt (section3WorkedExample_mem_sinkLeafSet_iff 1).mp (by decide))
  · exact section3WorkedExample.sinkLeafVec_of_notMem
      (mt (section3WorkedExample_mem_sinkLeafSet_iff 2).mp (by decide))
  · simpa using section3WorkedExample.sinkLeafVec_of_mem
      ((section3WorkedExample_mem_sinkLeafSet_iff 3).mpr rfl)

/-- Characterization of tail-normalized propositional information solutions on
`section3WorkedExample`. -/
theorem section3WorkedExample_isTailPropInfoSolution_iff (ν ε : ℝ) (I : Fin 4 → ℝ) :
    section3WorkedExample.IsTailPropInfoSolution ν ε I ↔
      I = ![(1 / 2 : ℝ) * ν + ε, (3 / 2 : ℝ) * ν + 2 * ε, ν + ε, ν] := by
  rw [section3WorkedExample.isTailPropInfoSolution_iff]
  simp only [section3WorkedExample_mem_sinkLeafSet_iff]
  constructor
  · rintro ⟨hnot, hmem⟩
    have eq3 : I 3 = ν := hmem 3 rfl
    have eq2 := hnot 2 (by decide); have eq1 := hnot 1 (by decide); have eq0 := hnot 0 (by decide)
    rw [section3WorkedExample_tailAdjMatrix, Fin.sum_univ_four] at eq0 eq1 eq2
    norm_num [section3DisplayedMatrix_apply] at eq0 eq1 eq2
    have hI2 : I 2 = ν + ε := by linarith
    have hI1 : I 1 = (3 / 2 : ℝ) * ν + 2 * ε := by linarith
    have hI0 : I 0 = (1 / 2 : ℝ) * ν + ε := by linarith
    ext i; fin_cases i <;> simp [hI0, hI1, hI2, eq3]
  · rintro rfl; refine ⟨fun i hi ↦ ?_, fun i hi ↦ by subst hi; simp⟩
    fin_cases i
    · rw [section3WorkedExample_tailAdjMatrix, Fin.sum_univ_four]; norm_num; ring
    · rw [section3WorkedExample_tailAdjMatrix, Fin.sum_univ_four]; norm_num; ring
    · rw [section3WorkedExample_tailAdjMatrix, Fin.sum_univ_four]; norm_num
    · exact (hi rfl).elim

/-- Tail-normalized propositional information on `section3WorkedExample` is well-defined. -/
theorem section3WorkedExample_isTailWellDefined (ν ε : ℝ) :
    section3WorkedExample.IsTailWellDefined ν ε :=
  isTailWellDefined_of_iff (section3WorkedExample_isTailPropInfoSolution_iff ν ε)

/-- Tail-normalized propositional information vector of `section3WorkedExample`. -/
theorem section3WorkedExample_tailPropInfo (ν ε : ℝ) :
    section3WorkedExample.tailPropInfo ν ε =
      ![(1 / 2 : ℝ) * ν + ε, (3 / 2 : ℝ) * ν + 2 * ε, ν + ε, ν] :=
  (section3WorkedExample_isTailWellDefined ν ε).tailPropInfo_eq_iff.mpr
    ((section3WorkedExample_isTailPropInfoSolution_iff ν ε _).mpr rfl)

/-- For `0 < ν` and `0 < ε`, `section3WorkedExample` is configured under tail normalization. -/
theorem section3WorkedExample_isTailConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    section3WorkedExample.IsTailConfigured ν ε := by
  rw [section3WorkedExample.isTailConfigured_iff]
  refine ⟨section3WorkedExample_isTailWellDefined ν ε, fun i ↦ ?_⟩
  rw [section3WorkedExample_tailPropInfo]; fin_cases i <;> simp <;> linarith

/-! ### Insufficiency of the two-cycle bound for well-definedness and configuredness -/

/-- Four-by-four real matrix satisfying `0 ≤ ∑ j, A i j * A j i < 1` at every vertex while having
eigenvalue `1`. -/
noncomputable def remark3_1Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1 / 2, 1 / 3, 0], ![1, 0, 1 / 3, 0], ![1, 0, 0, 0], ![0, 1 / 2, 1 / 3, 0]]

theorem remark3_1Matrix_def :
    remark3_1Matrix = Matrix.of
      ![![0, 1 / 2, 1 / 3, 0], ![1, 0, 1 / 3, 0], ![1, 0, 0, 0], ![0, 1 / 2, 1 / 3, 0]] := by rfl

@[simp, grind =] theorem remark3_1Matrix_apply (i j : Fin 4) :
    remark3_1Matrix i j =
      ![![0, 1 / 2, 1 / 3, 0], ![1, 0, 1 / 3, 0], ![1, 0, 0, 0], ![0, 1 / 2, 1 / 3, 0]] i j := by
  rfl

/-- Every vertex row-column inner product `∑ j, A i j * A j i` of `remark3_1Matrix` lies in
`[0, 1)`. -/
theorem remark3_1Matrix_twoCycle_bounds (i : Fin 4) :
    0 ≤ (∑ j, remark3_1Matrix i j * remark3_1Matrix j i) ∧
      (∑ j, remark3_1Matrix i j * remark3_1Matrix j i) < 1 := by
  rw [Fin.sum_univ_four]; fin_cases i <;> norm_num

private lemma remark3_1Hypergraph_hne :
    ∀ e ∈ ({({2}, {0, 1, 3}), ({1}, {0, 3}), ({0}, {1}), ({0}, {2})} :
        Finset (Finset (Fin 4) × Finset (Fin 4))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Minimal strict four-vertex implication hypergraph realizing `remark3_1Matrix` as its
head-normalized adjacency matrix. -/
def remark3_1Hypergraph : ImplicationHypergraph (Fin 4) (Fin 4) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({2}, {0, 1, 3}), ({1}, {0, 3}), ({0}, {1}), ({0}, {2})}
      remark3_1Hypergraph_hne
  prop i ω := if i = 3 then ω = 0 ∨ ω = 1 else ω = 0
  valid := by
    intro _ he ω hT q _; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have h2 : ω = 0 := by simpa using hT 2 (by simp)
      simp [h2]
    · have h1 : ω = 0 := by simpa using hT 1 (by simp)
      simp [h1]
    · have h0 : ω = 0 := by simpa using hT 0 (by simp)
      simp [h0]
    · have h0 : ω = 0 := by simpa using hT 0 (by simp)
      simp [h0]

theorem remark3_1Hypergraph_edges :
    remark3_1Hypergraph.edges =
      {(({2} : Set (Fin 4)), ({0, 1, 3} : Set (Fin 4))),
        (({1} : Set (Fin 4)), ({0, 3} : Set (Fin 4))),
        (({0} : Set (Fin 4)), ({1} : Set (Fin 4))),
        (({0} : Set (Fin 4)), ({2} : Set (Fin 4)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ remark3_1Hypergraph_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem remark3_1Hypergraph_prop_iff (i ω : Fin 4) :
    remark3_1Hypergraph.prop i ω ↔ (i = 3 ∧ (ω = 0 ∨ ω = 1)) ∨ (i ≠ 3 ∧ ω = 0) := by
  fin_cases i <;> fin_cases ω <;> simp [remark3_1Hypergraph]

/-- The four-vertex hypergraph `remark3_1Hypergraph` is minimal strict. -/
theorem remark3_1Hypergraph_isMinimalStrict : remark3_1Hypergraph.IsMinimalStrict := by
  rw [← remark3_1Hypergraph.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(0, 1), (0, 2)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- In `remark3_1Hypergraph`, vertices `0` and `3` carry distinct predicates. -/
theorem remark3_1Hypergraph_prop_ne : remark3_1Hypergraph.prop 0 ≠ remark3_1Hypergraph.prop 3 := by
  intro hEq; have h1 := congrFun hEq 1; simp at h1

/-- No implication hypergraph whose head-normalized adjacency matrix equals `remark3_1Matrix` can
have an injective proposition assignment, because the mutual entailments encoded by rows `0`, `1`,
and `2` force `prop 0 = prop 1` or `prop 0 = prop 2`. -/
theorem not_injective_prop_of_adjMatrix_eq_remark3_1Matrix {Ω : Type*}
    (H : ImplicationHypergraph Ω (Fin 4)) (hA : H.adjMatrix = remark3_1Matrix) :
    ¬ Function.Injective H.prop := by
  intro hinj
  have h02 : ∀ ω : Ω, H.prop 0 ω → H.prop 2 ω := fun ω h0 ↦
    prop_imp_of_adjMatrix_row_subset H (i := 2) (j := 0) (by rw [hA]; norm_num)
      (S := {0}) (fun k hk ↦ by rw [hA] at hk; fin_cases k <;> simp_all)
      (by rintro k rfl; exact h0)
  have h01 : ∀ ω : Ω, H.prop 0 ω → H.prop 1 ω := fun ω h0 ↦
    prop_imp_of_adjMatrix_row_subset H (i := 1) (j := 0) (by rw [hA]; norm_num)
      (S := {0, 2}) (fun k hk ↦ by rw [hA] at hk; fin_cases k <;> simp_all)
      (fun k hk ↦ by rcases hk with rfl | rfl; exacts [h0, h02 ω h0])
  have hex : ∃ e ∈ (Set.toFinite (H.headEdges 0)).toFinset, ¬ ((1 : Fin 4) ∈ e.1 ↔ 2 ∈ e.1) := by
    by_contra! hall
    have hsum : H.adjMatrix 0 1 = H.adjMatrix 0 2 := by
      rw [H.adjMatrix_apply, H.adjMatrix_apply]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      by_cases h1 : (1 : Fin 4) ∈ e.1
      · have h2 : (2 : Fin 4) ∈ e.1 := (hall e he).mp h1
        simp [h1, h2]
      · have h2 : (2 : Fin 4) ∉ e.1 := fun h2 ↦ h1 ((hall e he).mpr h2)
        simp [h1, h2]
    rw [hA] at hsum; norm_num at hsum
  rcases hex with ⟨e, he_fin, hiff⟩
  have he : e ∈ H.edges ∧ (0 : Fin 4) ∈ e.2 := by
    simpa only [Set.Finite.mem_toFinset, ImplicationHypergraph.mem_headEdges_iff] using he_fin
  have hsub : e.1 ⊆ ({1, 2} : Set (Fin 4)) := fun k hk ↦ by
    have hpos : 0 < H.adjMatrix 0 k := H.adjMatrix_pos_iff.mpr ⟨e, he.1, he.2, hk⟩
    rw [hA] at hpos; fin_cases k <;> simp_all
  by_cases h1 : (1 : Fin 4) ∈ e.1
  · have h2 : (2 : Fin 4) ∉ e.1 := fun h2 ↦ hiff ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    have h10 : ∀ ω : Ω, H.prop 1 ω → H.prop 0 ω := fun ω hω1 ↦
      H.valid he.1 ω (fun k hk ↦ by
        rcases hsub hk with rfl | rfl; exacts [hω1, (h2 hk).elim]) 0 he.2
    exact absurd (hinj (funext fun ω ↦ propext ⟨h01 ω, h10 ω⟩)) (by decide)
  · have h20 : ∀ ω : Ω, H.prop 2 ω → H.prop 0 ω := fun ω hω2 ↦
      H.valid he.1 ω (fun k hk ↦ by
        rcases hsub hk with rfl | rfl; exacts [(h1 hk).elim, hω2]) 0 he.2
    exact absurd (hinj (funext fun ω ↦ propext ⟨h02 ω, h20 ω⟩)) (by decide)

/-- The head-normalized adjacency matrix of `remark3_1Hypergraph` equals `remark3_1Matrix`. -/
theorem remark3_1Hypergraph_adjMatrix :
    remark3_1Hypergraph.adjMatrix = remark3_1Matrix := by
  ext i j; rw [← remark3_1Hypergraph.adjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ remark3_1Hypergraph_hne).adjMatrix i j = _
  rw [DirectedHypergraph.adjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

/-- Every vertex of `remark3_1Hypergraph` satisfies `0 ≤ ∑ j, A i j * A j i < 1`. -/
theorem remark3_1Hypergraph_twoCycle_bounds (i : Fin 4) :
    0 ≤ (∑ j, remark3_1Hypergraph.adjMatrix i j * remark3_1Hypergraph.adjMatrix j i) ∧
      (∑ j, remark3_1Hypergraph.adjMatrix i j * remark3_1Hypergraph.adjMatrix j i) < 1 := by
  rw [remark3_1Hypergraph_adjMatrix]; exact remark3_1Matrix_twoCycle_bounds i

private lemma remark3_1Hypergraph_notMem_leafSet (i : Fin 4) :
    i ∉ remark3_1Hypergraph.leafSet := by
  rw [← remark3_1Hypergraph.leafSet_toDirectedHypergraph]
  change i ∉ (DirectedHypergraph.ofFinset _ remark3_1Hypergraph_hne).leafSet
  rw [DirectedHypergraph.mem_leafSet_ofFinset_iff]; fin_cases i <;> simp

/-- For `0 < ε`, the head-normalized propositional information system of `remark3_1Hypergraph`
admits no solution. -/
theorem remark3_1Hypergraph_no_propInfoSolution {ν ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ I, remark3_1Hypergraph.IsPropInfoSolution ν ε I := by
  rintro ⟨I, hI⟩; rw [remark3_1Hypergraph.isPropInfoSolution_iff] at hI; rcases hI with ⟨hnot, -⟩
  have eq0 := hnot 0 (remark3_1Hypergraph_notMem_leafSet 0)
  have eq1 := hnot 1 (remark3_1Hypergraph_notMem_leafSet 1)
  have eq2 := hnot 2 (remark3_1Hypergraph_notMem_leafSet 2)
  rw [remark3_1Hypergraph_adjMatrix, Fin.sum_univ_four] at eq0 eq1 eq2
  norm_num [remark3_1Matrix_apply] at eq0 eq1 eq2; linarith

/-- For `0 < ε`, head-normalized propositional information on `remark3_1Hypergraph` is not
well-defined. -/
theorem remark3_1Hypergraph_not_isWellDefined {ν ε : ℝ} (hε : 0 < ε) :
    ¬ remark3_1Hypergraph.IsWellDefined ν ε := fun hwd ↦
  remark3_1Hypergraph_no_propInfoSolution hε ⟨_, hwd.isPropInfoSolution⟩

/-- For `0 < ε`, `remark3_1Hypergraph` is not configured under head normalization. -/
theorem remark3_1Hypergraph_not_isConfigured {ν ε : ℝ} (hε : 0 < ε) :
    ¬ remark3_1Hypergraph.IsConfigured ν ε := fun hcfg ↦
  remark3_1Hypergraph_not_isWellDefined hε hcfg.isWellDefined

private lemma remark3_1TailHypergraph_hne :
    ∀ e ∈ ({({0, 1, 3}, {2}), ({0, 3}, {1}), ({1}, {0}), ({2}, {0})} :
        Finset (Finset (Fin 4) × Finset (Fin 4))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Minimal strict four-vertex implication hypergraph with injective proposition assignment on
`Fin 5` realizing `remark3_1Matrix` as its tail-normalized adjacency matrix. -/
def remark3_1TailHypergraph : ImplicationHypergraph (Fin 5) (Fin 4) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({0, 1, 3}, {2}), ({0, 3}, {1}), ({1}, {0}), ({2}, {0})}
      remark3_1TailHypergraph_hne
  prop
    | ⟨0, _⟩, ω => ω = 0 ∨ ω = 1 ∨ ω = 2 ∨ ω = 3
    | ⟨1, _⟩, ω => ω = 0 ∨ ω = 1
    | ⟨2, _⟩, ω => ω = 0 ∨ ω = 2
    | ⟨3, _⟩, ω => ω = 0 ∨ ω = 4
  valid := by
    intro _ he ω hT q hq; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have h1 := hT 1 (by simp); have h3 := hT 3 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h0 := hT 0 (by simp); have h3 := hT 3 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h1 := hT 1 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h2 := hT 2 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem remark3_1TailHypergraph_edges :
    remark3_1TailHypergraph.edges =
      {(({0, 1, 3} : Set (Fin 4)), ({2} : Set (Fin 4))),
        (({0, 3} : Set (Fin 4)), ({1} : Set (Fin 4))),
        (({1} : Set (Fin 4)), ({0} : Set (Fin 4))),
        (({2} : Set (Fin 4)), ({0} : Set (Fin 4)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ remark3_1TailHypergraph_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem remark3_1TailHypergraph_prop_iff (i : Fin 4) (ω : Fin 5) :
    remark3_1TailHypergraph.prop i ω ↔
      (i = 0 ∧ (ω = 0 ∨ ω = 1 ∨ ω = 2 ∨ ω = 3)) ∨ (i = 1 ∧ (ω = 0 ∨ ω = 1)) ∨
        (i = 2 ∧ (ω = 0 ∨ ω = 2)) ∨ (i = 3 ∧ (ω = 0 ∨ ω = 4)) := by
  fin_cases i <;> fin_cases ω <;> simp [remark3_1TailHypergraph]

/-- The four-vertex hypergraph `remark3_1TailHypergraph` is minimal strict. -/
theorem remark3_1TailHypergraph_isMinimalStrict : remark3_1TailHypergraph.IsMinimalStrict := by
  rw [← remark3_1TailHypergraph.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(1, 0), (2, 0)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- The proposition assignment of `remark3_1TailHypergraph` is injective. -/
theorem remark3_1TailHypergraph_prop_injective :
    Function.Injective remark3_1TailHypergraph.prop := by
  intro i j hij; have h1 := congrFun hij 1; have h2 := congrFun hij 2; have h3 := congrFun hij 3
  fin_cases i <;> fin_cases j <;> simp_all

/-- The tail-normalized adjacency matrix of `remark3_1TailHypergraph` equals `remark3_1Matrix`. -/
theorem remark3_1TailHypergraph_tailAdjMatrix :
    remark3_1TailHypergraph.tailAdjMatrix = remark3_1Matrix := by
  ext i j; rw [← remark3_1TailHypergraph.tailAdjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ remark3_1TailHypergraph_hne).tailAdjMatrix i j = _
  rw [DirectedHypergraph.tailAdjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

/-- Every vertex of `remark3_1TailHypergraph` satisfies `0 ≤ ∑ j, A i j * A j i < 1` for its
tail-normalized adjacency matrix. -/
theorem remark3_1TailHypergraph_twoCycle_bounds (i : Fin 4) :
    0 ≤ (∑ j, remark3_1TailHypergraph.tailAdjMatrix i j *
        remark3_1TailHypergraph.tailAdjMatrix j i) ∧
      (∑ j, remark3_1TailHypergraph.tailAdjMatrix i j *
        remark3_1TailHypergraph.tailAdjMatrix j i) < 1 := by
  rw [remark3_1TailHypergraph_tailAdjMatrix]; exact remark3_1Matrix_twoCycle_bounds i

private lemma remark3_1TailHypergraph_notMem_sinkLeafSet (i : Fin 4) :
    i ∉ remark3_1TailHypergraph.sinkLeafSet := by
  rw [← remark3_1TailHypergraph.sinkLeafSet_toDirectedHypergraph]
  change i ∉ (DirectedHypergraph.ofFinset _ remark3_1TailHypergraph_hne).sinkLeafSet
  rw [DirectedHypergraph.mem_sinkLeafSet_ofFinset_iff]; fin_cases i <;> simp

/-- For `0 < ε`, the tail-normalized propositional information system of `remark3_1TailHypergraph`
admits no solution. -/
theorem remark3_1TailHypergraph_no_tailPropInfoSolution {ν ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ I, remark3_1TailHypergraph.IsTailPropInfoSolution ν ε I := by
  rintro ⟨I, hI⟩; rw [remark3_1TailHypergraph.isTailPropInfoSolution_iff] at hI
  rcases hI with ⟨hnot, -⟩
  have eq0 := hnot 0 (remark3_1TailHypergraph_notMem_sinkLeafSet 0)
  have eq1 := hnot 1 (remark3_1TailHypergraph_notMem_sinkLeafSet 1)
  have eq2 := hnot 2 (remark3_1TailHypergraph_notMem_sinkLeafSet 2)
  rw [remark3_1TailHypergraph_tailAdjMatrix, Fin.sum_univ_four] at eq0 eq1 eq2
  norm_num [remark3_1Matrix_apply] at eq0 eq1 eq2; linarith

/-- For `0 < ε`, tail-normalized propositional information on `remark3_1TailHypergraph` is not
well-defined. -/
theorem remark3_1TailHypergraph_not_isTailWellDefined {ν ε : ℝ} (hε : 0 < ε) :
    ¬ remark3_1TailHypergraph.IsTailWellDefined ν ε := fun hwd ↦
  remark3_1TailHypergraph_no_tailPropInfoSolution hε ⟨_, hwd.isTailPropInfoSolution⟩

/-- For `0 < ε`, `remark3_1TailHypergraph` is not configured under tail normalization. -/
theorem remark3_1TailHypergraph_not_isTailConfigured {ν ε : ℝ} (hε : 0 < ε) :
    ¬ remark3_1TailHypergraph.IsTailConfigured ν ε := fun hcfg ↦
  remark3_1TailHypergraph_not_isTailWellDefined hε hcfg.isTailWellDefined

/-! ### Non-necessity of vanishing positive-power diagonals for configuredness -/

/-- Three-by-three real matrix with `Matrix.diag (A ^ 2) = ![1 / 2, 1 / 2, 0] ≠ 0` whose
propositional information system has unique strictly positive solution `![2 * ε, 3 * ε, 2 * ε]`
for `0 < ε`. -/
noncomputable def remark3_2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 2, 0], ![1, 0, 0], ![0, 1 / 2, 0]]

theorem remark3_2Matrix_def :
    remark3_2Matrix = Matrix.of ![![0, 1 / 2, 0], ![1, 0, 0], ![0, 1 / 2, 0]] := by rfl

@[simp, grind =] theorem remark3_2Matrix_apply (i j : Fin 3) :
    remark3_2Matrix i j = ![![0, 1 / 2, 0], ![1, 0, 0], ![0, 1 / 2, 0]] i j := by rfl

/-- The diagonal of `remark3_2Matrix ^ 2` equals `![1 / 2, 1 / 2, 0]`. -/
theorem remark3_2Matrix_diag_sq : Matrix.diag (remark3_2Matrix ^ 2) = ![1 / 2, 1 / 2, 0] := by
  ext i; rw [Matrix.diag_apply, sq, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> norm_num

/-- The diagonal of `remark3_2Matrix ^ 2` is nonzero. -/
theorem remark3_2Matrix_diag_sq_ne_zero : Matrix.diag (remark3_2Matrix ^ 2) ≠ 0 := by
  intro h0; have h00 := congrFun h0 0; rw [remark3_2Matrix_diag_sq] at h00; norm_num at h00

private lemma remark3_2Hypergraph_hne :
    ∀ e ∈ ({({1}, {0, 2}), ({0}, {1})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Minimal strict three-vertex implication hypergraph realizing `remark3_2Matrix` as its
head-normalized adjacency matrix. -/
def remark3_2Hypergraph : ImplicationHypergraph (Fin 2) (Fin 3) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({1}, {0, 2}), ({0}, {1})} remark3_2Hypergraph_hne
  prop i ω := if i = 2 then True else ω = 0
  valid := by
    intro _ he ω hT q _; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h1 : ω = 0 := by simpa using hT 1 (by simp)
      simp [h1]
    · have h0 : ω = 0 := by simpa using hT 0 (by simp)
      simp [h0]

theorem remark3_2Hypergraph_edges :
    remark3_2Hypergraph.edges =
      {(({1} : Set (Fin 3)), ({0, 2} : Set (Fin 3))),
        (({0} : Set (Fin 3)), ({1} : Set (Fin 3)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ remark3_2Hypergraph_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem remark3_2Hypergraph_prop_iff (i : Fin 3) (ω : Fin 2) :
    remark3_2Hypergraph.prop i ω ↔ i = 2 ∨ ω = 0 := by
  fin_cases i <;> fin_cases ω <;> simp [remark3_2Hypergraph]

/-- The three-vertex hypergraph `remark3_2Hypergraph` is minimal strict. -/
theorem remark3_2Hypergraph_isMinimalStrict : remark3_2Hypergraph.IsMinimalStrict := by
  rw [← remark3_2Hypergraph.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(0, 1)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- In `remark3_2Hypergraph`, vertices `0` and `2` carry distinct predicates. -/
theorem remark3_2Hypergraph_prop_ne : remark3_2Hypergraph.prop 0 ≠ remark3_2Hypergraph.prop 2 := by
  intro hEq; have h1 := congrFun hEq 1; simp at h1

/-- No implication hypergraph whose head-normalized adjacency matrix equals `remark3_2Matrix` can
have an injective proposition assignment, since rows `0` and `1` force `prop 0 = prop 1`. -/
theorem not_injective_prop_of_adjMatrix_eq_remark3_2Matrix {Ω : Type*}
    (H : ImplicationHypergraph Ω (Fin 3)) (hA : H.adjMatrix = remark3_2Matrix) :
    ¬ Function.Injective H.prop := by
  intro hinj
  have h10 : ∀ ω : Ω, H.prop 1 ω → H.prop 0 ω := fun ω h1 ↦
    prop_imp_of_adjMatrix_row_subset H (i := 0) (j := 1) (by rw [hA]; norm_num)
      (S := {1}) (fun k hk ↦ by rw [hA] at hk; fin_cases k <;> simp_all)
      (by rintro k rfl; exact h1)
  have h01 : ∀ ω : Ω, H.prop 0 ω → H.prop 1 ω := fun ω h0 ↦
    prop_imp_of_adjMatrix_row_subset H (i := 1) (j := 0) (by rw [hA]; norm_num)
      (S := {0}) (fun k hk ↦ by rw [hA] at hk; fin_cases k <;> simp_all)
      (by rintro k rfl; exact h0)
  exact absurd (hinj (funext fun ω ↦ propext ⟨h01 ω, h10 ω⟩)) (by decide)

/-- The head-normalized adjacency matrix of `remark3_2Hypergraph` equals `remark3_2Matrix`. -/
theorem remark3_2Hypergraph_adjMatrix : remark3_2Hypergraph.adjMatrix = remark3_2Matrix := by
  ext i j; rw [← remark3_2Hypergraph.adjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ remark3_2Hypergraph_hne).adjMatrix i j = _
  rw [DirectedHypergraph.adjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

private lemma remark3_2Hypergraph_notMem_leafSet (i : Fin 3) : i ∉ remark3_2Hypergraph.leafSet := by
  rw [← remark3_2Hypergraph.leafSet_toDirectedHypergraph]
  change i ∉ (DirectedHypergraph.ofFinset _ remark3_2Hypergraph_hne).leafSet
  rw [DirectedHypergraph.mem_leafSet_ofFinset_iff]; fin_cases i <;> simp

/-- Characterization of head-normalized propositional information solutions on
`remark3_2Hypergraph`. -/
theorem remark3_2Hypergraph_isPropInfoSolution_iff (ν ε : ℝ) (I : Fin 3 → ℝ) :
    remark3_2Hypergraph.IsPropInfoSolution ν ε I ↔ I = ![2 * ε, 3 * ε, 2 * ε] := by
  rw [remark3_2Hypergraph.isPropInfoSolution_iff]
  constructor
  · rintro ⟨hnot, -⟩
    have eq0 := hnot 0 (remark3_2Hypergraph_notMem_leafSet 0)
    have eq1 := hnot 1 (remark3_2Hypergraph_notMem_leafSet 1)
    have eq2 := hnot 2 (remark3_2Hypergraph_notMem_leafSet 2)
    rw [remark3_2Hypergraph_adjMatrix, Fin.sum_univ_three] at eq0 eq1 eq2
    norm_num [remark3_2Matrix_apply] at eq0 eq1 eq2
    have hI0 : I 0 = 2 * ε := by linarith
    have hI1 : I 1 = 3 * ε := by linarith
    have hI2 : I 2 = 2 * ε := by linarith
    ext i; fin_cases i <;> simp [hI0, hI1, hI2]
  · rintro rfl; refine ⟨fun i _ ↦ ?_, fun i hi ↦ (remark3_2Hypergraph_notMem_leafSet i hi).elim⟩
    rw [remark3_2Hypergraph_adjMatrix, Fin.sum_univ_three]; fin_cases i <;> norm_num <;> ring

/-- Head-normalized propositional information on `remark3_2Hypergraph` is well-defined. -/
theorem remark3_2Hypergraph_isWellDefined (ν ε : ℝ) : remark3_2Hypergraph.IsWellDefined ν ε :=
  isWellDefined_of_iff (remark3_2Hypergraph_isPropInfoSolution_iff ν ε)

/-- Head-normalized propositional information vector of `remark3_2Hypergraph`. -/
theorem remark3_2Hypergraph_propInfo (ν ε : ℝ) :
    remark3_2Hypergraph.propInfo ν ε = ![2 * ε, 3 * ε, 2 * ε] :=
  (remark3_2Hypergraph_isWellDefined ν ε).propInfo_eq_iff.mpr
    ((remark3_2Hypergraph_isPropInfoSolution_iff ν ε _).mpr rfl)

/-- For `0 < ε`, `remark3_2Hypergraph` is configured under head normalization. -/
theorem remark3_2Hypergraph_isConfigured {ν ε : ℝ} (hε : 0 < ε) :
    remark3_2Hypergraph.IsConfigured ν ε := by
  rw [remark3_2Hypergraph.isConfigured_iff]
  refine ⟨remark3_2Hypergraph_isWellDefined ν ε, fun i ↦ ?_⟩
  rw [remark3_2Hypergraph_propInfo]; fin_cases i <;> simp <;> linarith

/-- The diagonal of `remark3_2Hypergraph.adjMatrix ^ 2` equals `![1 / 2, 1 / 2, 0]`. -/
theorem remark3_2Hypergraph_diag_sq :
    Matrix.diag (remark3_2Hypergraph.adjMatrix ^ 2) = ![1 / 2, 1 / 2, 0] := by
  rw [remark3_2Hypergraph_adjMatrix]; exact remark3_2Matrix_diag_sq

/-- The diagonal of `remark3_2Hypergraph.adjMatrix ^ 2` is nonzero even though
`remark3_2Hypergraph` is configured for every `0 < ε`. -/
theorem remark3_2Hypergraph_diag_sq_ne_zero :
    Matrix.diag (remark3_2Hypergraph.adjMatrix ^ 2) ≠ 0 := by
  rw [remark3_2Hypergraph_adjMatrix]; exact remark3_2Matrix_diag_sq_ne_zero

private lemma remark3_2TailHypergraph_hne :
    ∀ e ∈ ({({0, 2}, {1}), ({1}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
      e.1.Nonempty ∧ e.2.Nonempty := by simp

/-- Minimal strict three-vertex implication hypergraph with injective proposition assignment on
`Fin 3` realizing `remark3_2Matrix` as its tail-normalized adjacency matrix. -/
def remark3_2TailHypergraph : ImplicationHypergraph (Fin 3) (Fin 3) where
  toDirectedHypergraph :=
    DirectedHypergraph.ofFinset {({0, 2}, {1}), ({1}, {0})} remark3_2TailHypergraph_hne
  prop
    | ⟨0, _⟩, ω => ω = 0 ∨ ω = 1
    | ⟨1, _⟩, ω => ω = 0
    | ⟨2, _⟩, ω => ω = 0 ∨ ω = 2
  valid := by
    intro _ he ω hT q hq; rw [DirectedHypergraph.ofFinset_def] at he; rcases he with ⟨e, he, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h0 := hT 0 (by simp); have h2 := hT 2 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega
    · have h1 := hT 1 (by simp)
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl; omega

theorem remark3_2TailHypergraph_edges :
    remark3_2TailHypergraph.edges =
      {(({0, 2} : Set (Fin 3)), ({1} : Set (Fin 3))),
        (({1} : Set (Fin 3)), ({0} : Set (Fin 3)))} := by
  ext ⟨T, H'⟩
  change (T, H') ∈ (DirectedHypergraph.ofFinset _ remark3_2TailHypergraph_hne).edges ↔ _
  rw [DirectedHypergraph.ofFinset_def]; simp

@[simp, grind =] theorem remark3_2TailHypergraph_prop_iff (i ω : Fin 3) :
    remark3_2TailHypergraph.prop i ω ↔
      (i = 0 ∧ (ω = 0 ∨ ω = 1)) ∨ (i = 1 ∧ ω = 0) ∨ (i = 2 ∧ (ω = 0 ∨ ω = 2)) := by
  fin_cases i <;> fin_cases ω <;> simp [remark3_2TailHypergraph]

/-- The three-vertex hypergraph `remark3_2TailHypergraph` is minimal strict. -/
theorem remark3_2TailHypergraph_isMinimalStrict : remark3_2TailHypergraph.IsMinimalStrict := by
  rw [← remark3_2TailHypergraph.isMinimalStrict_toDirectedHypergraph_iff]
  exact isMinimalStrict_ofFinset (S := {(1, 0)})
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by simp)

/-- The proposition assignment of `remark3_2TailHypergraph` is injective. -/
theorem remark3_2TailHypergraph_prop_injective :
    Function.Injective remark3_2TailHypergraph.prop := by
  intro i j hij; have h1 := congrFun hij 1; have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;> simp_all

/-- The tail-normalized adjacency matrix of `remark3_2TailHypergraph` equals `remark3_2Matrix`. -/
theorem remark3_2TailHypergraph_tailAdjMatrix :
    remark3_2TailHypergraph.tailAdjMatrix = remark3_2Matrix := by
  ext i j; rw [← remark3_2TailHypergraph.tailAdjMatrix_toDirectedHypergraph]
  change (DirectedHypergraph.ofFinset _ remark3_2TailHypergraph_hne).tailAdjMatrix i j = _
  rw [DirectedHypergraph.tailAdjMatrix_ofFinset_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

private lemma remark3_2TailHypergraph_notMem_sinkLeafSet (i : Fin 3) :
    i ∉ remark3_2TailHypergraph.sinkLeafSet := by
  rw [← remark3_2TailHypergraph.sinkLeafSet_toDirectedHypergraph]
  change i ∉ (DirectedHypergraph.ofFinset _ remark3_2TailHypergraph_hne).sinkLeafSet
  rw [DirectedHypergraph.mem_sinkLeafSet_ofFinset_iff]; fin_cases i <;> simp

/-- Characterization of tail-normalized propositional information solutions on
`remark3_2TailHypergraph`. -/
theorem remark3_2TailHypergraph_isTailPropInfoSolution_iff (ν ε : ℝ) (I : Fin 3 → ℝ) :
    remark3_2TailHypergraph.IsTailPropInfoSolution ν ε I ↔ I = ![2 * ε, 3 * ε, 2 * ε] := by
  rw [remark3_2TailHypergraph.isTailPropInfoSolution_iff]
  constructor
  · rintro ⟨hnot, -⟩
    have eq0 := hnot 0 (remark3_2TailHypergraph_notMem_sinkLeafSet 0)
    have eq1 := hnot 1 (remark3_2TailHypergraph_notMem_sinkLeafSet 1)
    have eq2 := hnot 2 (remark3_2TailHypergraph_notMem_sinkLeafSet 2)
    rw [remark3_2TailHypergraph_tailAdjMatrix, Fin.sum_univ_three] at eq0 eq1 eq2
    norm_num [remark3_2Matrix_apply] at eq0 eq1 eq2
    have hI0 : I 0 = 2 * ε := by linarith
    have hI1 : I 1 = 3 * ε := by linarith
    have hI2 : I 2 = 2 * ε := by linarith
    ext i; fin_cases i <;> simp [hI0, hI1, hI2]
  · rintro rfl
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (remark3_2TailHypergraph_notMem_sinkLeafSet i hi).elim⟩
    rw [remark3_2TailHypergraph_tailAdjMatrix, Fin.sum_univ_three]
    fin_cases i <;> norm_num <;> ring

/-- Tail-normalized propositional information on `remark3_2TailHypergraph` is well-defined. -/
theorem remark3_2TailHypergraph_isTailWellDefined (ν ε : ℝ) :
    remark3_2TailHypergraph.IsTailWellDefined ν ε :=
  isTailWellDefined_of_iff (remark3_2TailHypergraph_isTailPropInfoSolution_iff ν ε)

/-- Tail-normalized propositional information vector of `remark3_2TailHypergraph`. -/
theorem remark3_2TailHypergraph_tailPropInfo (ν ε : ℝ) :
    remark3_2TailHypergraph.tailPropInfo ν ε = ![2 * ε, 3 * ε, 2 * ε] :=
  (remark3_2TailHypergraph_isTailWellDefined ν ε).tailPropInfo_eq_iff.mpr
    ((remark3_2TailHypergraph_isTailPropInfoSolution_iff ν ε _).mpr rfl)

/-- For `0 < ε`, `remark3_2TailHypergraph` is configured under tail normalization. -/
theorem remark3_2TailHypergraph_isTailConfigured {ν ε : ℝ} (hε : 0 < ε) :
    remark3_2TailHypergraph.IsTailConfigured ν ε := by
  rw [remark3_2TailHypergraph.isTailConfigured_iff]
  refine ⟨remark3_2TailHypergraph_isTailWellDefined ν ε, fun i ↦ ?_⟩
  rw [remark3_2TailHypergraph_tailPropInfo]; fin_cases i <;> simp <;> linarith

/-- The diagonal of `remark3_2TailHypergraph.tailAdjMatrix ^ 2` equals `![1 / 2, 1 / 2, 0]`. -/
theorem remark3_2TailHypergraph_diag_sq :
    Matrix.diag (remark3_2TailHypergraph.tailAdjMatrix ^ 2) = ![1 / 2, 1 / 2, 0] := by
  rw [remark3_2TailHypergraph_tailAdjMatrix]; exact remark3_2Matrix_diag_sq

/-- The diagonal of `remark3_2TailHypergraph.tailAdjMatrix ^ 2` is nonzero even though
`remark3_2TailHypergraph` is tail-configured for every `0 < ε`. -/
theorem remark3_2TailHypergraph_diag_sq_ne_zero :
    Matrix.diag (remark3_2TailHypergraph.tailAdjMatrix ^ 2) ≠ 0 := by
  rw [remark3_2TailHypergraph_tailAdjMatrix]; exact remark3_2Matrix_diag_sq_ne_zero

end Papers.arxiv_2502_00186
