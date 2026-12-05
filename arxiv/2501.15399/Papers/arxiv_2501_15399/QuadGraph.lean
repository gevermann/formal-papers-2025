module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Huu-Quang Nguyen, "A new
   separable property of the joint numerical range of quadratic functions and its applications
   to the Smallest Enclosing Ball Problem", arXiv:2501.15399, https://arxiv.org/abs/2501.15399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2501_15399.Defs

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Topology.Order.IntermediateValue

/-!
# Secant Hulls of Graphs of Quadratic Functions

For real quadratic functions `x ↦ ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ` on
`EuclideanSpace ℝ (Fin n)`, this module establishes convexity of positive-semidefinite quadratic
forms and their epigraphs, existence of strictly positive quadratic directions for nonzero
positive-semidefinite matrices, and the exact identification of the secant hull of the graph of a
nonzero convex or concave quadratic function with its epigraph or hypograph:

1. **General quadratic functions and graph/epigraph/hypograph sets**: `quadForm` with
   `quadForm_def`, `quadForm_apply`, `quadForm_neg`, and `quadForm_one`, together with `fnGraph`,
   `fnEpigraph`, and `fnHypograph`.
2. **Convexity and positive quadratic directions**: `convexOn_quadForm`,
   `convex_fnEpigraph_quadForm`, and `exists_pos_inner_toEuclideanLin_of_posSemidef_ne_zero`.
3. **Secant hulls of quadratic graphs**: `secantHull_quadForm_graph_eq_epigraph` (for `A.PosSemidef`
   and `A ≠ 0`) and `secantHull_quadForm_graph_eq_hypograph` (for `(-A).PosSemidef` and `A ≠ 0`).

## Main declarations

- `Papers.arxiv_2501_15399.quadForm`, `quadForm_def`, `quadForm_apply`, `quadForm_neg`,
  `quadForm_one`.
- `Papers.arxiv_2501_15399.fnGraph`, `fnGraph_def`, `mem_fnGraph_iff`,
  `Papers.arxiv_2501_15399.fnEpigraph`, `fnEpigraph_def`, `mem_fnEpigraph_iff`,
  `Papers.arxiv_2501_15399.fnHypograph`, `fnHypograph_def`, `mem_fnHypograph_iff`.
- `Papers.arxiv_2501_15399.convexOn_quadForm`,
  `Papers.arxiv_2501_15399.convex_fnEpigraph_quadForm`,
  `Papers.arxiv_2501_15399.exists_pos_inner_toEuclideanLin_of_posSemidef_ne_zero`.
- `Papers.arxiv_2501_15399.secantHull_quadForm_graph_eq_epigraph`,
  `Papers.arxiv_2501_15399.secantHull_quadForm_graph_eq_hypograph`.

## Source correspondence

Results from `arXiv:2501.15399`:
- Section 3: `secantHull_quadForm_graph_eq_epigraph` (part (i)) and
  `secantHull_quadForm_graph_eq_hypograph` (part (ii)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2501_15399

/-! ### Quadratic Functions and Graph, Epigraph, and Hypograph Sets -/

section QuadFormAndGraphs

/-- General real quadratic function `x ↦ ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ` on
`EuclideanSpace ℝ (Fin n)`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ

/-- Definitional expansion of `quadForm`. -/
lemma quadForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (θ : ℝ) :
    quadForm A a θ = fun x ↦ ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ := by
  rfl

/-- Evaluation formula for `quadForm`. -/
@[simp, grind =]
lemma quadForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A a θ x = ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ := by
  rfl

/-- Negation identity for `quadForm`: negating `(A, a, θ)` negates the quadratic function. -/
lemma quadForm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (-A) (-a) (-θ) x = -quadForm A a θ x := by
  simp only [quadForm_apply, Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.neg_mulVec,
    dotProduct_neg, inner_neg_left]
  ring

/-- When `A = 1`, `quadForm 1 a θ` coincides with `unitQuad a θ`. -/
lemma quadForm_one {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) a θ x = unitQuad a θ x := by
  rw [quadForm_apply, unitQuad_apply, Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec]
  have hdot : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    have hin := EuclideanSpace.inner_eq_star_dotProduct x x
    rw [star_trivial, real_inner_self_eq_norm_sq] at hin
    exact hin.symm
  rw [hdot]

/-- The graph `{p : E × ℝ | p.2 = f p.1}` of a real-valued function `f : E → ℝ`. -/
def fnGraph {E : Type*} (f : E → ℝ) : Set (E × ℝ) :=
  {p | p.2 = f p.1}

/-- Definitional expansion of `fnGraph`. -/
lemma fnGraph_def {E : Type*} (f : E → ℝ) :
    fnGraph f = {p | p.2 = f p.1} := by
  rfl

/-- Membership characterization for `fnGraph`. -/
@[simp, grind =]
lemma mem_fnGraph_iff {E : Type*} {f : E → ℝ} {p : E × ℝ} :
    p ∈ fnGraph f ↔ p.2 = f p.1 := by
  rfl

/-- The epigraph `{p : E × ℝ | f p.1 ≤ p.2}` of a real-valued function `f : E → ℝ`. -/
def fnEpigraph {E : Type*} (f : E → ℝ) : Set (E × ℝ) :=
  {p | f p.1 ≤ p.2}

/-- Definitional expansion of `fnEpigraph`. -/
lemma fnEpigraph_def {E : Type*} (f : E → ℝ) :
    fnEpigraph f = {p | f p.1 ≤ p.2} := by
  rfl

/-- Membership characterization for `fnEpigraph`. -/
@[simp, grind =]
lemma mem_fnEpigraph_iff {E : Type*} {f : E → ℝ} {p : E × ℝ} :
    p ∈ fnEpigraph f ↔ f p.1 ≤ p.2 := by
  rfl

/-- The hypograph `{p : E × ℝ | p.2 ≤ f p.1}` of a real-valued function `f : E → ℝ`. -/
def fnHypograph {E : Type*} (f : E → ℝ) : Set (E × ℝ) :=
  {p | p.2 ≤ f p.1}

/-- Definitional expansion of `fnHypograph`. -/
lemma fnHypograph_def {E : Type*} (f : E → ℝ) :
    fnHypograph f = {p | p.2 ≤ f p.1} := by
  rfl

/-- Membership characterization for `fnHypograph`. -/
@[simp, grind =]
lemma mem_fnHypograph_iff {E : Type*} {f : E → ℝ} {p : E × ℝ} :
    p ∈ fnHypograph f ↔ p.2 ≤ f p.1 := by
  rfl

private lemma fnGraph_subset_fnEpigraph {E : Type*} (f : E → ℝ) :
    fnGraph f ⊆ fnEpigraph f := by
  intro p hp
  rw [mem_fnGraph_iff] at hp
  exact mem_fnEpigraph_iff.mpr (le_of_eq hp.symm)

end QuadFormAndGraphs

/-! ### Convexity and Positive Quadratic Directions -/

section ConvexityAndDirections

private lemma matrix_transpose_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : Aᵀ = A :=
  hA.isHermitian.isSymm

private lemma inner_toEuclideanLin_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, matrix_transpose_eq_self hA,
    dotProduct_comm]

private lemma inner_toEuclideanLin_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x.ofLp

/-- A quadratic function `quadForm A a θ` with positive-semidefinite matrix `A` is convex on
`Set.univ`. -/
theorem convexOn_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ConvexOn ℝ Set.univ (quadForm A a θ) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  have hsymm : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ :=
    inner_toEuclideanLin_symm hA y x
  have hquad_exp :
      ⟪p • x + q • y, A.toEuclideanLin (p • x + q • y)⟫_ℝ =
        p * p * ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * (p * q) * ⟪x, A.toEuclideanLin y⟫_ℝ +
          q * q * ⟪y, A.toEuclideanLin y⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsymm]
    ring
  have hlin_exp : ⟪a, p • x + q • y⟫_ℝ = p * ⟪a, x⟫_ℝ + q * ⟪a, y⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right]
  have hdiff_exp :
      ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ =
        ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
          ⟪y, A.toEuclideanLin y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsymm]
    ring
  have hp_sq : p - p * p = p * q := by
    calc p - p * p = p * (1 - p) := by ring
      _ = p * q := by rw [← hpq, add_sub_cancel_left]
  have hq_sq : q - q * q = p * q := by
    calc q - q * q = q * (1 - q) := by ring
      _ = q * p := by rw [← hpq, add_sub_cancel_right]
      _ = p * q := by ring
  have hθ : (p + q - 1) * θ = 0 := by rw [hpq, sub_self, zero_mul]
  have hcomb :
      p * quadForm A a θ x + q * quadForm A a θ y - quadForm A a θ (p • x + q • y) =
        p * q * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ := by
    rw [quadForm_apply, quadForm_apply, quadForm_apply, hquad_exp, hlin_exp, hdiff_exp]
    calc
      p * (⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪a, x⟫_ℝ + θ) +
          q * (⟪y, A.toEuclideanLin y⟫_ℝ - 2 * ⟪a, y⟫_ℝ + θ) -
          (p * p * ⟪x, A.toEuclideanLin x⟫_ℝ + 2 * (p * q) * ⟪x, A.toEuclideanLin y⟫_ℝ +
              q * q * ⟪y, A.toEuclideanLin y⟫_ℝ -
            2 * (p * ⟪a, x⟫_ℝ + q * ⟪a, y⟫_ℝ) + θ)
        = (p - p * p) * ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * (p * q) * ⟪x, A.toEuclideanLin y⟫_ℝ +
            (q - q * q) * ⟪y, A.toEuclideanLin y⟫_ℝ + (p + q - 1) * θ := by ring
      _ = p * q * (⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪x, A.toEuclideanLin y⟫_ℝ +
            ⟪y, A.toEuclideanLin y⟫_ℝ) := by
          rw [hp_sq, hq_sq, hθ]
          ring
  have hnonneg :
      0 ≤ p * q * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg hp hq) (inner_toEuclideanLin_nonneg hA (x - y))
  simp only [smul_eq_mul]
  linarith

/-- The epigraph `fnEpigraph (quadForm A a θ)` of a positive-semidefinite quadratic function is
convex. -/
theorem convex_fnEpigraph_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    Convex ℝ (fnEpigraph (quadForm A a θ)) := by
  rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ p q hp hq hpq
  rw [mem_fnEpigraph_iff] at hx₁ hx₂ ⊢
  have hconv := (convexOn_quadForm hA a θ).2 (Set.mem_univ x₁) (Set.mem_univ x₂) hp hq hpq
  simp only [smul_eq_mul] at hconv
  have hlin : p * quadForm A a θ x₁ + q * quadForm A a θ x₂ ≤ p * y₁ + q * y₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hx₁ hp) (mul_le_mul_of_nonneg_left hx₂ hq)
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact hconv.trans hlin

private lemma single_dotProduct_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ A *ᵥ Pi.single j 1 = A i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma dotProduct_mulVec_smul_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (t : ℝ) :
    (t • u + v) ⬝ᵥ A *ᵥ (t • u + v) =
      t ^ 2 * (u ⬝ᵥ A *ᵥ u) + t * (u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u) + v ⬝ᵥ A *ᵥ v := by
  have hsmul_dot : ∀ (c : ℝ) (x y : Fin n → ℝ), (c • x) ⬝ᵥ y = c * (x ⬝ᵥ y) :=
    fun c x y ↦ by simp [dotProduct, Finset.mul_sum, mul_assoc]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_smul, hsmul_dot, smul_eq_mul]
  ring

/-- Every nonzero positive-semidefinite real matrix `A` admits a vector `v` with strictly
positive quadratic form `0 < ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem exists_pos_inner_toEuclideanLin_of_posSemidef_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hne : A ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin n), 0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hdiag_pos : ∃ k : Fin n, 0 < A k k := by
    by_contra! hle
    have hdiag0 : ∀ k : Fin n, A k k = 0 := fun k ↦
      le_antisymm (hle k) (by simpa using (hA.diag_nonneg (i := k)))
    apply hne
    ext i j
    have hsymm : A j i = A i j := by
      have hT : Aᵀ = A := matrix_transpose_eq_self hA
      have hij : (Aᵀ) i j = A i j := congrFun (congrFun hT i) j
      simpa [Matrix.transpose_apply] using hij
    have hquad_nonneg : ∀ t : ℝ, 0 ≤ 2 * t * A i j := by
      intro t
      let w : Fin n → ℝ := t • Pi.single i 1 + Pi.single j 1
      have hw : 0 ≤ w ⬝ᵥ A *ᵥ w := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg w
      have hexp : w ⬝ᵥ A *ᵥ w = 2 * t * A i j := by
        dsimp [w]
        rw [dotProduct_mulVec_smul_add, single_dotProduct_mulVec_single,
          single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
          single_dotProduct_mulVec_single, hdiag0 i, hdiag0 j, hsymm]
        ring
      rwa [hexp] at hw
    have hpos : 0 ≤ A i j := by
      have h1 := hquad_nonneg 1
      linarith
    have hneg : A i j ≤ 0 := by
      have h1 := hquad_nonneg (-1)
      linarith
    exact le_antisymm hneg hpos
  obtain ⟨k, hk⟩ := hdiag_pos
  refine ⟨EuclideanSpace.single k 1, ?_⟩
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
  have hsingle : (EuclideanSpace.single k (1 : ℝ)).ofLp = Pi.single k 1 := by
    ext i
    simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  rw [hsingle, single_dotProduct_mulVec_single]
  exact hk

end ConvexityAndDirections

/-! ### Secant Hulls of Quadratic Graphs -/

section SecantHullQuadGraph

/-- For a nonzero positive-semidefinite real matrix `A`, the secant hull of the graph of
`quadForm A a θ` coincides with its epigraph. -/
theorem secantHull_quadForm_graph_eq_epigraph {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hne : A ≠ 0) (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    secantHull (fnGraph (quadForm A a θ)) = fnEpigraph (quadForm A a θ) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := quadForm A a θ
  refine Subset.antisymm ?_ ?_
  · exact (secantHull_subset_convexHull (fnGraph f)).trans
      (convexHull_min (fnGraph_subset_fnEpigraph f) (convex_fnEpigraph_quadForm hA a θ))
  · rintro ⟨x₀, t⟩ hp
    rw [mem_fnEpigraph_iff] at hp
    rcases eq_or_lt_of_le hp with h_eq | h_lt
    · exact subset_secantHull (fnGraph f) (mem_fnGraph_iff.mpr h_eq.symm)
    · obtain ⟨v, hc⟩ := exists_pos_inner_toEuclideanLin_of_posSemidef_ne_zero hA hne
      let c : ℝ := ⟪v, A.toEuclideanLin v⟫_ℝ
      let b : ℝ := ⟪x₀, A.toEuclideanLin v⟫_ℝ + ⟪v, A.toEuclideanLin x₀⟫_ℝ - 2 * ⟪a, v⟫_ℝ
      let φ : ℝ → ℝ := fun s ↦ f (x₀ + s • v)
      have hφ_eq : ∀ s : ℝ, φ s = c * s ^ 2 + b * s + f x₀ := by
        intro s
        simp only [φ, f, quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, c, b]
        ring
      have hφ_cont : Continuous φ := by
        have hpoly : Continuous (fun s : ℝ ↦ c * s ^ 2 + b * s + f x₀) := by fun_prop
        simpa only [funext hφ_eq] using hpoly
      let M : ℝ := (|b| + (t - f x₀)) / c + 1
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hM_gt_one : 1 < M := by
        have hnum : 0 < |b| + (t - f x₀) := by linarith [abs_nonneg b]
        have hdiv : 0 < (|b| + (t - f x₀)) / c := div_pos hnum hc
        linarith
      have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt_one
      have hcM : c * M = |b| + (t - f x₀) + c := by
        dsimp [M]
        rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_one]
      have hφM : t < φ M := by
        rw [hφ_eq]
        have hlin : t - f x₀ < c * M + b := by
          linarith [neg_le_abs b]
        have hmul : 1 * (t - f x₀) < M * (c * M + b) :=
          mul_lt_mul' (le_of_lt hM_gt_one) hlin (by linarith) hM_pos
        linarith
      have hφ_negM : t < φ (-M) := by
        rw [hφ_eq]
        have hlin : t - f x₀ < c * M - b := by
          linarith [le_abs_self b]
        have hmul : 1 * (t - f x₀) < M * (c * M - b) :=
          mul_lt_mul' (le_of_lt hM_gt_one) hlin (by linarith) hM_pos
        have hrew : c * (-M) ^ 2 + b * (-M) + f x₀ = M * (c * M - b) + f x₀ := by ring
        linarith
      have h0M : (0 : ℝ) ≤ M := le_of_lt hM_pos
      have hφ0 : φ 0 = f x₀ := by simp [φ]
      obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ :=
        intermediate_value_Icc h0M hφ_cont.continuousOn ⟨by linarith, le_of_lt hφM⟩
      have hs₁_pos : 0 < s₁ := by
        rcases eq_or_lt_of_le hs₁_mem.1 with rfl | hpos
        · linarith
        · exact hpos
      let ψ : ℝ → ℝ := fun s ↦ φ (-s)
      have hψ_cont : Continuous ψ := hφ_cont.comp continuous_neg
      have hψ0 : ψ 0 = f x₀ := by simp [ψ, φ]
      obtain ⟨u, hu_mem, hu_eq⟩ :=
        intermediate_value_Icc h0M hψ_cont.continuousOn ⟨by linarith, le_of_lt hφ_negM⟩
      have hu_pos : 0 < u := by
        rcases eq_or_lt_of_le hu_mem.1 with rfl | hpos
        · linarith
        · exact hpos
      let s₂ : ℝ := -u
      have hs₂_neg : s₂ < 0 := neg_lt_zero.mpr hu_pos
      have hs₂_eq : φ s₂ = t := hu_eq
      let lam : ℝ := (-s₂) / (s₁ - s₂)
      have hdenom : 0 < s₁ - s₂ := by linarith
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom)
      have hlam1 : lam ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      have h1_sub_lam : 1 - lam = s₁ / (s₁ - s₂) := by
        dsimp [lam]
        field_simp
        ring
      have hcomb_s : lam * s₁ + (1 - lam) * s₂ = 0 := by
        rw [h1_sub_lam]
        dsimp [lam]
        field_simp
        ring
      have hp₁ : (x₀ + s₁ • v, t) ∈ fnGraph f := mem_fnGraph_iff.mpr hs₁_eq.symm
      have hp₂ : (x₀ + s₂ • v, t) ∈ fnGraph f := mem_fnGraph_iff.mpr hs₂_eq.symm
      refine mem_secantHull_iff.mpr
        ⟨(x₀ + s₁ • v, t), hp₁, (x₀ + s₂ • v, t), hp₂, lam, hlam0, hlam1, ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_mk]
        calc
          lam • (x₀ + s₁ • v) + (1 - lam) • (x₀ + s₂ • v)
              = (lam + (1 - lam)) • x₀ + (lam * s₁ + (1 - lam) * s₂) • v := by
                  simp only [smul_add, smul_smul, add_smul]
                  abel
          _ = x₀ := by simp [hcomb_s]
      · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul]
        ring

/-- For a nonzero negative-semidefinite real matrix `A` (`(-A).PosSemidef`), the secant hull of
the graph of `quadForm A a θ` coincides with its hypograph. -/
theorem secantHull_quadForm_graph_eq_hypograph {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (-A).PosSemidef) (hne : A ≠ 0) (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    secantHull (fnGraph (quadForm A a θ)) = fnHypograph (quadForm A a θ) := by
  have hepi :
      secantHull (fnGraph (quadForm (-A) (-a) (-θ))) =
        fnEpigraph (quadForm (-A) (-a) (-θ)) :=
    secantHull_quadForm_graph_eq_epigraph hA (neg_ne_zero.mpr hne) (-a) (-θ)
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun p ↦ (p.1, -p.2)
      invFun := fun p ↦ (p.1, -p.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        ext <;> simp
        ring
      map_smul' := fun c ⟨x, y⟩ ↦ by simp }
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    e.toAffineEquiv
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin n), ∀ y : ℝ, L (x, y) = (x, -y) := fun _ _ ↦ rfl
  have hgraph :
      L '' fnGraph (quadForm (-A) (-a) (-θ)) = fnGraph (quadForm A a θ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, mem_fnGraph_iff, Prod.exists, hL_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨x', y', hy', rfl, rfl⟩
      rw [hy', quadForm_neg, neg_neg]
    · intro hy
      refine ⟨x, -y, ?_, rfl, neg_neg y⟩
      rw [quadForm_neg, hy]
  have hepi_img :
      L '' fnEpigraph (quadForm (-A) (-a) (-θ)) = fnHypograph (quadForm A a θ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, mem_fnEpigraph_iff, mem_fnHypograph_iff, Prod.exists, hL_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨x', y', hy', rfl, rfl⟩
      rw [quadForm_neg] at hy'
      exact neg_le.mp hy'
    · intro hy
      refine ⟨x, -y, ?_, rfl, neg_neg y⟩
      rw [quadForm_neg]
      exact neg_le_neg_iff.mpr hy
  calc
    secantHull (fnGraph (quadForm A a θ))
        = secantHull (L '' fnGraph (quadForm (-A) (-a) (-θ))) := by rw [hgraph]
    _ = L '' secantHull (fnGraph (quadForm (-A) (-a) (-θ))) :=
        (image_secantHull_of_affineEquiv L _).symm
    _ = L '' fnEpigraph (quadForm (-A) (-a) (-θ)) := by rw [hepi]
    _ = fnHypograph (quadForm A a θ) := hepi_img

end SecantHullQuadGraph

end Papers.arxiv_2501_15399
