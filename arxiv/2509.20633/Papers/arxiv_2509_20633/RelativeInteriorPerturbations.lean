module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Affine Hulls and
   Simplices: a Constructive Analysis", arXiv:2509.20633, https://arxiv.org/abs/2509.20633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20633.AffineHullsSimplices
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Relative Interior Points and Vertex Perturbations (Sections 3 and 4)

Formalization under standard Lean axioms of Sections 3 and 4 (together with complements to
Section 2) of Douglas S. Bridges, "Affine Hulls and Simplices: a Constructive Analysis"
(`arXiv:2509.20633`), building on `Papers.arxiv_2509_20633.AffineHullsSimplices`.

## Main declarations

- Section 2 complements: `line_inter_oppositeFace_iff_eq_barycentricProj`,
  `cor7_proof_step_counterexample`, `infDist_simplexOppositeFace_le_mul_norm_sub`, and
  `pos_coord_of_pos_infDist_simplexOppositeFace`.
- Section 3 (`Relative interior points`): `relInterior`, `relInterior_eq_intrinsicInterior`,
  `mem_relInterior_of_oppositeFace_mem_relInterior`, `affHull_range_eq_univ_of_finrank_eq`,
  `relInterior_simplex_eq_interior`, `mem_relInterior_simplex_iff_mem_openStdSimplex`,
  `mem_relInterior_simplex_iff_forall_pos`, `relInterior_simplex_tfae`,
  `simplexBarycenter_mem_relInterior`, `simplexBarycenter_mem_interior_fin`,
  `nonempty_interior_simplex_fin`, and `mem_relInterior_oppositeFace_iff_mem_relInterior`.
- Section 4 (`Vertex perturbations`): `exists_delta_isLinearIndependentFamily_of_norm_sub_lt`,
  `exists_delta_linearIndependent_of_norm_sub_lt`,
  `exists_delta_isAffinelyIndependent_of_norm_sub_lt`, `matrixMaxEntryNorm`, `matrixL1OpNorm`,
  `exists_delta_det_gt_half_and_inv_sub_one_lt`,
  `exists_delta_mem_relInterior_perturb_in_affHull`, and `exists_delta_mem_interior_perturb`.
- Intended-domain witnesses: `regularSimplexBarycenter_two_mem_interior`,
  `regularSimplex_barycenter_mem_interior_perturb`, `simplexBarycenter_stdBasis_mem_relInterior`,
  `interior_stdSimplex_eq_empty`, and `stdSimplex_barycenter_mem_relInterior_perturb`.

## Source correspondence

- `\label{jul31l1}` (Proposition 6 explicit projection):
  `line_inter_oppositeFace_iff_eq_barycentricProj`.
- `\label{jul23c1}` (Corollary 7 proof-step erratum witness and constructive repair, lines 877–882):
  `cor7_proof_step_counterexample`, `infDist_simplexOppositeFace_le_mul_norm_sub`,
  `pos_coord_of_pos_infDist_simplexOppositeFace`.
- Section 3 (`Relative interior points`, lines 1047–1252):
  - Lines 1049–1057: `relInterior`, `relInterior_def`, `mem_relInterior_iff`, `relInterior_subset`,
    `relInterior_eq_intrinsicInterior`.
  - `\label{aug01c1}` (Corollary 8): `mem_relInterior_of_oppositeFace_mem_relInterior`.
  - `\label{sept09p1}` (Proposition 7): `affHull_range_eq_univ_of_finrank_eq`,
    `relInterior_simplex_eq_interior`.
  - `\label{jul21p3}` (Proposition 8): `pos_infDist_iff_exists_pos_le_norm_sub`,
    `mem_relInterior_simplex_iff_mem_openStdSimplex`, `mem_relInterior_simplex_iff_forall_pos`,
    `relInterior_simplex_tfae`.
  - `\label{jul24c1}` (Corollary 9): `simplexBarycenter_mem_relInterior`.
  - `\label{sept09c1}` (Corollary 10): `simplexBarycenter_mem_interior_fin`,
    `nonempty_interior_simplex_fin`.
  - `\label{sept10c1}` (Corollary 11): `mem_relInterior_oppositeFace_iff_mem_relInterior`.
- Section 4 (`Vertex perturbations`, lines 1254–1486):
  - `\label{apr28l2}` (Lemma 7): `exists_delta_isLinearIndependentFamily_of_norm_sub_lt`,
    `exists_delta_linearIndependent_of_norm_sub_lt`.
  - `\label{sept04c1}` (Corollary 12): `exists_delta_isAffinelyIndependent_of_norm_sub_lt`.
  - Lines 1328–1342 (Matrix norms): `matrixMaxEntryNorm`, `matrixL1OpNorm`,
    `l1Norm_mulVec_le_matrixL1OpNorm`, `matrixL1OpNorm_le_card_mul_matrixMaxEntryNorm`,
    `exists_pos_matrixL1OpNorm_le_mul_matrixMaxEntryNorm`.
  - `\label{sept12l1}` (Lemma 8): `exists_delta_det_gt_half_and_inv_sub_one_lt`.
  - `\label{sept13t1}`, `\label{B-1}` (Theorem 9):
    `exists_delta_mem_relInterior_perturb_in_affHull`.
  - `\label{sept16c1}` (Corollary 13): `exists_delta_mem_interior_perturb`.

## Formalization Notes

In the proof of `\label{jul23c1}` (lines 877–882 of `arXiv:2509.20633`), the converse step
asserts $0 < \|x - \sum_{k=1}^n \lambda_k a_k\| = \lambda_{n+1} \|a_{n+1}\|$. In general
$\sum_{k=1}^n \lambda_k a_k$ need not lie in $F$, and when $a_{n+1} = 0$ both quantities vanish
even though $\rho(x, F) > 0$ (`cor7_proof_step_counterexample`). The statement itself remains valid
and admits a direct constructive bound via
$y = \sum_{k=1}^n \lambda_k a_k + \lambda_{n+1} a_1 \in F$
(`infDist_simplexOppositeFace_le_mul_norm_sub`).
-/

@[expose] public section

noncomputable section

open Finset Function Metric Set
open scoped Matrix

namespace Papers.arxiv_2509_20633

/-! ### Complements to Section 2: Explicit Projection and Corollary 7 Repair -/

section Section2Complements

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Explicit characterization of the unique intersection point of the ray from the last vertex
through $c = \sum \lambda_k a_k$ with the opposite face $F$. -/
theorem line_inter_oppositeFace_iff_eq_barycentricProj {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast_lt : l (Fin.last n) < 1) :
    let F := simplexOppositeFace a (Fin.last n)
    let c := ∑ k, l k • a k
    let b := ∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc
    ∀ y : X, ((∃ t : ℝ, y = a (Fin.last n) + t • (c - a (Fin.last n))) ∧ y ∈ F) ↔ y = b := by
  intro F c b y
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have h1l_pos : 0 < 1 - l (Fin.last n) := sub_pos.mpr hlast_lt
  have hcast : ∑ k : Fin n, l k.castSucc = 1 - l (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hl1; linarith
  have hb_line : b = a (Fin.last n) + (1 / (1 - l (Fin.last n))) • (c - a (Fin.last n)) := by
    have hc_eq :
        c = l (Fin.last n) • a (Fin.last n) + ∑ k : Fin n, l k.castSucc • a k.castSucc := by
      dsimp [c]; rw [Fin.sum_univ_castSucc, add_comm]
    rw [show a (Fin.last n) + (1 / (1 - l (Fin.last n))) • (c - a (Fin.last n)) =
        (1 - 1 / (1 - l (Fin.last n))) • a (Fin.last n) + (1 / (1 - l (Fin.last n))) • c from by
      module, hc_eq, smul_add, smul_smul, ← add_assoc, ← add_smul, Finset.smul_sum]
    rw [show (1 - 1 / (1 - l (Fin.last n)) + 1 / (1 - l (Fin.last n)) * l (Fin.last n)) = 0 from
      by field_simp [h1l_pos.ne']; ring, zero_smul, zero_add]
    symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  have hbF : b ∈ F := by
    dsimp [b, F]; rw [simplexOppositeFace_def, convHull_eq_convexHull]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ div_nonneg (hl0 k.castSucc) h1l_pos.le)
      (by rw [← Finset.sum_div, hcast, div_self h1l_pos.ne']) fun k _ ↦
        subset_convexHull ℝ _ ⟨k.castSucc, Fin.castSucc_ne_last k, rfl⟩
  have hb_prop : (∃ t : ℝ, b = a (Fin.last n) + t • (c - a (Fin.last n))) ∧ b ∈ F :=
    ⟨⟨1 / (1 - l (Fin.last n)), hb_line⟩, hbF⟩
  obtain ⟨y₀, _, hy₀_uniq⟩ := existsUnique_line_inter_oppositeFace ha hl hlast_lt
  exact ⟨fun hy ↦ (hy₀_uniq y hy).trans (hy₀_uniq b hb_prop).symm, fun hy ↦ hy ▸ hb_prop⟩

/-- Counterexample witnessing that the intermediate inequality
$0 < \|x - \sum_{k=1}^n \lambda_k a_k\| = \lambda_{n+1} \|a_{n+1}\|$ fails when $a_{n+1} = 0$,
even though the point $x$ has positive distance to the opposite face. -/
theorem cor7_proof_step_counterexample :
    let a : Fin 2 → ℝ := ![(1 : ℝ), 0]
    let l : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    IsAffinelyIndependent a ∧ l ∈ stdSimplex 1 ∧
      0 < Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a (Fin.last 1)) ∧
      ‖(∑ k, l k • a k) - ∑ k : Fin 1, l k.castSucc • a k.castSucc‖ = 0 ∧
      l (Fin.last 1) * ‖a (Fin.last 1)‖ = 0 := by
  intro a l
  have ha : IsAffinelyIndependent a := by
    rw [isAffinelyIndependent_def, Fintype.linearIndependent_iff]
    intro c hc i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [a] using hc
  have hl : l ∈ stdSimplex 1 := by
    rw [mem_stdSimplex_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [l], by simp [Fin.sum_univ_two, l]; norm_num⟩
  have hdist : 0 < Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a (Fin.last 1)) :=
    (pos_infDist_simplexOppositeFace_iff Nat.one_pos ha (Fin.last 1) hl).mpr (by norm_num [l])
  refine ⟨ha, hl, hdist, ?_, ?_⟩
  · simp [Fin.sum_univ_two, a, l]
  · simp [a]

/-- Constructive repair for the converse distance bound to an opposite facet: replacing
$\sum_{k=1}^n \lambda_k a_k$ by $y = \sum_{k=1}^n \lambda_k a_k + \lambda_{n+1} a_1 \in F$
yields $\rho(x, F) \le \lambda_{n+1} \|a_{n+1} - a_1\|$. -/
theorem infDist_simplexOppositeFace_le_mul_norm_sub {n : ℕ} (hn : 0 < n)
    {a : Fin (n + 1) → X} {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n) :
    let y : X := ∑ k : Fin n, l k.castSucc • a k.castSucc + l (Fin.last n) • a 0
    y ∈ simplexOppositeFace a (Fin.last n) ∧
      Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a (Fin.last n)) ≤
        l (Fin.last n) * ‖a (Fin.last n) - a 0‖ := by
  intro y
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have hyF : y ∈ simplexOppositeFace a (Fin.last n) := by
    dsimp [y]
    rw [simplexOppositeFace_def, convHull_eq_convexHull]
    have hsum_cast : (∑ k : Fin n, l k.castSucc) + l (Fin.last n) = 1 := by
      rwa [Fin.sum_univ_castSucc] at hl1
    let w : Fin n → ℝ := fun k ↦ l k.castSucc + if k = ⟨0, hn⟩ then l (Fin.last n) else 0
    have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp [w]; split_ifs <;> linarith [hl0 k.castSucc, hl0 (Fin.last n)]
    have hw1 : ∑ k : Fin n, w k = 1 := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hsum_cast
    have hy_eq : ∑ k : Fin n, l k.castSucc • a k.castSucc + l (Fin.last n) • a 0 =
        ∑ k : Fin n, w k • a k.castSucc := by
      have h0_eq : a (⟨0, hn⟩ : Fin n).castSucc = a 0 := rfl
      simp only [w, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0_eq]
    dsimp [y]
    rw [hy_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hw0 k) hw1 fun k _ ↦
      subset_convexHull ℝ _ ⟨k.castSucc, Fin.castSucc_ne_last k, rfl⟩
  refine ⟨hyF, ?_⟩
  have hdiff : (∑ k, l k • a k) - y = l (Fin.last n) • (a (Fin.last n) - a 0) := by
    dsimp [y]
    rw [Fin.sum_univ_castSucc, smul_sub]
    abel
  calc Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a (Fin.last n))
      ≤ dist (∑ k, l k • a k) y := Metric.infDist_le_dist_of_mem hyF
    _ = ‖(∑ k, l k • a k) - y‖ := dist_eq_norm _ _
    _ = ‖l (Fin.last n) • (a (Fin.last n) - a 0)‖ := by rw [hdiff]
    _ = |l (Fin.last n)| * ‖a (Fin.last n) - a 0‖ := norm_smul _ _
    _ = l (Fin.last n) * ‖a (Fin.last n) - a 0‖ := by rw [abs_of_nonneg (hl0 (Fin.last n))]

/-- Direct constructive deduction of $\lambda_{n+1} > 0$ from $\rho(x, F_{n+1}) > 0$. -/
theorem pos_coord_of_pos_infDist_simplexOppositeFace {n : ℕ} (hn : 0 < n)
    {a : Fin (n + 1) → X} {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hdist : 0 < Metric.infDist (∑ k, l k • a k) (simplexOppositeFace a (Fin.last n))) :
    0 < l (Fin.last n) := by
  have hle := (infDist_simplexOppositeFace_le_mul_norm_sub (a := a) hn hl).2
  have hmul : 0 < l (Fin.last n) * ‖a (Fin.last n) - a 0‖ := lt_of_lt_of_le hdist hle
  exact pos_of_mul_pos_left hmul (norm_nonneg _)

end Section2Complements

/-! ### Section 3: Relative Interior Points -/

section RelativeInterior

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The relative interior $\mathsf{relint}(S)$ of $S \subseteq X$ is the set of points $x \in S$
for which there exists $r > 0$ with $B_X(x, r) \cap \mathsf{aff}(S) \subseteq S$. -/
def relInterior (S : Set X) : Set X :=
  {x ∈ S | ∃ r > 0, Metric.ball x r ∩ affHull S ⊆ S}

/-- Definitional unfolding of `relInterior`. -/
theorem relInterior_def (S : Set X) :
    relInterior S = {x ∈ S | ∃ r > 0, Metric.ball x r ∩ affHull S ⊆ S} := rfl

/-- Membership characterization for `relInterior S`. -/
theorem mem_relInterior_iff {S : Set X} {x : X} :
    x ∈ relInterior S ↔ x ∈ S ∧ ∃ r > 0, Metric.ball x r ∩ affHull S ⊆ S := Iff.rfl

/-- Every relative interior point of `S` belongs to `S`. -/
theorem relInterior_subset {S : Set X} : relInterior S ⊆ S := fun _ hx ↦ hx.1

/-- Equivalence between `relInterior S` and Mathlib's `intrinsicInterior ℝ S`. -/
@[simp] theorem relInterior_eq_intrinsicInterior (S : Set X) :
    relInterior S = intrinsicInterior ℝ S := by
  ext x
  rw [mem_relInterior_iff, mem_intrinsicInterior]
  constructor
  · rintro ⟨hxS, r, hr, hsub⟩
    have hx_span : x ∈ affineSpan ℝ S := by
      rw [← SetLike.mem_coe, ← affHull_eq_affineSpan]; exact subset_affHull hxS
    refine ⟨⟨x, hx_span⟩, (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mpr
      ⟨r, hr, fun z hz ↦ ?_⟩, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at hz
    refine hsub ⟨hz, ?_⟩
    rw [affHull_eq_affineSpan]; exact z.2
  · rintro ⟨y, hy_int, rfl⟩
    obtain ⟨r, hr, hball⟩ := (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mp hy_int
    have hyS : (y : X) ∈ S :=
      interior_subset (s := (((↑) : affineSpan ℝ S → X) ⁻¹' S)) hy_int
    refine ⟨hyS, r, hr, fun z hz ↦ ?_⟩
    have hz_span : z ∈ affineSpan ℝ S := by
      rw [← SetLike.mem_coe, ← affHull_eq_affineSpan]; exact hz.2
    have hmem : (⟨z, hz_span⟩ : affineSpan ℝ S) ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Subtype.dist_eq]; exact hz.1
    exact hball hmem

/-- Pushing relative interior membership from an opposite facet to the full simplex via
barycentric ray projection. -/
theorem mem_relInterior_of_oppositeFace_mem_relInterior {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast_pos : 0 < l (Fin.last n)) (hlast_lt : l (Fin.last n) < 1)
    (hb : (∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc) ∈
      relInterior (simplexOppositeFace a (Fin.last n))) :
    (∑ k, l k • a k) ∈ relInterior (simplex a) := by
  let F := simplexOppositeFace a (Fin.last n)
  let c := ∑ k, l k • a k
  let b := ∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc
  obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
  have hc_mem : c ∈ simplex a := (mem_simplex_iff a).mpr ⟨l, hl0, hl1, rfl⟩
  obtain ⟨_, r, hr, hballF⟩ := mem_relInterior_iff.mp hb
  obtain ⟨δ, hδ, hray⟩ :=
    exists_delta_ray_mem_ball_inter_affHull ha hl hlast_pos hlast_lt hr
  refine mem_relInterior_iff.mpr ⟨hc_mem, δ, hδ, fun x hx ↦ ?_⟩
  have hx_aff : x ∈ affHull (Set.range a) := by
    rw [← affHull_simplex a]; exact hx.2
  obtain ⟨ξ, ⟨hξ1, hx_eq⟩, _⟩ := existsUnique_barycentricCoords_of_mem_affHull ha hx_aff
  have hnorm : ‖∑ k, ξ k • a k - c‖ < δ := by
    rw [← hx_eq, ← dist_eq_norm]; exact hx.1
  obtain ⟨hξ_pos, hξ_lt, hy_mem⟩ := hray ξ hξ1 hnorm
  let y := ∑ k : Fin n, (ξ k.castSucc / (1 - ξ (Fin.last n))) • a k.castSucc
  have hyF : y ∈ F := hballF hy_mem
  have hy_simplex : y ∈ simplex a := simplexOppositeFace_subset_simplex a (Fin.last n) hyF
  have ha_simplex : a (Fin.last n) ∈ simplex a := by
    rw [simplex_eq_convexHull_range]; exact subset_convexHull ℝ _ ⟨Fin.last n, rfl⟩
  have h1ξ_pos : 0 < 1 - ξ (Fin.last n) := sub_pos.mpr hξ_lt
  have hx_conv : x = (1 - ξ (Fin.last n)) • y + ξ (Fin.last n) • a (Fin.last n) := by
    have hy_scaled : (1 - ξ (Fin.last n)) • y = ∑ k : Fin n, ξ k.castSucc • a k.castSucc := by
      dsimp [y]; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ h1ξ_pos.ne']
    rw [hx_eq, Fin.sum_univ_castSucc, hy_scaled]
  rw [hx_conv, simplex_eq_convexHull_range]
  exact (convex_convexHull ℝ (Set.range a))
    (by rwa [← simplex_eq_convexHull_range]) (by rwa [← simplex_eq_convexHull_range])
    h1ξ_pos.le hξ_pos.le (by ring)

/-- If $\dim X = n$ and $a_1, \dots, a_{n+1}$ are affinely independent in $X$, then
$\mathsf{aff}\{a_1, \dots, a_{n+1}\} = X$. -/
theorem affHull_range_eq_univ_of_finrank_eq [FiniteDimensional ℝ X] {n : ℕ}
    (hdim : Module.finrank ℝ X = n) {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) :
    affHull (Set.range a) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  let d : Fin n → X := fun k ↦ a k.castSucc - a (Fin.last n)
  have hd : LinearIndependent ℝ d := (isAffinelyIndependent_def a).mp ha
  have hspan_top : Submodule.span ℝ (Set.range d) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hd, Fintype.card_fin, hdim])
  have hx_mem : x - a (Fin.last n) ∈ Submodule.span ℝ (Set.range d) := by
    rw [hspan_top]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem
  have hx_eq : x = a (Fin.last n) + ∑ k : Fin n, c k • (a k.castSucc - a (Fin.last n)) := by
    have hsum : (c.sum fun k r ↦ r • d k) = ∑ k : Fin n, c k • d k :=
      Finsupp.sum_fintype c (fun k r ↦ r • d k) (fun _ ↦ zero_smul ℝ _)
    rw [← hsum, hc]; abel
  let w : Fin (n + 1) → ℝ := Fin.snoc c (1 - ∑ k : Fin n, c k)
  have hw1 : ∑ k, w k = 1 := by
    rw [Fin.sum_univ_castSucc]; simp [w]
  have hx_comb : x = ∑ k, w k • a k := by
    rw [Fin.sum_univ_castSucc]; simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hx_eq]
    simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    abel
  rw [affHull_eq_affineSpan, SetLike.mem_coe, hx_comb,
    ← Finset.univ.affineCombination_eq_linear_combination a w hw1]
  exact affineCombination_mem_affineSpan hw1 a

/-- When $\dim X = n$, the relative interior of any $n$-simplex in $X$ coincides with its
topological interior. -/
theorem relInterior_simplex_eq_interior [FiniteDimensional ℝ X] {n : ℕ}
    (hdim : Module.finrank ℝ X = n) {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) :
    relInterior (simplex a) = interior (simplex a) := by
  have haff : affHull (simplex a) = Set.univ := by
    rw [affHull_simplex]; exact affHull_range_eq_univ_of_finrank_eq hdim ha
  ext x
  rw [mem_relInterior_iff, haff, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  simp_rw [Set.inter_univ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨r, hr, hsub⟩ ↦ ⟨hsub (Metric.mem_ball_self hr), r, hr, hsub⟩⟩

omit [NormedSpace ℝ X] in
/-- For a nonempty set $F \subseteq X$, $0 < \rho(c, F)$ if and only if $c$ is uniformly bounded
away from $F$. -/
theorem pos_infDist_iff_exists_pos_le_norm_sub {c : X} {F : Set X} (hF : F.Nonempty) :
    0 < Metric.infDist c F ↔ ∃ r > 0, ∀ z ∈ F, r ≤ ‖z - c‖ := by
  constructor
  · intro hpos
    refine ⟨Metric.infDist c F, hpos, fun z hz ↦ ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hz
  · rintro ⟨r, hr, hle⟩
    refine lt_of_lt_of_le hr ((Metric.le_infDist hF).mpr fun z hz ↦ ?_)
    rw [dist_comm, dist_eq_norm]; exact hle z hz

private theorem simplexOppositeFace_last_eq_simplex (n : ℕ) (a : Fin (n + 2) → X) :
    simplexOppositeFace a (Fin.last (n + 1)) = simplex (fun k : Fin (n + 1) ↦ a k.castSucc) := by
  rw [simplexOppositeFace_def, convHull_eq_convexHull, simplex_eq_convexHull_range]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hj
    exact ⟨k, by simp [hk]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.castSucc, Fin.castSucc_ne_last k, rfl⟩

private theorem isAffinelyIndependent_castSucc {n : ℕ} {a : Fin (n + 2) → X}
    (ha : IsAffinelyIndependent a) :
    IsAffinelyIndependent (fun k : Fin (n + 1) ↦ a k.castSucc) := by
  rw [isAffinelyIndependent_iff_affineIndependent] at ha ⊢
  exact ha.comp_embedding Fin.castSuccEmb

private theorem pos_infDist_oppositeFace_of_mem_relInterior {n : ℕ} (hn : 0 < n)
    {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a) {c : X}
    (hc : c ∈ relInterior (simplex a)) (k : Fin (n + 1)) :
    0 < Metric.infDist c (simplexOppositeFace a k) := by
  obtain ⟨_, r, hr, hball⟩ := mem_relInterior_iff.mp hc
  have hF_ne : (simplexOppositeFace a k).Nonempty := by
    have hne : ∃ j : Fin (n + 1), j ≠ k := by
      rcases eq_or_ne (0 : Fin (n + 1)) k with h0 | h0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have : (1 : ℕ) = 0 := congrArg Fin.val (h.trans h0.symm); omega⟩
      · exact ⟨0, h0⟩
    obtain ⟨j, hj⟩ := hne
    rw [simplexOppositeFace_def, convHull_eq_convexHull]
    exact ⟨a j, subset_convexHull ℝ _ ⟨j, hj, rfl⟩⟩
  refine (pos_infDist_iff_exists_pos_le_norm_sub hF_ne).mpr ⟨r / 2, half_pos hr, fun z hz ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨ζ, hζ0, hζ1, hz_eq⟩ :=
    (mem_simplex_iff a).mp (simplexOppositeFace_subset_simplex a k hz)
  have hζk : ζ k = 0 := by
    rw [← mem_simplexOppositeFace_iff_coord_zero ha hζ0 hζ1, ← hz_eq]; exact hz
  let d1 : ℝ := r / (4 * (‖a k - c‖ + 1))
  let d2 : ℝ := (r / 2 - ‖z - c‖) / (2 * (‖z - c‖ + 1))
  have hd1_pos : 0 < d1 := by dsimp [d1]; positivity
  have hd2_pos : 0 < d2 := by dsimp [d2]; exact div_pos (sub_pos.mpr hlt) (by positivity)
  let θ : ℝ := 1 + min d1 d2
  have hθ_gt : 1 < θ := by dsimp [θ]; linarith [lt_min hd1_pos hd2_pos]
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  have hθ1 : (θ - 1) * ‖a k - c‖ < r / 2 := by
    have hle : θ - 1 ≤ d1 := by dsimp [θ]; linarith [min_le_left d1 d2]
    calc (θ - 1) * ‖a k - c‖ ≤ d1 * ‖a k - c‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (r / 4) * (‖a k - c‖ / (‖a k - c‖ + 1)) := by dsimp [d1]; field_simp
      _ ≤ (r / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ < r / 2 := by linarith
  have hθ2 : θ * ‖z - c‖ < r / 2 := by
    have hle : θ - 1 ≤ d2 := by dsimp [θ]; linarith [min_le_right d1 d2]
    have hmul : (θ - 1) * ‖z - c‖ ≤ (r / 2 - ‖z - c‖) / 2 := by
      calc (θ - 1) * ‖z - c‖ ≤ d2 * ‖z - c‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ((r / 2 - ‖z - c‖) / 2) * (‖z - c‖ / (‖z - c‖ + 1)) := by dsimp [d2]; field_simp
        _ ≤ ((r / 2 - ‖z - c‖) / 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [div_le_one (by positivity)]; linarith
        _ = (r / 2 - ‖z - c‖) / 2 := mul_one _
    linarith
  let y : X := (1 - θ) • a k + θ • z
  have hy_ball : y ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hy_sub : y - c = (1 - θ) • (a k - c) + θ • (z - c) := by dsimp [y]; module
    rw [hy_sub]
    calc ‖(1 - θ) • (a k - c) + θ • (z - c)‖
        ≤ ‖(1 - θ) • (a k - c)‖ + ‖θ • (z - c)‖ := norm_add_le _ _
      _ = |1 - θ| * ‖a k - c‖ + |θ| * ‖z - c‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ = (θ - 1) * ‖a k - c‖ + θ * ‖z - c‖ := by
          rw [abs_of_neg (sub_neg.mpr hθ_gt), neg_sub, abs_of_pos hθ_pos]
      _ < r / 2 + r / 2 := add_lt_add hθ1 hθ2
      _ = r := add_halves r
  let ξ : Fin (n + 1) → ℝ := fun j ↦ θ * ζ j + if j = k then 1 - θ else 0
  have hξ1 : ∑ j, ξ j = 1 := by
    simp only [ξ, Finset.sum_add_distrib, ← Finset.mul_sum, hζ1, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hy_xi : y = ∑ j, ξ j • a j := by
    calc y = (1 - θ) • a k + θ • z := rfl
      _ = (1 - θ) • a k + θ • ∑ j, ζ j • a j := by rw [hz_eq]
      _ = (1 - θ) • a k + ∑ j, (θ * ζ j) • a j := by simp only [Finset.smul_sum, smul_smul]
      _ = ∑ j, ξ j • a j := by
          simp only [ξ, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          abel
  have hy_aff : y ∈ affHull (simplex a) := by
    rw [affHull_simplex, affHull_eq_affineSpan, SetLike.mem_coe, hy_xi,
      ← Finset.univ.affineCombination_eq_linear_combination a ξ hξ1]
    exact affineCombination_mem_affineSpan hξ1 a
  have hy_simplex : y ∈ simplex a := hball ⟨hy_ball, hy_aff⟩
  obtain ⟨η, hη0, hη1, hy_eta⟩ := (mem_simplex_iff a).mp hy_simplex
  have hcoords : η = ξ := by_contra fun hne ↦
    sum_smul_ne_of_ne_of_sum_eq_one ha hne hη1 hξ1 (hy_eta.symm.trans hy_xi)
  have hηk : η k = 1 - θ := by
    have := congrFun hcoords k
    simpa [ξ, hζk] using this
  linarith [hη0 k]

/-- Characterization of relative interior membership by strictly positive barycentric
coordinates, for all dimensions $n \ge 0$. -/
theorem mem_relInterior_simplex_iff_mem_openStdSimplex {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n) :
    (∑ k, l k • a k) ∈ relInterior (simplex a) ↔ l ∈ openStdSimplex n := by
  induction n generalizing X with
  | zero =>
    obtain ⟨hl0, hl1⟩ := mem_stdSimplex_iff.mp hl
    have hl0_eq : l 0 = 1 := by simpa using hl1
    have hl_open : l ∈ openStdSimplex 0 :=
      mem_openStdSimplex_iff.mpr ⟨fun k ↦ by
        have hk : k = 0 := Fin.eq_zero k; subst hk; linarith, hl1⟩
    have hc_rel : (∑ k, l k • a k) ∈ relInterior (simplex a) := by
      refine mem_relInterior_iff.mpr ⟨(mem_simplex_iff a).mpr ⟨l, hl0, hl1, rfl⟩, 1, one_pos,
        fun x hx ↦ ?_⟩
      have hx_aff : x ∈ affHull (Set.range a) := by rw [← affHull_simplex a]; exact hx.2
      obtain ⟨ξ, ⟨hξ1, hx_eq⟩, _⟩ := existsUnique_barycentricCoords_of_mem_affHull ha hx_aff
      have hξ0_eq : ξ 0 = 1 := by simpa using hξ1
      exact (mem_simplex_iff a).mpr ⟨ξ, fun k ↦ by
        have hk : k = 0 := Fin.eq_zero k; subst hk; linarith, hξ1, hx_eq⟩
    exact ⟨fun _ ↦ hl_open, fun _ ↦ hc_rel⟩
  | succ m ih =>
    constructor
    · intro hc
      rw [mem_openStdSimplex_iff]
      refine ⟨fun k ↦ ?_, (mem_stdSimplex_iff.mp hl).2⟩
      exact (pos_infDist_simplexOppositeFace_iff (Nat.succ_pos m) ha k hl).mp
        (pos_infDist_oppositeFace_of_mem_relInterior (Nat.succ_pos m) ha hc k)
    · intro hl_open
      obtain ⟨hl_pos, hl1⟩ := mem_openStdSimplex_iff.mp hl_open
      have hlast_pos : 0 < l (Fin.last (m + 1)) := hl_pos (Fin.last (m + 1))
      have hcast_sum : ∑ k : Fin (m + 1), l k.castSucc = 1 - l (Fin.last (m + 1)) := by
        rw [Fin.sum_univ_castSucc] at hl1; linarith
      have hlast_lt : l (Fin.last (m + 1)) < 1 := by
        have hpos0 : 0 < l (0 : Fin (m + 1)).castSucc := hl_pos _
        have hsum_pos : 0 < ∑ k : Fin (m + 1), l k.castSucc := lt_of_lt_of_le hpos0
          (Finset.single_le_sum (fun j _ ↦ (hl_pos j.castSucc).le)
            (Finset.mem_univ (0 : Fin (m + 1))))
        linarith
      have h1l_pos : 0 < 1 - l (Fin.last (m + 1)) := sub_pos.mpr hlast_lt
      let l' : Fin (m + 1) → ℝ := fun k ↦ l k.castSucc / (1 - l (Fin.last (m + 1)))
      have hl'_open : l' ∈ openStdSimplex m := by
        rw [mem_openStdSimplex_iff]
        refine ⟨fun k ↦ div_pos (hl_pos k.castSucc) h1l_pos, ?_⟩
        dsimp [l']; rw [← Finset.sum_div, hcast_sum, div_self h1l_pos.ne']
      have hl'_std : l' ∈ stdSimplex m := (openStdSimplex_def m ▸ hl'_open).1
      let a' : Fin (m + 1) → X := fun k ↦ a k.castSucc
      have hb_rel : (∑ k : Fin (m + 1), l' k • a' k) ∈ relInterior (simplex a') :=
        (ih (isAffinelyIndependent_castSucc ha) hl'_std).mpr hl'_open
      rw [← simplexOppositeFace_last_eq_simplex m a] at hb_rel
      exact mem_relInterior_of_oppositeFace_mem_relInterior ha hl hlast_pos hlast_lt hb_rel

/-- Relative interior membership for $c = \sum \lambda_k a_k$ ($\lambda \in \Delta_n$) is
equivalent to positivity of every barycentric coordinate $\lambda_k$. -/
theorem mem_relInterior_simplex_iff_forall_pos {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n) :
    (∑ k, l k • a k) ∈ relInterior (simplex a) ↔ ∀ k, 0 < l k := by
  rw [mem_relInterior_simplex_iff_mem_openStdSimplex ha hl, mem_openStdSimplex_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, (mem_stdSimplex_iff.mp hl).2⟩⟩

/-- Threefold equivalence characterizing relative interior points of an $n$-simplex for $n \ge 1$:
relative interior membership, positive distance to every opposite facet, and membership in the
open standard simplex $\Delta_n^+$. -/
theorem relInterior_simplex_tfae {n : ℕ} (hn : 0 < n) {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n) :
    let c := ∑ k, l k • a k
    List.TFAE
      [c ∈ relInterior (simplex a),
       ∀ k : Fin (n + 1), 0 < Metric.infDist c (simplexOppositeFace a k),
       l ∈ openStdSimplex n] := by
  intro c
  tfae_have 1 → 2 := fun hc k ↦ pos_infDist_oppositeFace_of_mem_relInterior hn ha hc k
  tfae_have 2 → 3 := by
    intro hdist
    rw [mem_openStdSimplex_iff]
    exact ⟨fun k ↦ (pos_infDist_simplexOppositeFace_iff hn ha k hl).mp (hdist k),
      (mem_stdSimplex_iff.mp hl).2⟩
  tfae_have 3 → 1 := (mem_relInterior_simplex_iff_mem_openStdSimplex ha hl).mpr
  tfae_finish

/-- The barycentre of any simplex is a relative interior point of that simplex. -/
theorem simplexBarycenter_mem_relInterior {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) : simplexBarycenter a ∈ relInterior (simplex a) := by
  rw [simplexBarycenter_def]
  let l : Fin (n + 1) → ℝ := fun _ ↦ 1 / (n + 1 : ℝ)
  have hl_open : l ∈ openStdSimplex n := by
    rw [mem_openStdSimplex_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  have hl_std : l ∈ stdSimplex n := (openStdSimplex_def n ▸ hl_open).1
  exact (mem_relInterior_simplex_iff_mem_openStdSimplex ha hl_std).mpr hl_open

/-- The barycentre of an $n$-simplex in $\mathbb{R}^n$ belongs to its topological interior. -/
theorem simplexBarycenter_mem_interior_fin {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : IsAffinelyIndependent a) : simplexBarycenter a ∈ interior (simplex a) := by
  rw [← relInterior_simplex_eq_interior (Module.finrank_fin_fun ℝ) ha]
  exact simplexBarycenter_mem_relInterior ha

/-- Every $n$-simplex in $\mathbb{R}^n$ has nonempty (inhabited) topological interior. -/
theorem nonempty_interior_simplex_fin {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : IsAffinelyIndependent a) : (interior (simplex a)).Nonempty :=
  ⟨simplexBarycenter a, simplexBarycenter_mem_interior_fin ha⟩

/-- Ray-projection equivalence for relative interiors: $b$ is in the relative interior of the
opposite face $F$ if and only if $c$ is in the relative interior of $\Sigma$. -/
theorem mem_relInterior_oppositeFace_iff_mem_relInterior {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {l : Fin (n + 1) → ℝ} (hl : l ∈ stdSimplex n)
    (hlast_pos : 0 < l (Fin.last n)) (hlast_lt : l (Fin.last n) < 1) :
    (∑ k : Fin n, (l k.castSucc / (1 - l (Fin.last n))) • a k.castSucc) ∈
      relInterior (simplexOppositeFace a (Fin.last n)) ↔
      (∑ k, l k • a k) ∈ relInterior (simplex a) := by
  constructor
  · exact mem_relInterior_of_oppositeFace_mem_relInterior ha hl hlast_pos hlast_lt
  · intro hc
    obtain ⟨hl_pos, hl1⟩ :=
      mem_openStdSimplex_iff.mp ((mem_relInterior_simplex_iff_mem_openStdSimplex ha hl).mp hc)
    rcases n with _ | m
    · exfalso; have : l (Fin.last 0) = 1 := by simpa using hl1
      linarith
    · have h1l_pos : 0 < 1 - l (Fin.last (m + 1)) := sub_pos.mpr hlast_lt
      have hcast_sum : ∑ k : Fin (m + 1), l k.castSucc = 1 - l (Fin.last (m + 1)) := by
        rw [Fin.sum_univ_castSucc] at hl1; linarith
      let l' : Fin (m + 1) → ℝ := fun k ↦ l k.castSucc / (1 - l (Fin.last (m + 1)))
      have hl'_open : l' ∈ openStdSimplex m := by
        rw [mem_openStdSimplex_iff]
        refine ⟨fun k ↦ div_pos (hl_pos k.castSucc) h1l_pos, ?_⟩
        dsimp [l']; rw [← Finset.sum_div, hcast_sum, div_self h1l_pos.ne']
      have hl'_std : l' ∈ stdSimplex m := (openStdSimplex_def m ▸ hl'_open).1
      rw [simplexOppositeFace_last_eq_simplex m a]
      exact (mem_relInterior_simplex_iff_mem_openStdSimplex
        (isAffinelyIndependent_castSucc ha) hl'_std).mpr hl'_open

end RelativeInterior

/-! ### Section 4: Vertex Perturbations -/

section VertexPerturbations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Small perturbations preserve `IsLinearIndependentFamily`. -/
theorem exists_delta_isLinearIndependentFamily_of_norm_sub_lt {n : ℕ} {x : Fin n → X}
    (hx : IsLinearIndependentFamily x) :
    ∃ δ > 0, ∀ y : Fin n → X, (∀ k, ‖x k - y k‖ < δ) → IsLinearIndependentFamily y := by
  have hx_lin : LinearIndependent ℝ x :=
    (isLinearIndependentFamily_iff_linearIndependent x).mp hx
  let u : (Fin n → ℝ) →ₗ[ℝ] X :=
    { toFun := fun l ↦ ∑ k : Fin n, l k • x k
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hu_ker : LinearMap.ker u = ⊥ := LinearMap.ker_eq_bot.mpr (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl; ext k; exact Fintype.linearIndependent_iff.mp hx_lin l hl k)
  obtain ⟨K, _, hK⟩ := u.exists_antilipschitzWith hu_ker
  let M : ℝ := max ((n : ℝ) * (K : ℝ)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := 1 / M
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le : ∀ l : Fin n → ℝ, c * l1Norm l ≤ ‖u l‖ := fun l ↦ by
    have hl_norm : ‖l‖ ≤ (K : ℝ) * ‖u l‖ := by simpa [dist_zero_right] using hK.le_mul_dist l 0
    have hl1_le : l1Norm l ≤ M * ‖u l‖ := by
      calc l1Norm l ≤ (n : ℝ) * ‖l‖ := l1Norm_le_card_mul_norm l
        _ ≤ (n : ℝ) * ((K : ℝ) * ‖u l‖) := by gcongr
        _ = ((n : ℝ) * (K : ℝ)) * ‖u l‖ := (mul_assoc _ _ _).symm
        _ ≤ M * ‖u l‖ := by gcongr; exact le_max_left _ _
    dsimp [c]; rw [one_div, inv_mul_le_iff₀ hM_pos]; exact hl1_le
  refine ⟨c / 2, half_pos hc_pos, fun y hy ↦ ?_⟩
  rw [isLinearIndependentFamily_def]
  intro l hl_pos
  have hdiff_le : ‖∑ k : Fin n, l k • (x k - y k)‖ ≤ (c / 2) * l1Norm l := by
    calc ‖∑ k : Fin n, l k • (x k - y k)‖
        ≤ ∑ k : Fin n, ‖l k • (x k - y k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, |l k| * ‖x k - y k‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin n, |l k| * (c / 2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy k).le (abs_nonneg _)
      _ = (c / 2) * l1Norm l := by rw [← Finset.sum_mul, mul_comm, l1Norm_def]
  have htri : ‖u l‖ ≤ ‖∑ k : Fin n, l k • y k‖ + ‖∑ k : Fin n, l k • (x k - y k)‖ := by
    have heq : u l = (∑ k : Fin n, l k • y k) + ∑ k : Fin n, l k • (x k - y k) := by
      simp only [u, smul_sub, Finset.sum_sub_distrib]; abel
    rw [heq]; exact norm_add_le _ _
  have hl1_pos : 0 < l1Norm l := by rwa [l1Norm_def]
  have hpos : 0 < (c / 2) * l1Norm l := mul_pos (half_pos hc_pos) hl1_pos
  linarith [hc_le l]

/-- Small perturbations preserve Mathlib's `LinearIndependent ℝ`. -/
theorem exists_delta_linearIndependent_of_norm_sub_lt {n : ℕ} {x : Fin n → X}
    (hx : LinearIndependent ℝ x) :
    ∃ δ > 0, ∀ y : Fin n → X, (∀ k, ‖x k - y k‖ < δ) → LinearIndependent ℝ y := by
  obtain ⟨δ, hδ, hy⟩ := exists_delta_isLinearIndependentFamily_of_norm_sub_lt
    ((isLinearIndependentFamily_iff_linearIndependent x).mpr hx)
  exact ⟨δ, hδ, fun y hy_norm ↦
    (isLinearIndependentFamily_iff_linearIndependent y).mp (hy y hy_norm)⟩

/-- Small vertex perturbations preserve affine independence (`IsAffinelyIndependent`). -/
theorem exists_delta_isAffinelyIndependent_of_norm_sub_lt {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) :
    ∃ δ > 0, ∀ x : Fin (n + 1) → X, (∀ k, ‖a k - x k‖ < δ) → IsAffinelyIndependent x := by
  obtain ⟨δ, hδ, hy⟩ :=
    exists_delta_linearIndependent_of_norm_sub_lt ((isAffinelyIndependent_def a).mp ha)
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  rw [isAffinelyIndependent_def]
  refine hy (fun k : Fin n ↦ x k.castSucc - x (Fin.last n)) fun k ↦ ?_
  calc ‖(a k.castSucc - a (Fin.last n)) - (x k.castSucc - x (Fin.last n))‖
      = ‖(a k.castSucc - x k.castSucc) - (a (Fin.last n) - x (Fin.last n))‖ := by
        congr 1; abel
    _ ≤ ‖a k.castSucc - x k.castSucc‖ + ‖a (Fin.last n) - x (Fin.last n)‖ := norm_sub_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hx k.castSucc) (hx (Fin.last n))
    _ = δ := add_halves δ

/-! #### Matrix norms and continuity of matrix inversion -/

/-- The entrywise max-abs norm $\|A\|_1 = \max_{i,j} |A_{ij}|$ on $n \times n$ real matrices. -/
def matrixMaxEntryNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty then
    Finset.univ.sup' h (fun p ↦ |A p.1 p.2|)
  else 0

/-- Definitional unfolding of `matrixMaxEntryNorm`. -/
theorem matrixMaxEntryNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixMaxEntryNorm A =
      if h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty then
        Finset.univ.sup' h (fun p ↦ |A p.1 p.2|)
      else 0 := rfl

/-- Nonnegativity of `matrixMaxEntryNorm A`. -/
theorem matrixMaxEntryNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixMaxEntryNorm A := by
  rw [matrixMaxEntryNorm_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (abs_nonneg (A p.1 p.2))
      (Finset.le_sup' (fun q : Fin n × Fin n ↦ |A q.1 q.2|) hp)
  · exact le_rfl

/-- The entrywise max-abs norm of the zero matrix is `0`. -/
@[simp] theorem matrixMaxEntryNorm_zero (n : ℕ) :
    matrixMaxEntryNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [matrixMaxEntryNorm_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · exact Finset.sup'_le h _ fun p _ ↦ by simp
    · obtain ⟨p, hp⟩ := h
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun q : Fin n × Fin n ↦ |(0 : Matrix _ _ ℝ) q.1 q.2|) hp)
  · rfl

/-- Every entry magnitude $|A_{ij}|$ is bounded above by `matrixMaxEntryNorm A`. -/
theorem abs_apply_le_matrixMaxEntryNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ matrixMaxEntryNorm A := by
  rw [matrixMaxEntryNorm_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun q : Fin n × Fin n ↦ |A q.1 q.2|) (Finset.mem_univ (i, j))
  · exact absurd ⟨(i, j), Finset.mem_univ _⟩ hne

/-- For `0 ≤ r`, `matrixMaxEntryNorm A ≤ r` holds if and only if every entry satisfies
`|A i j| ≤ r`. -/
theorem matrixMaxEntryNorm_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 ≤ r) :
    matrixMaxEntryNorm A ≤ r ↔ ∀ i j, |A i j| ≤ r := by
  constructor
  · intro h i j; exact (abs_apply_le_matrixMaxEntryNorm A i j).trans h
  · intro h
    rw [matrixMaxEntryNorm_def]
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun p _ ↦ h p.1 p.2
    · exact hr

/-- For `0 < δ`, `matrixMaxEntryNorm A < δ` holds if and only if every entry satisfies
`|A i j| < δ`. -/
theorem matrixMaxEntryNorm_lt_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 < δ) :
    matrixMaxEntryNorm A < δ ↔ ∀ i j, |A i j| < δ := by
  constructor
  · intro h i j; exact lt_of_le_of_lt (abs_apply_le_matrixMaxEntryNorm A i j) h
  · intro h
    rw [matrixMaxEntryNorm_def]
    split_ifs with hne
    · exact (Finset.sup'_lt_iff hne).mpr fun p _ ↦ h p.1 p.2
    · exact hδ

/-- Triangle inequality for `matrixMaxEntryNorm`. -/
theorem matrixMaxEntryNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixMaxEntryNorm (A + B) ≤ matrixMaxEntryNorm A + matrixMaxEntryNorm B := by
  rw [matrixMaxEntryNorm_le_iff
    (add_nonneg (matrixMaxEntryNorm_nonneg A) (matrixMaxEntryNorm_nonneg B))]
  intro i j
  calc |(A + B) i j| = |A i j + B i j| := rfl
    _ ≤ |A i j| + |B i j| := abs_add_le _ _
    _ ≤ matrixMaxEntryNorm A + matrixMaxEntryNorm B :=
        add_le_add (abs_apply_le_matrixMaxEntryNorm A i j) (abs_apply_le_matrixMaxEntryNorm B i j)

/-- Continuity of `matrixMaxEntryNorm` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem continuous_matrixMaxEntryNorm (n : ℕ) :
    Continuous (matrixMaxEntryNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  rw [Metric.continuous_iff']
  intro A ε hε
  have hball : {B : Matrix (Fin n) (Fin n) ℝ | ∀ i j, |B i j - A i j| < ε} ∈ nhds A := by
    have heq : {B : Matrix (Fin n) (Fin n) ℝ | ∀ i j, |B i j - A i j| < ε} =
        ⋂ i : Fin n, ⋂ j : Fin n, {B : Matrix (Fin n) (Fin n) ℝ | |B i j - A i j| < ε} := by
      ext B; simp
    rw [heq]
    refine Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun j ↦ ?_
    have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) :=
      continuous_id.matrix_elem i j
    exact hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (A i j) hε)
  refine Filter.mem_of_superset hball fun B hB ↦ ?_
  have hBA : matrixMaxEntryNorm (B - A) < ε := (matrixMaxEntryNorm_lt_iff hε).mpr hB
  have hAB : matrixMaxEntryNorm (A - B) < ε := by
    refine (matrixMaxEntryNorm_lt_iff hε).mpr fun i j ↦ ?_
    simpa [abs_sub_comm] using hB i j
  have h1 : matrixMaxEntryNorm B ≤ matrixMaxEntryNorm A + matrixMaxEntryNorm (B - A) := by
    simpa [add_comm, sub_add_cancel] using matrixMaxEntryNorm_add_le A (B - A)
  have h2 : matrixMaxEntryNorm A ≤ matrixMaxEntryNorm B + matrixMaxEntryNorm (A - B) := by
    simpa [add_comm, sub_add_cancel] using matrixMaxEntryNorm_add_le B (A - B)
  change dist (matrixMaxEntryNorm B) (matrixMaxEntryNorm A) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The $\ell^1$ operator norm $\|A\|_0 = \sup\{\|A\lambda\|_1 : \|\lambda\|_1 \le 1\}$ on
$n \times n$ real matrices. -/
def matrixL1OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ l : Fin n → ℝ, l1Norm l ≤ 1 ∧ r = l1Norm (A *ᵥ l)}

/-- Definitional unfolding of `matrixL1OpNorm`. -/
theorem matrixL1OpNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixL1OpNorm A = sSup {r : ℝ | ∃ l : Fin n → ℝ, l1Norm l ≤ 1 ∧ r = l1Norm (A *ᵥ l)} := rfl

private theorem l1Norm_mulVec_le_card_mul_matrixMaxEntryNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) :
    l1Norm (A *ᵥ l) ≤ ((n : ℝ) * matrixMaxEntryNorm A) * l1Norm l := by
  rw [l1Norm_def]
  calc ∑ i : Fin n, |(A *ᵥ l) i|
      = ∑ i : Fin n, |∑ j : Fin n, A i j * l j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * l j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, |A i j| * |l j| := by simp [abs_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, matrixMaxEntryNorm A * |l j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_matrixMaxEntryNorm A i j) (abs_nonneg _)
    _ = ∑ _i : Fin n, matrixMaxEntryNorm A * l1Norm l := by simp [← Finset.mul_sum, l1Norm_def]
    _ = ((n : ℝ) * matrixMaxEntryNorm A) * l1Norm l := by simp [mul_assoc]

private theorem matrixL1OpNorm_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ l : Fin n → ℝ, l1Norm l ≤ 1 ∧ r = l1Norm (A *ᵥ l)} := by
  refine ⟨(n : ℝ) * matrixMaxEntryNorm A, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  have h1 := l1Norm_mulVec_le_card_mul_matrixMaxEntryNorm A l
  have hnonneg : 0 ≤ (n : ℝ) * matrixMaxEntryNorm A :=
    mul_nonneg (Nat.cast_nonneg n) (matrixMaxEntryNorm_nonneg A)
  calc l1Norm (A *ᵥ l) ≤ ((n : ℝ) * matrixMaxEntryNorm A) * l1Norm l := h1
    _ ≤ ((n : ℝ) * matrixMaxEntryNorm A) * 1 := mul_le_mul_of_nonneg_left hl hnonneg
    _ = (n : ℝ) * matrixMaxEntryNorm A := mul_one _

private theorem matrixL1OpNorm_nonempty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    {r : ℝ | ∃ l : Fin n → ℝ, l1Norm l ≤ 1 ∧ r = l1Norm (A *ᵥ l)}.Nonempty :=
  ⟨0, 0, by simp [l1Norm_zero], by simp [l1Norm_zero]⟩

/-- Nonnegativity of `matrixL1OpNorm A`. -/
theorem matrixL1OpNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixL1OpNorm A := by
  rw [matrixL1OpNorm_def]
  exact le_csSup (matrixL1OpNorm_bddAbove A) ⟨0, by simp [l1Norm_zero], by simp [l1Norm_zero]⟩

/-- Operator-norm bound `l1Norm (A *ᵥ l) ≤ matrixL1OpNorm A * l1Norm l` for all vectors `l`. -/
theorem l1Norm_mulVec_le_matrixL1OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) :
    l1Norm (A *ᵥ l) ≤ matrixL1OpNorm A * l1Norm l := by
  rcases eq_or_ne l 0 with rfl | hl_ne
  · simp [l1Norm_zero]
  · have hl_pos : 0 < l1Norm l := lt_of_le_of_ne (l1Norm_nonneg l)
      (fun h ↦ hl_ne (l1Norm_eq_zero.mp h.symm))
    let l' : Fin n → ℝ := (l1Norm l)⁻¹ • l
    have hl'_norm : l1Norm l' = 1 := by
      dsimp [l']; rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hl_pos), inv_mul_cancel₀ hl_pos.ne']
    have hmem : l1Norm (A *ᵥ l') ∈
        {r : ℝ | ∃ μ : Fin n → ℝ, l1Norm μ ≤ 1 ∧ r = l1Norm (A *ᵥ μ)} :=
      ⟨l', hl'_norm.le, rfl⟩
    have hle : l1Norm (A *ᵥ l') ≤ matrixL1OpNorm A := by
      rw [matrixL1OpNorm_def]; exact le_csSup (matrixL1OpNorm_bddAbove A) hmem
    have hscale : l1Norm (A *ᵥ l') = (l1Norm l)⁻¹ * l1Norm (A *ᵥ l) := by
      dsimp [l']; rw [Matrix.mulVec_smul, l1Norm_smul, abs_of_pos (inv_pos.mpr hl_pos)]
    rw [hscale, inv_mul_le_iff₀ hl_pos] at hle
    rwa [mul_comm]

/-- Upper bound on `matrixL1OpNorm A` in terms of `n` and `matrixMaxEntryNorm A`. -/
theorem matrixL1OpNorm_le_card_mul_matrixMaxEntryNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixL1OpNorm A ≤ (n : ℝ) * matrixMaxEntryNorm A := by
  rw [matrixL1OpNorm_def]
  refine csSup_le (matrixL1OpNorm_nonempty A) ?_
  rintro _ ⟨l, hl, rfl⟩
  have hnonneg : 0 ≤ (n : ℝ) * matrixMaxEntryNorm A :=
    mul_nonneg (Nat.cast_nonneg n) (matrixMaxEntryNorm_nonneg A)
  calc l1Norm (A *ᵥ l) ≤ ((n : ℝ) * matrixMaxEntryNorm A) * l1Norm l :=
        l1Norm_mulVec_le_card_mul_matrixMaxEntryNorm A l
    _ ≤ ((n : ℝ) * matrixMaxEntryNorm A) * 1 := mul_le_mul_of_nonneg_left hl hnonneg
    _ = (n : ℝ) * matrixMaxEntryNorm A := mul_one _

/-- Existence of a strictly positive constant `κ > 0` bounding `matrixL1OpNorm A` by
`κ * matrixMaxEntryNorm A` uniformly over $n \times n$ real matrices `A` (including `n = 0`). -/
theorem exists_pos_matrixL1OpNorm_le_mul_matrixMaxEntryNorm (n : ℕ) :
    ∃ κ > 0, ∀ A : Matrix (Fin n) (Fin n) ℝ, matrixL1OpNorm A ≤ κ * matrixMaxEntryNorm A := by
  refine ⟨(n : ℝ) + 1, by positivity, fun A ↦ ?_⟩
  calc matrixL1OpNorm A ≤ (n : ℝ) * matrixMaxEntryNorm A :=
        matrixL1OpNorm_le_card_mul_matrixMaxEntryNorm A
    _ ≤ ((n : ℝ) + 1) * matrixMaxEntryNorm A :=
        mul_le_mul_of_nonneg_right (by linarith) (matrixMaxEntryNorm_nonneg A)

/-- Matrices sufficiently close to the identity in max-entry norm have determinant $> 1/2$ and
inverse arbitrarily close to the identity. -/
theorem exists_delta_det_gt_half_and_inv_sub_one_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      matrixMaxEntryNorm (A - 1) < δ →
      (1 / 2 : ℝ) < A.det ∧ matrixMaxEntryNorm (A⁻¹ - 1) < ε := by
  have hdet_nhd : {A : Matrix (Fin n) (Fin n) ℝ | (1 / 2 : ℝ) < A.det} ∈
      nhds (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hcont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
      continuous_id.matrix_det
    exact hcont.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by rw [Matrix.det_one]; norm_num))
  have hinv_cont : ContinuousAt Inv.inv (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine continuousAt_matrix_inv (1 : Matrix (Fin n) (Fin n) ℝ) ?_
    rw [Matrix.det_one]
    exact NormedRing.inverse_continuousAt (1 : ℝˣ)
  have hinv_ball : {B : Matrix (Fin n) (Fin n) ℝ | matrixMaxEntryNorm (B - 1) < ε} ∈
      nhds (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ ↦ matrixMaxEntryNorm (B - 1)) :=
      (continuous_matrixMaxEntryNorm n).comp (continuous_id.sub continuous_const)
    have h0 : matrixMaxEntryNorm ((1 : Matrix (Fin n) (Fin n) ℝ) - 1) < ε := by
      simpa [sub_self] using hε
    exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
  have hinv_nhd : {A : Matrix (Fin n) (Fin n) ℝ | matrixMaxEntryNorm (A⁻¹ - 1) < ε} ∈
      nhds (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h1_inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (by simp)
    have hinv_ball' : {B : Matrix (Fin n) (Fin n) ℝ | matrixMaxEntryNorm (B - 1) < ε} ∈
        nhds ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) := by
      rwa [h1_inv]
    exact hinv_cont.preimage_mem_nhds hinv_ball'
  have hboth : {A : Matrix (Fin n) (Fin n) ℝ |
      (1 / 2 : ℝ) < A.det ∧ matrixMaxEntryNorm (A⁻¹ - 1) < ε} ∈
      nhds (1 : Matrix (Fin n) (Fin n) ℝ) := Filter.inter_mem hdet_nhd hinv_nhd
  let I : Fin n → Fin n → ℝ := (1 : Matrix (Fin n) (Fin n) ℝ)
  change {A : Fin n → Fin n → ℝ |
    (1 / 2 : ℝ) < (Matrix.of A).det ∧ matrixMaxEntryNorm ((Matrix.of A)⁻¹ - 1) < ε} ∈ nhds I
    at hboth
  rw [Metric.mem_nhds_iff] at hboth
  obtain ⟨δ, hδ_pos, hball⟩ := hboth
  refine ⟨δ, hδ_pos, fun A hA ↦ ?_⟩
  have hmem : Matrix.of.symm A ∈ Metric.ball I δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    rw [Real.dist_eq]
    exact (matrixMaxEntryNorm_lt_iff hδ_pos).mp hA i j
  exact hball hmem

/-! #### Main vertex-perturbation results -/

/-- Stability of relative interior membership under small vertex perturbations inside the affine
hull of the original simplex. -/
theorem exists_delta_mem_relInterior_perturb_in_affHull {n : ℕ} {a : Fin (n + 1) → X}
    (ha : IsAffinelyIndependent a) {c : X} (hc : c ∈ relInterior (simplex a)) :
    ∃ δ > 0, ∀ x : Fin (n + 1) → X,
      (∀ k, x k ∈ affHull (Set.range a)) → (∀ k, ‖x k - a k‖ < δ) →
      IsAffinelyIndependent x ∧ c ∈ relInterior (simplex x) := by
  classical
  obtain ⟨δ₁_raw, hδ₁_raw, hδ₁_indep⟩ := exists_delta_isAffinelyIndependent_of_norm_sub_lt ha
  let δ₁ : ℝ := min δ₁_raw (1 / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_raw (by norm_num)
  obtain ⟨l, hl0, hl1, hc_eq⟩ := (mem_simplex_iff a).mp (relInterior_subset hc)
  have hl_std : l ∈ stdSimplex n := mem_stdSimplex_iff.mpr ⟨hl0, hl1⟩
  have hl_open : l ∈ openStdSimplex n :=
    (mem_relInterior_simplex_iff_mem_openStdSimplex ha hl_std).mp (hc_eq ▸ hc)
  obtain ⟨hl_pos, _⟩ := mem_openStdSimplex_iff.mp hl_open
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty l
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hl_pos k
  have hm_le : ∀ k, m ≤ l k := fun k ↦ Finset.inf'_le l (Finset.mem_univ k)
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_matrixL1OpNorm_le_mul_matrixMaxEntryNorm (n + 1)
  have hmκ_pos : 0 < m / (2 * κ) := by positivity
  obtain ⟨δ₂_raw, hδ₂_raw, hδ₂_mat⟩ := exists_delta_det_gt_half_and_inv_sub_one_lt (n + 1) hmκ_pos
  let δ₂ : ℝ := min δ₂_raw δ₁
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₂_raw hδ₁_pos
  obtain ⟨δ_raw, hδ_raw, hδ_l1, _⟩ := exists_delta_l1Norm_and_norm_sub ha hδ₂_pos
  let δ : ℝ := min δ_raw δ₁
  have hδ_pos : 0 < δ := lt_min hδ_raw hδ₁_pos
  refine ⟨δ, hδ_pos, fun x hx_aff hx_norm ↦ ?_⟩
  have hx_indep : IsAffinelyIndependent x := hδ₁_indep x fun k ↦ by
    rw [norm_sub_rev]
    exact lt_of_lt_of_le (hx_norm k) ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨hx_indep, ?_⟩
  have hcoords : ∀ k : Fin (n + 1), ∃ ξ : Fin (n + 1) → ℝ,
      (∑ j, ξ j = 1) ∧ x k = ∑ j, ξ j • a j :=
    fun k ↦ (existsUnique_barycentricCoords_of_mem_affHull ha (hx_aff k)).exists
  choose ξ hξ_sum hx_eq using hcoords
  let e : Fin (n + 1) → Fin (n + 1) → ℝ := fun k j ↦ if j = k then 1 else 0
  have hξ_close : ∀ k j : Fin (n + 1), |ξ k j - e k j| < δ₂ := fun k j ↦ by
    have he_sum : ∑ i, e k i = 1 := by simp [e]
    have he_eq : a k = ∑ i, e k i • a i := by simp [e]
    have hdiff_lt : ‖∑ i, ξ k i • a i - ∑ i, e k i • a i‖ < δ_raw := by
      rw [← hx_eq k, ← he_eq]
      exact lt_of_lt_of_le (hx_norm k) (min_le_left _ _)
    have hsum_lt := hδ_l1 (ξ k) (e k) (hξ_sum k) he_sum hdiff_lt
    exact lt_of_le_of_lt
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ k i - e k i)) (Finset.mem_univ j)) hsum_lt
  let Ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of ξ
  have hΞT_norm : matrixMaxEntryNorm (Ξᵀ - 1) < δ₂_raw := by
    refine (matrixMaxEntryNorm_lt_iff hδ₂_raw).mpr fun j k ↦ ?_
    have h1jk : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j k = e k j := by
      simp [Matrix.one_apply, e, eq_comm]
    have hsub : (Ξᵀ - 1) j k = ξ k j - e k j := by
      simp [Ξ, Matrix.sub_apply, h1jk]
    rw [hsub]
    exact lt_of_lt_of_le (hξ_close k j) (min_le_left _ _)
  obtain ⟨hdet_gt, hinv_lt⟩ := hδ₂_mat (Ξᵀ) hΞT_norm
  have hdet_unit : IsUnit (Ξᵀ).det := Ne.isUnit (by linarith)
  have hinv_op : matrixL1OpNorm ((Ξᵀ)⁻¹ - 1) < m / 2 := by
    calc matrixL1OpNorm ((Ξᵀ)⁻¹ - 1) ≤ κ * matrixMaxEntryNorm ((Ξᵀ)⁻¹ - 1) := hκ _
      _ < κ * (m / (2 * κ)) := by gcongr
      _ = m / 2 := by field_simp [hκ_pos.ne']
  let γ : Fin (n + 1) → ℝ := (Ξᵀ)⁻¹ *ᵥ l
  have hΞTγ : Ξᵀ *ᵥ γ = l := by
    dsimp [γ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
  have hγ_eq : ∀ j, ∑ k, γ k * ξ k j = l j := fun j ↦ by
    have := congrFun hΞTγ j
    simpa [Matrix.mulVec, dotProduct, Ξ, mul_comm] using this
  have hc_gamma : c = ∑ k, γ k • x k := by
    calc c = ∑ j, l j • a j := hc_eq
      _ = ∑ j, (∑ k, γ k * ξ k j) • a j := Finset.sum_congr rfl fun j _ ↦ by rw [hγ_eq j]
      _ = ∑ j, ∑ k, (γ k * ξ k j) • a j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
      _ = ∑ k, ∑ j, (γ k * ξ k j) • a j := Finset.sum_comm
      _ = ∑ k, γ k • ∑ j, ξ k j • a j := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
      _ = ∑ k, γ k • x k := Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq k]
  have hγ_sum : ∑ k, γ k = 1 := by
    calc ∑ k, γ k = ∑ k, γ k * ∑ j, ξ k j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hξ_sum k, mul_one]
      _ = ∑ k, ∑ j, γ k * ξ k j := Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j, ∑ k, γ k * ξ k j := Finset.sum_comm
      _ = ∑ j, l j := Finset.sum_congr rfl fun j _ ↦ hγ_eq j
      _ = 1 := hl1
  have hl_l1 : l1Norm l = 1 := by
    rw [l1Norm_def, Finset.sum_congr rfl fun k _ ↦ abs_of_pos (hl_pos k), hl1]
  have hγ_diff_l1 : l1Norm (γ - l) < m / 2 := by
    have hsub_mul : γ - l = ((Ξᵀ)⁻¹ - 1) *ᵥ l := by
      dsimp [γ]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub_mul]
    calc l1Norm (((Ξᵀ)⁻¹ - 1) *ᵥ l)
        ≤ matrixL1OpNorm ((Ξᵀ)⁻¹ - 1) * l1Norm l := l1Norm_mulVec_le_matrixL1OpNorm _ _
      _ = matrixL1OpNorm ((Ξᵀ)⁻¹ - 1) := by rw [hl_l1, mul_one]
      _ < m / 2 := hinv_op
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by
    have hk : |γ k - l k| < m / 2 := by
      have hle : |γ k - l k| ≤ l1Norm (γ - l) := by
        rw [l1Norm_def]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (γ j - l j)) (Finset.mem_univ k)
      exact lt_of_le_of_lt hle hγ_diff_l1
    linarith [(abs_lt.mp hk).1, hm_le k]
  have hγ_open : γ ∈ openStdSimplex n := mem_openStdSimplex_iff.mpr ⟨hγ_pos, hγ_sum⟩
  have hγ_std : γ ∈ stdSimplex n := (openStdSimplex_def n ▸ hγ_open).1
  rw [hc_gamma]
  exact (mem_relInterior_simplex_iff_mem_openStdSimplex hx_indep hγ_std).mpr hγ_open

/-- Stability of interior membership under small unrestricted vertex perturbations in an
$n$-dimensional real normed space (covering in particular $n$-dimensional real Banach spaces). -/
theorem exists_delta_mem_interior_perturb [FiniteDimensional ℝ X] {n : ℕ}
    (hdim : Module.finrank ℝ X = n) {a : Fin (n + 1) → X} (ha : IsAffinelyIndependent a)
    {c : X} (hc : c ∈ interior (simplex a)) :
    ∃ δ > 0, ∀ x : Fin (n + 1) → X, (∀ k, ‖x k - a k‖ < δ) →
      IsAffinelyIndependent x ∧ c ∈ interior (simplex x) := by
  have hc_rel : c ∈ relInterior (simplex a) := by
    rwa [relInterior_simplex_eq_interior hdim ha]
  have haff : affHull (Set.range a) = Set.univ := affHull_range_eq_univ_of_finrank_eq hdim ha
  obtain ⟨δ, hδ, hpert⟩ := exists_delta_mem_relInterior_perturb_in_affHull ha hc_rel
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hx_indep, hc_rel_x⟩ := hpert x (fun k ↦ by rw [haff]; trivial) hx
  refine ⟨hx_indep, ?_⟩
  rwa [← relInterior_simplex_eq_interior hdim hx_indep]

end VertexPerturbations

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on the regular $2$-simplex $\Sigma_2 \subset \mathbb{R}^2$: its barycentre
lies in its topological interior. -/
theorem regularSimplexBarycenter_two_mem_interior :
    regularSimplexBarycenter 2 ∈ interior (regularSimplex 2) := by
  rw [regularSimplex_def, regularSimplexBarycenter_def]
  exact simplexBarycenter_mem_interior_fin (isAffinelyIndependent_regularSimplexVertices (by omega))

/-- Non-vacuity witness for full-dimensional interior perturbation stability on
$\Sigma_2 \subset \mathbb{R}^2$. -/
theorem regularSimplex_barycenter_mem_interior_perturb :
    ∃ δ > 0, ∀ x : Fin 3 → (Fin 2 → ℝ),
      (∀ k, ‖x k - regularSimplexVertices 2 k‖ < δ) →
      IsAffinelyIndependent x ∧ regularSimplexBarycenter 2 ∈ interior (simplex x) :=
  exists_delta_mem_interior_perturb (Module.finrank_fin_fun ℝ)
    (isAffinelyIndependent_regularSimplexVertices (by omega))
    regularSimplexBarycenter_two_mem_interior

/-- Non-vacuity witness on $\Delta_n \subset \mathbb{R}^{n+1}$: the barycentre lies in the
relative interior of $\Delta_n$. -/
theorem simplexBarycenter_stdBasis_mem_relInterior (n : ℕ) :
    simplexBarycenter (stdBasis (n + 1)) ∈ relInterior (stdSimplex n) := by
  rw [stdSimplex_def]
  exact simplexBarycenter_mem_relInterior (isAffinelyIndependent_stdBasis n)

/-- Every standard $n$-simplex $\Delta_n \subset \mathbb{R}^{n+1}$ has empty topological
interior (strictly positive codimension). -/
theorem interior_stdSimplex_eq_empty (n : ℕ) : interior (stdSimplex n) = ∅ := by
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hl
  obtain ⟨r, hr, hball⟩ := (mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff).mp hl
  let l' : Fin (n + 1) → ℝ := l + (r / 2) • stdBasis (n + 1) 0
  have hl'_ball : l' ∈ Metric.ball l r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : l' - l = (r / 2) • stdBasis (n + 1) 0 := by dsimp [l']; abel
    have hnorm_e0 : ‖stdBasis (n + 1) 0‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      simp only [stdBasis_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
    calc ‖l' - l‖ = ‖(r / 2) • stdBasis (n + 1) 0‖ := by rw [hdiff]
      _ = (r / 2) * ‖stdBasis (n + 1) 0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hnorm_e0 (half_pos hr).le
      _ < r := by linarith
  have hl_sum : ∑ k, l k = 1 := (mem_stdSimplex_iff.mp (interior_subset hl)).2
  have hl'_sum : ∑ k, l' k = 1 := (mem_stdSimplex_iff.mp (hball hl'_ball)).2
  have hsum_calc : ∑ k, l' k = (∑ k, l k) + r / 2 := by
    simp only [l', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, stdBasis_apply]
    simp
  linarith

/-- Non-vacuity witness that $\Delta_2 \subset \mathbb{R}^3$ has empty topological interior. -/
theorem stdSimplex_two_interior_empty : interior (stdSimplex 2) = ∅ :=
  interior_stdSimplex_eq_empty 2

/-- Non-vacuity witness for positive-codimension relative-interior perturbation stability on
$\Delta_2 \subset \mathbb{R}^3$. -/
theorem stdSimplex_barycenter_mem_relInterior_perturb :
    ∃ δ > 0, ∀ x : Fin 3 → (Fin 3 → ℝ),
      (∀ k, x k ∈ affHull (Set.range (stdBasis 3))) →
      (∀ k, ‖x k - stdBasis 3 k‖ < δ) →
      IsAffinelyIndependent x ∧ simplexBarycenter (stdBasis 3) ∈ relInterior (simplex x) :=
  exists_delta_mem_relInterior_perturb_in_affHull (isAffinelyIndependent_stdBasis 2)
    (by rw [← stdSimplex_def 2]; exact simplexBarycenter_stdBasis_mem_relInterior 2)

end Witnesses

end Papers.arxiv_2509_20633
