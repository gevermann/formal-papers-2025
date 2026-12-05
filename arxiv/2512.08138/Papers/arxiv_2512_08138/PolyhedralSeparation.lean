module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Strategy Sets and Active-Coordinate Separation

Formalization under standard Lean axioms of standard-form polyhedral strategy sets, active and
identically vanishing coordinate sets, feasible-direction cone characterizations, the repaired
Farkas-type polyhedral active-coordinate separation lemma, active-coordinate induction, and the
empty-index counterexample from Appendix C.1 of Kyriakos Lotidis, Panayotis Mertikopoulos,
Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous games: From strategic to
dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **Polyhedral strategy sets and `TauCeti` / `PaperLib` bridges**:
  `Papers.«arxiv-2512.08138».polyhedralSet`, `Papers.«arxiv-2512.08138».polyhedralSetLp`,
  `Papers.«arxiv-2512.08138».isConvexPolyhedron_polyhedralSet`,
  `Papers.«arxiv-2512.08138».isClosed_polyhedralSet`,
  `Papers.«arxiv-2512.08138».convex_polyhedralSet`,
  `Papers.«arxiv-2512.08138».activeCoords`,
  `Papers.«arxiv-2512.08138».feasibleDirCone_polyhedralSet_eq`,
  `Papers.«arxiv-2512.08138».identZeroCoords`,
  `Papers.«arxiv-2512.08138».identZeroCoords_subset_activeCoords`.
- **Repaired active-coordinate separation, induction, and counterexample**:
  `Papers.«arxiv-2512.08138».polyhedral_active_separation`,
  `Papers.«arxiv-2512.08138».activeCoords_forall_of_polyhedral_separation`,
  `Papers.«arxiv-2512.08138».exists_polyhedral_separation_counterexample_empty`.

## Source correspondence

- `Appendix/App-Dynamic.tex` (§C.1, lines 127–142): `\cref{lem:farkas}`.
- `Appendix/App-Dynamic.tex` (§C.2, lines 470–503): inductive expansion over `activeCoords` via
  `\cref{lem:farkas}`.

## Formalization notes

- In `\cref{lem:farkas}` (`Appendix/App-Dynamic.tex`, lines 127–139), the separation dichotomy
  requires restricting `I ⊆ activeCoords xStar` to contain `identZeroCoords (polyhedralSet A b)`
  (for instance, `I = ∅` fails whenever an active coordinate vanishes identically on
  `polyhedralSet A b`; see `exists_polyhedral_separation_counterexample_empty`). Also `b ∈ ℝ^m`
  rather than `ℝ^d` in line 129, and line 137 ends with a trailing `"Then, there exists"` fragment.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset Set
open scoped BigOperators Topology

/-! ### Section 1: Standard-Form Polyhedral Strategy Sets and Active Coordinates -/

/-- Standard-form polyhedral strategy set `{x : Fin d → ℝ | A.mulVec x = b ∧ ∀ j, 0 ≤ x j}`. -/
def polyhedralSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) : Set (Fin d → ℝ) :=
  {x | A.mulVec x = b ∧ ∀ j, 0 ≤ x j}

/-- Definitional unfolding of `polyhedralSet`. -/
theorem polyhedralSet_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    polyhedralSet A b = {x | A.mulVec x = b ∧ ∀ j, 0 ≤ x j} := by rfl

@[simp, grind =]
theorem mem_polyhedralSet_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (x : Fin d → ℝ) :
    x ∈ polyhedralSet A b ↔ A.mulVec x = b ∧ ∀ j, 0 ≤ x j := by rfl

/-- Euclidean `L²` realization `{x : EuclideanSpace ℝ (Fin d) | x.ofLp ∈ polyhedralSet A b}` of
`polyhedralSet A b`. -/
def polyhedralSetLp {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x.ofLp ∈ polyhedralSet A b}

/-- Definitional unfolding of `polyhedralSetLp`. -/
theorem polyhedralSetLp_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    polyhedralSetLp A b = {x | x.ofLp ∈ polyhedralSet A b} := by rfl

@[simp, grind =]
theorem mem_polyhedralSetLp_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ polyhedralSetLp A b ↔ A.mulVec x.ofLp = b ∧ ∀ j, 0 ≤ x j := by rfl

/-- Every `polyhedralSet A b` is a `TauCeti.IsConvexPolyhedron` cut out by `2 m + d` continuous
affine inequalities. -/
theorem isConvexPolyhedron_polyhedralSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) : TauCeti.IsConvexPolyhedron (polyhedralSet A b) := by
  let rowCLM : Fin m → (Fin d → ℝ) →L[ℝ] ℝ := fun i ↦
    ((LinearMap.proj i).comp (Matrix.mulVecLin A)).toContinuousLinearMap
  let g : (Fin m ⊕ Fin m ⊕ Fin d) → ((Fin d → ℝ) →ᴬ[ℝ] ℝ)
    | Sum.inl i => (rowCLM i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin d → ℝ) (b i)
    | Sum.inr (Sum.inl i) =>
        ContinuousAffineMap.const ℝ (Fin d → ℝ) (b i) - (rowCLM i).toContinuousAffineMap
    | Sum.inr (Sum.inr j) =>
        -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap)
  have heq : polyhedralSet A b = {x : Fin d → ℝ | ∀ α, g α x ≤ 0} := by
    ext x; rw [mem_polyhedralSet_iff, Set.mem_ofPred_eq, Sum.forall, Sum.forall]
    have h1 : (∀ i, g (Sum.inl i) x ≤ 0) ↔ ∀ i, (A.mulVec x) i ≤ b i :=
      forall_congr' fun i ↦ by change (A.mulVec x) i - b i ≤ 0 ↔ _; exact sub_nonpos
    have h2 : (∀ i, g (Sum.inr (Sum.inl i)) x ≤ 0) ↔ ∀ i, b i ≤ (A.mulVec x) i :=
      forall_congr' fun i ↦ by change b i - (A.mulVec x) i ≤ 0 ↔ _; exact sub_nonpos
    have h3 : (∀ j, g (Sum.inr (Sum.inr j)) x ≤ 0) ↔ ∀ j, 0 ≤ x j :=
      forall_congr' fun j ↦ by change -x j ≤ 0 ↔ _; exact neg_nonpos
    rw [h1, h2, h3]
    exact ⟨fun ⟨hAb, hx⟩ ↦ ⟨fun i ↦ (congrFun hAb i).le, ⟨fun i ↦ (congrFun hAb i).ge, hx⟩⟩,
      fun ⟨hle, hge, hx⟩ ↦ ⟨funext fun i ↦ le_antisymm (hle i) (hge i), hx⟩⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Topological closedness of `polyhedralSet A b`. -/
theorem isClosed_polyhedralSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedralSet A b) :=
  (isConvexPolyhedron_polyhedralSet A b).isClosed

/-- Convexity of `polyhedralSet A b`. -/
theorem convex_polyhedralSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedralSet A b) :=
  (isConvexPolyhedron_polyhedralSet A b).convex

/-- Topological closedness of `polyhedralSetLp A b`. -/
theorem isClosed_polyhedralSetLp {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedralSetLp A b) :=
  (isClosed_polyhedralSet A b).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous

/-- Convexity of `polyhedralSetLp A b`. -/
theorem convex_polyhedralSetLp {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedralSetLp A b) :=
  fun _ hx _ hy _ _ ha hb hab ↦ convex_polyhedralSet A b hx hy ha hb hab

/-- Active nonnegativity constraint indices `{j : Fin d | xStar j = 0}` at `xStar`. -/
noncomputable def activeCoords {d : ℕ} (xStar : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ xStar j = 0

/-- Definitional unfolding of `activeCoords`. -/
theorem activeCoords_def {d : ℕ} (xStar : Fin d → ℝ) :
    activeCoords xStar = Finset.univ.filter fun j ↦ xStar j = 0 := by rfl

@[simp, grind =]
theorem mem_activeCoords_iff {d : ℕ} (xStar : Fin d → ℝ) (j : Fin d) :
    j ∈ activeCoords xStar ↔ xStar j = 0 := by simp [activeCoords_def]

/-- Characterization of `VariationalAnalysis.feasibleDirCone (polyhedralSet A b) xStar` for a
feasible point `xStar ∈ polyhedralSet A b` via `ker A` and nonnegativity on `activeCoords xStar`. -/
theorem feasibleDirCone_polyhedralSet_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    {xStar : Fin d → ℝ} (hxStar : xStar ∈ polyhedralSet A b) :
    VariationalAnalysis.feasibleDirCone (polyhedralSet A b) xStar =
      {w : Fin d → ℝ | A.mulVec w = 0 ∧ ∀ j ∈ activeCoords xStar, 0 ≤ w j} := by
  ext w
  simp only [VariationalAnalysis.mem_feasibleDirCone_iff, mem_polyhedralSet_iff,
    mem_activeCoords_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hα, hAb, hnn⟩ ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hAw, hw_act⟩ ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxStar.1, add_eq_left] at hAb
    exact (smul_eq_zero.mp hAb).resolve_left hα.ne'
  · have h := hnn j
    simp only [Pi.add_apply, Pi.smul_apply, hj, zero_add, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hα
  · have hevt : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin d, 0 ≤ xStar j + α * w j := by
      refine Filter.eventually_all.2 fun j ↦ ?_
      by_cases hj : xStar j = 0
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with α hα
        rw [hj, zero_add]
        exact mul_nonneg hα.le (hw_act j hj)
      · have hpos : 0 < xStar j := lt_of_le_of_ne (hxStar.2 j) (Ne.symm hj)
        have hcont : Continuous (fun α : ℝ ↦ xStar j + α * w j) :=
          continuous_const.add (continuous_id.mul continuous_const)
        have hgt : ∀ᶠ α : ℝ in 𝓝 (0 : ℝ), 0 < xStar j + α * w j :=
          (hcont.tendsto 0).eventually (lt_mem_nhds (by simpa using hpos))
        filter_upwards [nhdsWithin_le_nhds hgt] with α hα using hα.le
    obtain ⟨α, hα_nn, hα_pos⟩ := (hevt.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨α, hα_pos, ?_, fun j ↦ by simpa [Pi.add_apply, Pi.smul_apply] using hα_nn j⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxStar.1, hAw, smul_zero, add_zero]

/-- Coordinates that vanish identically across all points of `X : Set (Fin d → ℝ)`. -/
noncomputable def identZeroCoords {d : ℕ} (X : Set (Fin d → ℝ)) : Finset (Fin d) :=
  @Finset.filter _ (fun j ↦ ∀ x ∈ X, x j = 0) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `identZeroCoords`. -/
theorem identZeroCoords_def {d : ℕ} (X : Set (Fin d → ℝ)) :
    identZeroCoords X =
      @Finset.filter _ (fun j ↦ ∀ x ∈ X, x j = 0) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_identZeroCoords_iff {d : ℕ} (X : Set (Fin d → ℝ)) (j : Fin d) :
    j ∈ identZeroCoords X ↔ ∀ x ∈ X, x j = 0 := by simp [identZeroCoords_def]

/-- Every identically vanishing coordinate of `X` is active at every `xStar ∈ X`. -/
theorem identZeroCoords_subset_activeCoords {d : ℕ} {X : Set (Fin d → ℝ)} {xStar : Fin d → ℝ}
    (hxStar : xStar ∈ X) : identZeroCoords X ⊆ activeCoords xStar :=
  fun j hj ↦ (mem_activeCoords_iff xStar j).2 ((mem_identZeroCoords_iff X j).1 hj xStar hxStar)

/-! ### Section 2: Repaired Polyhedral Active-Coordinate Separation and Counterexample -/

private lemma polyhedral_cone_dual_sep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    {xStar : Fin d → ℝ} (hxStar : xStar ∈ polyhedralSet A b) (I : Finset (Fin d))
    (hIact : I ⊆ activeCoords xStar) {j₀ : Fin d} (hj₀ : j₀ ∈ activeCoords xStar \ I)
    (hw_le : ∀ w : Fin d → ℝ,
      (A.mulVec w = 0 ∧ (∀ k ∈ I, w k = 0) ∧ (∀ k ∈ activeCoords xStar \ I, 0 ≤ w k)) → w j₀ ≤ 0) :
    ∃ μ : I → ℝ, ∀ x ∈ polyhedralSet A b, x j₀ ≤ ∑ k : I, |μ k| * x k.1 := by
  classical
  let Idx := Fin m ⊕ Fin m ⊕ I ⊕ I ⊕ {j : Fin d // j ∈ activeCoords xStar \ I}
  let f : Idx → (Fin d → ℝ) →ₗ[ℝ] ℝ
    | Sum.inl i => (LinearMap.proj i).comp (Matrix.mulVecLin A)
    | Sum.inr (Sum.inl i) => -((LinearMap.proj i).comp (Matrix.mulVecLin A))
    | Sum.inr (Sum.inr (Sum.inl k)) => LinearMap.proj k.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => -LinearMap.proj k.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => -LinearMap.proj k.1
  let Ccone : PointedCone ℝ ((Fin d → ℝ) →ₗ[ℝ] ℝ) := PointedCone.hull ℝ (Set.range fun α ↦ -f α)
  have hCFG : Ccone.FG := Submodule.fg_span (Set.finite_range _)
  have hmem : -LinearMap.proj j₀ ∈ Ccone := by
    rw [← hCFG.cone_dual_dual_flip_id]
    intro ψ hψ
    let w : Fin d → ℝ := fun j ↦ ψ (LinearMap.proj j)
    have hψ_eq : ∀ g : (Fin d → ℝ) →ₗ[ℝ] ℝ, ψ g = g w := fun g ↦ by
      have hg_decomp : g = ∑ j : Fin d, (g (Pi.single j 1)) • LinearMap.proj j := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hg_decomp]
      conv_rhs => rw [hg_decomp]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, w]
    have hwK : A.mulVec w = 0 ∧ (∀ k ∈ I, w k = 0) ∧
        (∀ k ∈ activeCoords xStar \ I, 0 ≤ w k) := by
      refine ⟨funext fun i ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have h1 := hψ (PointedCone.subset_hull ⟨Sum.inl i, rfl⟩)
        have h2 := hψ (PointedCone.subset_hull ⟨Sum.inr (Sum.inl i), rfl⟩)
        simp only [LinearMap.flip_apply, LinearMap.id_apply, hψ_eq, f, LinearMap.neg_apply,
          LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply, neg_neg] at h1 h2
        exact le_antisymm (neg_nonneg.mp h1) h2
      · have h1 := hψ (PointedCone.subset_hull ⟨Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩)), rfl⟩)
        have h2 :=
            hψ (PointedCone.subset_hull ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, hk⟩))), rfl⟩)
        simp only [LinearMap.flip_apply, LinearMap.id_apply, hψ_eq, f, LinearMap.neg_apply,
          LinearMap.proj_apply, neg_neg] at h1 h2
        exact le_antisymm (neg_nonneg.mp h1) h2
      · have h1 := hψ
          (PointedCone.subset_hull ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, hk⟩))), rfl⟩)
        simpa [LinearMap.flip_apply, LinearMap.id_apply, hψ_eq, f] using h1
    simpa [LinearMap.flip_apply, LinearMap.id_apply, hψ_eq] using hw_le w hwK
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  have hproj_eq : LinearMap.proj j₀ = ∑ α : Idx, (c α : ℝ) • f α := by
    have hneg := congrArg Neg.neg hc
    simpa [Nonneg.coe_smul, Finset.sum_neg_distrib] using hneg.symm
  refine ⟨fun k ↦ (c (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) -
      (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : ℝ), fun x hx ↦ ?_⟩
  have heval := DFunLike.congr_fun hproj_eq (x - xStar)
  have hj₀_zero : xStar j₀ = 0 := (mem_activeCoords_iff xStar j₀).1 (Finset.mem_sdiff.mp hj₀).1
  have hA_diff : A.mulVec (x - xStar) = 0 := by rw [Matrix.mulVec_sub, hx.1, hxStar.1, sub_self]
  rw [show (LinearMap.proj j₀) (x - xStar) = x j₀ by simp [hj₀_zero], LinearMap.sum_apply] at heval
  simp only [LinearMap.smul_apply, smul_eq_mul] at heval
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type] at heval
  have h0_1 : ∑ i : Fin m, (c (Sum.inl i) : ℝ) * f (Sum.inl i) (x - xStar) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [f, hA_diff]
  have h0_2 : ∑ i : Fin m, (c (Sum.inr (Sum.inl i)) : ℝ) *
      f (Sum.inr (Sum.inl i)) (x - xStar) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [f, hA_diff]
  have htail_nonpos : ∑ k : {j : Fin d // j ∈ activeCoords xStar \ I},
      (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) : ℝ) *
        f (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) (x - xStar) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ by
      have hk_zero : xStar k.1 = 0 :=
          (mem_activeCoords_iff xStar k.1).1 (Finset.mem_sdiff.mp k.2).1
      simp only [f, LinearMap.neg_apply, LinearMap.proj_apply, Pi.sub_apply, hk_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (c _).2 (neg_nonpos.2 (hx.2 k.1))
  have hI_sum : (∑ k : I, (c (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) *
        f (Sum.inr (Sum.inr (Sum.inl k))) (x - xStar)) +
      (∑ k : I, (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : ℝ) *
        f (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) (x - xStar)) =
      ∑ k : I, ((c (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) -
        (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : ℝ)) * x k.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_zero : xStar k.1 = 0 := (mem_activeCoords_iff xStar k.1).1 (hIact k.2)
    simp only [f, LinearMap.proj_apply, LinearMap.neg_apply, Pi.sub_apply, hk_zero, sub_zero]
    ring
  have hle_μ : x j₀ ≤ ∑ k : I, ((c (Sum.inr (Sum.inr (Sum.inl k))) : ℝ) -
      (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) : ℝ)) * x k.1 := by
    linarith [heval, h0_1, h0_2, htail_nonpos, hI_sum]
  exact hle_μ.trans (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (le_abs_self _) (hx.2 k.1))

private lemma polyhedral_active_separation_fixed {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    {xStar : Fin d → ℝ} (hxStar : xStar ∈ polyhedralSet A b)
    (I : Finset (Fin d)) (hI₀ : identZeroCoords (polyhedralSet A b) ⊆ I)
    (hIact : I ⊆ activeCoords xStar) :
    ∃ C ≥ (1 : ℝ), (∃ hI : I.Nonempty, ∃ j ∈ activeCoords xStar \ I,
        ∀ x ∈ polyhedralSet A b, x j ≤ C * I.sup' hI x) ∨
      (∃ w : Fin d → ℝ, A.mulVec w = 0 ∧ (∑ j, |w j| ≤ C) ∧ ‖WithLp.toLp 2 w‖ ≤ C ∧
        (∀ j ∈ I, w j = 0) ∧ (∀ j ∈ activeCoords xStar \ I, 1 ≤ w j ∧ w j ≤ C)) := by
  classical
  let K : Set (Fin d → ℝ) :=
    {w | A.mulVec w = 0 ∧ (∀ k ∈ I, w k = 0) ∧ (∀ k ∈ activeCoords xStar \ I, 0 ≤ w k)}
  by_cases hK : ∀ j ∈ activeCoords xStar \ I, ∃ w ∈ K, 0 < w j
  · choose w_of hw_mem hw_pos using hK
    let J := {j : Fin d // j ∈ activeCoords xStar \ I}
    let w : Fin d → ℝ := ∑ j : J, (w_of j.1 j.2 j.1)⁻¹ • w_of j.1 j.2
    have hwA : A.mulVec w = 0 := by
      rw [← Matrix.mulVecLin_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, Matrix.mulVecLin_apply, (hw_mem j.1 j.2).1, smul_zero]
    have hwI : ∀ k ∈ I, w k = 0 := fun k hk ↦ by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [(hw_mem j.1 j.2).2.1 k hk, mul_zero]
    have hw_ge : ∀ k ∈ activeCoords xStar \ I, 1 ≤ w k := fun k hk ↦ by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsingle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
        mul_nonneg (inv_nonneg.2 (hw_pos j.1 j.2).le) ((hw_mem j.1 j.2).2.2 k hk))
        (Finset.mem_univ (⟨k, hk⟩ : J))
      rwa [inv_mul_cancel₀ (hw_pos k hk).ne'] at hsingle
    let C : ℝ := max 1 (∑ j, |w j|)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hC_l1 : ∑ j, |w j| ≤ C := le_max_right _ _
    have hC_l2 : ‖WithLp.toLp 2 w‖ ≤ C := by
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ C ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs]
        exact (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (w j)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC_l1 2)
      exact le_of_sq_le_sq hsq (zero_le_one.trans hC1)
    refine ⟨C, hC1, Or.inr ⟨w, hwA, hC_l1, hC_l2, hwI, fun k hk ↦ ⟨hw_ge k hk, ?_⟩⟩⟩
    exact (le_abs_self (w k)).trans
      ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ k)).trans hC_l1)
  · push Not at hK
    rcases hK with ⟨j₀, hj₀, hw_le⟩
    obtain ⟨μ, hx_le⟩ := polyhedral_cone_dual_sep A b hxStar I hIact hj₀ hw_le
    have hI_ne : I.Nonempty := by
      by_contra hI_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
      have hj₀_ident : j₀ ∈ identZeroCoords (polyhedralSet A b) :=
        (mem_identZeroCoords_iff _ j₀).2 fun x hx ↦ by
          have h0 : ∑ k : I, |μ k| * x k.1 = 0 :=
              Finset.sum_eq_zero fun k _ ↦ False.elim (Finset.notMem_empty k.1 (hI_empty ▸ k.2))
          exact le_antisymm (h0 ▸ hx_le x hx) (hx.2 j₀)
      exact (Finset.mem_sdiff.mp hj₀).2 (hI₀ hj₀_ident)
    let C : ℝ := max 1 (∑ k : I, |μ k|)
    refine ⟨C, le_max_left _ _, Or.inl ⟨hI_ne, j₀, hj₀, fun x hx ↦ ?_⟩⟩
    have hsum_sup : ∑ k : I, |μ k| * x k.1 ≤ (∑ k : I, |μ k|) * I.sup' hI_ne x := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' x k.2) (abs_nonneg (μ k))
    rcases hI_ne with ⟨k₀, hk₀⟩
    exact (hx_le x hx).trans (hsum_sup.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((hx.2 k₀).trans (Finset.le_sup' x hk₀))))

/-- Repaired Farkas-type polyhedral active-coordinate separation theorem: for any feasible point
`xStar ∈ polyhedralSet A b`, there exists `C ≥ 1` such that for every subset `I` satisfying
`identZeroCoords (polyhedralSet A b) ⊆ I ⊆ activeCoords xStar`, either (i) `I` is nonempty and
some remaining active coordinate `j ∈ activeCoords xStar \ I` satisfies
`x j ≤ C * I.sup' hI x` across all `x ∈ polyhedralSet A b`, or (ii) there exists `w ∈ ker A`
bounded by `C` in both `ℓ¹` and `ℓ²` norms that vanishes on `I` and satisfies `1 ≤ w j ≤ C` on
`activeCoords xStar \ I`. -/
theorem polyhedral_active_separation {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    {xStar : Fin d → ℝ} (hxStar : xStar ∈ polyhedralSet A b) :
    ∃ C ≥ (1 : ℝ), ∀ I : Finset (Fin d),
      identZeroCoords (polyhedralSet A b) ⊆ I → I ⊆ activeCoords xStar →
        (∃ hI : I.Nonempty, ∃ j ∈ activeCoords xStar \ I,
          ∀ x ∈ polyhedralSet A b, x j ≤ C * I.sup' hI x) ∨
        (∃ w : Fin d → ℝ, A.mulVec w = 0 ∧ (∑ j, |w j| ≤ C) ∧ ‖WithLp.toLp 2 w‖ ≤ C ∧
          (∀ j ∈ I, w j = 0) ∧ (∀ j ∈ activeCoords xStar \ I, 1 ≤ w j ∧ w j ≤ C)) := by
  classical
  let C_of : Finset (Fin d) → ℝ := fun I ↦
    if h : identZeroCoords (polyhedralSet A b) ⊆ I ∧ I ⊆ activeCoords xStar then
      Classical.choose (polyhedral_active_separation_fixed A b hxStar I h.1 h.2)
    else 0
  have hC_of_nn : ∀ I, 0 ≤ C_of I := fun I ↦ by
    dsimp only [C_of]
    split_ifs with h
    · exact zero_le_one.trans
        (Classical.choose_spec (polyhedral_active_separation_fixed A b hxStar I h.1 h.2)).1
    · exact le_rfl
  let C : ℝ := 1 + ∑ I ∈ (activeCoords xStar).powerset, C_of I
  refine ⟨C, le_add_of_nonneg_right (Finset.sum_nonneg fun I _ ↦ hC_of_nn I),
    fun I hI₀ hIact ↦ ?_⟩
  have hspec := Classical.choose_spec (polyhedral_active_separation_fixed A b hxStar I hI₀ hIact)
  set C_I := Classical.choose (polyhedral_active_separation_fixed A b hxStar I hI₀ hIact)
  have hCI_le : C_I ≤ C := by
    have hsingle := Finset.single_le_sum (fun J _ ↦ hC_of_nn J) (Finset.mem_powerset.mpr hIact)
    have hCI_eq : C_of I = C_I := dite_eq_left ⟨hI₀, hIact⟩
    linarith
  rcases hspec.2 with ⟨hI, j, hj, hbound⟩ | ⟨w, hwA, hwl1, hwl2, hwI, hwact⟩
  · refine Or.inl ⟨hI, j, hj, fun x hx ↦ ?_⟩
    rcases hI with ⟨k₀, hk₀⟩
    exact (hbound x hx).trans
      (mul_le_mul_of_nonneg_right hCI_le ((hx.2 k₀).trans (Finset.le_sup' x hk₀)))
  · exact Or.inr ⟨w, hwA, hwl1.trans hCI_le, hwl2.trans hCI_le, hwI,
      fun k hk ↦ ⟨(hwact k hk).1, (hwact k hk).2.trans hCI_le⟩⟩

/-- Inductive propagation across `activeCoords xStar` driven by `polyhedral_active_separation`:
if a predicate `P : Fin d → Prop` holds on `identZeroCoords (polyhedralSet A b)` and extends by at
least one coordinate in `activeCoords xStar \ I` under both branches of a polyhedral separation
with constant `C`, then `P` holds on every coordinate in `activeCoords xStar`. -/
theorem activeCoords_forall_of_polyhedral_separation {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ} {xStar : Fin d → ℝ}
    (hxStar : xStar ∈ polyhedralSet A b) {C : ℝ}
    (hsep : ∀ I : Finset (Fin d),
      identZeroCoords (polyhedralSet A b) ⊆ I → I ⊆ activeCoords xStar →
        (∃ hI : I.Nonempty, ∃ j ∈ activeCoords xStar \ I,
          ∀ x ∈ polyhedralSet A b, x j ≤ C * I.sup' hI x) ∨
        (∃ w : Fin d → ℝ, A.mulVec w = 0 ∧ (∑ j, |w j| ≤ C) ∧ ‖WithLp.toLp 2 w‖ ≤ C ∧
          (∀ j ∈ I, w j = 0) ∧ (∀ j ∈ activeCoords xStar \ I, 1 ≤ w j ∧ w j ≤ C)))
    {P : Fin d → Prop}
    (hZero : ∀ j ∈ identZeroCoords (polyhedralSet A b), P j)
    (hDom : ∀ I : Finset (Fin d), identZeroCoords (polyhedralSet A b) ⊆ I →
      I ⊆ activeCoords xStar → (∀ k ∈ I, P k) → ∀ hI : I.Nonempty,
      ∀ j ∈ activeCoords xStar \ I, (∀ x ∈ polyhedralSet A b, x j ≤ C * I.sup' hI x) → P j)
    (hKer : ∀ I : Finset (Fin d), identZeroCoords (polyhedralSet A b) ⊆ I →
      I ⊆ activeCoords xStar → (∀ k ∈ I, P k) → ∀ w : Fin d → ℝ, A.mulVec w = 0 →
      (∑ j, |w j| ≤ C) → ‖WithLp.toLp 2 w‖ ≤ C → (∀ j ∈ I, w j = 0) →
      (∀ j ∈ activeCoords xStar \ I, 1 ≤ w j ∧ w j ≤ C) →
      (activeCoords xStar \ I).Nonempty → ∃ j ∈ activeCoords xStar \ I, P j) :
    ∀ j ∈ activeCoords xStar, P j := by
  classical
  suffices hrec : ∀ n : ℕ, ∀ I : Finset (Fin d),
      (activeCoords xStar \ I).card ≤ n → identZeroCoords (polyhedralSet A b) ⊆ I →
      I ⊆ activeCoords xStar → (∀ k ∈ I, P k) → ∀ j ∈ activeCoords xStar, P j from
    hrec (activeCoords xStar \ identZeroCoords (polyhedralSet A b)).card
      (identZeroCoords (polyhedralSet A b)) le_rfl (Finset.Subset.refl _)
      (identZeroCoords_subset_activeCoords hxStar) hZero
  intro n
  induction n with
  | zero =>
    intro I hcard _ _ hPI j hj
    have hrem : activeCoords xStar \ I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact hPI j (by_contra fun hjI ↦ Finset.notMem_empty j (hrem ▸ Finset.mem_sdiff.mpr ⟨hj, hjI⟩))
  | succ n ih =>
    intro I hcard hI₀ hIact hPI
    by_cases hrem : (activeCoords xStar \ I).Nonempty
    · have hex : ∃ j ∈ activeCoords xStar \ I, P j := by
        rcases hsep I hI₀ hIact with ⟨hI, j, hj, hbd⟩ | ⟨w, hwA, hwl1, hwl2, hwI, hwact⟩
        · exact ⟨j, hj, hDom I hI₀ hIact hPI hI j hj hbd⟩
        · exact hKer I hI₀ hIact hPI w hwA hwl1 hwl2 hwI hwact hrem
      rcases hex with ⟨j₀, hj₀, hPj₀⟩
      have hj₀_act : j₀ ∈ activeCoords xStar := (Finset.mem_sdiff.mp hj₀).1
      have hsub : activeCoords xStar \ insert j₀ I ⊂ activeCoords xStar \ I := by
        refine Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr ⟨j₀, hj₀, by simp⟩
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hk).1,
          fun hkI ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_insert_of_mem hkI)⟩
      exact ih (insert j₀ I) (Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hcard))
        (hI₀.trans (Finset.subset_insert j₀ I))
        (Finset.insert_subset_iff.mpr ⟨hj₀_act, hIact⟩)
        (fun k hk ↦ (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ hPj₀) (hPI k))
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      intro j hj
      exact hPI j (by_contra fun hjI ↦
        Finset.notMem_empty j (hrem ▸ Finset.mem_sdiff.mpr ⟨hj, hjI⟩))

/-- Counterexample showing that the active-coordinate separation dichotomy fails for `I = ∅` when
`identZeroCoords (polyhedralSet A b)` is nonempty: on `X = {(0, 0, t, 1 - t) : t ∈ [0, 1]}` at
`xStar = (0, 0, 0, 1)`, `∅` cannot satisfy branch (i) (which requires `I.Nonempty`) nor branch (ii)
(since any `w ∈ ker A` satisfies `w 0 = 0`, contradicting `1 ≤ w 0` on `0 ∈ activeCoords xStar`). -/
theorem exists_polyhedral_separation_counterexample_empty :
    ∃ (A : Matrix (Fin 3) (Fin 4) ℝ) (b : Fin 3 → ℝ) (xStar : Fin 4 → ℝ),
      xStar ∈ polyhedralSet A b ∧ (identZeroCoords (polyhedralSet A b)).Nonempty ∧
      (∅ : Finset (Fin 4)) ⊆ activeCoords xStar ∧
      ∀ C : ℝ, ¬ (∃ hI : (∅ : Finset (Fin 4)).Nonempty,
            ∃ j ∈ activeCoords xStar \ (∅ : Finset (Fin 4)),
              ∀ x ∈ polyhedralSet A b, x j ≤ C * (∅ : Finset (Fin 4)).sup' hI x) ∧
        ¬ (∃ w : Fin 4 → ℝ, A.mulVec w = 0 ∧ (∑ j, |w j| ≤ C) ∧
            (∀ j ∈ (∅ : Finset (Fin 4)), w j = 0) ∧
            (∀ j ∈ activeCoords xStar \ (∅ : Finset (Fin 4)), 1 ≤ w j ∧ w j ≤ C)) := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 2, 3 => 1 | _, _ => 0
  let b : Fin 3 → ℝ := ![0, 0, 1]
  let xStar : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hxStar : xStar ∈ polyhedralSet A b := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · fin_cases j <;> simp [xStar]
  have hident : (identZeroCoords (polyhedralSet A b)).Nonempty := by
    refine ⟨0, (mem_identZeroCoords_iff _ 0).2 fun x hx ↦ ?_⟩
    simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hx.1 0
  refine ⟨A, b, xStar, hxStar, hident, Finset.empty_subset _, fun C ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨k, hk⟩, _⟩
    exact Finset.notMem_empty k hk
  · rintro ⟨w, hwA, _, _, hwact⟩
    have hw0_ge : 1 ≤ w 0 := (hwact 0 (by simp [activeCoords_def, xStar])).1
    have hw0_eq : w 0 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hwA 0
    linarith

end Papers.arxiv_2512_08138
