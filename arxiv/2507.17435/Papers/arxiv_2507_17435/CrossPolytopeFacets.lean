module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Analysis.Convex.L1Ball

/-!
# Unit Cross-Polytope Vertices and Octant Facets

Self-contained API for the `d`-dimensional unit cross-polytope in `EuclideanSpace ℝ (Fin d)`
defined via the canonical `TauCeti.l1Ball`, together with its `2d` signed standard-basis vertices
and `2^d` octant `(d - 1)`-simplex facets, proved under standard Lean axioms.

## Main declarations

- **Boolean signs and `ℓ¹`-norm**: `signVal`, `abs_signVal`, `l1Norm`, `l1Norm_nonneg`,
  `l1Norm_zero`, `l1Norm_smul`.
- **Unit cross-polytope**: `crossVertex`, `unitCrossPolytope`, `mem_unitCrossPolytope_iff`,
  `isClosed_unitCrossPolytope`, `zero_mem_unitCrossPolytope`,
  `unitCrossPolytope_eq_convexHull_crossVertices`, `frontier_unitCrossPolytope_eq`.
- **Octant simplex facets**: `crossFacet`, `l1Norm_eq_one_of_mem_crossFacet`,
  `affineIndependent_crossFacet_vertices`, `crossFacet_eq_convexHull_vertices`,
  `crossFacet_injective`, `frontier_unitCrossPolytope_eq_iUnion_crossFacet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open Metric Set

/-- Real sign `+1` or `-1` associated with `b : Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional equation for `signVal`. -/
theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := by rfl

/-- `signVal true = 1`. -/
@[simp] theorem signVal_true : signVal true = 1 := by rfl

/-- `signVal false = -1`. -/
@[simp] theorem signVal_false : signVal false = -1 := by rfl

/-- Every `signVal b` has absolute value `1`. -/
@[simp] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num

private lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num

private lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> norm_num

private lemma abs_eq_signVal_mul_of_nonneg {b : Bool} {x : ℝ} (h : 0 ≤ signVal b * x) :
    |x| = signVal b * x := by
  rw [← one_mul |x|, ← abs_signVal b, ← abs_mul, abs_of_nonneg h]

private lemma signVal_decide_nonneg_mul (x : ℝ) : signVal (decide (0 ≤ x)) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_neg (not_le.mp hx)]

/-- Signed standard basis vertex `±eᵢ` of the unit cross-polytope in `EuclideanSpace ℝ (Fin d)`. -/
def crossVertex {d : ℕ} (i : Fin d) (b : Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Pi.single i (signVal b))

/-- Definitional equation for `crossVertex`. -/
theorem crossVertex_def {d : ℕ} (i : Fin d) (b : Bool) :
    crossVertex i b = WithLp.toLp 2 (Pi.single i (signVal b)) := by rfl

/-- Coordinate evaluation of `crossVertex`. -/
@[simp] theorem crossVertex_apply {d : ℕ} (i : Fin d) (b : Bool) (j : Fin d) :
    crossVertex i b j = if j = i then signVal b else 0 := by
  simp [crossVertex_def]

/-- Euclidean norm of every `crossVertex i b` is `1`. -/
@[simp] theorem norm_crossVertex {d : ℕ} (i : Fin d) (b : Bool) :
    ‖crossVertex i b‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
  simp

/-- Coordinate `ℓ¹`-norm `∑ i, |x i|` on `EuclideanSpace ℝ (Fin d)`. -/
def l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Definitional equation for `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = ∑ i : Fin d, |x i| := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm` of `0` is `0`. -/
@[simp] theorem l1Norm_zero {d : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1Norm_def]

/-- Positive homogeneity of `l1Norm`. -/
theorem l1Norm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  rw [l1Norm_def, l1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply, abs_mul]

private lemma l1Norm_eq_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h; ext i; exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl _ _; simp

private lemma continuous_l1Norm {d : ℕ} : Continuous (l1Norm (d := d)) := by
  rw [show (l1Norm (d := d)) = fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x i| from
    funext l1Norm_def]
  fun_prop

/-- The `d`-dimensional unit cross-polytope in `EuclideanSpace ℝ (Fin d)`, defined directly as the
preimage of `TauCeti.l1Ball (Fin d)`. -/
def unitCrossPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x.ofLp ∈ TauCeti.l1Ball (Fin d)}

/-- Definitional equation for `unitCrossPolytope`. -/
theorem unitCrossPolytope_def (d : ℕ) :
    unitCrossPolytope d = {x | x.ofLp ∈ TauCeti.l1Ball (Fin d)} := by rfl

/-- Membership in `unitCrossPolytope d` is equivalent to `l1Norm x ≤ 1`. -/
@[simp] theorem mem_unitCrossPolytope_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCrossPolytope d ↔ l1Norm x ≤ 1 := by
  rw [unitCrossPolytope_def, Set.mem_ofPred_eq, TauCeti.mem_l1Ball, l1Norm_def]

/-- `unitCrossPolytope d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCrossPolytope (d : ℕ) : IsClosed (unitCrossPolytope d) :=
  (TauCeti.isClosed_l1Ball (ι := Fin d)).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- The origin belongs to `unitCrossPolytope d`. -/
theorem zero_mem_unitCrossPolytope (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCrossPolytope d := by
  rw [unitCrossPolytope_def, Set.mem_ofPred_eq]
  exact interior_subset (TauCeti.zero_mem_interior_l1Ball (ι := Fin d))

private lemma convex_unitCrossPolytope (d : ℕ) : Convex ℝ (unitCrossPolytope d) :=
  (TauCeti.convex_l1Ball (ι := Fin d)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

private lemma crossVertex_mem_unitCrossPolytope {d : ℕ} (i : Fin d) (b : Bool) :
    crossVertex i b ∈ unitCrossPolytope d := by
  rw [mem_unitCrossPolytope_iff, l1Norm_def,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
  simp

private lemma interior_unitCrossPolytope_eq {d : ℕ} (hd : 1 ≤ d) :
    interior (unitCrossPolytope d) = {x | l1Norm x < 1} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ hx ↦ mem_unitCrossPolytope_iff.mpr (le_of_lt hx))
      (isOpen_lt continuous_l1Norm continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let i₀ : Fin d := ⟨0, hd⟩
  let b : Bool := decide (0 ≤ x i₀)
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • crossVertex i₀ b
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = (r / 2) • crossVertex i₀ b from add_sub_cancel_left _ _,
      norm_smul, norm_crossVertex, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hy_mem : l1Norm y ≤ 1 := mem_unitCrossPolytope_iff.mp (interior_subset (hball hy_dist))
  have hy_i0 : |y i₀| = |x i₀| + r / 2 := by
    have hval : y i₀ = x i₀ + (r / 2) * signVal b := by
      simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hval]
    by_cases hx0 : 0 ≤ x i₀
    · have hb : signVal b = 1 := by simp [b, hx0]
      rw [hb, mul_one, abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    · have hb : signVal b = -1 := by simp [b, hx0]
      have hxneg : x i₀ < 0 := not_le.mp hx0
      rw [hb, mul_neg_one, abs_of_neg (by linarith), abs_of_neg hxneg]
      ring
  have hy_sum : l1Norm y = l1Norm x + r / 2 := by
    rw [l1Norm_def y, l1Norm_def x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hy_i0]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, |y i| = ∑ i ∈ Finset.univ.erase i₀, |x i| :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [y, PiLp.add_apply, PiLp.smul_apply, (Finset.mem_erase.mp hi).1]
    linarith
  rw [Set.mem_ofPred_eq]
  linarith

/-- For `1 ≤ d`, `frontier (unitCrossPolytope d) = {x | l1Norm x = 1}`. -/
theorem frontier_unitCrossPolytope_eq {d : ℕ} (hd : 1 ≤ d) :
    frontier (unitCrossPolytope d) = {x | l1Norm x = 1} := by
  rw [(isClosed_unitCrossPolytope d).frontier_eq, interior_unitCrossPolytope_eq hd]
  ext x
  simp only [mem_sdiff, mem_unitCrossPolytope_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Octant `(d - 1)`-simplex facet of `unitCrossPolytope d` indexed by `σ : Fin d → Bool`. -/
def crossFacet {d : ℕ} (σ : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ l1Norm x = 1}

/-- Definitional equation for `crossFacet`. -/
theorem crossFacet_def {d : ℕ} (σ : Fin d → Bool) :
    crossFacet σ = {x | (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ l1Norm x = 1} := by rfl

/-- Membership characterization for `crossFacet`. -/
@[simp] theorem mem_crossFacet_iff {d : ℕ} {σ : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ crossFacet σ ↔ (∀ i : Fin d, 0 ≤ signVal (σ i) * x i) ∧ l1Norm x = 1 := by rfl

/-- Every point of `crossFacet σ` has `l1Norm x = 1`. -/
theorem l1Norm_eq_one_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) : l1Norm x = 1 :=
  (mem_crossFacet_iff.mp hx).2

private lemma sum_signVal_mul_eq_one_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) :
    ∑ i : Fin d, signVal (σ i) * x i = 1 := by
  rw [← (mem_crossFacet_iff.mp hx).2, l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (abs_eq_signVal_mul_of_nonneg ((mem_crossFacet_iff.mp hx).1 i)).symm

private lemma crossVertex_mem_crossFacet {d : ℕ} (σ : Fin d → Bool) (k : Fin d) :
    crossVertex k (σ k) ∈ crossFacet σ := by
  rw [mem_crossFacet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hik : i = k
    · subst hik; simp [signVal_mul_self]
    · simp [hik]
  · rw [l1Norm_def, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]
    simp

private lemma convex_crossFacet {d : ℕ} (σ : Fin d → Bool) : Convex ℝ (crossFacet σ) := by
  intro x hx y hy a b ha hb hab
  have hx' := mem_crossFacet_iff.mp hx
  have hy' := mem_crossFacet_iff.mp hy
  rw [mem_crossFacet_iff]
  have hlin (i : Fin d) : signVal (σ i) * (a • x + b • y) i =
      a * (signVal (σ i) * x i) + b * (signVal (σ i) * y i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnn (i : Fin d) : 0 ≤ signVal (σ i) * (a • x + b • y) i := by
    rw [hlin i]
    exact add_nonneg (mul_nonneg ha (hx'.1 i)) (mul_nonneg hb (hy'.1 i))
  refine ⟨hnn, ?_⟩
  rw [l1Norm_def, Finset.sum_congr rfl fun i _ ↦ abs_eq_signVal_mul_of_nonneg (hnn i)]
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_signVal_mul_eq_one_of_mem_crossFacet hx, sum_signVal_mul_eq_one_of_mem_crossFacet hy]
  linarith

/-- The `d` vertices `k ↦ crossVertex k (σ k)` of `crossFacet σ` are affinely independent. -/
theorem affineIndependent_crossFacet_vertices {d : ℕ} (σ : Fin d → Bool) :
    AffineIndependent ℝ (fun k : Fin d ↦ crossVertex k (σ k)) := by
  refine (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_).affineIndependent
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hg
  simp [Finset.sum_apply, crossVertex_apply] at hi
  exact hi.resolve_right (signVal_ne_zero (σ i))

/-- Every `crossFacet σ` is the convex hull of its `d` vertices `crossVertex k (σ k)`. -/
theorem crossFacet_eq_convexHull_vertices {d : ℕ} (σ : Fin d → Bool) :
    crossFacet σ = convexHull ℝ (Set.range fun k : Fin d ↦ crossVertex k (σ k)) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact crossVertex_mem_crossFacet σ k)
      (convex_crossFacet σ))
  refine mem_convexHull_of_exists_fintype (fun k ↦ signVal (σ k) * x k)
    (fun k ↦ crossVertex k (σ k)) (mem_crossFacet_iff.mp hx).1
    (sum_signVal_mul_eq_one_of_mem_crossFacet hx) mem_range_self ?_
  ext i
  simp [Finset.sum_apply, crossVertex_apply, mul_ite, mul_zero,
    mul_comm (signVal (σ i) * x i) (signVal (σ i)), ← mul_assoc, signVal_mul_self]

/-- The assignment `σ ↦ crossFacet σ` on `Fin d → Bool` is injective. -/
theorem crossFacet_injective {d : ℕ} : Function.Injective (crossFacet (d := d)) := by
  intro σ₁ σ₂ h
  funext k
  have hk := (mem_crossFacet_iff.mp (h ▸ crossVertex_mem_crossFacet σ₁ k)).1 k
  simp only [crossVertex_apply, ↓reduceIte] at hk
  cases h1 : σ₁ k <;> cases h2 : σ₂ k <;> simp [h1, h2] at hk ⊢ <;> norm_num at hk

/-- For `1 ≤ d`, `frontier (unitCrossPolytope d) = ⋃ σ, crossFacet σ`. -/
theorem frontier_unitCrossPolytope_eq_iUnion_crossFacet {d : ℕ} (hd : 1 ≤ d) :
    frontier (unitCrossPolytope d) = ⋃ σ : Fin d → Bool, crossFacet σ := by
  rw [frontier_unitCrossPolytope_eq hd]
  ext x
  simp only [Set.mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hx ↦ ⟨fun i ↦ decide (0 ≤ x i), mem_crossFacet_iff.mpr ⟨fun i ↦ ?_, hx⟩⟩,
    fun ⟨_, hx⟩ ↦ l1Norm_eq_one_of_mem_crossFacet hx⟩
  rw [signVal_decide_nonneg_mul]
  exact abs_nonneg _

/-- For `1 ≤ d`, `unitCrossPolytope d` is the convex hull of its `2d` signed basis vertices. -/
theorem unitCrossPolytope_eq_convexHull_crossVertices {d : ℕ} (hd : 1 ≤ d) :
    unitCrossPolytope d =
      convexHull ℝ (Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2) := by
  let V := Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨p, rfl⟩; exact crossVertex_mem_unitCrossPolytope p.1 p.2)
      (convex_unitCrossPolytope d))
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ V := by
    rw [show (0 : EuclideanSpace ℝ (Fin d)) =
      (1 / 2 : ℝ) • crossVertex ⟨0, hd⟩ true + (1 / 2 : ℝ) • crossVertex ⟨0, hd⟩ false by
        ext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]]
    exact (convex_convexHull ℝ V) (subset_convexHull ℝ V ⟨(⟨0, hd⟩, true), rfl⟩)
      (subset_convexHull ℝ V ⟨(⟨0, hd⟩, false), rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  by_cases hx0 : x = 0
  · exact hx0 ▸ h0
  have hl1 : 0 < l1Norm x :=
    lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hx0))
  have hy_fr : (l1Norm x)⁻¹ • x ∈ frontier (unitCrossPolytope d) := by
    rw [frontier_unitCrossPolytope_eq hd, Set.mem_ofPred_eq, l1Norm_smul,
      abs_of_pos (inv_pos.mpr hl1), inv_mul_cancel₀ hl1.ne']
  rw [frontier_unitCrossPolytope_eq_iUnion_crossFacet hd] at hy_fr
  obtain ⟨σ, hyσ⟩ := mem_iUnion.mp hy_fr
  have hyV : (l1Norm x)⁻¹ • x ∈ convexHull ℝ V :=
    convexHull_mono (by rintro _ ⟨k, rfl⟩; exact ⟨(k, σ k), rfl⟩)
      (crossFacet_eq_convexHull_vertices σ ▸ hyσ)
  rw [← show (1 - l1Norm x) • (0 : EuclideanSpace ℝ (Fin d)) + l1Norm x • ((l1Norm x)⁻¹ • x) = x by
    simp [smul_inv_smul₀ hl1.ne']]
  exact (convex_convexHull ℝ V) h0 hyV (sub_nonneg.mpr (mem_unitCrossPolytope_iff.mp hx)) hl1.le
    (sub_add_cancel 1 (l1Norm x))

end Papers.arxiv_2507_17435
