module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Real.Cardinality
public import TauCeti.Analysis.Normed.Module.BanachMazur
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Linear Interpolation of Norms and Continuum Families of Non-Isometric Spaces

This module formalizes Lemma 5.1 of Tomasz Kobos, *Spaces with the
maximal projection constant revisited* (`arXiv:2505.24526v2`), uniformly over any `RCLike` scalar
field `𝕜`, proved under standard Lean axioms.

Given two norms `ν₀` and `ν₁` on a finite-dimensional nontrivial `𝕜`-vector space `V`, we form
the linearly interpolated norms `‖x‖_t = (1 - t) ‖x‖₀ + t ‖x‖₁` for `t ∈ [0, 1]`, show that the
Banach–Mazur distance `t ↦ d_BM(X_t, X_0)` is continuous on `[0, 1]`, and deduce that if `X_0`
and `X_1` are non-isometric then `{X_t : t ∈ [0, 1]}` contains a subset of cardinality continuum
consisting of pairwise non-isometric spaces.

We also provide the Minkowski gauge constructor `VectorSpaceNorm.ofCompactConvexBalanced` turning
a compact, convex, `𝕜`-balanced neighborhood of the origin into a `VectorSpaceNorm` with that set
as its closed unit ball, together with finite-dimensional strong-dual preservation of
non-isometry.

## Main definitions

- `Papers.arxiv_2505_24526.VectorSpaceNorm`: a `𝕜`-norm on a fixed `𝕜`-vector space `V`.
- `Papers.arxiv_2505_24526.WithNorm`: wrapper equipping `V` with the `NormedAddCommGroup` and
  `NormedSpace 𝕜` instances induced by a `VectorSpaceNorm 𝕜 V`.
- `Papers.arxiv_2505_24526.VectorSpaceNorm.interp`: linear interpolation
  `(1 - t) ‖x‖₀ + t ‖x‖₁` of two norms on `V` for `t ∈ [0, 1]`.
- `Papers.arxiv_2505_24526.VectorSpaceNorm.ofCompactConvexBalanced`: Minkowski gauge norm
  associated with a compact, convex, `𝕜`-balanced set containing an open ball around `0`.

## Main results

- `Papers.arxiv_2505_24526.continuous_banachMazurDist_interp`: continuity of
  `t ↦ TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t)) (WithNorm ν₀)` on `[0, 1]`.
- `exists_continuum_pairwise_nonisometric_interpNorm`: Lemma 5.1, producing a continuum-sized
  subset `S ⊆ [0, 1]` of pairwise
  non-isometric interpolated normed spaces.
- `Papers.arxiv_2505_24526.isEmpty_strongDual_linearIsometryEquiv_of_isEmpty`: non-isometry of
  finite-dimensional normed spaces implies non-isometry of their strong duals.

## Source correspondence

Corresponds to Lemma 5.1 (`\label{lemisometric}`, lines 1133–1179) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).
-/

public section

namespace Papers.arxiv_2505_24526

open Filter Topology

universe u v w

/-! ### 1. `VectorSpaceNorm` and `WithNorm` Wrapper -/

/-- A `𝕜`-vector space norm on a fixed `𝕜`-module `V`. -/
@[ext]
structure VectorSpaceNorm (𝕜 : Type u) [RCLike 𝕜] (V : Type v) [AddCommGroup V]
    [Module 𝕜 V] where
  /-- The underlying norm function `V → ℝ`. -/
  toNorm : V → ℝ
  /-- Nonnegativity of the norm. -/
  norm_nonneg : ∀ x, 0 ≤ toNorm x
  /-- Definiteness of the norm. -/
  norm_eq_zero : ∀ x, toNorm x = 0 → x = 0
  /-- Subadditivity (triangle inequality). -/
  norm_add_le : ∀ x y, toNorm (x + y) ≤ toNorm x + toNorm y
  /-- Absolute homogeneity with respect to `𝕜`-scalar multiplication. -/
  norm_smul : ∀ (c : 𝕜) (x : V), toNorm (c • x) = ‖c‖ * toNorm x

namespace VectorSpaceNorm

/-- The canonical `VectorSpaceNorm` extracted from an existing `NormedSpace 𝕜 E`. -/
def ofNormedSpace (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : VectorSpaceNorm 𝕜 E where
  toNorm x := ‖x‖
  norm_nonneg := _root_.norm_nonneg
  norm_eq_zero _ := _root_.norm_eq_zero.mp
  norm_add_le := _root_.norm_add_le
  norm_smul := _root_.norm_smul

variable {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

@[simp]
theorem toNorm_ofNormedSpace {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    (ofNormedSpace 𝕜 E).toNorm x = ‖x‖ := by rfl

@[simp]
theorem norm_zero (ν : VectorSpaceNorm 𝕜 V) : ν.toNorm 0 = 0 := by
  have h := ν.norm_smul 0 0
  simpa using h

theorem norm_eq_zero_iff (ν : VectorSpaceNorm 𝕜 V) (x : V) : ν.toNorm x = 0 ↔ x = 0 :=
  ⟨ν.norm_eq_zero x, fun hx ↦ hx ▸ ν.norm_zero⟩

@[simp]
theorem norm_neg (ν : VectorSpaceNorm 𝕜 V) (x : V) : ν.toNorm (-x) = ν.toNorm x := by
  have h := ν.norm_smul (-1 : 𝕜) x
  simpa using h

/-- Linear interpolation `(1 - t) ‖x‖₀ + t ‖x‖₁` of two norms `ν₀, ν₁` on `V` for `t ∈ [0, 1]`. -/
def interp (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) (t : Set.Icc (0 : ℝ) 1) : VectorSpaceNorm 𝕜 V where
  toNorm x := (1 - t.1) * ν₀.toNorm x + t.1 * ν₁.toNorm x
  norm_nonneg x := by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
    exact add_nonneg (mul_nonneg ht1 (ν₀.norm_nonneg x)) (mul_nonneg ht0 (ν₁.norm_nonneg x))
  norm_eq_zero x hx := by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
    have h0 : 0 ≤ (1 - t.1) * ν₀.toNorm x := mul_nonneg ht1 (ν₀.norm_nonneg x)
    have h1 : 0 ≤ t.1 * ν₁.toNorm x := mul_nonneg ht0 (ν₁.norm_nonneg x)
    have hmul0 : (1 - t.1) * ν₀.toNorm x = 0 := by linarith
    have hmul1 : t.1 * ν₁.toNorm x = 0 := by linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have h1m : 1 - t.1 ≠ 0 := by linarith
      exact ν₀.norm_eq_zero x ((mul_eq_zero.mp hmul0).resolve_left h1m)
    · exact ν₁.norm_eq_zero x ((mul_eq_zero.mp hmul1).resolve_left ht_pos.ne')
  norm_add_le x y := by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
    have h0 := mul_le_mul_of_nonneg_left (ν₀.norm_add_le x y) ht1
    have h1 := mul_le_mul_of_nonneg_left (ν₁.norm_add_le x y) ht0
    linarith
  norm_smul c x := by
    rw [ν₀.norm_smul, ν₁.norm_smul]
    ring

@[simp]
theorem toNorm_interp (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) (t : Set.Icc (0 : ℝ) 1) (x : V) :
    (ν₀.interp ν₁ t).toNorm x = (1 - t.1) * ν₀.toNorm x + t.1 * ν₁.toNorm x := by rfl

end VectorSpaceNorm

/-- Type synonym equipping a `𝕜`-vector space `V` with the normed space structure induced by
`ν : VectorSpaceNorm 𝕜 V`, isolated from any preexisting norm on `V`. -/
@[ext]
structure WithNorm {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]
    (ν : VectorSpaceNorm 𝕜 V) : Type v where
  /-- The underlying vector in `V`. -/
  val : V

namespace WithNorm

variable {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]
  {ν : VectorSpaceNorm 𝕜 V}

noncomputable instance instNormedAddCommGroupWithNorm : NormedAddCommGroup (WithNorm ν) :=
  let _ : AddCommGroup (WithNorm ν) :=
    { zero := ⟨0⟩
      add := fun x y ↦ ⟨x.val + y.val⟩
      neg := fun x ↦ ⟨-x.val⟩
      sub := fun x y ↦ ⟨x.val - y.val⟩
      add_assoc := fun a b c ↦ WithNorm.ext (add_assoc a.val b.val c.val)
      zero_add := fun a ↦ WithNorm.ext (zero_add a.val)
      add_zero := fun a ↦ WithNorm.ext (add_zero a.val)
      nsmul := fun n x ↦ ⟨n • x.val⟩
      nsmul_zero := fun x ↦ WithNorm.ext (zero_nsmul x.val)
      nsmul_succ := fun n x ↦ WithNorm.ext (succ_nsmul x.val n)
      zsmul := fun z x ↦ ⟨z • x.val⟩
      zsmul_zero' := fun x ↦ WithNorm.ext (zero_zsmul x.val)
      zsmul_succ' := fun n x ↦ WithNorm.ext (SubNegMonoid.zsmul_succ' n x.val)
      zsmul_neg' := fun n x ↦ WithNorm.ext (SubNegMonoid.zsmul_neg' n x.val)
      neg_add_cancel := fun a ↦ WithNorm.ext (neg_add_cancel a.val)
      add_comm := fun a b ↦ WithNorm.ext (add_comm a.val b.val)
      sub_eq_add_neg := fun a b ↦ WithNorm.ext (sub_eq_add_neg a.val b.val) }
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ν.toNorm x.val
      map_zero' := ν.norm_zero
      add_le' := fun x y ↦ ν.norm_add_le x.val y.val
      neg' := fun x ↦ ν.norm_neg x.val
      eq_zero_of_map_eq_zero' := fun x hx ↦ WithNorm.ext (ν.norm_eq_zero x.val hx) }

noncomputable instance instModuleWithNorm : Module 𝕜 (WithNorm ν) where
  smul c x := ⟨c • x.val⟩
  one_smul a := WithNorm.ext (one_smul 𝕜 a.val)
  mul_smul c d a := WithNorm.ext (mul_smul c d a.val)
  smul_zero c := WithNorm.ext (smul_zero c)
  smul_add c a b := WithNorm.ext (smul_add c a.val b.val)
  add_smul c d a := WithNorm.ext (add_smul c d a.val)
  zero_smul a := WithNorm.ext (zero_smul 𝕜 a.val)

noncomputable instance instNormedSpaceWithNorm : NormedSpace 𝕜 (WithNorm ν) where
  norm_smul_le c x := by
    change ν.toNorm (c • x.val) ≤ ‖c‖ * ν.toNorm x.val
    exact (ν.norm_smul c x.val).le

@[simp]
theorem val_zero : (0 : WithNorm ν).val = 0 := rfl

@[simp]
theorem val_add (x y : WithNorm ν) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_neg (x : WithNorm ν) : (-x).val = -x.val := rfl

@[simp]
theorem val_sub (x y : WithNorm ν) : (x - y).val = x.val - y.val := rfl

@[simp]
theorem val_smul (c : 𝕜) (x : WithNorm ν) : (c • x).val = c • x.val := rfl

@[simp]
theorem norm_eq (x : WithNorm ν) : ‖x‖ = ν.toNorm x.val := rfl

/-- The canonical `𝕜`-linear equivalence `WithNorm ν ≃ₗ[𝕜] V`. -/
@[expose] noncomputable def linearEquiv (ν : VectorSpaceNorm 𝕜 V) : WithNorm ν ≃ₗ[𝕜] V where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem linearEquiv_apply (ν : VectorSpaceNorm 𝕜 V) (x : WithNorm ν) :
    linearEquiv ν x = x.val := rfl

@[simp]
theorem linearEquiv_symm_apply (ν : VectorSpaceNorm 𝕜 V) (v : V) :
    (linearEquiv ν).symm v = ⟨v⟩ := rfl

/-- The identity `𝕜`-linear equivalence between two norms on the same vector space `V`. -/
@[expose] noncomputable def idLinearEquiv (ν₁ ν₂ : VectorSpaceNorm 𝕜 V) :
    WithNorm ν₁ ≃ₗ[𝕜] WithNorm ν₂ :=
  (linearEquiv ν₁).trans (linearEquiv ν₂).symm

@[simp]
theorem idLinearEquiv_apply (ν₁ ν₂ : VectorSpaceNorm 𝕜 V) (x : WithNorm ν₁) :
    (idLinearEquiv ν₁ ν₂ x).val = x.val := rfl

@[simp]
theorem idLinearEquiv_symm (ν₁ ν₂ : VectorSpaceNorm 𝕜 V) :
    (idLinearEquiv ν₁ ν₂).symm = idLinearEquiv ν₂ ν₁ := rfl

instance instFiniteDimensionalWithNorm [FiniteDimensional 𝕜 V] :
    FiniteDimensional 𝕜 (WithNorm ν) :=
  (linearEquiv ν).symm.finiteDimensional

instance instNontrivialWithNorm [Nontrivial V] : Nontrivial (WithNorm ν) :=
  (linearEquiv ν).symm.injective.nontrivial

theorem finrank_eq (ν : VectorSpaceNorm 𝕜 V) :
    Module.finrank 𝕜 (WithNorm ν) = Module.finrank 𝕜 V :=
  (linearEquiv ν).finrank_eq

end WithNorm

namespace WithNorm

/-- Linear isometry equivalence between `WithNorm (VectorSpaceNorm.ofNormedSpace 𝕜 E)` and `E`. -/
@[expose] noncomputable def ofNormedSpaceEquiv (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    WithNorm (VectorSpaceNorm.ofNormedSpace 𝕜 E) ≃ₗᵢ[𝕜] E where
  toLinearEquiv := linearEquiv (VectorSpaceNorm.ofNormedSpace 𝕜 E)
  norm_map' x := by
    simp [VectorSpaceNorm.toNorm_ofNormedSpace]

variable {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

@[simp]
theorem ofNormedSpaceEquiv_apply {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : WithNorm (VectorSpaceNorm.ofNormedSpace 𝕜 E)) :
    ofNormedSpaceEquiv 𝕜 E x = x.val := rfl

@[simp]
theorem ofNormedSpaceEquiv_symm_apply {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : E) :
    (ofNormedSpaceEquiv 𝕜 E).symm x = ⟨x⟩ := rfl

/-- Linear isometry equivalence identifying the `t = 0` interpolated space with `WithNorm ν₀`. -/
@[expose] noncomputable def interpZeroEquiv (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) :
    WithNorm (ν₀.interp ν₁ ⟨0, by norm_num⟩) ≃ₗᵢ[𝕜] WithNorm ν₀ where
  toLinearEquiv := idLinearEquiv (ν₀.interp ν₁ ⟨0, by norm_num⟩) ν₀
  norm_map' x := by
    simp only [WithNorm.norm_eq, WithNorm.idLinearEquiv_apply, VectorSpaceNorm.toNorm_interp]
    ring

/-- Linear isometry equivalence identifying the `t = 1` interpolated space with `WithNorm ν₁`. -/
@[expose] noncomputable def interpOneEquiv (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) :
    WithNorm (ν₀.interp ν₁ ⟨1, by norm_num⟩) ≃ₗᵢ[𝕜] WithNorm ν₁ where
  toLinearEquiv := idLinearEquiv (ν₀.interp ν₁ ⟨1, by norm_num⟩) ν₁
  norm_map' x := by
    simp only [WithNorm.norm_eq, WithNorm.idLinearEquiv_apply, VectorSpaceNorm.toNorm_interp]
    ring

end WithNorm

/-! ### 2. Minkowski Gauge Constructor for Compact Convex Balanced Bodies -/

namespace VectorSpaceNorm

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The Minkowski gauge norm `gauge B` associated with a compact, convex, `𝕜`-balanced set `B`
containing an open ball around `0` in a `𝕜`-normed space `E`. -/
noncomputable def ofCompactConvexBalanced {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {B : Set E} (hcomp : IsCompact B)
    (hconv : Convex ℝ B) (hbal : Balanced 𝕜 B) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ⊆ B) : VectorSpaceNorm 𝕜 E where
  toNorm := gauge B
  norm_nonneg := gauge_nonneg
  norm_eq_zero x hx := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : E)
    have hR0 : 0 ≤ R := by
      have h0B : (0 : E) ∈ B := hball (Metric.mem_ball_self hr)
      have h0R := hR h0B
      simpa using h0R
    have hle : ∀ ε : ℝ, 0 < ε → ‖x‖ ≤ ε * R := fun ε hε ↦ by
      have hlt : gauge B x < ε := hx.symm ▸ hε
      have hB_nhds : B ∈ 𝓝 (0 : E) := Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball
      have habs : Absorbent ℝ B := absorbent_nhds_zero hB_nhds
      rcases exists_lt_of_gauge_lt habs hlt with ⟨t, ht0, htε, y, hyB, rfl⟩
      have hyR : ‖y‖ ≤ R := by simpa using hR hyB
      change ‖t • y‖ ≤ ε * R
      rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      exact mul_le_mul htε.le hyR (_root_.norm_nonneg y) hε.le
    have hnorm0 : ‖x‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hRpos : 0 < R + 1 := by linarith
      have hε : 0 < ‖x‖ / (2 * (R + 1)) := by positivity
      have h1 := hle _ hε
      have h2 : ‖x‖ / (2 * (R + 1)) * R < ‖x‖ := by
        have hRR : R < 2 * (R + 1) := by linarith
        calc ‖x‖ / (2 * (R + 1)) * R
            = ‖x‖ * (R / (2 * (R + 1))) := by ring
          _ < ‖x‖ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr hRR) hpos
          _ = ‖x‖ := mul_one _
      linarith
    exact _root_.norm_eq_zero.mp (le_antisymm hnorm0 (_root_.norm_nonneg x))
  norm_add_le :=
    gauge_add_le hconv
      (absorbent_nhds_zero (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball))
  norm_smul := gauge_smul hbal

/-- A vector lies in the closed unit ball of `VectorSpaceNorm.ofCompactConvexBalanced` if and
only if it belongs to `B`. -/
theorem toNorm_ofCompactConvexBalanced_le_one_iff {E : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {B : Set E} (hcomp : IsCompact B)
    (hconv : Convex ℝ B) (hbal : Balanced 𝕜 B) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ⊆ B) (x : E) :
    (ofCompactConvexBalanced hcomp hconv hbal hr hball).toNorm x ≤ 1 ↔ x ∈ B := by
  have hB_nhds : B ∈ 𝓝 (0 : E) := Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball
  change gauge B x ≤ 1 ↔ x ∈ B
  rw [gauge_le_one_iff_mem_closure hconv hB_nhds, hcomp.isClosed.closure_eq]

/-- The closed unit ball `{x | ν.toNorm x ≤ 1}` of `VectorSpaceNorm.ofCompactConvexBalanced` is
equal to `B`. -/
theorem closedBall_ofCompactConvexBalanced {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {B : Set E} (hcomp : IsCompact B)
    (hconv : Convex ℝ B) (hbal : Balanced 𝕜 B) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ⊆ B) :
    {x : E | (ofCompactConvexBalanced hcomp hconv hbal hr hball).toNorm x ≤ 1} = B := by
  ext x
  exact toNorm_ofCompactConvexBalanced_le_one_iff hcomp hconv hbal hr hball x

end VectorSpaceNorm

/-! ### 3. Banach–Mazur Distance Continuity and Lemma 5.1 -/

section NormInterpolation

variable {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

/-- If two norms `ν₁, ν₂` on `V` satisfy `a * ν₁ x ≤ ν₂ x ≤ b * ν₁ x` with `0 < a` and `0 < b`,
then `TauCeti.banachMazurDist 𝕜 (WithNorm ν₁) (WithNorm ν₂) ≤ b / a`. -/
theorem banachMazurDist_withNorm_le_of_bounds {ν₁ ν₂ : VectorSpaceNorm 𝕜 V} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlo : ∀ x, a * ν₁.toNorm x ≤ ν₂.toNorm x)
    (hhi : ∀ x, ν₂.toNorm x ≤ b * ν₁.toNorm x) :
    TauCeti.banachMazurDist 𝕜 (WithNorm ν₁) (WithNorm ν₂) ≤ b / a := by
  let f : WithNorm ν₁ →L[𝕜] WithNorm ν₂ :=
    (WithNorm.idLinearEquiv ν₁ ν₂).toLinearMap.mkContinuous b fun x ↦ hhi x.val
  let g : WithNorm ν₂ →L[𝕜] WithNorm ν₁ :=
    (WithNorm.idLinearEquiv ν₂ ν₁).toLinearMap.mkContinuous a⁻¹ fun x ↦ by
      change ν₁.toNorm x.val ≤ a⁻¹ * ν₂.toNorm x.val
      rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
      exact hlo x.val
  let T : WithNorm ν₁ ≃L[𝕜] WithNorm ν₂ :=
    { toLinearEquiv := WithNorm.idLinearEquiv ν₁ ν₂
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  have hT_norm : ‖(T : WithNorm ν₁ →L[𝕜] WithNorm ν₂)‖ ≤ b :=
    ContinuousLinearMap.opNorm_le_bound _ hb.le fun x ↦ hhi x.val
  have hTsymm_norm : ‖(T.symm : WithNorm ν₂ →L[𝕜] WithNorm ν₁)‖ ≤ a⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le) fun x ↦ by
      change ν₁.toNorm x.val ≤ a⁻¹ * ν₂.toNorm x.val
      rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
      exact hlo x.val
  calc TauCeti.banachMazurDist 𝕜 (WithNorm ν₁) (WithNorm ν₂)
      ≤ ‖(T : WithNorm ν₁ →L[𝕜] WithNorm ν₂)‖ * ‖(T.symm : WithNorm ν₂ →L[𝕜] WithNorm ν₁)‖ :=
        TauCeti.banachMazurDist_le T
    _ ≤ b * a⁻¹ := mul_le_mul hT_norm hTsymm_norm (norm_nonneg _) hb.le
    _ = b / a := by rw [div_eq_mul_inv]

/-- Continuity of `t ↦ d_BM(X_t, X_0)` on `[0, 1]` for linearly interpolated norms on a
finite-dimensional `𝕜`-vector space `V`. -/
theorem continuous_banachMazurDist_interp [FiniteDimensional 𝕜 V]
    (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t)) (WithNorm ν₀)) := by
  let T₀₁ : WithNorm ν₀ ≃L[𝕜] WithNorm ν₁ :=
    (WithNorm.idLinearEquiv ν₀ ν₁).toContinuousLinearEquiv
  let c₀ : ℝ := ‖(T₀₁.symm : WithNorm ν₁ →L[𝕜] WithNorm ν₀)‖ + 1
  let c₁ : ℝ := ‖(T₀₁ : WithNorm ν₀ →L[𝕜] WithNorm ν₁)‖ + 1
  let M : ℝ := max c₀ c₁
  have hc₀_ge : 1 ≤ c₀ := by linarith [norm_nonneg (T₀₁.symm : WithNorm ν₁ →L[𝕜] WithNorm ν₀)]
  have hM_ge : 1 ≤ M := hc₀_ge.trans (le_max_left c₀ c₁)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have h0_le : ∀ x : V, ν₀.toNorm x ≤ M * ν₁.toNorm x := fun x ↦ by
    have h := (T₀₁.symm : WithNorm ν₁ →L[𝕜] WithNorm ν₀).le_opNorm ⟨x⟩
    have hle : ‖(T₀₁.symm : WithNorm ν₁ →L[𝕜] WithNorm ν₀)‖ ≤ M :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left c₀ c₁)
    exact h.trans (mul_le_mul_of_nonneg_right hle (ν₁.norm_nonneg x))
  have h1_le : ∀ x : V, ν₁.toNorm x ≤ M * ν₀.toNorm x := fun x ↦ by
    have h := (T₀₁ : WithNorm ν₀ →L[𝕜] WithNorm ν₁).le_opNorm ⟨x⟩
    have hle : ‖(T₀₁ : WithNorm ν₀ →L[𝕜] WithNorm ν₁)‖ ≤ M :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right c₀ c₁)
    exact h.trans (mul_le_mul_of_nonneg_right hle (ν₀.norm_nonneg x))
  have hbound_t (t : Set.Icc (0 : ℝ) 1) (x : V) :
      ν₀.toNorm x ≤ M * (ν₀.interp ν₁ t).toNorm x ∧
      ν₁.toNorm x ≤ M * (ν₀.interp ν₁ t).toNorm x := by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
    have h0x : 0 ≤ ν₀.toNorm x := ν₀.norm_nonneg x
    have h1x : 0 ≤ ν₁.toNorm x := ν₁.norm_nonneg x
    have h0M := h0_le x
    have h1M := h1_le x
    have hM0 : ν₀.toNorm x ≤ M * ν₀.toNorm x := by nlinarith
    have hM1 : ν₁.toNorm x ≤ M * ν₁.toNorm x := by nlinarith
    simp only [VectorSpaceNorm.toNorm_interp]
    constructor
    · calc ν₀.toNorm x = (1 - t.1) * ν₀.toNorm x + t.1 * ν₀.toNorm x := by ring
        _ ≤ (1 - t.1) * (M * ν₀.toNorm x) + t.1 * (M * ν₁.toNorm x) :=
            add_le_add (mul_le_mul_of_nonneg_left hM0 ht1) (mul_le_mul_of_nonneg_left h0M ht0)
        _ = M * ((1 - t.1) * ν₀.toNorm x + t.1 * ν₁.toNorm x) := by ring
    · calc ν₁.toNorm x = (1 - t.1) * ν₁.toNorm x + t.1 * ν₁.toNorm x := by ring
        _ ≤ (1 - t.1) * (M * ν₀.toNorm x) + t.1 * (M * ν₁.toNorm x) :=
            add_le_add (mul_le_mul_of_nonneg_left h1M ht1) (mul_le_mul_of_nonneg_left hM1 ht0)
        _ = M * ((1 - t.1) * ν₀.toNorm x + t.1 * ν₁.toNorm x) := by ring
  have hdiff (t s : Set.Icc (0 : ℝ) 1) (x : V) :
      |(ν₀.interp ν₁ s).toNorm x - (ν₀.interp ν₁ t).toNorm x| ≤
        M * |s.1 - t.1| * (ν₀.interp ν₁ t).toNorm x := by
    have heq : (ν₀.interp ν₁ s).toNorm x - (ν₀.interp ν₁ t).toNorm x =
        (s.1 - t.1) * (ν₁.toNorm x - ν₀.toNorm x) := by
      simp only [VectorSpaceNorm.toNorm_interp]; ring
    rw [heq, abs_mul]
    have hbt := hbound_t t x
    have habs : |ν₁.toNorm x - ν₀.toNorm x| ≤ M * (ν₀.interp ν₁ t).toNorm x :=
      abs_le.mpr ⟨by linarith [ν₁.norm_nonneg x], by linarith [ν₀.norm_nonneg x]⟩
    calc |s.1 - t.1| * |ν₁.toNorm x - ν₀.toNorm x|
        ≤ |s.1 - t.1| * (M * (ν₀.interp ν₁ t).toNorm x) :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = M * |s.1 - t.1| * (ν₀.interp ν₁ t).toNorm x := by ring
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t)) (WithNorm ν₀)
  rw [continuous_iff_continuousAt]
  intro t
  let q : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ (1 + M * |s.1 - t.1|) / (1 - M * |s.1 - t.1|)
  have hcont_d : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ M * |s.1 - t.1|) :=
    continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs)
  have hd_tendsto : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ M * |s.1 - t.1|) (𝓝 t) (𝓝 0) := by
    simpa using hcont_d.tendsto t
  have hq_tendsto : Tendsto q (𝓝 t) (𝓝 1) := by
    have hnum : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ 1 + M * |s.1 - t.1|) (𝓝 t) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hd_tendsto
    have hden : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ 1 - M * |s.1 - t.1|) (𝓝 t) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hd_tendsto
    have hdiv : Tendsto q (𝓝 t) (𝓝 ((1 + 0) / (1 - 0))) :=
      (hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)).congr fun _ ↦ rfl
    simpa using hdiv
  have hlower_tendsto : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ f t / q s) (𝓝 t) (𝓝 (f t)) := by
    have hdiv : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ f t / q s) (𝓝 t) (𝓝 (f t / 1)) :=
      ((tendsto_const_nhds (x := f t)).div hq_tendsto one_ne_zero).congr fun _ ↦ rfl
    simpa using hdiv
  have hupper_tendsto : Tendsto (fun s : Set.Icc (0 : ℝ) 1 ↦ q s * f t) (𝓝 t) (𝓝 (f t)) := by
    simpa using hq_tendsto.mul (tendsto_const_nhds (x := f t))
  have hev : ∀ᶠ s in 𝓝 t, M * |s.1 - t.1| < 1 :=
    hd_tendsto.eventually (Iio_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [hev] with s hs
    have h1m : 0 < 1 - M * |s.1 - t.1| := sub_pos.mpr hs
    have h1p : 0 < 1 + M * |s.1 - t.1| := by positivity
    have hq_pos : 0 < q s := div_pos h1p h1m
    have hbm_ts : TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t))
        (WithNorm (ν₀.interp ν₁ s)) ≤ q s := by
      refine banachMazurDist_withNorm_le_of_bounds h1m h1p (fun x ↦ ?_) (fun x ↦ ?_)
      · have h := (abs_le.mp (hdiff t s x)).1
        linarith
      · have h := (abs_le.mp (hdiff t s x)).2
        linarith
    have hne : Nonempty (WithNorm (ν₀.interp ν₁ t) ≃L[𝕜] WithNorm (ν₀.interp ν₁ s)) :=
      ⟨(WithNorm.idLinearEquiv _ _).toContinuousLinearEquiv⟩
    have htri : f t ≤ TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t))
        (WithNorm (ν₀.interp ν₁ s)) * f s := TauCeti.banachMazurDist_triangle hne
    have hfs_nn : 0 ≤ f s := TauCeti.banachMazurDist_nonneg
    rw [div_le_iff₀ hq_pos]
    calc f t ≤ TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t))
          (WithNorm (ν₀.interp ν₁ s)) * f s := htri
      _ ≤ q s * f s := mul_le_mul_of_nonneg_right hbm_ts hfs_nn
      _ = f s * q s := mul_comm _ _
  · filter_upwards [hev] with s hs
    have h1m : 0 < 1 - M * |s.1 - t.1| := sub_pos.mpr hs
    have h1p : 0 < 1 + M * |s.1 - t.1| := by positivity
    have hbm_st : TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ s))
        (WithNorm (ν₀.interp ν₁ t)) ≤ q s := by
      rw [TauCeti.banachMazurDist_comm]
      refine banachMazurDist_withNorm_le_of_bounds h1m h1p (fun x ↦ ?_) (fun x ↦ ?_)
      · have h := (abs_le.mp (hdiff t s x)).1
        linarith
      · have h := (abs_le.mp (hdiff t s x)).2
        linarith
    have hne : Nonempty (WithNorm (ν₀.interp ν₁ s) ≃L[𝕜] WithNorm (ν₀.interp ν₁ t)) :=
      ⟨(WithNorm.idLinearEquiv _ _).toContinuousLinearEquiv⟩
    have htri : f s ≤ TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ s))
        (WithNorm (ν₀.interp ν₁ t)) * f t := TauCeti.banachMazurDist_triangle hne
    exact htri.trans (mul_le_mul_of_nonneg_right hbm_st TauCeti.banachMazurDist_nonneg)

/-- **Lemma 5.1**: if `ν₀` and `ν₁` are two norms on a
finite-dimensional nontrivial `𝕜`-vector space `V` such that `WithNorm ν₀` and `WithNorm ν₁` are
not linearly isometric, then among the linearly interpolated spaces `WithNorm (ν₀.interp ν₁ t)`
(`t ∈ [0, 1]`) there is a subset `S ⊆ [0, 1]` of cardinality continuum consisting of pairwise
non-isometric spaces. -/
theorem exists_continuum_pairwise_nonisometric_interpNorm [FiniteDimensional 𝕜 V] [Nontrivial V]
    (ν₀ ν₁ : VectorSpaceNorm 𝕜 V) (hnoniso : IsEmpty (WithNorm ν₀ ≃ₗᵢ[𝕜] WithNorm ν₁)) :
    ∃ S : Set (Set.Icc (0 : ℝ) 1),
      Cardinal.mk S = Cardinal.continuum ∧
      S.Pairwise fun t₁ t₂ ↦
        IsEmpty (WithNorm (ν₀.interp ν₁ t₁) ≃ₗᵢ[𝕜] WithNorm (ν₀.interp ν₁ t₂)) := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    TauCeti.banachMazurDist 𝕜 (WithNorm (ν₀.interp ν₁ t)) (WithNorm ν₀)
  have hf_cont : Continuous f := continuous_banachMazurDist_interp ν₀ ν₁
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hf0 : f t₀ = 1 :=
    (WithNorm.interpZeroEquiv ν₀ ν₁).banachMazurDist_eq_one
  have hf1_ge : 1 ≤ f t₁ :=
    TauCeti.one_le_banachMazurDist ⟨(WithNorm.idLinearEquiv _ _).toContinuousLinearEquiv⟩
  have hf1_ne : f t₁ ≠ 1 := by
    intro h1
    have h1' : TauCeti.banachMazurDist 𝕜 (WithNorm ν₁) (WithNorm ν₀) = 1 := by
      rwa [← (WithNorm.interpOneEquiv ν₀ ν₁).banachMazurDist_congr_left]
    obtain ⟨e⟩ := (TauCeti.banachMazurDist_eq_one_iff (𝕜 := 𝕜)).mp h1'
    exact hnoniso.false e.symm
  have hf1_gt : 1 < f t₁ := lt_of_le_of_ne hf1_ge hf1_ne.symm
  let g : ℝ → ℝ := fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_cont : Continuous g := hf_cont.comp continuous_projIcc
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [Set.projIcc_left]
    exact hf0
  have hg1 : g 1 = f t₁ := by
    dsimp [g]
    rw [Set.projIcc_right]
  have hivt : Set.Icc (1 : ℝ) (f t₁) ⊆ Set.range f := by
    intro r hr
    rw [← hg0, ← hg1] at hr
    obtain ⟨x, _, hgx⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hr
    exact ⟨Set.projIcc 0 1 zero_le_one x, hgx⟩
  choose φ hφ using fun r : Set.Icc (1 : ℝ) (f t₁) ↦ hivt r.2
  have hφ_inj : Function.Injective φ := fun r₁ r₂ h ↦ Subtype.ext <| by
    rw [← hφ r₁, ← hφ r₂, h]
  refine ⟨Set.range φ, ?_, ?_⟩
  · rw [← Cardinal.mk_congr (Equiv.ofInjective φ hφ_inj)]
    exact Cardinal.mk_Icc_real hf1_gt
  · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg φ h)
    refine ⟨fun e ↦ hr_ne (Subtype.ext ?_)⟩
    rw [← hφ r₁, ← hφ r₂]
    exact e.banachMazurDist_congr_left

end NormInterpolation

/-! ### 4. Strong Dual Preservation of Non-Isometry in Finite Dimensions -/

section DualNonIsometry

/-- Contravariant linear isometry equivalence on strong duals induced by a linear isometry
equivalence `e : E ≃ₗᵢ[𝕜] F`. -/
def strongDualLinearIsometryEquiv {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) : StrongDual 𝕜 F ≃ₗᵢ[𝕜] StrongDual 𝕜 E where
  toFun g := g.comp e.toLinearIsometry.toContinuousLinearMap
  invFun f := f.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv g := by
    ext y
    simp
  right_inv f := by
    ext x
    simp
  map_add' _ _ := by
    ext x
    simp
  map_smul' _ _ := by
    ext x
    simp
  norm_map' g := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
      simpa [e.norm_map] using g.le_opNorm (e x)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := (g.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)
      simpa [e.symm.norm_map] using h

/-- Canonical linear isometry equivalence `E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` for a
finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}`. -/
noncomputable def doubleDualLinearIsometryEquiv (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Two finite-dimensional normed spaces over `𝕜 ∈ {ℝ, ℂ}` are linearly isometric if and only if
their strong duals are linearly isometric. -/
theorem nonempty_strongDual_linearIsometryEquiv_iff {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    Nonempty (StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F) ↔ Nonempty (E ≃ₗᵢ[𝕜] F) :=
  ⟨fun ⟨e⟩ ↦ ⟨(doubleDualLinearIsometryEquiv 𝕜 E).trans
    ((strongDualLinearIsometryEquiv e.symm).trans (doubleDualLinearIsometryEquiv 𝕜 F).symm)⟩,
    fun ⟨e⟩ ↦ ⟨strongDualLinearIsometryEquiv e.symm⟩⟩

/-- If two finite-dimensional normed spaces over `𝕜 ∈ {ℝ, ℂ}` are not linearly isometric, then
neither are their strong duals. -/
theorem isEmpty_strongDual_linearIsometryEquiv_of_isEmpty {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (h : IsEmpty (E ≃ₗᵢ[𝕜] F)) :
    IsEmpty (StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F) :=
  ⟨fun e ↦ h.false ((nonempty_strongDual_linearIsometryEquiv_iff.mp ⟨e⟩).some)⟩

end DualNonIsometry

end Papers.arxiv_2505_24526
