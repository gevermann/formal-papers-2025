module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.HomotopyGroupIso
public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Octahedral Model of the `2`-Sphere and Explicit Face Spheres

This module formalizes the octahedral simplicial complex modeling the `2`-sphere `S²`, its
explicit geometric realization homeomorphism `|X| ≃ₜ S²`, the degree isomorphisms
`π₂(|X|, -e₁) ≃* Multiplicative ℤ` and `F(X, -e₁) ≃* Multiplicative ℤ`, the `6 × 5`
null-homotopic face sphere omitting `-e₂`, and the `5 × 5` generator face sphere of Lupton,
Scoville, and Staecker (`arXiv:2503.23651v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_23651.OctahedronVertex`, `Papers.arxiv_2503_23651.octahedronGraph`,
  `Papers.arxiv_2503_23651.octahedronComplex`:
  the six signed basis vertices `±e₁, ±e₂, ±e₃`, the octahedral `1`-skeleton, and its clique
  complex with `6` vertices, `12` one-simplices, and `8` two-simplices.
- `Papers.arxiv_2503_23651.octahedronRealizationHomeomorphSphere`:
  the radial `ℓ₁`-to-`ℓ₂` homeomorphism `Realization octahedronComplex ≃ₜ S²` sending
  `vertex negE1` to `octahedronSphereBasepoint = -e₁`.
- `Papers.arxiv_2503_23651.octahedronPi2MulEquivInt`,
  `Papers.arxiv_2503_23651.octahedronFaceGroupMulEquivInt`,
  `Papers.arxiv_2503_23651.octahedronLoopToSphere`:
  the group isomorphisms `π_ 2 (Realization octahedronComplex) (vertex negE1) ≃* Multiplicative ℤ`
  and `FaceGroup octahedronComplex negE1 ≃* Multiplicative ℤ` agreeing with
  `ContinuousMap.sphereDegree`.
- `Papers.arxiv_2503_23651.fig3FaceSphere`,
  `Papers.arxiv_2503_23651.faceGroup_mk_fig3FaceSphere`,
  `Papers.arxiv_2503_23651.pi2_mk_fig3FaceSphere`:
  the `6 × 5` face sphere omitting `-e₂` and both combinatorial and topological proofs of its
  triviality.
- `Papers.arxiv_2503_23651.fig15FaceSphere`,
  `Papers.arxiv_2503_23651.abs_sphereDegree_fig15FaceSphere`,
  `Papers.arxiv_2503_23651.zpowers_pi2_mk_fig15FaceSphere`,
  `Papers.arxiv_2503_23651.zpowers_faceGroup_mk_fig15FaceSphere`:
  the `5 × 5` generator face sphere, degree computation via quadrant antipodal avoidance, and
  proofs that its class generates both `π_ 2 |octahedronComplex| (vertex negE1)` and
  `FaceGroup octahedronComplex negE1`.

## Source correspondence

- `\label{ex: sphere S2}`, `\label{fig: triangulation of S^2}`
  (`main.tex`, lines 226–251):
  `OctahedronVertex`, `octahedronGraph`, `octahedronComplex`, `mem_octahedronComplex`,
  `card_octahedronVertex`, `card_oneSimplices_octahedronComplex`,
  `card_twoSimplices_octahedronComplex`, `card_le_three_of_mem_octahedronComplex`,
  `octahedronRealizationHomeomorphSphere`.
- `\label{fig: simplicial map}` (`main.tex`, lines 255–343):
  `fig3FaceSphere`, `negE2_notMem_range_fig3FaceSphere`.
- Concluding octahedral example and `\label{fig: Generator F(X)}`
  (`main.tex`, lines 2200–2245):
  `octahedronPi2MulEquivInt`, `octahedronFaceGroupMulEquivInt`,
  `faceGroup_mk_eq_one_of_notMem_range`, `faceGroup_mk_fig3FaceSphere`,
  `sphereDegree_fig3FaceSphere`, `pi2_mk_fig3FaceSphere`, `fig15FaceSphere`,
  `abs_sphereDegree_fig15FaceSphere`, `zpowers_pi2_mk_fig15FaceSphere`,
  `zpowers_faceGroup_mk_fig15FaceSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open scoped unitInterval Topology
open Metric Topology.Homotopy PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Octahedral Simplicial Complex -/

/-- Vertex type `Fin 3 × Bool` of the octahedral `2`-sphere, representing the six signed standard
basis vectors `±e₁, ±e₂, ±e₃` of `ℝ³`. -/
abbrev OctahedronVertex : Type := Fin 3 × Bool

/-- Positive first standard basis vertex `+e₁` of the octahedron. -/
def posE1 : OctahedronVertex := (0, true)

/-- Negative first standard basis vertex `-e₁` of the octahedron (chosen basepoint `x₀`). -/
def negE1 : OctahedronVertex := (0, false)

/-- Positive second standard basis vertex `+e₂` of the octahedron. -/
def posE2 : OctahedronVertex := (1, true)

/-- Negative second standard basis vertex `-e₂` of the octahedron. -/
def negE2 : OctahedronVertex := (1, false)

/-- Positive third standard basis vertex `+e₃` of the octahedron. -/
def posE3 : OctahedronVertex := (2, true)

/-- Negative third standard basis vertex `-e₃` of the octahedron. -/
def negE3 : OctahedronVertex := (2, false)

theorem posE1_def : posE1 = (0, true) := by rfl
theorem negE1_def : negE1 = (0, false) := by rfl
theorem posE2_def : posE2 = (1, true) := by rfl
theorem negE2_def : negE2 = (1, false) := by rfl
theorem posE3_def : posE3 = (2, true) := by rfl
theorem negE3_def : negE3 = (2, false) := by rfl

/-- Antipodal involution `(k, b) ↦ (k, !b)` on `OctahedronVertex`. -/
def octahedronAntipode (v : OctahedronVertex) : OctahedronVertex := (v.1, !v.2)

theorem octahedronAntipode_def (v : OctahedronVertex) :
    octahedronAntipode v = (v.1, !v.2) := by rfl

@[simp, grind =]
theorem fst_octahedronAntipode (v : OctahedronVertex) :
    (octahedronAntipode v).1 = v.1 := by rfl

@[simp, grind =]
theorem snd_octahedronAntipode (v : OctahedronVertex) :
    (octahedronAntipode v).2 = !v.2 := by rfl

@[simp]
theorem octahedronAntipode_octahedronAntipode (v : OctahedronVertex) :
    octahedronAntipode (octahedronAntipode v) = v := by
  cases v; simp [octahedronAntipode]

theorem octahedronAntipode_ne_self (v : OctahedronVertex) : octahedronAntipode v ≠ v := by
  rcases v with ⟨k, b⟩
  intro h
  have hsnd := congrArg Prod.snd h
  rw [snd_octahedronAntipode] at hsnd
  cases b <;> simp at hsnd

/-- The octahedron has `6` vertices. -/
theorem card_octahedronVertex : Fintype.card OctahedronVertex = 6 := by decide

/-- One-skeleton graph of the octahedron: two signed basis vertices are adjacent iff they lie on
distinct coordinate axes (equivalently, are neither equal nor antipodal). -/
def octahedronGraph : SimpleGraph OctahedronVertex where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ Ne.symm h⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

@[simp, grind =]
theorem octahedronGraph_adj {u v : OctahedronVertex} :
    octahedronGraph.Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- Two octahedral vertices are adjacent iff they are neither equal nor antipodal. -/
theorem octahedronGraph_adj_iff_ne_and_ne_antipode {u v : OctahedronVertex} :
    octahedronGraph.Adj u v ↔ u ≠ v ∧ u ≠ octahedronAntipode v := by
  rcases u with ⟨k₁, b₁⟩
  rcases v with ⟨k₂, b₂⟩
  rw [octahedronGraph_adj, octahedronAntipode_def]
  dsimp only
  constructor
  · intro h
    exact ⟨fun heq ↦ h (congrArg Prod.fst heq), fun heq ↦ h (congrArg Prod.fst heq)⟩
  · rintro ⟨hne, hanti⟩ hk
    subst hk
    cases b₁ <;> cases b₂ <;> simp_all

/-- The octahedral abstract simplicial complex modeling `S²`, realized as the clique complex of
`octahedronGraph`. -/
def octahedronComplex : AbstractSimplicialComplex OctahedronVertex :=
  octahedronGraph.cliqueComplex

theorem octahedronComplex_def : octahedronComplex = octahedronGraph.cliqueComplex := by rfl

/-- A finite set of octahedral vertices forms a simplex iff it is nonempty and contains at most
one vertex on each coordinate axis (no antipodal pair `{(k, true), (k, false)}`). -/
@[simp, grind =]
theorem mem_octahedronComplex {s : Finset OctahedronVertex} :
    s ∈ octahedronComplex ↔ s.Nonempty ∧ ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u = v := by
  rw [octahedronComplex_def, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv hk ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · by_contra huv
    exact h hu hv huv hk
  · exact fun hk ↦ huv (h u hu v hv hk)

/-- Decidability of face membership in `octahedronComplex`. -/
instance instDecidablePredMemOctahedronComplex : DecidablePred (· ∈ octahedronComplex) :=
  fun _ ↦ decidable_of_iff' _ mem_octahedronComplex

/-- Every simplex of `octahedronComplex` has cardinality at most `3` (dimension at most `2`). -/
theorem card_le_three_of_mem_octahedronComplex {s : Finset OctahedronVertex}
    (hs : s ∈ octahedronComplex) : s.card ≤ 3 := by
  obtain ⟨_, hinj⟩ := mem_octahedronComplex.mp hs
  have hcard : (s.image Prod.fst).card = s.card :=
    Finset.card_image_iff.mpr fun u hu v hv hk ↦ hinj u hu v hv hk
  rw [← hcard]
  exact (Finset.card_le_univ (s.image Prod.fst)).trans (by simp)

/-- The octahedral complex has `6` zero-simplices. -/
theorem card_zeroSimplices_octahedronComplex :
    (Finset.univ.filter fun s : Finset OctahedronVertex ↦
      s ∈ octahedronComplex ∧ s.card = 1).card = 6 := by decide

/-- The octahedral complex has `12` one-simplices. -/
theorem card_oneSimplices_octahedronComplex :
    (Finset.univ.filter fun s : Finset OctahedronVertex ↦
      s ∈ octahedronComplex ∧ s.card = 2).card = 12 := by decide

/-- The octahedral complex has `8` two-simplices. -/
theorem card_twoSimplices_octahedronComplex :
    (Finset.univ.filter fun s : Finset OctahedronVertex ↦
      s ∈ octahedronComplex ∧ s.card = 3).card = 8 := by decide

/-! ### 2. Explicit Homeomorphism `|octahedronComplex| ≃ₜ S²` -/

noncomputable section

/-- Chosen basepoint `-e₁` on the unit `2`-sphere in `EuclideanSpace ℝ (Fin 3)`. -/
def octahedronSphereBasepoint : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩

theorem octahedronSphereBasepoint_def :
    octahedronSphereBasepoint = ⟨-EuclideanSpace.single 0 1, by simp⟩ := by rfl

@[simp]
theorem coe_octahedronSphereBasepoint :
    (octahedronSphereBasepoint : EuclideanSpace ℝ (Fin 3)) = -EuclideanSpace.single 0 1 := by rfl

/-- Linear realization vector `∑ k, (z(k, true) - z(k, false)) e_k` on the `ℓ₁`-unit octahedron
in `EuclideanSpace ℝ (Fin 3)`. -/
def octahedronVec (z : Realization octahedronComplex) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ z.1 (k, true) - z.1 (k, false)

theorem octahedronVec_def (z : Realization octahedronComplex) :
    octahedronVec z = WithLp.toLp 2 fun k ↦ z.1 (k, true) - z.1 (k, false) := by rfl

@[simp, grind =]
theorem octahedronVec_apply (z : Realization octahedronComplex) (k : Fin 3) :
    octahedronVec z k = z.1 (k, true) - z.1 (k, false) := by rfl

/-- On any point of `Realization octahedronComplex`, at least one of the antipodal coordinates
`(k, true)` and `(k, false)` vanishes. -/
theorem octahedronRealization_coord_eq_zero (z : Realization octahedronComplex) (k : Fin 3) :
    z.1 (k, true) = 0 ∨ z.1 (k, false) = 0 := by
  by_contra h
  push Not at h
  have ht : (k, true) ∈ z.1.support := Finsupp.mem_support_iff.mpr h.1
  have hf : (k, false) ∈ z.1.support := Finsupp.mem_support_iff.mpr h.2
  have hinj := (mem_octahedronComplex.mp (support_mem octahedronComplex z)).2
  have heq := hinj (k, true) ht (k, false) hf rfl
  simp at heq

theorem abs_octahedronVec_apply (z : Realization octahedronComplex) (k : Fin 3) :
    |octahedronVec z k| = z.1 (k, true) + z.1 (k, false) := by
  have hpos_t := Realization.nonneg octahedronComplex z (k, true)
  have hpos_f := Realization.nonneg octahedronComplex z (k, false)
  rcases octahedronRealization_coord_eq_zero z k with ht | hf
  · rw [octahedronVec_apply, ht, zero_sub, zero_add, abs_neg, abs_of_nonneg hpos_f]
  · rw [octahedronVec_apply, hf, sub_zero, add_zero, abs_of_nonneg hpos_t]

theorem max_octahedronVec_zero (z : Realization octahedronComplex) (k : Fin 3) :
    max (octahedronVec z k) 0 = z.1 (k, true) := by
  have hpos_t := Realization.nonneg octahedronComplex z (k, true)
  have hpos_f := Realization.nonneg octahedronComplex z (k, false)
  rcases octahedronRealization_coord_eq_zero z k with ht | hf
  · rw [octahedronVec_apply, ht, zero_sub, max_eq_right (by linarith)]
  · rw [octahedronVec_apply, hf, sub_zero, max_eq_left hpos_t]

theorem max_neg_octahedronVec_zero (z : Realization octahedronComplex) (k : Fin 3) :
    max (-octahedronVec z k) 0 = z.1 (k, false) := by
  have hpos_t := Realization.nonneg octahedronComplex z (k, true)
  have hpos_f := Realization.nonneg octahedronComplex z (k, false)
  rcases octahedronRealization_coord_eq_zero z k with ht | hf
  · rw [octahedronVec_apply, ht, zero_sub, neg_neg, max_eq_left hpos_f]
  · rw [octahedronVec_apply, hf, sub_zero, max_eq_right (by linarith)]

/-- Every point of `Realization octahedronComplex` lies on the `ℓ₁`-unit sphere in `ℝ³`. -/
theorem sum_abs_octahedronVec (z : Realization octahedronComplex) :
    ∑ k : Fin 3, |octahedronVec z k| = 1 := by
  have hsum : ∑ v : OctahedronVertex, z.1 v = 1 := by
    have h := Realization.sum_eq_one octahedronComplex z
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  calc
    ∑ k : Fin 3, |octahedronVec z k| = ∑ k : Fin 3, (z.1 (k, true) + z.1 (k, false)) :=
      Finset.sum_congr rfl fun k _ ↦ abs_octahedronVec_apply z k
    _ = ∑ v : OctahedronVertex, z.1 v := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
    _ = 1 := hsum

theorem octahedronVec_ne_zero (z : Realization octahedronComplex) : octahedronVec z ≠ 0 := by
  intro h
  have hsum := sum_abs_octahedronVec z
  simp [h] at hsum

theorem norm_octahedronVec_pos (z : Realization octahedronComplex) : 0 < ‖octahedronVec z‖ :=
  norm_pos_iff.mpr (octahedronVec_ne_zero z)

private theorem continuous_octahedronVec : Continuous octahedronVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  exact (((continuous_apply (k, true)).comp (continuous_realization_coe octahedronComplex)).sub
    ((continuous_apply (k, false)).comp (continuous_realization_coe octahedronComplex)))

private def octahedronToSphere (z : Realization octahedronComplex) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖octahedronVec z‖⁻¹ • octahedronVec z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_octahedronVec_pos z).ne']⟩

private theorem continuous_octahedronToSphere : Continuous octahedronToSphere := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_octahedronVec.norm.inv₀ fun z ↦
    (norm_octahedronVec_pos z).ne').smul continuous_octahedronVec)

private def l1NormFin3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin 3, |x k|

private theorem l1NormFin3_pos_of_mem_sphere (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < l1NormFin3 u.1 := by
  have hne : u.1 ≠ 0 := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    simp [h0] at hnorm
  have hex : ∃ k : Fin 3, u.1 k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ abs_nonneg (u.1 k)) ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩

private def sphereToOctahedronFinsupp (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    OctahedronVertex →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun v ↦
    if v.2 then max (u.1 v.1 / l1NormFin3 u.1) 0 else max (-u.1 v.1 / l1NormFin3 u.1) 0

private theorem sphereToOctahedronFinsupp_apply (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (k : Fin 3) (b : Bool) :
    sphereToOctahedronFinsupp u (k, b) =
      if b then max (u.1 k / l1NormFin3 u.1) 0 else max (-u.1 k / l1NormFin3 u.1) 0 := rfl

private def sphereToOctahedron (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Realization octahedronComplex := by
  refine ⟨sphereToOctahedronFinsupp u, ?_⟩
  have hs : 0 < l1NormFin3 u.1 := l1NormFin3_pos_of_mem_sphere u
  have hnonneg : ∀ v : OctahedronVertex, 0 ≤ sphereToOctahedronFinsupp u v := by
    rintro ⟨k, b⟩
    rw [sphereToOctahedronFinsupp_apply]
    cases b <;> positivity
  have hsum : (sphereToOctahedronFinsupp u).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hcoord (k : Fin 3) :
        ∑ b : Bool, sphereToOctahedronFinsupp u (k, b) = |u.1 k| / l1NormFin3 u.1 := by
      rw [Fintype.sum_bool, sphereToOctahedronFinsupp_apply, sphereToOctahedronFinsupp_apply]
      simp only [↓reduceIte, Bool.false_eq_true]
      rcases le_total 0 (u.1 k) with hk | hk
      · have h1 : 0 ≤ u.1 k / l1NormFin3 u.1 := div_nonneg hk hs.le
        have h2 : -u.1 k / l1NormFin3 u.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
        rw [max_eq_left h1, max_eq_right h2, add_zero, abs_of_nonneg hk]
      · have h1 : u.1 k / l1NormFin3 u.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk hs.le
        have h2 : 0 ≤ -u.1 k / l1NormFin3 u.1 := div_nonneg (by linarith) hs.le
        rw [max_eq_right h1, max_eq_left h2, zero_add, abs_of_nonpos hk]
    calc
      ∑ k : Fin 3, ∑ b : Bool, sphereToOctahedronFinsupp u (k, b) =
          ∑ k : Fin 3, |u.1 k| / l1NormFin3 u.1 :=
        Finset.sum_congr rfl fun k _ ↦ hcoord k
      _ = l1NormFin3 u.1 / l1NormFin3 u.1 := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hs.ne'
  have hsupp : (sphereToOctahedronFinsupp u).support ∈ octahedronComplex := by
    rw [mem_octahedronComplex]
    refine ⟨?_, fun v₁ hv₁ v₂ hv₂ hk ↦ ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      rw [hne] at hsum
      simp at hsum
    · rcases v₁ with ⟨k₁, b₁⟩
      rcases v₂ with ⟨k₂, b₂⟩
      dsimp only at hk
      subst hk
      by_cases hb : b₁ = b₂
      · exact Prod.ext rfl hb
      · exfalso
        rw [Finsupp.mem_support_iff] at hv₁ hv₂
        cases b₁ <;> cases b₂
        · exact hb rfl
        · rw [sphereToOctahedronFinsupp_apply] at hv₁ hv₂
          simp only [↓reduceIte, Bool.false_eq_true] at hv₁ hv₂
          rcases le_total 0 (u.1 k₁) with hk₁ | hk₁
          · exact hv₁ (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))
          · exact hv₂ (max_eq_right (div_nonpos_of_nonpos_of_nonneg hk₁ hs.le))
        · rw [sphereToOctahedronFinsupp_apply] at hv₁ hv₂
          simp only [↓reduceIte, Bool.false_eq_true] at hv₁ hv₂
          rcases le_total 0 (u.1 k₁) with hk₁ | hk₁
          · exact hv₂ (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))
          · exact hv₁ (max_eq_right (div_nonpos_of_nonpos_of_nonneg hk₁ hs.le))
        · exact hb rfl
  rw [mem_realization_iff]
  refine ⟨(sphereToOctahedronFinsupp u).support, hsupp, ?_⟩
  simp only [Finset.coe_image, mem_standardSimplex_iff]
  exact ⟨hnonneg, hsum, Finset.Subset.refl _⟩

private def octahedronRealizationEquivSphere :
    Realization octahedronComplex ≃ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun := octahedronToSphere
  invFun := sphereToOctahedron
  left_inv z := by
    have hn : 0 < ‖octahedronVec z‖ := norm_octahedronVec_pos z
    have hl1 : l1NormFin3 (octahedronToSphere z).1 = ‖octahedronVec z‖⁻¹ := by
      unfold l1NormFin3 octahedronToSphere
      calc
        ∑ k : Fin 3, |(‖octahedronVec z‖⁻¹ • octahedronVec z) k| =
            ∑ k : Fin 3, ‖octahedronVec z‖⁻¹ * |octahedronVec z k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn)]
        _ = ‖octahedronVec z‖⁻¹ * ∑ k : Fin 3, |octahedronVec z k| := (Finset.mul_sum _ _ _).symm
        _ = ‖octahedronVec z‖⁻¹ := by rw [sum_abs_octahedronVec, mul_one]
    apply Subtype.ext
    apply Finsupp.ext
    rintro ⟨k, b⟩
    change sphereToOctahedronFinsupp (octahedronToSphere z) (k, b) = z.1 (k, b)
    rw [sphereToOctahedronFinsupp_apply, hl1]
    have hdiv : (octahedronToSphere z).1 k / ‖octahedronVec z‖⁻¹ = octahedronVec z k := by
      change (‖octahedronVec z‖⁻¹ * octahedronVec z k) / ‖octahedronVec z‖⁻¹ = _
      exact mul_div_cancel_left₀ _ (inv_ne_zero hn.ne')
    have hndiv : -(octahedronToSphere z).1 k / ‖octahedronVec z‖⁻¹ = -octahedronVec z k := by
      rw [neg_div, hdiv]
    cases b
    · simpa [hndiv] using max_neg_octahedronVec_zero z k
    · simpa [hdiv] using max_octahedronVec_zero z k
  right_inv u := by
    have hs : 0 < l1NormFin3 u.1 := l1NormFin3_pos_of_mem_sphere u
    have hvec : octahedronVec (sphereToOctahedron u) = (l1NormFin3 u.1)⁻¹ • u.1 := by
      ext k
      rw [octahedronVec_apply, PiLp.smul_apply, smul_eq_mul]
      change sphereToOctahedronFinsupp u (k, true) - sphereToOctahedronFinsupp u (k, false) = _
      rw [sphereToOctahedronFinsupp_apply, sphereToOctahedronFinsupp_apply]
      simp only [↓reduceIte, Bool.false_eq_true]
      rcases le_total 0 (u.1 k) with hk | hk
      · rw [max_eq_left (div_nonneg hk hs.le),
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le), sub_zero,
          div_eq_inv_mul]
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hk hs.le),
          max_eq_left (div_nonneg (by linarith) hs.le), zero_sub, neg_div, neg_neg,
          div_eq_inv_mul]
    apply Subtype.ext
    change ‖octahedronVec (sphereToOctahedron u)‖⁻¹ • octahedronVec (sphereToOctahedron u) = u.1
    have hnorm : ‖octahedronVec (sphereToOctahedron u)‖ = (l1NormFin3 u.1)⁻¹ := by
      rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    rw [hnorm, hvec, smul_smul, inv_inv, mul_inv_cancel₀ hs.ne', one_smul]

/-- Explicit radial homeomorphism `|octahedronComplex| ≃ₜ S²` sending each point `z` of the
octahedral geometric realization to `‖octahedronVec z‖⁻¹ • octahedronVec z` on the Euclidean unit
`2`-sphere. -/
def octahedronRealizationHomeomorphSphere :
    Realization octahedronComplex ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  continuous_octahedronToSphere.homeoOfEquivCompactToT2 (f := octahedronRealizationEquivSphere)

theorem coe_octahedronRealizationHomeomorphSphere (z : Realization octahedronComplex) :
    (octahedronRealizationHomeomorphSphere z : EuclideanSpace ℝ (Fin 3)) =
      ‖octahedronVec z‖⁻¹ • octahedronVec z := by rfl

@[simp, grind =]
theorem octahedronRealizationHomeomorphSphere_apply_coe (z : Realization octahedronComplex)
    (k : Fin 3) :
    (octahedronRealizationHomeomorphSphere z : EuclideanSpace ℝ (Fin 3)) k =
      ‖octahedronVec z‖⁻¹ * octahedronVec z k := by rfl

@[simp]
theorem octahedronVec_vertex (k : Fin 3) (b : Bool) :
    octahedronVec (octahedronComplex.vertex (k, b)) =
      (if b then (1 : ℝ) else -1) • EuclideanSpace.single k 1 := by
  ext i
  rw [octahedronVec_apply, vertex_val, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    cases b <;> simp
  · cases b <;> simp [hik]

@[simp]
theorem octahedronRealizationHomeomorphSphere_vertex (k : Fin 3) (b : Bool) :
    (octahedronRealizationHomeomorphSphere (octahedronComplex.vertex (k, b)) :
      EuclideanSpace ℝ (Fin 3)) =
      (if b then (1 : ℝ) else -1) • EuclideanSpace.single k 1 := by
  rw [coe_octahedronRealizationHomeomorphSphere, octahedronVec_vertex]
  have hnorm : ‖(if b then (1 : ℝ) else -1) • EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    cases b <;> simp
  rw [hnorm, inv_one, one_smul]

@[simp]
theorem octahedronRealizationHomeomorphSphere_vertex_negE1 :
    octahedronRealizationHomeomorphSphere (octahedronComplex.vertex negE1) =
      octahedronSphereBasepoint := by
  apply Subtype.ext
  rw [negE1_def, octahedronRealizationHomeomorphSphere_vertex]
  simp [coe_octahedronSphereBasepoint]

@[simp]
theorem octahedronRealizationHomeomorphSphere_vertex_posE1 :
    (octahedronRealizationHomeomorphSphere (octahedronComplex.vertex posE1) :
      EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 1 := by
  rw [posE1_def, octahedronRealizationHomeomorphSphere_vertex]
  simp

/-! ### 3. Degree Isomorphism `π_ 2 |octahedronComplex| (vertex negE1) ≃* Multiplicative ℤ` -/

private def swapNorthToNegE1Linear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-(x 2), x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_neg]

private def swapNorthToNegE1InvLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 2, x 1, -(x 0)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_neg]

/-- Orthogonal coordinate transformation `(a₀, a₁, a₂) ↦ (-a₂, a₁, a₀)` on
`EuclideanSpace ℝ (Fin 3)` sending `TauCeti.sphereNorthPole 2 = e₃` to
`octahedronSphereBasepoint = -e₁`. -/
def swapNorthToNegE1 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { swapNorthToNegE1Linear with
      invFun := swapNorthToNegE1InvLinear
      left_inv x := by
        ext i
        fin_cases i <;> simp [swapNorthToNegE1Linear, swapNorthToNegE1InvLinear]
      right_inv x := by
        ext i
        fin_cases i <;> simp [swapNorthToNegE1Linear, swapNorthToNegE1InvLinear] }
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [LinearEquiv.coe_mk, swapNorthToNegE1Linear, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

@[simp]
theorem swapNorthToNegE1_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    swapNorthToNegE1 x 0 = -x 2 := by rfl

@[simp]
theorem swapNorthToNegE1_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    swapNorthToNegE1 x 1 = x 1 := by rfl

@[simp]
theorem swapNorthToNegE1_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    swapNorthToNegE1 x 2 = x 0 := by rfl

@[simp]
theorem swapNorthToNegE1_smul_sphereNorthPole :
    swapNorthToNegE1 • TauCeti.sphereNorthPole 2 = octahedronSphereBasepoint := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [TauCeti.coe_sphereNorthPole, coe_octahedronSphereBasepoint, Fin.last]

theorem swapNorthToNegE1_sphereNorthPole :
    swapNorthToNegE1.unitSphereIsometryEquiv (TauCeti.sphereNorthPole 2) =
      octahedronSphereBasepoint := by
  simp

/-- Continuous sphere self-map induced by `swapNorthToNegE1`. -/
def swapNorthToNegE1SphereMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨swapNorthToNegE1.unitSphereIsometryEquiv.toHomeomorph,
    swapNorthToNegE1.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

@[simp]
theorem coe_swapNorthToNegE1SphereMap_apply (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (swapNorthToNegE1SphereMap s : EuclideanSpace ℝ (Fin 3)) = swapNorthToNegE1 s.1 :=
  swapNorthToNegE1.coe_unitSphereIsometryEquiv_apply s

/-- Sphere self-map `S² → S²` associated to a `2`-dimensional generalized loop in
`Realization octahedronComplex` based at `vertex negE1`, obtained by transporting along
`octahedronRealizationHomeomorphSphere` and descending from `I² / ∂I² ≅ S²`. -/
def octahedronLoopToSphere
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  GenLoop.toSphere
    (GenLoop.map
      ⟨octahedronRealizationHomeomorphSphere, octahedronRealizationHomeomorphSphere.continuous⟩
      octahedronRealizationHomeomorphSphere_vertex_negE1 p)

theorem octahedronLoopToSphere_def
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :
    octahedronLoopToSphere p =
      GenLoop.toSphere
        (GenLoop.map
          ⟨octahedronRealizationHomeomorphSphere, octahedronRealizationHomeomorphSphere.continuous⟩
          octahedronRealizationHomeomorphSphere_vertex_negE1 p) := by rfl

@[simp]
theorem octahedronLoopToSphere_cubeToSphere
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1))
    (y : I^(Fin 2)) :
    octahedronLoopToSphere p (TauCeti.cubeToSphere 2 y) =
      octahedronRealizationHomeomorphSphere (p y) := by
  rw [octahedronLoopToSphere_def, GenLoop.toSphere_cubeToSphere, GenLoop.map_apply]
  rfl

private def spherePi2Mk {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (q : Ω^ (Fin 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) :
    π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x := ⟦q⟧

private def sphereRawAddEquiv (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Additive (π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) ≃+ ℤ :=
  TauCeti.homotopyGroupSphereAddEquiv (n := 0) (EuclideanSpace.basisFun (Fin 3) ℝ) x

private def sphereGenLoopSign : ℤ :=
  sphereRawAddEquiv (TauCeti.sphereNorthPole 2)
    (Additive.ofMul (spherePi2Mk (TauCeti.sphereGenLoop 2)))

private theorem sphereRawAddEquiv_mk_eq_sphereDegree_mul
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (q : Ω^ (Fin 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) :
    sphereRawAddEquiv x (Additive.ofMul (spherePi2Mk q)) =
      (GenLoop.toSphere q).sphereDegree * sphereGenLoopSign := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hconn : ∀ (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (k : ℕ), k < 2 →
      Subsingleton (HomotopyGroup (Fin k) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) z) :=
    fun z k hk ↦ TauCeti.subsingleton_homotopyGroup_sphere_of_lt
      (n := 2) (by simp) (by simpa using hk) z
  have hq : spherePi2Mk q =
      HomotopyGroup.map (GenLoop.toSphere q) (GenLoop.toSphere_sphereNorthPole q)
        (spherePi2Mk (TauCeti.sphereGenLoop 2)) :=
    (congrArg spherePi2Mk (GenLoop.map_toSphere_sphereGenLoop q).symm).trans
      (HomotopyGroup.map_mk (GenLoop.toSphere q) (GenLoop.toSphere_sphereNorthPole q)
        (TauCeti.sphereGenLoop 2)).symm
  have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality
    (n := 0) (hconn (TauCeti.sphereNorthPole 2)) (hconn x)
    (GenLoop.toSphere q) (GenLoop.toSphere_sphereNorthPole q)
    (Additive.ofMul (spherePi2Mk (TauCeti.sphereGenLoop 2)))
  have hdeg : (GenLoop.toSphere q).singularHomologyMap ℤ 2 =
      (GenLoop.toSphere q).sphereDegree • LinearMap.id :=
    (GenLoop.toSphere q).singularHomologyMap_eq_sphereDegree_smul (m := 1) (by simp)
  let c₀ := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv
    (hconn (TauCeti.sphereNorthPole 2)) (Additive.ofMul (spherePi2Mk (TauCeti.sphereGenLoop 2)))
  have hstep : HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (hconn x)
      (Additive.ofMul (spherePi2Mk q)) = (GenLoop.toSphere q).sphereDegree • c₀ := by
    have hnat' : (GenLoop.toSphere q).singularHomologyMap ℤ 2 c₀ =
        HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (hconn x)
          (Additive.ofMul (spherePi2Mk q)) := by
      rw [hq]
      exact hnat
    exact hnat'.symm.trans (LinearMap.congr_fun hdeg c₀)
  let ψ : ((TauCeti.singularChains ℤ).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2 →ₗ[ℤ] ℤ :=
    (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).hom.hom.comp
      (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).inv.app _).hom)
  have hsign : sphereGenLoopSign = ψ c₀ := by
    change TauCeti.homotopyGroupSphereAddEquiv (n := 0) b (TauCeti.sphereNorthPole 2)
      (Additive.ofMul (spherePi2Mk (TauCeti.sphereGenLoop 2))) = ψ c₀
    rw [TauCeti.homotopyGroupSphereAddEquiv_apply b (TauCeti.sphereNorthPole 2)
      (hconn (TauCeti.sphereNorthPole 2))]
    rfl
  change TauCeti.homotopyGroupSphereAddEquiv (n := 0) b x (Additive.ofMul (spherePi2Mk q)) = _
  rw [TauCeti.homotopyGroupSphereAddEquiv_apply b x (hconn x), hsign]
  change ψ (HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (hconn x)
    (Additive.ofMul (spherePi2Mk q))) = (GenLoop.toSphere q).sphereDegree * ψ c₀
  rw [hstep, map_zsmul, zsmul_eq_mul, Int.cast_id]

private theorem sphereGenLoopSign_mul_self : sphereGenLoopSign * sphereGenLoopSign = 1 := by
  obtain ⟨a, ha⟩ := (sphereRawAddEquiv (TauCeti.sphereNorthPole 2)).surjective 1
  let g : π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (TauCeti.sphereNorthPole 2) :=
    Additive.toMul a
  obtain ⟨q, hq⟩ : ∃ q, spherePi2Mk q = g := Quotient.inductionOn g fun q ↦ ⟨q, rfl⟩
  have ha' :
      sphereRawAddEquiv (TauCeti.sphereNorthPole 2) (Additive.ofMul (spherePi2Mk q)) = 1 := by
    rw [hq, show Additive.ofMul g = a from ofMul_toMul a]
    exact ha
  rw [sphereRawAddEquiv_mk_eq_sphereDegree_mul] at ha'
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp ha' with ⟨_, hs⟩ | ⟨_, hs⟩ <;> simp [hs]

private def sphereSignAddEquiv : ℤ ≃+ ℤ where
  toFun k := k * sphereGenLoopSign
  invFun k := k * sphereGenLoopSign
  left_inv k := by dsimp only; rw [mul_assoc, sphereGenLoopSign_mul_self, mul_one]
  right_inv k := by dsimp only; rw [mul_assoc, sphereGenLoopSign_mul_self, mul_one]
  map_add' a b := add_mul a b sphereGenLoopSign

/-- Degree isomorphism `π_ 2 |octahedronComplex| (vertex negE1) ≃* Multiplicative ℤ` sending the
homotopy class of any `2`-loop `p` to `Multiplicative.ofAdd` of its sphere mapping degree. -/
def octahedronPi2MulEquivInt :
    π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1) ≃* Multiplicative ℤ :=
  (HomotopyGroup.homeomorphMulEquivOfEq
    octahedronRealizationHomeomorphSphere
    octahedronRealizationHomeomorphSphere_vertex_negE1).trans
    (AddEquiv.toMultiplicative
      ((sphereRawAddEquiv octahedronSphereBasepoint).trans sphereSignAddEquiv))

@[simp]
theorem toAdd_octahedronPi2MulEquivInt_mk
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :
    Multiplicative.toAdd (octahedronPi2MulEquivInt
      (⟦p⟧ : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1))) =
      (octahedronLoopToSphere p).sphereDegree := by
  let gp : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1) := ⟦p⟧
  let q := GenLoop.map
    ⟨octahedronRealizationHomeomorphSphere, octahedronRealizationHomeomorphSphere.continuous⟩
    octahedronRealizationHomeomorphSphere_vertex_negE1 p
  have hmap : HomotopyGroup.homeomorphMulEquivOfEq
      octahedronRealizationHomeomorphSphere
      octahedronRealizationHomeomorphSphere_vertex_negE1 gp = spherePi2Mk q := by
    rw [HomotopyGroup.homeomorphMulEquivOfEq_apply]
    exact HomotopyGroup.map_mk _ _ p
  change sphereSignAddEquiv (sphereRawAddEquiv octahedronSphereBasepoint
    (Additive.ofMul (HomotopyGroup.homeomorphMulEquivOfEq
      octahedronRealizationHomeomorphSphere
      octahedronRealizationHomeomorphSphere_vertex_negE1 gp))) = _
  rw [hmap, sphereRawAddEquiv_mk_eq_sphereDegree_mul]
  change ((octahedronLoopToSphere p).sphereDegree * sphereGenLoopSign) * sphereGenLoopSign = _
  rw [mul_assoc, sphereGenLoopSign_mul_self, mul_one]

/-- A `2`-loop in `|octahedronComplex|` represents the trivial element of `π₂` if and only if its
associated sphere self-map has degree `0`. -/
theorem octahedronPi2_mk_eq_one_iff_sphereDegree_eq_zero
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :
    (⟦p⟧ : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1)) =
      (1 : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1)) ↔
      (octahedronLoopToSphere p).sphereDegree = 0 := by
  let gp : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1) := ⟦p⟧
  change gp = 1 ↔ (octahedronLoopToSphere p).sphereDegree = 0
  rw [← map_eq_one_iff octahedronPi2MulEquivInt octahedronPi2MulEquivInt.injective,
    ← Multiplicative.toAdd.injective.eq_iff]
  simp [gp]

/-- A `2`-loop in `|octahedronComplex|` generates `π₂` if and only if its associated sphere
self-map has `|sphereDegree| = 1`. -/
theorem octahedronPi2_zpowers_mk_eq_top_iff_abs_sphereDegree_eq_one
    (p : Ω^ (Fin 2) (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :
    Subgroup.zpowers
      (G := π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1)) ⟦p⟧ = ⊤ ↔
      |(octahedronLoopToSphere p).sphereDegree| = 1 := by
  let gp : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1) := ⟦p⟧
  change Subgroup.zpowers gp = ⊤ ↔ |(octahedronLoopToSphere p).sphereDegree| = 1
  set d := (octahedronLoopToSphere p).sphereDegree
  have hp : octahedronPi2MulEquivInt gp = Multiplicative.ofAdd d := by
    have h := toAdd_octahedronPi2MulEquivInt_mk p
    change Multiplicative.toAdd (octahedronPi2MulEquivInt gp) = d at h
    rw [← h, ofAdd_toAdd]
  constructor
  · intro htop
    have hmem : octahedronPi2MulEquivInt.symm (Multiplicative.ofAdd 1) ∈
        Subgroup.zpowers gp := by
      rw [htop]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk' := congrArg (Multiplicative.toAdd ∘ octahedronPi2MulEquivInt) hk
    simp only [Function.comp_apply, map_zpow, hp, MulEquiv.apply_symm_apply, toAdd_zpow,
      toAdd_ofAdd, zsmul_eq_mul] at hk'
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk' with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp [hd]
  · intro habs
    rw [Subgroup.eq_top_iff']
    intro g
    let m : ℤ := Multiplicative.toAdd (octahedronPi2MulEquivInt g)
    have hd_cases : d = 1 ∨ d = -1 := by
      rcases le_total 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0] at habs; exact Or.inl habs
      · rw [abs_of_nonpos hd0] at habs; exact Or.inr (by omega)
    rcases hd_cases with hd | hd
    · refine Subgroup.mem_zpowers_iff.mpr ⟨m, octahedronPi2MulEquivInt.injective ?_⟩
      rw [map_zpow, hp, hd, ← ofAdd_zsmul]
      simp [m]
    · refine Subgroup.mem_zpowers_iff.mpr ⟨-m, octahedronPi2MulEquivInt.injective ?_⟩
      rw [map_zpow, hp, hd, ← ofAdd_zsmul]
      simp [m]

end

/-! ### 4. Null-Homotopic `6 × 5` Face Sphere Omitting `-e₂` -/

private def octahedronFaceSphereOfGrid {x₀ : OctahedronVertex} {m n : ℕ}
    (f : Fin (m + 1) × Fin (n + 1) → OctahedronVertex)
    (hstep : ∀ p q : Fin (m + 1) × Fin (n + 1),
      p.1.val ≤ q.1.val + 1 → q.1.val ≤ p.1.val + 1 →
      p.2.val ≤ q.2.val + 1 → q.2.val ≤ p.2.val + 1 →
      (f p).1 = (f q).1 → f p = f q)
    (hbd : ∀ p : Fin (m + 1) × Fin (n + 1),
      (p.1 = 0 ∨ p.1 = Fin.last m) ∨ (p.2 = 0 ∨ p.2 = Fin.last n) → f p = x₀) :
    FaceSphere octahedronComplex x₀ m n :=
  FaceSphere.ofBlocks f
    (fun i j ↦ by
      have hmem := (mem_rectComplex.mp (rectUnitBlock_mem_rectComplex m n i j)).2
      rw [mem_octahedronComplex]
      refine ⟨(rectUnitBlock_nonempty m n i j).image f, fun u hu v hv hk ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      have hpq := hmem p hp q hq
      exact hstep p q hpq.1.1 hpq.1.2 hpq.2.1 hpq.2.2 hk)
    (fun p hp ↦ hbd p (mem_vertices_rectBoundary.mp hp))

@[simp]
private theorem octahedronFaceSphereOfGrid_apply {x₀ : OctahedronVertex} {m n : ℕ}
    (f : Fin (m + 1) × Fin (n + 1) → OctahedronVertex)
    (hstep : ∀ p q : Fin (m + 1) × Fin (n + 1),
      p.1.val ≤ q.1.val + 1 → q.1.val ≤ p.1.val + 1 →
      p.2.val ≤ q.2.val + 1 → q.2.val ≤ p.2.val + 1 →
      (f p).1 = (f q).1 → f p = f q)
    (hbd : ∀ p : Fin (m + 1) × Fin (n + 1),
      (p.1 = 0 ∨ p.1 = Fin.last m) ∨ (p.2 = 0 ∨ p.2 = Fin.last n) → f p = x₀)
    (p : Fin (m + 1) × Fin (n + 1)) :
    octahedronFaceSphereOfGrid f hstep hbd p = f p :=
  FaceSphere.ofBlocks_apply _ _ _ p

/-- Vertex array `Fin 6 × Fin 5 → OctahedronVertex` of the `6 × 5` octahedral face sphere omitting
`-e₂`. -/
def fig3Vertex (p : Fin 6 × Fin 5) : OctahedronVertex :=
  match p.1.val, p.2.val with
  | 1, 1 | 2, 1 | 3, 1 | 4, 1 => posE3
  | 1, 2 | 2, 2 | 4, 2 => posE2
  | 3, 2 => posE1
  | 1, 3 => negE3
  | 2, 3 | 4, 3 => posE2
  | 3, 3 => posE3
  | _, _ => negE1

/-- The `6 × 5` octahedral face sphere `(I_5 × I_4, ∂(I_5 × I_4)) → (octahedronComplex, -e₁)`. -/
def fig3FaceSphere : FaceSphere octahedronComplex negE1 5 4 :=
  octahedronFaceSphereOfGrid fig3Vertex (by decide) (by decide)

@[simp, grind =]
theorem fig3FaceSphere_apply (p : Fin 6 × Fin 5) : fig3FaceSphere p = fig3Vertex p :=
  octahedronFaceSphereOfGrid_apply _ _ _ p

/-- The vertex `-e₂` does not lie in the image of `fig3FaceSphere`. -/
theorem negE2_notMem_range_fig3FaceSphere : negE2 ∉ Set.range fig3FaceSphere := by
  rintro ⟨p, hp⟩
  rw [fig3FaceSphere_apply] at hp
  revert p hp
  decide

/-- Any octahedral face sphere omitting `octahedronAntipode x₀` is directly contiguous in one step
to the constant face sphere `FaceSphere.const octahedronComplex x₀ m n`. -/
theorem areContiguous_const_of_antipode_notMem_range {x₀ : OctahedronVertex} {m n : ℕ}
    {f : FaceSphere octahedronComplex x₀ m n}
    (hf : octahedronAntipode x₀ ∉ Set.range f) :
    f.AreContiguous (FaceSphere.const octahedronComplex x₀ m n) := by
  rw [FaceSphere.areContiguous_iff_rectUnitBlock]
  intro i j
  have hblk : (rectUnitBlock m n i j).image f ∈ octahedronComplex :=
    f.map_face (rectUnitBlock_mem_rectComplex m n i j)
  obtain ⟨hne, hinj⟩ := mem_octahedronComplex.mp hblk
  rw [mem_octahedronComplex]
  refine ⟨hne.mono Finset.subset_union_left, fun u hu v hv hk ↦ ?_⟩
  have hconst_mem : ∀ w ∈ (rectUnitBlock m n i j).image
      (FaceSphere.const octahedronComplex x₀ m n), w = x₀ := by
    intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    exact FaceSphere.const_apply _ _ _ _ p
  have haxis : ∀ w ∈ (rectUnitBlock m n i j).image f, w.1 = x₀.1 → w = x₀ := by
    intro w hw hwx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    rcases hfp : f p with ⟨kw, bw⟩
    rcases hx₀ : x₀ with ⟨kx, bx⟩
    have hkx : kw = kx := by simpa [hfp, hx₀] using hwx
    subst hkx
    by_cases hbw : bw = bx
    · subst hbw; rfl
    · exfalso
      apply hf ⟨p, ?_⟩
      have hb_eq : bw = !bx := by cases bw <;> cases bx <;> trivial
      rw [hfp, hx₀, octahedronAntipode_def, hb_eq]
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hinj u hu v hv hk
  · rw [hconst_mem v hv] at hk ⊢
    exact haxis u hu hk
  · rw [hconst_mem u hu] at hk ⊢
    exact (haxis v hv hk.symm).symm
  · rw [hconst_mem u hu, hconst_mem v hv]

/-- **Combinatorial non-surjectivity collapse**: any octahedral face sphere omitting at least one
vertex `w` of `OctahedronVertex` is contiguity equivalent (in at most two steps) to the constant
face sphere, hence represents `1 ∈ FaceGroup octahedronComplex x₀`. -/
theorem contiguityEquiv_const_of_notMem_range {x₀ w : OctahedronVertex} {m n : ℕ}
    {f : FaceSphere octahedronComplex x₀ m n} (hw : w ∉ Set.range f) :
    f.ContiguityEquiv (FaceSphere.const octahedronComplex x₀ m n) := by
  have hw_ne_x₀ : w ≠ x₀ := by
    rintro rfl
    exact hw ⟨(0, 0), f.apply_zero_left 0⟩
  by_cases hanti : w = octahedronAntipode x₀
  · subst hanti
    exact .of_areContiguous (areContiguous_const_of_antipode_notMem_range hw)
  · have haxis : (octahedronAntipode w).1 ≠ x₀.1 := by
      rw [fst_octahedronAntipode]
      exact octahedronGraph_adj_iff_ne_and_ne_antipode.mpr ⟨hw_ne_x₀, hanti⟩
    let gFn : Fin (m + 1) × Fin (n + 1) → OctahedronVertex := fun p ↦
      if p.1 = 0 ∨ p.1 = Fin.last m ∨ p.2 = 0 ∨ p.2 = Fin.last n then x₀
      else octahedronAntipode w
    have hg_bd : ∀ p : Fin (m + 1) × Fin (n + 1),
        p ∈ (rectBoundary m n).vertices ↔
          (p.1 = 0 ∨ p.1 = Fin.last m ∨ p.2 = 0 ∨ p.2 = Fin.last n) := by
      intro p
      rw [mem_vertices_rectBoundary]
      tauto
    have hg_blocks : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        (rectUnitBlock m n i j).image gFn ∈ octahedronComplex := by
      intro i j
      rw [mem_octahedronComplex]
      refine ⟨(rectUnitBlock_nonempty m n i j).image gFn, fun u hu v hv hk ↦ ?_⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
      dsimp only [gFn] at hk ⊢
      split_ifs at hk ⊢ with hp hq hq
      · rfl
      · exact False.elim (haxis hk.symm)
      · exact False.elim (haxis hk)
      · rfl
    let g : FaceSphere octahedronComplex x₀ m n :=
      FaceSphere.ofBlocks gFn hg_blocks fun p hp ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ((hg_bd p).mp hp) h
    have hfg : f.AreContiguous g := by
      rw [FaceSphere.areContiguous_iff_rectUnitBlock]
      intro i j
      have hsub : (rectUnitBlock m n i j).image f ∪ (rectUnitBlock m n i j).image g ⊆
          insert (octahedronAntipode w) ((rectUnitBlock m n i j).image f) := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact Finset.mem_insert_of_mem hu
        · obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hu
          rw [FaceSphere.ofBlocks_apply]
          dsimp only [gFn]
          split_ifs with hbd
          · have hfp : f p = x₀ := f.map_boundary ((hg_bd p).mpr hbd)
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp_mem, hfp⟩)
          · exact Finset.mem_insert_self _ _
      have hins : insert (octahedronAntipode w) ((rectUnitBlock m n i j).image f) ∈
          octahedronComplex := by
        obtain ⟨_, hinj⟩ := mem_octahedronComplex.mp
          (f.map_face (rectUnitBlock_mem_rectComplex m n i j))
        rw [mem_octahedronComplex]
        refine ⟨Finset.insert_nonempty _ _, fun u hu v hv hk ↦ ?_⟩
        have hnot : ∀ z ∈ (rectUnitBlock m n i j).image f,
            z.1 = (octahedronAntipode w).1 → z = octahedronAntipode w := by
          intro z hz hzw
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
          rcases hfp : f p with ⟨kz, bz⟩
          rcases hw_eq : w with ⟨kw, bw⟩
          have hkw : kz = kw := by simpa [hfp, hw_eq] using hzw
          subst hkw
          by_cases hbz : bz = !bw
          · subst hbz; rw [octahedronAntipode_def]
          · exfalso
            apply hw ⟨p, ?_⟩
            have hb_eq : bz = bw := by cases bz <;> cases bw <;> trivial
            rw [hfp, hw_eq, hb_eq]
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · rfl
        · exact (hnot v hv hk.symm).symm
        · exact hnot u hu hk
        · exact hinj u hu v hv hk
      have hne : ((rectUnitBlock m n i j).image f ∪ (rectUnitBlock m n i j).image g).Nonempty :=
        ((rectUnitBlock_nonempty m n i j).image f).mono Finset.subset_union_left
      exact (octahedronComplex.isRelLowerSet_faces hins).2 hsub hne
    have hg_not_anti : octahedronAntipode x₀ ∉ Set.range g := by
      rintro ⟨p, hp⟩
      rw [FaceSphere.ofBlocks_apply] at hp
      dsimp only [gFn] at hp
      split_ifs at hp
      · exact octahedronAntipode_ne_self x₀ hp.symm
      · exact hw_ne_x₀ (by
          have := congrArg octahedronAntipode hp
          simpa using this)
    exact (FaceSphere.ContiguityEquiv.of_areContiguous hfg).trans
      (.of_areContiguous (areContiguous_const_of_antipode_notMem_range hg_not_anti))

/-- Any octahedral face sphere omitting at least one vertex represents the identity element of
`FaceGroup octahedronComplex x₀`. -/
theorem faceGroup_mk_eq_one_of_notMem_range {x₀ w : OctahedronVertex} {m n : ℕ}
    {f : FaceSphere octahedronComplex x₀ m n} (hw : w ∉ Set.range f) :
    FaceGroup.mk f = 1 := by
  rw [← FaceGroup.mk_const m n, FaceGroup.mk_eq_mk_iff]
  exact ExtContiguityEquiv.of_contiguityEquiv (contiguityEquiv_const_of_notMem_range hw)

/-- Combinatorial proof that `fig3FaceSphere` is contiguity equivalent to the constant face sphere.
-/
theorem contiguityEquiv_fig3FaceSphere_const :
    fig3FaceSphere.ContiguityEquiv (FaceSphere.const octahedronComplex negE1 5 4) :=
  contiguityEquiv_const_of_notMem_range negE2_notMem_range_fig3FaceSphere

/-- Combinatorial proof that `fig3FaceSphere` represents the trivial element in
`FaceGroup octahedronComplex negE1`. -/
theorem faceGroup_mk_fig3FaceSphere : FaceGroup.mk fig3FaceSphere = 1 :=
  faceGroup_mk_eq_one_of_notMem_range negE2_notMem_range_fig3FaceSphere

noncomputable section

/-- Topological proof that the sphere map of `fig3FaceSphere` omits `-e₂ ∈ S²`. -/
theorem negE2Sphere_notMem_range_fig3FaceSphere :
    (⟨-EuclideanSpace.single 1 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∉
      Set.range (octahedronLoopToSphere fig3FaceSphere.toTriangulatedSphere.toGenLoop) := by
  rintro ⟨s, hs⟩
  obtain ⟨y, rfl⟩ := TauCeti.cubeToSphere_surjective 2 s
  rw [octahedronLoopToSphere_cubeToSphere] at hs
  set w := fig3FaceSphere.toTriangulatedSphere.toGenLoop y
  have hw_eq : w = fig3FaceSphere.toTriangulatedSphere.toSimplicialMap.realizationMap
      (cubeToRectTriangulation 5 4 y) := TriangulatedSphere.toGenLoop_apply _ y
  have hw_supp : negE2 ∉ w.1.support := by
    rw [hw_eq, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    intro hmem
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    rw [TriangulatedSphere.toSimplicialMap_apply, FaceSphere.toTriangulatedSphere_apply] at hp
    exact negE2_notMem_range_fig3FaceSphere ⟨p, hp⟩
  have hw_neg : w.1 negE2 = 0 := Finsupp.notMem_support_iff.mp hw_supp
  have hcoord := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 1) hs
  rw [octahedronRealizationHomeomorphSphere_apply_coe, octahedronVec_apply] at hcoord
  change ‖octahedronVec w‖⁻¹ * (w.1 posE2 - w.1 negE2) = (-EuclideanSpace.single 1 1 :
    EuclideanSpace ℝ (Fin 3)) 1 at hcoord
  rw [hw_neg, sub_zero] at hcoord
  simp only [PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at hcoord
  have hnonneg : 0 ≤ ‖octahedronVec w‖⁻¹ * w.1 posE2 :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Realization.nonneg octahedronComplex w posE2)
  linarith

/-- The sphere map induced by `fig3FaceSphere` has mapping degree `0`. -/
theorem sphereDegree_fig3FaceSphere :
    (octahedronLoopToSphere fig3FaceSphere.toTriangulatedSphere.toGenLoop).sphereDegree = 0 :=
  ContinuousMap.sphereDegree_eq_zero_of_notMem_range negE2Sphere_notMem_range_fig3FaceSphere

/-- Topological proof that the spatial realization of `fig3FaceSphere` is trivial in
`π_ 2 |octahedronComplex| (vertex negE1)`. -/
theorem pi2_mk_fig3FaceSphere :
    (⟦fig3FaceSphere.toTriangulatedSphere.toGenLoop⟧ :
      π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1)) =
      (1 : π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1)) :=
  (octahedronPi2_mk_eq_one_iff_sphereDegree_eq_zero _).mpr sphereDegree_fig3FaceSphere

end

/-! ### 5. Generator `5 × 5` Face Sphere and Quadrant Degree Proof -/

/-- Vertex array `Fin 5 × Fin 5 → OctahedronVertex` of the `5 × 5` generator face sphere. -/
def fig15Vertex (p : Fin 5 × Fin 5) : OctahedronVertex :=
  match p.1.val, p.2.val with
  | 1, 1 | 1, 2 => negE3
  | 2, 1 | 3, 1 => negE2
  | 2, 2 => posE1
  | 3, 2 | 3, 3 => posE3
  | 1, 3 | 2, 3 => posE2
  | _, _ => negE1

/-- The `5 × 5` generator face sphere `(I_4 × I_4, ∂(I_4 × I_4)) → (octahedronComplex, -e₁)`. -/
def fig15FaceSphere : FaceSphere octahedronComplex negE1 4 4 :=
  octahedronFaceSphereOfGrid fig15Vertex (by decide) (by decide)

@[simp, grind =]
theorem fig15FaceSphere_apply (p : Fin 5 × Fin 5) : fig15FaceSphere p = fig15Vertex p :=
  octahedronFaceSphereOfGrid_apply _ _ _ p

noncomputable section

private theorem fig15_fst_eq_one_of_eq_negE3 {p : Fin 5 × Fin 5}
    (hp : fig15FaceSphere p = negE3) : p.1.val = 1 := by
  rw [fig15FaceSphere_apply] at hp
  revert p hp; decide

private theorem fig15_fst_eq_three_of_eq_posE3 {p : Fin 5 × Fin 5}
    (hp : fig15FaceSphere p = posE3) : p.1.val = 3 := by
  rw [fig15FaceSphere_apply] at hp
  revert p hp; decide

private theorem fig15_snd_eq_one_of_eq_negE2 {p : Fin 5 × Fin 5}
    (hp : fig15FaceSphere p = negE2) : p.2.val = 1 := by
  rw [fig15FaceSphere_apply] at hp
  revert p hp; decide

private theorem fig15_snd_eq_three_of_eq_posE2 {p : Fin 5 × Fin 5}
    (hp : fig15FaceSphere p = posE2) : p.2.val = 3 := by
  rw [fig15FaceSphere_apply] at hp
  revert p hp; decide

private theorem weighted_sum_le_half_of_support (z : Realization (rectTriangulation 4 4))
    (coord : Fin 5 × Fin 5 → ℕ) (hbound : ∀ q ∈ z.1.support, coord q ≤ 2) :
    ∑ q : Fin 5 × Fin 5, z.1 q * ((coord q : ℝ) / 4) ≤ 1 / 2 := by
  have hsum : ∑ q : Fin 5 × Fin 5, z.1 q = 1 := by
    have h := Realization.sum_eq_one (rectTriangulation 4 4) z
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  calc
    ∑ q : Fin 5 × Fin 5, z.1 q * ((coord q : ℝ) / 4) ≤
        ∑ q : Fin 5 × Fin 5, z.1 q * (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : q ∈ z.1.support
      · refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ z q)
        have hq' : (coord q : ℝ) ≤ 2 := by exact_mod_cast hbound q hq
        linarith
      · simp [Finsupp.notMem_support_iff.mp hq]
    _ = (∑ q : Fin 5 × Fin 5, z.1 q) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 1 / 2 := by rw [hsum, one_mul]

private theorem half_le_weighted_sum_of_support (z : Realization (rectTriangulation 4 4))
    (coord : Fin 5 × Fin 5 → ℕ) (hbound : ∀ q ∈ z.1.support, 2 ≤ coord q) :
    (1 / 2 : ℝ) ≤ ∑ q : Fin 5 × Fin 5, z.1 q * ((coord q : ℝ) / 4) := by
  have hsum : ∑ q : Fin 5 × Fin 5, z.1 q = 1 := by
    have h := Realization.sum_eq_one (rectTriangulation 4 4) z
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  calc
    (1 / 2 : ℝ) = (∑ q : Fin 5 × Fin 5, z.1 q) * (1 / 2 : ℝ) := by rw [hsum, one_mul]
    _ = ∑ q : Fin 5 × Fin 5, z.1 q * (1 / 2 : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ q : Fin 5 × Fin 5, z.1 q * ((coord q : ℝ) / 4) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : q ∈ z.1.support
      · refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ z q)
        have hq' : (2 : ℝ) ≤ (coord q : ℝ) := by exact_mod_cast hbound q hq
        linarith
      · simp [Finsupp.notMem_support_iff.mp hq]

private theorem cubeToRect44_coords (y : I^(Fin 2)) :
    (y 0 : ℝ) = ∑ q : Fin 5 × Fin 5, (cubeToRectTriangulation 4 4 y).1 q * ((q.1 : ℝ) / 4) ∧
      (y 1 : ℝ) =
        ∑ q : Fin 5 × Fin 5, (cubeToRectTriangulation 4 4 y).1 q * ((q.2 : ℝ) / 4) := by
  have hm : 0 < 4 := by decide
  constructor
  · conv_lhs => rw [← rectTriangulationHomeomorph_cubeToRectTriangulation hm hm y]
    rw [rectTriangulationHomeomorph_apply_zero_coe hm hm]
    push_cast; rfl
  · conv_lhs => rw [← rectTriangulationHomeomorph_cubeToRectTriangulation hm hm y]
    rw [rectTriangulationHomeomorph_apply_one_coe hm hm]
    push_cast; rfl

private theorem cubeToRect44_coord_zero_le_half {y : I^(Fin 2)} {p₀ : Fin 5 × Fin 5}
    (hp : p₀ ∈ (cubeToRectTriangulation 4 4 y).1.support) (hp1 : p₀.1.val = 1) :
    (y 0 : ℝ) ≤ 1 / 2 := by
  rw [(cubeToRect44_coords y).1]
  have hstep := (mem_rectTriangulation.mp
    (support_mem (rectTriangulation 4 4) (cubeToRectTriangulation 4 4 y))).1.2
  exact weighted_sum_le_half_of_support _ (fun q ↦ q.1.val) fun q hq ↦ by
    have := (hstep q hq p₀ hp).1.1; omega

private theorem cubeToRect44_half_le_coord_zero {y : I^(Fin 2)} {p₀ : Fin 5 × Fin 5}
    (hp : p₀ ∈ (cubeToRectTriangulation 4 4 y).1.support) (hp1 : p₀.1.val = 3) :
    (1 / 2 : ℝ) ≤ (y 0 : ℝ) := by
  rw [(cubeToRect44_coords y).1]
  have hstep := (mem_rectTriangulation.mp
    (support_mem (rectTriangulation 4 4) (cubeToRectTriangulation 4 4 y))).1.2
  exact half_le_weighted_sum_of_support _ (fun q ↦ q.1.val) fun q hq ↦ by
    have := (hstep q hq p₀ hp).1.2; omega

private theorem cubeToRect44_coord_one_le_half {y : I^(Fin 2)} {p₀ : Fin 5 × Fin 5}
    (hp : p₀ ∈ (cubeToRectTriangulation 4 4 y).1.support) (hp2 : p₀.2.val = 1) :
    (y 1 : ℝ) ≤ 1 / 2 := by
  rw [(cubeToRect44_coords y).2]
  have hstep := (mem_rectTriangulation.mp
    (support_mem (rectTriangulation 4 4) (cubeToRectTriangulation 4 4 y))).1.2
  exact weighted_sum_le_half_of_support _ (fun q ↦ q.2.val) fun q hq ↦ by
    have := (hstep q hq p₀ hp).2.1; omega

private theorem cubeToRect44_half_le_coord_one {y : I^(Fin 2)} {p₀ : Fin 5 × Fin 5}
    (hp : p₀ ∈ (cubeToRectTriangulation 4 4 y).1.support) (hp2 : p₀.2.val = 3) :
    (1 / 2 : ℝ) ≤ (y 1 : ℝ) := by
  rw [(cubeToRect44_coords y).2]
  have hstep := (mem_rectTriangulation.mp
    (support_mem (rectTriangulation 4 4) (cubeToRectTriangulation 4 4 y))).1.2
  exact half_le_weighted_sum_of_support _ (fun q ↦ q.2.val) fun q hq ↦ by
    have := (hstep q hq p₀ hp).2.2; omega

private theorem exists_pos_scale_diskHomeomorphCube_symm (y : I^(Fin 2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i : Fin 2,
      2 * (y i : ℝ) - 1 =
        ρ * ((((TauCeti.diskHomeomorphCube.{0} 2).symm y :
          ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).down :
            EuclideanSpace ℝ (Fin 2)) i) := by
  set zDisk : TopCat.disk.{0} 2 := (TauCeti.diskHomeomorphCube.{0} 2).symm y
  set w : EuclideanSpace ℝ (Fin 2) :=
    ((zDisk : ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).down :
      EuclideanSpace ℝ (Fin 2))
  let L := EuclideanSpace.equiv (Fin 2) ℝ
  have hcube : TauCeti.diskHomeomorphClosedBall 2 zDisk =
      TauCeti.cubeHomeomorphClosedBall (Fin 2) y := by
    have h := (TauCeti.diskHomeomorphCube.{0} 2).apply_symm_apply y
    rw [TauCeti.diskHomeomorphCube_apply] at h
    exact (TauCeti.cubeHomeomorphClosedBall (Fin 2)).symm.injective
      (h.trans ((TauCeti.cubeHomeomorphClosedBall (Fin 2)).symm_apply_apply _).symm)
  have hfun : ∀ i : Fin 2, 2 * (y i : ℝ) - 1 = (L.unitBallHomeomorph w) i := by
    intro i
    rw [← TauCeti.coe_cubeHomeomorphClosedBall_apply, ← hcube,
      TauCeti.coe_diskHomeomorphClosedBall_apply]
  let s : Set (Fin 2 → ℝ) := L '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let t : Set (Fin 2 → ℝ) := closedBall (0 : Fin 2 → ℝ) 1
  let r : ℝ := gauge s (L w) / gauge t (L w)
  have hr_nonneg : 0 ≤ r := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hscale : ∀ i : Fin 2, (L.unitBallHomeomorph w) i = r * w i := by
    intro i
    rw [ContinuousLinearEquiv.unitBallHomeomorph_apply, gaugeRescale_def, Pi.smul_apply,
      smul_eq_mul]
    rfl
  by_cases hw : w = 0
  · refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    rw [hfun i, hscale i, hw]
    simp
  · have hub_zero : L.unitBallHomeomorph 0 = 0 := by
      rw [ContinuousLinearEquiv.unitBallHomeomorph_apply, map_zero, gaugeRescale_zero]
    have hub_ne : L.unitBallHomeomorph w ≠ 0 := fun h0 ↦
      hw (L.unitBallHomeomorph.injective (h0.trans hub_zero.symm))
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hub_ne
      ext i
      rw [hscale i, hr0, zero_mul, Pi.zero_apply]
    exact ⟨r, lt_of_le_of_ne hr_nonneg hr_ne.symm, fun i ↦ (hfun i).trans (hscale i)⟩

private theorem fig15_ne_neg_swapNorthToNegE1_cubeToSphere (y : I^(Fin 2)) :
    octahedronRealizationHomeomorphSphere (fig15FaceSphere.toTriangulatedSphere.toGenLoop y) ≠
      -swapNorthToNegE1SphereMap (TauCeti.cubeToSphere 2 y) := by
  set F := octahedronRealizationHomeomorphSphere (fig15FaceSphere.toTriangulatedSphere.toGenLoop y)
  set G := swapNorthToNegE1SphereMap (TauCeti.cubeToSphere 2 y)
  set wObj := ((TauCeti.diskHomeomorphCube.{0} 2).symm y :
    ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).down
  set w : EuclideanSpace ℝ (Fin 2) := wObj.1
  obtain ⟨ρ, hρ, hwy⟩ := exists_pos_scale_diskHomeomorphCube_symm y
  have hG0 : G.1 0 = -(2 * ‖w‖ ^ 2 - 1) := by
    rw [coe_swapNorthToNegE1SphereMap_apply, swapNorthToNegE1_apply_zero,
      TauCeti.cubeToSphere_apply]
    exact congrArg Neg.neg (TauCeti.closedBallToSphere_apply_last (n := 2) wObj)
  have hG1 : G.1 1 = 2 * √(1 - ‖w‖ ^ 2) * w 1 := by
    rw [coe_swapNorthToNegE1SphereMap_apply, swapNorthToNegE1_apply_one,
      TauCeti.cubeToSphere_apply]
    exact TauCeti.closedBallToSphere_apply_castSucc wObj 1
  have hG2 : G.1 2 = 2 * √(1 - ‖w‖ ^ 2) * w 0 := by
    rw [coe_swapNorthToNegE1SphereMap_apply, swapNorthToNegE1_apply_two,
      TauCeti.cubeToSphere_apply]
    exact TauCeti.closedBallToSphere_apply_castSucc wObj 0
  set z := cubeToRectTriangulation 4 4 y
  set rPt := fig15FaceSphere.toTriangulatedSphere.toGenLoop y
  have hrPt_def : rPt = fig15FaceSphere.toTriangulatedSphere.toSimplicialMap.realizationMap z :=
    TriangulatedSphere.toGenLoop_apply _ y
  have hrPt_supp : ∀ v : OctahedronVertex,
      v ∈ rPt.1.support ↔ ∃ p ∈ z.1.support, fig15FaceSphere p = v := by
    intro v
    rw [hrPt_def, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      Finset.mem_image]
    simp only [TriangulatedSphere.toSimplicialMap_apply, FaceSphere.toTriangulatedSphere_apply]
  have hprod1 : 0 ≤ F.1 1 * G.1 1 := by
    rcases lt_trichotomy (y 1 : ℝ) (1 / 2) with hy1 | hy1 | hy1
    · have hw1 : w 1 ≤ 0 := by
        have h := hwy 1
        nlinarith
      have hG1_le : G.1 1 ≤ 0 := by
        rw [hG1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw1
      have hposE2_zero : rPt.1 posE2 = 0 := by
        rw [← Finsupp.notMem_support_iff, hrPt_supp]
        rintro ⟨p, hp, hfp⟩
        have := cubeToRect44_half_le_coord_one hp (fig15_snd_eq_three_of_eq_posE2 hfp)
        linarith
      have hF1_le : F.1 1 ≤ 0 := by
        rw [octahedronRealizationHomeomorphSphere_apply_coe, octahedronVec_apply]
        change ‖octahedronVec rPt‖⁻¹ * (rPt.1 posE2 - rPt.1 negE2) ≤ 0
        rw [hposE2_zero, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (neg_nonpos.mpr (Realization.nonneg _ rPt negE2))
      exact mul_nonneg_of_nonpos_of_nonpos hF1_le hG1_le
    · have hw1 : w 1 = 0 := by
        have h := hwy 1
        rw [hy1] at h
        nlinarith
      rw [hG1, hw1, mul_zero, mul_zero]
    · have hw1 : 0 ≤ w 1 := by
        have h := hwy 1
        nlinarith
      have hG1_ge : 0 ≤ G.1 1 := by
        rw [hG1]
        positivity
      have hnegE2_zero : rPt.1 negE2 = 0 := by
        rw [← Finsupp.notMem_support_iff, hrPt_supp]
        rintro ⟨p, hp, hfp⟩
        have := cubeToRect44_coord_one_le_half hp (fig15_snd_eq_one_of_eq_negE2 hfp)
        linarith
      have hF1_ge : 0 ≤ F.1 1 := by
        rw [octahedronRealizationHomeomorphSphere_apply_coe, octahedronVec_apply]
        change 0 ≤ ‖octahedronVec rPt‖⁻¹ * (rPt.1 posE2 - rPt.1 negE2)
        rw [hnegE2_zero, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Realization.nonneg _ rPt posE2)
      exact mul_nonneg hF1_ge hG1_ge
  have hprod2 : 0 ≤ F.1 2 * G.1 2 := by
    rcases lt_trichotomy (y 0 : ℝ) (1 / 2) with hy0 | hy0 | hy0
    · have hw0 : w 0 ≤ 0 := by
        have h := hwy 0
        nlinarith
      have hG2_le : G.1 2 ≤ 0 := by
        rw [hG2]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw0
      have hposE3_zero : rPt.1 posE3 = 0 := by
        rw [← Finsupp.notMem_support_iff, hrPt_supp]
        rintro ⟨p, hp, hfp⟩
        have := cubeToRect44_half_le_coord_zero hp (fig15_fst_eq_three_of_eq_posE3 hfp)
        linarith
      have hF2_le : F.1 2 ≤ 0 := by
        rw [octahedronRealizationHomeomorphSphere_apply_coe, octahedronVec_apply]
        change ‖octahedronVec rPt‖⁻¹ * (rPt.1 posE3 - rPt.1 negE3) ≤ 0
        rw [hposE3_zero, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (neg_nonpos.mpr (Realization.nonneg _ rPt negE3))
      exact mul_nonneg_of_nonpos_of_nonpos hF2_le hG2_le
    · have hw0 : w 0 = 0 := by
        have h := hwy 0
        rw [hy0] at h
        nlinarith
      rw [hG2, hw0, mul_zero, mul_zero]
    · have hw0 : 0 ≤ w 0 := by
        have h := hwy 0
        nlinarith
      have hG2_ge : 0 ≤ G.1 2 := by
        rw [hG2]
        positivity
      have hnegE3_zero : rPt.1 negE3 = 0 := by
        rw [← Finsupp.notMem_support_iff, hrPt_supp]
        rintro ⟨p, hp, hfp⟩
        have := cubeToRect44_coord_zero_le_half hp (fig15_fst_eq_one_of_eq_negE3 hfp)
        linarith
      have hF2_ge : 0 ≤ F.1 2 := by
        rw [octahedronRealizationHomeomorphSphere_apply_coe, octahedronVec_apply]
        change 0 ≤ ‖octahedronVec rPt‖⁻¹ * (rPt.1 posE3 - rPt.1 negE3)
        rw [hnegE3_zero, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Realization.nonneg _ rPt posE3)
      exact mul_nonneg hF2_ge hG2_ge
  intro heq
  have hFG0 : F.1 0 = -G.1 0 :=
    congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ s.1 0) heq
  have hFG1 : F.1 1 = -G.1 1 :=
    congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ s.1 1) heq
  have hFG2 : F.1 2 = -G.1 2 :=
    congrArg (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ s.1 2) heq
  rw [hFG1] at hprod1
  rw [hFG2] at hprod2
  have hG1_zero : G.1 1 = 0 := by nlinarith
  have hG2_zero : G.1 2 = 0 := by nlinarith
  by_cases hsqrt : √(1 - ‖w‖ ^ 2) = 0
  · have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp wObj.2
    have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hnorm_sq : 1 - ‖w‖ ^ 2 = 0 := (Real.sqrt_eq_zero h1).mp hsqrt
    have hnorm : ‖w‖ = 1 :=
      (sq_eq_one_iff.mp (by linarith)).resolve_right (by linarith [norm_nonneg w])
    have hy_bd : y ∈ Cube.boundary (Fin 2) :=
      (TauCeti.norm_down_diskHomeomorphCube_symm_eq_one_iff y).mp hnorm
    have hrPt_bd : rPt = octahedronComplex.vertex negE1 :=
      fig15FaceSphere.toTriangulatedSphere.toGenLoop.2 y hy_bd
    have hF_bd : F = octahedronSphereBasepoint := by
      change octahedronRealizationHomeomorphSphere rPt = octahedronSphereBasepoint
      rw [hrPt_bd, octahedronRealizationHomeomorphSphere_vertex_negE1]
    rw [hF_bd, hG0, hnorm] at hFG0
    simp [coe_octahedronSphereBasepoint] at hFG0
    linarith
  · rw [hG1] at hG1_zero
    rw [hG2] at hG2_zero
    have hfac : 2 * √(1 - ‖w‖ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hsqrt
    have hw1_zero : w 1 = 0 := (mul_eq_zero.mp hG1_zero).resolve_left hfac
    have hw0_zero : w 0 = 0 := (mul_eq_zero.mp hG2_zero).resolve_left hfac
    have hw_zero : w = 0 := by
      ext i
      fin_cases i
      · exact hw0_zero
      · exact hw1_zero
    have hy0 : (y 0 : ℝ) = 1 / 2 := by
      have h := hwy 0; rw [hw0_zero, mul_zero] at h; linarith
    have hy1 : (y 1 : ℝ) = 1 / 2 := by
      have h := hwy 1; rw [hw1_zero, mul_zero] at h; linarith
    have hm : 0 < 4 := by decide
    have hy_eq : rectTriangulationHomeomorph hm hm
        ((rectTriangulation 4 4).vertex (2, 2)) = y := by
      funext i
      apply Subtype.ext
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · rw [rectTriangulationHomeomorph_vertex_zero_coe hm hm, hy0]; norm_num
      · rw [rectTriangulationHomeomorph_vertex_one_coe hm hm, hy1]; norm_num
    have hz_eq : z = (rectTriangulation 4 4).vertex (2, 2) := by
      change cubeToRectTriangulation 4 4 y = _
      rw [← hy_eq, cubeToRectTriangulation_rectTriangulationHomeomorph hm hm]
    have hrPt_eq : rPt = octahedronComplex.vertex posE1 := by
      rw [hrPt_def, hz_eq, SimplicialMap.realizationMap_vertex]
      have hv : fig15FaceSphere.toTriangulatedSphere (2, 2) = posE1 := by
        rw [FaceSphere.toTriangulatedSphere_apply, fig15FaceSphere_apply]
        decide
      exact congrArg octahedronComplex.vertex hv
    have hF0 : F.1 0 = 1 := by
      change (octahedronRealizationHomeomorphSphere rPt : EuclideanSpace ℝ (Fin 3)) 0 = 1
      rw [hrPt_eq, octahedronRealizationHomeomorphSphere_vertex_posE1]
      simp
    rw [hF0, hG0, hw_zero] at hFG0
    norm_num at hFG0

/-- The sphere self-map of `fig15FaceSphere` is homotopic to the orthogonal map
`swapNorthToNegE1SphereMap`. -/
theorem homotopic_octahedronLoopToSphere_fig15FaceSphere :
    (octahedronLoopToSphere fig15FaceSphere.toTriangulatedSphere.toGenLoop).Homotopic
      swapNorthToNegE1SphereMap := by
  refine ContinuousMap.homotopic_of_forall_ne_neg fun s ↦ ?_
  obtain ⟨y, rfl⟩ := TauCeti.cubeToSphere_surjective 2 s
  rw [octahedronLoopToSphere_cubeToSphere]
  exact fig15_ne_neg_swapNorthToNegE1_cubeToSphere y

/-- The sphere self-map of `fig15FaceSphere` has mapping degree `±1` (`|sphereDegree| = 1`). -/
theorem abs_sphereDegree_fig15FaceSphere :
    |(octahedronLoopToSphere fig15FaceSphere.toTriangulatedSphere.toGenLoop).sphereDegree| = 1 := by
  rw [homotopic_octahedronLoopToSphere_fig15FaceSphere.sphereDegree_eq]
  exact Homeomorph.abs_sphereDegree swapNorthToNegE1.unitSphereIsometryEquiv.toHomeomorph

/-- The spatial realization of `fig15FaceSphere` generates the second homotopy group
`π_ 2 |octahedronComplex| (vertex negE1)`. -/
theorem zpowers_pi2_mk_fig15FaceSphere :
    Subgroup.zpowers
      (G := π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1))
      ⟦fig15FaceSphere.toTriangulatedSphere.toGenLoop⟧ = ⊤ :=
  (octahedronPi2_zpowers_mk_eq_top_iff_abs_sphereDegree_eq_one _).mpr
    abs_sphereDegree_fig15FaceSphere

/-- Group isomorphism `FaceGroup octahedronComplex negE1 ≃* Multiplicative ℤ` obtained by
composing `faceGroupMulEquivPi2` with `octahedronPi2MulEquivInt`. -/
def octahedronFaceGroupMulEquivInt :
    FaceGroup octahedronComplex negE1 ≃* Multiplicative ℤ :=
  (faceGroupMulEquivPi2 octahedronComplex negE1).trans octahedronPi2MulEquivInt

@[simp]
theorem toAdd_octahedronFaceGroupMulEquivInt_mk {m n : ℕ}
    (g : FaceSphere octahedronComplex negE1 m n) :
    Multiplicative.toAdd (octahedronFaceGroupMulEquivInt (FaceGroup.mk g)) =
      (octahedronLoopToSphere g.toTriangulatedSphere.toGenLoop).sphereDegree := by
  simp [octahedronFaceGroupMulEquivInt]

/-- The class `[fig15FaceSphere]` generates the face group `FaceGroup octahedronComplex negE1`. -/
theorem zpowers_faceGroup_mk_fig15FaceSphere :
    Subgroup.zpowers (FaceGroup.mk fig15FaceSphere) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem : faceGroupMulEquivPi2 octahedronComplex negE1 x ∈
      Subgroup.zpowers
        (G := π_ 2 (Realization octahedronComplex) (octahedronComplex.vertex negE1))
        ⟦fig15FaceSphere.toTriangulatedSphere.toGenLoop⟧ := by
    rw [zpowers_pi2_mk_fig15FaceSphere]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine Subgroup.mem_zpowers_iff.mpr
    ⟨k, (faceGroupMulEquivPi2 octahedronComplex negE1).injective ?_⟩
  rw [map_zpow, faceGroupMulEquivPi2_mk, hk]

end

end Papers.arxiv_2503_23651
end
