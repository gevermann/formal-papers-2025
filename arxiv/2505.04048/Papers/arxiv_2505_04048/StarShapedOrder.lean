module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.StarShapedGeometry
public import Papers.arxiv_2505_04048.TranspositionCases

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generic Vertex Orderings, Lyapunov State/Angle Invariants, and Transition Interface

This module bridges `StarShapedGeometry.lean` and `TranspositionCases.lean` with the monodromy
assembly in `StarShapedMonodromy.lean`:

- **Generic & regular angles**: `IsGenericAngle`, `IsRegularAngle`, canonical `genericOrder`
  (with uniqueness, interval constancy, `2π`-periodicity, and exact `pht` permutation lemmas).
- **Prefix-sublevel order**: `prefixSublevelIso`, `PrefixCompSlopeLt`, and the structural theorem
  `starShaped_death_le_center` classifying every finite pair at a regular angle as either interior
  (`h_θ(v_d) < h_θ(center)`) or center-dying (`v_d = center`).
- **Lyapunov invariants**: `IsRightState` (unified `L`/`R` state for both interior and center-dying
  pairs) and `pairAngle ∈ (θ + π/2, θ + 3π/2)` (locally constant on regular intervals), plus exact
  boundary-crossing formulas `unwrappedAngle_boundary_pos` and `unwrappedAngle_boundary_neg`.
- **Transition interface**: `TransitionStep` packaging the partial bijection across a critical
  angle with continuity, diagonal births/deaths, local-minimum birth witness, and Lyapunov
  monotonicity.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Generic and Regular Angles, Canonical Sorted Ordering -/

/-- A direction angle `θ` is **generic** for `K` if `h_θ` is injective on `K.vertices`. -/
def IsGenericAngle (K : Geometry.SimplicialComplex ℝ Plane) (θ : ℝ) : Prop :=
  ∀ u v : K.vertices, u ≠ v → heightFn (unitVec θ) u.1 ≠ heightFn (unitVec θ) v.1

theorem isGenericAngle_iff {K : Geometry.SimplicialComplex ℝ Plane} {θ : ℝ} :
    IsGenericAngle K θ ↔
      ∀ u v : K.vertices, u ≠ v → heightFn (unitVec θ) u.1 ≠ heightFn (unitVec θ) v.1 := by
  exact Iff.rfl

/-- A direction angle `θ` is **regular** for `(K, center)` if it is generic and, whenever
`center ∉ K.vertices`, no vertex shares the height of `center`. -/
def IsRegularAngle (K : Geometry.SimplicialComplex ℝ Plane) (center : Plane) (θ : ℝ) : Prop :=
  IsGenericAngle K θ ∧
    (center ∉ K.vertices → ∀ w : K.vertices, heightFn (unitVec θ) w.1 ≠ heightFn (unitVec θ) center)

theorem isRegularAngle_iff {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ : ℝ} :
    IsRegularAngle K center θ ↔
      IsGenericAngle K θ ∧
        (center ∉ K.vertices →
          ∀ w : K.vertices, heightFn (unitVec θ) w.1 ≠ heightFn (unitVec θ) center) := by
  exact Iff.rfl

theorem IsRegularAngle.isGeneric {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ : ℝ}
    (h : IsRegularAngle K center θ) : IsGenericAngle K θ := h.1

theorem IsRegularAngle.ne_center {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ : ℝ}
    (h : IsRegularAngle K center θ) (hnv : center ∉ K.vertices) (w : K.vertices) :
    heightFn (unitVec θ) w.1 ≠ heightFn (unitVec θ) center := h.2 hnv w

/-- Any two `SortedVertexOrder`s for an injective function `f` are identical. -/
theorem sortedVertexOrder_eq_of_injective {V : Type*} {f : V → ℝ}
    (hinj : Function.Injective f) {ord₁ ord₂ : List V}
    (h₁ : SortedVertexOrder f ord₁) (h₂ : SortedVertexOrder f ord₂) : ord₁ = ord₂ := by
  have hlen : ord₁.length = ord₂.length := by
    let _ := Classical.decEq V
    rw [← List.toFinset_card_of_nodup h₁.nodup, ← List.toFinset_card_of_nodup h₂.nodup]
    congr 1; ext v; simp [h₁.complete, h₂.complete]
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  by_contra hne
  have hlt_all : ∀ k, (hk : k < ord₁.length) →
      (∀ j (hj : j < k), ord₁[j]'(by omega) = ord₂[j]'(by omega)) →
      ord₁[k]'hk = ord₂[k]'(by omega) := by
    intro k hk hprev
    by_contra hnek
    obtain ⟨j₂, hj₂_lt, hj₂⟩ := List.mem_iff_getElem.mp (h₂.complete (ord₁[k]'hk))
    obtain ⟨j₁, hj₁_lt, hj₁⟩ := List.mem_iff_getElem.mp (h₁.complete (ord₂[k]'(by omega)))
    have hj₂_gt : k < j₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hnek hj₂.symm
      · have hsame := hprev j₂ hlt
        have heq := hsame.trans hj₂
        have : j₂ = k := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp h₁.nodup)
            (show ord₁[(⟨j₂, by omega⟩ : Fin ord₁.length)] = ord₁[(⟨k, hk⟩ : Fin ord₁.length)]
              from heq))
        omega
    have hj₁_gt : k < j₁ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hnek hj₁
      · have hsame := hprev j₁ hlt
        have heq := hsame.symm.trans hj₁
        have : j₁ = k := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp h₂.nodup)
            (show ord₂[(⟨j₁, by omega⟩ : Fin ord₂.length)] = ord₂[(⟨k, by omega⟩ : Fin ord₂.length)]
              from heq))
        omega
    have hf1 : f (ord₁[k]'hk) ≤ f (ord₁[j₁]'hj₁_lt) :=
      sortedVertexOrder_mono h₁ (i := ⟨k, hk⟩) (j := ⟨j₁, hj₁_lt⟩) (by dsimp; omega)
    have hf2 : f (ord₂[k]'(by omega)) ≤ f (ord₂[j₂]'hj₂_lt) :=
      sortedVertexOrder_mono h₂ (i := ⟨k, by omega⟩) (j := ⟨j₂, hj₂_lt⟩) (by dsimp; omega)
    rw [hj₁] at hf1
    rw [hj₂] at hf2
    exact hnek (hinj (le_antisymm hf1 hf2))
  have hall : ∀ m (hm : m ≤ ord₁.length), ∀ j (hj : j < m),
      ord₁[j]'(by omega) = ord₂[j]'(by omega) := by
    intro m hm
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hjm : j < m
      · exact ih (by omega) j hjm
      · have hjeq : j = m := by omega
        subst hjeq
        exact hlt_all j (by omega) (ih (by omega))
  exact hne (hall ord₁.length le_rfl i hi₁)

/-- Canonical strictly sorted vertex ordering of `K` at a generic angle `θ`. -/
noncomputable def genericOrder (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (θ : ℝ) : List K.vertices :=
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  Classical.choose (exists_sortedVertexOrder (fun v : K.vertices => heightFn (unitVec θ) v.1))

/-- `genericOrder K hfin θ` is a `SortedVertexOrder` for `heightFn (unitVec θ)`. -/
theorem genericOrder_sorted (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (θ : ℝ) :
    SortedVertexOrder (fun v : K.vertices => heightFn (unitVec θ) v.1) (genericOrder K hfin θ) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  exact Classical.choose_spec
    (exists_sortedVertexOrder (fun v : K.vertices => heightFn (unitVec θ) v.1))

/-- At a generic angle, `genericOrder` is strictly increasing in height. -/
theorem genericOrder_strictMono_iff {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ)
    (i j : Fin (genericOrder K hfin θ).length) :
    i.1 < j.1 ↔
      heightFn (unitVec θ) ((genericOrder K hfin θ)[i]).1 <
      heightFn (unitVec θ) ((genericOrder K hfin θ)[j]).1 := by
  have hs := genericOrder_sorted K hfin θ
  constructor
  · intro hij
    have hle : heightFn (unitVec θ) ((genericOrder K hfin θ)[i]).1 ≤
        heightFn (unitVec θ) ((genericOrder K hfin θ)[j]).1 :=
      sortedVertexOrder_mono hs (le_of_lt hij)
    have hne : (genericOrder K hfin θ)[i] ≠ (genericOrder K hfin θ)[j] := fun hEq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hs.nodup) hEq); omega
    exact lt_of_le_of_ne hle (hgen _ _ hne)
  · intro hlt
    by_contra hge; push Not at hge
    have := sortedVertexOrder_mono hs hge
    linarith

/-- If two generic angles induce the same strict height ordering on `K.vertices`, their
`genericOrder` lists are equal. -/
theorem genericOrder_eq_of_same_lt {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₂ : ℝ} (h₁ : IsGenericAngle K θ₁) (h₂ : IsGenericAngle K θ₂)
    (hsame : ∀ u v : K.vertices,
      heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) v.1 ↔
      heightFn (unitVec θ₂) u.1 < heightFn (unitVec θ₂) v.1) :
    genericOrder K hfin θ₁ = genericOrder K hfin θ₂ := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hinj₂ : Function.Injective (fun v : K.vertices => heightFn (unitVec θ₂) v.1) :=
    fun u v heq => by by_contra hne; exact h₂ u v hne heq
  have hs₁ := genericOrder_sorted K hfin θ₁
  have hs₂ := genericOrder_sorted K hfin θ₂
  have hord₁_for_₂ : SortedVertexOrder (fun v : K.vertices => heightFn (unitVec θ₂) v.1)
      (genericOrder K hfin θ₁) :=
    { nodup := hs₁.nodup
      complete := hs₁.complete
      sorted := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have hlt₁ := (genericOrder_strictMono_iff hfin h₁ ⟨i, hi⟩ ⟨j, hj⟩).mp hij
        exact le_of_lt ((hsame _ _).mp hlt₁) }
  exact sortedVertexOrder_eq_of_injective hinj₂ hord₁_for_₂ hs₂

/-- `unitVec` is `2π`-periodic. -/
theorem unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  ext i
  fin_cases i
  · change (unitVec (θ + 2 * Real.pi)) 0 = (unitVec θ) 0
    rw [unitVec_apply_zero, unitVec_apply_zero, Real.cos_add_two_pi]
  · change (unitVec (θ + 2 * Real.pi)) 1 = (unitVec θ) 1
    rw [unitVec_apply_one, unitVec_apply_one, Real.sin_add_two_pi]

/-- `genericOrder` is `2π`-periodic at generic angles. -/
theorem genericOrder_add_two_pi {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ) :
    genericOrder K hfin (θ + 2 * Real.pi) = genericOrder K hfin θ := by
  have hgen' : IsGenericAngle K (θ + 2 * Real.pi) := by
    intro u v hne; rw [unitVec_add_two_pi]; exact hgen u v hne
  exact genericOrder_eq_of_same_lt hfin hgen' hgen fun u v => by rw [unitVec_add_two_pi]

/-- At a generic angle, `(pht K hfin θ).points` is a permutation of `dgm0AllVertexPairs` mapped
through `vertexPairCurve`. -/
theorem pht_perm_genericOrder {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ((dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ)).map
      fun p => vertexPairCurve p.1.1 p.2.1 θ).Perm (pht K hfin θ).points := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hinj : Function.Injective (fun v : K.vertices => heightFn (unitVec θ) v.1) :=
    fun u v heq => by by_contra hne; exact hgen u v hne heq
  have hperm := dgm0Finite_perm_of_sortedVertexOrder (oneSkeleton K)
    (fun v : K.vertices => heightFn (unitVec θ) v.1) (genericOrder_sorted K hfin θ)
  rw [dgm0VertexPairs_eq_all_of_injective (oneSkeleton K) hinj (genericOrder_sorted K hfin θ)]
    at hperm
  rw [pht_points K hfin θ]
  have hvpc : ∀ (a b : Plane) (t : ℝ),
      vertexPairCurve a b t = (heightFn (unitVec t) a, heightFn (unitVec t) b) := fun a b t => by
    rw [vertexPairCurve_eq, heightFn_unitVec, heightFn_unitVec]
  have hmap : ((dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ)).map
      fun p => vertexPairCurve p.1.1 p.2.1 θ) =
      (dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ)).map
        (fun p => (heightFn (unitVec θ) p.1.1, heightFn (unitVec θ) p.2.1)) :=
    List.map_congr_left fun p _ => hvpc p.1.1 p.2.1 θ
  dsimp only
  rw [hmap]
  exact hperm.symm

/-- At a critical angle `θ₀` approached from `θ₁`
(so `h_{θ₁}(u) < h_{θ₁}(v) → h_{θ₀}(u) ≤ h_{θ₀}(v)`),
`(pht K hfin θ₀).points` is a permutation of the strictly off-diagonal points of
`dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)` evaluated at `θ₀`. -/
theorem pht_perm_filter_of_le {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ : ℝ} (hgen₁ : IsGenericAngle K θ₁)
    (hle : ∀ u v : K.vertices,
      heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) v.1 →
      heightFn (unitVec θ₀) u.1 ≤ heightFn (unitVec θ₀) v.1) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    let _ : DecidablePred (fun q : ℝ × ℝ => q.1 < q.2) := Classical.decPred _
    (((dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)).map
        fun p => vertexPairCurve p.1.1 p.2.1 θ₀).filter
      (fun q => decide (q.1 < q.2))).Perm (pht K hfin θ₀).points := by
  classical
  dsimp only
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hs₁ := genericOrder_sorted K hfin θ₁
  have hs₀ : SortedVertexOrder (fun v : K.vertices => heightFn (unitVec θ₀) v.1)
      (genericOrder K hfin θ₁) :=
    { nodup := hs₁.nodup
      complete := hs₁.complete
      sorted := List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        hle _ _ ((genericOrder_strictMono_iff hfin hgen₁ ⟨i, hi⟩ ⟨j, hj⟩).mp hij) }
  have hperm := dgm0Finite_perm_of_sortedVertexOrder (oneSkeleton K)
    (fun v : K.vertices => heightFn (unitVec θ₀) v.1) hs₀
  rw [pht_points K hfin θ₀]
  have hvpc : ∀ (a b : Plane),
      vertexPairCurve a b θ₀ = (heightFn (unitVec θ₀) a, heightFn (unitVec θ₀) b) := fun a b => by
    rw [vertexPairCurve_eq, heightFn_unitVec, heightFn_unitVec]
  have hmap : ((dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)).map
      fun p => vertexPairCurve p.1.1 p.2.1 θ₀) =
      (dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)).map
        (fun p => (heightFn (unitVec θ₀) p.1.1, heightFn (unitVec θ₀) p.2.1)) :=
    List.map_congr_left fun p _ => hvpc p.1.1 p.2.1
  rw [hmap, List.filter_map]
  have hfilt : ((dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)).filter
      ((fun q : ℝ × ℝ => decide (q.1 < q.2)) ∘
        fun p => (heightFn (unitVec θ₀) p.1.1, heightFn (unitVec θ₀) p.2.1))) =
      dgm0VertexPairs (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ₀) v.1)
        (genericOrder K hfin θ₁) := by
    rw [dgm0VertexPairs_eq_filter]
    refine List.filter_congr fun p _ => ?_
    simp
  rw [hfilt]
  exact hperm.symm

/-! ## Prefix-Sublevel Bridge and Death-Height Classification -/

/-- Strict linear order on connected components of `prefixGraph (oneSkeleton K) ord m` induced
by `radialSlope`. -/
def PrefixCompSlopeLt {K : Geometry.SimplicialComplex ℝ Plane} (center : Plane) (θ : ℝ)
    {ord : List K.vertices} {m : ℕ}
    (c₁ c₂ : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent) : Prop :=
  ∀ u₁ u₂ : {v : K.vertices // v ∈ prefixVerts ord m},
    (prefixGraph (oneSkeleton K) ord m).connectedComponentMk u₁ = c₁ →
    (prefixGraph (oneSkeleton K) ord m).connectedComponentMk u₂ = c₂ →
    radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1

theorem prefixCompSlopeLt_iff {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane} {θ : ℝ}
    {ord : List K.vertices} {m : ℕ}
    {c₁ c₂ : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent} :
    PrefixCompSlopeLt center θ c₁ c₂ ↔
      ∀ u₁ u₂ : {v : K.vertices // v ∈ prefixVerts ord m},
        (prefixGraph (oneSkeleton K) ord m).connectedComponentMk u₁ = c₁ →
        (prefixGraph (oneSkeleton K) ord m).connectedComponentMk u₂ = c₂ →
        radialSlope center θ u₁.1.1 < radialSlope center θ u₂.1.1 := by exact Iff.rfl

/-- Canonical isomorphism `prefixGraph (oneSkeleton K) ord m ≃g sublevelGraph` at threshold
`a = h_θ(ord[m - 1])` when `ord = genericOrder K hfin θ` (`0 < m ≤ ord.length`). -/
noncomputable def prefixSublevelIso {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : ℕ} (hm0 : 0 < m) (hml : m ≤ (genericOrder K hfin θ).length) :
    prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m ≃g
      sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1)
        (heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1) := by
  have hm1_lt : m - 1 < (genericOrder K hfin θ).length := by omega
  let a := heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'hm1_lt).1
  have hiff : ∀ v : K.vertices, v ∈ prefixVerts (genericOrder K hfin θ) m ↔
      heightFn (unitVec θ) v.1 ≤ a := by
    intro v
    rw [mem_prefixVerts_iff]
    constructor
    · rintro ⟨j, hjm, rfl⟩
      exact sortedVertexOrder_mono (genericOrder_sorted K hfin θ)
        (i := j) (j := ⟨m - 1, hm1_lt⟩) (by dsimp; omega)
    · intro hv
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ).complete v)
      refine ⟨⟨j, hj⟩, ?_, hjeq⟩
      by_contra hge; push Not at hge
      have hge' : m ≤ j := hge
      have hlt := (genericOrder_strictMono_iff hfin hgen ⟨m - 1, hm1_lt⟩ ⟨j, hj⟩).mp
        (by dsimp; omega)
      change a < heightFn (unitVec θ) ((genericOrder K hfin θ)[j]'hj).1 at hlt
      rw [hjeq] at hlt
      linarith
  exact
    { toFun := fun x => ⟨x.1, (hiff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hiff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; simp [prefixGraph_adj_iff, sublevelGraph_adj_iff] }

theorem prefixSublevelIso_apply_val {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : ℕ} (hm0 : 0 < m) (hml : m ≤ (genericOrder K hfin θ).length)
    (x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ) m}) :
    ((prefixSublevelIso hfin hgen hm0 hml x).1 : K.vertices) = x.1 := by rfl

theorem prefixSublevelIso_symm_apply_val {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : ℕ} (hm0 : 0 < m) (hml : m ≤ (genericOrder K hfin θ).length)
    (x : {v : K.vertices // heightFn (unitVec θ) v.1 ≤
      heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1}) :
    (((prefixSublevelIso hfin hgen hm0 hml).symm x).1 : K.vertices) = x.1 := by rfl

/-- `PrefixCompSlopeLt` matches `CompSlopeLt` along `prefixSublevelIso`. -/
theorem prefixCompSlopeLt_iff_compSlopeLt {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : ℕ} (hm0 : 0 < m) (hml : m ≤ (genericOrder K hfin θ).length)
    (c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m).ConnectedComponent) :
    PrefixCompSlopeLt center θ c₁ c₂ ↔
      CompSlopeLt K center θ
        (heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1)
        (SimpleGraph.ConnectedComponent.map (prefixSublevelIso hfin hgen hm0 hml).toHom c₁)
        (SimpleGraph.ConnectedComponent.map (prefixSublevelIso hfin hgen hm0 hml).toHom c₂) := by
  let e := prefixSublevelIso hfin hgen hm0 hml
  have hsymm : ∀ c, SimpleGraph.ConnectedComponent.map e.symm.toHom
      (SimpleGraph.ConnectedComponent.map e.toHom c) = c := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl
  constructor
  · intro h
    rw [compSlopeLt_iff]
    intro u₁ u₂ hu₁ hu₂
    have h1 : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m).connectedComponentMk
        (e.symm u₁) = c₁ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₁
      rw [hsymm] at this; exact this
    have h2 : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m).connectedComponentMk
        (e.symm u₂) = c₂ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₂
      rw [hsymm] at this; exact this
    have hlt := h (e.symm u₁) (e.symm u₂) h1 h2
    rwa [prefixSublevelIso_symm_apply_val, prefixSublevelIso_symm_apply_val] at hlt
  · intro h u₁ u₂ hu₁ hu₂
    have h1 : (sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1)
        (heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1)).connectedComponentMk
        (e u₁) = SimpleGraph.ConnectedComponent.map e.toHom c₁ := by
      rw [← hu₁]; rfl
    have h2 : (sublevelGraph (oneSkeleton K) (fun v : K.vertices => heightFn (unitVec θ) v.1)
        (heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1)).connectedComponentMk
        (e u₂) = SimpleGraph.ConnectedComponent.map e.toHom c₂ := by
      rw [← hu₂]; rfl
    have hlt := (compSlopeLt_iff.mp h) (e u₁) (e u₂) h1 h2
    rwa [prefixSublevelIso_apply_val, prefixSublevelIso_apply_val] at hlt

/-- Trichotomy of `PrefixCompSlopeLt` below `h_θ(center)`. -/
theorem prefixCompSlopeLt_trichotomous {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : ℕ} (hm0 : 0 < m) (hml : m ≤ (genericOrder K hfin θ).length)
    (hlt_c : heightFn (unitVec θ) ((genericOrder K hfin θ)[m - 1]'(by omega)).1 <
      heightFn (unitVec θ) center)
    (c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m).ConnectedComponent) :
    PrefixCompSlopeLt center θ c₁ c₂ ∨ c₁ = c₂ ∨ PrefixCompSlopeLt center θ c₂ c₁ := by
  let e := prefixSublevelIso hfin hgen hm0 hml
  have hinj : Function.Injective (SimpleGraph.ConnectedComponent.map e.toHom) := by
    intro a b hab
    have h1 : ∀ c, SimpleGraph.ConnectedComponent.map e.symm.toHom
        (SimpleGraph.ConnectedComponent.map e.toHom c) = c := fun c => by
      induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl
    have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hab
    rwa [h1, h1] at this
  rcases compSlopeLt_trichotomous hfin hstar hlt_c
      (SimpleGraph.ConnectedComponent.map e.toHom c₁)
      (SimpleGraph.ConnectedComponent.map e.toHom c₂) with h12 | heq | h21
  · exact Or.inl ((prefixCompSlopeLt_iff_compSlopeLt hfin hgen hm0 hml c₁ c₂).mpr h12)
  · exact Or.inr (Or.inl (hinj heq))
  · exact Or.inr (Or.inr ((prefixCompSlopeLt_iff_compSlopeLt hfin hgen hm0 hml c₂ c₁).mpr h21))

/-- **Death-height classification at regular angles**: every finite pair `(v_b, v_d)` at a regular
angle satisfies `h_θ(v_d) ≤ h_θ(center)`, with strict inequality whenever `center ∉ K.vertices`,
and `h_θ(v_d) < h_θ(center) ∨ v_d = center` whenever `center ∈ K.vertices`. -/
theorem starShaped_death_le_center {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) {θ : ℝ} (hreg : IsRegularAngle K center θ)
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ)) :
    (heightFn (unitVec θ) p.2.1 < heightFn (unitVec θ) center ∨ p.2.1 = center) ∧
    (center ∉ K.vertices → heightFn (unitVec θ) p.2.1 < heightFn (unitVec θ) center) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let ord := genericOrder K hfin θ
  obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord p).mp hp
  obtain ⟨c, hc, ⟨c', hc', hlt_birth⟩, hpeq⟩ :=
    (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
  have hp2 : p.2 = ord[m] := congrArg Prod.snd hpeq
  have hm0 : 0 < m.1 := by
    obtain ⟨_, hjk, _⟩ := compBirthIdx_spec c; omega
  have hc_ne : c ≠ c' := fun h => by rw [h] at hlt_birth; exact lt_irrefl _ hlt_birth
  let e := prefixSublevelIso hfin hreg.1 hm0 (le_of_lt m.2)
  have hnot_sub : ¬Subsingleton (sublevelGraph (oneSkeleton K)
      (fun v : K.vertices => heightFn (unitVec θ) v.1)
      (heightFn (unitVec θ) (ord[m.1 - 1]'(by omega)).1)).ConnectedComponent := by
    intro hsub
    have heq := hsub.elim (SimpleGraph.ConnectedComponent.map e.toHom c)
      (SimpleGraph.ConnectedComponent.map e.toHom c')
    have hinv : ∀ d, SimpleGraph.ConnectedComponent.map e.symm.toHom
        (SimpleGraph.ConnectedComponent.map e.toHom d) = d := fun d => by
      induction d using SimpleGraph.ConnectedComponent.ind with | _ x => rfl
    have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) heq
    rw [hinv, hinv] at this
    exact hc_ne this
  have ha_lt_c : heightFn (unitVec θ) (ord[m.1 - 1]'(by omega)).1 <
      heightFn (unitVec θ) center := by
    by_contra hge; push Not at hge
    have hconn := starShaped_sublevelGraph_connected_of_ge hfin hcenter hstar θ _ hge
    exact hnot_sub ⟨fun a b => by
      induction a using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction b using SimpleGraph.ConnectedComponent.ind with
        | _ v => exact SimpleGraph.ConnectedComponent.sound (hconn u v)⟩
  have hle_c : heightFn (unitVec θ) p.2.1 ≤ heightFn (unitVec θ) center := by
    by_contra hgt; push Not at hgt
    rw [hp2] at hgt
    have hm_len : m.1 < (genericOrder K hfin θ).length := m.2
    have hcenter_nvert : center ∉ K.vertices := by
      intro hcv
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp
        ((genericOrder_sorted K hfin θ).complete ⟨center, hcv⟩)
      have hjm : j < m.1 := by
        by_contra hge; push Not at hge
        have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ)
          (i := m) (j := ⟨j, hj⟩) (by dsimp; omega)
        change heightFn (unitVec θ) (ord[m]).1 ≤
          heightFn (unitVec θ) ((genericOrder K hfin θ)[j]'hj).1 at hle
        rw [hjeq] at hle; linarith
      have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ)
        (i := ⟨j, hj⟩) (j := ⟨m.1 - 1, by omega⟩) (by dsimp; omega)
      change heightFn (unitVec θ) ((genericOrder K hfin θ)[j]'hj).1 ≤
        heightFn (unitVec θ) (ord[m.1 - 1]'(by omega)).1 at hle
      rw [hjeq] at hle; linarith
    have hgap : ∀ v : K.vertices, heightFn (unitVec θ) v.1 < heightFn (unitVec θ) center →
        heightFn (unitVec θ) v.1 ≤ heightFn (unitVec θ) (ord[m.1 - 1]'(by omega)).1 := by
      intro v hv
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ).complete v)
      have hjm : j < m.1 := by
        by_contra hge; push Not at hge
        have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ)
          (i := m) (j := ⟨j, hj⟩) (by dsimp; omega)
        change heightFn (unitVec θ) (ord[m]).1 ≤
          heightFn (unitVec θ) ((genericOrder K hfin θ)[j]'hj).1 at hle
        rw [hjeq] at hle; linarith
      have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ)
        (i := ⟨j, hj⟩) (j := ⟨m.1 - 1, by omega⟩) (by dsimp; omega)
      change heightFn (unitVec θ) ((genericOrder K hfin θ)[j]'hj).1 ≤
        heightFn (unitVec θ) (ord[m.1 - 1]'(by omega)).1 at hle
      rwa [hjeq] at hle
    exact hnot_sub (starShaped_sublevelGraph_subsingleton_of_not_mem_vertices hfin hstar ha_lt_c
      (hreg.2 hcenter_nvert) hgap)
  constructor
  · rcases lt_or_eq_of_le hle_c with hlt | heq
    · exact Or.inl hlt
    · right
      by_cases hcv : center ∈ K.vertices
      · by_contra hne
        exact hreg.1 p.2 ⟨center, hcv⟩ (fun h => hne (congrArg Subtype.val h)) heq
      · exact absurd heq (hreg.2 hcv p.2)
  · intro hnv
    exact lt_of_le_of_ne hle_c (hreg.2 hnv p.2)

/-! ## Unified State (`L`/`R`) and Lyapunov Angle `pairAngle` -/

/-- Unified `R`-state predicate at a regular angle `θ` for a pair `p = (v_b, v_d)`:
`IsRightState` holds iff at the death step `m` (`ord[m] = p.2`), the dying component `c_b`
(`compBirthVert c_b = p.1`) lies strictly left (`PrefixCompSlopeLt c_b c_old`) of the surviving
oldest adjacent component `c_old` (which is `C_ess` when `p.2 = center`). -/
def IsRightState (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (center : Plane) (θ : ℝ) (p : K.vertices × K.vertices) : Prop :=
  let ord := genericOrder K hfin θ
  ∃ (m : Fin ord.length) (c_b c_old : (prefixGraph (oneSkeleton K) ord m.1).ConnectedComponent),
    c_b ∈ adjPrevComps (oneSkeleton K) ord m ∧
    c_old ∈ adjPrevComps (oneSkeleton K) ord m ∧
    (∀ c ∈ adjPrevComps (oneSkeleton K) ord m, compBirthIdx c_old ≤ compBirthIdx c) ∧
    compBirthVert c_b = p.1 ∧ ord[m] = p.2 ∧ PrefixCompSlopeLt center θ c_b c_old

theorem isRightState_iff {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} {θ : ℝ} {p : K.vertices × K.vertices} :
    IsRightState K hfin center θ p ↔
      let ord := genericOrder K hfin θ
      ∃ (m : Fin ord.length) (c_b c_old : (prefixGraph (oneSkeleton K) ord m.1).ConnectedComponent),
        c_b ∈ adjPrevComps (oneSkeleton K) ord m ∧
        c_old ∈ adjPrevComps (oneSkeleton K) ord m ∧
        (∀ c ∈ adjPrevComps (oneSkeleton K) ord m, compBirthIdx c_old ≤ compBirthIdx c) ∧
        compBirthVert c_b = p.1 ∧ ord[m] = p.2 ∧ PrefixCompSlopeLt center θ c_b c_old := by
  exact Iff.rfl

/-- Witness characterization of `IsRightState`: given any valid death-step witness `(m, c_b, c_old)`
for `p`, `IsRightState` holds iff `PrefixCompSlopeLt center θ c_b c_old`. -/
theorem isRightState_iff_of_witness {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ : ℝ}
    {m : Fin (genericOrder K hfin θ).length}
    {c_b c_old : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m.1).ConnectedComponent}
    (hcb : c_b ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m)
    (hcold : c_old ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m)
    (hmin : ∀ c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m,
      compBirthIdx c_old ≤ compBirthIdx c)
    {p : K.vertices × K.vertices} (hpb : compBirthVert c_b = p.1)
    (hpd : (genericOrder K hfin θ)[m] = p.2) :
    IsRightState K hfin center θ p ↔ PrefixCompSlopeLt center θ c_b c_old := by
  let ord := genericOrder K hfin θ
  have hnodup := (genericOrder_sorted K hfin θ).nodup
  constructor
  · rintro ⟨m', c_b', c_old', hcb', hcold', hmin', hpb', hpd', hlt'⟩
    have hm_eq : m' = m := (List.nodup_iff_injective_getElem.mp hnodup) (hpd'.trans hpd.symm)
    subst hm_eq
    have hcb_eq : c_b' = c_b := by
      obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b'
      obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c_b
      let i₁ : Fin ord.length := ⟨compBirthIdx c_b', hj₁⟩
      let i₂ : Fin ord.length := ⟨compBirthIdx c_b, hj₂⟩
      have h12 : ord[i₁] = ord[i₂] :=
        (compBirthVert_eq c_b').symm.trans (hpb'.trans (hpb.symm.trans (compBirthVert_eq c_b)))
      exact compBirthIdx_injective
        (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) h12))
    have hcold_eq : c_old' = c_old :=
      compBirthIdx_injective (le_antisymm (hmin' c_old hcold) (hmin c_old' hcold'))
    rwa [hcb_eq, hcold_eq] at hlt'
  · intro hlt
    exact ⟨m, c_b, c_old, hcb, hcold, hmin, hpb, hpd, hlt⟩

/-- Complement characterization of `¬IsRightState` below `h_θ(center)`: `¬IsRightState` holds iff
`PrefixCompSlopeLt center θ c_old c_b` (`L`-state). -/
theorem not_isRightState_iff_of_witness {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hstar : StarConvex ℝ center K.space)
    {θ : ℝ} (hgen : IsGenericAngle K θ)
    {m : Fin (genericOrder K hfin θ).length} (hm0 : 0 < m.1)
    (hlt_c : heightFn (unitVec θ) ((genericOrder K hfin θ)[m.1 - 1]'(by omega)).1 <
      heightFn (unitVec θ) center)
    {c_b c_old : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m.1).ConnectedComponent}
    (hcb : c_b ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m)
    (hcold : c_old ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m)
    (hmin : ∀ c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ) m,
      compBirthIdx c_old ≤ compBirthIdx c)
    (hne : c_b ≠ c_old)
    {p : K.vertices × K.vertices} (hpb : compBirthVert c_b = p.1)
    (hpd : (genericOrder K hfin θ)[m] = p.2) :
    ¬IsRightState K hfin center θ p ↔ PrefixCompSlopeLt center θ c_old c_b := by
  rw [isRightState_iff_of_witness hfin hcb hcold hmin hpb hpd]
  rcases prefixCompSlopeLt_trichotomous hfin hstar hgen hm0 (le_of_lt m.2) hlt_c c_b c_old with
    hbo | heq | hob
  · refine ⟨fun h => absurd hbo h, fun hob => ?_⟩
    exfalso
    induction c_b using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c_old using SimpleGraph.ConnectedComponent.ind with
      | _ v => linarith [hbo u v rfl rfl, hob v u rfl rfl]
  · exact absurd heq hne
  · refine ⟨fun _ => hob, fun _ hbo => ?_⟩
    induction c_b using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c_old using SimpleGraph.ConnectedComponent.ind with
      | _ v => linarith [hbo u v rfl rfl, hob v u rfl rfl]

/-- Vertex set (as a `Finset`) of a connected component of `prefixGraph (oneSkeleton K) ord m`. -/
noncomputable def compVertFinset {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {ord : List K.vertices} {m : ℕ}
    (c : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent) : Finset K.vertices :=
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  let _ := Classical.decPred (fun v : K.vertices =>
    ∃ hv : v ∈ prefixVerts ord m,
      (prefixGraph (oneSkeleton K) ord m).connectedComponentMk ⟨v, hv⟩ = c)
  Finset.univ.filter fun v =>
    ∃ hv : v ∈ prefixVerts ord m,
      (prefixGraph (oneSkeleton K) ord m).connectedComponentMk ⟨v, hv⟩ = c

theorem mem_compVertFinset_iff {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {ord : List K.vertices} {m : ℕ}
    (c : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent) (v : K.vertices) :
    v ∈ compVertFinset hfin c ↔
      ∃ hv : v ∈ prefixVerts ord m,
        (prefixGraph (oneSkeleton K) ord m).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let _ := Fintype.ofFinite K.vertices
  unfold compVertFinset; simp

theorem compVertFinset_nonempty {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {ord : List K.vertices} {m : ℕ}
    (c : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent) :
    (compVertFinset hfin c).Nonempty := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u => exact ⟨u.1, (mem_compVertFinset_iff hfin _ u.1).mpr ⟨u.2, rfl⟩⟩

/-- Lyapunov angle `pairAngle K hfin center θ p ∈ (θ + π/2, θ + 3π/2)`:
- For interior deaths (`p.2.1 ≠ center`): `unwrappedAngle center θ p.2.1`.
- For center deaths (`p.2.1 = center`): `max_{v ∈ c_b} unwrappedAngle center θ v.1` in State `R`,
  and `min_{v ∈ c_b} unwrappedAngle center θ v.1` in State `L`. -/
noncomputable def pairAngle (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (center : Plane) (θ : ℝ) (p : K.vertices × K.vertices) : ℝ :=
  let _ := Classical.propDecidable
  let ord := genericOrder K hfin θ
  if _ : p.2.1 ≠ center then
    unwrappedAngle center θ p.2.1
  else if h : ∃ (m : Fin ord.length)
      (c_b : (prefixGraph (oneSkeleton K) ord m.1).ConnectedComponent),
      compBirthVert c_b = p.1 ∧ ord[m] = p.2 then
    let m := Classical.choose h
    let c_b := Classical.choose (Classical.choose_spec h)
    let angles := (compVertFinset hfin c_b).image
      (fun v : K.vertices => unwrappedAngle center θ v.1)
    have hne : angles.Nonempty := (compVertFinset_nonempty hfin c_b).image _
    if IsRightState K hfin center θ p then angles.max' hne else angles.min' hne
  else θ + Real.pi

theorem pairAngle_eq_type1 {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (center : Plane) (θ : ℝ) {p : K.vertices × K.vertices} (hne : p.2.1 ≠ center) :
    pairAngle K hfin center θ p = unwrappedAngle center θ p.2.1 := by
  unfold pairAngle
  simp [hne]

theorem pairAngle_eq_type2 {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (center : Plane) (θ : ℝ) {p : K.vertices × K.vertices} (heq : p.2.1 = center)
    {m : Fin (genericOrder K hfin θ).length}
    {c_b : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m.1).ConnectedComponent}
    (hpb : compBirthVert c_b = p.1) (hpd : (genericOrder K hfin θ)[m] = p.2) :
    let _ := Classical.propDecidable
    let angles := (compVertFinset hfin c_b).image
      (fun v : K.vertices => unwrappedAngle center θ v.1)
    pairAngle K hfin center θ p =
      if IsRightState K hfin center θ p then
        angles.max' ((compVertFinset_nonempty hfin c_b).image _)
      else
        angles.min' ((compVertFinset_nonempty hfin c_b).image _) := by
  classical
  have hnodup := (genericOrder_sorted K hfin θ).nodup
  have hex : ∃ (m' : Fin (genericOrder K hfin θ).length)
      (c' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m'.1).ConnectedComponent),
      compBirthVert c' = p.1 ∧ (genericOrder K hfin θ)[m'] = p.2 := ⟨m, c_b, hpb, hpd⟩
  have hchoose_eq : ∀ (h2 : ∃ (m' : Fin (genericOrder K hfin θ).length)
      (c' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ) m'.1).ConnectedComponent),
      compBirthVert c' = p.1 ∧ (genericOrder K hfin θ)[m'] = p.2),
      compVertFinset hfin (Classical.choose (Classical.choose_spec h2)) =
        compVertFinset hfin c_b := by
    intro h2
    set m' := Classical.choose h2
    set c' := Classical.choose (Classical.choose_spec h2)
    have hspec := Classical.choose_spec (Classical.choose_spec h2)
    have hm_eq : m' = m := (List.nodup_iff_injective_getElem.mp hnodup) (hspec.2.trans hpd.symm)
    subst hm_eq
    have hc_eq : c' = c_b := by
      obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c'
      obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c_b
      let i₁ : Fin (genericOrder K hfin θ).length := ⟨compBirthIdx c', hj₁⟩
      let i₂ : Fin (genericOrder K hfin θ).length := ⟨compBirthIdx c_b, hj₂⟩
      have h12 : (genericOrder K hfin θ)[i₁] = (genericOrder K hfin θ)[i₂] :=
        (compBirthVert_eq c').symm.trans (hspec.1.trans (hpb.symm.trans (compBirthVert_eq c_b)))
      exact compBirthIdx_injective
        (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) h12))
    rw [hc_eq]
  unfold pairAngle
  dsimp only
  have h1 : ¬(p.2.1 ≠ center) := not_not.mpr heq
  simp only [h1, ↓reduceDIte, hex, hchoose_eq hex]

/-- `pairAngle` always lies in the sliding open window `(θ + π/2, θ + 3π/2)`. -/
theorem pairAngle_mem_Ioo (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (center : Plane) (θ : ℝ) (p : K.vertices × K.vertices) :
    θ + Real.pi / 2 < pairAngle K hfin center θ p ∧
      pairAngle K hfin center θ p < θ + 3 * Real.pi / 2 := by
  unfold pairAngle
  dsimp only
  split_ifs with h1 h2 h3
  · exact unwrappedAngle_mem_Ioo center θ p.2.1
  · let c_b := Classical.choose (Classical.choose_spec h2)
    have hne : ((compVertFinset hfin c_b).image
        (fun v : K.vertices => unwrappedAngle center θ v.1)).Nonempty :=
      (compVertFinset_nonempty hfin c_b).image _
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [← hv]; exact unwrappedAngle_mem_Ioo center θ v.1
  · let c_b := Classical.choose (Classical.choose_spec h2)
    have hne : ((compVertFinset hfin c_b).image
        (fun v : K.vertices => unwrappedAngle center θ v.1)).Nonempty :=
      (compVertFinset_nonempty hfin c_b).image _
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hv]; exact unwrappedAngle_mem_Ioo center θ v.1
  · constructor <;> linarith [Real.pi_pos]

/-! ## Constancy on Regular Intervals and Exact Boundary Angles -/

/-- On a closed interval `[θ₁, θ₂]` of generic angles, the strict height ordering is constant. -/
theorem same_lt_on_generic_Icc {K : Geometry.SimplicialComplex ℝ Plane} {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    (hgen : ∀ θ ∈ Set.Icc θ₁ θ₂, IsGenericAngle K θ) (u v : K.vertices) :
    heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) v.1 ↔
      heightFn (unitVec θ₂) u.1 < heightFn (unitVec θ₂) v.1 := by
  have haux : ∀ a b : K.vertices,
      heightFn (unitVec θ₁) a.1 < heightFn (unitVec θ₁) b.1 →
      heightFn (unitVec θ₂) a.1 < heightFn (unitVec θ₂) b.1 := by
    intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    by_contra hge; push Not at hge
    let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) b.1 - heightFn (unitVec θ) a.1
    have hf_cont : ContinuousOn f (Set.Icc θ₁ θ₂) := by
      have h1 : Continuous (fun θ => heightFn (unitVec θ) b.1) := by
        have : (fun θ => heightFn (unitVec θ) b.1) =
            fun θ => b.1 0 * Real.cos θ + b.1 1 * Real.sin θ := by
          ext θ; exact heightFn_unitVec θ b.1
        rw [this]
        exact (continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin)
      have h2 : Continuous (fun θ => heightFn (unitVec θ) a.1) := by
        have : (fun θ => heightFn (unitVec θ) a.1) =
            fun θ => a.1 0 * Real.cos θ + a.1 1 * Real.sin θ := by
          ext θ; exact heightFn_unitVec θ a.1
        rw [this]
        exact (continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin)
      exact (h1.sub h2).continuousOn
    obtain ⟨θ₀, hθ₀, hf0⟩ := intermediate_value_Icc' hle hf_cont
      ⟨show f θ₂ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₁ by simp only [f]; linarith⟩
    exact hgen θ₀ hθ₀ a b hne (by simp only [f] at hf0; linarith)
  constructor
  · exact haux u v
  · intro hlt₂
    have hne : u ≠ v := fun h => by rw [h] at hlt₂; exact lt_irrefl _ hlt₂
    rcases lt_or_gt_of_ne (hgen θ₁ ⟨le_rfl, hle⟩ u v hne) with hlt₁ | hgt₁
    · exact hlt₁
    · linarith [haux v u hgt₁]

/-- Helper: on a closed interval `[θ₁, θ₂]` of regular angles, every vertex `w ≠ center` keeps
the same sign of `h_θ(w) - h_θ(center)`. -/
theorem same_lt_center_on_regular_Icc {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    {θ₁ θ₂ : ℝ} (_hle : θ₁ ≤ θ₂) (hreg : ∀ θ ∈ Set.Icc θ₁ θ₂, IsRegularAngle K center θ)
    (w : K.vertices) (h1 : heightFn (unitVec θ₁) w.1 < heightFn (unitVec θ₁) center) :
    ∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) w.1 < heightFn (unitVec θ) center := by
  intro θ hθ
  have hne : w.1 ≠ center := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  by_contra hge; push Not at hge
  let f : ℝ → ℝ := fun t => heightFn (unitVec t) w.1 - heightFn (unitVec t) center
  have hf_cont : ContinuousOn f (Set.Icc θ₁ θ) := by
    have hc : ∀ z : Plane, Continuous (fun t => heightFn (unitVec t) z) := fun z => by
      have : (fun t => heightFn (unitVec t) z) = fun t => z 0 * Real.cos t + z 1 * Real.sin t := by
        ext t; exact heightFn_unitVec t z
      rw [this]
      exact (continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)
    exact ((hc w.1).sub (hc center)).continuousOn
  obtain ⟨θ₀, hθ₀, hf0⟩ := intermediate_value_Icc hθ.1 hf_cont
    ⟨show f θ₁ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ by simp only [f]; linarith⟩
  have hθ₀_in : θ₀ ∈ Set.Icc θ₁ θ₂ := ⟨hθ₀.1, hθ₀.2.trans hθ.2⟩
  by_cases hcv : center ∈ K.vertices
  · exact (hreg θ₀ hθ₀_in).1 w ⟨center, hcv⟩ (fun h => hne (congrArg Subtype.val h))
      (by simp only [f] at hf0; linarith)
  · exact (hreg θ₀ hθ₀_in).2 hcv w (by simp only [f] at hf0; linarith)

/-- `IsRightState` and `pairAngle` are constant across any closed interval of regular angles. -/
theorem pairState_angle_const_on_regular_Icc {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    (hreg : ∀ θ ∈ Set.Icc θ₁ θ₂, IsRegularAngle K center θ)
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)) :
    (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
    pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hreg₁ := hreg θ₁ ⟨le_rfl, hle⟩
  have hreg₂ := hreg θ₂ ⟨hle, le_rfl⟩
  have hord_eq : genericOrder K hfin θ₁ = genericOrder K hfin θ₂ :=
    genericOrder_eq_of_same_lt hfin hreg₁.1 hreg₂.1
      (same_lt_on_generic_Icc hle fun θ hθ => (hreg θ hθ).1)
  have hdeath := starShaped_death_le_center hfin hcenter hstar hreg₁ hp
  let ord := genericOrder K hfin θ₁
  obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord p).mp hp
  obtain ⟨c_b, hcb, ⟨c', _, _⟩, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
  have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
  have hpd : ord[m] = p.2 := (congrArg Prod.snd hpeq).symm
  have hS_ne : (adjPrevComps (oneSkeleton K) ord m).Nonempty := ⟨c_b, hcb⟩
  obtain ⟨c_old, hcold, hmin⟩ := exists_min_compBirthIdx (oneSkeleton K) ord m.1 hS_ne
  have hlt_all : ∀ x : {v : K.vertices // v ∈ prefixVerts ord m.1},
      ∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) x.1.1 < heightFn (unitVec θ) center := by
    intro x
    obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord m.1 x.1).mp x.2
    have hlt_p2 : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) p.2.1 := by
      rw [← hjeq, ← hpd]
      exact (genericOrder_strictMono_iff hfin hreg₁.1 j m).mp hjm
    have hlt_c₁ : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center := by
      rcases hdeath.1 with hlt | heq
      · exact hlt_p2.trans hlt
      · rwa [heq] at hlt_p2
    exact same_lt_center_on_regular_Icc hle hreg x.1 hlt_c₁
  have hslope_iff : ∀ u v : {v : K.vertices // v ∈ prefixVerts ord m.1},
      radialSlope center θ₁ u.1.1 < radialSlope center θ₁ v.1.1 ↔
      radialSlope center θ₂ u.1.1 < radialSlope center θ₂ v.1.1 := by
    intro u v
    rw [← unwrappedAngle_lt_iff center θ₁, ← unwrappedAngle_lt_iff center θ₂,
      unwrappedAngle_const_on_Icc center u.1.1 hle (hlt_all u),
      unwrappedAngle_const_on_Icc center v.1.1 hle (hlt_all v)]
  have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
    have h1 := isRightState_iff_of_witness hfin (center := center) (θ := θ₁) hcb hcold hmin hpb hpd
    rw [h1]
    have htrans : ∀ (ord₂ : List K.vertices), ord = ord₂ →
        ((∃ (m' : Fin ord₂.length)
          (c_b' c_old' : (prefixGraph (oneSkeleton K) ord₂ m'.1).ConnectedComponent),
          c_b' ∈ adjPrevComps (oneSkeleton K) ord₂ m' ∧
          c_old' ∈ adjPrevComps (oneSkeleton K) ord₂ m' ∧
          (∀ c ∈ adjPrevComps (oneSkeleton K) ord₂ m', compBirthIdx c_old' ≤ compBirthIdx c) ∧
          compBirthVert c_b' = p.1 ∧ ord₂[m'] = p.2 ∧ PrefixCompSlopeLt center θ₂ c_b' c_old') ↔
        PrefixCompSlopeLt center θ₂ c_b c_old) := by
      intro ord₂ heq
      subst heq
      have hnodup := (genericOrder_sorted K hfin θ₁).nodup
      constructor
      · rintro ⟨m', c_b', c_old', hcb', hcold', hmin', hpb', hpd', hlt'⟩
        have hm_eq : m' = m := (List.nodup_iff_injective_getElem.mp hnodup) (hpd'.trans hpd.symm)
        subst hm_eq
        have hcb_eq : c_b' = c_b := by
          obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b'
          obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c_b
          let i₁ : Fin ord.length := ⟨compBirthIdx c_b', hj₁⟩
          let i₂ : Fin ord.length := ⟨compBirthIdx c_b, hj₂⟩
          have h12 : ord[i₁] = ord[i₂] :=
            (compBirthVert_eq c_b').symm.trans (hpb'.trans (hpb.symm.trans (compBirthVert_eq c_b)))
          exact compBirthIdx_injective
            (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) h12))
        have hcold_eq : c_old' = c_old :=
          compBirthIdx_injective (le_antisymm (hmin' c_old hcold) (hmin c_old' hcold'))
        rwa [hcb_eq, hcold_eq] at hlt'
      · intro hlt
        exact ⟨m, c_b, c_old, hcb, hcold, hmin, hpb, hpd, hlt⟩
    change PrefixCompSlopeLt center θ₁ c_b c_old ↔ _
    rw [show IsRightState K hfin center θ₂ p ↔ PrefixCompSlopeLt center θ₂ c_b c_old from
      htrans (genericOrder K hfin θ₂) hord_eq]
    exact ⟨fun h u₁ u₂ hu₁ hu₂ => (hslope_iff u₁ u₂).mp (h u₁ u₂ hu₁ hu₂),
      fun h u₁ u₂ hu₁ hu₂ => (hslope_iff u₁ u₂).mpr (h u₁ u₂ hu₁ hu₂)⟩
  refine ⟨hstate_iff, ?_⟩
  by_cases hne : p.2.1 ≠ center
  · rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne]
    have hlt₁ : heightFn (unitVec θ₁) p.2.1 < heightFn (unitVec θ₁) center :=
      hdeath.1.resolve_right hne
    exact unwrappedAngle_const_on_Icc center p.2.1 hle
      (same_lt_center_on_regular_Icc hle hreg p.2 hlt₁)
  · push Not at hne
    have h1 := pairAngle_eq_type2 hfin center θ₁ hne hpb hpd
    have h2_aux : ∀ (ord₂ : List K.vertices), ord = ord₂ →
        ∃ (m₂ : Fin ord₂.length) (c₂ : (prefixGraph (oneSkeleton K) ord₂ m₂.1).ConnectedComponent),
          compBirthVert c₂ = p.1 ∧ ord₂[m₂] = p.2 ∧
          compVertFinset hfin c₂ = compVertFinset hfin c_b := by
      intro ord₂ heq; subst heq; exact ⟨m, c_b, hpb, hpd, rfl⟩
    obtain ⟨m₂, c₂, hpb₂, hpd₂, hset₂⟩ := h2_aux (genericOrder K hfin θ₂) hord_eq
    have h2 := pairAngle_eq_type2 hfin center θ₂ hne hpb₂ hpd₂
    have himg : (compVertFinset hfin c_b).image
          (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
        (compVertFinset hfin c₂).image
          (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
      rw [hset₂]
      refine Finset.image_congr fun v hv => ?_
      obtain ⟨hv_pref, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
      exact unwrappedAngle_const_on_Icc center v.1 hle (hlt_all ⟨v, hv_pref⟩)
    rw [h1, h2]
    by_cases hr : IsRightState K hfin center θ₁ p
    · have hr₂ : IsRightState K hfin center θ₂ p := hstate_iff.mp hr
      simp only [hr, hr₂, ↓reduceIte]
      congr 1
    · have hr₂ : ¬IsRightState K hfin center θ₂ p := mt hstate_iff.mpr hr
      simp only [hr, hr₂, ↓reduceIte]
      congr 1

/-- Exact unwrapped angle formula for an upward center-crossing vertex
(`h_{θ₀}(w) = h_{θ₀}(center)`, `0 < heightFn (perpVec θ₀) (w - center)`): for all
`θ ∈ (θ₀ - π, θ₀)`, `unwrappedAngle center θ w = θ₀ + π / 2`. -/
theorem unwrappedAngle_boundary_pos {center w : Plane} {θ₀ θ : ℝ}
    (hw : heightFn (unitVec θ₀) w = heightFn (unitVec θ₀) center)
    (hpw : 0 < heightFn (perpVec θ₀) (w - center))
    (h1 : θ₀ - Real.pi < θ) (h2 : θ < θ₀) :
    unwrappedAngle center θ w = θ₀ + Real.pi / 2 := by
  let δ := θ - θ₀
  have hδ1 : -Real.pi < δ := by simp only [δ]; linarith
  have hδ2 : δ < 0 := by simp only [δ]; linarith
  have hsin_neg : Real.sin δ < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -δ) (by linarith)
    rw [Real.sin_neg] at hpos; linarith
  have hu : heightFn (unitVec θ) (w - center) =
      Real.sin δ * heightFn (perpVec θ₀) (w - center) := by
    rw [show θ = θ₀ + δ by simp only [δ]; ring, heightFn_unitVec_add, heightFn_sub, hw, sub_self,
      mul_zero, zero_add]
  have hp : heightFn (perpVec θ) (w - center) =
      Real.cos δ * heightFn (perpVec θ₀) (w - center) := by
    have hperp : ∀ t z, heightFn (perpVec t) z = heightFn (unitVec (t + Real.pi / 2)) z := by
      intro t z; rw [heightFn_perpVec, heightFn_unitVec, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]; ring
    rw [hperp, show θ + Real.pi / 2 = θ₀ + (δ + Real.pi / 2) by simp only [δ]; ring,
      heightFn_unitVec_add, heightFn_sub, hw, sub_self, mul_zero, zero_add,
      Real.sin_add_pi_div_two]
  have hsl : radialSlope center θ w = Real.tan (-(δ + Real.pi / 2)) := by
    rw [radialSlope_eq, hu, hp, mul_div_mul_right _ _ (ne_of_gt hpw), Real.tan_neg,
      Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, div_neg, neg_neg]
  rw [unwrappedAngle_eq, hsl, Real.arctan_tan (by linarith) (by linarith)]
  simp only [δ]; ring

/-- Exact unwrapped angle formula for a downward center-crossing vertex
(`h_{θ₀}(w) = h_{θ₀}(center)`, `heightFn (perpVec θ₀) (w - center) < 0`): for all
`θ ∈ (θ₀, θ₀ + π)`, `unwrappedAngle center θ w = θ₀ + 3 * π / 2`. -/
theorem unwrappedAngle_boundary_neg {center w : Plane} {θ₀ θ : ℝ}
    (hw : heightFn (unitVec θ₀) w = heightFn (unitVec θ₀) center)
    (hpw : heightFn (perpVec θ₀) (w - center) < 0)
    (h1 : θ₀ < θ) (h2 : θ < θ₀ + Real.pi) :
    unwrappedAngle center θ w = θ₀ + 3 * Real.pi / 2 := by
  let δ := θ - θ₀
  have hδ1 : 0 < δ := by simp only [δ]; linarith
  have hδ2 : δ < Real.pi := by simp only [δ]; linarith
  have hu : heightFn (unitVec θ) (w - center) =
      Real.sin δ * heightFn (perpVec θ₀) (w - center) := by
    rw [show θ = θ₀ + δ by simp only [δ]; ring, heightFn_unitVec_add, heightFn_sub, hw, sub_self,
      mul_zero, zero_add]
  have hp : heightFn (perpVec θ) (w - center) =
      Real.cos δ * heightFn (perpVec θ₀) (w - center) := by
    have hperp : ∀ t z, heightFn (perpVec t) z = heightFn (unitVec (t + Real.pi / 2)) z := by
      intro t z; rw [heightFn_perpVec, heightFn_unitVec, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two]; ring
    rw [hperp, show θ + Real.pi / 2 = θ₀ + (δ + Real.pi / 2) by simp only [δ]; ring,
      heightFn_unitVec_add, heightFn_sub, hw, sub_self, mul_zero, zero_add,
      Real.sin_add_pi_div_two]
  have hsl : radialSlope center θ w = Real.tan (Real.pi / 2 - δ) := by
    rw [radialSlope_eq, hu, hp, mul_div_mul_right _ _ (ne_of_lt hpw), Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [unwrappedAngle_eq, hsl, Real.arctan_tan (by linarith) (by linarith)]
  simp only [δ]; ring

/-! ## Transition-Step Interface Across a Critical Angle -/

/-- Canonical partial bijection and Lyapunov-monotonicity witness across a single critical angle
`θ₀` separating two regular angles `θ₁ < θ₀ < θ₂`. -/
structure TransitionStep (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (center : Plane) (θ₁ θ₀ θ₂ : ℝ) where
  /-- Forward partial map from `dgm0AllVertexPairs` at `θ₁` to `θ₂`. -/
  next : K.vertices × K.vertices → Option (K.vertices × K.vertices)
  /-- Backward partial map from `dgm0AllVertexPairs` at `θ₂` to `θ₁`. -/
  prev : K.vertices × K.vertices → Option (K.vertices × K.vertices)
  /-- Forward images lie in `dgm0AllVertexPairs` at `θ₂`. -/
  next_mem :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q → q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂)
  /-- Backward images lie in `dgm0AllVertexPairs` at `θ₁`. -/
  prev_mem :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂), ∀ p,
      prev q = some p → p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)
  /-- Left-inverse property on `D₁`. -/
  prev_next :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q → prev q = some p
  /-- Right-inverse property on `D₂`. -/
  next_prev :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂), ∀ p,
      prev q = some p → next p = some q
  /-- Continuity of `vertexPairCurve` across `θ₀`. -/
  cont_at :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q →
      vertexPairCurve p.1.1 p.2.1 θ₀ = vertexPairCurve q.1.1 q.2.1 θ₀
  /-- Every surviving pair stays strictly off-diagonal at `θ₀`. -/
  surviving_off_diag :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q → heightFn (unitVec θ₀) p.1.1 < heightFn (unitVec θ₀) p.2.1
  /-- Every dying pair hits the diagonal at `θ₀`. -/
  death_on_diag :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
      next p = none → heightFn (unitVec θ₀) p.1.1 = heightFn (unitVec θ₀) p.2.1
  /-- Every newly born pair exits the diagonal at `θ₀`. -/
  birth_on_diag :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂),
      prev q = none → heightFn (unitVec θ₀) q.1.1 = heightFn (unitVec θ₀) q.2.1
  /-- At most one pair is born at `θ₀`. -/
  birth_unique :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ q₁ ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂),
    ∀ q₂ ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂),
      prev q₁ = none → prev q₂ = none → q₁ = q₂
  /-- At a birth `(v_b, v_d)`, `v_b` transitions from non-local-min at `θ₁` to strict local min at
  `θ₂`. -/
  birth_local_min :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂), prev q = none →
      (∃ w : K.vertices, (oneSkeleton K).Adj w q.1 ∧
        heightFn (unitVec θ₁) w.1 < heightFn (unitVec θ₁) q.1.1) ∧
      (∀ w : K.vertices, (oneSkeleton K).Adj w q.1 →
        heightFn (unitVec θ₂) q.1.1 < heightFn (unitVec θ₂) w.1)
  /-- `R`-state is irreversible (`R → L` never occurs). -/
  state_mono :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q →
      IsRightState K hfin center θ₁ p → IsRightState K hfin center θ₂ q
  /-- Within a fixed state (`L → L` or `R → R`), `pairAngle` is non-increasing. -/
  angle_mono :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q →
      (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ q) →
      pairAngle K hfin center θ₂ q ≤ pairAngle K hfin center θ₁ p
  /-- Whenever a pair switches from `L` to `R` across `θ₀`, both `pairAngle`s lie strictly in
  the critical-angle window `(θ₀ + π/2, θ₀ + 3π/2)`. -/
  switch_bounds :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), ∀ q,
      next p = some q →
      ¬IsRightState K hfin center θ₁ p → IsRightState K hfin center θ₂ q →
      θ₀ + Real.pi / 2 < pairAngle K hfin center θ₁ p ∧
        pairAngle K hfin center θ₂ q < θ₀ + 3 * Real.pi / 2
  /-- Birth and death never occur simultaneously at the same critical angle `θ₀`. -/
  no_birth_and_death :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    (∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁), next p ≠ none) ∨
    (∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂), prev q ≠ none)

end Papers.arxiv_2505_04048

end
