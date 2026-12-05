module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2510_15546.TopDegree

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases

/-!
# Top-Degree Examples: Bipartite Signs, Tetrahedral Complex, and Two-Routes Comparison

Formalizes Sections 6 (end of `subsec:line-complex`: `rem:signs-bipartite`, `eq:tetra-top`,
`eq:tetra-top-sym`, `eq:deg-du`, and `ex:two-routes`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `vertexSimplex`, `edgeSimplex`, `orientationSignOfRef_canonRep_fin2`,
  `prod_orientationSignOfRef_switching_cycle`, `incidenceSignOfRef_edge_endpoints_mul`,
  `prod_orientationSignOfRef_cycle`, `prod_orientationSignOfRef_star_triangle`,
  `isBipartite_iff_exists_ref_orientationSign_one`: bipartite canonical signs, switching
  invariance, cycle parity `(-1)^ℓ`, star-triangle product `+1`, and balancedness
  characterization of bipartiteness.
* `topDiagPotential_unit`, `topDiagPotential_unit_three`, `hodgeBlockFun_unit_three_ref_eq`,
  `canonicalHodgeBlock_unit_three_eq`, `tetraStarGraph`, `tetraStarInterior`,
  `tetraStarInterior_lineDegree_eq_four`: tetrahedral unit-weight formulas (`n = 3`) and concrete
  8-vertex interior tetrahedron witness of line degree `4`.
* `unorientedFaceDegree`, `topDownDegree`, `schurDegree_add_topDiagPotential_unit`,
  `schurDegree_add_topDiagPotential_unit_le_topDownDegree`,
  `lineComplexBound_unit_le_topDownDegree`, `lineComplexBound_unit_eq_topDownDegree_iff`:
  unweighted comparison between the line-complex bound and the down constant `D_n^↓`, together
  with the exact equality characterization.
* `twoTrianglesGraph`, `twoTrianglesComplex`, `twoTrianglesSigma1`, `twoTrianglesSigma2`,
  `topDownDegree_twoTrianglesComplex`, `lineComplexBound_twoTrianglesComplex`,
  `lineComplexBound_lt_topDownDegree_twoTrianglesComplex_iff`,
  `opNorm_topHodgeBoundedOp_twoTrianglesComplex_one_one`, `twoTrianglesComplex_numeric_witnesses`:
  the two-glued-triangles example comparing `D_2^↓ = 3(M + ε)` with `3M + √(Mε)`, including the
  exact operator norm `4` at `M = ε = 1` and the `M < 9ε` threshold.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `rem:signs-bipartite` — `orientationSignOfRef_canonRep_fin2`,
  `prod_orientationSignOfRef_switching_cycle`, `incidenceSignOfRef_edge_endpoints_mul`,
  `prod_orientationSignOfRef_cycle`, `prod_orientationSignOfRef_star_triangle`,
  `isBipartite_iff_exists_ref_orientationSign_one`.
* `eq:tetra-top`, `eq:tetra-top-sym` — `topDiagPotential_unit_three`,
  `hodgeBlockFun_unit_three_ref_eq`, `canonicalHodgeBlock_unit_three_eq`, `tetraStarGraph`,
  `tetraStarInterior_lineDegree_eq_four`.
* `eq:deg-du` — `unorientedFaceDegree`, `topDownDegree`,
  `schurDegree_add_topDiagPotential_unit`, `lineComplexBound_unit_le_topDownDegree`,
  `lineComplexBound_unit_eq_topDownDegree_iff`.
* `ex:two-routes` — `twoTrianglesGraph`, `twoTrianglesComplex`,
  `topDownDegree_twoTrianglesComplex`, `lineComplexBound_twoTrianglesComplex`,
  `lineComplexBound_lt_topDownDegree_twoTrianglesComplex_iff`,
  `opNorm_topHodgeBoundedOp_twoTrianglesComplex_one_one`, `twoTrianglesComplex_numeric_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15546

open scoped ENNReal

/-! ### 4. Signs, cycle parity, and bipartiteness at degree `n = 1` -/

noncomputable section BipartiteSigns

variable {V : Type*}

/-- Canonical vertex simplex `{v}` of degree `0` in `G`. -/
def vertexSimplex (G : SimpleGraph V) (v : V) : UnorientedSimplex G 0 :=
  ⟨{v}, Finset.card_singleton v, by simp⟩

@[simp] theorem vertexSimplex_val (G : SimpleGraph V) (v : V) :
    (vertexSimplex G v).1 = {v} := by rfl

/-- Unoriented edge simplex `{u, v}` of degree `1` from `G.Adj u v`. -/
def edgeSimplex {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : UnorientedSimplex G 1 :=
  let _ := Classical.decEq V
  ⟨{u, v}, Finset.card_pair h.ne, by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ ↦ h⟩

@[simp] theorem mem_edgeSimplex_iff {G : SimpleGraph V} {u v w : V} (h : G.Adj u v) :
    w ∈ (edgeSimplex h).1 ↔ w = u ∨ w = v := by
  classical
  change w ∈ ({u, v} : Finset V) ↔ w = u ∨ w = v
  exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)

theorem vertexSimplex_subset_edgeSimplex_left {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (vertexSimplex G u).1 ⊆ (edgeSimplex h).1 := by
  intro w hw
  rw [vertexSimplex_val, Finset.mem_singleton] at hw
  exact (mem_edgeSimplex_iff h).mpr (Or.inl hw)

theorem vertexSimplex_subset_edgeSimplex_right {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (vertexSimplex G v).1 ⊆ (edgeSimplex h).1 := by
  intro w hw
  rw [vertexSimplex_val, Finset.mem_singleton] at hw
  exact (mem_edgeSimplex_iff h).mpr (Or.inr hw)

/-- On a `2`-colored graph, canonical top-degree signs at `n = 1` are identically `+1`. -/
theorem orientationSignOfRef_canonRep_fin2 {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {e e' : UnorientedSimplex G 1} (hadj : (lineComplex G 1).Adj e e') :
    orientationSignOfRef le_rfl (canonRep c) (canonRep_toUnoriented c) e e' = 1 := by
  rw [orientationSignOfRef_canonRep le_rfl c hadj]
  let i := unsharedColorRank c hadj; let j := unsharedColorRank c hadj.symm
  let τ := lineComplexCommonFace le_rfl hadj
  have hfi := face_canonRep_unsharedColorRank c hadj
  have hfj := face_canonRep_unsharedColorRank c hadj.symm
  have hshared : (canonRep c e).1 (i.succAbove 0) = (canonRep c e').1 (j.succAbove 0) := by
    have h1 : (canonRep c e).1 (i.succAbove 0) ∈ τ.1 := by
      dsimp only [τ]
      exact (congr_arg Subtype.val hfi).symm ▸ ((canonRep c e).face i).apply_mem_toUnoriented 0
    have h2 : (canonRep c e').1 (j.succAbove 0) ∈ τ.1 := by
      dsimp only [τ]
      exact (congr_arg Subtype.val (hfj.trans (lineComplexCommonFace_symm le_rfl hadj))).symm ▸
        ((canonRep c e').face j).apply_mem_toUnoriented 0
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp τ.2.1
    rw [hw, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
  have hij : i = j := by
    have hc1 := bipartite_fin2_canonRep_colors c e
    have hc2 := bipartite_fin2_canonRep_colors c e'
    have hceq : c ((canonRep c e).1 (i.succAbove 0)) = c ((canonRep c e').1 (j.succAbove 0)) :=
      congr_arg c hshared
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    rcases hfin2 i with hi | hi <;> rcases hfin2 j with hj | hj <;> simp_all
  change (-1 : ℤˣ) ^ ((i : ℕ) + (j : ℕ)) = 1
  rw [hij, ← two_mul, pow_mul]; norm_num

private def cycleNext (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Fin ℓ ≃ Fin ℓ where
  toFun i := ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  invFun i := ⟨(i.1 + ℓ - 1) % ℓ, Nat.mod_lt _ hℓ⟩
  left_inv i := Fin.ext <| by
    dsimp only
    by_cases h : i.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + ℓ - 1 = i.1 + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have hi : i.1 + 1 = ℓ := by omega
      rw [hi, Nat.mod_self, zero_add]
      have hsub : ℓ - 1 < ℓ := by omega
      rw [Nat.mod_eq_of_lt hsub]
      omega
  right_inv i := Fin.ext <| by
    dsimp only
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add]
      have hsub : ℓ - 1 < ℓ := by omega
      rw [Nat.mod_eq_of_lt hsub, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
    · have hmod : (i.1 + ℓ - 1) % ℓ = i.1 - 1 := by
        rw [show i.1 + ℓ - 1 = (i.1 - 1) + ℓ by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

/-- Switching invariance: changing edge orientations leaves the sign product around any cycle in
`lineComplex G n` invariant. -/
theorem prod_orientationSignOfRef_switching_cycle {G : SimpleGraph V} {n ℓ : ℕ} (hn : 1 ≤ n)
    (hℓ : 1 ≤ ℓ)
    (ref₁ : UnorientedSimplex G n → OrderedClique G n) (href₁ : ∀ σ, (ref₁ σ).toUnoriented = σ)
    (ref₂ : UnorientedSimplex G n → OrderedClique G n) (href₂ : ∀ σ, (ref₂ σ).toUnoriented = σ)
    (σ : Fin ℓ → UnorientedSimplex G n)
    (hadj : ∀ i : Fin ℓ, (lineComplex G n).Adj (σ i) (σ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) :
    (∏ i : Fin ℓ, orientationSignOfRef hn ref₂ href₂ (σ i)
        (σ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)) =
      ∏ i : Fin ℓ, orientationSignOfRef hn ref₁ href₁ (σ i)
        (σ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
  let s := refSwitchingSign ref₁ href₁ ref₂ href₂
  let next := cycleNext ℓ hℓ
  have hrew : ∀ i : Fin ℓ,
      orientationSignOfRef hn ref₂ href₂ (σ i) (σ (next i)) =
        s (σ i) * orientationSignOfRef hn ref₁ href₁ (σ i) (σ (next i)) * s (σ (next i)) :=
    fun i ↦ orientationSignOfRef_switching hn ref₁ href₁ ref₂ href₂ (hadj i)
  change (∏ i : Fin ℓ, orientationSignOfRef hn ref₂ href₂ (σ i) (σ (next i))) =
    ∏ i : Fin ℓ, orientationSignOfRef hn ref₁ href₁ (σ i) (σ (next i))
  simp_rw [hrew, Finset.prod_mul_distrib]
  have hshift : (∏ i : Fin ℓ, s (σ (next i))) = ∏ i : Fin ℓ, s (σ i) :=
    Equiv.prod_comp next (fun i ↦ s (σ i))
  have hsq : (∏ i : Fin ℓ, s (σ i)) * (∏ i : Fin ℓ, s (σ i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by
      rcases Int.units_eq_one_or (s (σ i)) with h | h <;> simp [h]
  rw [hshift, mul_right_comm, hsq, one_mul]

/-- Product of the two endpoint incidence signs on any oriented edge equals `-1`. -/
theorem incidenceSignOfRef_edge_endpoints_mul {G : SimpleGraph V}
    (ref0 : UnorientedSimplex G 0 → OrderedClique G 0) (href0 : ∀ τ, (ref0 τ).toUnoriented = τ)
    (ref1 : UnorientedSimplex G 1 → OrderedClique G 1) (href1 : ∀ e, (ref1 e).toUnoriented = e)
    {u v : V} (huv : G.Adj u v) :
    incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G u) (edgeSimplex huv)
        (vertexSimplex_subset_edgeSimplex_left huv) *
      incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G v) (edgeSimplex huv)
        (vertexSimplex_subset_edgeSimplex_right huv) = -1 := by
  simp only [incidenceSignOfRef_succ]
  have hface : ∀ (w : V) (hw : (vertexSimplex G w).1 ⊆ (edgeSimplex huv).1)
      (k : Fin 2) (hk : (ref1 (edgeSimplex huv)).1 k ≠ w),
      cliqueIncidenceSign (ref0 (vertexSimplex G w)) (ref1 (edgeSimplex huv))
        (by rwa [href0, href1]) = (-1 : ℤˣ) ^ (k : ℕ) := fun w hw k hk ↦ by
    have hother : (ref1 (edgeSimplex huv)).face k = (ref0 (vertexSimplex G w)).permute 1 := by
      ext a; rw [Fin.eq_zero a, OrderedClique.face_apply, OrderedClique.permute_one]
      have h0 : (ref0 (vertexSimplex G w)).1 0 = w := by
        have hm := (ref0 (vertexSimplex G w)).apply_mem_toUnoriented 0
        rw [href0, vertexSimplex_val] at hm; exact Finset.mem_singleton.mp hm
      rw [h0]
      have hw_mem : w ∈ (ref1 (edgeSimplex huv)).toUnoriented.1 := by
        rw [href1]; exact hw (by simp [vertexSimplex_val])
      rcases (ref1 (edgeSimplex huv)).mem_toUnoriented_iff.mp hw_mem with ⟨p, hp⟩
      have hpk : p ≠ k := fun h ↦ hk (h ▸ hp)
      have hp_eq : k.succAbove 0 = p := by fin_cases k <;> fin_cases p <;> simp_all
      rw [hp_eq, hp]
    rw [cliqueIncidenceSign_eq_of_face_eq_permute _ _ _ hother, map_one, mul_one]
  have h0_mem : (ref1 (edgeSimplex huv)).1 0 ∈ (edgeSimplex huv).1 := by
    have hm := (ref1 (edgeSimplex huv)).apply_mem_toUnoriented 0; rwa [href1] at hm
  rw [mem_edgeSimplex_iff] at h0_mem
  rcases h0_mem with h0u | h0v
  · have h1v : (ref1 (edgeSimplex huv)).1 1 = v := by
      have hm := (ref1 (edgeSimplex huv)).apply_mem_toUnoriented 1
      rw [href1, mem_edgeSimplex_iff] at hm
      rcases hm with h1u | h1v'
      · exact ((ref1 (edgeSimplex huv)).injective.ne (by decide : (0 : Fin 2) ≠ 1)
          (h0u.trans h1u.symm)).elim
      · exact h1v'
    rw [hface u (vertexSimplex_subset_edgeSimplex_left huv) 1 (by rw [h1v]; exact huv.ne.symm),
      hface v (vertexSimplex_subset_edgeSimplex_right huv) 0 (by rw [h0u]; exact huv.ne)]
    norm_num
  · have h1u : (ref1 (edgeSimplex huv)).1 1 = u := by
      have hm := (ref1 (edgeSimplex huv)).apply_mem_toUnoriented 1
      rw [href1, mem_edgeSimplex_iff] at hm
      rcases hm with h1u' | h1v
      · exact h1u'
      · exact ((ref1 (edgeSimplex huv)).injective.ne (by decide : (0 : Fin 2) ≠ 1)
          (h0v.trans h1v.symm)).elim
    rw [hface u (vertexSimplex_subset_edgeSimplex_left huv) 0 (by rw [h0v]; exact huv.ne.symm),
      hface v (vertexSimplex_subset_edgeSimplex_right huv) 1 (by rw [h1u]; exact huv.ne)]
    norm_num

/-- Along any closed cycle `x_0, ..., x_{ℓ-1}` of length `ℓ ≥ 3` with distinct consecutive edges
`e_i = {x_i, x_{i+1}}`, the product of edge orientation signs equals `(-1)^ℓ`, independent of the
chosen reference orientations. -/
theorem prod_orientationSignOfRef_cycle {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (ref1 : UnorientedSimplex G 1 → OrderedClique G 1) (href1 : ∀ e, (ref1 e).toUnoriented = e)
    (x : Fin ℓ → V)
    (hadj_v : ∀ i : Fin ℓ, G.Adj (x i) (x ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩))
    (hne_step : ∀ i : Fin ℓ,
      x i ≠ x ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩) :
    (∏ i : Fin ℓ, orientationSignOfRef le_rfl ref1 href1
        (edgeSimplex (hadj_v i))
        (edgeSimplex (hadj_v ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩))) = (-1 : ℤˣ) ^ ℓ := by
  let next := cycleNext ℓ (by omega)
  let e : Fin ℓ → UnorientedSimplex G 1 := fun i ↦ edgeSimplex (hadj_v i)
  have hnext2 : ∀ i : Fin ℓ, next (next i) = ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩ := fun i ↦
    Fin.ext <| by
      change (((i.1 + 1) % ℓ) + 1) % ℓ = (i.1 + 2) % ℓ
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have he_adj : ∀ i : Fin ℓ, (lineComplex G 1).Adj (e i) (e (next i)) := fun i ↦ by
    have hne : e i ≠ e (next i) := fun heq ↦ by
      have hmem : x (next (next i)) ∈ (e (next i)).1 := (mem_edgeSimplex_iff _).mpr (Or.inr rfl)
      rw [← heq, mem_edgeSimplex_iff] at hmem
      rcases hmem with h1 | h2
      · exact hne_step i (by rw [← hnext2 i, h1])
      · exact (hadj_v (next i)).ne h2.symm
    refine (lineComplex_adj_iff_exists_unique_common_face le_rfl).mpr
      ⟨hne, vertexSimplex G (x (next i)),
        ⟨vertexSimplex_subset_edgeSimplex_right (hadj_v i),
          vertexSimplex_subset_edgeSimplex_left (hadj_v (next i))⟩,
        fun τ ⟨hτ₁, hτ₂⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp τ.2.1
    have hw₁ : w ∈ (e i).1 := hτ₁ (by rw [hw]; simp)
    have hw₂ : w ∈ (e (next i)).1 := hτ₂ (by rw [hw]; simp)
    rw [mem_edgeSimplex_iff] at hw₁ hw₂
    refine Subtype.ext (by
      rw [hw, vertexSimplex_val]; congr 1
      rcases hw₁ with rfl | h'
      · rcases hw₂ with h1 | h2
        · exact ((hadj_v i).ne h1).elim
        · exact (hne_step i (h2.trans (show x ⟨((next i).1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ =
            x ⟨(i.1 + 2) % ℓ, Nat.mod_lt _ (by omega)⟩ from congr_arg x (hnext2 i)))).elim
      · exact h')
  have hcf : ∀ i : Fin ℓ, lineComplexCommonFace le_rfl (he_adj i) = vertexSimplex G (x (next i)) :=
    fun i ↦ ((eq_lineComplexCommonFace_iff le_rfl (he_adj i)).mpr
      ⟨vertexSimplex_subset_edgeSimplex_right (hadj_v i),
        vertexSimplex_subset_edgeSimplex_left (hadj_v (next i))⟩).symm
  let ref0 := defaultRefRep G 0; have href0 := defaultRefRep_toUnoriented G 0
  have hη : ∀ i : Fin ℓ, orientationSignOfRef le_rfl ref1 href1 (e i) (e (next i)) =
      incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G (x (next i))) (e i)
        (vertexSimplex_subset_edgeSimplex_right (hadj_v i)) *
      incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G (x (next i))) (e (next i))
        (vertexSimplex_subset_edgeSimplex_left (hadj_v (next i))) := fun i ↦ by
    rw [orientationSignOfRef_of_adj le_rfl ref0 href0 ref1 href1 (he_adj i),
      incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf i)
        (e i) _ (vertexSimplex_subset_edgeSimplex_right (hadj_v i)),
      incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf i)
        (e (next i)) _ (vertexSimplex_subset_edgeSimplex_left (hadj_v (next i)))]
  change (∏ i : Fin ℓ, orientationSignOfRef le_rfl ref1 href1 (e i) (e (next i))) = _
  simp_rw [hη, Finset.prod_mul_distrib]
  have hshift : (∏ i : Fin ℓ, incidenceSignOfRef le_rfl ref0 href0 ref1 href1
        (vertexSimplex G (x (next i))) (e (next i))
        (vertexSimplex_subset_edgeSimplex_left (hadj_v (next i)))) =
      ∏ i : Fin ℓ, incidenceSignOfRef le_rfl ref0 href0 ref1 href1
        (vertexSimplex G (x i)) (e i) (vertexSimplex_subset_edgeSimplex_left (hadj_v i)) :=
    Equiv.prod_comp next (fun i ↦ incidenceSignOfRef le_rfl ref0 href0 ref1 href1
      (vertexSimplex G (x i)) (e i) (vertexSimplex_subset_edgeSimplex_left (hadj_v i)))
  rw [hshift, mul_comm, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin ℓ,
      incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G (x i)) (e i)
        (vertexSimplex_subset_edgeSimplex_left (hadj_v i)) *
      incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G (x (next i))) (e i)
        (vertexSimplex_subset_edgeSimplex_right (hadj_v i)) = -1 := fun i ↦
    incidenceSignOfRef_edge_endpoints_mul ref0 href0 ref1 href1 (hadj_v i)
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Star-triangle product around three distinct edges sharing a common vertex `x` equals `+1`. -/
theorem prod_orientationSignOfRef_star_triangle {G : SimpleGraph V}
    (ref1 : UnorientedSimplex G 1 → OrderedClique G 1) (href1 : ∀ e, (ref1 e).toUnoriented = e)
    {x : V} {e₁ e₂ e₃ : UnorientedSimplex G 1}
    (hx₁ : x ∈ e₁.1) (hx₂ : x ∈ e₂.1) (hx₃ : x ∈ e₃.1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁) :
    orientationSignOfRef le_rfl ref1 href1 e₁ e₂ *
      orientationSignOfRef le_rfl ref1 href1 e₂ e₃ *
      orientationSignOfRef le_rfl ref1 href1 e₃ e₁ = 1 := by
  classical
  have hpair : ∀ {a b : UnorientedSimplex G 1}, x ∈ a.1 → x ∈ b.1 → a ≠ b →
      (lineComplex G 1).Adj a b := fun {a b} ha hb hab ↦
    lineComplex_adj_iff.mpr ⟨hab, le_antisymm (card_inter_le_of_ne hab)
      (Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨ha, hb⟩⟩)⟩
  have hadj12 := hpair hx₁ hx₂ h12
  have hadj23 := hpair hx₂ hx₃ h23
  have hadj31 := hpair hx₃ hx₁ h31
  let ref0 := defaultRefRep G 0; have href0 := defaultRefRep_toUnoriented G 0
  have hcf : ∀ {a b : UnorientedSimplex G 1} (ha : x ∈ a.1) (hb : x ∈ b.1)
      (hab : (lineComplex G 1).Adj a b),
      lineComplexCommonFace le_rfl hab = vertexSimplex G x := fun ha hb hab ↦
    ((eq_lineComplexCommonFace_iff le_rfl hab).mpr
      ⟨Finset.singleton_subset_iff.mpr ha, Finset.singleton_subset_iff.mpr hb⟩).symm
  rw [orientationSignOfRef_of_adj le_rfl ref0 href0 ref1 href1 hadj12,
    orientationSignOfRef_of_adj le_rfl ref0 href0 ref1 href1 hadj23,
    orientationSignOfRef_of_adj le_rfl ref0 href0 ref1 href1 hadj31,
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₁ hx₂ hadj12)
      e₁ _ (Finset.singleton_subset_iff.mpr hx₁),
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₁ hx₂ hadj12)
      e₂ _ (Finset.singleton_subset_iff.mpr hx₂),
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₂ hx₃ hadj23)
      e₂ _ (Finset.singleton_subset_iff.mpr hx₂),
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₂ hx₃ hadj23)
      e₃ _ (Finset.singleton_subset_iff.mpr hx₃),
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₃ hx₁ hadj31)
      e₃ _ (Finset.singleton_subset_iff.mpr hx₃),
    incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 (hcf hx₃ hx₁ hadj31)
      e₁ _ (Finset.singleton_subset_iff.mpr hx₁)]
  set θ₁ := incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) e₁
    (Finset.singleton_subset_iff.mpr hx₁)
  set θ₂ := incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) e₂
    (Finset.singleton_subset_iff.mpr hx₂)
  set θ₃ := incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) e₃
    (Finset.singleton_subset_iff.mpr hx₃)
  rcases Int.units_eq_one_or θ₁ with h₁ | h₁ <;>
    rcases Int.units_eq_one_or θ₂ with h₂ | h₂ <;>
    rcases Int.units_eq_one_or θ₃ with h₃ | h₃ <;>
    · rw [h₁, h₂, h₃]; decide

/-- Balancedness characterization of bipartiteness: a simple graph `G` is bipartite iff there
exists an edge reference orientation `ref1` for which `η(e, e') = +1` on every adjacent edge pair
in `lineComplex G 1`. -/
theorem isBipartite_iff_exists_ref_orientationSign_one {G : SimpleGraph V} :
    G.IsBipartite ↔
      ∃ (ref1 : UnorientedSimplex G 1 → OrderedClique G 1)
        (href1 : ∀ e, (ref1 e).toUnoriented = e),
        ∀ ⦃e e' : UnorientedSimplex G 1⦄, (lineComplex G 1).Adj e e' →
          orientationSignOfRef le_rfl ref1 href1 e e' = 1 := by
  classical
  constructor
  · rintro ⟨c⟩
    exact ⟨canonRep c, canonRep_toUnoriented c, fun _ _ h ↦ orientationSignOfRef_canonRep_fin2 c h⟩
  · rintro ⟨ref1, href1, hη⟩
    let ref0 := defaultRefRep G 0; have href0 := defaultRefRep_toUnoriented G 0
    have hθ_eq : ∀ {x : V} {e₁ e₂ : UnorientedSimplex G 1} (hx₁ : x ∈ e₁.1) (hx₂ : x ∈ e₂.1),
        incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) e₁
          (Finset.singleton_subset_iff.mpr hx₁) =
        incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) e₂
          (Finset.singleton_subset_iff.mpr hx₂) := fun {x e₁ e₂} hx₁ hx₂ ↦ by
      by_cases heq : e₁ = e₂
      · subst heq; rfl
      · have hadj : (lineComplex G 1).Adj e₁ e₂ :=
          lineComplex_adj_iff.mpr ⟨heq, le_antisymm (card_inter_le_of_ne heq)
            (Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩)⟩
        have h1 := hη hadj
        rw [orientationSignOfRef_of_adj le_rfl ref0 href0 ref1 href1 hadj] at h1
        have hcf : lineComplexCommonFace le_rfl hadj = vertexSimplex G x :=
          ((eq_lineComplexCommonFace_iff le_rfl hadj).mpr
            ⟨Finset.singleton_subset_iff.mpr hx₁, Finset.singleton_subset_iff.mpr hx₂⟩).symm
        rw [incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 hcf
            e₁ _ (Finset.singleton_subset_iff.mpr hx₁),
          incidenceSignOfRef_congr_face le_rfl ref0 href0 ref1 href1 hcf
            e₂ _ (Finset.singleton_subset_iff.mpr hx₂)] at h1
        rcases Int.units_eq_one_or (incidenceSignOfRef le_rfl ref0 href0 ref1 href1
            (vertexSimplex G x) e₁ (Finset.singleton_subset_iff.mpr hx₁)) with ha | ha <;>
          rcases Int.units_eq_one_or (incidenceSignOfRef le_rfl ref0 href0 ref1 href1
            (vertexSimplex G x) e₂ (Finset.singleton_subset_iff.mpr hx₂)) with hb | hb
        · exact ha.trans hb.symm
        · rw [ha, hb] at h1; norm_num at h1
        · rw [ha, hb] at h1; norm_num at h1
        · exact ha.trans hb.symm
    let col : V → Fin 2 := fun x ↦
      if hex : ∃ e : UnorientedSimplex G 1, x ∈ e.1 then
        if incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G x) hex.choose
            (Finset.singleton_subset_iff.mpr hex.choose_spec) = 1 then 1 else 0
      else 0
    refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv ↦ ?_⟩
    have hu : ∃ e : UnorientedSimplex G 1, u ∈ e.1 :=
      ⟨edgeSimplex huv, (mem_edgeSimplex_iff huv).mpr (Or.inl rfl)⟩
    have hv : ∃ e : UnorientedSimplex G 1, v ∈ e.1 :=
      ⟨edgeSimplex huv, (mem_edgeSimplex_iff huv).mpr (Or.inr rfl)⟩
    have hcu : col u = if incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G u)
        (edgeSimplex huv) (vertexSimplex_subset_edgeSimplex_left huv) = 1 then 1 else 0 := by
      simp only [col, hu, ↓reduceDIte]
      rw [hθ_eq hu.choose_spec ((mem_edgeSimplex_iff huv).mpr (Or.inl rfl))]
    have hcv : col v = if incidenceSignOfRef le_rfl ref0 href0 ref1 href1 (vertexSimplex G v)
        (edgeSimplex huv) (vertexSimplex_subset_edgeSimplex_right huv) = 1 then 1 else 0 := by
      simp only [col, hv, ↓reduceDIte]
      rw [hθ_eq hv.choose_spec ((mem_edgeSimplex_iff huv).mpr (Or.inr rfl))]
    rw [hcu, hcv]
    have hmul := incidenceSignOfRef_edge_endpoints_mul ref0 href0 ref1 href1 huv
    rcases Int.units_eq_one_or (incidenceSignOfRef le_rfl ref0 href0 ref1 href1
        (vertexSimplex G u) (edgeSimplex huv) (vertexSimplex_subset_edgeSimplex_left huv)) with
        ha | ha <;>
      rcases Int.units_eq_one_or (incidenceSignOfRef le_rfl ref0 href0 ref1 href1
        (vertexSimplex G v) (edgeSimplex huv) (vertexSimplex_subset_edgeSimplex_right huv)) with
        hb | hb
    · rw [ha, hb] at hmul; norm_num at hmul
    · rw [ha, hb]; decide
    · rw [ha, hb]; decide
    · rw [ha, hb] at hmul; norm_num at hmul

end BipartiteSigns

/-! ### 5. Tetrahedral example (`n = 3`), unweighted comparison, and two triangles (`n = 2`) -/

noncomputable section ExamplesAndComparison

variable {V : Type*} {n : ℕ}

private lemma unit_weightOnUnoriented (G : SimpleGraph V) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n)
    (s : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph k) :
    (WeightedFlagComplex.unit G n hn).weightOnUnoriented s = 1 := by
  obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ s
  rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    WeightedFlagComplex.unit_weightOnClique hn hk]

/-- On a unit-weight flag complex, `topDiagPotential = n + 1`. -/
@[simp] theorem topDiagPotential_unit (G : SimpleGraph V) (hn : 1 ≤ n)
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n) :
    topDiagPotential (WeightedFlagComplex.unit G n hn) σ = n + 1 := by
  rw [topDiagPotential_def]
  have hterm : ∀ τ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
      (WeightedFlagComplex.unit G n hn).weightOnUnoriented σ /
        (WeightedFlagComplex.unit G n hn).weightOnUnoriented τ = 1 := fun τ _ ↦ by
    rw [unit_weightOnUnoriented G hn le_rfl σ,
      unit_weightOnUnoriented G hn (Nat.sub_le n 1) τ, div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_codimOneFaces, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- Unit-weight tetrahedral specialization (`n = 3`): diagonal potential `V_3(σ) = 4`. -/
theorem topDiagPotential_unit_three (G : SimpleGraph V)
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3) :
    topDiagPotential (WeightedFlagComplex.unit G 3 (by omega)) σ = 4 := by
  rw [topDiagPotential_unit G (by omega) σ]; norm_num

/-- Unit-weight tetrahedral skew local formula at degree `n = 3`. -/
theorem hodgeBlockFun_unit_three_ref_eq (G : SimpleGraph V)
    (ref3 : UnorientedSimplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3 →
      OrderedClique (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3)
    (href3 : ∀ σ, (ref3 σ).toUnoriented = σ)
    {u : OrderedClique (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3 → ℂ}
    (hu : IsSkewCochain (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3 u)
    (hsupp : (Function.support u).Finite)
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3) :
    hodgeBlockFun (WeightedFlagComplex.unit G 3 (by omega)) 3 u (ref3 σ) =
      (4 : ℂ) * u (ref3 σ) +
        ∑' σ', (by
          classical exact
            if ((lineComplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3).Adj
                σ σ') then
              ((orientationSignOfRef (by omega) ref3 href3 σ σ' : ℤ) : ℂ) * u (ref3 σ')
            else 0) := by
  classical
  rw [hodgeBlockFun_ref_eq _ ref3 href3 hu hsupp σ, topDiagPotential_unit_three]
  congr 1
  refine tsum_congr fun σ' ↦ ?_
  by_cases hadj : (lineComplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3).Adj
      σ σ'
  · simp only [hadj, ↓reduceDIte, ↓reduceIte]
    rw [unit_weightOnUnoriented G (by omega) le_rfl σ',
      unit_weightOnUnoriented G (by omega) (by omega) (lineComplexCommonFace (by omega) hadj),
      div_one, Complex.ofReal_one, mul_one]
  · rw [dite_eq_right_iff.mpr fun h ↦ (hadj h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]

/-- Canonical color-ordered tetrahedral specialization at degree `n = 3` with unit weights. -/
theorem canonicalHodgeBlock_unit_three_eq {C : Type*} [LinearOrder C] (G : SimpleGraph V)
    (c : (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph.Coloring C)
    {u : UnorientedSimplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3 → ℂ}
    (hsupp : (Function.support u).Finite)
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3) :
    canonicalHodgeBlock (WeightedFlagComplex.unit G 3 (by omega)) c 3 u σ =
      (4 : ℂ) * u σ +
        ∑' σ', (by
          classical exact
            if hadj : (lineComplex
                (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3).Adj σ σ' then
              ((-1 : ℂ) ^
                ((unsharedColorRank c hadj : ℕ) + (unsharedColorRank c hadj.symm : ℕ))) * u σ'
            else 0) := by
  classical
  rw [canonicalHodgeBlock_top_eq _ c hsupp σ, topDiagPotential_unit_three]
  congr 1
  refine tsum_congr fun σ' ↦ ?_
  by_cases hadj : (lineComplex (WeightedFlagComplex.unit G 3 (by omega)).graph.toSimpleGraph 3).Adj
      σ σ'
  · simp only [hadj, ↓reduceDIte]
    rw [unit_weightOnUnoriented G (by omega) le_rfl σ',
      unit_weightOnUnoriented G (by omega) (by omega) (lineComplexCommonFace (by omega) hadj),
      div_one, Complex.ofReal_one, mul_one]
  · rw [dite_eq_right_iff.mpr fun h ↦ (hadj h).elim,
      dite_eq_right_iff.mpr fun h ↦ (hadj h).elim]

/-- Concrete 8-vertex tetrahedral complex (`Fin 8`) in which the interior tetrahedron `{0, 1, 2, 3}`
has four distinct neighbors across its four triangular faces (`{4+i} ∪ ({0,1,2,3} \ {i})`). -/
def tetraStarGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v) ∨
    (u.1 < 4 ∧ 4 ≤ v.1 ∧ u.1 + 4 ≠ v.1) ∨
    (4 ≤ u.1 ∧ v.1 < 4 ∧ v.1 + 4 ≠ u.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨_, _, h⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Interior tetrahedron `{0, 1, 2, 3}` inside `tetraStarGraph`. -/
def tetraStarInterior : UnorientedSimplex tetraStarGraph 3 :=
  ⟨{0, 1, 2, 3}, by decide, fun u hu v hv hne ↦ by
    have hu' : u.1 < 4 := by fin_cases u <;> simp_all
    have hv' : v.1 < 4 := by fin_cases v <;> simp_all
    exact Or.inl ⟨hu', hv', hne⟩⟩

theorem tetraStarInterior_lineDegree_eq_four :
    ((lineComplex tetraStarGraph 3).neighborSet tetraStarInterior).ncard = 4 := by
  have hi_all : ∀ j : Fin 4, (⟨j.1, by omega⟩ : Fin 8) ∈ tetraStarInterior.1 := fun j ↦ by
    fin_cases j <;> decide
  let nbr : Fin 4 → UnorientedSimplex tetraStarGraph 3 := fun i ↦
    ⟨Insert.insert ⟨i.1 + 4, by omega⟩ (tetraStarInterior.1.erase ⟨i.1, by omega⟩), by
      have hi : (⟨i.1, by omega⟩ : Fin 8) ∈ tetraStarInterior.1 := hi_all i
      have hnot : (⟨i.1 + 4, by omega⟩ : Fin 8) ∉ tetraStarInterior.1.erase ⟨i.1, by omega⟩ := by
        fin_cases i <;> decide
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hi, tetraStarInterior.2.1],
      fun u hu v hv hne ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hu hv
        rcases hu with rfl | ⟨hu_ne, hu_in⟩ <;> rcases hv with rfl | ⟨hv_ne, hv_in⟩
        · exact (hne rfl).elim
        · have hv4 : v.1 < 4 := by fin_cases v <;> simp_all [tetraStarInterior]
          exact Or.inr (Or.inr ⟨by simp, hv4,
            fun h ↦ hv_ne (Fin.ext (by dsimp only at h ⊢; omega))⟩)
        · have hu4 : u.1 < 4 := by fin_cases u <;> simp_all [tetraStarInterior]
          exact Or.inr (Or.inl ⟨hu4, by simp,
            fun h ↦ hu_ne (Fin.ext (by dsimp only at h ⊢; omega))⟩)
        · have hu4 : u.1 < 4 := by fin_cases u <;> simp_all [tetraStarInterior]
          have hv4 : v.1 < 4 := by fin_cases v <;> simp_all [tetraStarInterior]
          exact Or.inl ⟨hu4, hv4, hne⟩⟩
  have hset : (lineComplex tetraStarGraph 3).neighborSet tetraStarInterior = Set.range nbr := by
    ext σ; simp only [SimpleGraph.mem_neighborSet, lineComplex_adj_iff, Set.mem_range]
    constructor
    · rintro ⟨hne, hcard⟩
      obtain ⟨w, hwσ, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [hcard, σ.2.1]; omega : (tetraStarInterior.1 ∩ σ.1).card < σ.1.card)
      have hw4 : 4 ≤ w.1 := by
        by_contra hlt; apply hw_not
        exact Finset.mem_inter.mpr ⟨by fin_cases w <;> simp_all [tetraStarInterior], hwσ⟩
      let i : Fin 4 := ⟨w.1 - 4, by omega⟩
      have hwi : w = ⟨i.1 + 4, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hmiss : (⟨i.1, by omega⟩ : Fin 8) ∉ σ.1 := fun hmem ↦ by
        have hadj := σ.2.2 hmem hwσ (Fin.ne_of_val_ne (by dsimp [i]; omega))
        rcases hadj with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ <;> dsimp [i] at * <;> omega
      have hsub : tetraStarInterior.1 ∩ σ.1 ⊆ tetraStarInterior.1.erase ⟨i.1, by omega⟩ :=
        fun u hu ↦ Finset.mem_erase.mpr
          ⟨fun heq ↦ hmiss (heq ▸ (Finset.mem_inter.mp hu).2), (Finset.mem_inter.mp hu).1⟩
      have heq_inter : tetraStarInterior.1 ∩ σ.1 = tetraStarInterior.1.erase ⟨i.1, by omega⟩ :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (hi_all i), tetraStarInterior.2.1, hcard])
      refine ⟨i, Subtype.ext (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
        (by rw [(nbr i).2.1, σ.2.1]))⟩
      simp only [nbr, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact hwi ▸ hwσ
      · exact (Finset.mem_inter.mp (heq_inter.symm ▸ hu')).2
    · rintro ⟨i, rfl⟩
      have hi : (⟨i.1, by omega⟩ : Fin 8) ∈ tetraStarInterior.1 := by fin_cases i <;> decide
      have hnot : (⟨i.1 + 4, by omega⟩ : Fin 8) ∉ tetraStarInterior.1 := by fin_cases i <;> decide
      refine ⟨fun h ↦ hnot (by rw [h]; simp [nbr]), ?_⟩
      have hint : tetraStarInterior.1 ∩ (nbr i).1 = tetraStarInterior.1.erase ⟨i.1, by omega⟩ := by
        ext u; simp only [nbr, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hu, rfl | ⟨hne', _⟩⟩
          · exact (hnot hu).elim
          · exact ⟨hne', hu⟩
        · rintro ⟨hne', hu⟩; exact ⟨hu, Or.inr ⟨hne', hu⟩⟩
      rw [hint, Finset.card_erase_of_mem hi, tetraStarInterior.2.1]
  rw [hset, Set.ncard_range_of_injective (fun i j hij ↦ by
    have hmem : (⟨i.1 + 4, by omega⟩ : Fin 8) ∈ (nbr j).1 := by rw [← hij]; simp [nbr]
    simp only [nbr, Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with h | ⟨_, h⟩
    · exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    · have : (⟨i.1 + 4, by omega⟩ : Fin 8) ∉ tetraStarInterior.1 := by fin_cases i <;> decide
      exact (this h).elim), Nat.card_fin]

/-- Face degree `d_{n-1}(τ) = m_{n-1}(τ)⁻¹ ∑_{z ∈ F_τ} m_n(τ, z)` on an unoriented `(n-1)`-face. -/
def unorientedFaceDegree (S : WeightedFlagComplex V n)
    (τ : UnorientedSimplex S.graph.toSimpleGraph (n - 1)) : ℝ :=
  S.faceDegree (defaultRefRep S.graph.toSimpleGraph (n - 1) τ)

/-- Top-degree down constant `D_n^↓ = (n + 1) sup_τ d_{n-1}(τ)`. -/
def topDownDegree (S : WeightedFlagComplex V n) : ℝ :=
  (n + 1 : ℝ) * sSup (Set.range (unorientedFaceDegree S))

private lemma unit_unorientedFaceDegree_eq (G : SimpleGraph V) (hn : 1 ≤ n)
    (τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1))
    (hfin : (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
      (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite) :
    unorientedFaceDegree (WeightedFlagComplex.unit G n hn) τ = (hfin.toFinset.card : ℝ) := by
  let S := WeightedFlagComplex.unit G n hn
  rw [unorientedFaceDegree, S.faceDegree_def,
    WeightedFlagComplex.unit_weightOnClique hn (Nat.sub_le n 1), inv_one, one_mul]
  have hterm : ∀ z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph
        (defaultRefRep S.graph.toSimpleGraph (n - 1) τ) },
      (WeightedFlagComplex.unit G n hn).weightOnClique
        ((defaultRefRep S.graph.toSimpleGraph (n - 1) τ).insertAt 0 z.1 z.2) =
        1 := fun z ↦
    WeightedFlagComplex.unit_weightOnClique (G := G) hn (by omega) _
  rw [tsum_congr hterm]
  let _ : Fintype { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph
      (defaultRefRep S.graph.toSimpleGraph (n - 1) τ) } :=
    Fintype.ofFinset hfin.toFinset fun z ↦ hfin.mem_toFinset
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_ofFinset, nsmul_eq_mul,
    mul_one]

/-- Unweighted comparison identity: on a unit-weight flag complex with finite face coface counts,
`D(σ) + V_n(σ) = ∑_{τ ≺ σ} d_{n-1}(τ)`. -/
theorem schurDegree_add_topDiagPotential_unit (G : SimpleGraph V) (hn : 1 ≤ n)
    (hfin_f : ∀ τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1),
      (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
        (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite)
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n) :
    schurDegree (topWeightedKernel (WeightedFlagComplex.unit G n hn)) σ +
        topDiagPotential (WeightedFlagComplex.unit G n hn) σ =
      ∑ τ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
        unorientedFaceDegree (WeightedFlagComplex.unit G n hn) τ := by
  classical
  let S := WeightedFlagComplex.unit G n hn
  let G' := S.graph.toSimpleGraph
  have hw : ∀ {k : ℕ} (hk : k ≤ n) (s : UnorientedSimplex G' k), S.weightOnUnoriented s = 1 :=
    fun {k} hk s ↦ by
      obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective G' k s
      rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
        WeightedFlagComplex.unit_weightOnClique hn hk]
  rcases n with _ | m
  · cases Nat.not_succ_le_zero 0 hn
  · have hfd : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (m + 1 - 1),
        unorientedFaceDegree S τ = ((hfin_f τ).toFinset.card : ℝ) := fun τ ↦
      unit_unorientedFaceDegree_eq G hn τ (hfin_f τ)
    have hnbr_fin : ((lineComplex G' (m + 1)).neighborSet σ).Finite := by
      let U : Finset (UnorientedSimplex G' (m + 1)) :=
        (codimOneFaces S.hn σ).biUnion fun τ ↦
          ((hfin_f τ).toFinset.attach.image fun z ↦
            ((defaultRefRep G' m τ).insertAt 0 z.1 ((hfin_f τ).mem_toFinset.mp z.2)).toUnoriented)
      refine U.finite_toSet.subset fun σ' hσ' ↦ ?_
      have hadj : (lineComplex G' (m + 1)).Adj σ σ' := hσ'
      let τ := lineComplexCommonFace S.hn hadj
      have hτ_mem : τ ∈ codimOneFaces S.hn σ :=
        mem_codimOneFaces_iff.mpr (lineComplexCommonFace_subset_left S.hn hadj)
      let y := defaultRefRep G' m τ
      have hy_sub : y.toUnoriented.1 ⊆ σ'.1 := by
        rw [defaultRefRep_toUnoriented]; exact lineComplexCommonFace_subset_right S.hn hadj
      let z := (cofaceEquivOfClique y).symm ⟨σ', hy_sub⟩
      have hz_eq : (y.insertAt 0 z.1 z.2).toUnoriented = σ' := by
        rw [← cofaceEquivOfClique_apply_coe]
        exact congr_arg Subtype.val ((cofaceEquivOfClique y).apply_symm_apply ⟨σ', hy_sub⟩)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨τ, hτ_mem,
        Finset.mem_image.mpr ⟨⟨z.1, (hfin_f τ).mem_toFinset.mpr z.2⟩,
          Finset.mem_attach _ _, hz_eq⟩⟩)
    rw [schurDegree_def, tsum_eq_sum (s := hnbr_fin.toFinset) fun σ' hσ' ↦ by
      rw [abs_topWeightedKernel,
        topWeightedKernel_of_not_adj S (fun hadj ↦ hσ' (hnbr_fin.mem_toFinset.mpr hadj))]]
    have hker : ∀ σ' ∈ hnbr_fin.toFinset, |topWeightedKernel S σ σ'| = 1 := fun σ' hσ' ↦ by
      have hadj := hnbr_fin.mem_toFinset.mp hσ'
      rw [abs_topWeightedKernel, topWeightedKernel_of_adj S hadj, hw le_rfl σ, hw le_rfl σ',
        hw (Nat.sub_le (m + 1) 1) _, mul_one, Real.sqrt_one, div_one]
    rw [Finset.sum_congr rfl hker, Finset.sum_const, nsmul_eq_mul, mul_one,
      topDiagPotential_unit G hn σ, Finset.sum_congr rfl fun τ _ ↦ hfd τ]
    have hcard_eq : hnbr_fin.toFinset.card + (m + 1 + 1) =
        ∑ τ ∈ codimOneFaces S.hn σ, (hfin_f τ).toFinset.card := by
      have hpart : ∀ τ ∈ codimOneFaces S.hn σ,
          (hfin_f τ).toFinset.card =
            (hnbr_fin.toFinset.filter fun σ' ↦ τ.1 ⊆ σ'.1).card + 1 := fun τ hτ ↦ by
        let y := defaultRefRep G' m τ
        let T := (hnbr_fin.toFinset.filter fun σ' ↦ τ.1 ⊆ σ'.1)
        have hnot_mem : σ ∉ T := fun h ↦
          (lineComplex G' (m + 1)).loopless.irrefl σ
            (hnbr_fin.mem_toFinset.mp (Finset.mem_filter.mp h).1)
        rw [← Finset.card_insert_of_notMem hnot_mem]
        refine Finset.card_bij
          (fun z hz ↦ (y.insertAt 0 z ((hfin_f τ).mem_toFinset.mp hz)).toUnoriented)
          (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun σ' hσ' ↦ ?_)
        · let σ' := (y.insertAt 0 z ((hfin_f τ).mem_toFinset.mp hz)).toUnoriented
          have h2 := (cofaceEquivOfClique y ⟨z, (hfin_f τ).mem_toFinset.mp hz⟩).2
          rw [cofaceEquivOfClique_apply_coe] at h2
          have hsub₂ : τ.1 ⊆ σ'.1 := fun v hv ↦ h2 (by rw [defaultRefRep_toUnoriented]; exact hv)
          by_cases hEq : σ' = σ
          · exact Finset.mem_insert.mpr (Or.inl hEq)
          · refine Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hnbr_fin.mem_toFinset.mpr ?_, hsub₂⟩)
            have hsub₁ : τ.1 ⊆ σ.1 := mem_codimOneFaces_iff.mp hτ
            have hcard_le : m + 1 ≤ (σ.1 ∩ σ'.1).card := by
              have hc := Finset.card_le_card (Finset.subset_inter hsub₁ hsub₂)
              rw [τ.2.1] at hc
              exact hc
            exact lineComplex_adj_iff.mpr ⟨Ne.symm hEq,
              le_antisymm (card_inter_le_of_ne (Ne.symm hEq)) hcard_le⟩
        · have heq' : (cofaceEquivOfClique y ⟨z₁, (hfin_f τ).mem_toFinset.mp hz₁⟩) =
              (cofaceEquivOfClique y ⟨z₂, (hfin_f τ).mem_toFinset.mp hz₂⟩) :=
            Subtype.ext (by
              rw [cofaceEquivOfClique_apply_coe, cofaceEquivOfClique_apply_coe]
              exact heq)
          exact congr_arg Subtype.val ((cofaceEquivOfClique y).injective heq')
        · have hsub : y.toUnoriented.1 ⊆ σ'.1 := by
            rw [defaultRefRep_toUnoriented]
            rcases Finset.mem_insert.mp hσ' with rfl | hmem
            · exact mem_codimOneFaces_iff.mp hτ
            · exact (Finset.mem_filter.mp hmem).2
          let z := (cofaceEquivOfClique y).symm ⟨σ', hsub⟩
          refine ⟨z.1, (hfin_f τ).mem_toFinset.mpr z.2, ?_⟩
          rw [← cofaceEquivOfClique_apply_coe]
          exact congr_arg Subtype.val ((cofaceEquivOfClique y).apply_symm_apply ⟨σ', hsub⟩)
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_const,
        card_codimOneFaces, smul_eq_mul, mul_one]; congr 1
      rw [← Finset.card_biUnion]
      · congr 1; ext σ'; simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun hσ' ↦ ?_, fun ⟨_, _, hσ', _⟩ ↦ hσ'⟩
        have hadj := hnbr_fin.mem_toFinset.mp hσ'
        exact ⟨lineComplexCommonFace S.hn hadj,
          mem_codimOneFaces_iff.mpr (lineComplexCommonFace_subset_left S.hn hadj), hσ',
          lineComplexCommonFace_subset_right S.hn hadj⟩
      · intro τ₁ hτ₁ τ₂ hτ₂ hne
        refine Finset.disjoint_left.mpr fun σ' h₁ h₂ ↦ hne ?_
        have hadj := hnbr_fin.mem_toFinset.mp (Finset.mem_filter.mp h₁).1
        have heq₁ := (eq_lineComplexCommonFace_iff S.hn hadj).mpr
          ⟨mem_codimOneFaces_iff.mp hτ₁, (Finset.mem_filter.mp h₁).2⟩
        have heq₂ := (eq_lineComplexCommonFace_iff S.hn hadj).mpr
          ⟨mem_codimOneFaces_iff.mp hτ₂, (Finset.mem_filter.mp h₂).2⟩
        exact heq₁.trans heq₂.symm
    exact_mod_cast hcard_eq

theorem schurDegree_add_topDiagPotential_unit_le_topDownDegree (G : SimpleGraph V) (hn : 1 ≤ n)
    (hfin_f : ∀ τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1),
      (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
        (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite)
    (hbdd : BddAbove (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn))))
    (σ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n) :
    schurDegree (topWeightedKernel (WeightedFlagComplex.unit G n hn)) σ +
        topDiagPotential (WeightedFlagComplex.unit G n hn) σ ≤
      topDownDegree (WeightedFlagComplex.unit G n hn) := by
  rw [schurDegree_add_topDiagPotential_unit G hn hfin_f σ, topDownDegree]
  calc ∑ τ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
        unorientedFaceDegree (WeightedFlagComplex.unit G n hn) τ
      ≤ ∑ _ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
        sSup (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn))) :=
        Finset.sum_le_sum fun τ _ ↦ le_csSup hbdd ⟨τ, rfl⟩
    _ = (n + 1 : ℝ) *
          sSup (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn))) := by
        rw [Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]; push_cast; rfl

/-- Supremum unweighted comparison: `‖D‖_∞ + ‖V_n‖_∞ = sup_σ ∑_{τ ≺ σ} #F_τ` when `n`-simplices
exist and face degrees are bounded above. -/
theorem lineComplexBound_unit_eq_sSup (G : SimpleGraph V) (hn : 1 ≤ n)
    [hne : Nonempty (UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n)]
    (hfin_f : ∀ τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1),
      (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
        (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite)
    (hbdd : BddAbove (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn)))) :
    schurDegreeSup (topWeightedKernel (WeightedFlagComplex.unit G n hn)) +
        sSup (Set.range fun σ ↦ |topDiagPotential (WeightedFlagComplex.unit G n hn) σ|) =
      sSup (Set.range fun σ ↦
        ∑ τ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
          unorientedFaceDegree (WeightedFlagComplex.unit G n hn) τ) := by
  let S := WeightedFlagComplex.unit G n hn
  have hV : ∀ σ, |topDiagPotential S σ| = (n + 1 : ℝ) := fun σ ↦ by
    rw [abs_topDiagPotential, topDiagPotential_unit G hn σ]
  have hVsup : sSup (Set.range fun σ ↦ |topDiagPotential S σ|) = (n + 1 : ℝ) := by
    have hrng : (Set.range fun σ ↦ |topDiagPotential S σ|) = {(n + 1 : ℝ)} := by
      ext r; simp only [Set.mem_range, hV, exists_const, Set.mem_singleton_iff, eq_comm]
    rw [hrng, csSup_singleton]
  have hS_bdd : BddAbove (Set.range fun σ ↦
      ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) := by
    refine ⟨topDownDegree S, ?_⟩
    rintro _ ⟨σ, rfl⟩
    dsimp only
    rw [← schurDegree_add_topDiagPotential_unit G hn hfin_f σ]
    exact schurDegree_add_topDiagPotential_unit_le_topDownDegree G hn hfin_f hbdd σ
  have hD_bdd : BddAbove (Set.range (schurDegree (topWeightedKernel S))) := by
    refine ⟨topDownDegree S - (n + 1 : ℝ), ?_⟩
    rintro _ ⟨σ, rfl⟩
    have hle := schurDegree_add_topDiagPotential_unit_le_topDownDegree G hn hfin_f hbdd σ
    rw [topDiagPotential_unit G hn σ] at hle
    linarith
  rw [hVsup, schurDegreeSup_def]
  refine le_antisymm ?_ ?_
  · have hsup : sSup (Set.range (schurDegree (topWeightedKernel S))) ≤
        sSup (Set.range fun σ ↦ ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) -
          (n + 1 : ℝ) := by
      obtain ⟨σ₀⟩ := hne
      refine csSup_le ⟨_, ⟨σ₀, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ ?_
      rw [← hσ]
      have h1 := schurDegree_add_topDiagPotential_unit G hn hfin_f σ
      rw [topDiagPotential_unit G hn σ] at h1
      have h2 : ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ ≤
          sSup (Set.range fun σ ↦ ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) :=
        le_csSup hS_bdd ⟨σ, rfl⟩
      linarith
    linarith
  · obtain ⟨σ₀⟩ := hne
    refine csSup_le ⟨_, ⟨σ₀, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ ?_
    rw [← hσ]; dsimp only
    rw [← schurDegree_add_topDiagPotential_unit G hn hfin_f σ, topDiagPotential_unit G hn σ]
    exact add_le_add (le_csSup hD_bdd ⟨σ, rfl⟩) le_rfl

/-- Global unweighted comparison `‖D‖_∞ + ‖V_n‖_∞ ≤ D_n^↓`. -/
theorem lineComplexBound_unit_le_topDownDegree (G : SimpleGraph V) (hn : 1 ≤ n)
    [hne : Nonempty (UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n)]
    (hfin_f : ∀ τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1),
      (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
        (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite)
    (hbdd : BddAbove (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn)))) :
    schurDegreeSup (topWeightedKernel (WeightedFlagComplex.unit G n hn)) +
        sSup (Set.range fun σ ↦ |topDiagPotential (WeightedFlagComplex.unit G n hn) σ|) ≤
      topDownDegree (WeightedFlagComplex.unit G n hn) := by
  rw [lineComplexBound_unit_eq_sSup G hn hfin_f hbdd]
  obtain ⟨σ₀⟩ := hne
  refine csSup_le ⟨_, ⟨σ₀, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ ?_
  rw [← hσ]; dsimp only
  rw [← schurDegree_add_topDiagPotential_unit G hn hfin_f σ]
  exact schurDegree_add_topDiagPotential_unit_le_topDownDegree G hn hfin_f hbdd σ

/-- Exact equality characterization for the unweighted comparison: `‖D‖_∞ + ‖V_n‖_∞ = D_n^↓` iff
some `n`-simplex has every codimension-one face achieving the maximal face degree. -/
theorem lineComplexBound_unit_eq_topDownDegree_iff (G : SimpleGraph V) (hn : 1 ≤ n)
    [hne : Nonempty (UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph n)]
    (hfin_f : ∀ τ : UnorientedSimplex (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1),
      (commonNeighbors (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph
        (defaultRefRep (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph (n - 1) τ)).Finite)
    (hbdd : BddAbove (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn)))) :
    schurDegreeSup (topWeightedKernel (WeightedFlagComplex.unit G n hn)) +
        sSup (Set.range fun σ ↦ |topDiagPotential (WeightedFlagComplex.unit G n hn) σ|) =
      topDownDegree (WeightedFlagComplex.unit G n hn) ↔
      ∃ σ, ∀ τ ∈ codimOneFaces (WeightedFlagComplex.unit G n hn).hn σ,
        unorientedFaceDegree (WeightedFlagComplex.unit G n hn) τ =
          sSup (Set.range (unorientedFaceDegree (WeightedFlagComplex.unit G n hn))) := by
  classical
  let S := WeightedFlagComplex.unit G n hn
  let M := sSup (Set.range (unorientedFaceDegree S))
  have hnat : ∀ τ, ∃ k : ℕ, unorientedFaceDegree S τ = k := fun τ ↦
    ⟨(hfin_f τ).toFinset.card, unit_unorientedFaceDegree_eq G hn τ (hfin_f τ)⟩
  obtain ⟨σ₀⟩ := id hne
  have hτ_ne : (Set.range (unorientedFaceDegree S)).Nonempty := by
    obtain ⟨τ₀, _⟩ := Finset.card_pos.mp
      (by rw [card_codimOneFaces]; omega : 0 < (codimOneFaces S.hn σ₀).card)
    exact ⟨unorientedFaceDegree S τ₀, τ₀, rfl⟩
  have hM_mem : M ∈ Set.range (unorientedFaceDegree S) := by
    obtain ⟨k₀, hk₀⟩ := hbdd
    have hfin_rng : (Set.range (unorientedFaceDegree S)).Finite := by
      let N : ℕ := Nat.ceil k₀
      refine ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℝ))).finite_toSet.subset ?_
      rintro r ⟨τ, rfl⟩
      obtain ⟨k, hk⟩ := hnat τ
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr ?_, hk.symm⟩
      have hle : (k : ℝ) ≤ k₀ := hk ▸ hk₀ ⟨τ, rfl⟩
      exact Nat.lt_succ_of_le (by
        have hceil : (k : ℝ) ≤ Nat.ceil k₀ := hle.trans (Nat.le_ceil k₀)
        exact_mod_cast hceil)
    exact hτ_ne.csSup_mem hfin_rng
  rw [@lineComplexBound_unit_eq_sSup _ _ G hn hne hfin_f hbdd, topDownDegree]
  constructor
  · intro heq
    have hlt : sSup (Set.range fun σ ↦ ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) -
        (1 / 2 : ℝ) <
        sSup (Set.range fun σ ↦ ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) := by
      linarith
    have hs_ne :
        (Set.range fun σ ↦ ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ).Nonempty :=
      ⟨_, ⟨σ₀, rfl⟩⟩
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := exists_lt_of_lt_csSup hs_ne hlt
    rw [heq] at hσ
    refine ⟨σ, fun τ hτ ↦ ?_⟩
    have hle_M : unorientedFaceDegree S τ ≤ M := le_csSup hbdd ⟨τ, rfl⟩
    have hsum_split : ∑ τ' ∈ codimOneFaces S.hn σ, (M - unorientedFaceDegree S τ') < 1 / 2 := by
      have hsum_eq : ∑ τ' ∈ codimOneFaces S.hn σ, (M - unorientedFaceDegree S τ') =
          (n + 1 : ℝ) * M - ∑ τ' ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ' := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]
        push_cast; rfl
      linarith
    have hterm_lt : M - unorientedFaceDegree S τ < 1 / 2 :=
      (Finset.single_le_sum (fun τ' _ ↦ sub_nonneg.mpr (le_csSup hbdd ⟨τ', rfl⟩)) hτ).trans_lt
        hsum_split
    obtain ⟨k₁, hk₁⟩ := hnat τ
    obtain ⟨τM, hτM⟩ := hM_mem
    obtain ⟨k₂, hk₂⟩ := hnat τM
    have hM_k₂ : M = (k₂ : ℝ) := hτM.symm.trans hk₂
    have hk_eq : k₁ = k₂ := by
      have h1 : (k₁ : ℝ) ≤ k₂ := by linarith
      have h2 : (k₂ : ℝ) - k₁ < 1 / 2 := by linarith
      have h1' : k₁ ≤ k₂ := by exact_mod_cast h1
      by_contra hne_k
      have hle_diff : (1 : ℝ) ≤ (k₂ : ℝ) - k₁ := by
        have hlt_k : k₁ + 1 ≤ k₂ := Nat.lt_of_le_of_ne h1' hne_k
        have hsub : (1 : ℝ) ≤ ((k₂ - k₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₂ - k₁)
        rw [Nat.cast_sub h1'] at hsub
        exact hsub
      linarith
    rw [hk₁]; change (k₁ : ℝ) = M; rw [hM_k₂, hk_eq]
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨σ₀, rfl⟩⟩ fun _ ⟨σ', hσ'⟩ ↦ ?_
      rw [← hσ']
      calc ∑ τ ∈ codimOneFaces S.hn σ', unorientedFaceDegree S τ
          ≤ ∑ _ ∈ codimOneFaces S.hn σ', M :=
            Finset.sum_le_sum fun τ _ ↦ le_csSup hbdd ⟨τ, rfl⟩
        _ = (n + 1 : ℝ) * M := by
            rw [Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]; push_cast; rfl
    · have hS_bdd : BddAbove (Set.range fun σ ↦
          ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ) := by
        refine ⟨(n + 1 : ℝ) * M, ?_⟩
        rintro _ ⟨σ', rfl⟩
        calc ∑ τ ∈ codimOneFaces S.hn σ', unorientedFaceDegree S τ
            ≤ ∑ _ ∈ codimOneFaces S.hn σ', M :=
              Finset.sum_le_sum fun τ _ ↦ le_csSup hbdd ⟨τ, rfl⟩
          _ = (n + 1 : ℝ) * M := by
              rw [Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]; push_cast; rfl
      have heq_σ : ∑ τ ∈ codimOneFaces S.hn σ, unorientedFaceDegree S τ = (n + 1 : ℝ) * M := by
        rw [Finset.sum_congr rfl fun τ hτ ↦ hσ τ hτ, Finset.sum_const, card_codimOneFaces,
          nsmul_eq_mul]; push_cast; rfl
      exact heq_σ ▸ le_csSup hS_bdd ⟨σ, rfl⟩

/-- Underlying 4-vertex graph of the two-glued-triangles complex: two triangles `{0, 1, 2}` and
`{0, 1, 3}` glued along edge `{0, 1}` (equivalently `K_4` minus edge `{2, 3}`). -/
def twoTrianglesGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦
    ⟨h1.symm, fun h ↦ h2 (h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Weighted 2-complex of two glued triangles with `m₀ = m₁ = 1`, `m₂({0, 1, 2}) = M`, and
`m₂({0, 1, 3}) = ε`. -/
def twoTrianglesComplex (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    WeightedFlagComplex (Fin 4) 2 where
  graph := WeightedGraph.unit twoTrianglesGraph
  hn := by omega
  weight k x := by
    classical exact
      if k ≤ 2 ∧ ∀ i j, i ≠ j → twoTrianglesGraph.Adj (x i) (x j) then
        if k = 2 then if ∃ i, x i = 2 then M else ε else 1
      else 0
  weight_zero x := by
    classical
    rw [WeightedGraph.unit_m₀]
    have h0 : 0 ≤ 2 ∧ ∀ i j : Fin 1, i ≠ j → twoTrianglesGraph.Adj (x i) (x j) :=
      ⟨by omega, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
    simp
  weight_one x := by
    classical
    by_cases hadj : twoTrianglesGraph.Adj (x 0) (x 1)
    · have h1 : 1 ≤ 2 ∧ ∀ i j : Fin 2, i ≠ j → twoTrianglesGraph.Adj (x i) (x j) :=
        ⟨by omega, fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hij rfl).elim⟩
      rw [WeightedGraph.unit_m₁_of_adj hadj]
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      simp
    · have h1 : ¬ (1 ≤ 2 ∧ ∀ i j : Fin 2, i ≠ j → twoTrianglesGraph.Adj (x i) (x j)) :=
        fun h ↦ hadj (h.2 0 1 (by decide))
      rw [WeightedGraph.unit_m₁_of_not_adj hadj]
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
  weight_nonneg k x := by classical split_ifs <;> positivity
  weight_symm k x π := by
    classical
    have hiff : (k ≤ 2 ∧ ∀ i j, i ≠ j → twoTrianglesGraph.Adj (x (π i)) (x (π j))) ↔
        (k ≤ 2 ∧ ∀ i j, i ≠ j → twoTrianglesGraph.Adj (x i) (x j)) :=
      ⟨fun ⟨hk, h⟩ ↦
        ⟨hk, fun i j hij ↦ by simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)⟩,
       fun ⟨hk, h⟩ ↦ ⟨hk, fun i j hij ↦ h (π i) (π j) (π.injective.ne hij)⟩⟩
    have hex : (∃ i, x (π i) = 2) ↔ ∃ i, x i = 2 :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩
    simp only [Function.comp_apply, hiff, hex]
  weight_pos_iff {k} hk x := by
    classical
    rw [WeightedGraph.unit_toSimpleGraph]
    split_ifs with h
    · exact ⟨fun _ ↦ h.2, fun _ ↦ hM⟩
    · exact ⟨fun _ ↦ h.2, fun _ ↦ hε⟩
    · exact ⟨fun _ ↦ h.2, fun _ ↦ zero_lt_one⟩
    · exact ⟨fun hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim, fun hadj ↦ (h ⟨hk, hadj⟩).elim⟩

private lemma twoTrianglesComplex_toSimpleGraph {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε} :
    (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph = twoTrianglesGraph :=
  WeightedGraph.unit_toSimpleGraph twoTrianglesGraph

/-- Triangle `σ₁ = {0, 1, 2}` in `twoTrianglesComplex`. -/
def twoTrianglesSigma1 {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε} :
    UnorientedSimplex (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 2 :=
  ⟨{0, 1, 2}, by decide, fun u hu v hv hne ↦ by
    rw [twoTrianglesComplex_toSimpleGraph]
    fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesGraph]⟩

/-- Triangle `σ₂ = {0, 1, 3}` in `twoTrianglesComplex`. -/
def twoTrianglesSigma2 {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε} :
    UnorientedSimplex (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 2 :=
  ⟨{0, 1, 3}, by decide, fun u hu v hv hne ↦ by
    rw [twoTrianglesComplex_toSimpleGraph]
    fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesGraph]⟩

private lemma twoTriangles_simplex_eq {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε}
    (σ : UnorientedSimplex (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 2) :
    σ = twoTrianglesSigma1 ∨ σ = twoTrianglesSigma2 := by
  by_cases h2 : (2 : Fin 4) ∈ σ.1
  · left; apply Subtype.ext
    have h3 : (3 : Fin 4) ∉ σ.1 := fun h3 ↦ by
      have hadj := σ.2.2 h2 h3 (by decide)
      rw [twoTrianglesComplex_toSimpleGraph] at hadj
      exact hadj.2 (Or.inl ⟨rfl, rfl⟩)
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · fin_cases u <;> simp_all [twoTrianglesSigma1]
    · rw [σ.2.1]; exact (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 2 + 1)
  · right; apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · fin_cases u <;> simp_all [twoTrianglesSigma2]
    · rw [σ.2.1]; exact (by decide : ({0, 1, 3} : Finset (Fin 4)).card ≤ 2 + 1)

private lemma twoTriangles_weightOnClique_eq {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε}
    {k : ℕ} (hk : k ≤ 2) (x : OrderedClique (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph k) :
    (twoTrianglesComplex M ε hM hε).weightOnClique x =
      if k = 2 then if ∃ i, x.1 i = 2 then M else ε else 1 := by
  classical
  have hc : k ≤ 2 ∧ ∀ i j, i ≠ j → twoTrianglesGraph.Adj (x.1 i) (x.1 j) :=
    ⟨hk, fun i j hij ↦ (congr_arg (fun G' : SimpleGraph (Fin 4) ↦ G'.Adj (x.1 i) (x.1 j))
      twoTrianglesComplex_toSimpleGraph).mp (x.2 i j hij)⟩
  rw [WeightedFlagComplex.weightOnClique_def]
  dsimp only [twoTrianglesComplex]
  exact ite_eq_left_iff.mpr fun h ↦ (h hc).elim

private lemma twoTriangles_weight_sigma1 {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε} :
    (twoTrianglesComplex M ε hM hε).weightOnUnoriented
      (twoTrianglesSigma1 (hM := hM) (hε := hε)) = M := by
  classical
  let x : OrderedClique (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 2 :=
    ⟨![0, 1, 2], fun i j hij ↦ by
      rw [twoTrianglesComplex_toSimpleGraph]
      fin_cases i <;> fin_cases j <;> simp_all [twoTrianglesGraph]⟩
  have hx : x.toUnoriented = twoTrianglesSigma1 := Subtype.ext (by
    ext u; rw [OrderedClique.mem_toUnoriented_iff]
    constructor
    · rintro ⟨i, rfl⟩
      change ((![0, 1, 2] : Fin 3 → Fin 4) i) ∈ ({0, 1, 2} : Finset (Fin 4))
      fin_cases i <;> decide
    · intro hu; fin_cases u <;>
        simp only [twoTrianglesSigma1, Finset.mem_insert, Finset.mem_singleton] at hu
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · simp at hu)
  rw [← hx, WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    twoTriangles_weightOnClique_eq le_rfl]
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨2, rfl⟩).elim]

private lemma twoTriangles_weight_sigma2 {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε} :
    (twoTrianglesComplex M ε hM hε).weightOnUnoriented
      (twoTrianglesSigma2 (hM := hM) (hε := hε)) = ε := by
  classical
  let x : OrderedClique (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 2 :=
    ⟨![0, 1, 3], fun i j hij ↦ by
      rw [twoTrianglesComplex_toSimpleGraph]
      fin_cases i <;> fin_cases j <;> simp_all [twoTrianglesGraph]⟩
  have hx : x.toUnoriented = twoTrianglesSigma2 := Subtype.ext (by
    ext u; rw [OrderedClique.mem_toUnoriented_iff]
    constructor
    · rintro ⟨i, rfl⟩
      change ((![0, 1, 3] : Fin 3 → Fin 4) i) ∈ ({0, 1, 3} : Finset (Fin 4))
      fin_cases i <;> decide
    · intro hu; fin_cases u <;>
        simp only [twoTrianglesSigma2, Finset.mem_insert, Finset.mem_singleton] at hu
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · simp at hu
      · exact ⟨2, rfl⟩)
  have h2 : ¬ ∃ i : Fin 3, x.1 i = 2 := by rintro ⟨i, hi⟩; fin_cases i <;> simp [x] at hi
  rw [← hx, WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    twoTriangles_weightOnClique_eq le_rfl]
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

private lemma twoTriangles_weight_edge {M ε : ℝ} {hM : 0 < M} {hε : 0 < ε}
    (τ : UnorientedSimplex (twoTrianglesComplex M ε hM hε).graph.toSimpleGraph 1) :
    (twoTrianglesComplex M ε hM hε).weightOnUnoriented τ = 1 := by
  classical
  obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ 1 τ
  rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    twoTriangles_weightOnClique_eq (by omega)]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Exact down-degree `D_2^↓ = 3 (M + ε)` on `twoTrianglesComplex`. -/
theorem topDownDegree_twoTrianglesComplex {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    topDownDegree (twoTrianglesComplex M ε hM hε) = 3 * (M + ε) := by
  classical
  let S := twoTrianglesComplex M ε hM hε
  let τ01 : UnorientedSimplex S.graph.toSimpleGraph 1 :=
    ⟨{0, 1}, by decide, fun u hu v hv hne ↦ by
      rw [twoTrianglesComplex_toSimpleGraph]
      fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesGraph]⟩
  have hfd_val : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph 1,
      unorientedFaceDegree S τ =
        if τ = τ01 then M + ε else if (2 : Fin 4) ∈ τ.1 then M else ε := by
    intro τ
    let y := defaultRefRep S.graph.toSimpleGraph 1 τ
    have hy : y.toUnoriented = τ := defaultRefRep_toUnoriented _ 1 τ
    rw [unorientedFaceDegree, S.faceDegree_def, ← S.weightOnUnoriented_toUnoriented_eq y, hy,
      twoTriangles_weight_edge, inv_one, one_mul, tsum_fintype]
    have hsum : (∑ z : { z : Fin 4 // z ∈ commonNeighbors S.graph.toSimpleGraph y },
        S.weightOnClique (y.insertAt 0 z.1 z.2)) =
        (if (2 : Fin 4) ∈ commonNeighbors S.graph.toSimpleGraph y then M else 0) +
        (if (3 : Fin 4) ∈ commonNeighbors S.graph.toSimpleGraph y then ε else 0) +
        (if (0 : Fin 4) ∈ commonNeighbors S.graph.toSimpleGraph y then
          (if (2 : Fin 4) ∈ τ.1 then M else ε) else 0) +
        (if (1 : Fin 4) ∈ commonNeighbors S.graph.toSimpleGraph y then
          (if (2 : Fin 4) ∈ τ.1 then M else ε) else 0) := by
      have hterm' : ∀ z : { z : Fin 4 // z ∈ commonNeighbors S.graph.toSimpleGraph y },
          S.weightOnClique (y.insertAt 0 z.1 z.2) =
            if z.1 = 2 then M else if z.1 = 3 then ε else if (2 : Fin 4) ∈ τ.1 then M else ε := by
        intro z
        rw [← S.weightOnUnoriented_toUnoriented_eq]
        rcases twoTriangles_simplex_eq (y.insertAt 0 z.1 z.2).toUnoriented with h1 | h2
        · rw [h1, twoTriangles_weight_sigma1]
          have hz_ne3 : z.1 ≠ 3 := fun h3 ↦ by
            have hm := (y.insertAt 0 z.1 z.2).apply_mem_toUnoriented 0
            rw [h1, OrderedClique.insertAt_apply_same, h3] at hm
            have h3m : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by
              simp [twoTrianglesSigma1] at hm
            exact absurd h3m (by decide)
          by_cases hz2 : z.1 = 2
          · simp [hz2]
          · have h2_in : (2 : Fin 4) ∈ τ.1 := by
              have h2m : (2 : Fin 4) ∈ (y.insertAt 0 z.1 z.2).toUnoriented.1 := by
                rw [h1]; change (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide
              rcases (y.insertAt 0 z.1 z.2).mem_toUnoriented_iff.mp h2m with ⟨p, hp⟩
              refine Fin.cases (fun hp0 ↦ (hz2 (by simpa using hp0)).elim) (fun a hpa ↦ ?_) p hp
              rw [← Fin.succAbove_zero, y.insertAt_apply_succAbove] at hpa
              rw [← hy, ← hpa]; exact y.apply_mem_toUnoriented a
            simp [hz2, hz_ne3, h2_in]
        · rw [h2, twoTriangles_weight_sigma2]
          have hz_ne2 : z.1 ≠ 2 := fun h2' ↦ by
            have hm := (y.insertAt 0 z.1 z.2).apply_mem_toUnoriented 0
            rw [h2, OrderedClique.insertAt_apply_same, h2'] at hm
            have h2m : (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by
              simp [twoTrianglesSigma2] at hm
            exact absurd h2m (by decide)
          have h2_not : (2 : Fin 4) ∉ τ.1 := fun h2m ↦ by
            rw [← hy] at h2m; rcases y.mem_toUnoriented_iff.mp h2m with ⟨a, ha⟩
            have hm := (y.insertAt 0 z.1 z.2).apply_mem_toUnoriented a.succ
            rw [← Fin.succAbove_zero, y.insertAt_apply_succAbove, ha] at hm
            have h2m' : (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) := by
              rw [h2] at hm; simp [twoTrianglesSigma2] at hm
            exact absurd h2m' (by decide)
          by_cases hz3 : z.1 = 3 <;> simp [hz_ne2, hz3, h2_not]
      simp_rw [hterm']
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ commonNeighbors S.graph.toSimpleGraph y))
        (by simp) (fun z : Fin 4 ↦
          if z = 2 then M else if z = 3 then ε else if (2 : Fin 4) ∈ τ.1 then M else ε)]
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    rw [hsum]
    have hcn_iff : ∀ v : Fin 4, v ∈ commonNeighbors S.graph.toSimpleGraph y ↔
        ∀ u ∈ τ.1, twoTrianglesGraph.Adj u v := fun v ↦ by
      have hG := congr_arg (fun G' : SimpleGraph (Fin 4) ↦ ∀ a, G'.Adj (y.1 a) v)
        (twoTrianglesComplex_toSimpleGraph (M := M) (ε := ε) (hM := hM) (hε := hε))
      simp only [mem_commonNeighbors_iff, ← hy, OrderedClique.mem_toUnoriented_iff]
      rw [hG]
      exact ⟨fun h u ⟨a, ha⟩ ↦ ha ▸ h a, fun h a ↦ h (y.1 a) ⟨a, rfl⟩⟩
    have hcn_pair : ∀ (a b v : Fin 4), τ.1 = {a, b} →
        (v ∈ commonNeighbors S.graph.toSimpleGraph y ↔
          twoTrianglesGraph.Adj a v ∧ twoTrianglesGraph.Adj b v) := fun a b v h ↦ by
      rw [hcn_iff, h]; simp
    have hτ_cases : τ.1 = {0, 1} ∨ τ.1 = {0, 2} ∨ τ.1 = {1, 2} ∨ τ.1 = {0, 3} ∨ τ.1 = {1, 3} := by
      rcases Finset.card_eq_two.mp τ.2.1 with ⟨a, b, hab, hτeq⟩
      have hadj := τ.2.2 (by rw [hτeq]; simp) (by rw [hτeq]; simp) hab
      rw [twoTrianglesComplex_toSimpleGraph] at hadj
      rw [hτeq]
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hadj (by simp only [twoTrianglesGraph]; decide) | decide
    have hnot_cn : ∀ {a b v : Fin 4}, τ.1 = {a, b} →
        ¬ (twoTrianglesGraph.Adj a v ∧ twoTrianglesGraph.Adj b v) →
        v ∉ commonNeighbors S.graph.toSimpleGraph y :=
      fun {_ _ v} h hn hv ↦ hn ((hcn_pair _ _ v h).mp hv)
    have hmem_cn : ∀ {a b v : Fin 4}, τ.1 = {a, b} →
        twoTrianglesGraph.Adj a v ∧ twoTrianglesGraph.Adj b v →
        v ∈ commonNeighbors S.graph.toSimpleGraph y :=
      fun {_ _ v} h hp ↦ (hcn_pair _ _ v h).mpr hp
    have hne01 : ∀ {a b : Fin 4}, τ.1 = {a, b} → ({a, b} : Finset (Fin 4)) ≠ {0, 1} →
        τ ≠ τ01 := fun h hne heq ↦ hne (h.symm.trans (congr_arg Subtype.val heq))
    rcases hτ_cases with h | h | h | h | h
    · have hτ : τ = τ01 := Subtype.ext h
      simp [hτ, hnot_cn (v := 0) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 1) h (by simp only [twoTrianglesGraph]; decide),
        hmem_cn (v := 2) h (by simp only [twoTrianglesGraph]; decide),
        hmem_cn (v := 3) h (by simp only [twoTrianglesGraph]; decide)]
    · simp [hne01 h (by decide), h, hnot_cn (v := 0) h (by simp only [twoTrianglesGraph]; decide),
        hmem_cn (v := 1) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 2) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 3) h (by simp only [twoTrianglesGraph]; decide)]
    · simp [hne01 h (by decide), h, hmem_cn (v := 0) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 1) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 2) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 3) h (by simp only [twoTrianglesGraph]; decide)]
    · simp [hne01 h (by decide), h, hnot_cn (v := 0) h (by simp only [twoTrianglesGraph]; decide),
        hmem_cn (v := 1) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 2) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 3) h (by simp only [twoTrianglesGraph]; decide)]
    · simp [hne01 h (by decide), h, hmem_cn (v := 0) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 1) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 2) h (by simp only [twoTrianglesGraph]; decide),
        hnot_cn (v := 3) h (by simp only [twoTrianglesGraph]; decide)]
  have hsup : sSup (Set.range (unorientedFaceDegree S)) = M + ε := by
    refine le_antisymm
      (csSup_le ⟨unorientedFaceDegree S τ01, ⟨τ01, rfl⟩⟩ fun r ⟨τ, hτ⟩ ↦ by
        rw [← hτ, hfd_val τ]; split_ifs <;> linarith)
      (le_csSup ⟨M + ε, by rintro _ ⟨τ, rfl⟩; rw [hfd_val τ]; split_ifs <;> linarith⟩
        ⟨τ01, by simp [hfd_val τ01]⟩)
  rw [topDownDegree, hsup]; norm_num

/-- Exact line-complex bound `‖D‖_∞ + ‖V_2‖_∞ = 3 M + √(M ε)` on `twoTrianglesComplex` for
`0 < ε ≤ M`. -/
theorem lineComplexBound_twoTrianglesComplex {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M) :
    schurDegreeSup (topWeightedKernel (twoTrianglesComplex M ε hM hε)) +
        sSup (Set.range fun σ ↦ |topDiagPotential (twoTrianglesComplex M ε hM hε) σ|) =
      3 * M + Real.sqrt (M * ε) := by
  classical
  let S := twoTrianglesComplex M ε hM hε
  let σ₁ : UnorientedSimplex S.graph.toSimpleGraph 2 := twoTrianglesSigma1
  let σ₂ : UnorientedSimplex S.graph.toSimpleGraph 2 := twoTrianglesSigma2
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have hval : ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 3} := congr_arg Subtype.val h
    exact absurd hval (by decide)
  have hadj12 : (lineComplex S.graph.toSimpleGraph 2).Adj σ₁ σ₂ := by
    refine lineComplex_adj_iff.mpr ⟨hne, ?_⟩
    change ({0, 1, 2} ∩ {0, 1, 3} : Finset (Fin 4)).card = 2
    decide
  have hker12 : topWeightedKernel S σ₁ σ₂ = Real.sqrt (M * ε) := by
    rw [topWeightedKernel_of_adj S hadj12, twoTriangles_weight_sigma1, twoTriangles_weight_sigma2,
      twoTriangles_weight_edge, div_one]
  have hschur : ∀ σ, schurDegree (topWeightedKernel S) σ = Real.sqrt (M * ε) := fun σ ↦ by
    rw [schurDegree_def]
    rcases twoTriangles_simplex_eq σ with rfl | rfl
    · rw [tsum_eq_single σ₂ fun σ' hσ' ↦ by
        rcases twoTriangles_simplex_eq σ' with rfl | rfl
        · simp
        · exact (hσ' rfl).elim]
      rw [abs_topWeightedKernel, hker12]
    · rw [tsum_eq_single σ₁ fun σ' hσ' ↦ by
        rcases twoTriangles_simplex_eq σ' with rfl | rfl
        · exact (hσ' rfl).elim
        · simp]
      rw [abs_topWeightedKernel, topWeightedKernel_symm, hker12]
  have hD : schurDegreeSup (topWeightedKernel S) = Real.sqrt (M * ε) := by
    rw [schurDegreeSup_def]
    refine le_antisymm
      (csSup_le ⟨_, ⟨σ₁, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ by rw [← hσ, hschur σ])
      (le_csSup ⟨Real.sqrt (M * ε), by rintro _ ⟨σ, rfl⟩; rw [hschur σ]⟩ ⟨σ₁, hschur σ₁⟩)
  have hV : ∀ σ, |topDiagPotential S σ| = if σ = σ₁ then 3 * M else 3 * ε := fun σ ↦ by
    rw [abs_topDiagPotential, topDiagPotential_def]
    have hterm : ∀ τ ∈ codimOneFaces S.hn σ,
        S.weightOnUnoriented σ / S.weightOnUnoriented τ = S.weightOnUnoriented σ := fun τ _ ↦ by
      rw [twoTriangles_weight_edge, div_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_codimOneFaces, nsmul_eq_mul]
    rcases twoTriangles_simplex_eq σ with rfl | rfl
    · dsimp only [σ₁]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, twoTriangles_weight_sigma1]; norm_num
    · dsimp only [σ₁]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim, twoTriangles_weight_sigma2]; norm_num
  have hVsup : sSup (Set.range fun σ ↦ |topDiagPotential S σ|) = 3 * M := by
    refine le_antisymm
      (csSup_le ⟨_, ⟨σ₁, rfl⟩⟩ fun _ ⟨σ, hσ⟩ ↦ by
        rw [← hσ]; dsimp only; rw [hV σ]; split_ifs <;> linarith)
      (le_csSup ⟨3 * M, by rintro _ ⟨σ, rfl⟩; dsimp only; rw [hV σ]; split_ifs <;> linarith⟩
        ⟨σ₁, by dsimp only; rw [hV σ₁]; simp⟩)
  rw [hD, hVsup, add_comm]

/-- Threshold criterion comparing the two routes on `twoTrianglesComplex`:
`‖D‖_∞ + ‖V_2‖_∞ < D_2^↓ ↔ M < 9 ε`. -/
theorem lineComplexBound_lt_topDownDegree_twoTrianglesComplex_iff {M ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hεM : ε ≤ M) :
    schurDegreeSup (topWeightedKernel (twoTrianglesComplex M ε hM hε)) +
        sSup (Set.range fun σ ↦ |topDiagPotential (twoTrianglesComplex M ε hM hε) σ|) <
      topDownDegree (twoTrianglesComplex M ε hM hε) ↔ M < 9 * ε := by
  rw [lineComplexBound_twoTrianglesComplex hM hε hεM, topDownDegree_twoTrianglesComplex hM hε]
  constructor
  · intro hlt
    have h1 : Real.sqrt (M * ε) < 3 * ε := by linarith
    have h2 : M * ε < (3 * ε) ^ 2 := by
      have := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (M * ε)]) h1
      rwa [Real.sq_sqrt (mul_pos hM hε).le] at this
    nlinarith
  · intro hM9
    have h1 : Real.sqrt (M * ε) < 3 * ε := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    linarith

/-- Exact operator norm `‖Δ_2‖ = 4` on `twoTrianglesComplex 1 1` (witnessing that the
line-complex bound `4` is attained while `D_2^↓ = 6` is strict). -/
theorem opNorm_topHodgeBoundedOp_twoTrianglesComplex_one_one :
    ∃ (hA1_sum : ∀ σ, Summable fun σ' ↦
        |topWeightedKernel (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one) σ σ'|)
      (hA1 : BddAbove (Set.range (schurDegree
        (topWeightedKernel (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one)))))
      (hA2 : BddAbove (Set.range fun σ ↦
        |topDiagPotential (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one) σ|)),
      ‖topHodgeBoundedOp (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one)
        hA1_sum hA1 hA2‖ = 4 := by
  classical
  let S := twoTrianglesComplex 1 1 zero_lt_one zero_lt_one
  let σ₁ : UnorientedSimplex S.graph.toSimpleGraph 2 := twoTrianglesSigma1
  let σ₂ : UnorientedSimplex S.graph.toSimpleGraph 2 := twoTrianglesSigma2
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have hval : ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 3} := congr_arg Subtype.val h
    exact absurd hval (by decide)
  have hadj12 : (lineComplex S.graph.toSimpleGraph 2).Adj σ₁ σ₂ := by
    refine lineComplex_adj_iff.mpr ⟨hne, ?_⟩
    change ({0, 1, 2} ∩ {0, 1, 3} : Finset (Fin 4)).card = 2
    decide
  have hfin_u : Finite (UnorientedSimplex S.graph.toSimpleGraph 2) := by
    refine Finite.of_injective (fun σ ↦ σ = σ₁) fun σ τ h ↦ ?_
    rcases twoTriangles_simplex_eq σ with rfl | rfl <;>
      rcases twoTriangles_simplex_eq τ with rfl | rfl
    · rfl
    · exact absurd (by dsimp only [σ₁] at h; exact h.mp rfl) hne.symm
    · exact absurd (by dsimp only [σ₁] at h; exact h.mpr rfl) hne.symm
    · rfl
  let _ : Fintype (UnorientedSimplex S.graph.toSimpleGraph 2) := Fintype.ofFinite _
  have hA1_sum : ∀ σ, Summable fun σ' ↦ |topWeightedKernel S σ σ'| := fun σ ↦
    (hasSum_fintype _).summable
  have hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))) :=
    (Set.finite_range _).bddAbove
  have hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|) :=
    (Set.finite_range _).bddAbove
  refine ⟨hA1_sum, hA1, hA2, le_antisymm ?_ ?_⟩
  · exact (opNorm_topHodgeBoundedOp_le S hA1_sum hA1 hA2).trans_eq <| by
      rw [lineComplexBound_twoTrianglesComplex zero_lt_one zero_lt_one le_rfl]; norm_num
  · let ref₀ := defaultRefRep S.graph.toSimpleGraph 2
    let href₀ := defaultRefRep_toUnoriented S.graph.toSimpleGraph 2
    let η : ℂ := ((orientationSignOfRef S.hn ref₀ href₀ σ₁ σ₂ : ℤ) : ℂ)
    have hη_sq : η * η = 1 := by
      rcases Int.units_eq_one_or (orientationSignOfRef S.hn ref₀ href₀ σ₁ σ₂) with h | h <;>
        simp [η, h]
    let g_fn : UnorientedSimplex S.graph.toSimpleGraph 2 → ℂ := fun σ ↦
      if σ = σ₁ then 1 else η
    let g : lp (fun _ : UnorientedSimplex S.graph.toSimpleGraph 2 ↦ ℂ) 2 :=
      ⟨g_fn, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        (hasSum_fintype _).summable⟩
    have hg_ne : g ≠ 0 := fun h ↦ by
      have h0 : g σ₁ = 0 := by rw [h]; rfl
      have h1 : g σ₁ = 1 := by simp [g, g_fn]
      exact one_ne_zero (h1.symm.trans h0)
    have hw12 : topWeightedKernel S σ₁ σ₂ = 1 := by
      rw [topWeightedKernel_of_adj S hadj12, twoTriangles_weight_sigma1,
        twoTriangles_weight_sigma2, twoTriangles_weight_edge, mul_one, Real.sqrt_one, div_one]
    have hV : ∀ σ, topDiagPotential S σ = 3 := fun σ ↦ by
      rw [topDiagPotential_def]
      have hterm : ∀ τ ∈ codimOneFaces S.hn σ,
          S.weightOnUnoriented σ / S.weightOnUnoriented τ = 1 := fun τ _ ↦ by
        rcases twoTriangles_simplex_eq σ with rfl | rfl <;>
          [rw [twoTriangles_weight_sigma1]; rw [twoTriangles_weight_sigma2]] <;>
          rw [twoTriangles_weight_edge, div_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_codimOneFaces, nsmul_eq_mul, mul_one]
      norm_num
    have hVc : ∀ σ, (topDiagPotential S σ : ℂ) = 3 := fun σ ↦ by rw [hV σ]; norm_num
    have hBg : topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀ g = (4 : ℂ) • g := by
      ext σ
      rw [topSchrodingerOpOfRef_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, tsum_fintype]
      rcases twoTriangles_simplex_eq σ with rfl | rfl
      · rw [Finset.sum_eq_single σ₂]
        · have hk : (topSignedKernelOfRef S ref₀ href₀ σ₁ σ₂ : ℂ) = η := by
            rw [topSignedKernelOfRef_def, hw12, mul_one]; rfl
          change (topSignedKernelOfRef S ref₀ href₀ σ₁ σ₂ : ℂ) * g σ₂ +
            (topDiagPotential S σ₁ : ℂ) * g σ₁ = (4 : ℂ) * g σ₁
          simp only [g, g_fn, hne.symm, ↓reduceIte, hk, hVc σ₁]
          linear_combination hη_sq
        · intro σ' _ hσ'
          rcases twoTriangles_simplex_eq σ' with rfl | rfl
          · simp [topSignedKernelOfRef_def]
          · exact (hσ' rfl).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single σ₁]
        · have hk : (topSignedKernelOfRef S ref₀ href₀ σ₂ σ₁ : ℂ) = η := by
            rw [topSignedKernelOfRef_symm, topSignedKernelOfRef_def, hw12, mul_one]; rfl
          change (topSignedKernelOfRef S ref₀ href₀ σ₂ σ₁ : ℂ) * g σ₁ +
            (topDiagPotential S σ₂ : ℂ) * g σ₂ = (4 : ℂ) * g σ₂
          simp only [g, g_fn, hne.symm, ↓reduceIte, hk, hVc σ₂]
          ring
        · intro σ' _ hσ'
          rcases twoTriangles_simplex_eq σ' with rfl | rfl
          · exact (hσ' rfl).elim
          · simp [topSignedKernelOfRef_def]
        · intro h; exact (h (Finset.mem_univ _)).elim
    let U := lineComplexUnitaryOfRef S ref₀ href₀
    have hnorm : 4 * ‖g‖ ≤ ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖ * ‖g‖ := by
      calc 4 * ‖g‖ = ‖(4 : ℂ) • g‖ := by rw [norm_smul]; norm_num
        _ = ‖topSchrodingerOpOfRef S hA1_sum hA1 hA2 ref₀ href₀ g‖ := by rw [hBg]
        _ = ‖U (topHodgeBoundedOp S hA1_sum hA1 hA2 (U.symm g))‖ := by
          have hinter := DFunLike.congr_fun
            (lineComplexUnitaryOfRef_intertwines_topHodgeBoundedOp S hA1_sum hA1 hA2 ref₀ href₀) g
          exact congr_arg norm hinter.symm
        _ = ‖topHodgeBoundedOp S hA1_sum hA1 hA2 (U.symm g)‖ := U.norm_map _
        _ ≤ ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖ * ‖U.symm g‖ :=
          (topHodgeBoundedOp S hA1_sum hA1 hA2).le_opNorm _
        _ = ‖topHodgeBoundedOp S hA1_sum hA1 hA2‖ * ‖g‖ := by rw [U.symm.norm_map]
    exact le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hg_ne)

/-- Explicit witness values on `twoTrianglesComplex` at `(M, ε) = (1, 1)` and `(1, 1/100)`. -/
theorem twoTrianglesComplex_numeric_witnesses :
    (schurDegreeSup (topWeightedKernel (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one)) +
        sSup (Set.range fun σ ↦
          |topDiagPotential (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one) σ|) = 4 ∧
      topDownDegree (twoTrianglesComplex 1 1 zero_lt_one zero_lt_one) = 6) ∧
    (schurDegreeSup
        (topWeightedKernel (twoTrianglesComplex 1 (1 / 100) zero_lt_one (by norm_num))) +
        sSup (Set.range fun σ ↦
          |topDiagPotential (twoTrianglesComplex 1 (1 / 100) zero_lt_one (by norm_num)) σ|) =
        31 / 10 ∧
      topDownDegree (twoTrianglesComplex 1 (1 / 100) zero_lt_one (by norm_num)) = 303 / 100) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lineComplexBound_twoTrianglesComplex zero_lt_one zero_lt_one le_rfl]; norm_num
  · rw [topDownDegree_twoTrianglesComplex zero_lt_one zero_lt_one]; norm_num
  · rw [lineComplexBound_twoTrianglesComplex zero_lt_one (by norm_num) (by norm_num)]
    have hsq : Real.sqrt (1 * (1 / 100 : ℝ)) = 1 / 10 := by
      rw [one_mul, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  · rw [topDownDegree_twoTrianglesComplex zero_lt_one (by norm_num)]; norm_num

end ExamplesAndComparison

end Papers.arxiv_2510_15546
