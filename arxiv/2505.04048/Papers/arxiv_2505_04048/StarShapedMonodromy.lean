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

public import Papers.arxiv_2505_04048.StarShapedGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn

/-!
# Trivial Geometric Monodromy for Star-Shaped Planar Complexes (Theorem 4.4)

This module assembles the global vine decomposition for the 0-dimensional persistent homology
transform of a finite star-shaped planar simplicial complex in general position, proving
**Theorem 4.4** (`[Arya2024]`, `main.tex` L833–L836) unconditionally under standard Lean axioms:

- **Definitions**: `IsLocalMinAt`, `HasSingleExcursion`, `IsFiniteVineDecomposition`, and
  `HasTrivialGeometricMonodromy` (`main.tex` L828–L841).
- **Essential vine**: `IsStarShaped.vertices_nonempty`, `phtMinHeight_add_two_pi`, and
  `starShaped_essentialVine_continuous_periodic` (`main.tex` L840).
- **Vine stitching & birth-vertex injectivity**: each active birth on the periodic grid from
  `StarShapedGrid.lean` has lifespan `1 ≤ L < g.M` (via `no_birth_and_death`), yielding a
  continuous `2π`-periodic piecewise-ellipse vine with a single off-diagonal excursion matching
  `(pht K hfin θ).points` at every angle `θ : ℝ` and mapping injectively to its birth vertex
  (`exists_starShaped_vineDecomposition_with_births`, `starShaped_hasTrivialGeometricMonodromy`).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Public Definitions and Essential Vine -/

/-- A vertex `v` of `K` is a **strict local minimum** in direction `unitVec θ` if every adjacent
vertex in `oneSkeleton K` has strictly larger height. -/
def IsLocalMinAt (K : Geometry.SimplicialComplex ℝ Plane) (θ : ℝ) (v : K.vertices) : Prop :=
  ∀ w : K.vertices, (oneSkeleton K).Adj w v →
    heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1

theorem isLocalMinAt_iff {K : Geometry.SimplicialComplex ℝ Plane} {θ : ℝ} {v : K.vertices} :
    IsLocalMinAt K θ v ↔
      ∀ w : K.vertices, (oneSkeleton K).Adj w v →
        heightFn (unitVec θ) v.1 < heightFn (unitVec θ) w.1 := by
  exact Iff.rfl

/-- A `2π`-periodic curve `γ : ℝ → ℝ × ℝ` has a **single off-diagonal excursion** per period if
there exist `a < b < a + 2π` such that `(γ θ).1 < (γ θ).2` iff `θ` lies in `(a, b) + 2πℤ`
(`main.tex` L838–L839). -/
def HasSingleExcursion (γ : ℝ → ℝ × ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
    ∀ θ : ℝ, (γ θ).1 < (γ θ).2 ↔
      ∃ k : ℤ, a + (k : ℝ) * (2 * Real.pi) < θ ∧ θ < b + (k : ℝ) * (2 * Real.pi)

theorem hasSingleExcursion_iff {γ : ℝ → ℝ × ℝ} :
    HasSingleExcursion γ ↔
      ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
        ∀ θ : ℝ, (γ θ).1 < (γ θ).2 ↔
          ∃ k : ℤ, a + (k : ℝ) * (2 * Real.pi) < θ ∧ θ < b + (k : ℝ) * (2 * Real.pi) := by
  exact Iff.rfl

/-- A finite list `Γ` of continuous, `2π`-periodic upper-half-plane curves `ℝ → ℝ × ℝ` is a
**finite vine decomposition** of `pht K hfin` if, at every direction `θ : ℝ`, the strictly
off-diagonal evaluations match `(pht K hfin θ).points` as a multiset (`List.Perm`; `main.tex`
L828–L829). -/
def IsFiniteVineDecomposition (K : Geometry.SimplicialComplex ℝ Plane) (hfin : K.faces.Finite)
    (Γ : List (ℝ → ℝ × ℝ)) : Prop :=
  (∀ γ ∈ Γ, Continuous γ) ∧
  (∀ γ ∈ Γ, ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ) ∧
  (∀ γ ∈ Γ, ∀ θ : ℝ, (γ θ).1 ≤ (γ θ).2) ∧
  (∀ θ : ℝ,
    let _ : DecidablePred (fun q : ℝ × ℝ => q.1 < q.2) := Classical.decPred _
    ((Γ.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)).Perm (pht K hfin θ).points)

theorem isFiniteVineDecomposition_iff {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {Γ : List (ℝ → ℝ × ℝ)} :
    IsFiniteVineDecomposition K hfin Γ ↔
      (∀ γ ∈ Γ, Continuous γ) ∧
      (∀ γ ∈ Γ, ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ) ∧
      (∀ γ ∈ Γ, ∀ θ : ℝ, (γ θ).1 ≤ (γ θ).2) ∧
      (∀ θ : ℝ,
        let _ : DecidablePred (fun q : ℝ × ℝ => q.1 < q.2) := Classical.decPred _
        ((Γ.map fun γ => γ θ).filter fun q => decide (q.1 < q.2)).Perm (pht K hfin θ).points) := by
  exact Iff.rfl

/-- `pht K hfin` has **trivial geometric monodromy** (`main.tex` L828–L836) if it admits a finite
vine decomposition in which every finite vine has a single off-diagonal excursion per `2π`-period
(`main.tex` L838–L839). -/
def HasTrivialGeometricMonodromy (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) : Prop :=
  ∃ Γ : List (ℝ → ℝ × ℝ), IsFiniteVineDecomposition K hfin Γ ∧ ∀ γ ∈ Γ, HasSingleExcursion γ

theorem hasTrivialGeometricMonodromy_iff {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} :
    HasTrivialGeometricMonodromy K hfin ↔
      ∃ Γ : List (ℝ → ℝ × ℝ),
        IsFiniteVineDecomposition K hfin Γ ∧ ∀ γ ∈ Γ, HasSingleExcursion γ := by
  exact Iff.rfl

/-- Every star-shaped simplicial complex has at least one vertex. -/
theorem IsStarShaped.vertices_nonempty {K : Geometry.SimplicialComplex ℝ Plane}
    (hstar : IsStarShaped K) : K.vertices.Nonempty := by
  obtain ⟨c, hc, _⟩ := isStarShaped_iff.mp hstar
  obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp hc
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨v, ?_⟩
  rw [K.vertices_eq]
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hv⟩

/-- The essential-feature birth height `phtMinHeight` is `2π`-periodic. -/
theorem phtMinHeight_add_two_pi (K : Geometry.SimplicialComplex ℝ Plane)
    (hfin : K.faces.Finite) (hne : K.vertices.Nonempty) (θ : ℝ) :
    phtMinHeight K hfin hne (θ + 2 * Real.pi) = phtMinHeight K hfin hne θ := by
  obtain ⟨v₁, hv₁⟩ := exists_phtMinHeight_eq K hfin hne (θ + 2 * Real.pi)
  obtain ⟨v₂, hv₂⟩ := exists_phtMinHeight_eq K hfin hne θ
  have h1 : phtMinHeight K hfin hne (θ + 2 * Real.pi) ≤ phtMinHeight K hfin hne θ := by
    rw [← hv₂, ← unitVec_add_two_pi θ]; exact phtMinHeight_le K hfin hne _ v₂
  have h2 : phtMinHeight K hfin hne θ ≤ phtMinHeight K hfin hne (θ + 2 * Real.pi) := by
    rw [← hv₁, unitVec_add_two_pi]; exact phtMinHeight_le K hfin hne _ v₁
  exact le_antisymm h1 h2

/-- For a finite star-shaped complex `K`, the unique infinite essential vine `(phtMinHeight θ, ∞)`
(`main.tex` L840) has continuous, `2π`-periodic birth-height trajectory `phtMinHeight`. -/
theorem starShaped_essentialVine_continuous_periodic {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hstar : IsStarShaped K) :
    Continuous (phtMinHeight K hfin hstar.vertices_nonempty) ∧
      ∀ θ : ℝ,
        phtMinHeight K hfin hstar.vertices_nonempty (θ + 2 * Real.pi) =
          phtMinHeight K hfin hstar.vertices_nonempty θ :=
  ⟨continuous_phtMinHeight K hfin hstar.vertices_nonempty,
    phtMinHeight_add_two_pi K hfin hstar.vertices_nonempty⟩

/-! ## Private Births, Lifespans, and Piecewise-Ellipse Vines -/

private def IsBirth {K : Geometry.SimplicialComplex ℝ Plane} {hfin : K.faces.Finite}
    {center : Plane} {g : CritGrid K center} (ps : PeriodicSteps K hfin center g) (b : Fin g.M) :
    Prop :=
  ∃ q ∈ gridD hfin g b.1, (ps.step ((b.1 : ℤ) - 1)).prev q = none

private noncomputable def birthPair {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    K.vertices × K.vertices :=
  Classical.choose hb

private theorem birthPair_spec {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    birthPair ps hb ∈ gridD hfin g b.1 ∧
      (ps.step ((b.1 : ℤ) - 1)).prev (birthPair ps hb) = none :=
  Classical.choose_spec hb

private theorem birthPair_mem_dgm {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    birthPair ps hb ∈ dgm0AllVertexPairs (oneSkeleton K)
      (genericOrder K hfin (g.mid ((b.1 : ℤ) - 1 + 1))) := by
  have h := (birthPair_spec ps hb).1
  rw [gridD_eq] at h
  simpa only [sub_add_cancel] using h

private theorem eq_birthPair {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    {q : K.vertices × K.vertices} (hq : q ∈ gridD hfin g b.1)
    (hprev : (ps.step ((b.1 : ℤ) - 1)).prev q = none) :
    q = birthPair ps hb := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hs := birthPair_spec ps hb
  rw [gridD_eq] at hq
  have h1 : q ∈ dgm0AllVertexPairs (oneSkeleton K)
      (genericOrder K hfin (g.mid ((b.1 : ℤ) - 1 + 1))) := by
    simpa only [sub_add_cancel] using hq
  exact (ps.step ((b.1 : ℤ) - 1)).birth_unique q h1 (birthPair ps hb)
    (birthPair_mem_dgm ps hb) hprev hs.2

private theorem exists_lifespan {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    ∃ L : ℕ, 1 ≤ L ∧ L < g.M ∧
      (∀ t < L, (traceFwd ps b.1 (birthPair ps hb) t).isSome) ∧
      traceFwd ps b.1 (birthPair ps hb) L = none := by
  classical
  have hspec := birthPair_spec ps hb
  have hM_none := traceFwd_M_eq_none ps b.1 hspec.1
  have hex : ∃ n : ℕ, traceFwd ps b.1 (birthPair ps hb) n = none := ⟨g.M, hM_none⟩
  let L := Nat.find hex
  have hL_none : traceFwd ps b.1 (birthPair ps hb) L = none := Nat.find_spec hex
  have hL_min : ∀ t < L, traceFwd ps b.1 (birthPair ps hb) t ≠ none :=
    fun t ht => Nat.find_min hex ht
  have hL_pos : 1 ≤ L := by
    by_contra h0; have h0' : L = 0 := by omega
    rw [h0', traceFwd_zero] at hL_none; cases hL_none
  have hL_le : L ≤ g.M := Nat.find_min' hex hM_none
  have hL_lt : L < g.M := by
    rcases lt_or_eq_of_le hL_le with hlt | hEq
    · exact hlt
    · exfalso
      have hne_prev : traceFwd ps b.1 (birthPair ps hb) (g.M - 1) ≠ none :=
        hL_min (g.M - 1) (by omega)
      cases htr : traceFwd ps b.1 (birthPair ps hb) (g.M - 1) with
      | none => exact hne_prev htr
      | some p_last =>
        have hmem_last : p_last ∈ gridD hfin g ((b.1 : ℤ) + ((g.M - 1 : ℕ) : ℤ)) :=
          traceFwd_mem ps hspec.1 htr
        have hnext_none : (ps.step ((b.1 : ℤ) + ((g.M - 1 : ℕ) : ℤ))).next p_last = none := by
          have h1 : traceFwd ps b.1 (birthPair ps hb) ((g.M - 1) + 1) = none := by
            have : (g.M - 1) + 1 = L := by omega
            rwa [this]
          rw [traceFwd_succ, htr, Option.bind_some] at h1; exact h1
        have heq_idx : (b.1 : ℤ) + ((g.M - 1 : ℕ) : ℤ) = ((b.1 : ℤ) - 1) + (g.M : ℤ) := by
          have := g.hM; omega
        rw [heq_idx, gridD_periodic, gridD_eq] at hmem_last
        rw [heq_idx, ps.next_periodic] at hnext_none
        rcases (ps.step ((b.1 : ℤ) - 1)).no_birth_and_death with hno_d | hno_b
        · exact hno_d p_last hmem_last hnext_none
        · exact hno_b (birthPair ps hb) (birthPair_mem_dgm ps hb) hspec.2
  refine ⟨L, hL_pos, hL_lt, fun t ht => ?_, hL_none⟩
  cases h : traceFwd ps b.1 (birthPair ps hb) t with
  | none => exact absurd h (hL_min t ht)
  | some _ => rfl

private noncomputable def lifespan {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) : ℕ :=
  Classical.choose (exists_lifespan ps hb)

private theorem lifespan_spec {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    1 ≤ lifespan ps hb ∧ lifespan ps hb < g.M ∧
      (∀ t < lifespan ps hb, (traceFwd ps b.1 (birthPair ps hb) t).isSome) ∧
      traceFwd ps b.1 (birthPair ps hb) (lifespan ps hb) = none :=
  Classical.choose_spec (exists_lifespan ps hb)

private noncomputable def traj {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) : K.vertices × K.vertices :=
  (traceFwd ps b.1 (birthPair ps hb) t.1).get ((lifespan_spec ps hb).2.2.1 t.1 t.2)

private theorem traceFwd_eq_some_traj {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) :
    traceFwd ps b.1 (birthPair ps hb) t.1 = some (traj ps hb t) := by
  simp [traj]

private theorem traj_mem {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) :
    traj ps hb t ∈ gridD hfin g ((b.1 : ℤ) + t.1) :=
  traceFwd_mem ps (birthPair_spec ps hb).1 (traceFwd_eq_some_traj ps hb t)

private theorem traj_mem_dgm {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    traj ps hb t ∈ dgm0AllVertexPairs (oneSkeleton K)
      (genericOrder K hfin (g.mid ((b.1 : ℤ) + t.1))) := by
  have h := traj_mem ps hb t; rwa [gridD_eq] at h

private theorem traj_zero {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    traj ps hb ⟨0, by have := (lifespan_spec ps hb).1; omega⟩ = birthPair ps hb := by
  have h := traceFwd_eq_some_traj ps hb ⟨0, by have := (lifespan_spec ps hb).1; omega⟩
  rw [traceFwd_zero] at h
  exact (Option.some.inj h).symm

private theorem traj_next {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : ℕ) (ht1 : t + 1 < lifespan ps hb) :
    (ps.step ((b.1 : ℤ) + t)).next (traj ps hb ⟨t, by omega⟩) =
      some (traj ps hb ⟨t + 1, ht1⟩) := by
  have h1 := traceFwd_eq_some_traj ps hb ⟨t + 1, ht1⟩
  rw [traceFwd_succ, traceFwd_eq_some_traj ps hb ⟨t, by omega⟩, Option.bind_some] at h1
  exact h1

private theorem traj_last_death {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    (ps.step ((b.1 : ℤ) + ((lifespan ps hb - 1 : ℕ) : ℤ))).next
        (traj ps hb ⟨lifespan ps hb - 1, by have := (lifespan_spec ps hb).1; omega⟩) = none := by
  have hL := (lifespan_spec ps hb).1
  have hnone := (lifespan_spec ps hb).2.2.2
  rw [show lifespan ps hb = (lifespan ps hb - 1) + 1 by omega, traceFwd_succ,
    traceFwd_eq_some_traj ps hb ⟨lifespan ps hb - 1, by omega⟩, Option.bind_some] at hnone
  exact hnone

private noncomputable def diagInterp {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) : ℝ × ℝ :=
  let L := lifespan ps hb
  let s₀ := heightFn (unitVec (g.crit ((b.1 : ℤ) + L)))
    (traj ps hb ⟨L - 1, by have := (lifespan_spec ps hb).1; omega⟩).1.1
  let s₁ := heightFn (unitVec (g.crit b.1)) (birthPair ps hb).1.1
  let α := (θ - g.crit ((b.1 : ℤ) + L)) / (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + L))
  ((1 - α) * s₀ + α * s₁, (1 - α) * s₀ + α * s₁)

private noncomputable def vineRaw {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ t : Fin (lifespan ps hb),
      g.crit ((b.1 : ℤ) + t.1) ≤ θ ∧ θ < g.crit ((b.1 : ℤ) + t.1 + 1) then
    let t := Classical.choose h
    vertexPairCurve (traj ps hb t).1.1 (traj ps hb t).2.1 θ
  else
    diagInterp ps hb θ

private noncomputable def vineOfBirth {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) : ℝ × ℝ :=
  vineRaw ps hb (wrapFrom (g.crit b.1) θ)

private theorem vineOfBirth_periodic {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) :
    vineOfBirth ps hb (θ + 2 * Real.pi) = vineOfBirth ps hb θ := by
  unfold vineOfBirth; rw [wrapFrom_add_two_pi]

private theorem vineOfBirth_add_int_mul {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) (q : ℤ) :
    vineOfBirth ps hb (θ + (q : ℝ) * (2 * Real.pi)) = vineOfBirth ps hb θ := by
  unfold vineOfBirth; rw [wrapFrom_add_int_mul]

private theorem vineRaw_eq_traj_of_Ico {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) {θ : ℝ}
    (h1 : g.crit ((b.1 : ℤ) + t.1) ≤ θ) (h2 : θ < g.crit ((b.1 : ℤ) + t.1 + 1)) :
    vineRaw ps hb θ = vertexPairCurve (traj ps hb t).1.1 (traj ps hb t).2.1 θ := by
  have hex : ∃ s : Fin (lifespan ps hb),
      g.crit ((b.1 : ℤ) + s.1) ≤ θ ∧ θ < g.crit ((b.1 : ℤ) + s.1 + 1) := ⟨t, h1, h2⟩
  unfold vineRaw
  simp only [hex, ↓reduceDIte]
  have hs := Classical.choose_spec hex
  have heq : Classical.choose hex = t := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := g.crit_strictMono.monotone (show (b.1 : ℤ) + (Classical.choose hex).1 + 1 ≤
        (b.1 : ℤ) + t.1 by omega)
      linarith [hs.2]
    · have hle := g.crit_strictMono.monotone (show (b.1 : ℤ) + t.1 + 1 ≤
        (b.1 : ℤ) + (Classical.choose hex).1 by omega)
      linarith [hs.1]
  rw [heq]

private theorem vineRaw_eq_diag_of_ge {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) {θ : ℝ}
    (h1 : g.crit ((b.1 : ℤ) + lifespan ps hb) ≤ θ) :
    vineRaw ps hb θ = diagInterp ps hb θ := by
  have hnot : ¬∃ s : Fin (lifespan ps hb),
      g.crit ((b.1 : ℤ) + s.1) ≤ θ ∧ θ < g.crit ((b.1 : ℤ) + s.1 + 1) := by
    rintro ⟨s, _, hs2⟩
    have hle := g.crit_strictMono.monotone (show (b.1 : ℤ) + s.1 + 1 ≤
      (b.1 : ℤ) + lifespan ps hb by omega)
    linarith
  unfold vineRaw; simp only [hnot, ↓reduceDIte]

private theorem vineOfBirth_eq_traj_Icc {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) {θ : ℝ}
    (h1 : g.crit ((b.1 : ℤ) + t.1) ≤ θ) (h2 : θ ≤ g.crit ((b.1 : ℤ) + t.1 + 1)) :
    vineOfBirth ps hb θ = vertexPairCurve (traj ps hb t).1.1 (traj ps hb t).2.1 θ := by
  have hLM := (lifespan_spec ps hb).2.1
  have hge_b : g.crit b.1 ≤ θ :=
    (g.crit_strictMono.monotone (show (b.1 : ℤ) ≤ (b.1 : ℤ) + t.1 by omega)).trans h1
  have hlt_bM : θ < g.crit b.1 + 2 * Real.pi := by
    rw [← g.crit_periodic]
    exact h2.trans_lt (g.crit_strictMono (show (b.1 : ℤ) + t.1 + 1 < (b.1 : ℤ) + g.M by omega))
  unfold vineOfBirth
  rw [wrapFrom_eq_self hge_b hlt_bM]
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · exact vineRaw_eq_traj_of_Ico ps hb t h1 hlt
  · by_cases ht1 : t.1 + 1 < lifespan ps hb
    · let t' : Fin (lifespan ps hb) := ⟨t.1 + 1, ht1⟩
      have heq_c : (b.1 : ℤ) + t'.1 = (b.1 : ℤ) + t.1 + 1 := by simp only [t']; push_cast; ring
      rw [vineRaw_eq_traj_of_Ico ps hb t' (by rw [heq_c])
        (by rw [heq_c]; exact g.crit_strictMono (by omega))]
      exact ((ps.step ((b.1 : ℤ) + t.1)).cont_at (traj ps hb t) (traj_mem_dgm ps hb t)
        (traj ps hb t') (traj_next ps hb t.1 ht1)).symm
    · have hidx : (b.1 : ℤ) + t.1 + 1 = (b.1 : ℤ) + lifespan ps hb := by omega
      rw [vineRaw_eq_diag_of_ge ps hb (by rw [hidx])]
      unfold diagInterp
      have hsub : g.crit ((b.1 : ℤ) + t.1 + 1) - g.crit ((b.1 : ℤ) + lifespan ps hb) = 0 := by
        rw [hidx, sub_self]
      have hteq' : t = ⟨lifespan ps hb - 1, by have := (lifespan_spec ps hb).1; omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hd := (ps.step ((b.1 : ℤ) + ((lifespan ps hb - 1 : ℕ) : ℤ))).death_on_diag
        (traj ps hb ⟨lifespan ps hb - 1, by have := (lifespan_spec ps hb).1; omega⟩)
        (traj_mem_dgm ps hb _) (traj_last_death ps hb)
      have hidx2 : (b.1 : ℤ) + ((lifespan ps hb - 1 : ℕ) : ℤ) + 1 =
          (b.1 : ℤ) + lifespan ps hb := by
        have := (lifespan_spec ps hb).1; omega
      rw [hidx2] at hd
      simp only [hsub, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      rw [hteq', vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec, hidx2, hd]

private theorem vineOfBirth_eq_diag_Icc {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) {θ : ℝ}
    (h1 : g.crit ((b.1 : ℤ) + lifespan ps hb) ≤ θ) (h2 : θ ≤ g.crit ((b.1 : ℤ) + g.M)) :
    vineOfBirth ps hb θ = diagInterp ps hb θ := by
  have hLM := (lifespan_spec ps hb).2.1
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · have hge_b : g.crit b.1 ≤ θ :=
      (g.crit_strictMono.monotone (show (b.1 : ℤ) ≤ (b.1 : ℤ) + lifespan ps hb by omega)).trans h1
    have hlt' : θ < g.crit b.1 + 2 * Real.pi := by rwa [← g.crit_periodic]
    unfold vineOfBirth
    rw [wrapFrom_eq_self hge_b hlt']
    exact vineRaw_eq_diag_of_ge ps hb h1
  · rw [g.crit_periodic, vineOfBirth_periodic]
    have h0_lt : 0 < lifespan ps hb := by have := (lifespan_spec ps hb).1; omega
    rw [vineOfBirth_eq_traj_Icc ps hb ⟨0, h0_lt⟩ (by simp)
      (le_of_lt (g.crit_strictMono (by omega))), traj_zero]
    unfold diagInterp
    have hden : g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (g.crit_strictMono (by omega)))
    have hquot : (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb)) /
        (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb)) = 1 :=
      div_self hden
    have hbd := (ps.step ((b.1 : ℤ) - 1)).birth_on_diag (birthPair ps hb)
      (birthPair_mem_dgm ps hb) (birthPair_spec ps hb).2
    rw [sub_add_cancel] at hbd
    dsimp only
    rw [show g.crit b.1 + 2 * Real.pi = g.crit ((b.1 : ℤ) + g.M) from (g.crit_periodic b.1).symm,
      hquot, sub_self, zero_mul, one_mul, zero_add,
      vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec, hbd]

private theorem continuous_vineOfBirth {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    Continuous (vineOfBirth ps hb) := by
  have hLM := (lifespan_spec ps hb).2.1
  have hcell : ∀ i : ℤ, ContinuousOn (vineOfBirth ps hb) (Set.Icc (g.crit i) (g.crit (i + 1))) := by
    intro i
    have hM_pos : (0 : ℤ) < (g.M : ℤ) := by have := g.hM; omega
    let r : ℕ := ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat
    let q : ℤ := (i - (b.1 : ℤ)) / (g.M : ℤ)
    have hr_lt : r < g.M := by have := Int.emod_lt_of_pos (i - b.1) hM_pos; omega
    have hi_eq : (b.1 : ℤ) + (r : ℤ) + q * (g.M : ℤ) = i := by
      have hnn : 0 ≤ (i - (b.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
      have h1 : (r : ℤ) = (i - (b.1 : ℤ)) % (g.M : ℤ) := Int.toNat_of_nonneg hnn
      have h2 := Int.mul_ediv_add_emod (i - (b.1 : ℤ)) (g.M : ℤ)
      simp only [q]; linarith
    have hshift : ∀ θ : ℝ, vineOfBirth ps hb θ =
        vineOfBirth ps hb (θ - (q : ℝ) * (2 * Real.pi)) := fun θ => by
      have h := vineOfBirth_add_int_mul ps hb (θ - (q : ℝ) * (2 * Real.pi)) q
      simpa only [sub_add_cancel] using h
    have hbase_cont : ContinuousOn (vineOfBirth ps hb)
        (Set.Icc (g.crit ((b.1 : ℤ) + r)) (g.crit ((b.1 : ℤ) + r + 1))) := by
      by_cases hrl : r < lifespan ps hb
      · exact (continuous_vertexPairCurve _ _).continuousOn.congr fun θ hθ =>
          vineOfBirth_eq_traj_Icc ps hb ⟨r, hrl⟩ hθ.1 hθ.2
      · have hdiag_cont : Continuous (diagInterp ps hb) := by
          unfold diagInterp
          have hα : Continuous (fun θ : ℝ =>
              (θ - g.crit ((b.1 : ℤ) + lifespan ps hb)) /
                (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb))) :=
            (continuous_id.sub continuous_const).div_const _
          have hlin : Continuous (fun θ : ℝ =>
              (1 - (θ - g.crit ((b.1 : ℤ) + lifespan ps hb)) /
                (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb))) *
                heightFn (unitVec (g.crit ((b.1 : ℤ) + lifespan ps hb)))
                  (traj ps hb ⟨lifespan ps hb - 1,
                    by have := (lifespan_spec ps hb).1; omega⟩).1.1 +
              ((θ - g.crit ((b.1 : ℤ) + lifespan ps hb)) /
                (g.crit ((b.1 : ℤ) + g.M) - g.crit ((b.1 : ℤ) + lifespan ps hb))) *
                heightFn (unitVec (g.crit b.1)) (birthPair ps hb).1.1) :=
            ((continuous_const.sub hα).mul continuous_const).add (hα.mul continuous_const)
          exact hlin.prodMk hlin
        refine hdiag_cont.continuousOn.congr fun θ hθ =>
          vineOfBirth_eq_diag_Icc ps hb ?_ ?_
        · exact (g.crit_strictMono.monotone (by omega)).trans hθ.1
        · exact hθ.2.trans (g.crit_strictMono.monotone (by omega))
    have hcomp : ContinuousOn (fun θ => vineOfBirth ps hb (θ - (q : ℝ) * (2 * Real.pi)))
        (Set.Icc (g.crit i) (g.crit (i + 1))) := by
      refine hbase_cont.comp (continuous_id.sub continuous_const).continuousOn fun θ hθ => ?_
      have h1 : g.crit i = g.crit ((b.1 : ℤ) + r) + (q : ℝ) * (2 * Real.pi) := by
        rw [← g.crit_add_mul, hi_eq]
      have h2 : g.crit (i + 1) = g.crit ((b.1 : ℤ) + r + 1) + (q : ℝ) * (2 * Real.pi) := by
        rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q * (g.M : ℤ) = i + 1 by omega]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    exact hcomp.congr fun θ _ => hshift θ
  rw [continuous_iff_continuousAt]
  intro θ
  obtain ⟨i, hi1, hi2⟩ := g.exists_interval θ
  rcases lt_or_eq_of_le hi1 with hlt | rfl
  · exact (hcell i).continuousAt (Icc_mem_nhds hlt hi2)
  · have hunion : ContinuousOn (vineOfBirth ps hb) (Set.Icc (g.crit (i - 1)) (g.crit (i + 1))) := by
      have h1 := hcell (i - 1)
      rw [sub_add_cancel] at h1
      have hu := h1.union_of_isClosed (hcell i) isClosed_Icc isClosed_Icc
      rwa [Set.Icc_union_Icc_eq_Icc
        (le_of_lt (g.crit_strictMono (by omega))) (le_of_lt (g.crit_strictMono (by omega)))] at hu
    exact hunion.continuousAt (Icc_mem_nhds (g.crit_strictMono (by omega)) hi2)

private theorem traj_height_lt_on_Ioo {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b)
    (t : Fin (lifespan ps hb)) {θ : ℝ}
    (h1 : g.crit ((b.1 : ℤ) + t.1) < θ) (h2 : θ < g.crit ((b.1 : ℤ) + t.1 + 1)) :
    heightFn (unitVec θ) (traj ps hb t).1.1 < heightFn (unitVec θ) (traj ps hb t).2.1 := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  obtain ⟨u_i, v_i, huv, hu, hv⟩ :=
    dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ (traj_mem_dgm ps hb t)
  have hlt_mid : heightFn (unitVec (g.mid ((b.1 : ℤ) + t.1))) (traj ps hb t).1.1 <
      heightFn (unitVec (g.mid ((b.1 : ℤ) + t.1))) (traj ps hb t).2.1 := by
    have hlt' := (genericOrder_strictMono_iff hfin
      (g.mid_reg ((b.1 : ℤ) + t.1)).isGeneric u_i v_i).mp huv
    rwa [hu, hv] at hlt'
  rcases le_total (g.mid ((b.1 : ℤ) + t.1)) θ with hle | hle
  · exact (same_lt_on_generic_Icc hle (fun s hs => (g.reg_Ioo _ s
      ⟨(g.crit_lt_mid _).trans_le hs.1, hs.2.trans_lt h2⟩).isGeneric) _ _).mp hlt_mid
  · exact (same_lt_on_generic_Icc hle (fun s hs => (g.reg_Ioo _ s
      ⟨h1.trans_le hs.1, hs.2.trans_lt (g.mid_lt_crit _)⟩).isGeneric) _ _).mpr hlt_mid

private theorem vineOfBirth_le {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) (θ : ℝ) :
    (vineOfBirth ps hb θ).1 ≤ (vineOfBirth ps hb θ).2 := by
  have hLM := (lifespan_spec ps hb).2.1
  let θ' := wrapFrom (g.crit b.1) θ
  have hθ'_ge : g.crit b.1 ≤ θ' := wrapFrom_ge _ _
  have hθ'_lt : θ' < g.crit ((b.1 : ℤ) + g.M) := by rw [g.crit_periodic]; exact wrapFrom_lt _ _
  have heq : vineOfBirth ps hb θ = vineOfBirth ps hb θ' := by
    unfold vineOfBirth; rw [wrapFrom_eq_self hθ'_ge (by rwa [← g.crit_periodic])]
  rw [heq]
  by_cases hltL : θ' < g.crit ((b.1 : ℤ) + lifespan ps hb)
  · obtain ⟨i, hi1, hi2⟩ := g.exists_interval θ'
    have hbi : (b.1 : ℤ) ≤ i := by
      by_contra hlt; push Not at hlt
      have := g.crit_strictMono.monotone (show i + 1 ≤ (b.1 : ℤ) by omega); linarith
    have hiL : i < (b.1 : ℤ) + lifespan ps hb :=
      g.crit_strictMono.lt_iff_lt.mp (hi1.trans_lt hltL)
    let t : Fin (lifespan ps hb) := ⟨(i - (b.1 : ℤ)).toNat, by omega⟩
    have hti : (b.1 : ℤ) + t.1 = i := by simp only [t]; omega
    rw [vineOfBirth_eq_traj_Icc ps hb t (by rw [hti]; exact hi1)
      (by rw [hti]; exact le_of_lt hi2), vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec]
    rcases lt_or_eq_of_le hi1 with hgt | hEq
    · exact le_of_lt
        (traj_height_lt_on_Ioo ps hb t (by rw [hti]; exact hgt) (by rw [hti]; exact hi2))
    · rw [← hEq]
      by_cases ht0 : t.1 = 0
      · have hbd := (ps.step ((b.1 : ℤ) - 1)).birth_on_diag (birthPair ps hb)
          (birthPair_mem_dgm ps hb) (birthPair_spec ps hb).2
        have hteq : t = ⟨0, by have := (lifespan_spec ps hb).1; omega⟩ := Fin.ext ht0
        rw [hteq, traj_zero, show i = (b.1 : ℤ) by omega]
        rw [sub_add_cancel] at hbd; exact le_of_eq hbd
      · let t0 : Fin (lifespan ps hb) := ⟨t.1 - 1, by omega⟩
        have hnext := traj_next ps hb t0.1 (by dsimp only [t0]; omega)
        have hoff := (ps.step ((b.1 : ℤ) + t0.1)).surviving_off_diag (traj ps hb t0)
          (traj_mem_dgm ps hb t0) _ hnext
        have hcont := (ps.step ((b.1 : ℤ) + t0.1)).cont_at (traj ps hb t0)
          (traj_mem_dgm ps hb t0) _ hnext
        have hteq : (⟨t0.1 + 1, by dsimp only [t0]; omega⟩ : Fin (lifespan ps hb)) = t := by
          apply Fin.ext; dsimp only [t0]; omega
        rw [hteq] at hcont
        rw [show (b.1 : ℤ) + t0.1 + 1 = i by dsimp only [t0]; omega] at hoff hcont
        rw [vertexPairCurve_eq, vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec,
          ← heightFn_unitVec, ← heightFn_unitVec] at hcont
        have h1 := congrArg Prod.fst hcont
        have h2 := congrArg Prod.snd hcont
        dsimp only at h1 h2
        linarith
  · push Not at hltL
    rw [vineOfBirth_eq_diag_Icc ps hb hltL (le_of_lt hθ'_lt)]
    exact le_rfl

private theorem vineOfBirth_hasSingleExcursion {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b : Fin g.M} (hb : IsBirth ps b) :
    HasSingleExcursion (vineOfBirth ps hb) := by
  have hL1 := (lifespan_spec ps hb).1
  have hLM := (lifespan_spec ps hb).2.1
  refine ⟨g.crit b.1, g.crit ((b.1 : ℤ) + lifespan ps hb),
    g.crit_strictMono (by omega),
    by rw [← g.crit_periodic]; exact g.crit_strictMono (by omega), fun θ => ?_⟩
  let θ' := wrapFrom (g.crit b.1) θ
  have hθ'_ge : g.crit b.1 ≤ θ' := wrapFrom_ge _ _
  have hθ'_lt : θ' < g.crit ((b.1 : ℤ) + g.M) := by rw [g.crit_periodic]; exact wrapFrom_lt _ _
  have hθ'_lt2 : θ' < g.crit b.1 + 2 * Real.pi := wrapFrom_lt _ _
  obtain ⟨k₀, hk₀⟩ := wrapFrom_sub_int_mul (g.crit b.1) θ
  have heq : vineOfBirth ps hb θ = vineOfBirth ps hb θ' := by
    unfold vineOfBirth; rw [wrapFrom_eq_self hθ'_ge hθ'_lt2]
  rw [heq]
  have hiff_wrap : (g.crit b.1 < θ' ∧ θ' < g.crit ((b.1 : ℤ) + lifespan ps hb)) ↔
      ∃ k : ℤ, g.crit b.1 + (k : ℝ) * (2 * Real.pi) < θ ∧
        θ < g.crit ((b.1 : ℤ) + lifespan ps hb) + (k : ℝ) * (2 * Real.pi) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨-k₀, by push_cast; linarith [hk₀], by push_cast; linarith [hk₀]⟩
    · rintro ⟨k, h1, h2⟩
      have hdiff_lo : g.crit b.1 + (k : ℝ) * (2 * Real.pi) < θ' - (k₀ : ℝ) * (2 * Real.pi) := by
        linarith [hk₀]
      have hdiff_hi : θ' - (k₀ : ℝ) * (2 * Real.pi) <
          g.crit ((b.1 : ℤ) + lifespan ps hb) + (k : ℝ) * (2 * Real.pi) := by linarith [hk₀]
      have hcrit_lt : g.crit ((b.1 : ℤ) + lifespan ps hb) < g.crit b.1 + 2 * Real.pi := by
        rw [← g.crit_periodic]; exact g.crit_strictMono (by omega)
      have hk_eq : k + k₀ = 0 := by
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hlt1 : ((k + k₀ : ℤ) : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          push_cast; linarith [hdiff_lo, hθ'_lt2]
        have hgt1 : -(2 * Real.pi) < ((k + k₀ : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; linarith [hdiff_hi, hθ'_ge, hcrit_lt]
        have h1' : (k + k₀ : ℤ) < 1 := by
          have : ((k + k₀ : ℤ) : ℝ) < (1 : ℤ) := by push_cast; nlinarith
          exact_mod_cast this
        have h2' : (-1 : ℤ) < k + k₀ := by
          have : ((-1 : ℤ) : ℝ) < ((k + k₀ : ℤ) : ℝ) := by push_cast; nlinarith
          exact_mod_cast this
        omega
      have hk_r : (k : ℝ) + (k₀ : ℝ) = 0 := by exact_mod_cast hk_eq
      have hmul0 : ((k : ℝ) + (k₀ : ℝ)) * (2 * Real.pi) = 0 := by rw [hk_r, zero_mul]
      exact ⟨by linarith [hdiff_lo, hmul0], by linarith [hdiff_hi, hmul0]⟩
  rw [← hiff_wrap]
  constructor
  · intro hlt
    by_contra hnot
    by_cases heq0 : θ' = g.crit b.1
    · rw [heq0, vineOfBirth_eq_traj_Icc ps hb ⟨0, by omega⟩ (by simp)
        (le_of_lt (g.crit_strictMono (by omega))), traj_zero, vertexPairCurve_eq,
        ← heightFn_unitVec, ← heightFn_unitVec] at hlt
      have hbd := (ps.step ((b.1 : ℤ) - 1)).birth_on_diag (birthPair ps hb)
        (birthPair_mem_dgm ps hb) (birthPair_spec ps hb).2
      rw [sub_add_cancel] at hbd; linarith
    · have hgeL : g.crit ((b.1 : ℤ) + lifespan ps hb) ≤ θ' := by
        by_contra hltL; exact hnot ⟨lt_of_le_of_ne hθ'_ge (Ne.symm heq0), lt_of_not_ge hltL⟩
      rw [vineOfBirth_eq_diag_Icc ps hb hgeL (le_of_lt hθ'_lt)] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi1, hi2⟩ := g.exists_interval θ'
    have hbi : (b.1 : ℤ) ≤ i := by
      by_contra hlt; push Not at hlt
      have := g.crit_strictMono.monotone (show i + 1 ≤ (b.1 : ℤ) by omega); linarith
    have hiL : i < (b.1 : ℤ) + lifespan ps hb :=
      g.crit_strictMono.lt_iff_lt.mp (hi1.trans_lt h2)
    let t : Fin (lifespan ps hb) := ⟨(i - (b.1 : ℤ)).toNat, by omega⟩
    have hti : (b.1 : ℤ) + t.1 = i := by simp only [t]; omega
    rw [vineOfBirth_eq_traj_Icc ps hb t (by rw [hti]; exact hi1)
      (by rw [hti]; exact le_of_lt hi2), vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec]
    rcases lt_or_eq_of_le hi1 with hgt | hEq
    · exact traj_height_lt_on_Ioo ps hb t (by rw [hti]; exact hgt) (by rw [hti]; exact hi2)
    · rw [← hEq]
      have ht_pos : 0 < t.1 := by
        by_contra h0; have : i = (b.1 : ℤ) := by omega
        rw [← hEq, this] at h1; exact lt_irrefl _ h1
      let t0 : Fin (lifespan ps hb) := ⟨t.1 - 1, by omega⟩
      have hnext := traj_next ps hb t0.1 (by dsimp only [t0]; omega)
      have hoff := (ps.step ((b.1 : ℤ) + t0.1)).surviving_off_diag (traj ps hb t0)
        (traj_mem_dgm ps hb t0) _ hnext
      have hcont := (ps.step ((b.1 : ℤ) + t0.1)).cont_at (traj ps hb t0)
        (traj_mem_dgm ps hb t0) _ hnext
      have hteq : (⟨t0.1 + 1, by dsimp only [t0]; omega⟩ : Fin (lifespan ps hb)) = t := by
        apply Fin.ext; dsimp only [t0]; omega
      rw [hteq] at hcont
      rw [show (b.1 : ℤ) + t0.1 + 1 = i by dsimp only [t0]; omega] at hoff hcont
      rw [vertexPairCurve_eq, vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec,
        ← heightFn_unitVec, ← heightFn_unitVec] at hcont
      have h1' := congrArg Prod.fst hcont
      have h2' := congrArg Prod.snd hcont
      dsimp only at h1' h2'
      linarith

/-! ## Private Birth-Vertex Injectivity via Local-Minimum Cone Convexity -/

private theorem heightFn_sin_combo (a c b : ℝ) (z : Plane) :
    Real.sin (b - a) * heightFn (unitVec c) z =
      Real.sin (b - c) * heightFn (unitVec a) z +
        Real.sin (c - a) * heightFn (unitVec b) z := by
  simp only [heightFn_unitVec, Real.sin_sub]
  ring

private theorem heightFn_unitVec_add_pi (θ : ℝ) (z : Plane) :
    heightFn (unitVec (θ + Real.pi)) z = -heightFn (unitVec θ) z := by
  simp only [heightFn_unitVec, Real.cos_add_pi, Real.sin_add_pi]
  ring

private theorem not_localMin_between_lt_pi {K : Geometry.SimplicialComplex ℝ Plane}
    {v : K.vertices} {a c b : ℝ} (hac : a < c) (hcb : c < b) (hba : b - a < Real.pi)
    (ha : IsLocalMinAt K a v) (hb : IsLocalMinAt K b v)
    (hc : ∃ w : K.vertices, (oneSkeleton K).Adj w v ∧
      heightFn (unitVec c) w.1 < heightFn (unitVec c) v.1) : False := by
  obtain ⟨w, hadj, hcw⟩ := hc
  have h1 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hba
  have h2 : 0 < Real.sin (b - c) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.sin (c - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcombo := heightFn_sin_combo a c b (w.1 - v.1)
  have hneg : heightFn (unitVec c) (w.1 - v.1) < 0 := by rw [heightFn_sub]; linarith
  have hpos_a : 0 < heightFn (unitVec a) (w.1 - v.1) := by rw [heightFn_sub]; linarith [ha w hadj]
  have hpos_b : 0 < heightFn (unitVec b) (w.1 - v.1) := by rw [heightFn_sub]; linarith [hb w hadj]
  nlinarith

private theorem birthVertex_injective {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) {b₁ b₂ : Fin g.M}
    (hb₁ : IsBirth ps b₁) (hb₂ : IsBirth ps b₂)
    (heq : (birthPair ps hb₁).1 = (birthPair ps hb₂).1) : b₁ = b₂ := by
  by_contra hne
  wlog hlt : b₁.1 < b₂.1 generalizing b₁ b₂ hb₁ hb₂ heq hne
  · exact this hb₂ hb₁ heq.symm (Ne.symm hne) (by omega)
  set v := (birthPair ps hb₁).1
  have hlm₁ := (ps.step ((b₁.1 : ℤ) - 1)).birth_local_min (birthPair ps hb₁)
    (birthPair_mem_dgm ps hb₁) (birthPair_spec ps hb₁).2
  have hlm₂ := (ps.step ((b₂.1 : ℤ) - 1)).birth_local_min (birthPair ps hb₂)
    (birthPair_mem_dgm ps hb₂) (birthPair_spec ps hb₂).2
  rw [sub_add_cancel] at hlm₁ hlm₂
  have hv₂ : (birthPair ps hb₂).1 = v := heq.symm
  rw [hv₂] at hlm₂
  have hne1 : (b₁.1 : ℤ) ≠ (b₂.1 : ℤ) - 1 := by
    intro h1
    obtain ⟨w, hadj, hw⟩ := hlm₂.1
    rw [← h1] at hw
    linarith [hlm₁.2 w hadj]
  have hne2 : (b₂.1 : ℤ) ≠ (b₁.1 : ℤ) + (g.M : ℤ) - 1 := by
    intro h2
    obtain ⟨w, hadj, hw⟩ := hlm₁.1
    have hper : g.mid ((b₁.1 : ℤ) + (g.M : ℤ) - 1) = g.mid ((b₁.1 : ℤ) - 1) + 2 * Real.pi := by
      rw [show (b₁.1 : ℤ) + (g.M : ℤ) - 1 = ((b₁.1 : ℤ) - 1) + (g.M : ℤ) by ring, g.mid_periodic]
    have hlt2 := hlm₂.2 w hadj
    rw [h2, hper, unitVec_add_two_pi] at hlt2
    linarith
  let θ₁ := g.mid b₁.1
  let α₂ := g.mid ((b₂.1 : ℤ) - 1)
  let θ₂ := g.mid b₂.1
  let α₁' := g.mid ((b₁.1 : ℤ) + (g.M : ℤ) - 1)
  have hord1 : θ₁ < α₂ := g.mid_strictMono (by omega)
  have hord2 : α₂ < θ₂ := g.mid_strictMono (by omega)
  have hord3 : θ₂ < α₁' := g.mid_strictMono (by omega)
  have hord4 : α₁' < θ₁ + 2 * Real.pi := by
    rw [← g.mid_periodic]; exact g.mid_strictMono (by omega)
  have hlm₁_v : IsLocalMinAt K θ₁ v := hlm₁.2
  have hlm₂_v : IsLocalMinAt K θ₂ v := hlm₂.2
  rcases lt_trichotomy (θ₂ - θ₁) Real.pi with hlt_pi | heq_pi | hgt_pi
  · exact not_localMin_between_lt_pi hord1 hord2 hlt_pi hlm₁_v hlm₂_v hlm₂.1
  · obtain ⟨w, hadj, _⟩ := hlm₂.1
    have h1 := hlm₁_v w hadj
    have h2 := hlm₂_v w hadj
    have hθ2 : θ₂ = θ₁ + Real.pi := by linarith
    rw [hθ2, heightFn_unitVec_add_pi, heightFn_unitVec_add_pi] at h2
    linarith
  · have hlm₁' : IsLocalMinAt K (θ₁ + 2 * Real.pi) v := fun w hadj => by
      rw [unitVec_add_two_pi]; exact hlm₁_v w hadj
    have hnonmin₁' : ∃ w : K.vertices, (oneSkeleton K).Adj w v ∧
        heightFn (unitVec α₁') w.1 < heightFn (unitVec α₁') v.1 := by
      have hper : α₁' = g.mid ((b₁.1 : ℤ) - 1) + 2 * Real.pi := by
        simp only [α₁', show (b₁.1 : ℤ) + (g.M : ℤ) - 1 = ((b₁.1 : ℤ) - 1) + (g.M : ℤ) by ring,
          g.mid_periodic]
      rw [hper, unitVec_add_two_pi]; exact hlm₁.1
    exact not_localMin_between_lt_pi hord3 hord4 (by linarith) hlm₂_v hlm₁' hnonmin₁'

/-! ## Private Global Bijection and Multiset Match -/

private theorem exists_birth_of_mem_gridD {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ) {p : K.vertices × K.vertices}
    (hp : p ∈ gridD hfin g i) :
    ∃ (b : Fin g.M) (hb : IsBirth ps b) (t : Fin (lifespan ps hb)),
      ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat = t.1 ∧ traj ps hb t = p := by
  classical
  have hM_pos : (0 : ℤ) < (g.M : ℤ) := by have := g.hM; omega
  have hM_none := traceBwd_M_eq_none ps i hp
  have hex : ∃ n : ℕ, traceBwd ps i p n = none := ⟨g.M, hM_none⟩
  let n := Nat.find hex
  have hn_none : traceBwd ps i p n = none := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0; have h0' : n = 0 := by omega
    rw [h0', traceBwd_zero] at hn_none; cases hn_none
  have hn_le : n ≤ g.M := Nat.find_min' hex hM_none
  let s := n - 1
  have hs_lt : s < g.M := by omega
  have hs_ne : traceBwd ps i p s ≠ none := Nat.find_min hex (by omega)
  cases htr : traceBwd ps i p s with
  | none => exact absurd htr hs_ne
  | some q =>
    have hq_mem : q ∈ gridD hfin g (i - s) := traceBwd_mem ps hp htr
    have hprev_none : (ps.step (i - s - 1)).prev q = none := by
      have h1 : traceBwd ps i p (s + 1) = none := by
        have : s + 1 = n := by omega
        rwa [this]
      rw [traceBwd_succ, htr, Option.bind_some] at h1; exact h1
    let b : Fin g.M := ⟨((i - s) % (g.M : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (i - s) hM_pos; omega⟩
    let q0 : ℤ := (i - s) / (g.M : ℤ)
    have hbq : (b.1 : ℤ) + q0 * (g.M : ℤ) = i - s := by
      have hnn : 0 ≤ (i - s) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
      have h1 : (b.1 : ℤ) = (i - s) % (g.M : ℤ) := Int.toNat_of_nonneg hnn
      have h2 := Int.mul_ediv_add_emod (i - s) (g.M : ℤ)
      simp only [q0]; linarith
    have hq_mem_b : q ∈ gridD hfin g b.1 := by
      rw [← hbq, gridD_add_mul] at hq_mem; exact hq_mem
    have hprev_b : (ps.step ((b.1 : ℤ) - 1)).prev q = none := by
      rw [show i - s - 1 = ((b.1 : ℤ) - 1) + q0 * (g.M : ℤ) by omega, prev_add_mul] at hprev_none
      exact hprev_none
    have hb : IsBirth ps b := ⟨q, hq_mem_b, hprev_b⟩
    have hq_eq : q = birthPair ps hb := eq_birthPair ps hb hq_mem_b hprev_b
    have hfwd : traceFwd ps b.1 (birthPair ps hb) s = some p := by
      rw [← hq_eq, ← traceFwd_add_mul ps b.1 q0 q s, hbq]
      exact traceFwd_traceBwd ps hp htr
    have hs_lt_L : s < lifespan ps hb := by
      by_contra hge; push Not at hge
      rw [traceFwd_none_of_le ps b.1 (birthPair ps hb) hge (lifespan_spec ps hb).2.2.2] at hfwd
      cases hfwd
    have hmod_s : ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat = s := by
      have hdm := int_ediv_emod_unique (a := i - (b.1 : ℤ)) (m := g.M) (q := q0) (r := (s : ℤ))
        hM_pos (by linarith) (by omega) (by omega)
      rw [hdm.2, Int.toNat_natCast]
    have htraj : traj ps hb ⟨s, hs_lt_L⟩ = p := by
      have h1 := traceFwd_eq_some_traj ps hb ⟨s, hs_lt_L⟩
      rw [hfwd] at h1; exact (Option.some.inj h1).symm
    exact ⟨b, hb, ⟨s, hs_lt_L⟩, hmod_s, htraj⟩

private theorem traj_injective_at_index {K : Geometry.SimplicialComplex ℝ Plane}
    {hfin : K.faces.Finite} {center : Plane} {g : CritGrid K center}
    (ps : PeriodicSteps K hfin center g) (i : ℤ)
    {b₁ b₂ : Fin g.M} (hb₁ : IsBirth ps b₁) (hb₂ : IsBirth ps b₂)
    {t₁ : Fin (lifespan ps hb₁)} {t₂ : Fin (lifespan ps hb₂)}
    (ht₁ : ((i - (b₁.1 : ℤ)) % (g.M : ℤ)).toNat = t₁.1)
    (ht₂ : ((i - (b₂.1 : ℤ)) % (g.M : ℤ)).toNat = t₂.1)
    (heq : traj ps hb₁ t₁ = traj ps hb₂ t₂) : b₁ = b₂ := by
  have hM_pos : (0 : ℤ) < (g.M : ℤ) := by have := g.hM; omega
  have hback : ∀ (b : Fin g.M) (hb : IsBirth ps b) (t : Fin (lifespan ps hb)),
      ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat = t.1 →
      traceBwd ps i (traj ps hb t) t.1 = some (birthPair ps hb) ∧
        traceBwd ps i (traj ps hb t) (t.1 + 1) = none := by
    intro b hb t ht
    have hnn : 0 ≤ (i - (b.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
    let q0 : ℤ := (i - (b.1 : ℤ)) / (g.M : ℤ)
    have hi_eq : (b.1 : ℤ) + (t.1 : ℤ) + q0 * (g.M : ℤ) = i := by
      have h1 : (t.1 : ℤ) = (i - (b.1 : ℤ)) % (g.M : ℤ) := by
        rw [← ht]; exact Int.toNat_of_nonneg hnn
      have h2 := Int.mul_ediv_add_emod (i - (b.1 : ℤ)) (g.M : ℤ)
      simp only [q0]; linarith
    have h1 : traceBwd ps i (traj ps hb t) t.1 = some (birthPair ps hb) := by
      rw [← hi_eq, traceBwd_add_mul]
      exact traceBwd_traceFwd ps (birthPair_spec ps hb).1 (traceFwd_eq_some_traj ps hb t)
    have h2 : traceBwd ps i (traj ps hb t) (t.1 + 1) = none := by
      rw [← hi_eq, traceBwd_add_mul, traceBwd_succ,
        traceBwd_traceFwd ps (birthPair_spec ps hb).1 (traceFwd_eq_some_traj ps hb t),
        Option.bind_some, show (b.1 : ℤ) + (t.1 : ℤ) - (t.1 : ℤ) - 1 = (b.1 : ℤ) - 1 by ring]
      exact (birthPair_spec ps hb).2
    exact ⟨h1, h2⟩
  have hb1 := hback b₁ hb₁ t₁ ht₁
  have hb2 := hback b₂ hb₂ t₂ ht₂
  rw [heq] at hb1
  have ht_eq : t₁.1 = t₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnone := traceBwd_none_of_le ps i (traj ps hb₂ t₂) (Nat.succ_le_of_lt hlt) hb1.2
      rw [hb2.1] at hnone; cases hnone
    · have hnone := traceBwd_none_of_le ps i (traj ps hb₂ t₂) (Nat.succ_le_of_lt hgt) hb2.2
      rw [hb1.1] at hnone; cases hnone
  have hmod_eq : (i - (b₁.1 : ℤ)) % (g.M : ℤ) = (i - (b₂.1 : ℤ)) % (g.M : ℤ) := by
    have hnn1 : 0 ≤ (i - (b₁.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
    have hnn2 : 0 ≤ (i - (b₂.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
    have h1 : ((i - (b₁.1 : ℤ)) % (g.M : ℤ)).toNat = ((i - (b₂.1 : ℤ)) % (g.M : ℤ)).toNat :=
      ht₁.trans (ht_eq.trans ht₂.symm)
    rw [← Int.toNat_of_nonneg hnn1, ← Int.toNat_of_nonneg hnn2, h1]
  have hdvd : (g.M : ℤ) ∣ (b₂.1 : ℤ) - (b₁.1 : ℤ) :=
    ⟨(i - (b₁.1 : ℤ)) / (g.M : ℤ) - (i - (b₂.1 : ℤ)) / (g.M : ℤ), by
      linarith [Int.mul_ediv_add_emod (i - (b₁.1 : ℤ)) (g.M : ℤ),
        Int.mul_ediv_add_emod (i - (b₂.1 : ℤ)) (g.M : ℤ), hmod_eq]⟩
  obtain ⟨c, hc⟩ := hdvd
  have hb1_lt : (b₁.1 : ℤ) < (g.M : ℤ) := by exact_mod_cast b₁.2
  have hb2_lt : (b₂.1 : ℤ) < (g.M : ℤ) := by exact_mod_cast b₂.2
  have hc0 : c = 0 := by nlinarith
  have hval : (b₂.1 : ℤ) - (b₁.1 : ℤ) = 0 := by rw [hc, hc0, mul_zero]
  exact Fin.ext (by omega)

/-! ## Headline Theorems (Theorem 4.4 and Birth-Vertex Injection) -/

/-- **Global star-shaped vine decomposition with injective extremal birth vertices**: for any
finite star-shaped planar simplicial complex `K` in general position, there exists a finite vine
decomposition `Γ` in which every vine has a single off-diagonal excursion per `2π`-period,
together with an injective map `birthVert : Fin Γ.length → K.vertices` assigning each finite vine
to a vertex that attains a strict local minimum for some direction `θ`. -/
theorem exists_starShaped_vineDecomposition_with_births
    {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (hstar : IsStarShaped K) (hgp : InGeneralPosition K) :
    ∃ (Γ : List (ℝ → ℝ × ℝ)) (birthVert : Fin Γ.length → K.vertices),
      IsFiniteVineDecomposition K hfin Γ ∧
      (∀ γ ∈ Γ, HasSingleExcursion γ) ∧
      Function.Injective birthVert ∧
      ∀ i : Fin Γ.length, ∃ θ : ℝ, IsLocalMinAt K θ (birthVert i) := by
  classical
  obtain ⟨center, hcenter, hsc⟩ := isStarShaped_iff.mp hstar
  obtain ⟨g⟩ := exists_critGrid hfin center
  obtain ⟨ps⟩ := exists_periodicSteps hfin hgp hcenter hsc g
  have hM_pos : (0 : ℤ) < (g.M : ℤ) := by have := g.hM; omega
  let births : List (Fin g.M) := (List.finRange g.M).filter fun b => decide (IsBirth ps b)
  have hbirths_nodup : births.Nodup := (List.nodup_finRange g.M).filter _
  have hmem_births : ∀ b : Fin g.M, b ∈ births ↔ IsBirth ps b := fun b => by simp [births]
  let mkVine : Fin g.M → (ℝ → ℝ × ℝ) := fun b =>
    if hb : IsBirth ps b then vineOfBirth ps hb else fun _ => (0, 0)
  let Γ : List (ℝ → ℝ × ℝ) := births.map mkVine
  have hΓ_len : Γ.length = births.length := List.length_map _
  let birthVert : Fin Γ.length → K.vertices := fun i =>
    let b := births[i.1]'(by rw [← hΓ_len]; exact i.2)
    have hb : IsBirth ps b := (hmem_births b).mp (List.getElem_mem _)
    (birthPair ps hb).1
  refine ⟨Γ, birthVert, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hγ
    have hb := (hmem_births b).mp hb_mem
    simp only [mkVine, hb, ↓reduceDIte]
    exact continuous_vineOfBirth ps hb
  · intro γ hγ θ
    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hγ
    have hb := (hmem_births b).mp hb_mem
    simp only [mkVine, hb, ↓reduceDIte]
    exact vineOfBirth_periodic ps hb θ
  · intro γ hγ θ
    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hγ
    have hb := (hmem_births b).mp hb_mem
    simp only [mkVine, hb, ↓reduceDIte]
    exact vineOfBirth_le ps hb θ
  · intro θ
    dsimp only
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    obtain ⟨i, hi1, hi2⟩ := g.exists_interval θ
    have hmap_Γ : Γ.map (fun γ => γ θ) = births.map (fun b => mkVine b θ) := by
      simp only [Γ, List.map_map]; rfl
    rw [hmap_Γ, List.filter_map]
    rcases lt_or_eq_of_le hi1 with hgt | rfl
    · have hgen_θ : IsGenericAngle K θ := (g.reg_Ioo i θ ⟨hgt, hi2⟩).isGeneric
      have hord_eq : genericOrder K hfin θ = genericOrder K hfin (g.mid i) := by
        refine genericOrder_eq_of_same_lt hfin hgen_θ (g.mid_reg i).isGeneric fun u v => ?_
        rcases le_total θ (g.mid i) with hle | hle
        · exact same_lt_on_generic_Icc hle (fun s hs => (g.reg_Ioo i s
            ⟨hgt.trans_le hs.1, hs.2.trans_lt (g.mid_lt_crit i)⟩).isGeneric) u v
        · exact (same_lt_on_generic_Icc hle (fun s hs => (g.reg_Ioo i s
            ⟨(g.crit_lt_mid i).trans_le hs.1, hs.2.trans_lt hi2⟩).isGeneric) u v).symm
      have hpht := pht_perm_genericOrder hfin hgen_θ
      dsimp only at hpht
      rw [hord_eq, ← gridD_eq hfin g i] at hpht
      let active := births.filter ((fun q : ℝ × ℝ => decide (q.1 < q.2)) ∘ fun b => mkVine b θ)
      have hdecomp : ∀ (b : Fin g.M),
          let r := ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat
          let q0 := (i - (b.1 : ℤ)) / (g.M : ℤ)
          r < g.M ∧ (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i := fun b => by
        have hnn : 0 ≤ (i - (b.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
        have hlt := Int.emod_lt_of_pos (i - (b.1 : ℤ)) hM_pos
        have h1 : (((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat : ℤ) = (i - (b.1 : ℤ)) % (g.M : ℤ) :=
          Int.toNat_of_nonneg hnn
        have h2 := Int.mul_ediv_add_emod (i - (b.1 : ℤ)) (g.M : ℤ)
        exact ⟨by omega, by linarith⟩
      have hactive_iff : ∀ b : Fin g.M, b ∈ active ↔
          ∃ (hb : IsBirth ps b), ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb := by
        intro b
        simp only [active, List.mem_filter, Function.comp_apply, decide_eq_true_eq, hmem_births]
        obtain ⟨hr_lt, hi_eq⟩ := hdecomp b
        let r : ℕ := ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat
        let q0 : ℤ := (i - (b.1 : ℤ)) / (g.M : ℤ)
        have hi_eq' : (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i := hi_eq
        have hlo : g.crit ((b.1 : ℤ) + r) < θ - (q0 : ℝ) * (2 * Real.pi) := by
          have h1 : g.crit i = g.crit ((b.1 : ℤ) + r) + (q0 : ℝ) * (2 * Real.pi) := by
            rw [← g.crit_add_mul, hi_eq']
          linarith
        have hhi : θ - (q0 : ℝ) * (2 * Real.pi) < g.crit ((b.1 : ℤ) + r + 1) := by
          have h2 : g.crit (i + 1) = g.crit ((b.1 : ℤ) + r + 1) + (q0 : ℝ) * (2 * Real.pi) := by
            rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q0 * (g.M : ℤ) = i + 1 by linarith]
          linarith
        constructor
        · rintro ⟨hb, hlt⟩
          simp only [mkVine, hb, ↓reduceDIte] at hlt
          refine ⟨hb, ?_⟩
          have hshift := vineOfBirth_add_int_mul ps hb (θ - (q0 : ℝ) * (2 * Real.pi)) q0
          simp only [sub_add_cancel] at hshift
          rw [hshift] at hlt
          by_contra hge; push Not at hge
          have hgeL : g.crit ((b.1 : ℤ) + lifespan ps hb) ≤ θ - (q0 : ℝ) * (2 * Real.pi) :=
            (g.crit_strictMono.monotone (by omega)).trans (le_of_lt hlo)
          have hleM : θ - (q0 : ℝ) * (2 * Real.pi) ≤ g.crit ((b.1 : ℤ) + g.M) :=
            (le_of_lt hhi).trans (g.crit_strictMono.monotone (by omega))
          rw [vineOfBirth_eq_diag_Icc ps hb hgeL hleM] at hlt
          exact lt_irrefl _ hlt
        · rintro ⟨hb, hrl⟩
          refine ⟨hb, ?_⟩
          simp only [mkVine, hb, ↓reduceDIte]
          have hshift := vineOfBirth_add_int_mul ps hb (θ - (q0 : ℝ) * (2 * Real.pi)) q0
          simp only [sub_add_cancel] at hshift
          rw [hshift, vineOfBirth_eq_traj_Icc ps hb ⟨r, hrl⟩ (le_of_lt hlo) (le_of_lt hhi),
            vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec]
          exact traj_height_lt_on_Ioo ps hb ⟨r, hrl⟩ hlo hhi
      let toPair : Fin g.M → K.vertices × K.vertices := fun b =>
        if h : ∃ (hb : IsBirth ps b), ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb then
          traj ps h.1 ⟨((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat, h.2⟩
        else (Classical.choice hstar.vertices_nonempty.to_subtype,
          Classical.choice hstar.vertices_nonempty.to_subtype)
      have hactive_eval : active.map (fun b => mkVine b θ) =
          (active.map toPair).map (fun p => vertexPairCurve p.1.1 p.2.1 θ) := by
        rw [List.map_map]
        refine List.map_congr_left fun b hb_act => ?_
        obtain ⟨hb, hrl⟩ := (hactive_iff b).mp hb_act
        have hto : toPair b = traj ps hb ⟨((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat, hrl⟩ := by
          dsimp only [toPair]; split_ifs with h'
          · rfl
          · exact absurd ⟨hb, hrl⟩ h'
        simp only [Function.comp_apply, hto, mkVine, hb, ↓reduceDIte]
        obtain ⟨_, hi_eq⟩ := hdecomp b
        let r : ℕ := ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat
        let q0 : ℤ := (i - (b.1 : ℤ)) / (g.M : ℤ)
        have hi_eq' : (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i := hi_eq
        have hshift := vineOfBirth_add_int_mul ps hb (θ - (q0 : ℝ) * (2 * Real.pi)) q0
        simp only [sub_add_cancel] at hshift
        rw [hshift]
        have hlo : g.crit ((b.1 : ℤ) + r) < θ - (q0 : ℝ) * (2 * Real.pi) := by
          have h1 : g.crit i = g.crit ((b.1 : ℤ) + r) + (q0 : ℝ) * (2 * Real.pi) := by
            rw [← g.crit_add_mul, hi_eq']
          linarith
        have hhi : θ - (q0 : ℝ) * (2 * Real.pi) < g.crit ((b.1 : ℤ) + r + 1) := by
          have h2 : g.crit (i + 1) = g.crit ((b.1 : ℤ) + r + 1) + (q0 : ℝ) * (2 * Real.pi) := by
            rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q0 * (g.M : ℤ) = i + 1 by linarith]
          linarith
        rw [vineOfBirth_eq_traj_Icc ps hb ⟨r, hrl⟩ (le_of_lt hlo) (le_of_lt hhi)]
        have hv := vertexPairCurve_add_int_mul_two_pi (traj ps hb ⟨r, hrl⟩).1.1
          (traj ps hb ⟨r, hrl⟩).2.1 (θ - (q0 : ℝ) * (2 * Real.pi)) q0
        simpa only [sub_add_cancel] using hv.symm
      have hperm_pairs : (active.map toPair).Perm (gridD hfin g i) := by
        refine (List.perm_ext_iff_of_nodup ?_ (gridD_nodup hfin g i)).mpr fun p => ?_
        · refine (hbirths_nodup.filter _).map_on fun b₁ hb₁ b₂ hb₂ heq => ?_
          obtain ⟨h1, hr1⟩ := (hactive_iff b₁).mp hb₁
          obtain ⟨h2, hr2⟩ := (hactive_iff b₂).mp hb₂
          simp only [toPair, show ∃ hb, ((i - (b₁.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb from
            ⟨h1, hr1⟩, show ∃ hb, ((i - (b₂.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb from
            ⟨h2, hr2⟩, ↓reduceDIte] at heq
          exact traj_injective_at_index ps i h1 h2 rfl rfl heq
        · constructor
          · intro hp
            obtain ⟨b, hb_act, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hb, hrl⟩ := (hactive_iff b).mp hb_act
            simp only [toPair, show ∃ hb',
              ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb' from
              ⟨hb, hrl⟩, ↓reduceDIte]
            obtain ⟨_, hi_eq⟩ := hdecomp b
            have hm := traj_mem ps hb ⟨((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat, hrl⟩
            rw [← gridD_add_mul hfin g _ ((i - (b.1 : ℤ)) / (g.M : ℤ)), hi_eq] at hm
            exact hm
          · intro hp
            obtain ⟨b, hb, t, ht, htraj⟩ := exists_birth_of_mem_gridD ps i hp
            refine List.mem_map.mpr ⟨b, (hactive_iff b).mpr ⟨hb, ht ▸ t.2⟩, ?_⟩
            simp only [toPair, show ∃ hb',
              ((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat < lifespan ps hb' from
              ⟨hb, ht ▸ t.2⟩, ↓reduceDIte]
            have hteq : (⟨((i - (b.1 : ℤ)) % (g.M : ℤ)).toNat, ht ▸ t.2⟩ :
                Fin (lifespan ps hb)) = t :=
              Fin.ext ht
            rw [hteq, htraj]
      rw [hactive_eval]
      exact (hperm_pairs.map _).trans hpht
    · have hgen_prev : IsGenericAngle K (g.mid (i - 1)) := (g.mid_reg (i - 1)).isGeneric
      have hle_crit : ∀ u v : K.vertices,
          heightFn (unitVec (g.mid (i - 1))) u.1 < heightFn (unitVec (g.mid (i - 1))) v.1 →
          heightFn (unitVec (g.crit i)) u.1 ≤ heightFn (unitVec (g.crit i)) v.1 := fun _ _ hlt =>
        height_le_at_crit_of_lt_left (show g.mid (i - 1) < g.crit i by
          simpa using g.mid_lt_crit (i - 1))
          (fun s hs => (g.reg_Ioo (i - 1) s ⟨(g.crit_lt_mid (i - 1)).trans_le hs.1,
            by simpa using hs.2⟩).isGeneric) hlt
      have hpht := pht_perm_filter_of_le hfin hgen_prev hle_crit
      dsimp only at hpht
      rw [List.filter_map, ← gridD_eq hfin g (i - 1)] at hpht
      let active := births.filter ((fun q : ℝ × ℝ => decide (q.1 < q.2)) ∘
        fun b => mkVine b (g.crit i))
      let survD := (gridD hfin g (i - 1)).filter ((fun q : ℝ × ℝ => decide (q.1 < q.2)) ∘
        fun p => vertexPairCurve p.1.1 p.2.1 (g.crit i))
      have hdecomp : ∀ (b : Fin g.M),
          let r := ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat
          let q0 := (i - 1 - (b.1 : ℤ)) / (g.M : ℤ)
          r < g.M ∧ (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i - 1 := fun b => by
        have hnn : 0 ≤ (i - 1 - (b.1 : ℤ)) % (g.M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_pos)
        have hlt := Int.emod_lt_of_pos (i - 1 - (b.1 : ℤ)) hM_pos
        have h1 : (((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat : ℤ) =
            (i - 1 - (b.1 : ℤ)) % (g.M : ℤ) := Int.toNat_of_nonneg hnn
        have h2 := Int.mul_ediv_add_emod (i - 1 - (b.1 : ℤ)) (g.M : ℤ)
        exact ⟨by omega, by linarith⟩
      have hactive_iff : ∀ b : Fin g.M, b ∈ active ↔
          ∃ (hb : IsBirth ps b),
            ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat + 1 < lifespan ps hb := by
        intro b
        simp only [active, List.mem_filter, Function.comp_apply, decide_eq_true_eq, hmem_births]
        obtain ⟨hr_lt, hi_eq⟩ := hdecomp b
        let r : ℕ := ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat
        let q0 : ℤ := (i - 1 - (b.1 : ℤ)) / (g.M : ℤ)
        have hi_eq' : (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i - 1 := hi_eq
        have hcrit_eq : g.crit i = g.crit ((b.1 : ℤ) + r + 1) + (q0 : ℝ) * (2 * Real.pi) := by
          rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q0 * (g.M : ℤ) = i by linarith]
        constructor
        · rintro ⟨hb, hlt⟩
          simp only [mkVine, hb, ↓reduceDIte] at hlt
          refine ⟨hb, ?_⟩
          rw [hcrit_eq, vineOfBirth_add_int_mul] at hlt
          by_contra hge; push Not at hge
          have hgeL : g.crit ((b.1 : ℤ) + lifespan ps hb) ≤ g.crit ((b.1 : ℤ) + r + 1) :=
            g.crit_strictMono.monotone (by omega)
          have hleM : g.crit ((b.1 : ℤ) + r + 1) ≤ g.crit ((b.1 : ℤ) + g.M) :=
            g.crit_strictMono.monotone (by omega)
          rw [vineOfBirth_eq_diag_Icc ps hb hgeL hleM] at hlt
          exact lt_irrefl _ hlt
        · rintro ⟨hb, hr1⟩
          refine ⟨hb, ?_⟩
          simp only [mkVine, hb, ↓reduceDIte]
          rw [hcrit_eq, vineOfBirth_add_int_mul,
            vineOfBirth_eq_traj_Icc ps hb ⟨r, by omega⟩
              (le_of_lt (g.crit_strictMono (by omega))) le_rfl,
            vertexPairCurve_eq, ← heightFn_unitVec, ← heightFn_unitVec]
          exact (ps.step ((b.1 : ℤ) + r)).surviving_off_diag (traj ps hb ⟨r, by omega⟩)
            (traj_mem_dgm ps hb _) _ (traj_next ps hb r hr1)
      let toPair : Fin g.M → K.vertices × K.vertices := fun b =>
        if h : ∃ (hb : IsBirth ps b),
            ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat + 1 < lifespan ps hb then
          traj ps h.1 ⟨((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat, by have := h.2; omega⟩
        else (Classical.choice hstar.vertices_nonempty.to_subtype,
          Classical.choice hstar.vertices_nonempty.to_subtype)
      have hactive_eval : active.map (fun b => mkVine b (g.crit i)) =
          (active.map toPair).map (fun p => vertexPairCurve p.1.1 p.2.1 (g.crit i)) := by
        rw [List.map_map]
        refine List.map_congr_left fun b hb_act => ?_
        obtain ⟨hb, hr1⟩ := (hactive_iff b).mp hb_act
        have hto : toPair b = traj ps hb
            ⟨((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat, by omega⟩ := by
          dsimp only [toPair]; split_ifs with h'
          · rfl
          · exact absurd ⟨hb, hr1⟩ h'
        simp only [Function.comp_apply, hto, mkVine, hb, ↓reduceDIte]
        obtain ⟨_, hi_eq⟩ := hdecomp b
        let r : ℕ := ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat
        let q0 : ℤ := (i - 1 - (b.1 : ℤ)) / (g.M : ℤ)
        have hi_eq' : (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i - 1 := hi_eq
        have hcrit_eq : g.crit i = g.crit ((b.1 : ℤ) + r + 1) + (q0 : ℝ) * (2 * Real.pi) := by
          rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q0 * (g.M : ℤ) = i by linarith]
        rw [hcrit_eq, vineOfBirth_add_int_mul,
          vineOfBirth_eq_traj_Icc ps hb ⟨r, by omega⟩
            (le_of_lt (g.crit_strictMono (by omega))) le_rfl,
          vertexPairCurve_add_int_mul_two_pi]
      have hperm_pairs : (active.map toPair).Perm survD := by
        refine (List.perm_ext_iff_of_nodup ?_ ((gridD_nodup hfin g (i - 1)).filter _)).mpr
          fun p => ?_
        · refine (hbirths_nodup.filter _).map_on fun b₁ hb₁ b₂ hb₂ heq => ?_
          obtain ⟨h1, hr1⟩ := (hactive_iff b₁).mp hb₁
          obtain ⟨h2, hr2⟩ := (hactive_iff b₂).mp hb₂
          simp only [toPair, show ∃ hb, ((i - 1 - (b₁.1 : ℤ)) % (g.M : ℤ)).toNat + 1 <
            lifespan ps hb from ⟨h1, hr1⟩, show ∃ hb, ((i - 1 - (b₂.1 : ℤ)) % (g.M : ℤ)).toNat + 1 <
            lifespan ps hb from ⟨h2, hr2⟩, ↓reduceDIte] at heq
          exact traj_injective_at_index ps (i - 1) h1 h2 rfl rfl heq
        · constructor
          · intro hp
            obtain ⟨b, hb_act, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hb, hr1⟩ := (hactive_iff b).mp hb_act
            simp only [toPair, show ∃ hb', ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat + 1 <
              lifespan ps hb' from ⟨hb, hr1⟩, ↓reduceDIte]
            obtain ⟨_, hi_eq⟩ := hdecomp b
            let r : ℕ := ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat
            let q0 : ℤ := (i - 1 - (b.1 : ℤ)) / (g.M : ℤ)
            have hi_eq' : (b.1 : ℤ) + (r : ℤ) + q0 * (g.M : ℤ) = i - 1 := hi_eq
            refine List.mem_filter.mpr ⟨?_, ?_⟩
            · have hm := traj_mem ps hb ⟨r, by omega⟩
              rw [← gridD_add_mul hfin g _ q0, hi_eq'] at hm
              exact hm
            · simp only [Function.comp_apply, decide_eq_true_eq, vertexPairCurve_eq,
                ← heightFn_unitVec]
              have hcrit_eq : g.crit i = g.crit ((b.1 : ℤ) + r + 1) + (q0 : ℝ) * (2 * Real.pi) := by
                rw [← g.crit_add_mul, show (b.1 : ℤ) + r + 1 + q0 * (g.M : ℤ) = i by linarith]
              rw [hcrit_eq, unitVec_add_int_mul_two_pi]
              exact (ps.step ((b.1 : ℤ) + r)).surviving_off_diag (traj ps hb ⟨r, by omega⟩)
                (traj_mem_dgm ps hb _) _ (traj_next ps hb r hr1)
          · intro hp
            obtain ⟨hp_mem, hp_lt⟩ := List.mem_filter.mp hp
            simp only [Function.comp_apply, decide_eq_true_eq, vertexPairCurve_eq,
              ← heightFn_unitVec] at hp_lt
            obtain ⟨b, hb, t, ht, htraj⟩ := exists_birth_of_mem_gridD ps (i - 1) hp_mem
            have ht1_lt : t.1 + 1 < lifespan ps hb := by
              by_contra hge
              have hteq : t = ⟨lifespan ps hb - 1, by have := (lifespan_spec ps hb).1; omega⟩ := by
                apply Fin.ext; dsimp; omega
              have hd := (ps.step ((b.1 : ℤ) + ((lifespan ps hb - 1 : ℕ) : ℤ))).death_on_diag
                (traj ps hb ⟨lifespan ps hb - 1, by have := (lifespan_spec ps hb).1; omega⟩)
                (traj_mem_dgm ps hb _) (traj_last_death ps hb)
              obtain ⟨_, hi_eq⟩ := hdecomp b
              let q0 : ℤ := (i - 1 - (b.1 : ℤ)) / (g.M : ℤ)
              have hi_eq' : (b.1 : ℤ) + (t.1 : ℤ) + q0 * (g.M : ℤ) = i - 1 := by
                rw [← ht]; exact hi_eq
              have hcrit_eq : g.crit i =
                  g.crit ((b.1 : ℤ) + ((lifespan ps hb - 1 : ℕ) : ℤ) + 1) +
                    (q0 : ℝ) * (2 * Real.pi) := by
                rw [← g.crit_add_mul]
                have hteq_val : t.1 = lifespan ps hb - 1 := congrArg Fin.val hteq
                have hteq_z : (t.1 : ℤ) = ((lifespan ps hb - 1 : ℕ) : ℤ) := by
                  exact_mod_cast hteq_val
                congr 1; linarith
              rw [hcrit_eq, unitVec_add_int_mul_two_pi, ← htraj, hteq] at hp_lt
              linarith
            refine List.mem_map.mpr ⟨b, (hactive_iff b).mpr ⟨hb, ht.symm ▸ ht1_lt⟩, ?_⟩
            simp only [toPair, show ∃ hb', ((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat + 1 <
              lifespan ps hb' from ⟨hb, ht.symm ▸ ht1_lt⟩, ↓reduceDIte]
            have hteq : (⟨((i - 1 - (b.1 : ℤ)) % (g.M : ℤ)).toNat, by omega⟩ :
                Fin (lifespan ps hb)) = t := Fin.ext ht
            rw [hteq, htraj]
      rw [hactive_eval]
      exact (hperm_pairs.map _).trans hpht
  · intro γ hγ
    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hγ
    have hb := (hmem_births b).mp hb_mem
    simp only [mkVine, hb, ↓reduceDIte]
    exact vineOfBirth_hasSingleExcursion ps hb
  · intro i₁ i₂ heq
    have hb₁ : IsBirth ps (births[i₁.1]'(by rw [← hΓ_len]; exact i₁.2)) :=
      (hmem_births _).mp (List.getElem_mem _)
    have hb₂ : IsBirth ps (births[i₂.1]'(by rw [← hΓ_len]; exact i₂.2)) :=
      (hmem_births _).mp (List.getElem_mem _)
    have hbeq : births[i₁.1]'(by rw [← hΓ_len]; exact i₁.2) =
        births[i₂.1]'(by rw [← hΓ_len]; exact i₂.2) :=
      birthVertex_injective ps hb₁ hb₂ heq
    have hfin_eq := (List.nodup_iff_injective_getElem.mp hbirths_nodup)
      (show births[(⟨i₁.1, by rw [← hΓ_len]; exact i₁.2⟩ : Fin births.length)] =
        births[(⟨i₂.1, by rw [← hΓ_len]; exact i₂.2⟩ : Fin births.length)] from hbeq)
    exact Fin.ext (congrArg (Fin.val : Fin births.length → ℕ) hfin_eq)
  · intro i
    let b := births[i.1]'(by rw [← hΓ_len]; exact i.2)
    have hb : IsBirth ps b := (hmem_births b).mp (List.getElem_mem _)
    have hlm := (ps.step ((b.1 : ℤ) - 1)).birth_local_min (birthPair ps hb)
      (birthPair_mem_dgm ps hb) (birthPair_spec ps hb).2
    rw [sub_add_cancel] at hlm
    exact ⟨g.mid b.1, hlm.2⟩

/-- **Theorem 4.4 (`[Arya2024]`, `main.tex` L833–L836)**: for any finite star-shaped planar
simplicial complex `K` whose vertices are in general position, the 0-dimensional persistent
homology transform `pht K hfin` has trivial geometric monodromy. -/
theorem starShaped_hasTrivialGeometricMonodromy
    {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (hstar : IsStarShaped K) (hgp : InGeneralPosition K) :
    HasTrivialGeometricMonodromy K hfin := by
  obtain ⟨Γ, _, hdec, hexc, _, _⟩ :=
    exists_starShaped_vineDecomposition_with_births hfin hstar hgp
  exact ⟨Γ, hdec, hexc⟩

end Papers.arxiv_2505_04048

end
