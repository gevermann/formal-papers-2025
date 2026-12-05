module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.HorocycleFlow

import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Convergence in `T¹Σ`, Geodesic Re-Entry, and Recurrence Criteria

This module formalizes Bellis's horocyclic convergence characterization in the unit tangent
bundle `T¹Σ = Γ \ PSL(2, ℝ)` together with the geodesic re-entry and recurrence criteria from
Masseye Gaye and Amadou Sy, *R\'ecurrence ou non minimalit\'e des adh\'erences des orbites
irr\'eguli\`eres du flot horocyclique de finesse infinie* (`arXiv:2512.13519v2`, `Minimality.tex`,
Section 2.5).

## Main declarations

* `Papers.arxiv_2512_13519.mem_closure_horocycleOrbit_iff`: convergence criterion in `T¹Σ`
  characterizing membership in `closure (horocycleOrbit Γ u)` via boundary limits and the
  Busemann cocycle (Proposition 2.4).
* `Papers.arxiv_2512_13519.geodesicReentrySet`,
  `Papers.arxiv_2512_13519.geodesicReentrySet_def`,
  `Papers.arxiv_2512_13519.mem_geodesicReentrySet_iff`,
  `Papers.arxiv_2512_13519.not_isHorocycleMinimal_closure_of_reentry_ne`: the geodesic re-entry
  set `T_u = {t ∈ ℝ \ {0} | g_t(u) ∈ closure (h_ℝ(u))}` and its Busemann characterization
  (Corollary 2.5).
* `Papers.arxiv_2512_13519.isRecurrentHorocycleOrbit_iff_geodesicLine`,
  `Papers.arxiv_2512_13519.isRecurrentHorocycleOrbit_iff`: recurrence of `h_ℝ(u)` via
  injective sequences in `Γ` (Corollary 2.6).

## Source correspondence

* `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 2.5, Proposition 2.4: `mem_closure_horocycleOrbit_iff`.
  - Section 2.5, Corollary 2.5 and Section 1: `geodesicReentrySet`, `mem_geodesicReentrySet_iff`,
    `not_isHorocycleMinimal_closure_of_reentry_ne`.
  - Section 2.5, Corollary 2.6: `isRecurrentHorocycleOrbit_iff_geodesicLine`,
    `isRecurrentHorocycleOrbit_iff`.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-! ### Convergence in `T¹Σ` — Proposition 2.4 (`mem_closure_horocycleOrbit_iff`) -/

/-- **Convergence in `T¹Σ` (Proposition 2.4)**: for `u, v : UnitTangentSurface Γ` with lifts
`ũ, ṽ : PSL(2, ℝ)`, `v` lies in the closure of `horocycleOrbit Γ u` if and only if there exists
a sequence `(γ_n)` in `Γ` such that `γ_n • (ũ • ∞) → ṽ • ∞` and
`B_{ũ • ∞}(γ_n⁻¹ • i, geodesicLine ũ 0) → B_{ṽ • ∞}(i, geodesicLine ṽ 0)`. -/
theorem mem_closure_horocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ))
    {u v : UnitTangentSurface Γ} {gu gv : PSL(2, ℝ)}
    (hu : unitTangentProj Γ gu = u) (hv : unitTangentProj Γ gv = v) :
    v ∈ closure (horocycleOrbit Γ u) ↔
      ∃ γ : ℕ → Γ,
        Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
          (𝓝 (gv • (∞ : OnePoint ℝ))) ∧
        Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine gu 0)) atTop
          (𝓝 (busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0))) := by
  subst hu hv
  have := secondCountableTopology_psl2r
  have := (isOpenQuotientMap_unitTangentProj Γ).secondCountableTopology
  have := continuousSMul_psl_onePoint
  refine ⟨?_, ?_⟩
  · intro hv_cl
    rw [mem_closure_iff_seq_limit] at hv_cl
    obtain ⟨w, hw_mem, hw_lim⟩ := hv_cl
    choose s hs using hw_mem
    obtain ⟨g, hg_proj, hg_lim⟩ := exists_lift_tendsto Γ hw_lim
    have hg_eq (n : ℕ) : ∃ γ : Γ, (γ : PSL(2, ℝ)) * horocycleFlow (s n) gu = g n := by
      rw [← unitTangentProj_eq_iff, hg_proj n, ← hs n]
      rfl
    choose γ hγ using hg_eq
    refine ⟨γ, ?_, ?_⟩
    · have h1 : Tendsto (fun n ↦ g n • (∞ : OnePoint ℝ)) atTop (𝓝 (gv • (∞ : OnePoint ℝ))) :=
        hg_lim.smul tendsto_const_nhds
      refine h1.congr fun n ↦ ?_
      rw [← hγ n, mul_smul, horocycleFlow_smul_infty]
    · have hcont := continuous_busemannCocycle_geodesicLine_zero.tendsto gv |>.comp hg_lim
      refine hcont.congr fun n ↦ ?_
      have h1 : geodesicLine (g n) 0 =
          (γ n : PSL(2, ℝ)) • geodesicLine (horocycleFlow (s n) gu) 0 := by
        rw [geodesicLine_zero, geodesicLine_zero, ← hγ n, mul_smul]
      have h2 : UpperHalfPlane.I = (γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
        (smul_inv_smul _ _).symm
      have h3 : g n • (∞ : OnePoint ℝ) = (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)) := by
        rw [← hγ n, mul_smul, horocycleFlow_smul_infty]
      dsimp only [Function.comp_apply]
      rw [h3, h1]
      conv_lhs => rw [h2]
      rw [busemannCocycle_smul,
        ← busemannCocycle_add (gu • ∞) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          (geodesicLine (horocycleFlow (s n) gu) 0) (geodesicLine gu 0),
        busemannCocycle_horocycleFlow, add_zero]
  · rintro ⟨γ, h_inf, h_bus⟩
    obtain ⟨s', hprod_lim⟩ := exists_horocycleFlow_mul_tendsto Γ gu gv γ h_inf h_bus
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n ↦ surfaceHorocycleFlow Γ (s' n) (unitTangentProj Γ gu),
      fun n ↦ ⟨s' n, rfl⟩, ?_⟩
    have hproj_lim := ((continuous_unitTangentProj Γ).tendsto gv).comp hprod_lim
    refine hproj_lim.congr fun n ↦ ?_
    simp [surfaceHorocycleFlow_unitTangentProj]

/-! ### Geodesic Re-entry and Recurrence — Corollaries 2.5 and 2.6 -/

/-- The geodesic re-entry set `T_u = {t ∈ ℝ \ {0} | g_t(u) ∈ closure (h_ℝ(u))}` of a unit tangent
vector `u ∈ UnitTangentSurface Γ` (Section 1 and Corollary 2.5). -/
@[expose] def geodesicReentrySet (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) : Set ℝ :=
  {t : ℝ | t ≠ 0 ∧ surfaceGeodesicFlow Γ t u ∈ closure (horocycleOrbit Γ u)}

/-- Unfolding equation for `geodesicReentrySet`. -/
theorem geodesicReentrySet_def (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    geodesicReentrySet Γ u =
      {t : ℝ | t ≠ 0 ∧ surfaceGeodesicFlow Γ t u ∈ closure (horocycleOrbit Γ u)} :=
  rfl

/-- **Geodesic re-entry criterion (Corollary 2.5)**: for `u = unitTangentProj Γ gu`,
a nonzero real number `t` belongs to `geodesicReentrySet Γ u` if and only if there exist `α ∈ Γ`
and a sequence `(γ_n)` in `Γ` such that `γ_n • (gu • ∞) → α • (gu • ∞)` and
`B_{gu • ∞}(γ_n⁻¹ • i, α⁻¹ • i) → t`. -/
theorem mem_geodesicReentrySet_iff (Γ : Subgroup PSL(2, ℝ))
    {u : UnitTangentSurface Γ} {gu : PSL(2, ℝ)} (hu : unitTangentProj Γ gu = u) (t : ℝ) :
    t ∈ geodesicReentrySet Γ u ↔
      t ≠ 0 ∧ ∃ (α : Γ) (γ : ℕ → Γ),
        Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
          (𝓝 ((α : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))) ∧
        Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I))
          atTop (𝓝 t) := by
  subst hu
  have := continuousSMul_psl_onePoint
  refine and_congr_right fun _ ↦ ?_
  rw [surfaceGeodesicFlow_unitTangentProj,
    mem_closure_horocycleOrbit_iff Γ rfl (rfl : unitTangentProj Γ (geodesicFlow t gu) = _)]
  simp only [geodesicFlow_smul_infty, geodesicLine_geodesicFlow_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, h_inf, h_bus⟩
    refine ⟨1, γ, by simpa using h_inf, ?_⟩
    have htarget : busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu t) =
        busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0) + t := by
      rw [← busemannCocycle_add _ _ (geodesicLine gu 0), busemannCocycle_geodesicLine]
    rw [htarget] at h_bus
    have hdiff := h_bus.sub_const
      (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))
    simp only [add_sub_cancel_left] at hdiff
    refine hdiff.congr fun n ↦ ?_
    simp only [OneMemClass.coe_one, inv_one, one_smul]
    have hadd := busemannCocycle_add (gu • (∞ : OnePoint ℝ))
      ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine gu 0)
    linarith
  · rintro ⟨α, γ, h_inf, h_bus⟩
    refine ⟨fun n ↦ α⁻¹ * γ n, ?_, ?_⟩
    · have h1 : Tendsto (fun n ↦ (α : PSL(2, ℝ))⁻¹ • ((γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))))
          atTop (𝓝 ((α : PSL(2, ℝ))⁻¹ • ((α : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))))) :=
        h_inf.const_smul _
      rw [inv_smul_smul] at h1
      refine h1.congr fun n ↦ ?_
      simp [mul_smul]
    · have hterm1 : Tendsto (fun n ↦
          busemannCocycle ((γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))
            ((α : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I)
          atTop (𝓝 (busemannCocycle ((α : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))
            ((α : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I)) :=
        ((continuous_busemannCocycle_left _ _).tendsto _).comp h_inf
      have hterm1_lim :
          busemannCocycle ((α : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))
            ((α : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I =
          busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I
            ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) := by
        have hI : UpperHalfPlane.I = (α : PSL(2, ℝ)) • ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
          (smul_inv_smul _ _).symm
        conv_lhs => arg 3; rw [hI]
        exact busemannCocycle_smul _ _ _ _
      rw [hterm1_lim] at hterm1
      have hsum := (hterm1.add h_bus).add_const
        (busemannCocycle (gu • (∞ : OnePoint ℝ)) ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          (geodesicLine gu 0))
      have hlim_eq :
          busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I
              ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) + t +
            busemannCocycle (gu • (∞ : OnePoint ℝ)) ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
              (geodesicLine gu 0) =
          busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu t) := by
        rw [← busemannCocycle_add (gu • ∞) UpperHalfPlane.I (geodesicLine gu 0) (geodesicLine gu t),
          busemannCocycle_geodesicLine]
        have hadd := busemannCocycle_add (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I
          ((α : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine gu 0)
        linarith
      rw [hlim_eq] at hsum
      refine hsum.congr fun n ↦ ?_
      have hsmul_γ :
          busemannCocycle ((γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)))
            ((α : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I =
          busemannCocycle (gu • (∞ : OnePoint ℝ))
            ((γ n : PSL(2, ℝ))⁻¹ • ((α : PSL(2, ℝ)) • UpperHalfPlane.I))
            ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) := by
        have hI : UpperHalfPlane.I = (γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
          (smul_inv_smul _ _).symm
        have haI : (α : PSL(2, ℝ)) • UpperHalfPlane.I =
            (γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • ((α : PSL(2, ℝ)) • UpperHalfPlane.I)) :=
          (smul_inv_smul _ _).symm
        conv_lhs => arg 2; rw [haI]
        conv_lhs => arg 3; rw [hI]
        exact busemannCocycle_smul _ _ _ _
      rw [hsmul_γ, busemannCocycle_add, busemannCocycle_add]
      simp [mul_smul]

/-- **Non-minimality from distinct geodesic re-entry closure (Corollary 2.5)**: if `g_t(u)` lies
in `closure (h_ℝ(u))` and `closure (h_ℝ(g_t(u))) ≠ closure (h_ℝ(u))`, then `closure (h_ℝ(u))`
is not `h_ℝ`-minimal. -/
theorem not_isHorocycleMinimal_closure_of_reentry_ne {Γ : Subgroup PSL(2, ℝ)}
    {u : UnitTangentSurface Γ} {t : ℝ}
    (ht : surfaceGeodesicFlow Γ t u ∈ closure (horocycleOrbit Γ u))
    (hne : closure (horocycleOrbit Γ (surfaceGeodesicFlow Γ t u)) ≠ closure (horocycleOrbit Γ u)) :
    ¬ IsHorocycleMinimal Γ (closure (horocycleOrbit Γ u)) := by
  intro hmin
  obtain ⟨_, _, _, hdense⟩ := isHorocycleMinimal_iff_closure_horocycleOrbit_eq.mp hmin
  exact hne (hdense (surfaceGeodesicFlow Γ t u) ht)

/-- Extracting an injective subsequence from a sequence with infinite range. -/
private theorem exists_strictMono_injective_of_infinite_range {α : Type*} {γ : ℕ → α}
    (hrange : (Set.range γ).Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Function.Injective (γ ∘ ψ) := by
  classical
  have hex (k : ℕ) : ∃ m : ℕ, k < m ∧ ∀ j ≤ k, γ m ≠ γ j := by
    have hfin : (γ '' Set.Iic k).Finite := (Set.finite_Iic k).image γ
    have hnot : ¬ Set.range γ ⊆ γ '' Set.Iic k := fun hsub ↦ hrange (hfin.subset hsub)
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Set.not_subset.mp hnot
    refine ⟨m, ?_, fun j hj heq ↦ hm ⟨j, hj, heq.symm⟩⟩
    by_contra hle
    exact hm ⟨m, not_lt.mp hle, rfl⟩
  let ψ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex prev)
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hex (ψ k))).1
  have hψ_inj : Function.Injective (γ ∘ ψ) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · cases j with
      | zero => omega
      | succ j =>
        have hle : ψ i ≤ ψ j := hψ_mono.monotone (Nat.le_of_lt_succ hlt)
        exact absurd hij.symm ((Classical.choose_spec (hex (ψ j))).2 (ψ i) hle)
    · rfl
    · cases i with
      | zero => omega
      | succ i =>
        have hle : ψ j ≤ ψ i := hψ_mono.monotone (Nat.le_of_lt_succ hgt)
        exact absurd hij ((Classical.choose_spec (hex (ψ i))).2 (ψ j) hle)
  exact ⟨ψ, hψ_mono, hψ_inj⟩

/-- **Recurrence criterion along a general lift (Corollary 2.6)**: for a discrete
subgroup `Γ ≤ PSL(2, ℝ)` and `u = unitTangentProj Γ gu`, `horocycleOrbit Γ u` is recurrent if and
only if there exists an injective sequence `(γ_n)` in `Γ` such that `γ_n • (gu • ∞) → gu • ∞`
and `B_{gu • ∞}(γ_n⁻¹ • i, geodesicLine gu 0) → B_{gu • ∞}(i, geodesicLine gu 0)`. -/
theorem isRecurrentHorocycleOrbit_iff_geodesicLine (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (gu : PSL(2, ℝ)) :
    IsRecurrentHorocycleOrbit Γ (unitTangentProj Γ gu) ↔
      ∃ γ : ℕ → Γ, Function.Injective γ ∧
        Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
          (𝓝 (gu • (∞ : OnePoint ℝ))) ∧
        Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine gu 0)) atTop
          (𝓝 (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))) := by
  classical
  have := continuousSMul_psl_onePoint
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs_top, hs_lim⟩
    obtain ⟨g, hg_proj, hg_lim⟩ := exists_lift_tendsto Γ hs_lim
    have hg_eq (n : ℕ) : ∃ γ : Γ, (γ : PSL(2, ℝ)) * horocycleFlow (s n) gu = g n := by
      rw [← unitTangentProj_eq_iff, hg_proj n, surfaceHorocycleFlow_unitTangentProj]
    choose γ hγ using hg_eq
    have h_inf : Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
        (𝓝 (gu • (∞ : OnePoint ℝ))) := by
      refine (hg_lim.smul tendsto_const_nhds).congr fun n ↦ ?_
      rw [← hγ n, mul_smul, horocycleFlow_smul_infty]
    have h_bus : Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
        ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine gu 0)) atTop
        (𝓝 (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))) := by
      have hcont := (continuous_busemannCocycle_geodesicLine_zero.tendsto gu).comp hg_lim
      refine hcont.congr fun n ↦ ?_
      have h1 : geodesicLine (g n) 0 =
          (γ n : PSL(2, ℝ)) • geodesicLine (horocycleFlow (s n) gu) 0 := by
        rw [geodesicLine_zero, geodesicLine_zero, ← hγ n, mul_smul]
      have h2 : UpperHalfPlane.I = (γ n : PSL(2, ℝ)) • ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) :=
        (smul_inv_smul _ _).symm
      have h3 : g n • (∞ : OnePoint ℝ) = (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ)) := by
        rw [← hγ n, mul_smul, horocycleFlow_smul_infty]
      dsimp only [Function.comp_apply]
      rw [h3, h1]
      conv_lhs => rw [h2]
      rw [busemannCocycle_smul,
        ← busemannCocycle_add (gu • ∞) ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          (geodesicLine (horocycleFlow (s n) gu) 0) (geodesicLine gu 0),
        busemannCocycle_horocycleFlow, add_zero]
    have hrange_inf : (Set.range γ).Infinite := by
      intro hfin
      have hfin_type : Finite (Set.range γ) := hfin.to_subtype
      obtain ⟨⟨γ₀, _⟩, hfreq⟩ := Finite.exists_infinite_fiber
        fun n ↦ (⟨γ n, ⟨n, rfl⟩⟩ : Set.range γ)
      have hfreq' : Set.Infinite {n : ℕ | γ n = γ₀} :=
        (Set.infinite_coe_iff.mp hfreq).mono fun n hn ↦ congrArg Subtype.val hn
      let φ : ℕ → ℕ := Nat.rec (Classical.choose hfreq'.nonempty)
        fun _ prev ↦ Classical.choose (hfreq'.exists_gt prev)
      have hφ_mono : StrictMono φ :=
        strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hfreq'.exists_gt (φ k))).2
      have hφ_eq (k : ℕ) : γ (φ k) = γ₀ := by
        cases k with
        | zero => exact Classical.choose_spec hfreq'.nonempty
        | succ k => exact (Classical.choose_spec (hfreq'.exists_gt (φ k))).1
      have h_ur : Tendsto (fun k ↦ upperRightHom (s (φ k))) atTop
          (𝓝 (gu⁻¹ * (γ₀ : PSL(2, ℝ))⁻¹ * gu)) := by
        have hlim := ((tendsto_const_nhds (x := gu⁻¹ * (γ₀ : PSL(2, ℝ))⁻¹)).mul
          (hg_lim.comp hφ_mono.tendsto_atTop))
        refine hlim.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← hγ (φ k), hφ_eq k, horocycleFlow_def]
        group
      have h_re : Tendsto (fun k ↦ (upperRightHom (s (φ k)) • UpperHalfPlane.I).re) atTop
          (𝓝 (((gu⁻¹ * (γ₀ : PSL(2, ℝ))⁻¹ * gu) • UpperHalfPlane.I).re)) :=
        (UpperHalfPlane.continuous_re.tendsto _).comp (h_ur.smul tendsto_const_nhds)
      have hs_eq (k : ℕ) : (upperRightHom (s (φ k)) • UpperHalfPlane.I).re = s (φ k) := by
        simp [upperRightHom_smul]
      simp_rw [hs_eq] at h_re
      have hbdd : ∃ C : ℝ, ∀ k : ℕ, |s (φ k)| ≤ C := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h_re 1 zero_lt_one)
        let M := (((gu⁻¹ * (γ₀ : PSL(2, ℝ))⁻¹ * gu) • UpperHalfPlane.I).re)
        let S := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ |s (φ k)|
        refine ⟨max (|M| + 1) S, fun k ↦ ?_⟩
        by_cases hk : k ≤ N
        · exact le_max_of_le_right
            (Finset.le_sup' (fun j ↦ |s (φ j)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        · have hk' := hN k (by omega)
          rw [Real.dist_eq] at hk'
          have habs : |s (φ k)| ≤ |M| + 1 := by
            have htri := abs_add_le (s (φ k) - M) M
            simp only [sub_add_cancel] at htri
            linarith
          exact le_max_of_le_left habs
      obtain ⟨C, hC⟩ := hbdd
      obtain ⟨k, hk⟩ := eventually_atTop.mp ((hs_top.comp hφ_mono.tendsto_atTop).eventually
        (eventually_gt_atTop C))
      exact not_lt.mpr (hC k) (hk k le_rfl)
    obtain ⟨ψ, hψ_mono, hψ_inj⟩ := exists_strictMono_injective_of_infinite_range hrange_inf
    exact ⟨γ ∘ ψ, hψ_inj, h_inf.comp hψ_mono.tendsto_atTop, h_bus.comp hψ_mono.tendsto_atTop⟩
  · rintro ⟨γ, hinj, h_inf, h_bus⟩
    obtain ⟨s', hprod_lim⟩ := exists_horocycleFlow_mul_tendsto Γ gu gu γ h_inf h_bus
    refine ⟨s', ?_, ?_⟩
    · rw [tendsto_atTop]
      intro R
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, |s' n| < R := by
        simpa only [Filter.not_eventually, not_le] using hnot
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
      have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg _) (hφ_lt 0)
      have hcomp : IsCompact (Metric.closedBall (0 : ℝ) R) := isCompact_closedBall 0 R
      obtain ⟨s_star, _, ψ, hψ_mono, hs_lim⟩ := hcomp.tendsto_subseq
        fun k ↦ by
          simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          exact (hφ_lt k).le
      let τ : ℕ → ℕ := φ ∘ ψ
      have hτ_mono : StrictMono τ := hφ_mono.comp hψ_mono
      have hhoro_lim : Tendsto (fun k ↦ horocycleFlow (s' (τ k)) gu) atTop
          (𝓝 (horocycleFlow s_star gu)) :=
        (continuous_horocycleFlow.tendsto (s_star, gu)).comp (hs_lim.prodMk_nhds tendsto_const_nhds)
      have hγ_lim : Tendsto (fun k ↦ (γ (τ k) : PSL(2, ℝ))) atTop
          (𝓝 (gu * (horocycleFlow s_star gu)⁻¹)) := by
        have hmul := (hprod_lim.comp hτ_mono.tendsto_atTop).mul hhoro_lim.inv
        refine hmul.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [mul_inv_cancel_right]
      have hclosed : IsClosed (Γ : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
      have hmem_lim : gu * (horocycleFlow s_star gu)⁻¹ ∈ Γ :=
        hclosed.mem_of_tendsto hγ_lim (Eventually.of_forall fun k ↦ (γ (τ k)).2)
      have hγ_sub : Tendsto (fun k ↦ γ (τ k)) atTop
          (𝓝 ⟨gu * (horocycleFlow s_star gu)⁻¹, hmem_lim⟩) :=
        tendsto_subtype_rng.mpr hγ_lim
      rw [nhds_discrete, tendsto_pure] at hγ_sub
      obtain ⟨N, hN⟩ := eventually_atTop.mp hγ_sub
      have heq : γ (τ (N + 1)) = γ (τ N) := (hN (N + 1) (Nat.le_succ N)).trans (hN N le_rfl).symm
      exact (hτ_mono.injective.ne (Nat.succ_ne_self N)) (hinj heq)
    · have hproj := ((continuous_unitTangentProj Γ).tendsto gu).comp hprod_lim
      refine hproj.congr fun n ↦ ?_
      simp [surfaceHorocycleFlow_unitTangentProj]

/-- **Recurrence criterion (Corollary 2.6)**: for a discrete subgroup
`Γ ≤ PSL(2, ℝ)` and `u = unitTangentProj Γ gu`, `horocycleOrbit Γ u` is recurrent if and only if
there exists an injective sequence `(γ_n)` in `Γ` such that `γ_n • (gu • ∞) → gu • ∞` and
`B_{gu • ∞}(γ_n⁻¹ • i, i) → 0`. -/
theorem isRecurrentHorocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (gu : PSL(2, ℝ)) :
    IsRecurrentHorocycleOrbit Γ (unitTangentProj Γ gu) ↔
      ∃ γ : ℕ → Γ, Function.Injective γ ∧
        Tendsto (fun n ↦ (γ n : PSL(2, ℝ)) • (gu • (∞ : OnePoint ℝ))) atTop
          (𝓝 (gu • (∞ : OnePoint ℝ))) ∧
        Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I) atTop (𝓝 0) := by
  rw [isRecurrentHorocycleOrbit_iff_geodesicLine]
  refine ⟨fun ⟨γ, hinj, hinf, hbus⟩ ↦ ⟨γ, hinj, hinf, ?_⟩,
    fun ⟨γ, hinj, hinf, hbus⟩ ↦ ⟨γ, hinj, hinf, ?_⟩⟩
  · have hdiff := hbus.sub_const
      (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    have hadd := busemannCocycle_add (gu • (∞ : OnePoint ℝ))
      ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine gu 0)
    linarith
  · have hsum := hbus.add_const
      (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    exact busemannCocycle_add (gu • (∞ : OnePoint ℝ))
      ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine gu 0)

end Papers.arxiv_2512_13519
