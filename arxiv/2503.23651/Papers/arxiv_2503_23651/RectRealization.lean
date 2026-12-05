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

public import Papers.arxiv_2503_23651.FaceSphere
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Geometric Realization of `I_{m, n}` and Weak-Realization Straight-Line Homotopy

This module formalizes the geometric realization identifications `|I_m| ≃ₜ I` and
`|I_{m, n}| ≃ₜ I²`, spatial realizations `|g| : (I², ∂I²) → (|X|, x₀)` of triangulated spheres,
closed carriers `\mathrm{carr}_X(z)`, the open-star cover of `|X|`, and the relative
straight-line homotopy criterion on arbitrary weak realizations `|X|` from Section 6 of Lupton,
Scoville, and Staecker (`arXiv:2503.23651v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_23651.intervalRealizationHomeomorph`,
  `Papers.arxiv_2503_23651.unitToIntervalRealization`:
  the barycentric homeomorphism `|I_m| ≃ₜ unitInterval` for `0 < m` and its totalized inverse
  `C(unitInterval, |I_m|)`.
- `Papers.arxiv_2503_23651.cubeToRectTriangulation`,
  `Papers.arxiv_2503_23651.rectTriangulationHomeomorph`:
  the continuous parameterization `C(I^(Fin 2), |I_{m, n}|)` and homeomorphism
  `|I_{m, n}| ≃ₜ I^(Fin 2)` for `0 < m` and `0 < n`, together with coordinate formulas,
  boundary correspondence, and `ℓ_∞`-star radius bounds.
- `Papers.arxiv_2503_23651.TriangulatedSphere.toGenLoop`:
  the spatial realization `|g| : Ω^ (Fin 2) (Realization X) (X.vertex x₀)` of a based simplicial
  map `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`.
- `Papers.arxiv_2503_23651.MemClosedCarrier`,
  `Papers.arxiv_2503_23651.openStarRealization_eq_setOf_vertex_memClosedCarrier`,
  `Papers.arxiv_2503_23651.genLoop_homotopic_of_support_union_mem`:
  closed-carrier membership `w ∈ \mathrm{carr}_X(z)`, its support characterization, the open-star
  cover of `|X|`, and relative straight-line homotopy on arbitrary weak realizations without
  finiteness assumptions on `X`.

## Source correspondence

- `\label{sec: simp approx}`, `\label{fig: square triangulation}`
  (`main.tex`, lines 1090–1122):
  `intervalRealizationHomeomorph`, `rectTriangulationHomeomorph`, `cubeToRectTriangulation`,
  `TriangulatedSphere.toGenLoop`, `MemClosedCarrier`.
- `\label{prop: star cover}` (`main.tex`, lines 1136–1149):
  `vertex_memClosedCarrier_iff_mem_openStarRealization`,
  `openStarRealization_eq_setOf_vertex_memClosedCarrier`,
  `isOpen_openStarRealization_cover`, `iUnion_openStarRealization_cover`.
- Straight-line relative homotopy in weak realizations
  (`main.tex`, lines 1127–1133):
  `genLoop_homotopic_of_support_union_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open scoped unitInterval Topology
open Topology.Homotopy PreAbstractSimplicialComplex AbstractSimplicialComplex

noncomputable section

/-! ### 1. Interval Realization Homeomorphism `|I_m| ≃ₜ unitInterval` -/

private lemma sum_realization_fintype {ι : Type*} [Fintype ι] (X : AbstractSimplicialComplex ι)
    (x : Realization X) : ∑ i : ι, x.1 i = 1 := by
  have h := Realization.sum_eq_one X x
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

private lemma interval_coord_sum_mem_unitInterval {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    (∑ i : Fin (m + 1), x.1 i * ((i : ℝ) / m)) ∈ unitInterval := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (Realization.nonneg _ x i) (by positivity), ?_⟩
  calc
    ∑ i : Fin (m + 1), x.1 i * ((i : ℝ) / m) ≤ ∑ i : Fin (m + 1), x.1 i * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt))
        (Realization.nonneg _ x i)
    _ = 1 := by simp [sum_realization_fintype]

/-- Barycentric coordinate map `|I_m| → [0, 1]` sending `x : Realization (intervalAsc m)` to
`∑ i, x(i) * (i / m)` when `0 < m`. -/
def intervalRealizationToUnit {m : ℕ} (hm : 0 < m) :
    C(Realization (intervalAsc m), unitInterval) where
  toFun x := ⟨∑ i : Fin (m + 1), x.1 i * ((i : ℝ) / m), interval_coord_sum_mem_unitInterval hm x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Finset.univ : Finset (Fin (m + 1))).induction_on
      (by simpa using continuous_const) fun i s hi ih ↦ ?_
    have hstep : (fun x : Realization (intervalAsc m) ↦
        ∑ j ∈ insert i s, x.1 j * ((j : ℝ) / m)) =
        fun x ↦ x.1 i * ((i : ℝ) / m) + ∑ j ∈ s, x.1 j * ((j : ℝ) / m) :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hstep]
    exact (((continuous_apply i).comp (continuous_realization_coe (intervalAsc m))).mul
      continuous_const).add ih

@[simp] theorem intervalRealizationToUnit_apply_coe {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    (intervalRealizationToUnit hm x : ℝ) = ∑ i : Fin (m + 1), x.1 i * ((i : ℝ) / m) := by rfl

private lemma support_subset_pair_of_intervalAsc {m : ℕ} (x : Realization (intervalAsc m)) :
    ∃ k : Fin (m + 1), k ∈ x.1.support ∧ x.1.support ⊆ {k, clampSucc m k} := by
  obtain ⟨hne, hstep⟩ := mem_intervalAsc.mp (support_mem (intervalAsc m) x)
  let k : Fin (m + 1) := x.1.support.min' hne
  refine ⟨k, x.1.support.min'_mem hne, fun i hi ↦ ?_⟩
  have hle : k ≤ i := x.1.support.min'_le i hi
  have hhi : (i : ℕ) ≤ (k : ℕ) + 1 := (hstep i hi k (x.1.support.min'_mem hne)).1
  have him : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases (show i.val = k.val ∨ i.val = min (k.val + 1) m by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (h.trans (val_clampSucc m k).symm))

/-- Every point of `Realization (intervalAsc m)` is either the right endpoint vertex `Fin.last m`
or supported on an adjacent pair `{k.castSucc, k.succ}` with weighted coordinate sum
`k + x(k.succ)`. -/
theorem intervalAsc_realization_decomp {m : ℕ} (x : Realization (intervalAsc m)) :
    (x = (intervalAsc m).vertex (Fin.last m) ∧ ∑ i : Fin (m + 1), x.1 i * (i : ℝ) = m) ∨
    ∃ k : Fin m, 0 < x.1 k.castSucc ∧ 0 ≤ x.1 k.succ ∧ x.1 k.castSucc + x.1 k.succ = 1 ∧
      x.1.support ⊆ {k.castSucc, k.succ} ∧
      ∑ i : Fin (m + 1), x.1 i * (i : ℝ) = (k : ℝ) + x.1 k.succ := by
  obtain ⟨k, hk_mem, hsub⟩ := support_subset_pair_of_intervalAsc x
  by_cases hkm : k.val = m
  · left
    have hklast : k = Fin.last m := Fin.ext hkm
    have hclamp : clampSucc m k = Fin.last m := Fin.ext (by simp [val_clampSucc, hkm])
    have hsupp : x.1.support = {Fin.last m} := by
      refine Finset.Subset.antisymm (fun i hi ↦ ?_)
        (Finset.singleton_subset_iff.mpr (hklast ▸ hk_mem))
      rcases Finset.mem_insert.mp (hsub hi) with rfl | hi'
      · exact Finset.mem_singleton.mpr hklast
      · rwa [hclamp] at hi'
    have hx := Realization.eq_vertex_of_support_eq (intervalAsc m) x hsupp
    refine ⟨hx, ?_⟩
    rw [hx, vertex_val]; simp [Finsupp.single_apply, ite_mul]
  · right
    have hklt : k.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkm
    let k₀ : Fin m := ⟨k.val, hklt⟩
    have hk_cast : k₀.castSucc = k := Fin.ext rfl
    have hk_succ : k₀.succ = clampSucc m k := Fin.ext (by
      rw [Fin.val_succ, val_clampSucc]; exact (Nat.min_eq_left (Nat.succ_le_of_lt hklt)).symm)
    have hsub' : x.1.support ⊆ {k₀.castSucc, k₀.succ} := by rwa [hk_cast, hk_succ]
    have hne : k₀.castSucc ≠ k₀.succ := Fin.ne_of_lt k₀.castSucc_lt_succ
    have hsum_pair : x.1 k₀.castSucc + x.1 k₀.succ = 1 := by
      have h1 := Realization.sum_eq_one (intervalAsc m) x
      rwa [Finsupp.sum_of_support_subset x.1 hsub' (fun _ r ↦ r) (fun _ _ ↦ rfl),
        Finset.sum_pair hne] at h1
    have hsum_coord : ∑ i : Fin (m + 1), x.1 i * (i : ℝ) = (k₀ : ℝ) + x.1 k₀.succ := by
      have h1 : x.1.sum (fun i r ↦ r * (i : ℝ)) = ∑ i : Fin (m + 1), x.1 i * (i : ℝ) :=
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      rw [← h1, Finsupp.sum_of_support_subset x.1 hsub' (fun i r ↦ r * (i : ℝ))
        (fun _ _ ↦ by simp), Finset.sum_pair hne]
      have hcast_val : ((k₀.castSucc : Fin (m + 1)) : ℝ) = (k₀ : ℝ) := by exact_mod_cast rfl
      have hsucc_val : ((k₀.succ : Fin (m + 1)) : ℝ) = (k₀ : ℝ) + 1 := by simp
      have hx0 : x.1 k₀.castSucc = 1 - x.1 k₀.succ := by linarith
      rw [hcast_val, hsucc_val, hx0]; ring
    exact ⟨k₀, Realization.pos_of_mem_support _ x (hk_cast.symm ▸ hk_mem),
      Realization.nonneg _ x k₀.succ, hsum_pair, hsub', hsum_coord⟩

private lemma injective_intervalRealizationToUnit {m : ℕ} (hm : 0 < m) :
    Function.Injective (intervalRealizationToUnit hm) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  intro x y hxy
  have hsum_eq : ∑ i : Fin (m + 1), x.1 i * (i : ℝ) = ∑ i : Fin (m + 1), y.1 i * (i : ℝ) := by
    have h := congrArg (fun u : unitInterval ↦ (m : ℝ) * (u : ℝ)) hxy
    simp only [intervalRealizationToUnit_apply_coe, Finset.mul_sum] at h
    have hmul : ∀ z : Realization (intervalAsc m),
        ∑ i : Fin (m + 1), (m : ℝ) * (z.1 i * ((i : ℝ) / m)) =
          ∑ i : Fin (m + 1), z.1 i * (i : ℝ) := fun z ↦
      Finset.sum_congr rfl fun _ _ ↦ by field_simp
    rwa [hmul x, hmul y] at h
  rcases intervalAsc_realization_decomp x with
      ⟨hx, hsx⟩ | ⟨kx, hkx_pos, hkx_nn, hkx_sum, hkx_sub, hsx⟩ <;>
    rcases intervalAsc_realization_decomp y with
      ⟨hy, hsy⟩ | ⟨ky, hky_pos, hky_nn, hky_sum, hky_sub, hsy⟩
  · exact hx.trans hy.symm
  · exfalso; linarith [show (ky : ℝ) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt ky.isLt]
  · exfalso; linarith [show (kx : ℝ) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt kx.isLt]
  · have hk_eq : kx = ky := by
      rcases lt_trichotomy kx.val ky.val with hlt | heq | hgt
      · exfalso; linarith [show (kx : ℝ) + 1 ≤ ky by exact_mod_cast Nat.succ_le_of_lt hlt]
      · exact Fin.ext heq
      · exfalso; linarith [show (ky : ℝ) + 1 ≤ kx by exact_mod_cast Nat.succ_le_of_lt hgt]
    subst hk_eq
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    by_cases hi : i ∈ ({kx.castSucc, kx.succ} : Finset (Fin (m + 1)))
    · rcases Finset.mem_insert.mp hi with rfl | hi'
      · linarith
      · rw [Finset.mem_singleton.mp hi']; linarith
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (hkx_sub h),
        Finsupp.notMem_support_iff.mp fun h ↦ hi (hky_sub h)]

private lemma surjective_intervalRealizationToUnit {m : ℕ} (hm : 0 < m) :
    Function.Surjective (intervalRealizationToUnit hm) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  intro t
  by_cases ht1 : (t : ℝ) = 1
  · refine ⟨(intervalAsc m).vertex (Fin.last m), Subtype.ext ?_⟩
    rw [intervalRealizationToUnit_apply_coe, ht1, vertex_val]
    simp [Finsupp.single_apply, ite_mul, hm_pos.ne']
  · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    let s : ℝ := (m : ℝ) * (t : ℝ)
    have hs_nonneg : 0 ≤ s := mul_nonneg hm_pos.le t.2.1
    have hs_lt : s < m := (mul_lt_mul_of_pos_left ht_lt hm_pos).trans_eq (mul_one _)
    let k₀ : ℕ := ⌊s⌋₊
    let k : Fin m := ⟨k₀, (Nat.floor_lt hs_nonneg).mpr hs_lt⟩
    let θ : unitInterval := ⟨s - k₀, sub_nonneg.mpr (Nat.floor_le hs_nonneg),
      by linarith [Nat.lt_floor_add_one s]⟩
    let τ : Finset (Fin (m + 1)) := {k.castSucc, k.succ}
    let u₀ : StandardSimplex τ := ⟨Finsupp.single k.castSucc (1 : ℝ), by
      simp only [Finset.coe_image]; exact subset_convexHull ℝ _ ⟨k.castSucc, by simp [τ], rfl⟩⟩
    let u₁ : StandardSimplex τ := ⟨Finsupp.single k.succ (1 : ℝ), by
      simp only [Finset.coe_image]; exact subset_convexHull ℝ _ ⟨k.succ, by simp [τ], rfl⟩⟩
    let z : Realization (intervalAsc m) :=
      faceInclusion (intervalAsc m) ⟨τ, step_mem_intervalAsc k⟩ (StandardSimplex.lineMap u₀ u₁ θ)
    refine ⟨z, Subtype.ext ?_⟩
    rw [intervalRealizationToUnit_apply_coe]
    have hz_val : z.1 = (1 - (θ : ℝ)) • Finsupp.single k.castSucc (1 : ℝ) +
        (θ : ℝ) • Finsupp.single k.succ (1 : ℝ) := by
      simp [z, u₀, u₁, AffineMap.lineMap_apply_module]
    simp only [hz_val, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcast : ((k.castSucc : Fin (m + 1)) : ℝ) = (k₀ : ℝ) := by exact_mod_cast rfl
    have hsucc : ((k.succ : Fin (m + 1)) : ℝ) = (k₀ : ℝ) + 1 := by simp [k]
    rw [hcast, hsucc]
    change (1 - (s - k₀)) * ((k₀ : ℝ) / m) + (s - k₀) * (((k₀ : ℝ) + 1) / m) = (t : ℝ)
    have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp [s]; ring

/-- The barycentric homeomorphism `|I_m| ≃ₜ unitInterval` for `0 < m`. -/
def intervalRealizationHomeomorph {m : ℕ} (hm : 0 < m) :
    Realization (intervalAsc m) ≃ₜ unitInterval :=
  (intervalRealizationToUnit hm).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (intervalRealizationToUnit hm)
      ⟨injective_intervalRealizationToUnit hm, surjective_intervalRealizationToUnit hm⟩)

/-- `intervalRealizationHomeomorph hm` agrees pointwise with `intervalRealizationToUnit hm`. -/
theorem intervalRealizationHomeomorph_apply {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    intervalRealizationHomeomorph hm x = intervalRealizationToUnit hm x := by rfl

/-- Coordinate sum formula for `intervalRealizationHomeomorph hm`. -/
theorem intervalRealizationHomeomorph_apply_coe {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    (intervalRealizationHomeomorph hm x : ℝ) = ∑ i : Fin (m + 1), x.1 i * ((i : ℝ) / m) := by rfl

@[simp] theorem intervalRealizationHomeomorph_vertex_coe {m : ℕ} (hm : 0 < m)
    (i : Fin (m + 1)) :
    (intervalRealizationHomeomorph hm ((intervalAsc m).vertex i) : ℝ) = (i : ℝ) / m := by
  rw [intervalRealizationHomeomorph_apply_coe, vertex_val]; simp [Finsupp.single_apply, ite_mul]

@[simp] theorem intervalRealizationHomeomorph_vertex_zero {m : ℕ} (hm : 0 < m) :
    intervalRealizationHomeomorph hm ((intervalAsc m).vertex 0) = 0 := by
  ext; rw [intervalRealizationHomeomorph_vertex_coe]; simp

@[simp] theorem intervalRealizationHomeomorph_vertex_last {m : ℕ} (hm : 0 < m) :
    intervalRealizationHomeomorph hm ((intervalAsc m).vertex (Fin.last m)) = 1 := by
  ext; rw [intervalRealizationHomeomorph_vertex_coe]; simp [Nat.cast_ne_zero.mpr hm.ne']

/-- A point `x : |I_m|` (`0 < m`) has support in `intervalBoundary m` if and only if its image in
`unitInterval` is `0` or `1`. -/
theorem support_mem_intervalBoundary_iff {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    x.1.support ∈ intervalBoundary m ↔
      intervalRealizationHomeomorph hm x = 0 ∨ intervalRealizationHomeomorph hm x = 1 := by
  rw [mem_intervalBoundary]
  refine ⟨fun h ↦ h.imp (fun h0 ↦ ?_) (fun hm' ↦ ?_), fun h ↦ h.imp (fun h0 ↦ ?_) (fun h1 ↦ ?_)⟩
  · rw [Realization.eq_vertex_of_support_eq (intervalAsc m) x h0]
    exact intervalRealizationHomeomorph_vertex_zero hm
  · rw [Realization.eq_vertex_of_support_eq (intervalAsc m) x hm']
    exact intervalRealizationHomeomorph_vertex_last hm
  · rw [(intervalRealizationHomeomorph hm).injective
      (h0.trans (intervalRealizationHomeomorph_vertex_zero hm).symm), support_vertex]
  · rw [(intervalRealizationHomeomorph hm).injective
      (h1.trans (intervalRealizationHomeomorph_vertex_last hm).symm), support_vertex]

/-- Totalized inverse parameterization `[0, 1] → |I_m|`: equals
`(intervalRealizationHomeomorph hm).symm` when `0 < m` and the constant map at vertex `0` when
`m = 0`. -/
def unitToIntervalRealization (m : ℕ) : C(unitInterval, Realization (intervalAsc m)) :=
  if hm : 0 < m then (intervalRealizationHomeomorph hm).symm
  else ContinuousMap.const unitInterval ((intervalAsc m).vertex 0)

theorem unitToIntervalRealization_of_pos {m : ℕ} (hm : 0 < m) :
    unitToIntervalRealization m = (intervalRealizationHomeomorph hm).symm := by
  simp [unitToIntervalRealization, hm]

@[simp] theorem unitToIntervalRealization_zero :
    unitToIntervalRealization 0 =
      ContinuousMap.const unitInterval ((intervalAsc 0).vertex 0) := by
  simp [unitToIntervalRealization]

@[simp] theorem intervalRealizationHomeomorph_unitToIntervalRealization {m : ℕ} (hm : 0 < m)
    (t : unitInterval) :
    intervalRealizationHomeomorph hm (unitToIntervalRealization m t) = t := by
  rw [unitToIntervalRealization_of_pos hm]
  exact (intervalRealizationHomeomorph hm).apply_symm_apply t

@[simp] theorem unitToIntervalRealization_intervalRealizationHomeomorph {m : ℕ} (hm : 0 < m)
    (x : Realization (intervalAsc m)) :
    unitToIntervalRealization m (intervalRealizationHomeomorph hm x) = x := by
  rw [unitToIntervalRealization_of_pos hm]
  exact (intervalRealizationHomeomorph hm).symm_apply_apply x

/-- Boundary endpoints `0` and `1` of `unitInterval` map into `intervalBoundary m` for all `m`. -/
theorem support_unitToIntervalRealization_mem_intervalBoundary {m : ℕ} {t : unitInterval}
    (ht : t = 0 ∨ t = 1) :
    (unitToIntervalRealization m t).1.support ∈ intervalBoundary m := by
  by_cases hm : 0 < m
  · rw [support_mem_intervalBoundary_iff hm,
      intervalRealizationHomeomorph_unitToIntervalRealization hm]
    exact ht
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; simp

/-! ### 2. Rectangle Realization `|I_{m, n}| ≃ₜ I^(Fin 2)` and `TriangulatedSphere.toGenLoop` -/

private def realizationCongr {α : Type*} {K L : AbstractSimplicialComplex α} (h : K = L) :
    Realization K ≃ₜ Realization L where
  toFun := AbstractSimplicialComplex.realizationMap h.le
  invFun := AbstractSimplicialComplex.realizationMap h.ge
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := continuous_realizationMap h.le
  continuous_invFun := continuous_realizationMap h.ge

private def finTwoCubeHomeomorph : (I^(Fin 2)) ≃ₜ unitInterval × unitInterval where
  toFun y := (y 0, y 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv y := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i <;> simp [continuous_fst, continuous_snd]

/-- Homeomorphism `|I_{m, n}| ≃ₜ |I_m| × |I_n|` induced by the ordered product realization. -/
def rectTriangulationProdHomeomorph (m n : ℕ) :
    Realization (rectTriangulation m n) ≃ₜ
      Realization (intervalAsc m) × Realization (intervalAsc n) :=
  (realizationCongr (rectTriangulation_def m n)).trans
    ((intervalAsc m).orderedProdRealizationHomeomorph (intervalAsc n)
      (AbstractSimplicialComplex.finite_faces_orderedProd
        (finite_faces_intervalAsc m) (finite_faces_intervalAsc n)))

@[simp] theorem rectTriangulationProdHomeomorph_fst_val (m n : ℕ)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationProdHomeomorph m n z).1.1 = Finsupp.mapDomain Prod.fst z.1 := by
  simp [rectTriangulationProdHomeomorph, realizationCongr]

@[simp] theorem rectTriangulationProdHomeomorph_snd_val (m n : ℕ)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationProdHomeomorph m n z).2.1 = Finsupp.mapDomain Prod.snd z.1 := by
  simp [rectTriangulationProdHomeomorph, realizationCongr]

@[simp] theorem rectTriangulationProdHomeomorph_vertex (m n : ℕ)
    (p : Fin (m + 1) × Fin (n + 1)) :
    rectTriangulationProdHomeomorph m n ((rectTriangulation m n).vertex p) =
      ((intervalAsc m).vertex p.1, (intervalAsc n).vertex p.2) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp

/-- Support of the first marginal of `rectTriangulationProdHomeomorph m n z`. -/
theorem support_fst_rectTriangulationProdHomeomorph (m n : ℕ)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationProdHomeomorph m n z).1.1.support = z.1.support.image Prod.fst := by
  rw [rectTriangulationProdHomeomorph_fst_val]
  exact Finsupp.support_mapDomain_of_nonneg (fun p ↦ Realization.nonneg _ z p) Prod.fst

/-- Support of the second marginal of `rectTriangulationProdHomeomorph m n z`. -/
theorem support_snd_rectTriangulationProdHomeomorph (m n : ℕ)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationProdHomeomorph m n z).2.1.support = z.1.support.image Prod.snd := by
  rw [rectTriangulationProdHomeomorph_snd_val]
  exact Finsupp.support_mapDomain_of_nonneg (fun p ↦ Realization.nonneg _ z p) Prod.snd

/-- Boundary membership of `z.1.support` in `rectBoundary m n` via its marginals. -/
theorem support_mem_rectBoundary_iff_marginals (m n : ℕ)
    (z : Realization (rectTriangulation m n)) :
    z.1.support ∈ rectBoundary m n ↔
      (rectTriangulationProdHomeomorph m n z).1.1.support ∈ intervalBoundary m ∨
        (rectTriangulationProdHomeomorph m n z).2.1.support ∈ intervalBoundary n := by
  have hz := mem_rectTriangulation_iff_image.mp (support_mem (rectTriangulation m n) z)
  have h1 : z.1.support.image Prod.fst ∈ intervalComplex m :=
    mem_intervalComplex.mpr (mem_intervalAsc.mp hz.1)
  have h2 : z.1.support.image Prod.snd ∈ intervalComplex n :=
    mem_intervalComplex.mpr (mem_intervalAsc.mp hz.2.1)
  rw [mem_rectBoundary_iff_sup, PreAbstractSimplicialComplex.mem_categoricalProd,
    PreAbstractSimplicialComplex.mem_categoricalProd,
    support_fst_rectTriangulationProdHomeomorph, support_snd_rectTriangulationProdHomeomorph]
  exact ⟨fun h ↦ h.imp And.left And.right, fun h ↦ h.imp (fun ha ↦ ⟨ha, h2⟩) (fun hb ↦ ⟨h1, hb⟩)⟩

/-- Continuous parameterization `I^(Fin 2) → |I_{m, n}|` coupling
`(unitToIntervalRealization m (y 0), unitToIntervalRealization n (y 1))`. -/
def cubeToRectTriangulation (m n : ℕ) :
    C(I^(Fin 2), Realization (rectTriangulation m n)) :=
  ((rectTriangulationProdHomeomorph m n).symm :
    C(Realization (intervalAsc m) × Realization (intervalAsc n),
      Realization (rectTriangulation m n))).comp
    (((unitToIntervalRealization m).comp (ContinuousMap.eval 0)).prodMk
      ((unitToIntervalRealization n).comp (ContinuousMap.eval 1)))

@[simp] theorem rectTriangulationProdHomeomorph_cubeToRectTriangulation (m n : ℕ)
    (y : I^(Fin 2)) :
    rectTriangulationProdHomeomorph m n (cubeToRectTriangulation m n y) =
      (unitToIntervalRealization m (y 0), unitToIntervalRealization n (y 1)) :=
  (rectTriangulationProdHomeomorph m n).apply_symm_apply _

/-- The geometric realization homeomorphism `|I_{m, n}| ≃ₜ I^(Fin 2)` for `0 < m` and `0 < n`. -/
def rectTriangulationHomeomorph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Realization (rectTriangulation m n) ≃ₜ I^(Fin 2) :=
  ((rectTriangulationProdHomeomorph m n).trans
    ((intervalRealizationHomeomorph hm).prodCongr (intervalRealizationHomeomorph hn))).trans
    finTwoCubeHomeomorph.symm

@[simp] theorem rectTriangulationHomeomorph_symm_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (y : I^(Fin 2)) :
    (rectTriangulationHomeomorph hm hn).symm y = cubeToRectTriangulation m n y := by
  change (rectTriangulationProdHomeomorph m n).symm
    ((intervalRealizationHomeomorph hm).symm (y 0),
      (intervalRealizationHomeomorph hn).symm (y 1)) = cubeToRectTriangulation m n y
  simp [cubeToRectTriangulation, unitToIntervalRealization_of_pos hm,
    unitToIntervalRealization_of_pos hn]

@[simp] theorem rectTriangulationHomeomorph_cubeToRectTriangulation {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (y : I^(Fin 2)) :
    rectTriangulationHomeomorph hm hn (cubeToRectTriangulation m n y) = y := by
  rw [← rectTriangulationHomeomorph_symm_apply hm hn]
  exact (rectTriangulationHomeomorph hm hn).apply_symm_apply y

@[simp] theorem cubeToRectTriangulation_rectTriangulationHomeomorph {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (z : Realization (rectTriangulation m n)) :
    cubeToRectTriangulation m n (rectTriangulationHomeomorph hm hn z) = z := by
  rw [← rectTriangulationHomeomorph_symm_apply hm hn]
  exact (rectTriangulationHomeomorph hm hn).symm_apply_apply z

private lemma sum_mapDomain_linear {α β : Type*} [Fintype α] [Fintype β] (f : α →₀ ℝ)
    (π : α → β) (w : β → ℝ) :
    ∑ b : β, (Finsupp.mapDomain π f) b * w b = ∑ a : α, f a * w (π a) := by
  have h1 : (Finsupp.mapDomain π f).sum (fun b r ↦ r * w b) =
      ∑ b : β, (Finsupp.mapDomain π f) b * w b := Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  have h2 : f.sum (fun a r ↦ r * w (π a)) = ∑ a : α, f a * w (π a) :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  rw [← h1, ← h2]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _)

/-- First coordinate formula for `rectTriangulationHomeomorph hm hn`:
`(rectTriangulationHomeomorph hm hn z 0 : ℝ) = ∑ p, z.1 p * (p.1 / m)`. -/
theorem rectTriangulationHomeomorph_apply_zero_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationHomeomorph hm hn z 0 : ℝ) =
      ∑ p : Fin (m + 1) × Fin (n + 1), z.1 p * ((p.1 : ℝ) / m) := by
  change (intervalRealizationHomeomorph hm (rectTriangulationProdHomeomorph m n z).1 : ℝ) = _
  rw [intervalRealizationHomeomorph_apply_coe, rectTriangulationProdHomeomorph_fst_val]
  exact sum_mapDomain_linear z.1 Prod.fst (fun i : Fin (m + 1) ↦ (i : ℝ) / m)

/-- Second coordinate formula for `rectTriangulationHomeomorph hm hn`:
`(rectTriangulationHomeomorph hm hn z 1 : ℝ) = ∑ p, z.1 p * (p.2 / n)`. -/
theorem rectTriangulationHomeomorph_apply_one_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Realization (rectTriangulation m n)) :
    (rectTriangulationHomeomorph hm hn z 1 : ℝ) =
      ∑ p : Fin (m + 1) × Fin (n + 1), z.1 p * ((p.2 : ℝ) / n) := by
  change (intervalRealizationHomeomorph hn (rectTriangulationProdHomeomorph m n z).2 : ℝ) = _
  rw [intervalRealizationHomeomorph_apply_coe, rectTriangulationProdHomeomorph_snd_val]
  exact sum_mapDomain_linear z.1 Prod.snd (fun j : Fin (n + 1) ↦ (j : ℝ) / n)

@[simp] theorem rectTriangulationHomeomorph_vertex_zero_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    (rectTriangulationHomeomorph hm hn ((rectTriangulation m n).vertex p) 0 : ℝ) =
      (p.1 : ℝ) / m := by
  change (intervalRealizationHomeomorph hm
    (rectTriangulationProdHomeomorph m n ((rectTriangulation m n).vertex p)).1 : ℝ) = _
  rw [rectTriangulationProdHomeomorph_vertex, intervalRealizationHomeomorph_vertex_coe]

@[simp] theorem rectTriangulationHomeomorph_vertex_one_coe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    (rectTriangulationHomeomorph hm hn ((rectTriangulation m n).vertex p) 1 : ℝ) =
      (p.2 : ℝ) / n := by
  change (intervalRealizationHomeomorph hn
    (rectTriangulationProdHomeomorph m n ((rectTriangulation m n).vertex p)).2 : ℝ) = _
  rw [rectTriangulationProdHomeomorph_vertex, intervalRealizationHomeomorph_vertex_coe]

/-- Every point of `Cube.boundary (Fin 2)` maps into `rectBoundary m n` under
`cubeToRectTriangulation m n` for arbitrary `m, n : ℕ`. -/
theorem support_cubeToRectTriangulation_mem_rectBoundary_of_mem_boundary {m n : ℕ}
    {y : I^(Fin 2)} (hy : y ∈ Cube.boundary (Fin 2)) :
    (cubeToRectTriangulation m n y).1.support ∈ rectBoundary m n := by
  rw [support_mem_rectBoundary_iff_marginals,
    rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  obtain ⟨i, hi⟩ := hy
  fin_cases i
  · exact Or.inl (support_unitToIntervalRealization_mem_intervalBoundary hi)
  · exact Or.inr (support_unitToIntervalRealization_mem_intervalBoundary hi)

/-- Exact boundary correspondence between `rectBoundary m n` and `Cube.boundary (Fin 2)` when
`0 < m` and `0 < n`. -/
theorem support_cubeToRectTriangulation_mem_rectBoundary_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (y : I^(Fin 2)) :
    (cubeToRectTriangulation m n y).1.support ∈ rectBoundary m n ↔ y ∈ Cube.boundary (Fin 2) := by
  refine ⟨fun h ↦ ?_, support_cubeToRectTriangulation_mem_rectBoundary_of_mem_boundary⟩
  rw [support_mem_rectBoundary_iff_marginals,
    rectTriangulationProdHomeomorph_cubeToRectTriangulation,
    support_mem_intervalBoundary_iff hm, support_mem_intervalBoundary_iff hn,
    intervalRealizationHomeomorph_unitToIntervalRealization hm,
    intervalRealizationHomeomorph_unitToIntervalRealization hn] at h
  exact h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)

/-- Under `rectTriangulationHomeomorph hm hn`, a point `z` of `|I_{m, n}|` maps into
`Cube.boundary (Fin 2)` if and only if `z.1.support ∈ rectBoundary m n`. -/
theorem rectTriangulationHomeomorph_mem_boundary_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (z : Realization (rectTriangulation m n)) :
    rectTriangulationHomeomorph hm hn z ∈ Cube.boundary (Fin 2) ↔
      z.1.support ∈ rectBoundary m n := by
  rw [← support_cubeToRectTriangulation_mem_rectBoundary_iff hm hn,
    cubeToRectTriangulation_rectTriangulationHomeomorph hm hn]

private lemma abs_weighted_coord_sub_le {α : Type*} [Fintype α]
    {K : AbstractSimplicialComplex α} (z : Realization K) {M : ℕ} (hM : 0 < M)
    (coord : α → ℕ) (p₀ : ℕ)
    (hstep : ∀ q ∈ z.1.support, coord q ≤ p₀ + 1 ∧ p₀ ≤ coord q + 1) :
    |(∑ q : α, z.1 q * ((coord q : ℝ) / M)) - (p₀ : ℝ) / M| ≤ 1 / (M : ℝ) := by
  have hdiff : (∑ q : α, z.1 q * ((coord q : ℝ) / M)) - (p₀ : ℝ) / M =
      ∑ q : α, z.1 q * (((coord q : ℝ) - (p₀ : ℝ)) / M) := by
    have h1 : (p₀ : ℝ) / M = ∑ q : α, z.1 q * ((p₀ : ℝ) / M) := by
      rw [← Finset.sum_mul, sum_realization_fintype, one_mul]
    conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ q : α, |z.1 q * (((coord q : ℝ) - (p₀ : ℝ)) / M)| ≤
        ∑ q : α, z.1 q * (1 / (M : ℝ)) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : q ∈ z.1.support
      · rw [abs_mul, abs_of_nonneg (Realization.nonneg _ z q)]
        refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ z q)
        rw [abs_div, show |(M : ℝ)| = M from abs_of_pos (Nat.cast_pos.mpr hM)]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
        have hqp := hstep q hq
        exact abs_le.mpr ⟨by exact_mod_cast (by omega : -(1 : ℤ) ≤ (coord q : ℤ) - (p₀ : ℤ)),
          by exact_mod_cast (by omega : (coord q : ℤ) - (p₀ : ℤ) ≤ 1)⟩
      · simp [Finsupp.notMem_support_iff.mp hq]
    _ = 1 / (M : ℝ) := by rw [← Finset.sum_mul, sum_realization_fintype, one_mul]

/-- Every point in the open star of a grid vertex `p` in `|I_{m, n}|` has `ℓ_∞`-distance at most
`max (1 / m) (1 / n)` from the image of `p` in `I^(Fin 2)`. -/
theorem dist_rectTriangulationHomeomorph_vertex_le_of_mem_openStarRealization {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {p : Fin (m + 1) × Fin (n + 1)}
    {z : Realization (rectTriangulation m n)}
    (hz : z ∈ (rectTriangulation m n).openStarRealization p) :
    dist (rectTriangulationHomeomorph hm hn z)
      (rectTriangulationHomeomorph hm hn ((rectTriangulation m n).vertex p)) ≤
      max (1 / (m : ℝ)) (1 / (n : ℝ)) := by
  have hp_mem : p ∈ z.1.support :=
    ((rectTriangulation m n).mem_openStarRealization_iff_mem_support).mp hz
  have hstep := (mem_rectTriangulation.mp (support_mem (rectTriangulation m n) z)).1.2
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [rectTriangulationHomeomorph_apply_zero_coe hm hn,
      rectTriangulationHomeomorph_vertex_zero_coe hm hn]
    exact (abs_weighted_coord_sub_le z hm (fun q ↦ q.1.val) p.1.val
      fun q hq ↦ (hstep q hq p hp_mem).1).trans (le_max_left _ _)
  · rw [rectTriangulationHomeomorph_apply_one_coe hm hn,
      rectTriangulationHomeomorph_vertex_one_coe hm hn]
    exact (abs_weighted_coord_sub_le z hn (fun q ↦ q.2.val) p.2.val
      fun q hq ↦ (hstep q hq p hp_mem).2).trans (le_max_right _ _)

/-- Spatial realization `|g| : (I², ∂I²) → (|X|, x₀)` of a triangulated sphere
`g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` as a `2`-dimensional generalized loop. -/
def TriangulatedSphere.toGenLoop {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n : ℕ} (g : TriangulatedSphere X x₀ m n) :
    Ω^ (Fin 2) (Realization X) (X.vertex x₀) :=
  ⟨g.toSimplicialMap.realizationMap.comp (cubeToRectTriangulation m n), fun y hy ↦ by
    have hbd := support_cubeToRectTriangulation_mem_rectBoundary_of_mem_boundary (m := m) (n := n)
      hy
    have himg : (g.toSimplicialMap.realizationMap (cubeToRectTriangulation m n y)).1.support =
        {x₀} := by
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
      exact mem_ofVertex_iff.mp (g.mapsSubcomplex_rectBoundary.map_face hbd)
    exact Realization.eq_vertex_of_support_eq X _ himg⟩

@[simp] theorem TriangulatedSphere.toGenLoop_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (g : TriangulatedSphere X x₀ m n)
    (y : I^(Fin 2)) :
    g.toGenLoop y = g.toSimplicialMap.realizationMap (cubeToRectTriangulation m n y) := by rfl

@[simp] theorem TriangulatedSphere.toGenLoop_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    (TriangulatedSphere.const X x₀ m n).toGenLoop = GenLoop.const := by
  ext y
  rw [TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toSimplicialMap_const,
    SimplicialMap.realizationMap_const]
  rfl

/-! ### 3. Closed Carrier, Open Stars, and Straight-Line Relative Homotopy -/

/-- Closed-carrier relation `w ∈ \mathrm{carr}_X(z)` on `Realization X`: `w` belongs to the
closed simplex spanned by the minimal carrier face `X.carrier z` of `z`. -/
def MemClosedCarrier {ι : Type*} (X : AbstractSimplicialComplex ι)
    (w z : Realization X) : Prop :=
  w ∈ Set.range (faceInclusion X (X.carrier z))

theorem memClosedCarrier_def {ι : Type*} (X : AbstractSimplicialComplex ι)
    (w z : Realization X) :
    MemClosedCarrier X w z ↔ w ∈ Set.range (faceInclusion X (X.carrier z)) := Iff.rfl

@[simp] theorem memClosedCarrier_iff_support_subset {ι : Type*}
    {X : AbstractSimplicialComplex ι} {w z : Realization X} :
    MemClosedCarrier X w z ↔ w.1.support ⊆ z.1.support := by
  rw [memClosedCarrier_def]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← hu, faceInclusion_val, ← carrier_val X z]; exact StandardSimplex.support_subset u
  · let u : StandardSimplex (X.carrier z).1 := ⟨w.1, by
      simp only [Finset.coe_image]; rw [mem_standardSimplex_iff, carrier_val]
      exact ⟨Realization.nonneg X w, Realization.sum_eq_one X w, hsub⟩⟩
    exact ⟨u, Subtype.ext (faceInclusion_val X (X.carrier z) u)⟩

@[refl] theorem MemClosedCarrier.refl {ι : Type*} {X : AbstractSimplicialComplex ι}
    (z : Realization X) : MemClosedCarrier X z z :=
  memClosedCarrier_iff_support_subset.mpr Finset.Subset.rfl

theorem MemClosedCarrier.trans {ι : Type*} {X : AbstractSimplicialComplex ι}
    {u w z : Realization X} (h₁ : MemClosedCarrier X u w) (h₂ : MemClosedCarrier X w z) :
    MemClosedCarrier X u z :=
  memClosedCarrier_iff_support_subset.mpr
    ((memClosedCarrier_iff_support_subset.mp h₁).trans
      (memClosedCarrier_iff_support_subset.mp h₂))

/-- Realizations of simplicial maps preserve closed-carrier containment `MemClosedCarrier`. -/
theorem MemClosedCarrier.realizationMap {ι κ : Type*} [DecidableEq κ]
    {X : AbstractSimplicialComplex ι} {Y : AbstractSimplicialComplex κ}
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    {w z : Realization X} (h : MemClosedCarrier X w z) :
    MemClosedCarrier Y (φ.realizationMap w) (φ.realizationMap z) := by
  rw [memClosedCarrier_iff_support_subset,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  exact Finset.image_subset_image (memClosedCarrier_iff_support_subset.mp h)

/-- A vertex `v` lies in the closed carrier `\mathrm{carr}_X(z)` if and only if `z` belongs to the
open star `X.openStarRealization v`. -/
theorem vertex_memClosedCarrier_iff_mem_openStarRealization {ι : Type*}
    {X : AbstractSimplicialComplex ι} {v : ι} {z : Realization X} :
    MemClosedCarrier X (X.vertex v) z ↔ z ∈ X.openStarRealization v := by
  rw [memClosedCarrier_iff_support_subset, support_vertex, Finset.singleton_subset_iff,
    X.mem_openStarRealization_iff_mem_support]

/-- Characterization of the open star `X.openStarRealization v` as the set of points `z : |X|`
whose closed carrier contains `X.vertex v`. -/
theorem openStarRealization_eq_setOf_vertex_memClosedCarrier {ι : Type*}
    (X : AbstractSimplicialComplex ι) (v : ι) :
    X.openStarRealization v = {z : Realization X | MemClosedCarrier X (X.vertex v) z} := by
  ext z; exact vertex_memClosedCarrier_iff_mem_openStarRealization.symm

/-- Each open vertex star `X.openStarRealization v` is an open subset of `Realization X`. -/
theorem isOpen_openStarRealization_cover {ι : Type*} (X : AbstractSimplicialComplex ι) (v : ι) :
    IsOpen (X.openStarRealization v) :=
  X.isOpen_openStarRealization v

/-- The open stars `{X.openStarRealization v | v : ι}` of the vertices of `X` cover
`Realization X`. -/
theorem iUnion_openStarRealization_cover {ι : Type*} (X : AbstractSimplicialComplex ι) :
    (⋃ v : ι, X.openStarRealization v) = Set.univ :=
  X.iUnion_openStarRealization

/-- Every face `τ ∈ X` is the exact barycentric support of its barycenter in `Realization X`. -/
theorem exists_realization_support_eq {ι : Type*} {X : AbstractSimplicialComplex ι}
    {τ : Finset ι} (hτ : τ ∈ X) :
    ∃ z : Realization X, z.1.support = τ := by
  let z : Realization X :=
    faceInclusion X ⟨τ, hτ⟩ ⟨faceBarycenter X ⟨τ, hτ⟩, faceBarycenter_mem X ⟨τ, hτ⟩⟩
  have hne : τ.Nonempty := (X.isRelLowerSet_faces hτ).1
  have hcard_ne : (τ.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hne.card_pos.ne')
  exact ⟨z, by ext v; simp [z, faceBarycenter_apply, hcard_ne]⟩

/-- Straight-line relative homotopy on an arbitrary weak realization `Realization X` (with zero
finiteness assumptions on `X`): if `f₀, f₁ : (I^N, ∂I^N) → (|X|, x₀)` satisfy
`(f₀ y).1.support ∪ (f₁ y).1.support ∈ X` for every `y`, then `GenLoop.Homotopic f₀ f₁`. -/
theorem genLoop_homotopic_of_support_union_mem {N ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {f₀ f₁ : Ω^ N (Realization X) (X.vertex x₀)}
    (hsupp : ∀ y : I^N, (f₀ y).1.support ∪ (f₁ y).1.support ∈ X) :
    GenLoop.Homotopic f₀ f₁ := by
  have hs_compact : IsCompact (Set.range f₀ ∪ Set.range f₁) :=
    (isCompact_range f₀.1.continuous).union (isCompact_range f₁.1.continuous)
  obtain ⟨V, hV⟩ := X.exists_finset_support_subset_of_isCompact hs_compact
  let L : PreAbstractSimplicialComplex ι :=
    { faces := {τ ∈ X.faces | τ ⊆ V}
      isRelLowerSet_faces := fun _ hτ ↦
        ⟨(X.isRelLowerSet_faces hτ.1).1,
          fun _ hρτ hne ↦ ⟨(X.isRelLowerSet_faces hτ.1).2 hρτ hne, hρτ.trans hτ.2⟩⟩ }
  have hLX : L ≤ X.toPreAbstractSimplicialComplex := fun _ hτ ↦ hτ.1
  have hLfin : L.faces.Finite :=
    V.powerset.finite_toSet.subset fun _ hτ ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ.2)
  let SV : Set (Realization X) := {z : Realization X | z.1.support ∈ L}
  have hemb : Topology.IsEmbedding (fun z : SV ↦ (z.1.1 : ι → ℝ)) :=
    (X.isClosedEmbedding_realization_coe_restrict
      (X.isCompact_setOf_support_mem hLX hLfin)).toIsEmbedding
  have hpt : ∀ (t : unitInterval) (y : I^N),
      ∃ z : SV, z.1.1 = (1 - (t : ℝ)) • (f₀ y).1 + (t : ℝ) • (f₁ y).1 := by
    intro t y
    let τ : Finset ι := (f₀ y).1.support ∪ (f₁ y).1.support
    let u₀ : StandardSimplex τ := ⟨(f₀ y).1, by
      simp only [Finset.coe_image]
      refine convexHull_mono (Set.image_mono Finset.subset_union_left) ?_
      simpa only [Finset.coe_image, carrier_val] using mem_convexHull_carrier X (f₀ y)⟩
    let u₁ : StandardSimplex τ := ⟨(f₁ y).1, by
      simp only [Finset.coe_image]
      refine convexHull_mono (Set.image_mono Finset.subset_union_right) ?_
      simpa only [Finset.coe_image, carrier_val] using mem_convexHull_carrier X (f₁ y)⟩
    let z₀ : Realization X := faceInclusion X ⟨τ, hsupp y⟩ (StandardSimplex.lineMap u₀ u₁ t)
    have hz₀_sub : z₀.1.support ⊆ V :=
      (show z₀.1.support ⊆ τ by
        simpa [z₀] using StandardSimplex.support_subset (StandardSimplex.lineMap u₀ u₁ t)).trans
        (Finset.union_subset (hV (f₀ y) (Or.inl ⟨y, rfl⟩)) (hV (f₁ y) (Or.inr ⟨y, rfl⟩)))
    exact ⟨⟨z₀, ⟨support_mem X z₀, hz₀_sub⟩⟩,
      by simp [z₀, u₀, u₁, AffineMap.lineMap_apply_module]⟩
  let H_SV : unitInterval × (I^N) → SV := fun p ↦ Classical.choose (hpt p.1 p.2)
  have hH_SV_val : ∀ p : unitInterval × (I^N),
      (H_SV p).1.1 = (1 - (p.1 : ℝ)) • (f₀ p.2).1 + (p.1 : ℝ) • (f₁ p.2).1 :=
    fun p ↦ Classical.choose_spec (hpt p.1 p.2)
  have hH_cont : Continuous (fun p : unitInterval × (I^N) ↦ (H_SV p).1) := by
    refine continuous_subtype_val.comp (hemb.continuous_iff.mpr (continuous_pi fun v ↦ ?_))
    have hfun : (fun a : unitInterval × (I^N) ↦ ((fun z : SV ↦ (z.1.1 : ι → ℝ)) ∘ H_SV) a v) =
        fun p ↦ (1 - (p.1 : ℝ)) * (f₀ p.2).1 v + (p.1 : ℝ) * (f₁ p.2).1 v :=
      funext fun p ↦ by change (H_SV p).1.1 v = _; simp [hH_SV_val p]
    rw [hfun]
    have ht : Continuous (fun p : unitInterval × (I^N) ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hf₀ : Continuous (fun p : unitInterval × (I^N) ↦ (f₀ p.2).1 v) :=
      ((continuous_apply v).comp (continuous_realization_coe X)).comp
        (f₀.1.continuous.comp continuous_snd)
    have hf₁ : Continuous (fun p : unitInterval × (I^N) ↦ (f₁ p.2).1 v) :=
      ((continuous_apply v).comp (continuous_realization_coe X)).comp
        (f₁.1.continuous.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hf₀).add (ht.mul hf₁)
  refine ⟨{
    toContinuousMap := ⟨fun p ↦ (H_SV p).1, hH_cont⟩
    map_zero_left := fun y ↦ Subtype.ext (by
      change (H_SV (0, y)).1.1 = (f₀ y).1; simp [hH_SV_val (0, y)])
    map_one_left := fun y ↦ Subtype.ext (by
      change (H_SV (1, y)).1.1 = (f₁ y).1; simp [hH_SV_val (1, y)])
    prop' := fun t y hy ↦ Subtype.ext (by
      change (H_SV (t, y)).1.1 = (f₀ y).1
      rw [hH_SV_val (t, y)]; dsimp only
      rw [GenLoop.boundary f₀ y hy, GenLoop.boundary f₁ y hy, ← add_smul, sub_add_cancel,
        one_smul]) }⟩

end

end Papers.arxiv_2503_23651
