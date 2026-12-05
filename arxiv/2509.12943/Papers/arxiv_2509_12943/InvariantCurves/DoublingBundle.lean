module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CharacteristicClass.OrthogonalCocycle
public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Topology.Covering.DoubleCover
public import PaperLib.Topology.Covering.Section
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2509_12943.InvariantCurves.PoincareModels
public import Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Covering.Basic

/-!
# Doubling Tangent Line Bundles, Holonomy Dichotomy, Gardini–Sushko, and Lyapunov Obstruction

Formalization of the doubling tangent line bundle classification via the topological Čech first
Stiefel–Whitney class $w_1$, the strip boundary double cover and its continuous-section /
connectedness characterization, discrete eigenvector chain holonomy and angle-sum holonomy
($\bmod\; 2\pi$), structural analysis of the Gardini–Sushko third-eigenvalue prediction, and the
$\omega$-limit set obstruction for the Dominant Lyapunov Bundle on resonant ICCs.

## Main declarations

* `circleCoverIndex`, `circleCoverIndex_mem`, `IsCylindricalDoubling`, `IsMobiusDoubling`,
  `isCylindricalDoubling_or_isMobiusDoubling`, `isCylindricalDoubling_iff_firstCechSW_eq_zero`,
  `isMobiusDoubling_iff_firstCechSW_ne_zero`, `isCylindricalDoubling_iff_gaugeEquiv_trivial`.
* `doublingBoundaryCore`, `DoublingBoundary`, `doublingBoundaryProj`,
  `isDoubleCover_doublingBoundaryProj`, `doublingBoundary_cylindrical_split`,
  `doublingBoundary_exists_section_iff_isCylindricalDoubling`,
  `isDoubleCover_preconnected_iff_no_section`, `isMobiusDoubling_iff_gaugeEquiv_mobius`,
  `doublingBoundary_mobius_connected_doubleCover`.
* `chainHolonomySign`, `chainHolonomySign_eq_one_or_neg_one`, `chainHolonomySign_gauge_invariant`,
  `chainToOrthogonalCocycle`, `isCylindricalDoubling_chainToOrthogonalCocycle_iff`,
  `isMobiusDoubling_chainToOrthogonalCocycle_iff`, `cumulativeAngleSum_mod_twoPi_eq_zero_or_pi`.
* `IsDiscreteDoublingChain`, `GardiniSushkoPrediction`,
  `not_gardiniSushkoPrediction_of_cylindrical_neg_rad`,
  `not_gardiniSushkoPrediction_of_mobius_pos_rad`,
  `chainHolonomySign_eq_one_of_forall_pos_inner`, `gardiniSushkoPrediction_decoupledLinearMap`,
  `periodicOrbitSet`, `omegaLimitSet`, `omegaLimitSet_subset_periodicOrbitSet`,
  `firstCechSW_eq_zero_of_discreteTopology`, `isTopOrthogonalOrientable_of_discreteTopology`,
  `dominantLyapunovBundle_resonant_obstruction`.

## Source correspondence

- Specification file: `main.tex`.
- Section 2.2: `IsDiscreteDoublingChain`, `GardiniSushkoPrediction`,
  `not_gardiniSushkoPrediction_of_cylindrical_neg_rad`,
  `not_gardiniSushkoPrediction_of_mobius_pos_rad`, `gardiniSushkoPrediction_decoupledLinearMap`.
- Section 2.3: `periodicOrbitSet`, `omegaLimitSet`,
  `omegaLimitSet_subset_periodicOrbitSet`, `dominantLyapunovBundle_resonant_obstruction`.
- Section 3.1, 3.2 & 3.4: `IsCylindricalDoubling`, `IsMobiusDoubling`, `doublingBoundaryCore`,
  `doublingBoundary_cylindrical_split`, `doublingBoundary_mobius_connected_doubleCover`,
  `chainHolonomySign`, `cumulativeAngleSum_mod_twoPi_eq_zero_or_pi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open AlgebraicTopology Bundle Dynamics Function Matrix Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 2: Doubling tangent line bundle, $w_1$ dichotomy, and strip boundary -/

section DoublingLineBundle

/-- Chart selector for the two-arc open cover `circleTwoCover` of `Sphere1`. -/
noncomputable def circleCoverIndex (u : Sphere1) : Fin 2 :=
  if (-1 / 2 : ℝ) < u.1 1 then 0 else 1

/-- Definitional unfolding of `circleCoverIndex`. -/
lemma circleCoverIndex_def (u : Sphere1) :
    circleCoverIndex u = if (-1 / 2 : ℝ) < u.1 1 then 0 else 1 := rfl

/-- Every point `u : Sphere1` belongs to `circleTwoCover (circleCoverIndex u)`. -/
lemma circleCoverIndex_mem (u : Sphere1) : u ∈ circleTwoCover (circleCoverIndex u) := by
  rw [circleCoverIndex_def]; split_ifs with h
  · exact h
  · rw [mem_circleTwoCover_one]; linarith

/-- A rank-1 orthogonal doubling line bundle on `circleTwoCover` is **cylindrical** (orientable)
when its $O(1)$-transition cocycle satisfies `IsTopOrthogonalOrientable`. -/
def IsCylindricalDoubling (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    Prop :=
  IsTopOrthogonalOrientable circleTwoCover c

/-- Definitional unfolding of `IsCylindricalDoubling`. -/
lemma isCylindricalDoubling_def (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsCylindricalDoubling c = IsTopOrthogonalOrientable circleTwoCover c := rfl

/-- Characterization of `IsCylindricalDoubling`. -/
@[simp, grind =] lemma isCylindricalDoubling_iff
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsCylindricalDoubling c ↔ IsTopOrthogonalOrientable circleTwoCover c := Iff.rfl

/-- A rank-1 orthogonal doubling line bundle on `circleTwoCover` is **Möbius** (non-orientable)
when its $O(1)$-transition cocycle fails `IsTopOrthogonalOrientable`. -/
def IsMobiusDoubling (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) : Prop :=
  ¬ IsTopOrthogonalOrientable circleTwoCover c

/-- Definitional unfolding of `IsMobiusDoubling`. -/
lemma isMobiusDoubling_def (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsMobiusDoubling c = ¬ IsTopOrthogonalOrientable circleTwoCover c := rfl

/-- Characterization of `IsMobiusDoubling`. -/
@[simp, grind =] lemma isMobiusDoubling_iff
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsMobiusDoubling c ↔ ¬ IsTopOrthogonalOrientable circleTwoCover c := Iff.rfl

/-- Every doubling tangent line bundle is either cylindrical or Möbius, and never both. -/
theorem isCylindricalDoubling_or_isMobiusDoubling
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    (IsCylindricalDoubling c ∨ IsMobiusDoubling c) ∧
      ¬ (IsCylindricalDoubling c ∧ IsMobiusDoubling c) :=
  ⟨em _, fun ⟨hc, hm⟩ ↦ hm hc⟩

/-- Cylindrical doubling is equivalent to vanishing of the Čech first Stiefel–Whitney class
$w_1(c) = 0$. -/
theorem isCylindricalDoubling_iff_firstCechSW_eq_zero
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    IsCylindricalDoubling c ↔ firstCechSW circleTwoCover hc = 0 :=
  isTopOrthogonalOrientable_iff_firstCechSW_eq_zero (by decide) circleTwoCover hc

/-- Möbius doubling is equivalent to non-vanishing of the Čech first Stiefel–Whitney class
$w_1(c) \neq 0$. -/
theorem isMobiusDoubling_iff_firstCechSW_ne_zero
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    IsMobiusDoubling c ↔ firstCechSW circleTwoCover hc ≠ 0 := by
  rw [isMobiusDoubling_iff, ← isCylindricalDoubling_iff,
    isCylindricalDoubling_iff_firstCechSW_eq_zero hc]

/-- Since `SO(1)` is a subsingleton, cylindrical doubling is equivalent to topological $O(1)$-gauge
equivalence to the trivial cocycle. -/
theorem isCylindricalDoubling_iff_gaugeEquiv_trivial
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsCylindricalDoubling c ↔ AreTopOrthogonalGaugeEquiv circleTwoCover c
      (OrthogonalCocycle.trivial (Fin 2) Sphere1 1) := by
  constructor
  · rintro ⟨c', ⟨h, hh_c, hh_eq⟩, hSO⟩
    refine ⟨h, hh_c, fun i j x hi hj ↦ ?_⟩
    have hc1_so : (⟨(c' i j x).1, hSO i j x hi hj⟩ :
        Matrix.specialOrthogonalGroup (Fin 1) ℝ) = 1 := Subsingleton.elim _ _
    have hc1 : c' i j x = 1 :=
      Subtype.ext (congrArg (fun g : Matrix.specialOrthogonalGroup (Fin 1) ℝ ↦ g.1) hc1_so)
    rw [OrthogonalCocycle.trivial_apply, ← hc1, hh_eq i j x hi hj]
  · intro hg
    exact ⟨OrthogonalCocycle.trivial (Fin 2) Sphere1 1, hg, fun _ _ _ _ _ ↦ one_mem _⟩

private lemma sphere0_coord0_eq_one_or_neg_one (v : Sphere0) : v.1 0 = 1 ∨ v.1 0 = -1 := by
  have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp v.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  exact sq_eq_one_iff.mp h

private noncomputable def sphere0Pos : Sphere0 :=
  ⟨!₂[1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp⟩

private noncomputable def sphere0Neg : Sphere0 :=
  ⟨!₂[-1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp⟩

private lemma sphere0_eq_pos_or_neg (v : Sphere0) : v = sphere0Pos ∨ v = sphere0Neg := by
  rcases sphere0_coord0_eq_one_or_neg_one v with h | h
  · left; apply Subtype.ext; ext i; fin_cases i; exact h
  · right; apply Subtype.ext; ext i; fin_cases i; exact h

private lemma orthogonalGroup_fin_one_eq_one_or_refl (g : Matrix.orthogonalGroup (Fin 1) ℝ) :
    g = 1 ∨ g = orthogonalCoordRefl 1 := by
  rcases orthogonalGroup_det_eq_one_or_neg_one g with hd | hd
  · left; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using hd
  · right; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one, orthogonalCoordRefl_coe] using hd

private lemma orth1_mul_self (g : Matrix.orthogonalGroup (Fin 1) ℝ) : g * g = 1 := by
  rcases orthogonalGroup_fin_one_eq_one_or_refl g with rfl | rfl
  · exact one_mul 1
  · exact orthogonalCoordRefl_mul_self 1

private lemma orth1_inv_eq (g : Matrix.orthogonalGroup (Fin 1) ℝ) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (orth1_mul_self g)

private lemma orth1_mul_comm (g₁ g₂ : Matrix.orthogonalGroup (Fin 1) ℝ) : g₁ * g₂ = g₂ * g₁ := by
  rcases orthogonalGroup_fin_one_eq_one_or_refl g₁ with rfl | rfl <;>
    rcases orthogonalGroup_fin_one_eq_one_or_refl g₂ with rfl | rfl <;> simp

private lemma orth1_refl_ne_one : orthogonalCoordRefl 1 ≠ 1 := fun h ↦ by
  have := congrArg orthogonalDetBit h; simp at this

private lemma orth1_refl_smul_pos : orthogonalCoordRefl 1 • sphere0Pos = sphere0Neg := by
  apply Subtype.ext; ext i; fin_cases i
  simp [sphere0Pos, sphere0Neg, orthogonalCoordRefl_coe, orthogonalEuclideanIsometry_apply,
    Matrix.mulVec, dotProduct]

private lemma smul_sphere0Pos_eq (g : Matrix.orthogonalGroup (Fin 1) ℝ) (v : Sphere0) :
    g • sphere0Pos = v ↔ g = (if v.1 0 = 1 then 1 else orthogonalCoordRefl 1) := by
  have hpos1 : sphere0Pos.1 0 = 1 := rfl
  have hneg1 : sphere0Neg.1 0 = -1 := rfl
  have hpn : sphere0Pos ≠ sphere0Neg := fun h ↦ by
    have := congrArg (fun x : Sphere0 ↦ x.1 0) h; norm_num [hpos1, hneg1] at this
  rcases sphere0_eq_pos_or_neg v with rfl | rfl <;>
    rcases orthogonalGroup_fin_one_eq_one_or_refl g with rfl | rfl
  · simp [hpos1]
  · simp [hpos1, orth1_refl_smul_pos, hpn.symm, orth1_refl_ne_one]
  · simp [hneg1, one_smul, hpn, orth1_refl_ne_one.symm]; norm_num
  · simp [hneg1, orth1_refl_smul_pos]; norm_num

private noncomputable def sphere0EquivFin2 : Sphere0 ≃ Fin 2 where
  toFun v := if v.1 0 = 1 then 0 else 1
  invFun i := if i = 0 then sphere0Pos else sphere0Neg
  left_inv v := by
    rcases sphere0_eq_pos_or_neg v with rfl | rfl
    · simp [sphere0Pos]
    · simp [sphere0Neg]; norm_num
  right_inv i := by
    fin_cases i
    · simp [sphere0Pos]
    · simp [sphere0Neg]; norm_num

private instance instFiniteSphere0 : Finite Sphere0 := Finite.of_equiv _ sphere0EquivFin2.symm

private lemma discreteTopology_sphere0 : DiscreteTopology Sphere0 := inferInstance

private lemma natCard_sphere0 : Nat.card Sphere0 = 2 :=
  (Nat.card_congr sphere0EquivFin2).trans (Nat.card_fin 2)

private noncomputable def orth1EquivFin2 : Matrix.orthogonalGroup (Fin 1) ℝ ≃ Fin 2 where
  toFun g := if g = 1 then 0 else 1
  invFun i := if i = 0 then 1 else orthogonalCoordRefl 1
  left_inv g := by
    rcases orthogonalGroup_fin_one_eq_one_or_refl g with rfl | rfl <;> simp [orth1_refl_ne_one]
  right_inv i := by fin_cases i <;> simp [orth1_refl_ne_one]

private instance instFiniteOrth1 : Finite (Matrix.orthogonalGroup (Fin 1) ℝ) :=
  Finite.of_equiv _ orth1EquivFin2.symm

/-- Clutched `FiberBundleCore` of the unit $S^0$-strip boundary $S(L)$ over `Sphere1`
determined by an $O(1)$-cocycle `c`. -/
noncomputable def doublingBoundaryCore
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    FiberBundleCore (Fin 2) Sphere1 Sphere0 :=
  hc.sphereBundleCore isOpen_circleTwoCover circleCoverIndex circleCoverIndex_mem

/-- Total space of the unit $S^0$-strip boundary $S(L)$ over `Sphere1`. -/
abbrev DoublingBoundary
    (c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ)
    (hc : IsTopOrthogonalCocycle circleTwoCover c) : Type :=
  TotalSpace Sphere0 (doublingBoundaryCore c hc).Fiber

/-- Canonical bundle projection `DoublingBoundary c hc → Sphere1`. -/
def doublingBoundaryProj
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    DoublingBoundary c hc → Sphere1 :=
  TotalSpace.proj

/-- Definitional unfolding of `doublingBoundaryProj`. -/
lemma doublingBoundaryProj_def
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    doublingBoundaryProj hc = TotalSpace.proj := rfl

/-- The strip boundary projection `doublingBoundaryProj hc : DoublingBoundary c hc → Sphere1` is
always a two-sheeted covering map (`IsDoubleCover`). -/
theorem isDoubleCover_doublingBoundaryProj
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    IsDoubleCover (doublingBoundaryProj hc) := by
  have _ : DiscreteTopology Sphere0 := discreteTopology_sphere0
  rw [isDoubleCover_iff]
  refine ⟨FiberBundle.isCoveringMap, fun u ↦ ?_⟩
  let e : doublingBoundaryProj hc ⁻¹' {u} ≃ Sphere0 :=
    { toFun := fun p ↦ p.1.2
      invFun := fun v ↦ ⟨⟨u, v⟩, rfl⟩
      left_inv := fun ⟨⟨_, v⟩, hv⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans natCard_sphere0

private noncomputable abbrev trivialDoublingCore :
    FiberBundleCore (Fin 2) Sphere1 Sphere0 :=
  doublingBoundaryCore (OrthogonalCocycle.trivial (Fin 2) Sphere1 1)
    (isTopOrthogonalCocycle_trivial circleTwoCover 1)

private noncomputable def trivialDoublingBoundaryHomeomorph :
    DoublingBoundary (OrthogonalCocycle.trivial (Fin 2) Sphere1 1)
      (isTopOrthogonalCocycle_trivial circleTwoCover 1) ≃ₜ Sphere1 × Sphere0 := by
  let fwd : TotalSpace Sphere0 trivialDoublingCore.Fiber → Sphere1 × Sphere0 :=
    fun p ↦ (p.proj, (trivialDoublingCore.localTriv (circleCoverIndex p.proj) p).2)
  let bwd : Sphere1 × Sphere0 → TotalSpace Sphere0 trivialDoublingCore.Fiber :=
    fun q ↦ (trivialDoublingCore.localTriv (circleCoverIndex q.1)).toOpenPartialHomeomorph.symm q
  have hbase : ∀ i : Fin 2, (trivialDoublingCore.localTriv i).baseSet = circleTwoCover i :=
    fun i ↦ TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet _ _ _ _ _ _ _ _ i
  have htriv_eq : ∀ (i j : Fin 2) (p : TotalSpace Sphere0 trivialDoublingCore.Fiber),
      p.proj ∈ circleTwoCover i → p.proj ∈ circleTwoCover j →
        (trivialDoublingCore.localTriv i p).2 = (trivialDoublingCore.localTriv j p).2 :=
    fun i j p _ _ ↦ by
      rw [FiberBundleCore.localTriv_apply, FiberBundleCore.localTriv_apply]
      have hc_triv : ∀ (a b : Fin 2) (u : Sphere1) (v : Sphere0),
          trivialDoublingCore.coordChange a b u v = v := fun a b u v ↦ by
        simp only [trivialDoublingCore, doublingBoundaryCore,
          IsTopOrthogonalCocycle.sphereBundleCore_coordChange, OrthogonalCocycle.trivial_apply,
          one_smul]
      let v : Sphere0 := p.2
      change trivialDoublingCore.coordChange (trivialDoublingCore.indexAt p.proj) i p.proj v =
        trivialDoublingCore.coordChange (trivialDoublingCore.indexAt p.proj) j p.proj v
      rw [hc_triv, hc_triv]
  have hsymm_eq : ∀ (i j : Fin 2) (q : Sphere1 × Sphere0),
      q.1 ∈ circleTwoCover i → q.1 ∈ circleTwoCover j →
        (trivialDoublingCore.localTriv i).toOpenPartialHomeomorph.symm q =
          (trivialDoublingCore.localTriv j).toOpenPartialHomeomorph.symm q :=
    fun i j ⟨q1, q2⟩ hi hj ↦ by
      rw [trivialDoublingCore.localTriv_symm_apply, trivialDoublingCore.localTriv_symm_apply]
      have hc_triv : ∀ (a b : Fin 2) (u : Sphere1) (v : Sphere0),
          trivialDoublingCore.coordChange a b u v = v := fun a b u v ↦ by
        simp only [trivialDoublingCore, doublingBoundaryCore,
          IsTopOrthogonalCocycle.sphereBundleCore_coordChange, OrthogonalCocycle.trivial_apply,
          one_smul]
      congr 1; exact (hc_triv _ _ _ _).trans (hc_triv _ _ _ _).symm
  have hcont_fwd : Continuous fwd := by
    refine Continuous.prodMk (FiberBundle.continuous_proj Sphere0 trivialDoublingCore.Fiber) ?_
    rw [continuous_iff_continuousAt]; intro p₀
    let i := circleCoverIndex p₀.proj
    have hsource : (trivialDoublingCore.localTriv i).source =
        TotalSpace.proj ⁻¹' circleTwoCover i := by
      rw [Trivialization.source_eq, hbase]
    have hU : TotalSpace.proj ⁻¹' circleTwoCover i ∈ 𝓝 p₀ :=
      (FiberBundle.continuous_proj Sphere0 trivialDoublingCore.Fiber).continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem p₀.proj))
    have hloc : ContinuousAt
        (fun p : TotalSpace Sphere0 trivialDoublingCore.Fiber ↦
          (trivialDoublingCore.localTriv i p).2) p₀ :=
      continuous_snd.continuousAt.comp ((trivialDoublingCore.localTriv i).continuousOn.continuousAt
        (by rw [hsource]; exact hU))
    refine hloc.congr (Filter.eventually_of_mem hU fun p hp ↦ ?_)
    exact htriv_eq i (circleCoverIndex p.proj) p hp (circleCoverIndex_mem p.proj)
  have hcont_inv : Continuous bwd := by
    rw [continuous_iff_continuousAt]; intro q₀
    let i := circleCoverIndex q₀.1
    have htarget : (trivialDoublingCore.localTriv i).target = circleTwoCover i ×ˢ Set.univ := by
      rw [Trivialization.target_eq, hbase]
    have hU : Prod.fst ⁻¹' circleTwoCover i ∈ 𝓝 q₀ :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_circleTwoCover i).mem_nhds (circleCoverIndex_mem q₀.1))
    have hloc : ContinuousAt (fun q : Sphere1 × Sphere0 ↦
        (trivialDoublingCore.localTriv i).toOpenPartialHomeomorph.symm q) q₀ :=
      (trivialDoublingCore.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        (htarget ▸ (isOpen_circleTwoCover i |>.prod isOpen_univ).mem_nhds
          ⟨circleCoverIndex_mem q₀.1, trivial⟩)
    refine hloc.congr (Filter.eventually_of_mem hU fun q hq ↦ ?_)
    exact hsymm_eq i (circleCoverIndex q.1) q hq (circleCoverIndex_mem q.1)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun p ↦ by
        dsimp only [fwd, bwd]
        have hp_src : p ∈ (trivialDoublingCore.localTriv (circleCoverIndex p.proj)).source := by
          rw [Trivialization.source_eq, hbase]; exact circleCoverIndex_mem p.proj
        have hfst : (trivialDoublingCore.localTriv (circleCoverIndex p.proj) p).1 = p.proj :=
          (trivialDoublingCore.localTriv (circleCoverIndex p.proj)).coe_fst hp_src
        conv_lhs => rw [← hfst]
        exact (trivialDoublingCore.localTriv (circleCoverIndex p.proj)).left_inv hp_src
      right_inv := fun q ↦ by
        dsimp only [fwd, bwd]
        have hq_tgt : q ∈ (trivialDoublingCore.localTriv (circleCoverIndex q.1)).target := by
          rw [Trivialization.target_eq, hbase]; exact ⟨circleCoverIndex_mem q.1, trivial⟩
        have hproj : ((trivialDoublingCore.localTriv
            (circleCoverIndex q.1)).toOpenPartialHomeomorph.symm q).proj = q.1 :=
          (trivialDoublingCore.localTriv (circleCoverIndex q.1)).proj_symm_apply hq_tgt
        rw [hproj]
        exact (trivialDoublingCore.localTriv (circleCoverIndex q.1)).right_inv hq_tgt
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_inv }

/-- If `IsCylindricalDoubling c`, the strip boundary splits over `Sphere1` as a trivial product
`Sphere1 × Sphere0`. -/
theorem doublingBoundary_cylindrical_split
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hcyl : IsCylindricalDoubling c) :
    ∃ H : DoublingBoundary c hc ≃ₜ Sphere1 × Sphere0,
      Prod.fst ∘ ⇑H = doublingBoundaryProj hc := by
  obtain ⟨h, hh_c, hh_eq⟩ := (isCylindricalDoubling_iff_gaugeEquiv_trivial c).mp hcyl
  let e1 := hc.sphereBundleHomeomorphOfGaugeEquiv isOpen_circleTwoCover circleCoverIndex
    circleCoverIndex_mem h hh_c hh_eq (isTopOrthogonalCocycle_trivial circleTwoCover 1)
  refine ⟨e1.trans trivialDoublingBoundaryHomeomorph, funext fun p ↦ ?_⟩
  let core := doublingBoundaryCore (OrthogonalCocycle.trivial (Fin 2) Sphere1 1)
    (isTopOrthogonalCocycle_trivial circleTwoCover 1)
  have h1 : (trivialDoublingBoundaryHomeomorph (e1 p)).1 = (e1 p).proj := rfl
  have h2 : (e1 p).proj = p.proj :=
    hc.proj_sphereBundleHomeomorphOfGaugeEquiv isOpen_circleTwoCover circleCoverIndex
      circleCoverIndex_mem h hh_c hh_eq (isTopOrthogonalCocycle_trivial circleTwoCover 1) p
  exact h1.trans h2

/-- The strip boundary `DoublingBoundary c hc` admits a continuous global section over `Sphere1`
if and only if `IsCylindricalDoubling c`. -/
theorem doublingBoundary_exists_section_iff_isCylindricalDoubling
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    (∃ s : Sphere1 → DoublingBoundary c hc,
        Continuous s ∧ doublingBoundaryProj hc ∘ s = id) ↔
      IsCylindricalDoubling c := by
  constructor
  · rintro ⟨s, hs_cont, hs_proj⟩
    rw [isCylindricalDoubling_iff_gaugeEquiv_trivial]
    let core := doublingBoundaryCore c hc
    let sgn : Sphere0 → Matrix.orthogonalGroup (Fin 1) ℝ :=
      fun v ↦ if v.1 0 = 1 then 1 else orthogonalCoordRefl 1
    let h : Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ :=
      fun i u ↦ sgn ((core.localTriv i (s u)).2)
    have hs_mem : ∀ u, (s u).proj = u := fun u ↦ congrFun hs_proj u
    have hbase : ∀ i : Fin 2, (core.localTriv i).baseSet = circleTwoCover i := fun i ↦
      TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet _ _ _ _ _ _ _ _ i
    have hh_c : ∀ i : Fin 2, ContinuousOn (h i) (circleTwoCover i) := fun i ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsec : Continuous (fun u : circleTwoCover i ↦ s u.1) :=
        hs_cont.comp continuous_subtype_val
      have hsource : (core.localTriv i).source = TotalSpace.proj ⁻¹' circleTwoCover i := by
        rw [Trivialization.source_eq, hbase]
      have hsub : ContinuousOn (fun p : DoublingBoundary c hc ↦ (core.localTriv i p).2)
          (TotalSpace.proj ⁻¹' circleTwoCover i) := by
        rw [← hsource]
        exact continuous_snd.comp_continuousOn (core.localTriv i).continuousOn
      have hc2 : Continuous (fun u : circleTwoCover i ↦ (core.localTriv i (s u.1)).2) :=
        hsub.comp_continuous hsec fun u ↦ by simp [hs_mem u.1, u.2]
      have _ : DiscreteTopology Sphere0 := discreteTopology_sphere0
      change Continuous (sgn ∘ fun u : circleTwoCover i ↦ (core.localTriv i (s u.1)).2)
      exact (continuous_of_discreteTopology : Continuous sgn).comp hc2
    refine ⟨h, hh_c, fun i j u hui huj ↦ ?_⟩
    let vi : Sphere0 := (core.localTriv i (s u)).2
    let vj : Sphere0 := (core.localTriv j (s u)).2
    have hcoord_change : vj = c i j u • vi := by
      have hcc := (core.localTriv i).coordChange_apply_snd (core.localTriv j)
        (by change (s u).proj ∈ (core.localTriv i).baseSet; rw [hbase, hs_mem u]; exact hui)
      change (core.localTriv i).coordChange (core.localTriv j) (s u).proj vi = vj at hcc
      rw [hs_mem u] at hcc
      have heq_cc : (core.localTriv i).coordChange (core.localTriv j) u vi = c j i u • vi :=
        TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_coordChange circleTwoCover
          (fun a b x ↦ c b a x) hc.swap_mul Sphere0 isOpen_circleTwoCover circleCoverIndex
          circleCoverIndex_mem hc.swap_cont i j ⟨hui, huj⟩ vi
      have hcji : c j i u = c i j u := by
        have h1 : c i j u * c j i u = 1 :=
          (hc.2.1 i j i u hui huj hui).trans (hc.1 i u hui)
        have hinv : c j i u = (c i j u)⁻¹ := eq_inv_of_mul_eq_one_right h1
        exact hinv.trans (orth1_inv_eq (c i j u))
      rw [hcji] at heq_cc
      exact hcc.symm.trans heq_cc
    have hsgn_i : sgn vi • sphere0Pos = vi := (smul_sphere0Pos_eq (sgn vi) vi).mpr rfl
    have hsgn_j : sgn vj • sphere0Pos = vj := (smul_sphere0Pos_eq (sgn vj) vj).mpr rfl
    have heq_sp : (c i j u * sgn vi) • sphere0Pos = sgn vj • sphere0Pos := by
      rw [mul_smul, hsgn_i, ← hcoord_change, hsgn_j]
    have hmul_eq : c i j u * sgn vi = sgn vj := by
      have h1 := (smul_sphere0Pos_eq (c i j u * sgn vi) (sgn vj • sphere0Pos)).mp heq_sp
      have h2 := (smul_sphere0Pos_eq (sgn vj) (sgn vj • sphere0Pos)).mp rfl
      exact h1.trans h2.symm
    rw [OrthogonalCocycle.trivial_apply]
    dsimp only [h]
    change 1 = sgn vi * c i j u * (sgn vj)⁻¹
    rw [← hmul_eq, orth1_mul_comm (sgn vi) (c i j u), mul_inv_cancel]
  · intro hcyl
    obtain ⟨H, hH⟩ := doublingBoundary_cylindrical_split hc hcyl
    refine ⟨fun u ↦ H.symm (u, sphere0Pos),
      H.symm.continuous.comp (continuous_id.prodMk continuous_const), funext fun u ↦ ?_⟩
    simpa [Function.comp_apply] using (congrFun hH (H.symm (u, sphere0Pos))).symm.trans
      (congrArg Prod.fst (H.apply_symm_apply (u, sphere0Pos)))

/-- **Connectedness vs. global-section dichotomy for double covers**: for any double cover
`p : E → X` over a nonempty preconnected base `X`, `E` is preconnected if and only if `p` admits
no continuous global section. -/
theorem isDoubleCover_preconnected_iff_no_section {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {p : E → X} (hp : IsDoubleCover p) :
    PreconnectedSpace E ↔ ¬ ∃ s : X → E, Continuous s ∧ p ∘ s = id := by
  constructor
  · rintro _ ⟨s, hs_cont, hs_left⟩
    have hs_inv : LeftInverse p s := fun x ↦ congrFun hs_left x
    have hclopen := hp.isCoveringMap.isClopen_range_of_leftInverse hs_cont hs_inv
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hne : (Set.range s).Nonempty := ⟨s x₀, x₀, rfl⟩
    have hu : Set.range s = Set.univ := hclopen.eq_univ hne
    have hmem : hp.sheetSwapFun (s x₀) ∈ Set.range s := hu ▸ Set.mem_univ _
    obtain ⟨y, hy⟩ := hmem
    have hyx : y = x₀ := by
      have hpy : p (s y) = p (hp.sheetSwapFun (s x₀)) := congrArg p hy
      rw [hp.proj_sheetSwapFun] at hpy
      exact (hs_inv y).symm.trans (hpy.trans (hs_inv x₀))
    rw [hyx] at hy
    exact hp.sheetSwapFun_ne_self (s x₀) hy.symm
  · intro hnos
    by_contra hnot
    rw [preconnectedSpace_iff_univ, isClopen_univ.not_isPreconnected_iff] at hnot
    obtain ⟨U, B, hU_cl, _, hU_ne, hB_ne, hdisj, huniv⟩ := hnot
    have hU_nu : U ≠ Set.univ := fun heq ↦ by
      obtain ⟨b, hb⟩ := hB_ne
      exact hdisj.notMem_of_mem_left (heq ▸ Set.mem_univ b) hb
    let σ := hp.sheetSwapHomeomorph
    have hσ_def : ∀ e : E, σ e = hp.sheetSwapFun e := fun e ↦ hp.sheetSwapHomeomorph_apply e
    have hσ_inv : ∀ e : E, σ (σ e) = e := fun e ↦ by
      rw [hσ_def, hσ_def, hp.sheetSwapFun_sheetSwapFun]
    have hσ_im : ∀ S : Set E, σ '' S = σ ⁻¹' S :=
      fun S ↦ congrFun (Set.image_eq_preimage_of_inverse hσ_inv hσ_inv) S
    have hσU_cl : IsClopen (σ '' U) := (hσ_im U).symm ▸ hU_cl.preimage σ.continuous
    have hclopen_inv : ∀ {S : Set E}, IsClopen S → σ '' S = S →
        p '' S = ∅ ∨ p '' S = Set.univ := fun {S} hS hinv ↦ by
      have ho1 : IsOpen (p '' S) := hp.isOpenQuotientMap.isOpenMap S hS.isOpen
      have hcompl : (p '' S)ᶜ = p '' (Sᶜ) := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
        constructor
        · intro hx
          obtain ⟨e, he⟩ := hp.surjective x
          exact ⟨e, fun heS ↦ hx e heS he, he⟩
        · rintro ⟨e, heS, rfl⟩ e' he' hpe
          rcases hp.eq_or_eq_sheetSwapFun_of_proj_eq hpe with rfl | heq
          · exact heS he'
          · have hσe : σ e' = e := by rw [hσ_def, heq, hp.sheetSwapFun_sheetSwapFun]
            exact heS (hinv ▸ ⟨e', he', hσe⟩)
      have hc1 : IsClosed (p '' S) := by
        rw [← isOpen_compl_iff, hcompl]
        exact hp.isOpenQuotientMap.isOpenMap (Sᶜ) hS.isClosed.isOpen_compl
      rcases (p '' S).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (IsClopen.eq_univ ⟨hc1, ho1⟩ h)
    let V := U ∩ σ '' U
    have hV_cl : IsClopen V := hU_cl.inter hσU_cl
    have hV_inv : σ '' V = V := by
      rw [Set.image_inter σ.injective,
        show σ '' (σ '' U) = U by rw [hσ_im, hσ_im]; ext e; simp [hσ_inv],
        Set.inter_comm]
    rcases hclopen_inv hV_cl hV_inv with hVe | hVu
    · let W := U ∪ σ '' U
      have hW_cl : IsClopen W := hU_cl.union hσU_cl
      have hW_inv : σ '' W = W := by
        rw [Set.image_union, show σ '' (σ '' U) = U by rw [hσ_im, hσ_im]; ext e; simp [hσ_inv],
          Set.union_comm]
      have hW_ne : (p '' W).Nonempty := let ⟨u, hu⟩ := hU_ne; ⟨p u, u, Or.inl hu, rfl⟩
      have hWu : p '' W = Set.univ := (hclopen_inv hW_cl hW_inv).resolve_left hW_ne.ne_empty
      have hV_empty : V = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
        have : p v ∈ p '' V := ⟨v, hv, rfl⟩
        rw [hVe] at this; exact this
      have huniq : ∀ x : X, ∃! e : E, e ∈ U ∧ p e = x := fun x ↦ by
        obtain ⟨w, hwW, hpw⟩ := hWu ▸ Set.mem_univ x
        have hex : ∃ e : E, e ∈ U ∧ p e = x := by
          rcases hwW with hwU | ⟨u, huU, rfl⟩
          · exact ⟨w, hwU, hpw⟩
          · exact ⟨u, huU, (hp.proj_sheetSwapFun u).symm.trans (hσ_def u ▸ hpw)⟩
        obtain ⟨e₀, he₀U, hpe₀⟩ := hex
        refine ⟨e₀, ⟨he₀U, hpe₀⟩, fun e₁ ⟨he₁U, hpe₁⟩ ↦ ?_⟩
        rcases hp.eq_or_eq_sheetSwapFun_of_proj_eq (hpe₁.trans hpe₀.symm) with rfl | heq
        · rfl
        · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hV_empty e₁
            ⟨he₁U, e₀, he₀U, (hσ_def e₀).trans heq.symm⟩
      let s : X → E := fun x ↦ (huniq x).choose
      have hs_spec : ∀ x, s x ∈ U ∧ p (s x) = x := fun x ↦ (huniq x).choose_spec.1
      have hs_left : p ∘ s = id := funext fun x ↦ (hs_spec x).2
      have hs_cont : Continuous s := by
        rw [continuous_def]; intro O hO
        have hpre : s ⁻¹' O = p '' (U ∩ O) := by
          ext x; constructor
          · intro hxO; exact ⟨s x, ⟨(hs_spec x).1, hxO⟩, (hs_spec x).2⟩
          · rintro ⟨e, ⟨heU, heO⟩, hpe⟩
            have he_eq : e = s x := (huniq x).choose_spec.2 e ⟨heU, hpe⟩
            simpa [← he_eq] using heO
        rw [hpre]; exact hp.isOpenQuotientMap.isOpenMap _ (hU_cl.isOpen.inter hO)
      exact hnos ⟨s, hs_cont, hs_left⟩
    · apply hU_nu; ext e; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      obtain ⟨v, hvV, hpv⟩ := hVu ▸ Set.mem_univ (p e)
      rcases hp.eq_or_eq_sheetSwapFun_of_proj_eq hpv.symm with rfl | heq
      · exact hvV.1
      · have heV : e ∈ V := hV_inv ▸ ⟨v, hvV, (hσ_def v).trans heq.symm⟩; exact heV.1

private lemma arcsin_neg_half : Real.arcsin (-1 / 2) = -Real.pi / 6 := by
  rw [show (-1 / 2 : ℝ) = -Real.sin (Real.pi / 6) by rw [Real.sin_pi_div_six]; norm_num,
    ← Real.sin_neg, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

private lemma arcsin_pos_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) by exact Real.sin_pi_div_six.symm,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma eq_of_sq_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  have hprod : (a - b) * (a + b) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

private lemma eq_of_sq_eq_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  have hprod : (a - b) * (a + b) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

private lemma isPreconnected_circleTwoCover_inter_pos :
    IsPreconnected {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ 0 < u.1 0} := by
  have hsub : {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ 0 < u.1 0} =
      circleArc 1 (one_pow 2) '' Set.Ioo (-Real.pi / 6) (Real.pi / 6) := by
    ext u; constructor
    · rintro ⟨⟨hu0, hu1⟩, hu_pos⟩
      rw [mem_circleTwoCover_zero] at hu0; rw [mem_circleTwoCover_one] at hu1
      let θ := Real.arcsin (u.1 1)
      have hθ : θ ∈ Set.Ioo (-Real.pi / 6) (Real.pi / 6) :=
        ⟨arcsin_neg_half ▸ Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith⟩ hu0,
          arcsin_pos_half ▸ Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
          ⟨by norm_num, by norm_num⟩ hu1⟩
      refine ⟨θ, hθ, Subtype.ext ?_⟩
      have hsin : Real.sin θ = u.1 1 := Real.sin_arcsin (by linarith) (by linarith)
      have hsin_sq : Real.sin θ ^ 2 = u.1 1 ^ 2 := by rw [hsin]
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
        have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp u.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hcos_sq : Real.cos θ ^ 2 = u.1 0 ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq θ, hsin_sq, hu_sq]
      have hcos : Real.cos θ = u.1 0 := eq_of_sq_eq_of_pos hcos_pos hu_pos hcos_sq
      ext i; fin_cases i
      · simp [circleArc_coe_apply, hcos]
      · simp [circleArc_coe_apply, hsin]
    · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsin1 : -1 / 2 < Real.sin θ := by
        rw [show (-1 / 2 : ℝ) = Real.sin (-Real.pi / 6) by
          rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.sin_neg,
            Real.sin_pi_div_six]; norm_num]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ1
      have hsin2 : Real.sin θ < 1 / 2 := by
        rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) by exact Real.sin_pi_div_six.symm]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_circleTwoCover_zero]; simpa [circleArc_coe_apply] using hsin1
      · rw [mem_circleTwoCover_one]; simpa [circleArc_coe_apply] using hsin2
      · simpa [circleArc_coe_apply] using hcos_pos
  rw [hsub]
  exact isPreconnected_Ioo.image _ (continuous_circleArc 1 (one_pow 2)).continuousOn

private lemma isPreconnected_circleTwoCover_inter_neg :
    IsPreconnected {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ u.1 0 < 0} := by
  have hsub : {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ u.1 0 < 0} =
      circleArc 1 (one_pow 2) '' Set.Ioo (5 * Real.pi / 6) (7 * Real.pi / 6) := by
    ext u; constructor
    · rintro ⟨⟨hu0, hu1⟩, hu_neg⟩
      rw [mem_circleTwoCover_zero] at hu0; rw [mem_circleTwoCover_one] at hu1
      let α := Real.arcsin (u.1 1)
      let θ := Real.pi - α
      have harc : α ∈ Set.Ioo (-Real.pi / 6) (Real.pi / 6) :=
        ⟨arcsin_neg_half ▸ Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith⟩ hu0,
          arcsin_pos_half ▸ Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
          ⟨by norm_num, by norm_num⟩ hu1⟩
      have hθ : θ ∈ Set.Ioo (5 * Real.pi / 6) (7 * Real.pi / 6) :=
        ⟨by linarith [harc.2], by linarith [harc.1]⟩
      refine ⟨θ, hθ, Subtype.ext ?_⟩
      have hsin : Real.sin θ = u.1 1 := by
        dsimp only [θ, α]; rw [Real.sin_pi_sub]
        exact Real.sin_arcsin (by linarith) (by linarith)
      have hsin_sq : Real.sin θ ^ 2 = u.1 1 ^ 2 := by rw [hsin]
      have hcos_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [harc.1, Real.pi_pos], by linarith [harc.2, Real.pi_pos]⟩
      have hcos_neg : Real.cos θ < 0 := by
        dsimp only [θ]; rw [Real.cos_pi_sub]; linarith
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
        have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp u.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hcos_sq : Real.cos θ ^ 2 = u.1 0 ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq θ, hsin_sq, hu_sq]
      have hcos : Real.cos θ = u.1 0 := eq_of_sq_eq_of_neg hcos_neg hu_neg hcos_sq
      ext i; fin_cases i
      · simp [circleArc_coe_apply, hcos]
      · simp [circleArc_coe_apply, hsin]
    · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
      let α := Real.pi - θ
      have hα : α ∈ Set.Ioo (-Real.pi / 6) (Real.pi / 6) := ⟨by linarith, by linarith⟩
      have hcos_pos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
      have hcos_neg : Real.cos θ < 0 := by
        rw [show θ = Real.pi - α by ring, Real.cos_pi_sub]; linarith
      have hsin_eq : Real.sin θ = Real.sin α := by
        rw [show θ = Real.pi - α by ring, Real.sin_pi_sub]
      have hsin1 : -1 / 2 < Real.sin α := by
        rw [show (-1 / 2 : ℝ) = Real.sin (-Real.pi / 6) by
          rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.sin_neg,
            Real.sin_pi_div_six]; norm_num]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα.1
      have hsin2 : Real.sin α < 1 / 2 := by
        rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) by exact Real.sin_pi_div_six.symm]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_circleTwoCover_zero]; simpa [circleArc_coe_apply, hsin_eq] using hsin1
      · rw [mem_circleTwoCover_one]; simpa [circleArc_coe_apply, hsin_eq] using hsin2
      · simpa [circleArc_coe_apply] using hcos_neg
  rw [hsub]
  exact isPreconnected_Ioo.image _ (continuous_circleArc 1 (one_pow 2)).continuousOn

/-- Möbius doubling is equivalent to topological $O(1)$-gauge equivalence to
`orthogonalCircleMobiusCocycle 1`. -/
theorem isMobiusDoubling_iff_gaugeEquiv_mobius
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    IsMobiusDoubling c ↔
      AreTopOrthogonalGaugeEquiv circleTwoCover c (orthogonalCircleMobiusCocycle 1) := by
  constructor
  · intro hmob
    let Spos := {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ 0 < u.1 0}
    let Sneg := {u : Sphere1 | u ∈ circleTwoCover 0 ∩ circleTwoCover 1 ∧ u.1 0 < 0}
    let uPos : Sphere1 := circleArc 1 (one_pow 2) 0
    let uNeg : Sphere1 := circleArc 1 (one_pow 2) Real.pi
    have huPos : uPos ∈ Spos := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_circleTwoCover_zero]; simp [uPos]; norm_num
      · rw [mem_circleTwoCover_one]; simp [uPos]
      · simp [uPos]
    have huNeg : uNeg ∈ Sneg := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_circleTwoCover_zero]; simp [uNeg]; norm_num
      · rw [mem_circleTwoCover_one]; simp [uNeg]
      · simp [uNeg]
    have _ : DiscreteTopology (Matrix.orthogonalGroup (Fin 1) ℝ) := inferInstance
    have hconst_pos : ∀ u ∈ Spos, c 0 1 u = c 0 1 uPos := fun u hu ↦ by
      have hcont := (hc.2.2 0 1).mono (fun x hx ↦ hx.1 : Spos ⊆ circleTwoCover 0 ∩ circleTwoCover 1)
      exact isPreconnected_circleTwoCover_inter_pos.constant hcont hu huPos
    have hconst_neg : ∀ u ∈ Sneg, c 0 1 u = c 0 1 uNeg := fun u hu ↦ by
      have hcont := (hc.2.2 0 1).mono (fun x hx ↦ hx.1 : Sneg ⊆ circleTwoCover 0 ∩ circleTwoCover 1)
      exact isPreconnected_circleTwoCover_inter_neg.constant hcont hu huNeg
    have hne : c 0 1 uPos ≠ c 0 1 uNeg := by
      intro heq
      apply hmob
      change IsCylindricalDoubling c
      rw [isCylindricalDoubling_iff_gaugeEquiv_trivial]
      refine ⟨fun i _ ↦ if i = 0 then (c 0 1 uPos)⁻¹ else 1, fun _ ↦ continuousOn_const, ?_⟩
      intro i j u hui huj
      fin_cases i <;> fin_cases j
      · simp [hc.1 0 u hui]
      · have h01 : c 0 1 u = c 0 1 uPos := by
          rcases lt_or_gt_of_ne (circleTwoCover_inter_coord0_ne_zero hui huj) with hlt | hgt
          · exact (hconst_neg u ⟨⟨hui, huj⟩, hlt⟩).trans heq.symm
          · exact hconst_pos u ⟨⟨hui, huj⟩, hgt⟩
        simp [h01]
      · have h10 : c 1 0 u = (c 0 1 u)⁻¹ :=
          eq_inv_of_mul_eq_one_right ((hc.2.1 0 1 0 u huj hui huj).trans (hc.1 0 u huj))
        have h01 : c 0 1 u = c 0 1 uPos := by
          rcases lt_or_gt_of_ne (circleTwoCover_inter_coord0_ne_zero huj hui) with hlt | hgt
          · exact (hconst_neg u ⟨⟨huj, hui⟩, hlt⟩).trans heq.symm
          · exact hconst_pos u ⟨⟨huj, hui⟩, hgt⟩
        simp [h10, h01]
      · simp [hc.1 1 u hui]
    have hprod_refl : (c 0 1 uPos)⁻¹ * c 0 1 uNeg = orthogonalCoordRefl 1 := by
      rcases orthogonalGroup_fin_one_eq_one_or_refl ((c 0 1 uPos)⁻¹ * c 0 1 uNeg) with h | h
      · exact False.elim (hne (inv_mul_eq_one.mp h))
      · exact h
    refine ⟨fun i _ ↦ if i = 0 then (c 0 1 uPos)⁻¹ else 1, fun _ ↦ continuousOn_const, ?_⟩
    intro i j u hui huj
    fin_cases i <;> fin_cases j
    · simp [hc.1 0 u hui]
    · rcases lt_or_gt_of_ne (circleTwoCover_inter_coord0_ne_zero hui huj) with hlt | hgt
      · simp [hlt, hconst_neg u ⟨⟨hui, huj⟩, hlt⟩, hprod_refl]
      · simp [not_lt.mpr hgt.le, hconst_pos u ⟨⟨hui, huj⟩, hgt⟩]
    · have h10 : c 1 0 u = (c 0 1 u)⁻¹ :=
        eq_inv_of_mul_eq_one_right ((hc.2.1 0 1 0 u huj hui huj).trans (hc.1 0 u huj))
      rcases lt_or_gt_of_ne (circleTwoCover_inter_coord0_ne_zero huj hui) with hlt | hgt
      · have hneg := hconst_neg u ⟨⟨huj, hui⟩, hlt⟩
        have hstep : 1 * c 1 0 u * ((c 0 1 uPos)⁻¹)⁻¹ = orthogonalCoordRefl 1 := by
          rw [one_mul, inv_inv, h10, hneg]
          calc (c 0 1 uNeg)⁻¹ * c 0 1 uPos = ((c 0 1 uPos)⁻¹ * c 0 1 uNeg)⁻¹ := by group
            _ = (orthogonalCoordRefl 1)⁻¹ := by rw [hprod_refl]
            _ = orthogonalCoordRefl 1 := orth1_inv_eq _
        simpa [hlt] using hstep.symm
      · have hpos := hconst_pos u ⟨⟨huj, hui⟩, hgt⟩
        simp [not_lt.mpr hgt.le, h10, hpos]
    · simp [hc.1 1 u hui]
  · intro hg hcyl
    exact not_isTopOrthogonalOrientable_circleMobiusCocycle 1
      ((isCylindricalDoubling_iff_gaugeEquiv_trivial _).mpr
        (hg.symm.trans ((isCylindricalDoubling_iff_gaugeEquiv_trivial c).mp hcyl)))

/-- **Strip boundary theorem (Möbius case)**: if `IsMobiusDoubling c`, the strip boundary
`DoublingBoundary c hc` is a connected double cover of `Sphere1`. -/
theorem doublingBoundary_mobius_connected_doubleCover
    {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) (hmob : IsMobiusDoubling c) :
    ConnectedSpace (DoublingBoundary c hc) ∧ IsDoubleCover (doublingBoundaryProj hc) := by
  have hcov := isDoubleCover_doublingBoundaryProj hc
  have _ : ConnectedSpace Sphere1 :=
    unitAddCircleEquivSphere2.surjective.connectedSpace unitAddCircleEquivSphere2.continuous
  have hnos : ¬ ∃ s : Sphere1 → DoublingBoundary c hc,
      Continuous s ∧ doublingBoundaryProj hc ∘ s = id := by
    rw [doublingBoundary_exists_section_iff_isCylindricalDoubling hc]; exact hmob
  have hpre : PreconnectedSpace (DoublingBoundary c hc) :=
    (isDoubleCover_preconnected_iff_no_section hcov).mpr hnos
  have hne : Nonempty (DoublingBoundary c hc) := ⟨⟨Classical.arbitrary Sphere1, sphere0Pos⟩⟩
  exact ⟨{ toPreconnectedSpace := hpre, toNonempty := hne }, hcov⟩

end DoublingLineBundle

/-! ### Discrete eigenvector chain holonomy and cumulative angle sum mod $2\pi$ -/

section ChainHolonomyAndAngleSum

/-- Sign `±1` of the Euclidean inner product `⟪x, y⟫_ℝ`. -/
noncomputable def innerSign {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ inner ℝ x y then 1 else -1

/-- Definitional unfolding of `innerSign`. -/
lemma innerSign_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    innerSign x y = if 0 ≤ inner ℝ x y then 1 else -1 := rfl

/-- When `0 ≤ ⟪x, y⟫_ℝ`, `innerSign x y = 1`. -/
lemma innerSign_of_nonneg {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (h : 0 ≤ inner ℝ x y) :
    innerSign x y = 1 := by simp [innerSign, h]

/-- When `⟪x, y⟫_ℝ < 0`, `innerSign x y = -1`. -/
lemma innerSign_of_neg {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (h : inner ℝ x y < 0) :
    innerSign x y = -1 := by simp [innerSign, h.not_ge]

private lemma innerSign_eq_one_or_neg_one {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    innerSign x y = 1 ∨ innerSign x y = -1 := by
  rw [innerSign]; split_ifs <;> simp

private lemma innerSign_smul_left_right {d : ℕ} {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) {x y : EuclideanSpace ℝ (Fin d)} (hne : inner ℝ x y ≠ 0) :
    innerSign (a • x) (b • y) = a * b * innerSign x y := by
  have h_in : inner ℝ (a • x) (b • y) = a * b * inner ℝ x y := by
    rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
  rw [innerSign, innerSign, h_in]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases lt_or_gt_of_ne hne with h | h <;> split_ifs <;> linarith

/-- Sign holonomy $\sigma(v) = \prod_{k=0}^{N-1} \mathrm{sign}\langle v_k, v_{k+1}\rangle$
in $\{+1, -1\}$ around a closed discrete chain of $N$ nonzero vectors. -/
noncomputable def chainHolonomySign {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin N, innerSign (v k) (v (k + 1))

/-- Definitional unfolding of `chainHolonomySign`. -/
lemma chainHolonomySign_def {N d : ℕ} [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    chainHolonomySign v = ∏ k : Fin N, innerSign (v k) (v (k + 1)) := rfl

/-- `chainHolonomySign v` always takes value `1` or `-1`. -/
theorem chainHolonomySign_eq_one_or_neg_one {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    chainHolonomySign v = 1 ∨ chainHolonomySign v = -1 := by
  rw [chainHolonomySign_def]
  have hprod : ∀ S : Finset (Fin N),
      (∏ k ∈ S, innerSign (v k) (v (k + 1))) = 1 ∨
        (∏ k ∈ S, innerSign (v k) (v (k + 1))) = -1 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases innerSign_eq_one_or_neg_one (v a) (v (a + 1)) with h1 | h1 <;>
        rcases ih with h2 | h2
      · left; simp [h1, h2]
      · right; simp [h1, h2]
      · right; simp [h1, h2]
      · left; simp [h1, h2]
  exact hprod Finset.univ

/-- Flipping individual vector signs $v'_k = \varepsilon_k v_k$ ($\varepsilon_k \in \{+1, -1\}$)
along a non-orthogonal chain leaves `chainHolonomySign` invariant. -/
theorem chainHolonomySign_gauge_invariant {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (ε : Fin N → ℝ)
    (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hne : ∀ k, inner ℝ (v k) (v (k + 1)) ≠ 0) :
    chainHolonomySign (fun k ↦ ε k • v k) = chainHolonomySign v := by
  rw [chainHolonomySign_def, chainHolonomySign_def]
  calc ∏ k : Fin N, innerSign (ε k • v k) (ε (k + 1) • v (k + 1)) =
        ∏ k : Fin N, (ε k * ε (k + 1)) * innerSign (v k) (v (k + 1)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          exact innerSign_smul_left_right (hε k) (hε (k + 1)) (hne k)
    _ = (∏ k : Fin N, ε k) * (∏ k : Fin N, ε (k + 1)) *
          ∏ k : Fin N, innerSign (v k) (v (k + 1)) := by
          simp only [Finset.prod_mul_distrib]
    _ = (∏ k : Fin N, ε k) ^ 2 * ∏ k : Fin N, innerSign (v k) (v (k + 1)) := by
          have hshift : ∏ k : Fin N, ε (k + 1) = ∏ k : Fin N, ε k :=
            Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl
          rw [hshift, sq]
    _ = ∏ k : Fin N, innerSign (v k) (v (k + 1)) := by
          have hsq : ∏ k : Fin N, ε k ^ 2 = 1 :=
            Finset.prod_eq_one fun k _ ↦ by rcases hε k with h | h <;> simp [h]
          rw [← Finset.prod_pow, hsq, one_mul]

/-- $O(1)$-transition cocycle over `circleTwoCover` induced by the chain holonomy sign
`chainHolonomySign v`. -/
noncomputable def chainToOrthogonalCocycle {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin 1) ℝ :=
  fun i j u ↦
    if i ≠ j ∧ u.1 0 < 0 ∧ chainHolonomySign v = -1 then orthogonalCoordRefl 1 else 1

/-- Definitional unfolding of `chainToOrthogonalCocycle`. -/
lemma chainToOrthogonalCocycle_def {N d : ℕ} [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    chainToOrthogonalCocycle v = fun i j u ↦
      if i ≠ j ∧ u.1 0 < 0 ∧ chainHolonomySign v = -1 then orthogonalCoordRefl 1 else 1 := rfl

/-- `chainToOrthogonalCocycle v` is always a topological $O(1)$-cocycle on `circleTwoCover`. -/
theorem isTopOrthogonalCocycle_chainToOrthogonalCocycle {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsTopOrthogonalCocycle circleTwoCover (chainToOrthogonalCocycle v) := by
  rcases chainHolonomySign_eq_one_or_neg_one v with h | h
  · have heq : chainToOrthogonalCocycle v = OrthogonalCocycle.trivial (Fin 2) Sphere1 1 := by
      funext i j u; simp [chainToOrthogonalCocycle_def, h]; norm_num
    rw [heq]; exact isTopOrthogonalCocycle_trivial circleTwoCover 1
  · have heq : chainToOrthogonalCocycle v = orthogonalCircleMobiusCocycle 1 := by
      funext i j u; simp [chainToOrthogonalCocycle_def, h]
    rw [heq]; exact isTopOrthogonalCocycle_circleMobiusCocycle 1

/-- `chainToOrthogonalCocycle v` is cylindrical iff `chainHolonomySign v = 1`. -/
theorem isCylindricalDoubling_chainToOrthogonalCocycle_iff {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCylindricalDoubling (chainToOrthogonalCocycle v) ↔ chainHolonomySign v = 1 := by
  rcases chainHolonomySign_eq_one_or_neg_one v with h | h
  · have heq : chainToOrthogonalCocycle v = OrthogonalCocycle.trivial (Fin 2) Sphere1 1 := by
      funext i j u; simp [chainToOrthogonalCocycle_def, h]; norm_num
    rw [heq, h, isCylindricalDoubling_iff_gaugeEquiv_trivial]
    exact ⟨fun _ ↦ rfl, fun _ ↦ AreTopOrthogonalGaugeEquiv.refl _ _⟩
  · have heq : chainToOrthogonalCocycle v = orthogonalCircleMobiusCocycle 1 := by
      funext i j u; simp [chainToOrthogonalCocycle_def, h]
    rw [heq, h, isCylindricalDoubling_iff]
    constructor
    · intro hor; exact False.elim (not_isTopOrthogonalOrientable_circleMobiusCocycle 1 hor)
    · intro hm; norm_num at hm

/-- `chainToOrthogonalCocycle v` is Möbius iff `chainHolonomySign v = -1`. -/
theorem isMobiusDoubling_chainToOrthogonalCocycle_iff {N d : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMobiusDoubling (chainToOrthogonalCocycle v) ↔ chainHolonomySign v = -1 := by
  rw [isMobiusDoubling_iff, ← isCylindricalDoubling_iff,
    isCylindricalDoubling_chainToOrthogonalCocycle_iff]
  rcases chainHolonomySign_eq_one_or_neg_one v with h | h <;> simp [h] <;> norm_num

/-- Complex embedding `u₀ + i u₁ ∈ ℂ` of a point `u : Sphere1`. -/
noncomputable def sphere1ToComplex (u : Sphere1) : ℂ :=
  (u.1 0 : ℂ) + (u.1 1 : ℂ) * Complex.I

private lemma sphere1ToComplex_norm (u : Sphere1) : ‖sphere1ToComplex u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, one_pow]
  have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_sphere_zero_iff_norm.mp u.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa [sphere1ToComplex, Complex.normSq_add_mul_I, Real.norm_eq_abs, sq_abs] using h

private lemma sphere1ToComplex_ne_zero (u : Sphere1) : sphere1ToComplex u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [sphere1ToComplex_norm]; exact one_ne_zero)

/-- Aligned step angle in $(-\pi/2, \pi/2)$ between consecutive line-bundle eigenvectors
`u, w : Sphere1`. -/
noncomputable def alignedStepAngle (u w : Sphere1) : ℝ :=
  Complex.arg ((innerSign u.1 w.1 : ℂ) * (sphere1ToComplex w / sphere1ToComplex u))

/-- Total aligned angle sum $\sum_{k=0}^{N-1} \theta_k$ along a closed chain `v : Fin N → Sphere1`.
-/
noncomputable def cumulativeAngleSum {N : ℕ} [NeZero N] (v : Fin N → Sphere1) : ℝ :=
  ∑ k : Fin N, alignedStepAngle (v k) (v (k + 1))

private lemma angle_coe_eq_zero_iff_exp_eq_one (x : ℝ) :
    (x : Real.Angle) = 0 ↔ Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Real.Angle.coe_eq_zero_iff, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; simp [zsmul_eq_mul]; ring⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : (x : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hn)
    have hr := congrArg Complex.re hn'
    simpa [zsmul_eq_mul] using hr.symm

private lemma angle_coe_eq_pi_iff_exp_eq_neg_one (x : ℝ) :
    (x : Real.Angle) = (Real.pi : Real.Angle) ↔ Complex.exp ((x : ℂ) * Complex.I) = -1 := by
  have hsub : (x : Real.Angle) = (Real.pi : Real.Angle) ↔ ((x - Real.pi : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, sub_eq_zero]
  rw [hsub, angle_coe_eq_zero_iff_exp_eq_one]
  have hexp : Complex.exp (((x - Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((x : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [hexp, neg_eq_iff_eq_neg]

/-- **Cumulative angle sum mod $2\pi$**: along any closed chain `v : Fin N → Sphere1` of unit
eigenvector directions, `cumulativeAngleSum v` modulo $2\pi$ equals either $0$ (iff cylindrical
holonomy) or $\pi$ (iff Möbius holonomy). -/
theorem cumulativeAngleSum_mod_twoPi_eq_zero_or_pi {N : ℕ} [NeZero N] (v : Fin N → Sphere1) :
    ((cumulativeAngleSum v : Real.Angle) = 0 ∨
      (cumulativeAngleSum v : Real.Angle) = (Real.pi : Real.Angle)) ∧
      ((cumulativeAngleSum v : Real.Angle) = 0 ↔
        IsCylindricalDoubling (chainToOrthogonalCocycle fun k ↦ (v k).1)) ∧
      ((cumulativeAngleSum v : Real.Angle) = (Real.pi : Real.Angle) ↔
        IsMobiusDoubling (chainToOrthogonalCocycle fun k ↦ (v k).1)) := by
  have hexp_step : ∀ k : Fin N, Complex.exp (alignedStepAngle (v k) (v (k + 1)) * Complex.I) =
      (innerSign (v k).1 (v (k + 1)).1 : ℂ) *
        (sphere1ToComplex (v (k + 1)) / sphere1ToComplex (v k)) := fun k ↦ by
    let z := (innerSign (v k).1 (v (k + 1)).1 : ℂ) *
      (sphere1ToComplex (v (k + 1)) / sphere1ToComplex (v k))
    have hnorm_z : ‖z‖ = 1 := by
      have hs : ‖(innerSign (v k).1 (v (k + 1)).1 : ℂ)‖ = 1 := by
        rcases innerSign_eq_one_or_neg_one (v k).1 (v (k + 1)).1 with h | h <;> simp [h]
      rw [norm_mul, hs, one_mul, norm_div, sphere1ToComplex_norm, sphere1ToComplex_norm, div_one]
    have hstep := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm_z, Complex.ofReal_one, one_mul] at hstep
    exact hstep
  have hexp : Complex.exp ((cumulativeAngleSum v : ℂ) * Complex.I) =
      (chainHolonomySign (fun k ↦ (v k).1) : ℂ) := by
    rw [cumulativeAngleSum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    calc ∏ k : Fin N, Complex.exp ((alignedStepAngle (v k) (v (k + 1)) : ℂ) * Complex.I) =
          ∏ k : Fin N, ((innerSign (v k).1 (v (k + 1)).1 : ℂ) *
            (sphere1ToComplex (v (k + 1)) / sphere1ToComplex (v k))) :=
            Finset.prod_congr rfl fun k _ ↦ hexp_step k
      _ = (∏ k : Fin N, (innerSign (v k).1 (v (k + 1)).1 : ℂ)) *
            ((∏ k : Fin N, sphere1ToComplex (v (k + 1))) /
              (∏ k : Fin N, sphere1ToComplex (v k))) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]
      _ = (chainHolonomySign (fun k ↦ (v k).1) : ℂ) * 1 := by
            have hshift : ∏ k : Fin N, sphere1ToComplex (v (k + 1)) =
                ∏ k : Fin N, sphere1ToComplex (v k) :=
              Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl
            have hprod_nz : (∏ k : Fin N, sphere1ToComplex (v k)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun k _ ↦ sphere1ToComplex_ne_zero (v k)
            rw [hshift, div_self hprod_nz, chainHolonomySign_def, Complex.ofReal_prod]
      _ = _ := mul_one _
  have hzero_iff : (cumulativeAngleSum v : Real.Angle) = 0 ↔
      chainHolonomySign (fun k ↦ (v k).1) = 1 := by
    rw [angle_coe_eq_zero_iff_exp_eq_one, hexp]; exact Complex.ofReal_eq_one
  have hpi_iff : (cumulativeAngleSum v : Real.Angle) = (Real.pi : Real.Angle) ↔
      chainHolonomySign (fun k ↦ (v k).1) = -1 := by
    rw [angle_coe_eq_pi_iff_exp_eq_neg_one, hexp]
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_inj]
  rw [isCylindricalDoubling_chainToOrthogonalCocycle_iff,
    isMobiusDoubling_chainToOrthogonalCocycle_iff]
  refine ⟨?_, hzero_iff, hpi_iff⟩
  rcases chainHolonomySign_eq_one_or_neg_one (fun k ↦ (v k).1) with h | h
  · left; exact hzero_iff.mpr h
  · right; exact hpi_iff.mpr h

end ChainHolonomyAndAngleSum

/-! ### Section 3: Gardini–Sushko prediction and Dominant Lyapunov Bundle obstruction -/

section GardiniSushkoAndLyapunovObstruction

/-- A closed discrete chain `pts : Fin N → Fin 3 → ℝ` of period-`p` fixed points of `f` equipped
with nonzero doubling eigenvectors `v k` of `jacobianMatrix (f^[p]) (pts k)` (`eigDbl k < 0`),
positive tangential multipliers (`0 < eigTan k`), and nonzero radial multipliers (`eigRad k`)
satisfying `HasThreeRealMultipliers` with pairwise distinctness and `|eigRad k| < eigTan k`. -/
def IsDiscreteDoublingChain {N : ℕ} (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ)
    (pts : Fin N → Fin 3 → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (eigDbl eigRad eigTan : Fin N → ℝ) : Prop :=
  1 ≤ p ∧ (∀ k, (f^[p]) (pts k) = pts k) ∧ (∀ k, v k ≠ 0) ∧
    (∀ k, (jacobianMatrix (f^[p]) (pts k)) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
    (∀ k, eigDbl k < 0) ∧ (∀ k, 0 < eigTan k) ∧
    (∀ k, HasThreeRealMultipliers f p (pts k) (eigDbl k) (eigRad k) (eigTan k)) ∧
    (∀ k, eigRad k ≠ eigDbl k ∧ eigRad k ≠ eigTan k ∧ eigTan k ≠ eigDbl k) ∧
    (∀ k, |eigRad k| < eigTan k) ∧ (∀ k, eigRad k ≠ 0)

/-- Definitional unfolding of `IsDiscreteDoublingChain`. -/
lemma isDiscreteDoublingChain_def {N : ℕ} (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ)
    (pts : Fin N → Fin 3 → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (eigDbl eigRad eigTan : Fin N → ℝ) :
    IsDiscreteDoublingChain f p pts v eigDbl eigRad eigTan =
      (1 ≤ p ∧ (∀ k, (f^[p]) (pts k) = pts k) ∧ (∀ k, v k ≠ 0) ∧
        (∀ k, (jacobianMatrix (f^[p]) (pts k)) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
        (∀ k, eigDbl k < 0) ∧ (∀ k, 0 < eigTan k) ∧
        (∀ k, HasThreeRealMultipliers f p (pts k) (eigDbl k) (eigRad k) (eigTan k)) ∧
        (∀ k, eigRad k ≠ eigDbl k ∧ eigRad k ≠ eigTan k ∧ eigTan k ≠ eigDbl k) ∧
        (∀ k, |eigRad k| < eigTan k) ∧ (∀ k, eigRad k ≠ 0)) := rfl

/-- Characterization of `IsDiscreteDoublingChain`. -/
@[simp, grind =] lemma isDiscreteDoublingChain_iff {N : ℕ}
    (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (pts : Fin N → Fin 3 → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 3)) (eigDbl eigRad eigTan : Fin N → ℝ) :
    IsDiscreteDoublingChain f p pts v eigDbl eigRad eigTan ↔
      1 ≤ p ∧ (∀ k, (f^[p]) (pts k) = pts k) ∧ (∀ k, v k ≠ 0) ∧
        (∀ k, (jacobianMatrix (f^[p]) (pts k)) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
        (∀ k, eigDbl k < 0) ∧ (∀ k, 0 < eigTan k) ∧
        (∀ k, HasThreeRealMultipliers f p (pts k) (eigDbl k) (eigRad k) (eigTan k)) ∧
        (∀ k, eigRad k ≠ eigDbl k ∧ eigRad k ≠ eigTan k ∧ eigTan k ≠ eigDbl k) ∧
        (∀ k, |eigRad k| < eigTan k) ∧ (∀ k, eigRad k ≠ 0) := Iff.rfl

/-- **Gardini–Sushko third-eigenvalue prediction**: `0 < eigRad` everywhere predicts cylindrical
holonomy (`chainHolonomySign v = 1`), while `eigRad < 0` everywhere predicts Möbius holonomy
(`chainHolonomySign v = -1`). -/
def GardiniSushkoPrediction {N : ℕ} [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (eigRad : Fin N → ℝ) : Prop :=
  ((∀ k, 0 < eigRad k) → chainHolonomySign v = 1) ∧
    ((∀ k, eigRad k < 0) → chainHolonomySign v = -1)

/-- Definitional unfolding of `GardiniSushkoPrediction`. -/
lemma gardiniSushkoPrediction_def {N : ℕ} [NeZero N] (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (eigRad : Fin N → ℝ) :
    GardiniSushkoPrediction v eigRad =
      (((∀ k, 0 < eigRad k) → chainHolonomySign v = 1) ∧
        ((∀ k, eigRad k < 0) → chainHolonomySign v = -1)) := rfl

/-- Characterization of `GardiniSushkoPrediction`. -/
@[simp, grind =] lemma gardiniSushkoPrediction_iff {N : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin 3)) (eigRad : Fin N → ℝ) :
    GardiniSushkoPrediction v eigRad ↔
      ((∀ k, 0 < eigRad k) → chainHolonomySign v = 1) ∧
        ((∀ k, eigRad k < 0) → chainHolonomySign v = -1) := Iff.rfl

/-- Any cylindrical doubling chain with negative third eigenvalues refutes
`GardiniSushkoPrediction`. -/
theorem not_gardiniSushkoPrediction_of_cylindrical_neg_rad {N : ℕ} [NeZero N]
    {v : Fin N → EuclideanSpace ℝ (Fin 3)} {eigRad : Fin N → ℝ}
    (hcyl : chainHolonomySign v = 1) (hrad : ∀ k, eigRad k < 0) :
    ¬ GardiniSushkoPrediction v eigRad := fun ⟨_, hneg⟩ ↦ by
  have h1 := hneg hrad; rw [hcyl] at h1; norm_num at h1

/-- Any Möbius doubling chain with positive third eigenvalues refutes `GardiniSushkoPrediction`. -/
theorem not_gardiniSushkoPrediction_of_mobius_pos_rad {N : ℕ} [NeZero N]
    {v : Fin N → EuclideanSpace ℝ (Fin 3)} {eigRad : Fin N → ℝ}
    (hmob : chainHolonomySign v = -1) (hrad : ∀ k, 0 < eigRad k) :
    ¬ GardiniSushkoPrediction v eigRad := fun ⟨hpos, _⟩ ↦ by
  have h1 := hpos hrad; rw [hmob] at h1; norm_num at h1

/-- If consecutive doubling eigenvectors satisfy `0 ≤ inner ℝ (v k) (v (k + 1))`, then the chain
holonomy sign is `1` (cylindrical). -/
theorem chainHolonomySign_eq_one_of_forall_pos_inner {N d : ℕ} [NeZero N]
    {v : Fin N → EuclideanSpace ℝ (Fin d)} (h : ∀ k, 0 ≤ inner ℝ (v k) (v (k + 1))) :
    chainHolonomySign v = 1 := by
  rw [chainHolonomySign_def]
  exact Finset.prod_eq_one fun k _ ↦ by simp [innerSign, h k]

/-- Positive benchmark witness: on the decoupled diagonal linear map
`x ↦ ![(1/2) * x 0, (3/4) * x 1, -(9/10) * x 2]`, `IsDiscreteDoublingChain` and
`GardiniSushkoPrediction` hold together consistently. -/
theorem gardiniSushkoPrediction_decoupledLinearMap :
    let f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ ![(1 / 2) * x 0, (3 / 4) * x 1, -(9 / 10) * x 2]
    let pts : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![0, 0, 0]
    let v : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[0, 0, 1]
    let eigDbl : Fin 1 → ℝ := fun _ ↦ -(9 / 10)
    let eigRad : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let eigTan : Fin 1 → ℝ := fun _ ↦ 3 / 4
    IsDiscreteDoublingChain f 1 pts v eigDbl eigRad eigTan ∧
      GardiniSushkoPrediction v eigRad := by
  intro f pts v eigDbl eigRad eigTan
  let L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    (Matrix.toLin' (Matrix.diagonal ![(1 / 2 : ℝ), 3 / 4, -(9 / 10)])).toContinuousLinearMap
  have hfL : (f^[1] : (Fin 3 → ℝ) → Fin 3 → ℝ) = L := by
    ext x i; fin_cases i <;>
      simp [f, L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hjac : jacobianMatrix (f^[1]) ![0, 0, 0] = Matrix.diagonal ![1 / 2, 3 / 4, -(9 / 10)] := by
    rw [jacobianMatrix_def, hfL, L.hasFDerivAt.fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix_eq_toMatrix']
  have hfp : ∀ k : Fin 1, (f^[1]) (pts k) = pts k := fun _ ↦ by
    ext i; fin_cases i <;> simp [f, pts]
  have hdiff : DifferentiableAt ℝ (f^[1]) ![0, 0, 0] := by
    rw [hfL]; exact L.differentiableAt
  have hmult : HasThreeRealMultipliers f 1 ![0, 0, 0] (-(9 / 10)) (1 / 2) (3 / 4) := by
    refine ⟨le_rfl, hfp 0, hdiff, ?_⟩
    rw [hjac, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp; ring
  refine ⟨⟨le_rfl, hfp, fun _ h ↦ ?_, fun _ ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ hmult, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
    fun _ ↦ chainHolonomySign_eq_one_of_forall_pos_inner fun _ ↦ by simp [v],
    fun hneg ↦ by exfalso; dsimp only [eigRad] at hneg; linarith [hneg 0]⟩
  · have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.1 2) h; simp [v] at h2
  · rw [hjac]; ext i; fin_cases i <;>
      simp [v, eigDbl, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Forward orbit set $\{f^n(x_0) \mid n \in \mathbb{N}\}$ of a point `x₀`. -/
def periodicOrbitSet {α : Type*} (f : α → α) (x₀ : α) : Set α :=
  Set.range (fun n : ℕ ↦ f^[n] x₀)

/-- Definitional unfolding of `periodicOrbitSet`. -/
lemma periodicOrbitSet_def {α : Type*} (f : α → α) (x₀ : α) :
    periodicOrbitSet f x₀ = Set.range (fun n : ℕ ↦ f^[n] x₀) := rfl

/-- Topological $\omega$-limit set
$\omega(x, f) = \bigcap_{N \in \mathbb{N}} \overline{\{f^n(x) \mid n \ge N\}}$. -/
def omegaLimitSet {α : Type*} [TopologicalSpace α] (f : α → α) (x : α) : Set α :=
  ⋂ N : ℕ, closure ((fun n : ℕ ↦ f^[n] x) '' Set.Ici N)

/-- Definitional unfolding of `omegaLimitSet`. -/
lemma omegaLimitSet_def {α : Type*} [TopologicalSpace α] (f : α → α) (x : α) :
    omegaLimitSet f x = ⋂ N : ℕ, closure ((fun n : ℕ ↦ f^[n] x) '' Set.Ici N) := rfl

/-- If `x₀` is periodic (`1 ≤ p`, `(f^[p]) x₀ = x₀`) and the forward orbit of `x` converges
asymptotically to that of `x₀`, then `omegaLimitSet f x ⊆ periodicOrbitSet f x₀` and
`omegaLimitSet f x` is finite. -/
theorem omegaLimitSet_subset_periodicOrbitSet {α : Type*} [MetricSpace α] (f : α → α)
    {p : ℕ} (hp : 1 ≤ p) {x₀ x : α} (hper : (f^[p]) x₀ = x₀)
    (hconv : Filter.Tendsto (fun n ↦ dist (f^[n] x) (f^[n] x₀)) Filter.atTop (𝓝 0)) :
    omegaLimitSet f x ⊆ periodicOrbitSet f x₀ ∧ Set.Finite (omegaLimitSet f x) := by
  have hsub_fin : periodicOrbitSet f x₀ = (fun k : Fin p ↦ f^[k.1] x₀) '' Set.univ := by
    ext y; simp only [periodicOrbitSet_def, Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨n, rfl⟩
      have hmod : f^[n] x₀ = f^[n % p] x₀ := by
        conv_lhs => rw [← Nat.div_add_mod n p, add_comm, Function.iterate_add_apply]
        have hdiv : ∀ q : ℕ, (f^[p * q]) x₀ = x₀ := fun q ↦ by
          induction q with | zero => rfl | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
        rw [hdiv (n / p)]
      exact ⟨⟨n % p, Nat.mod_lt n hp⟩, hmod.symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k.1, rfl⟩
  have hfin_P : Set.Finite (periodicOrbitSet f x₀) := by
    rw [hsub_fin]; exact Set.toFinite _
  have hsub : omegaLimitSet f x ⊆ periodicOrbitSet f x₀ := fun y hy ↦ by
    by_contra hyP
    have hclosed_P : IsClosed (periodicOrbitSet f x₀) := hfin_P.isClosed
    have hopen_c : IsOpen (periodicOrbitSet f x₀)ᶜ := hclosed_P.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_c y hyP
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (by positivity)
    rw [omegaLimitSet_def, Set.mem_iInter] at hy
    have hyN := hy N
    rw [Metric.mem_closure_iff] at hyN
    obtain ⟨z, ⟨n, hn, rfl⟩, hdist⟩ := hyN (ε / 2) (by positivity)
    have htri : dist (f^[n] x₀) y < ε := by
      calc dist (f^[n] x₀) y ≤ dist (f^[n] x₀) (f^[n] x) + dist (f^[n] x) y := dist_triangle _ _ _
        _ = dist (f^[n] x) (f^[n] x₀) + dist y (f^[n] x) := by rw [dist_comm, dist_comm y]
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [Real.dist_eq] using hN n hn) hdist
        _ = ε := add_halves ε
    exact hball (Metric.mem_ball.mpr htri) ⟨n, rfl⟩
  exact ⟨hsub, hfin_P.subset hsub⟩

/-- **Discrete Čech vanishing**: over any topological space `K` with `DiscreteTopology K` and any
covering family `U : I → Set K`, every topological $O(l)$-cocycle (`1 ≤ l`) is gauge-trivial,
orientable, and has vanishing $w_1 = 0$. -/
theorem firstCechSW_eq_zero_of_discreteTopology {K I : Type*} [TopologicalSpace K]
    [DiscreteTopology K] (U : I → Set K) (hcov : ∀ x : K, ∃ i, x ∈ U i)
    {l : ℕ} (hl : 1 ≤ l) {c : I → I → K → Matrix.orthogonalGroup (Fin l) ℝ}
    (hc : IsTopOrthogonalCocycle U c) :
    AreTopOrthogonalGaugeEquiv U c (OrthogonalCocycle.trivial I K l) ∧
      IsTopOrthogonalOrientable U c ∧ firstCechSW U hc = 0 := by
  let idx : K → I := fun x ↦ (hcov x).choose
  have hidx : ∀ x : K, x ∈ U (idx x) := fun x ↦ (hcov x).choose_spec
  let h : I → K → Matrix.orthogonalGroup (Fin l) ℝ := fun i x ↦ c (idx x) i x
  have hh_c : ∀ i, ContinuousOn (h i) (U i) := fun i ↦ continuous_of_discreteTopology.continuousOn
  have htriv : AreTopOrthogonalGaugeEquiv U c (OrthogonalCocycle.trivial I K l) := by
    refine ⟨h, hh_c, fun i j x hi hj ↦ ?_⟩
    rw [OrthogonalCocycle.trivial_apply]
    dsimp only [h]
    have hmul := hc.2.1 (idx x) i j x (hidx x) hi hj
    rw [hmul, mul_inv_cancel]
  have horient : IsTopOrthogonalOrientable U c :=
    ⟨OrthogonalCocycle.trivial I K l, htriv, fun _ _ _ _ _ ↦ one_mem _⟩
  have hw1 : firstCechSW U hc = 0 :=
    (isTopOrthogonalOrientable_iff_firstCechSW_eq_zero hl U hc).mp horient
  exact ⟨htriv, horient, hw1⟩

/-- Alias of discrete Čech orientability (`IsTopOrthogonalOrientable`) for any `O(l)`-cocycle on
a discrete space covered by `U`. -/
theorem isTopOrthogonalOrientable_of_discreteTopology {K I : Type*} [TopologicalSpace K]
    [DiscreteTopology K] (U : I → Set K) (hcov : ∀ x : K, ∃ i, x ∈ U i)
    {l : ℕ} (hl : 1 ≤ l) {c : I → I → K → Matrix.orthogonalGroup (Fin l) ℝ}
    (hc : IsTopOrthogonalCocycle U c) :
    IsTopOrthogonalOrientable U c :=
  (firstCechSW_eq_zero_of_discreteTopology U hcov hl hc).2.1

/-- **Dominant Lyapunov Bundle obstruction on resonant ICCs**: if an orbit `x` converges
asymptotically to a periodic orbit `x₀` (`1 ≤ p`, `(f^[p]) x₀ = x₀`), then its $\omega$-limit set
`K := omegaLimitSet f x` is finite and discrete (`DiscreteTopology K`), and the pullback of any
$O(l)$-cocycle on `Sphere1` (such as the Möbius cocycle `orthogonalCircleMobiusCocycle 1`) along
any continuous parametrization `ι : K → Sphere1` is necessarily orientable with $w_1 = 0$ — so
Lyapunov bundles computed on $\omega(x, f)$ cannot detect a nontrivial Möbius twist. -/
theorem dominantLyapunovBundle_resonant_obstruction (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {p : ℕ} (hp : 1 ≤ p) {x₀ x : Fin 3 → ℝ} (hper : (f^[p]) x₀ = x₀)
    (hconv : Filter.Tendsto (fun n ↦ dist (f^[n] x) (f^[n] x₀)) Filter.atTop (𝓝 0))
    (ι : C(omegaLimitSet f x, Sphere1))
    {l : ℕ} (hl : 1 ≤ l) {c : Fin 2 → Fin 2 → Sphere1 → Matrix.orthogonalGroup (Fin l) ℝ}
    (hc : IsTopOrthogonalCocycle circleTwoCover c) :
    DiscreteTopology (omegaLimitSet f x) ∧
      IsTopOrthogonalOrientable (fun i ↦ ι ⁻¹' circleTwoCover i)
        (OrthogonalCocycle.pullback ι c) ∧
      firstCechSW (fun i ↦ ι ⁻¹' circleTwoCover i) (hc.pullback ι.continuous) = 0 := by
  have hfin := (omegaLimitSet_subset_periodicOrbitSet f hp hper hconv).2
  have _ : Finite (omegaLimitSet f x) := hfin.to_subtype
  have hdisc : DiscreteTopology (omegaLimitSet f x) := inferInstance
  have hcov : ∀ z : omegaLimitSet f x, ∃ i : Fin 2, z ∈ ι ⁻¹' circleTwoCover i :=
    fun z ↦ exists_mem_circleTwoCover (ι z)
  obtain ⟨_, horient, hw1⟩ := firstCechSW_eq_zero_of_discreteTopology
    (fun i ↦ ι ⁻¹' circleTwoCover i) hcov hl (hc.pullback ι.continuous)
  exact ⟨hdisc, horient, hw1⟩

end GardiniSushkoAndLyapunovObstruction

end Papers.arxiv_2509_12943
