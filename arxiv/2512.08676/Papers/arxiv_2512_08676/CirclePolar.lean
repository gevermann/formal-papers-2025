module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2512_08676.CircleAction
public import Papers.arxiv_2512_08676.EuclideanSplit
public import TauCeti.Geometry.Sphere.Circle

import TauCeti.Topology.Circle.AddCircle

/-!
# Cylindrical Polar Coordinates and Euclidean Snoc Splitting

This module constructs the canonical topological identification between the additive circle
`AddCircle (1 : ℝ)` and the unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, the
equivariant cylindrical polar homeomorphism on
`{x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0}`, and the linear isometric splitting
`snocRealEquiv` separating the last Euclidean coordinate from `planeInit`.

## Main declarations

- `Papers.arxiv_2512_08676.addCircleHomeomorphSphereTwo`: canonical homeomorphism
  `AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, with coordinate formula
  `coe_addCircleHomeomorphSphereTwo_coe` and `circleSO2`-equivariance
  `coe_addCircleHomeomorphSphereTwo_add`.
- `Papers.arxiv_2512_08676.cylindricalPolarHomeomorph`: equivariant homeomorphism between
  `AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))` and
  `{x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0}` for `2 ≤ n`.
- `Papers.arxiv_2512_08676.snocRealEquiv`: linear isometric equivalence
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` for `1 ≤ n`,
  compatible with `planeInit` for `3 ≤ n`.

## Source correspondence

- `\label{definition:Phi-sphere}`,
  `\label{definition:Phi-cylinder}` (`Raimi_s_theorem__1_.tex`,
  Sections 3–5): unified polar trivialization in the $(x_1, x_2)$-plane and Euclidean `(x', x_n)`
  coordinate splitting.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open Metric Set
open scoped Real

/-! ### 1. Circle Identification `AddCircle (1 : ℝ) ≃ₜ S¹` -/

section AddCircleSphereTwo

/-- Canonical homeomorphism identifying `AddCircle (1 : ℝ)` with the unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` via `(cos(2πt), sin(2πt))`. -/
def addCircleHomeomorphSphereTwo :
    AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm

/-- Definitional characterization of `addCircleHomeomorphSphereTwo`. -/
theorem addCircleHomeomorphSphereTwo_def :
    addCircleHomeomorphSphereTwo =
      (AddCircle.homeomorphCircle one_ne_zero).trans
        TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm := by
  rfl

/-- Evaluation of `addCircleHomeomorphSphereTwo` on a real angle representative `t : ℝ`. -/
@[simp, grind =]
theorem coe_addCircleHomeomorphSphereTwo_coe (t : ℝ) :
    (addCircleHomeomorphSphereTwo (t : AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  rw [addCircleHomeomorphSphereTwo_def, Homeomorph.trans_apply,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / 1 * t = 2 * Real.pi * t by ring,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp]

/-- Coordinate `0` of `addCircleHomeomorphSphereTwo (t : AddCircle (1 : ℝ))` is `cos(2πt)`. -/
@[grind =]
theorem addCircleHomeomorphSphereTwo_coe_zero (t : ℝ) :
    (addCircleHomeomorphSphereTwo (t : AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) 0 =
      Real.cos (2 * Real.pi * t) := by
  rw [coe_addCircleHomeomorphSphereTwo_coe]
  rfl

/-- Coordinate `1` of `addCircleHomeomorphSphereTwo (t : AddCircle (1 : ℝ))` is `sin(2πt)`. -/
@[grind =]
theorem addCircleHomeomorphSphereTwo_coe_one (t : ℝ) :
    (addCircleHomeomorphSphereTwo (t : AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) 1 =
      Real.sin (2 * Real.pi * t) := by
  rw [coe_addCircleHomeomorphSphereTwo_coe]
  rfl

/-- Equivariance of `addCircleHomeomorphSphereTwo` with respect to translation on
`AddCircle (1 : ℝ)` and the action of `circleSO2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem coe_addCircleHomeomorphSphereTwo_add (α θ : AddCircle (1 : ℝ)) :
    (addCircleHomeomorphSphereTwo (α + θ) : EuclideanSpace ℝ (Fin 2)) =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (circleSO2 α)
        (addCircleHomeomorphSphereTwo θ : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ α
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ θ
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add]
  ext i
  rw [coe_addCircleHomeomorphSphereTwo_coe, circleSO2_coe,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two,
    coe_addCircleHomeomorphSphereTwo_coe]
  fin_cases i
  · simp [Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_zero,
      Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_one, mul_add, Real.cos_add]
    ring
  · simp [Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_zero,
      Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_one, mul_add, Real.sin_add]

end AddCircleSphereTwo

/-! ### 2. Cylindrical Polar Homeomorphism on `EuclideanSpace ℝ (Fin n)` -/

section CylindricalPolar

private lemma norm_inv_smul_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Cylindrical polar homeomorphism identifying
`AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))` with the open subset
`{x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0}` for `2 ≤ n`. -/
def cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n) :
    AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2)) ≃ₜ
      {x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0} where
  toFun p :=
    ⟨(splitTwoEquiv hn).symm (WithLp.toLp 2
        ((p.2.1 : ℝ) • (addCircleHomeomorphSphereTwo p.1 : EuclideanSpace ℝ (Fin 2)), p.2.2)),
      by
        rw [planeFirstTwo_splitTwoEquiv_symm]
        exact smul_ne_zero p.2.1.2.ne'
          (ne_zero_of_mem_sphere one_ne_zero (addCircleHomeomorphSphereTwo p.1))⟩
  invFun x :=
    let u := planeFirstTwo hn (x : EuclideanSpace ℝ (Fin n))
    have hu : u ≠ 0 := x.2
    let uUnit : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hu)⟩
    (addCircleHomeomorphSphereTwo.symm uUnit, ⟨‖u‖, norm_pos_iff.mpr hu⟩,
      planeTail hn (x : EuclideanSpace ℝ (Fin n)))
  left_inv p := by
    rcases p with ⟨θ, ⟨ρ, hρ⟩, v⟩
    have hρ_pos : 0 < ρ := hρ
    have hnorm :
        ‖ρ • (addCircleHomeomorphSphereTwo θ : EuclideanSpace ℝ (Fin 2))‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le,
        mem_sphere_zero_iff_norm.mp (addCircleHomeomorphSphereTwo θ).2, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      dsimp only
      rw [planeFirstTwo_splitTwoEquiv_symm, WithLp.fst, WithLp.ofLp_toLp, hnorm, smul_smul,
        inv_mul_cancel₀ hρ_pos.ne', one_smul]
    · apply Subtype.ext
      dsimp only
      rw [planeFirstTwo_splitTwoEquiv_symm, WithLp.fst, WithLp.ofLp_toLp, hnorm]
    · dsimp only
      rw [planeTail_splitTwoEquiv_symm, WithLp.snd, WithLp.ofLp_toLp]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    set u := planeFirstTwo hn (x : EuclideanSpace ℝ (Fin n))
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr x.2
    have hunit :
        (addCircleHomeomorphSphereTwo
          (addCircleHomeomorphSphereTwo.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one x.2)⟩) :
          EuclideanSpace ℝ (Fin 2)) = ‖u‖⁻¹ • u := by
      rw [addCircleHomeomorphSphereTwo.apply_symm_apply]
    rw [hunit, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hsplit : WithLp.toLp 2 (u, planeTail hn (x : EuclideanSpace ℝ (Fin n))) =
        splitTwoEquiv hn (x : EuclideanSpace ℝ (Fin n)) := by
      rw [splitTwoEquiv_def]
    rw [hsplit]
    exact (splitTwoEquiv hn).symm_apply_apply _
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (splitTwoEquiv hn).symm.continuous.comp ?_
    refine (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin (n - 2)))).comp ?_
    refine Continuous.prodMk ?_ continuous_snd.snd
    exact (continuous_subtype_val.comp continuous_snd.fst).smul
      (continuous_subtype_val.comp
        (addCircleHomeomorphSphereTwo.continuous.comp continuous_fst))
  continuous_invFun := by
    have hu_cont :
        Continuous fun x : {x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0} ↦
          planeFirstTwo hn (x : EuclideanSpace ℝ (Fin n)) :=
      (continuous_planeFirstTwo hn).comp continuous_subtype_val
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · refine addCircleHomeomorphSphereTwo.symm.continuous.comp ?_
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_norm.comp hu_cont).inv₀ fun x ↦
        norm_ne_zero_iff.mpr x.2).smul hu_cont
    · exact Continuous.subtype_mk (continuous_norm.comp hu_cont) _
    · exact (continuous_planeTail hn).comp continuous_subtype_val

/-- Definitional evaluation of `cylindricalPolarHomeomorph` in `EuclideanSpace ℝ (Fin n)`. -/
theorem coe_cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (p : AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))) :
    (cylindricalPolarHomeomorph hn p : EuclideanSpace ℝ (Fin n)) =
      (splitTwoEquiv hn).symm (WithLp.toLp 2
        ((p.2.1 : ℝ) • (addCircleHomeomorphSphereTwo p.1 : EuclideanSpace ℝ (Fin 2)), p.2.2)) := by
  rfl

/-- Applying `planeFirstTwo hn` to `cylindricalPolarHomeomorph hn p` extracts the radial scalar
times the unit circle vector. -/
@[simp, grind =]
theorem planeFirstTwo_cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (p : AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))) :
    planeFirstTwo hn (cylindricalPolarHomeomorph hn p : EuclideanSpace ℝ (Fin n)) =
      (p.2.1 : ℝ) • (addCircleHomeomorphSphereTwo p.1 : EuclideanSpace ℝ (Fin 2)) := by
  rw [coe_cylindricalPolarHomeomorph, planeFirstTwo_splitTwoEquiv_symm, WithLp.fst,
    WithLp.ofLp_toLp]

/-- Norm of `planeFirstTwo hn` on `cylindricalPolarHomeomorph hn p` equals the radial coordinate. -/
@[grind =]
theorem norm_planeFirstTwo_cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (p : AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))) :
    ‖planeFirstTwo hn (cylindricalPolarHomeomorph hn p : EuclideanSpace ℝ (Fin n))‖ =
      (p.2.1 : ℝ) := by
  have hpos : (0 : ℝ) < (p.2.1 : ℝ) := p.2.1.2
  rw [planeFirstTwo_cylindricalPolarHomeomorph, norm_smul, Real.norm_of_nonneg hpos.le,
    mem_sphere_zero_iff_norm.mp (addCircleHomeomorphSphereTwo p.1).2, mul_one]

/-- Applying `planeTail hn` to `cylindricalPolarHomeomorph hn p` recovers `p.2.2`. -/
@[simp, grind =]
theorem planeTail_cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (p : AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))) :
    planeTail hn (cylindricalPolarHomeomorph hn p : EuclideanSpace ℝ (Fin n)) = p.2.2 := by
  rw [coe_cylindricalPolarHomeomorph, planeTail_splitTwoEquiv_symm, WithLp.snd, WithLp.ofLp_toLp]

/-- Squared Euclidean norm of `cylindricalPolarHomeomorph hn (θ, ρ, v)` is `ρ ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sq_cylindricalPolarHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (p : AddCircle (1 : ℝ) × Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin (n - 2))) :
    ‖(cylindricalPolarHomeomorph hn p : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      (p.2.1 : ℝ) ^ 2 + ‖p.2.2‖ ^ 2 := by
  rw [norm_sq_splitTwoEquiv hn, norm_planeFirstTwo_cylindricalPolarHomeomorph,
    planeTail_cylindricalPolarHomeomorph]

/-- Equivariance of `cylindricalPolarHomeomorph`: adding `α` to the angular coordinate applies
`planeRotation hn α` to the ambient Euclidean point. -/
@[simp, grind =]
theorem coe_cylindricalPolarHomeomorph_add {n : ℕ} (hn : 2 ≤ n)
    (α θ : AddCircle (1 : ℝ)) (ρ : Set.Ioi (0 : ℝ)) (v : EuclideanSpace ℝ (Fin (n - 2))) :
    (cylindricalPolarHomeomorph hn (α + θ, ρ, v) : EuclideanSpace ℝ (Fin n)) =
      planeRotation hn α (cylindricalPolarHomeomorph hn (θ, ρ, v) : EuclideanSpace ℝ (Fin n)) := by
  rw [coe_cylindricalPolarHomeomorph, coe_cylindricalPolarHomeomorph,
    planeRotation_splitTwoEquiv_symm, coe_addCircleHomeomorphSphereTwo_add,
    LinearIsometryEquiv.map_smul]

/-- Radial coordinate of `(cylindricalPolarHomeomorph hn).symm x`. -/
@[simp, grind =]
theorem cylindricalPolarHomeomorph_symm_snd_fst {n : ℕ} (hn : 2 ≤ n)
    (x : {x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0}) :
    (((cylindricalPolarHomeomorph hn).symm x).2.1 : ℝ) =
      ‖planeFirstTwo hn (x : EuclideanSpace ℝ (Fin n))‖ := by
  rfl

/-- Tail coordinate of `(cylindricalPolarHomeomorph hn).symm x`. -/
@[simp, grind =]
theorem cylindricalPolarHomeomorph_symm_snd_snd {n : ℕ} (hn : 2 ≤ n)
    (x : {x : EuclideanSpace ℝ (Fin n) // planeFirstTwo hn x ≠ 0}) :
    ((cylindricalPolarHomeomorph hn).symm x).2.2 =
      planeTail hn (x : EuclideanSpace ℝ (Fin n)) := by
  rfl

end CylindricalPolar

/-! ### 3. Euclidean Snoc Splitting `(x_n, x') ≃ x` -/

section SnocEquiv

/-- Linear isometric equivalence identifying `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`
with `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) by placing the scalar coordinate in the last slot `n - 1`
and the vector coordinates in slots `0, ..., n - 2`. -/
def snocRealEquiv {n : ℕ} (hn : 1 ≤ n) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.val < n - 1 then p.snd ⟨i.val, hi⟩ else p.fst
  invFun x := WithLp.toLp 2
    (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
      WithLp.toLp 2 fun j : Fin (n - 1) ↦ x (Fin.castLE (Nat.sub_le n 1) j))
  map_add' p q := by
    ext i
    simp only [PiLp.add_apply]
    by_cases hi : i.val < n - 1
    · simp only [hi, ↓reduceDIte]
      rfl
    · simp only [hi, ↓reduceDIte]
      rfl
  map_smul' c p := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply]
    by_cases hi : i.val < n - 1
    · simp only [hi, ↓reduceDIte]
      rfl
    · simp only [hi, ↓reduceDIte]
      rfl
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext i
    · change (if hi : (n - 1 : ℕ) < n - 1 then p.snd ⟨n - 1, hi⟩ else p.fst) = p.fst
      simp only [lt_self_iff_false, ↓reduceDIte]
    · change (if hi : (Fin.castLE (Nat.sub_le n 1) i).val < n - 1 then
          p.snd ⟨(Fin.castLE (Nat.sub_le n 1) i).val, hi⟩ else p.fst) = p.snd i
      have hi : (Fin.castLE (Nat.sub_le n 1) i).val < n - 1 := by simp
      simp only [hi, ↓reduceDIte]
      rfl
  right_inv x := by
    ext i
    change (if hi : i.val < n - 1 then x (Fin.castLE (Nat.sub_le n 1) ⟨i.val, hi⟩)
      else x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = x i
    split_ifs with hi
    · rfl
    · exact congrArg (x : Fin n → ℝ) (by ext; simp; omega)
  norm_map' p := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
      if hi : i.val < n - 1 then p.snd ⟨i.val, hi⟩ else p.fst
    let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
    have hsum : (∑ i : Fin n, ‖v i‖ ^ 2) =
        (∑ j : Fin (n - 1), ‖v (e j.castSucc)‖ ^ 2) + ‖v (e (Fin.last (n - 1)))‖ ^ 2 := by
      rw [← Equiv.sum_comp e (fun i : Fin n ↦ ‖v i‖ ^ 2), Fin.sum_univ_castSucc]
    have hinit : ∑ j : Fin (n - 1), ‖v (e j.castSucc)‖ ^ 2 = ‖p.snd‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_val : (e j.castSucc).val = j.val := by simp [e]
      have hj_lt : (e j.castSucc).val < n - 1 := hj_val ▸ j.isLt
      have hj_eq : v (e j.castSucc) = p.snd j := by
        change (if hi : (e j.castSucc).val < n - 1 then
          p.snd ⟨(e j.castSucc).val, hi⟩ else p.fst) = p.snd j
        simp only [hj_lt, ↓reduceDIte]
        exact congrArg (p.snd : Fin (n - 1) → ℝ) (Fin.ext hj_val)
      rw [hj_eq]
    have hlast : ‖v (e (Fin.last (n - 1)))‖ ^ 2 = ‖p.fst‖ ^ 2 := by
      have hl_val : (e (Fin.last (n - 1))).val = n - 1 := by simp [e]
      have hl_not : ¬ (e (Fin.last (n - 1))).val < n - 1 := by rw [hl_val]; exact lt_irrefl _
      have hl_eq : v (e (Fin.last (n - 1))) = p.fst := by
        change (if hi : (e (Fin.last (n - 1))).val < n - 1 then _ else p.fst) = p.fst
        simp only [hl_not, ↓reduceDIte]
      rw [hl_eq]
    have hsq : ‖v‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum, hinit, hlast, WithLp.prod_norm_sq_eq_of_L2, add_comm]
    change ‖v‖ = ‖p‖
    exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg p)).mp hsq

/-- Initial `n - 1` coordinates of `snocRealEquiv hn p` recover `p.snd` for `3 ≤ n`. -/
@[simp, grind =]
theorem planeInit_snocRealEquiv {n : ℕ} (hn : 3 ≤ n)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    planeInit hn (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn) p) = p.snd := by
  ext i
  rw [planeInit_apply]
  change (if hi : (Fin.castLE (Nat.sub_le n 1) i).val < n - 1 then
      p.snd ⟨(Fin.castLE (Nat.sub_le n 1) i).val, hi⟩ else p.fst) = p.snd i
  have hi : (Fin.castLE (Nat.sub_le n 1) i).val < n - 1 := by simp
  simp only [hi, ↓reduceDIte]
  rfl

/-- Last coordinate `n - 1` of `snocRealEquiv hn p` recovers `p.fst`. -/
@[simp, grind =]
theorem snocRealEquiv_apply_last {n : ℕ} (hn : 1 ≤ n)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) {hlast : n - 1 < n} :
    snocRealEquiv hn p ⟨n - 1, hlast⟩ = p.fst := by
  change (if hi : n - 1 < n - 1 then p.snd ⟨n - 1, hi⟩ else p.fst) = p.fst
  simp only [lt_self_iff_false, ↓reduceDIte]

/-- Inverse of `snocRealEquiv` for `3 ≤ n` extracts `(x ⟨n - 1, _⟩, planeInit hn x)`. -/
@[simp, grind =]
theorem snocRealEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)).symm x =
      WithLp.toLp 2 (x ⟨n - 1, by omega⟩, planeInit hn x) := by
  apply WithLp.ofLp_injective 2
  ext i
  · rfl
  · change x (Fin.castLE (Nat.sub_le n 1) i) = planeInit hn x i
    rw [planeInit_apply]

/-- Norm-square splitting of `planeInit hn x` into `planeFirstTwo` and the middle coordinates
`planeTail (Nat.le_sub_one_of_lt hn) (planeInit hn x)` for `3 ≤ n`. -/
theorem norm_sq_planeInit_eq {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeInit hn x‖ ^ 2 =
      ‖planeFirstTwo (Nat.le_of_succ_le hn) x‖ ^ 2 +
        ‖planeTail (Nat.le_sub_one_of_lt hn) (planeInit hn x)‖ ^ 2 := by
  rw [norm_sq_splitTwoEquiv (Nat.le_sub_one_of_lt hn) (planeInit hn x),
    planeFirstTwo_planeInit hn (hn2 := Nat.le_of_succ_le hn) x]

end SnocEquiv

end Papers.arxiv_2512_08676

end
