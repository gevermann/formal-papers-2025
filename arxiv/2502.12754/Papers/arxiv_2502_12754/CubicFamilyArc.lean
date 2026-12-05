module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.CubicFamily

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rescaled Shape Basis (Lemma 3.5) and Geodesic Arc Closure (Proposition 3.6)

Under standard Lean axioms, this module formalizes the end of Section 3 (lines 696–744) of
Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of periodic tori in the cubic
case* (`arXiv:2502.12754`):

- `dukeShapeGL2`: the rescaled basis matrix $g_{(a_1, a_2)} \in \mathrm{GL}^+(2, \mathbb{R})$ with
  columns $(\log a_2)^{-1} \mathrm{cartanToPlane}(\psi(b_i))$, and the equivariant sublattice shape
  formula `cartanLatticeShape_of_dukeSublattice` used in Section 5.3.
- Lemma 3.5 (`duke_shape_basis_approx`): explicit $O(\max\{a_1^{-1}, a_2^{-1},
  (a_2 - a_1)^{-1} + a_1/a_2\})$ approximation to $(-1-\lambda, \lambda, 1)$ and
  $(\lambda, -1-\lambda, 1)$.
- Proposition 3.6 (`duke_bounded_shapes_closure_contains_arc`): the projected geodesic arc
  `unitCircleArc` lies in the closure of the unit-lattice shapes of the family
  $\mathcal{O}^{(a_1, a_2)}$ in $\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$.

## Formalization Notes

None in this module (split from `CubicFamily.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Filter Function Matrix Module Set Topology
open scoped MatrixGroups UpperHalfPlane

/-! ### 1. Rescaled shape basis (Lemma 3.5) and equivariant sublattice shape -/

private lemma duke_log_a₂_pos {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    0 < Real.log (a₂ : ℝ) :=
  Real.log_pos (by exact_mod_cast (show (1 : ℤ) < a₂ by omega))

private lemma det_cartanToPlane_cols (u₁ u₂ : CartanSubspace) :
    (Matrix.of fun i j : Fin 2 ↦ cartanToPlane (![u₁, u₂] j) i).det =
      Real.sqrt 3 * ((u₁ : EuclideanSpace ℝ (Fin 3)) 0 * (u₂ : EuclideanSpace ℝ (Fin 3)) 1 -
        (u₂ : EuclideanSpace ℝ (Fin 3)) 0 * (u₁ : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hu₁ : (u₁ : EuclideanSpace ℝ (Fin 3)) 2 =
      -((u₁ : EuclideanSpace ℝ (Fin 3)) 0 + (u₁ : EuclideanSpace ℝ (Fin 3)) 1) := by
    linarith [mem_cartanSubspace_iff.mp u₁.2]
  have hu₂ : (u₂ : EuclideanSpace ℝ (Fin 3)) 2 =
      -((u₂ : EuclideanSpace ℝ (Fin 3)) 0 + (u₂ : EuclideanSpace ℝ (Fin 3)) 1) := by
    linarith [mem_cartanSubspace_iff.mp u₂.2]
  have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    cartanToPlane_apply_zero, cartanToPlane_apply_one, hu₁, hu₂, hs6]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

private lemma dukeShapeMatrix_det_pos {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let v₁ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
    let v₂ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
    0 < (Matrix.of fun i j : Fin 2 ↦ cartanToPlane (![v₁, v₂] j) i).det := by
  intro σ v₁ v₂; rw [det_cartanToPlane_cols]
  set w₁ := (cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂) : EuclideanSpace ℝ (Fin 3))
  set w₂ := (cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂) : EuclideanSpace ℝ (Fin 3))
  rw [show (v₁ : EuclideanSpace ℝ (Fin 3)) 0 * (v₂ : EuclideanSpace ℝ (Fin 3)) 1 -
      (v₂ : EuclideanSpace ℝ (Fin 3)) 0 * (v₁ : EuclideanSpace ℝ (Fin 3)) 1 =
      (Real.log (a₂ : ℝ))⁻¹ ^ 2 * (w₁ 0 * w₂ 1 - w₂ 0 * w₁ 1) by
    simp only [v₁, v₂, w₁, w₂, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]; ring]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos
    (pow_pos (inv_pos.mpr (duke_log_a₂_pos ha₁ ha₁₂)) 2) (duke_minor_det_pos_and_eq ha₁ ha₁₂).1)

/-- The rescaled basis matrix $g_{(a_1, a_2)} \in \mathrm{GL}^+(2, \mathbb{R})$ whose columns are
$(\log a_2)^{-1} \cdot \mathrm{cartanToPlane}(\psi(b_1))$ and
$(\log a_2)^{-1} \cdot \mathrm{cartanToPlane}(\psi(b_2))$ (Lemma 3.5 & Section 5.3). -/
def dukeShapeGL2 (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) : GL (Fin 2) ℝ :=
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  let v₁ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
  let v₂ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ cartanToPlane (![v₁, v₂] j) i)
    (dukeShapeMatrix_det_pos ha₁ ha₁₂).ne'

@[simp] theorem dukeShapeGL2_apply (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (i j : Fin 2) :
    dukeShapeGL2 a₁ a₂ ha₁ ha₁₂ i j =
      cartanToPlane (![(Real.log (a₂ : ℝ))⁻¹ •
          cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
        (Real.log (a₂ : ℝ))⁻¹ •
          cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)] j) i := by
  rw [dukeShapeGL2]; rfl

theorem det_dukeShapeGL2_pos {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    0 < (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂).det.val := dukeShapeMatrix_det_pos ha₁ ha₁₂

theorem cubicOrderCartanLattice_dukeOrder_eq_span {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ)) :
    cubicOrderCartanLattice (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) =
      Submodule.span ℤ
        {cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
         cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)} := by
  apply le_antisymm
  · rintro v hv; rcases (mem_cubicOrderCartanLattice_iff _ _).mp hv with ⟨u, rfl⟩
    obtain ⟨ε, hε, m, n, rfl⟩ := exists_duke_unit_repr ha₁ ha₁₂ hta₁ hta₁₂ u
    have hε0 : cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) ε = 0 := by
      rcases hε with rfl | rfl <;> simp
    simp only [cubicLogEmbed_mul, cubicLogEmbed_zpow, hε0, zero_add]
    exact add_mem (Submodule.smul_mem _ m (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ n (Submodule.subset_span (by simp)))
  · rw [← dukeUnitSubgroupLattice_eq_span_pair]; exact dukeUnitSubgroupLattice_le a₁ a₂ ha₁ ha₁₂

private lemma smul_dukeShapeGL2_mulVec {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {c : ℝ} (hc : c ≠ 0) (v : Fin 2 → ℤ) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let g : GL (Fin 2) ℝ :=
      Units.mk0 (c * Real.log (a₂ : ℝ)) (mul_ne_zero hc (duke_log_a₂_pos ha₁ ha₁₂).ne') •
        dukeShapeGL2 a₁ a₂ ha₁ ha₁₂
    (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun j ↦ (v j : ℝ)) =
      cartanToPlane (v 0 • (c • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)) +
        v 1 • (c • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂))) := by
  dsimp only; have hy₂ := duke_log_a₂_pos ha₁ ha₁₂; ext i
  have hcol (j : Fin 2) : (c * Real.log (a₂ : ℝ)) * dukeShapeGL2 a₁ a₂ ha₁ ha₁₂ i j =
      c * cartanToPlane (cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
        (![dukeUnit1 a₁ a₂ ha₁ ha₁₂, dukeUnit2 a₁ a₂ ha₁ ha₁₂] j)) i := by
    fin_cases j <;> simp [dukeShapeGL2_apply, map_smul] <;> field_simp [hy₂.ne']
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [map_add, map_zsmul, map_smul, Pi.add_apply, zsmul_eq_mul]
  change (c * Real.log (a₂ : ℝ)) * dukeShapeGL2 a₁ a₂ ha₁ ha₁₂ i 0 * (v 0 : ℝ) +
      (c * Real.log (a₂ : ℝ)) * dukeShapeGL2 a₁ a₂ ha₁ ha₁₂ i 1 * (v 1 : ℝ) =
    (v 0 : ℝ) * (c * cartanToPlane (cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂)
      (dukeUnit1 a₁ a₂ ha₁ ha₁₂)) i) + (v 1 : ℝ) * (c * cartanToPlane
      (cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂)) i)
  rw [hcol 0, hcol 1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cartanLatticeToPlane_span_smul_dukeUnits {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    {c : ℝ} (hc : 0 < c) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    cartanLatticeToPlane (Submodule.span ℤ
      {c • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
       c • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)}) =
      gl2Lattice (Units.mk0 (c * Real.log (a₂ : ℝ))
        (mul_pos hc (duke_log_a₂_pos ha₁ ha₁₂)).ne' • dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) := by
  intro σ; ext w; rw [mem_cartanLatticeToPlane_iff, mem_gl2Lattice_iff]
  refine ⟨fun ⟨v, hv, hw⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨_, Submodule.mem_span_pair.mpr ⟨z 0, z 1, rfl⟩,
    hz ▸ (smul_dukeShapeGL2_mulVec ha₁ ha₁₂ hc.ne' z).symm⟩⟩
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hv
  exact ⟨![m, n], by simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
    (smul_dukeShapeGL2_mulVec ha₁ ha₁₂ hc.ne' ![m, n]).trans hw⟩

private lemma planarLatticeShape_congr {A B : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology A]
    [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B] (h : A = B) :
    planarLatticeShape A = planarLatticeShape B := by subst h; congr

theorem cubicOrderUnitShape_dukeOrder_eq_gl2ToModularLattice {a₁ a₂ : ℤ}
    (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (hta₁ : dukeThreshold < (a₁ : ℝ)) (hta₁₂ : dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ)) :
    cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂) =
      gl2ToModularLattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) := by
  have hlat := cartanLatticeToPlane_span_smul_dukeUnits ha₁ ha₁₂ zero_lt_one
  simp only [one_smul, one_mul] at hlat
  rw [← cubicOrderCartanLattice_dukeOrder_eq_span ha₁ ha₁₂ hta₁ hta₁₂] at hlat
  rw [cubicOrderUnitShape_def, cartanLatticeShape_def, planarLatticeShape_congr hlat,
    planarLatticeShape_gl2Lattice, gl2ToModularLattice_pos_smul (duke_log_a₂_pos ha₁ ha₁₂)]

/-- Equivariant shape formula for any sublattice $M \le \mathfrak{a}$ cut out in the basis
$(\psi(b_1), \psi(b_2))$ by a full sublattice $\Lambda \le \mathbb{Z}^2$ (used in Section 5.3). -/
theorem cartanLatticeShape_of_dukeSublattice {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (M : Submodule ℤ CartanSubspace) [DiscreteTopology M] [IsZLattice ℝ M]
    (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ_int : ∀ x ∈ Λ, ∃ m n : ℤ, (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) = x)
    (hM : ∀ v : CartanSubspace, v ∈ M ↔ ∃ m n : ℤ,
      (![(m : ℝ), (n : ℝ)] : Fin 2 → ℝ) ∈ Λ ∧
      m • cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit1 a₁ a₂ ha₁ ha₁₂) +
        n • cubicLogEmbed (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeUnit2 a₁ a₂ ha₁ ha₁₂) = v) :
    cartanLatticeShape M =
      gl2PosToSL2 (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂) •
        planarLatticeShape Λ := by
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  let b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; let b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  have hy₂ := duke_log_a₂_pos ha₁ ha₁₂
  let g := Units.mk0 (1 * Real.log (a₂ : ℝ)) (mul_pos one_pos hy₂).ne' • dukeShapeGL2 a₁ a₂ ha₁ ha₁₂
  have hg_pos : 0 < g.det.val := by
    rw [GeneralLinearGroup.val_det_apply, show (g : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.log (a₂ : ℝ) • (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂ : Matrix (Fin 2) (Fin 2) ℝ) by simp [g],
      Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos hy₂ 2) (det_dukeShapeGL2_pos ha₁ ha₁₂)
  have hmul (m n : ℤ) : (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![(m : ℝ), (n : ℝ)] =
      cartanToPlane (m • cubicLogEmbed σ b₁ + n • cubicLogEmbed σ b₂) := by
    have hm := smul_dukeShapeGL2_mulVec ha₁ ha₁₂ one_ne_zero ![m, n]
    simpa [g, one_smul, b₁, b₂, σ, show (fun j : Fin 2 ↦ ((![m, n] j : ℤ) : ℝ)) =
      ![(m : ℝ), (n : ℝ)] by ext j; fin_cases j <;> rfl] using hm
  have hlat : cartanLatticeToPlane M = mapPlanarLattice g Λ := by
    ext w; rw [mem_cartanLatticeToPlane_iff, mem_mapPlanarLattice_iff]
    refine ⟨fun ⟨v, hv, hw⟩ ↦ ?_, fun ⟨x, hxΛ, hx⟩ ↦ ?_⟩
    · obtain ⟨m, n, hmn, rfl⟩ := (hM v).mp hv; exact ⟨![(m : ℝ), (n : ℝ)], hmn, by rw [hmul, hw]⟩
    · obtain ⟨m, n, rfl⟩ := hΛ_int x hxΛ
      exact ⟨_, (hM _).mpr ⟨m, n, hxΛ, rfl⟩, by rw [← hx, hmul]⟩
  have hsl2 : gl2PosToSL2 g hg_pos =
      gl2PosToSL2 (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂) := by
    rw [← gl2ToSL2_of_det_pos hg_pos, ← gl2ToSL2_of_det_pos (det_dukeShapeGL2_pos ha₁ ha₁₂)]
    simpa [g] using gl2ToSL2_pos_smul hy₂ (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂)
  rw [cartanLatticeShape_def, planarLatticeShape_congr hlat,
    planarLatticeShape_mapPlanarLattice g hg_pos Λ, hsl2]

/-- The rescaled unit sublattice $\mathbb{Z}((\log a_2)^{-1}\psi(b_1)) +
\mathbb{Z}((\log a_2)^{-1}\psi(b_2)) \le \mathfrak{a}$ of Lemma 3.5 (`le:where_is_shape`). -/
def dukeScaledCartanLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    Submodule ℤ CartanSubspace :=
  let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  Submodule.span ℤ
    {(Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
     (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)}

private lemma cartanLatticeToPlane_dukeScaledCartanLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁)
    (ha₁₂ : a₁ < a₂) :
    cartanLatticeToPlane (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) =
      gl2Lattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) := by
  have hy₂ := duke_log_a₂_pos ha₁ ha₁₂
  have h := cartanLatticeToPlane_span_smul_dukeUnits ha₁ ha₁₂ (inv_pos.mpr hy₂)
  have hu : Units.mk0 ((Real.log (a₂ : ℝ))⁻¹ * Real.log (a₂ : ℝ))
      (mul_pos (inv_pos.mpr hy₂) hy₂).ne' = 1 := by ext; exact inv_mul_cancel₀ hy₂.ne'
  dsimp only [dukeScaledCartanLattice] at h ⊢; rwa [hu, one_smul] at h

instance instDiscreteTopologyDukeScaledCartanLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    DiscreteTopology (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) :=
  let hmem (y : dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) :
      cartanToPlane y.1 ∈ gl2Lattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) := by
    rw [← cartanLatticeToPlane_dukeScaledCartanLattice]
    exact mem_cartanLatticeToPlane_iff.mpr ⟨y.1, y.2, rfl⟩
  DiscreteTopology.of_continuous_injective
    (f := fun y : dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂ ↦
      (⟨cartanToPlane y.1, hmem y⟩ : gl2Lattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂)))
    ((cartanToPlane.continuous.comp continuous_subtype_val).subtype_mk hmem)
    (fun _ _ hab ↦ Subtype.ext (cartanToPlane.injective (congrArg Subtype.val hab)))

instance instIsZLatticeDukeScaledCartanLattice (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    IsZLattice ℝ (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) where
  span_top := by
    rw [eq_top_iff]; intro v _
    have hw : cartanToPlane v ∈
        Submodule.span ℝ (gl2Lattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) : Set (Fin 2 → ℝ)) := by
      rw [IsZLattice.span_top (K := ℝ)]; trivial
    rw [← cartanLatticeToPlane_dukeScaledCartanLattice] at hw
    have hmap := Submodule.mem_map_of_mem (f := cartanToPlane.symm.toLinearMap) hw
    rw [Submodule.map_span] at hmap
    have himg : cartanToPlane.symm.toLinearMap ''
        (cartanLatticeToPlane (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) : Set (Fin 2 → ℝ)) =
        (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂ : Set CartanSubspace) := by
      ext u; simp only [Set.mem_image, SetLike.mem_coe, mem_cartanLatticeToPlane_iff]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
        fun hu ↦ ⟨cartanToPlane u, ⟨u, hu, rfl⟩, by simp⟩⟩
    rw [himg] at hmap; simpa using hmap

private lemma cartan_norm_le_coords {E : ℝ} (hE : 0 ≤ E) (u : CartanSubspace)
    (h0 : |(u : EuclideanSpace ℝ (Fin 3)) 0| ≤ 6 * E)
    (h1 : |(u : EuclideanSpace ℝ (Fin 3)) 1| ≤ 6 * E)
    (h2 : |(u : EuclideanSpace ℝ (Fin 3)) 2| ≤ 3 * E) : ‖u‖ ≤ 12 * E := by
  rw [← sq_le_sq₀ (norm_nonneg u) (by positivity), ← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
    pow_le_pow_left₀ (abs_nonneg _) h2 2]

private lemma abs_log_sub_log_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |Real.log u - Real.log v| ≤ |u - v| / min u v := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv), ← Real.log_div hv.ne' hu.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hv hu),
      show v / u - 1 = (v - u) / u by field_simp [hu.ne']]
  · rw [min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hu.ne' hv.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hu hv),
      show u / v - 1 = (u - v) / v by field_simp [hv.ne']]

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)

private lemma duke_scaled_logUnits_approx {a₁ a₂ : ℤ} (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
    let lam := Real.log (a₁ : ℝ) / Real.log (a₂ : ℝ)
    let E := max (1 / (a₁ : ℝ))
      (max (1 / (a₂ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)) + (a₁ : ℝ) / (a₂ : ℝ)))
    ‖(Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂) -
        mkCartan (-1 - lam) lam 1 (by ring)‖ ≤ 12 * E ∧
    ‖(Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂) -
        mkCartan lam (-1 - lam) 1 (by ring)‖ ≤ 12 * E := by
  have : (3 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast ha₁₂
  dsimp only; set σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂
  set b₁ := dukeUnit1 a₁ a₂ ha₁ ha₁₂; set b₂ := dukeUnit2 a₁ a₂ ha₁ ha₁₂
  set y₁ := Real.log (a₁ : ℝ); set y₂ := Real.log (a₂ : ℝ); set y₃ := Real.log ((a₂ : ℝ) - a₁)
  set lam := y₁ / y₂; set E := max (1 / (a₁ : ℝ))
    (max (1 / (a₂ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)) + (a₁ : ℝ) / (a₂ : ℝ)))
  have hy₂1 : 1 < y₂ := one_lt_log_four.trans_le
    (Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ a₂))
  have hy₂_pos : 0 < y₂ := zero_lt_one.trans hy₂1
  have h1a : 1 / (a₁ : ℝ) ≤ E := le_max_left _ _
  have h1a2 : 1 / (a₂ : ℝ) ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hda : 1 / ((a₂ : ℝ) - (a₁ : ℝ)) + (a₁ : ℝ) / (a₂ : ℝ) ≤ E :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hE0 : 0 ≤ E := (div_nonneg zero_le_one (by linarith)).trans h1a
  have hdiv {X B : ℝ} (hX : |X| ≤ B) : |X / y₂| ≤ B := by
    rw [abs_div, abs_of_pos hy₂_pos]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hy₂1.le).trans (by rwa [div_one])
  obtain ⟨hc1, hc2, hc3, hc4, _, _⟩ := duke_conjugate_log_bounds ha₁ ha₁₂
  let u₁ := y₂⁻¹ • cubicLogEmbed σ b₁ - mkCartan (-1 - lam) lam 1 (by ring)
  let u₂ := y₂⁻¹ • cubicLogEmbed σ b₂ - mkCartan lam (-1 - lam) 1 (by ring)
  have hu₁1 : |(u₁ : EuclideanSpace ℝ (Fin 3)) 1| ≤ 3 * E := by
    rw [show (u₁ : EuclideanSpace ℝ (Fin 3)) 1 = (Real.log |σ 1 (b₁ : DukeField a₁ a₂ ha₁ ha₁₂)|
      - y₁) / y₂ by simp [u₁, lam]; field_simp [hy₂_pos.ne']]
    exact (hdiv hc1).trans (by rw [div_eq_mul_one_div]; linarith)
  have hu₁2 : |(u₁ : EuclideanSpace ℝ (Fin 3)) 2| ≤ 3 * E := by
    rw [show (u₁ : EuclideanSpace ℝ (Fin 3)) 2 = (Real.log |σ 2 (b₁ : DukeField a₁ a₂ ha₁ ha₁₂)|
      - y₂) / y₂ by simp [u₁]; field_simp [hy₂_pos.ne']]
    exact (hdiv hc2).trans (by linarith)
  have hu₂0 : |(u₂ : EuclideanSpace ℝ (Fin 3)) 0| ≤ 3 * E := by
    rw [show (u₂ : EuclideanSpace ℝ (Fin 3)) 0 = (Real.log |σ 0 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)|
      - y₁) / y₂ by simp [u₂, lam]; field_simp [hy₂_pos.ne']]
    exact (hdiv hc3).trans (by rw [div_eq_mul_one_div]; linarith)
  have hy23 : |(y₂ - y₃) / y₂| ≤ 2 * ((a₁ : ℝ) / (a₂ : ℝ)) := by
    have hy32 : y₃ ≤ y₂ := Real.log_le_log (by linarith) (by linarith)
    rw [abs_of_nonneg (div_nonneg (by linarith) hy₂_pos.le)]
    rcases le_or_gt (2 * (a₁ : ℝ)) (a₂ : ℝ) with hle | hgt
    · have hb := abs_log_sub_log_le (by linarith : (0 : ℝ) < a₂) (by linarith : 0 < (a₂ : ℝ) - a₁)
      rw [abs_of_nonneg (by linarith : 0 ≤ y₂ - y₃), min_eq_right (by linarith),
        show |(a₂ : ℝ) - ((a₂ : ℝ) - a₁)| = (a₁ : ℝ) by
          rw [sub_sub_cancel]; exact abs_of_pos (by linarith)] at hb
      have hb2 : (a₁ : ℝ) / ((a₂ : ℝ) - (a₁ : ℝ)) ≤ 2 * ((a₁ : ℝ) / (a₂ : ℝ)) := by
        rw [show 2 * ((a₁ : ℝ) / (a₂ : ℝ)) = (a₁ : ℝ) / ((1 / 2 : ℝ) * (a₂ : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      exact (div_le_self (by linarith : 0 ≤ y₂ - y₃) hy₂1.le).trans (hb.trans hb2)
    · have hy3_nonneg : 0 ≤ y₃ := Real.log_nonneg (by linarith)
      have hdiv1 : (y₂ - y₃) / y₂ ≤ 1 := (div_le_one hy₂_pos).mpr (by linarith)
      have h1le : (1 : ℝ) ≤ 2 * ((a₁ : ℝ) / (a₂ : ℝ)) := by
        rw [show 2 * ((a₁ : ℝ) / (a₂ : ℝ)) = 2 * (a₁ : ℝ) / (a₂ : ℝ) by ring]
        exact (one_le_div (by linarith : (0 : ℝ) < a₂)).mpr (by linarith)
      exact hdiv1.trans h1le
  have hu₂2 : |(u₂ : EuclideanSpace ℝ (Fin 3)) 2| ≤ 3 * E := by
    rw [show (u₂ : EuclideanSpace ℝ (Fin 3)) 2 = (Real.log |σ 2 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)|
      - y₃) / y₂ - (y₂ - y₃) / y₂ by simp [u₂]; field_simp [hy₂_pos.ne']; ring]
    have h4 := hdiv hc4
    have hsub := abs_sub ((Real.log |σ 2 (b₂ : DukeField a₁ a₂ ha₁ ha₁₂)| - y₃) / y₂)
      ((y₂ - y₃) / y₂)
    have : 0 ≤ 1 / ((a₂ : ℝ) - (a₁ : ℝ)) := div_nonneg zero_le_one (by linarith)
    linarith
  have hs1 := mem_cartanSubspace_iff.mp u₁.2; have hs2 := mem_cartanSubspace_iff.mp u₂.2
  have hsum {u : CartanSubspace} {i j k : Fin 3} (_ : (u : EuclideanSpace ℝ (Fin 3)) i +
      (u : EuclideanSpace ℝ (Fin 3)) j + (u : EuclideanSpace ℝ (Fin 3)) k = 0)
      (hj : |(u : EuclideanSpace ℝ (Fin 3)) j| ≤ 3 * E)
      (hk : |(u : EuclideanSpace ℝ (Fin 3)) k| ≤ 3 * E) :
      |(u : EuclideanSpace ℝ (Fin 3)) i| ≤ 6 * E := by
    rw [show (u : EuclideanSpace ℝ (Fin 3)) i =
        -((u : EuclideanSpace ℝ (Fin 3)) j + (u : EuclideanSpace ℝ (Fin 3)) k) by linarith, abs_neg]
    linarith [abs_add_le ((u : EuclideanSpace ℝ (Fin 3)) j) ((u : EuclideanSpace ℝ (Fin 3)) k)]
  exact ⟨cartan_norm_le_coords hE0 u₁ (hsum hs1 hu₁1 hu₁2) (by linarith) hu₁2,
    cartan_norm_le_coords hE0 u₂ (by linarith) (hsum (by linarith) hu₂0 hu₂2) hu₂2⟩

/-- **Lemma 3.5** (`le:where_is_shape`): above `dukeThreshold`, for $\lambda = \log a_1 / \log a_2$,
$\psi((\mathcal{O}^{(a_1, a_2)})^\times) = \mathbb{Z}\psi(b_1) + \mathbb{Z}\psi(b_2)$, its shape
equals the shape of $\mathbb{Z}((\log a_2)^{-1}\psi(b_1)) + \mathbb{Z}((\log a_2)^{-1}\psi(b_2))$,
and the rescaled basis vectors approximate $(-1 - \lambda, \lambda, 1)$ and
$(\lambda, -1 - \lambda, 1)$ up to $O(\max\{a_1^{-1}, a_2^{-1}, (a_2 - a_1)^{-1} + a_1 / a_2\})$. -/
theorem duke_shape_basis_approx :
    ∃ C_shape : ℝ, 0 < C_shape ∧
      ∀ (a₁ a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂),
        dukeThreshold < (a₁ : ℝ) → dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ) →
        let σ := dukeEmbeddings a₁ a₂ ha₁ ha₁₂; let O := dukeOrder a₁ a₂ ha₁ ha₁₂
        let lam := Real.log (a₁ : ℝ) / Real.log (a₂ : ℝ)
        let v₁ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂)
        let v₂ := (Real.log (a₂ : ℝ))⁻¹ • cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)
        cubicOrderCartanLattice σ O = Submodule.span ℤ
          {cubicLogEmbed σ (dukeUnit1 a₁ a₂ ha₁ ha₁₂),
           cubicLogEmbed σ (dukeUnit2 a₁ a₂ ha₁ ha₁₂)} ∧
        cubicOrderUnitShape σ O = cartanLatticeShape (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) ∧
        ‖v₁ - mkCartan (-1 - lam) lam 1 (by ring)‖ ≤
          C_shape * max (1 / (a₁ : ℝ))
            (max (1 / (a₂ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)) + (a₁ : ℝ) / (a₂ : ℝ))) ∧
        ‖v₂ - mkCartan lam (-1 - lam) 1 (by ring)‖ ≤
          C_shape * max (1 / (a₁ : ℝ))
            (max (1 / (a₂ : ℝ)) (1 / ((a₂ : ℝ) - (a₁ : ℝ)) + (a₁ : ℝ) / (a₂ : ℝ))) := by
  refine ⟨12, by norm_num, fun a₁ a₂ ha₁ ha₁₂ hta₁ hta₁₂ ↦ ?_⟩
  have hscaled : cartanLatticeShape (dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂) =
      gl2ToModularLattice (dukeShapeGL2 a₁ a₂ ha₁ ha₁₂) := by
    rw [cartanLatticeShape_def,
      planarLatticeShape_congr (cartanLatticeToPlane_dukeScaledCartanLattice a₁ a₂ ha₁ ha₁₂),
      planarLatticeShape_gl2Lattice]
  obtain ⟨hb1, hb2⟩ := duke_scaled_logUnits_approx ha₁ ha₁₂
  exact ⟨cubicOrderCartanLattice_dukeOrder_eq_span ha₁ ha₁₂ hta₁ hta₁₂,
    (cubicOrderUnitShape_dukeOrder_eq_gl2ToModularLattice ha₁ ha₁₂ hta₁ hta₁₂).trans hscaled.symm,
    hb1, hb2⟩

/-! ### 2. Geodesic arc closure (Proposition 3.6) -/

/-- The unit-circle geodesic arc $B_0 = \{z \in \mathbb{H} \mid |\mathrm{Re}(z)| \le 1/2
\text{ and } |z|^2 = 1\}$ in the upper half-plane (Equation `prop-bounded-shape`, line 734). -/
def unitCircleArc : Set ℍ := {z : ℍ | |(z : ℂ).re| ≤ 1 / 2 ∧ Complex.normSq (z : ℂ) = 1}

@[simp, grind =] theorem mem_unitCircleArc_iff {z : ℍ} :
    z ∈ unitCircleArc ↔ |(z : ℂ).re| ≤ 1 / 2 ∧ Complex.normSq (z : ℂ) = 1 := by
  rw [unitCircleArc]; rfl

private def dukeLimitMatrix (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    cartanToPlane (![mkCartan (-1 - μ) μ 1 (by ring), mkCartan μ (-1 - μ) 1 (by ring)] j) i

private lemma dukeLimitMatrix_entries (μ : ℝ) :
    dukeLimitMatrix μ 0 0 = (2 * μ + 1) / Real.sqrt 2 ∧
    dukeLimitMatrix μ 0 1 = -(2 * μ + 1) / Real.sqrt 2 ∧
    dukeLimitMatrix μ 1 0 = 3 / Real.sqrt 6 ∧ dukeLimitMatrix μ 1 1 = 3 / Real.sqrt 6 := by
  simp only [dukeLimitMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, cartanToPlane_apply_zero, cartanToPlane_apply_one,
    mkCartan_apply_zero, mkCartan_apply_one, mkCartan_apply_two]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma det_dukeLimitMatrix (μ : ℝ) :
    (dukeLimitMatrix μ).det = Real.sqrt 3 * (2 * μ + 1) := by
  rw [dukeLimitMatrix, det_cartanToPlane_cols]; simp; ring

private lemma det_dukeLimitMatrix_pos (lam : ℝ) :
    0 < (dukeLimitMatrix (max (-1 / 4 : ℝ) lam)).det := by
  rw [det_dukeLimitMatrix]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith [le_max_left (-1 / 4 : ℝ) lam])

private lemma det_dukeLimitMatrixGL2_pos (lam : ℝ) :
    0 < ((Matrix.GeneralLinearGroup.mkOfDetNeZero
      (dukeLimitMatrix (max (-1 / 4 : ℝ) lam)) (det_dukeLimitMatrix_pos lam).ne').det : ℝ) := by
  rw [GeneralLinearGroup.val_det_apply]; exact det_dukeLimitMatrix_pos lam

private def dukeLimitSL2 (lam : ℝ) : SL(2, ℝ) :=
  gl2PosToSL2 (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (dukeLimitMatrix (max (-1 / 4 : ℝ) lam)) (det_dukeLimitMatrix_pos lam).ne')
    (det_dukeLimitMatrixGL2_pos lam)

private lemma dukeLimitSL2_apply (lam : ℝ) (i j : Fin 2) :
    (dukeLimitSL2 lam : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (Real.sqrt (Real.sqrt 3 * (2 * max (-1 / 4 : ℝ) lam + 1)))⁻¹ *
        dukeLimitMatrix (max (-1 / 4 : ℝ) lam) i j := by
  change (gl2PosToSL2 (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (dukeLimitMatrix (max (-1 / 4 : ℝ) lam)) (det_dukeLimitMatrix_pos lam).ne')
    (det_dukeLimitMatrixGL2_pos lam) : Matrix (Fin 2) (Fin 2) ℝ) i j = _
  rw [gl2PosToSL2_apply, GeneralLinearGroup.val_det_apply]
  change (Real.sqrt (dukeLimitMatrix (max (-1 / 4 : ℝ) lam)).det)⁻¹ *
    dukeLimitMatrix (max (-1 / 4 : ℝ) lam) i j = _; rw [det_dukeLimitMatrix]

private lemma continuous_dukeLimitMatrix_entry {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (i j : Fin 2) : Continuous fun x ↦ dukeLimitMatrix (f x) i j := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    [simp_rw [(dukeLimitMatrix_entries _).1]; simp_rw [(dukeLimitMatrix_entries _).2.1];
     simp_rw [(dukeLimitMatrix_entries _).2.2.1];
     simp_rw [(dukeLimitMatrix_entries _).2.2.2]] <;> fun_prop

private lemma continuous_dukeLimitSL2 : Continuous dukeLimitSL2 := by
  refine (IsInducing.subtypeVal
    (t := {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1})).continuous_iff.mpr
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  change Continuous fun lam ↦ (dukeLimitSL2 lam : Matrix (Fin 2) (Fin 2) ℝ) i j
  simp_rw [dukeLimitSL2_apply]
  exact (Continuous.inv₀ (Real.continuous_sqrt.comp (by fun_prop)) fun lam ↦
    Real.sqrt_ne_zero'.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (by linarith [le_max_left (-1 / 4 : ℝ) lam]))).mul
    (continuous_dukeLimitMatrix_entry (continuous_const.max continuous_id) i j)

private lemma dukeLimitSL2_inv_smul_I_coords {lam : ℝ} (hlam : 0 ≤ lam) :
    Complex.normSq (((dukeLimitSL2 lam)⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) = 1 ∧
      (((dukeLimitSL2 lam)⁻¹ • UpperHalfPlane.I : ℍ) : ℂ).re =
        (2 * lam ^ 2 + 2 * lam - 1) / (2 * (lam ^ 2 + lam + 1)) := by
  have hμ : max (-1 / 4 : ℝ) lam = lam := max_eq_right (by linarith)
  set c := (Real.sqrt (Real.sqrt 3 * (2 * lam + 1)))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)))
  obtain ⟨he00, he01, he10, he11⟩ := dukeLimitMatrix_entries lam
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hq : 0 < 2 * (lam ^ 2 + lam + 1) := by positivity
  have hcol0 : (dukeLimitSL2 lam).1 0 0 ^ 2 + (dukeLimitSL2 lam).1 1 0 ^ 2 =
      c ^ 2 * (2 * (lam ^ 2 + lam + 1)) := by
    simp only [dukeLimitSL2_apply, hμ, he00, he10, mul_pow, div_pow, hs2, hs6]; ring
  have hcol1 : (dukeLimitSL2 lam).1 0 1 ^ 2 + (dukeLimitSL2 lam).1 1 1 ^ 2 =
      c ^ 2 * (2 * (lam ^ 2 + lam + 1)) := by
    simp only [dukeLimitSL2_apply, hμ, he01, he11, mul_pow, div_pow, hs2, hs6]; ring
  have hdot : (dukeLimitSL2 lam).1 0 0 * (dukeLimitSL2 lam).1 0 1 +
      (dukeLimitSL2 lam).1 1 0 * (dukeLimitSL2 lam).1 1 1 =
      c ^ 2 * (1 - 2 * lam - 2 * lam ^ 2) := by
    simp only [dukeLimitSL2_apply, hμ, he00, he01, he10, he11]
    rw [show c * ((2 * lam + 1) / Real.sqrt 2) * (c * (-(2 * lam + 1) / Real.sqrt 2)) +
      c * (3 / Real.sqrt 6) * (c * (3 / Real.sqrt 6)) =
      c ^ 2 * (-((2 * lam + 1) ^ 2 / Real.sqrt 2 ^ 2) + 9 / Real.sqrt 6 ^ 2) by ring, hs2, hs6]
    ring
  refine ⟨?_, ?_⟩
  · rw [normSq_coe_inv_smul_I, hcol0, hcol1, div_self (mul_ne_zero (pow_ne_zero 2 hc) hq.ne')]
  · rw [UpperHalfPlane.coe_re, re_inv_smul_I, hcol0, hdot]; field_simp [hc, hq.ne']; ring

private lemma abs_cartanToPlane_sub_le (u v : CartanSubspace) (i : Fin 2) :
    |cartanToPlane u i - cartanToPlane v i| ≤ ‖u - v‖ := by
  rw [← Pi.sub_apply, ← map_sub]
  have h1 : |cartanToPlane (u - v) i| = |(cartanToEuclidean2 (u - v)).ofLp i| := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cartanToPlane_apply_zero,
      cartanToEuclidean2_apply_zero, cartanToPlane_apply_one, cartanToEuclidean2_apply_one]
  rw [h1, ← cartanToEuclidean2.norm_map]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cartanToEuclidean2 (u - v)) i

private lemma tendsto_dukeShapeSL2_of_mem_Ioo {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    let a₁n : ℕ → ℤ := fun n ↦ ⌊(n : ℝ) ^ lam⌋; let a₂n : ℕ → ℤ := fun n ↦ (n : ℤ)
    let P : ℕ → Prop := fun n ↦ 3 ≤ a₁n n ∧ a₁n n < a₂n n ∧
      dukeThreshold < (a₁n n : ℝ) ∧ dukeThreshold < (a₂n n : ℝ) - (a₁n n : ℝ)
    (∀ᶠ n in atTop, P n) ∧ ∃ s_seq : ℕ → SL(2, ℝ),
      (∀ n (hP : P n), s_seq n = gl2PosToSL2
        (dukeShapeGL2 (a₁n n) (a₂n n) hP.1 hP.2.1) (det_dukeShapeGL2_pos hP.1 hP.2.1)) ∧
      Tendsto s_seq atTop (𝓝 (dukeLimitSL2 lam)) := by
  classical
  obtain ⟨hlam0, hlam1⟩ := hlam
  let a₁n : ℕ → ℤ := fun n ↦ ⌊(n : ℝ) ^ lam⌋; let a₂n : ℕ → ℤ := fun n ↦ (n : ℤ)
  let P : ℕ → Prop := fun n ↦ 3 ≤ a₁n n ∧ a₁n n < a₂n n ∧
    dukeThreshold < (a₁n n : ℝ) ∧ dukeThreshold < (a₂n n : ℝ) - (a₁n n : ℝ)
  have hrpow_top := (tendsto_rpow_atTop hlam0).comp tendsto_natCast_atTop_atTop
  have ha₁_top : Tendsto (fun n : ℕ ↦ (a₁n n : ℝ)) atTop atTop := tendsto_atTop_mono
    (fun n ↦ (Int.sub_one_lt_floor _).le) (tendsto_atTop_add_const_right atTop (-1 : ℝ) hrpow_top)
  have hratio_zero : Tendsto (fun n : ℕ ↦ (a₁n n : ℝ) / (a₂n n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (sub_pos.mpr hlam1)).comp
        tendsto_natCast_atTop_atTop))
      ((ha₁_top.eventually_gt_atTop 0).and (eventually_gt_atTop 0) |>.mono fun _ hn ↦
        div_nonneg hn.1.le (by positivity))
      ((eventually_gt_atTop 0).mono fun n hn ↦ by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [a₂n, Int.cast_natCast, Function.comp_apply]
        refine (div_le_div_of_nonneg_right (Int.floor_le _) hn0.le).trans_eq ?_
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn0, ← Real.rpow_neg hn0.le, neg_sub])
  have hdiff_top : Tendsto (fun n : ℕ ↦ (a₂n n : ℝ) - (a₁n n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((hratio_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_gt_atTop 0) |>.mono fun n ⟨hr, hn⟩ ↦ by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [a₂n, Int.cast_natCast]; linarith [(div_lt_iff₀ hn0).mp hr])
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop)
  have hP_ev : ∀ᶠ n : ℕ in atTop, P n :=
    (ha₁_top.eventually_gt_atTop dukeThreshold).and (hdiff_top.eventually_gt_atTop dukeThreshold)
      |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨three_le_of_dukeThreshold_lt h1, lt_of_dukeThreshold_lt_sub h2,
        h1, h2⟩
  refine ⟨hP_ev, fun n ↦ if hP : P n then gl2PosToSL2 (dukeShapeGL2 (a₁n n) (a₂n n) hP.1 hP.2.1)
    (det_dukeShapeGL2_pos hP.1 hP.2.1) else 1, fun _ hP ↦ dite_eq_left hP, ?_⟩
  let M_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ if hP : P n then
    (dukeShapeGL2 (a₁n n) (a₂n n) hP.1 hP.2.1 : Matrix (Fin 2) (Fin 2) ℝ) else dukeLimitMatrix lam
  have hM_entry (i j : Fin 2) :
      Tendsto (fun n ↦ M_seq n i j) atTop (𝓝 (dukeLimitMatrix lam i j)) := by
    let lam_n : ℕ → ℝ := fun n ↦ Real.log (a₁n n : ℝ) / Real.log (a₂n n : ℝ)
    have hlow : Tendsto (fun n : ℕ ↦ lam - Real.log 2 * (Real.log (n : ℝ))⁻¹) atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).sub ((tendsto_const_nhds (x := Real.log 2)).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    have hlam_tend : Tendsto lam_n atTop (𝓝 lam) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hlow tendsto_const_nhds
      ((hrpow_top.eventually_ge_atTop 2).and (eventually_ge_atTop 2) |>.mono fun n ⟨hp2, hn2⟩ ↦ by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have h1 := Real.log_le_log (by positivity)
          (by linarith [show (2 : ℝ) ≤ (n : ℝ) ^ lam from hp2,
            Int.sub_one_lt_floor ((n : ℝ) ^ lam)] : (n : ℝ) ^ lam / 2 ≤ a₁n n)
        rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hn0] at h1
        have h2 := div_le_div_of_nonneg_right h1 hln.le
        rw [sub_div, mul_div_cancel_right₀ _ hln.ne', div_eq_mul_inv] at h2
        simpa [lam_n, a₂n] using h2)
      ((ha₁_top.eventually_gt_atTop 0).and (eventually_ge_atTop 2) |>.mono fun n ⟨ha₁0, hn2⟩ ↦ by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        simpa [lam_n, a₂n] using (div_le_iff₀ hln).mpr
          (by rw [← Real.log_rpow hn0]; exact Real.log_le_log ha₁0 (Int.floor_le _)))
    have hE_zero : Tendsto (fun n : ℕ ↦ max (1 / (a₁n n : ℝ))
        (max (1 / (a₂n n : ℝ)) (1 / ((a₂n n : ℝ) - (a₁n n : ℝ)) + (a₁n n : ℝ) / (a₂n n : ℝ))))
        atTop (𝓝 0) := by
      simp_rw [one_div]; rw [← max_self (0 : ℝ)]
      refine (tendsto_inv_atTop_zero.comp ha₁_top).max (by
        rw [← max_self (0 : ℝ)]
        exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).max
          (by simpa [a₂n] using (tendsto_inv_atTop_zero.comp hdiff_top).add hratio_zero))
    have hdiff_zero :
        Tendsto (fun n ↦ M_seq n i j - dukeLimitMatrix (lam_n n) i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hE_zero.const_mul (12 : ℝ))
      filter_upwards [hP_ev] with n hP
      simp only [M_seq, hP, dite_true, Real.norm_eq_abs, dukeShapeGL2_apply, dukeLimitMatrix,
        Matrix.of_apply]
      obtain ⟨hb1, hb2⟩ := duke_scaled_logUnits_approx hP.1 hP.2.1
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div] at hb1 hb2 ⊢ <;>
        [exact (abs_cartanToPlane_sub_le _ _ i).trans hb1;
         exact (abs_cartanToPlane_sub_le _ _ i).trans hb2]
    simpa [lam_n] using hdiff_zero.add
      ((continuous_dukeLimitMatrix_entry continuous_id i j).continuousAt.tendsto.comp hlam_tend)
  have hdet_tend := (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hM_entry i j)
  have hdet_pos : 0 < (dukeLimitMatrix lam).det := by
    rw [det_dukeLimitMatrix]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  refine (IsInducing.subtypeVal
    (t := {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1})).tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  change Tendsto (fun n ↦ ((if hP : P n then gl2PosToSL2 (dukeShapeGL2 (a₁n n) (a₂n n) hP.1 hP.2.1)
    (det_dukeShapeGL2_pos hP.1 hP.2.1) else 1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j)
    atTop (𝓝 ((dukeLimitSL2 lam : Matrix (Fin 2) (Fin 2) ℝ) i j))
  rw [dukeLimitSL2_apply, max_eq_right (by linarith), ← det_dukeLimitMatrix lam]
  exact Filter.Tendsto.congr'
    (by filter_upwards [hP_ev] with n hP; simp [M_seq, hP, gl2PosToSL2_apply])
    (((Real.continuous_sqrt.continuousAt.tendsto.comp hdet_tend).inv₀
      (Real.sqrt_ne_zero'.mpr hdet_pos)).mul (hM_entry i j))

/-- **Proposition 3.6** (`prop-bounded-shape`): the closure in
$\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$ of the projected shapes
$\{[[\Lambda(\mathcal{O}^{(a_1, a_2)})]]_{\mathbb{H}} \mid a_1, a_2 - a_1 > C\}$ contains the
projected geodesic arc $\mathrm{SL}(2, \mathbb{Z}) \cdot B_0$. -/
theorem duke_bounded_shapes_closure_contains_arc :
    (Quotient.mk'' : ℍ → ModularCurveQuot) '' unitCircleArc ⊆
      closure {toModularCurve
        (cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂)) |
        (a₁ : ℤ) (a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
        (_ : dukeThreshold < (a₁ : ℝ) ∧ dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))} := by
  set S : Set ModularCurveQuot := {toModularCurve
    (cubicOrderUnitShape (dukeEmbeddings a₁ a₂ ha₁ ha₁₂) (dukeOrder a₁ a₂ ha₁ ha₁₂)) |
    (a₁ : ℤ) (a₂ : ℤ) (ha₁ : 3 ≤ a₁) (ha₁₂ : a₁ < a₂)
    (_ : dukeThreshold < (a₁ : ℝ) ∧ dukeThreshold < (a₂ : ℝ) - (a₁ : ℝ))}
  let F : ℝ → ModularCurveQuot := fun lam ↦ toModularCurve (QuotientGroup.mk (dukeLimitSL2 lam))
  have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ F ⁻¹' closure S := fun lam hlam ↦ by
    obtain ⟨hP_ev, s_seq, hs_eq, hs_tend⟩ := tendsto_dukeShapeSL2_of_mem_Ioo hlam
    refine mem_closure_of_tendsto
      ((continuous_toModularCurve.comp QuotientGroup.continuous_mk).continuousAt.tendsto.comp
        hs_tend) (hP_ev.mono fun n hP ↦ ⟨_, _, hP.1, hP.2.1, ⟨hP.2.2.1, hP.2.2.2⟩, ?_⟩)
    change _ = toModularCurve (QuotientGroup.mk (s_seq n))
    rw [hs_eq n hP, cubicOrderUnitShape_dukeOrder_eq_gl2ToModularLattice
      hP.1 hP.2.1 hP.2.2.1 hP.2.2.2, gl2ToModularLattice_def,
      gl2ToSL2_of_det_pos (det_dukeShapeGL2_pos hP.1 hP.2.1)]
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ F ⁻¹' closure S := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact (isClosed_closure.preimage
      (continuous_toModularCurve.comp (QuotientGroup.continuous_mk.comp continuous_dukeLimitSL2))
      ).closure_subset_iff.mpr hIoo
  rintro _ ⟨z, hz, rfl⟩; rw [mem_unitCircleArc_iff] at hz
  let g : ℝ → ℝ := fun lam ↦ (2 * lam ^ 2 + 2 * lam - 1) / (2 * (lam ^ 2 + lam + 1))
  have hg_cont : Continuous g := Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by
    nlinarith [sq_nonneg (x + 1 / 2)]
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn (show (z : ℂ).re ∈ Set.Icc (g 0) (g 1) by
      rw [show g 0 = -1 / 2 by dsimp [g]; norm_num, show g 1 = 1 / 2 by dsimp [g]; norm_num]
      simpa [neg_div] using abs_le.mp hz.1)
  obtain ⟨hnorm_lam, hre_lam⟩ := dukeLimitSL2_inv_smul_I_coords hlam_mem.1
  have hz_eq : (dukeLimitSL2 lam)⁻¹ • UpperHalfPlane.I = z := by
    ext; apply Complex.ext (hre_lam.trans hlam_eq)
    have h2 := hz.2
    rw [Complex.normSq_apply, hre_lam, show (2 * lam ^ 2 + 2 * lam - 1) /
        (2 * (lam ^ 2 + lam + 1)) = g lam from rfl, hlam_eq, ← sq, ← sq] at hnorm_lam
    rw [Complex.normSq_apply, ← sq, ← sq] at h2
    exact (sq_eq_sq₀ ((dukeLimitSL2 lam)⁻¹ • UpperHalfPlane.I).im_pos.le z.im_pos.le).mp
      (by simp only [UpperHalfPlane.coe_im] at hnorm_lam h2 ⊢; linarith)
  simpa [F, toModularCurve_mk, hz_eq] using hIcc hlam_mem

end Papers.arxiv_2502_12754
