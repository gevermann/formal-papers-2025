module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Padua Points, Dubiner Metric, Separation, Unisolvence, and Nodal Interpolant

Bivariate polynomial interpolation at the Padua points `X_M^{\mathrm{Pad}}` on `Ω = [-1, 1]^2`
for total-degree polynomials `ℙ_m(ℝ²) = MvPolynomial.restrictTotalDegree (Fin 2) ℝ m`.
The asymptotic `O((ln m)²)` Lebesgue constant bound is proved in `PaduaLebesgue`.

## Main declarations

* `Papers.arxiv_2506_03025.Vec2`, `vec2`, `paduaSquare`, `paduaDim`, `PaduaIndex`,
  `finrank_restrictTotalDegree_eq_paduaDim`, `card_paduaIndex`, `evalVec2`, `supNormOn`,
  `polyToContinuousMap`: planar domain `[-1, 1]²`, `ℙ_m(ℝ²)`, evaluation, and uniform norm.
* `paduaNode`, `paduaNodeFinset`, `paduaNode_mem_paduaSquare`, `paduaNode_injective`,
  `card_paduaNodeFinset`, `dubinerDist`: Padua nodes and Dubiner metric on `[-1, 1]²`.
* `sq_norm_sub_paduaNode_gt`, `sq_norm_sub_paduaNode_ge`, `sq_norm_sub_paduaNode_one_eq_four`:
  minimum Euclidean separation estimates for Padua nodes.
* `isUnisolvent_paduaNode`, `paduaLagrangePoly`, `paduaNodalInterp`,
  `paduaNodalLebesgueFunction`, `paduaNodalLebesgueConst`,
  `supNormOn_paduaSquare_le_mul_paduaNodalLebesgueConst`, `paduaNodalLebesgueConst_one`:
  unisolvence, Lagrange basis, interpolation operator, and exact `Λ_1 = 2`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`): Dubiner metric (Section 1),
  `\eqref{PaduaPoints}`, `\label{thmimp}` separation estimates, Section 2.2 unisolvence and
  nodal interpolation operator.

## Formalization Notes

* In `\label{thmimp}` (`paper.tex:231`), `‖x - y‖₂² ≥ (1 - cos(π/(m+1)))² + (1 - cos(π/m))²`
  fails at `m = 1` (`‖(1, 1) - (-1, 1)‖₂² = 4 < 5`, `sq_norm_sub_paduaNode_one_eq_four`), holds
  for `m ≥ 2` (`sq_norm_sub_paduaNode_ge`), and `‖x - y‖₂² > 2(1 - cos(π/(m+1)))²` holds for
  all `m ≥ 1` (`sq_norm_sub_paduaNode_gt`).
-/

@[expose] public section

namespace Papers.arxiv_2506_03025

open scoped BigOperators

/-! ### Section 1: Ambient Planar Space, Square Domain, and Polynomial Space -/

/-- Planar two-dimensional Euclidean ambient space `ℝ²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Construct a point in `Vec2` from Cartesian coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl
@[simp, grind =] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp, grind =] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl
theorem vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
@[simp] theorem vec2_eta (u : Vec2) : vec2 (u 0) (u 1) = u := vec2_ext rfl rfl
theorem sq_norm_sub_eq (u v : Vec2) : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [← dist_eq_norm, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq]
theorem sq_dist_eq (u v : Vec2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, sq_norm_sub_eq]

/-- The reference square domain `Ω = [-1, 1]²` in `Vec2`. -/
def paduaSquare : Set Vec2 := {x : Vec2 | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
theorem paduaSquare_def :
    paduaSquare = {x : Vec2 | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_paduaSquare_iff {x : Vec2} :
    x ∈ paduaSquare ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
theorem paduaSquare_nonempty : paduaSquare.Nonempty :=
  ⟨0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
theorem convex_paduaSquare : Convex ℝ paduaSquare := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨convex_Icc (-1 : ℝ) 1 hx.1 hy.1 ha hb hab, convex_Icc (-1 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
theorem isCompact_paduaSquare : IsCompact paduaSquare := by
  have himg : paduaSquare = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_paduaSquare_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const,
      Fin.forall_fin_two]
    exact ⟨fun h ↦ ⟨fun i ↦ x i, h, by ext i; rfl⟩, fun ⟨y, hy, h⟩ ↦ h ▸ hy⟩
  rw [himg]; exact (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
instance instCompactSpacePaduaSquare : CompactSpace paduaSquare :=
  isCompact_iff_compactSpace.mp isCompact_paduaSquare
instance instNonemptyPaduaSquare : Nonempty paduaSquare := paduaSquare_nonempty.to_subtype

/-- Dimension `M = (m + 1)(m + 2) / 2` of bivariate polynomials of total degree at most `m`. -/
def paduaDim (m : ℕ) : ℕ := (m + 1) * (m + 2) / 2
theorem paduaDim_def (m : ℕ) : paduaDim m = (m + 1) * (m + 2) / 2 := rfl
theorem paduaDim_pos (m : ℕ) : 0 < paduaDim m := Nat.div_pos (by nlinarith) (by omega)
theorem finrank_restrictTotalDegree_eq_paduaDim (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) = paduaDim m := by
  rw [MvPolynomial.finrank_restrictTotalDegree 2 m, add_comm 2 m, Nat.choose_symm_add,
    Nat.choose_two_right, paduaDim_def, show m + 2 - 1 = m + 1 by omega, Nat.mul_comm]

/-- Index type of bivariate multi-indices `(i, j)` satisfying `i + j ≤ m`. -/
abbrev PaduaIndex (m : ℕ) : Type := {p : ℕ × ℕ // p.1 + p.2 ≤ m}
/-- Equivalence between `PaduaIndex m` and `MvPolynomial.PrincipalLattice 2 m`. -/
def paduaIndexEquivPrincipalLattice (m : ℕ) :
    PaduaIndex m ≃ MvPolynomial.PrincipalLattice 2 m where
  toFun idx := ⟨![idx.1.1, idx.1.2], by simpa [Fin.sum_univ_two] using idx.2⟩
  invFun α := ⟨(α.1 0, α.1 1), by simpa [Fin.sum_univ_two] using α.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (by ext i; fin_cases i <;> rfl)
instance instFintypePaduaIndex (m : ℕ) : Fintype (PaduaIndex m) :=
  Fintype.ofEquiv (MvPolynomial.PrincipalLattice 2 m) (paduaIndexEquivPrincipalLattice m).symm
instance instInhabitedPaduaIndex (m : ℕ) : Inhabited (PaduaIndex m) := ⟨⟨(0, 0), by simp⟩⟩
theorem card_paduaIndex (m : ℕ) : Fintype.card (PaduaIndex m) = paduaDim m := by
  rw [Fintype.card_congr (paduaIndexEquivPrincipalLattice m), MvPolynomial.card_principalLattice,
    add_comm 2 m, Nat.choose_symm_add, Nat.choose_two_right, paduaDim_def,
    show m + 2 - 1 = m + 1 by omega, Nat.mul_comm]
/-- Enumeration equivalence between `PaduaIndex m` and `Fin (paduaDim m)`. -/
noncomputable def paduaIndexEquivFin (m : ℕ) : PaduaIndex m ≃ Fin (paduaDim m) :=
  Fintype.equivFinOfCardEq (card_paduaIndex m)

/-- Evaluation of a bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` at `x : Vec2`. -/
noncomputable def evalVec2 (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) : ℝ :=
  MvPolynomial.eval (fun k ↦ x k) p
theorem evalVec2_def (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 p x = MvPolynomial.eval (fun k ↦ x k) p := rfl
theorem evalVec2_eq_leval (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 p x = MvPolynomial.leval (fun k ↦ x k) p := rfl
@[simp] theorem evalVec2_zero (x : Vec2) : evalVec2 0 x = 0 := by simp [evalVec2_def]
@[simp] theorem evalVec2_one (x : Vec2) : evalVec2 1 x = 1 := by simp [evalVec2_def]
@[simp] theorem evalVec2_add (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 (p + q) x = evalVec2 p x + evalVec2 q x := by simp [evalVec2_def]
@[simp] theorem evalVec2_sub (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 (p - q) x = evalVec2 p x - evalVec2 q x := by simp [evalVec2_def]
@[simp] theorem evalVec2_mul (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 (p * q) x = evalVec2 p x * evalVec2 q x := by simp [evalVec2_def]
@[simp] theorem evalVec2_smul (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVec2 (c • p) x = c * evalVec2 p x := by simp [evalVec2_def]
@[simp] theorem evalVec2_C (c : ℝ) (x : Vec2) :
    evalVec2 (MvPolynomial.C c) x = c := by simp [evalVec2_def]
@[simp] theorem evalVec2_X (k : Fin 2) (x : Vec2) :
    evalVec2 (MvPolynomial.X k) x = x k := by simp [evalVec2_def]
theorem continuous_evalVec2 (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : Vec2 ↦ evalVec2 p x) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simpa [evalVec2_C] using continuous_const
  | add _ _ hp hq => simp_rw [evalVec2_add]; exact hp.add hq
  | mul_X _ k hp =>
    simp_rw [evalVec2_mul, evalVec2_X]
    exact hp.mul ((continuous_apply k).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)

/-- Uniform supremum norm `‖f‖_{∞, Ω}` of `f : Vec2 → ℝ` on `Ω : Set Vec2`. -/
noncomputable def supNormOn (Ω : Set Vec2) (f : Vec2 → ℝ) : ℝ := sSup (Set.image (fun x ↦ |f x|) Ω)
theorem supNormOn_def (Ω : Set Vec2) (f : Vec2 → ℝ) :
    supNormOn Ω f = sSup (Set.image (fun x ↦ |f x|) Ω) := rfl
theorem supNormOn_nonneg (Ω : Set Vec2) (f : Vec2 → ℝ) : 0 ≤ supNormOn Ω f :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
theorem supNormOn_le {Ω : Set Vec2} (hΩ : Ω.Nonempty) {f : Vec2 → ℝ} {M : ℝ}
    (hf : ∀ x ∈ Ω, |f x| ≤ M) : supNormOn Ω f ≤ M :=
  csSup_le (hΩ.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx)
theorem abs_le_supNormOn {Ω : Set Vec2} (hΩ : IsCompact Ω) {f : Vec2 → ℝ}
    (hf : ContinuousOn f Ω) {x : Vec2} (hx : x ∈ Ω) : |f x| ≤ supNormOn Ω f :=
  le_csSup (hΩ.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Restriction of a bounded-degree bivariate polynomial `p` to a continuous map on `Ω`. -/
noncomputable def polyToContinuousMap (Ω : Set Vec2) {m : ℕ}
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) : C(Ω, ℝ) where
  toFun x := evalVec2 p.1 x.1
  continuous_toFun := (continuous_evalVec2 p.1).comp continuous_subtype_val
@[simp, grind =] theorem polyToContinuousMap_apply (Ω : Set Vec2) {m : ℕ}
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) (x : Ω) :
    polyToContinuousMap Ω p x = evalVec2 p.1 x.1 := rfl
/-- Linear map restricting `ℙ_m(ℝ²)` to `C(Ω, ℝ)`. -/
noncomputable def polyToContinuousMapLinear (Ω : Set Vec2) (m : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ m →ₗ[ℝ] C(Ω, ℝ) where
  toFun := polyToContinuousMap Ω
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
@[simp] theorem polyToContinuousMapLinear_apply (Ω : Set Vec2) (m : ℕ)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    polyToContinuousMapLinear Ω m p = polyToContinuousMap Ω p := rfl
theorem norm_continuousMap_eq_supNormOn {Ω : Set Vec2} [CompactSpace Ω] (hΩn : Ω.Nonempty)
    (f : C(Ω, ℝ)) (g : Vec2 → ℝ) (hg : ∀ x : Ω, g x.1 = f x) : ‖f‖ = supNormOn Ω g := by
  refine le_antisymm ?_ (supNormOn_le hΩn fun x hx ↦ by
    rw [hg ⟨x, hx⟩, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩)
  rw [ContinuousMap.norm_le _ (supNormOn_nonneg Ω g)]; intro x
  have hcont : ContinuousOn g Ω := by
    rw [continuousOn_iff_continuous_domRestrict, show Ω.domRestrict g = f from funext hg]
    exact f.continuous
  rw [Real.norm_eq_abs, ← hg x]
  exact abs_le_supNormOn (isCompact_iff_compactSpace.mpr inferInstance) hcont x.2
theorem norm_polyToContinuousMap_eq_supNormOn {Ω : Set Vec2} [CompactSpace Ω] (hΩn : Ω.Nonempty)
    {m : ℕ} (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    ‖polyToContinuousMap Ω p‖ = supNormOn Ω (evalVec2 p.1) :=
  norm_continuousMap_eq_supNormOn hΩn (polyToContinuousMap Ω p) (evalVec2 p.1) fun _ ↦ rfl

/-! ### Section 2: Padua Nodes, Clenshaw–Curtis Parity Grid, and Dubiner Metric -/

/-- The Padua point `paduaNode m idx ∈ [-1, 1]²` indexed by `idx : PaduaIndex m` (`i + j ≤ m`). -/
noncomputable def paduaNode (m : ℕ) (idx : PaduaIndex m) : Vec2 :=
  vec2 ((-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos (Real.pi * (idx.1.2 : ℝ) / (m + 1 : ℝ)))
    ((-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos ((idx.1.1 : ℝ) * Real.pi / (m : ℝ)))
theorem paduaNode_def (m : ℕ) (idx : PaduaIndex m) : paduaNode m idx =
    vec2 ((-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos (Real.pi * (idx.1.2 : ℝ) / (m + 1 : ℝ)))
      ((-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos ((idx.1.1 : ℝ) * Real.pi / (m : ℝ))) := rfl
@[simp] theorem paduaNode_zero (m : ℕ) (idx : PaduaIndex m) : paduaNode m idx 0 =
    (-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos (Real.pi * (idx.1.2 : ℝ) / (m + 1 : ℝ)) := rfl
@[simp] theorem paduaNode_one (m : ℕ) (idx : PaduaIndex m) : paduaNode m idx 1 =
    (-1 : ℝ) ^ (idx.1.1 + idx.1.2) * Real.cos ((idx.1.1 : ℝ) * Real.pi / (m : ℝ)) := rfl
theorem paduaNode_mem_paduaSquare {m : ℕ} (idx : PaduaIndex m) :
    paduaNode m idx ∈ paduaSquare := by
  rw [mem_paduaSquare_iff, paduaNode_zero, paduaNode_one]
  refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩ <;>
    rw [abs_mul, abs_neg_one_pow, one_mul] <;> exact Real.abs_cos_le_one _

/-- Finite set `X_M^{\mathrm{Pad}}` of Padua nodes in `Vec2`. -/
noncomputable def paduaNodeFinset (m : ℕ) : Finset Vec2 := Finset.univ.image (paduaNode m)
theorem paduaNodeFinset_def (m : ℕ) : paduaNodeFinset m = Finset.univ.image (paduaNode m) := rfl
@[simp, grind =] theorem mem_paduaNodeFinset_iff {m : ℕ} {x : Vec2} :
    x ∈ paduaNodeFinset m ↔ ∃ idx : PaduaIndex m, paduaNode m idx = x := by
  simp [paduaNodeFinset_def]

/-- The Dubiner metric on `[-1, 1]²`. -/
noncomputable def dubinerDist (ξ η : Vec2) : ℝ :=
  max |Real.arccos (ξ 0) - Real.arccos (η 0)| |Real.arccos (ξ 1) - Real.arccos (η 1)|
theorem dubinerDist_def (ξ η : Vec2) : dubinerDist ξ η =
    max |Real.arccos (ξ 0) - Real.arccos (η 0)| |Real.arccos (ξ 1) - Real.arccos (η 1)| := rfl
theorem dubinerDist_nonneg (ξ η : Vec2) : 0 ≤ dubinerDist ξ η := le_max_of_le_left (abs_nonneg _)
@[simp] theorem dubinerDist_self (ξ : Vec2) : dubinerDist ξ ξ = 0 := by simp [dubinerDist_def]
theorem dubinerDist_comm (ξ η : Vec2) : dubinerDist ξ η = dubinerDist η ξ := by
  simp only [dubinerDist_def, abs_sub_comm]
theorem dubinerDist_triangle (ξ ζ η : Vec2) :
    dubinerDist ξ η ≤ dubinerDist ξ ζ + dubinerDist ζ η := by
  simp only [dubinerDist_def, max_le_iff]
  exact ⟨(abs_sub_le _ (Real.arccos (ζ 0)) _).trans (add_le_add (le_max_left _ _)
    (le_max_left _ _)), (abs_sub_le _ (Real.arccos (ζ 1)) _).trans (add_le_add (le_max_right _ _)
    (le_max_right _ _))⟩
theorem dubinerDist_eq_zero_iff {ξ η : Vec2} (hξ : ξ ∈ paduaSquare) (hη : η ∈ paduaSquare) :
    dubinerDist ξ η = 0 ↔ ξ = η := by
  rw [mem_paduaSquare_iff] at hξ hη
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dubinerDist_self ξ⟩; rw [dubinerDist_def] at h
  have h0 : Real.arccos (ξ 0) = Real.arccos (η 0) :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h ▸ le_max_left _ _) (abs_nonneg _)))
  have h1 : Real.arccos (ξ 1) = Real.arccos (η 1) :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h ▸ le_max_right _ _) (abs_nonneg _)))
  exact vec2_ext (by rw [← Real.cos_arccos hξ.1.1 hξ.1.2, h0, Real.cos_arccos hη.1.1 hη.1.2])
    (by rw [← Real.cos_arccos hξ.2.1 hξ.2.2, h1, Real.cos_arccos hη.2.1 hη.2.2])

end Papers.arxiv_2506_03025
end

public section
namespace Papers.arxiv_2506_03025
open scoped BigOperators

/-- Horizontal Clenshaw–Curtis grid index `a ∈ {0, ..., m + 1}` of `paduaNode m idx`. -/
def paduaGridA (m : ℕ) (idx : PaduaIndex m) : ℕ :=
  if Even (idx.1.1 + idx.1.2) then idx.1.2 else m + 1 - idx.1.2
/-- Vertical Clenshaw–Curtis grid index `b ∈ {0, ..., m}` of `paduaNode m idx`. -/
def paduaGridB (m : ℕ) (idx : PaduaIndex m) : ℕ :=
  if Even (idx.1.1 + idx.1.2) then idx.1.1 else m - idx.1.1
lemma paduaGridA_lt (m : ℕ) (idx : PaduaIndex m) : paduaGridA m idx < m + 2 := by
  have := idx.2; dsimp [paduaGridA]; split_ifs <;> omega
lemma paduaGridB_lt (m : ℕ) (idx : PaduaIndex m) : paduaGridB m idx < m + 1 := by
  have := idx.2; dsimp [paduaGridB]; split_ifs <;> omega
private lemma even_paduaGridA_add_paduaGridB (m : ℕ) (idx : PaduaIndex m) :
    Even (paduaGridA m idx + paduaGridB m idx) := by
  have := idx.2; dsimp [paduaGridA, paduaGridB]; split_ifs with he
  · simpa [add_comm] using he
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; exact ⟨m - k, by omega⟩
/-- Equivalence between `PaduaIndex m` and even-parity Clenshaw–Curtis product pairs. -/
def paduaGridEquiv (m : ℕ) :
    PaduaIndex m ≃ {p : Fin (m + 2) × Fin (m + 1) // Even (p.1.1 + p.2.1)} where
  toFun idx := ⟨(⟨paduaGridA m idx, paduaGridA_lt m idx⟩, ⟨paduaGridB m idx, paduaGridB_lt m idx⟩),
    even_paduaGridA_add_paduaGridB m idx⟩
  invFun p := if h : p.1.1.1 + p.1.2.1 ≤ m then ⟨(p.1.2.1, p.1.1.1), by omega⟩
    else ⟨(m - p.1.2.1, m + 1 - p.1.1.1), by have := p.1.1.isLt; have := p.1.2.isLt; omega⟩
  left_inv idx := by
    apply Subtype.ext; have := idx.2; simp only [paduaGridA, paduaGridB]; split_ifs <;> ext <;>
      dsimp <;> omega
  right_inv p := by
    apply Subtype.ext; have := p.1.1.isLt; have := p.1.2.isLt; have hev := p.2
    dsimp; split_ifs with hle
    · ext <;> simp [paduaGridA, paduaGridB,
        show Even (p.1.2.1 + p.1.1.1) by simpa [add_comm] using hev]
    · have hnot : ¬ Even (m - p.1.2.1 + (m + 1 - p.1.1.1)) := by
        obtain ⟨k, hk⟩ := hev; rw [Nat.not_even_iff_odd]; exact ⟨m - k, by omega⟩
      ext <;> simp only [paduaGridA, paduaGridB, hnot, ↓reduceIte] <;> omega
lemma paduaGridAB_injective (m : ℕ) :
    Function.Injective (fun ν : PaduaIndex m ↦
      ((⟨paduaGridA m ν, paduaGridA_lt m ν⟩, ⟨paduaGridB m ν, paduaGridB_lt m ν⟩) :
        Fin (m + 2) × Fin (m + 1))) :=
  fun _ _ h ↦ (paduaGridEquiv m).injective (Subtype.ext h)
lemma paduaNode_zero_eq_cos_grid (m : ℕ) (idx : PaduaIndex m) :
    paduaNode m idx 0 = Real.cos ((paduaGridA m idx : ℝ) * Real.pi / (m + 1 : ℝ)) := by
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hj : idx.1.2 ≤ m + 1 := by have := idx.2; omega
  rw [paduaNode_zero]; dsimp only [paduaGridA]; split_ifs with he
  · rw [he.neg_one_pow, one_mul, mul_comm Real.pi]
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, Nat.cast_sub hj, Nat.cast_add,
      Nat.cast_one, show ((m : ℝ) + 1 - (idx.1.2 : ℝ)) * Real.pi / (m + 1 : ℝ) =
        Real.pi - Real.pi * (idx.1.2 : ℝ) / (m + 1 : ℝ) by field_simp [hm1], Real.cos_pi_sub]
lemma paduaNode_one_eq_cos_grid {m : ℕ} (hm : 1 ≤ m) (idx : PaduaIndex m) :
    paduaNode m idx 1 = Real.cos ((paduaGridB m idx : ℝ) * Real.pi / (m : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi : idx.1.1 ≤ m := by have := idx.2; omega
  rw [paduaNode_one]; dsimp only [paduaGridB]; split_ifs with he
  · rw [he.neg_one_pow, one_mul]
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, Nat.cast_sub hi,
      show ((m : ℝ) - (idx.1.1 : ℝ)) * Real.pi / (m : ℝ) =
        Real.pi - (idx.1.1 : ℝ) * Real.pi / (m : ℝ) by field_simp [hmR], Real.cos_pi_sub]
private lemma paduaGridA_angle_mem {m : ℕ} (idx : PaduaIndex m) :
    (paduaGridA m idx : ℝ) * Real.pi / (m + 1 : ℝ) ∈ Set.Icc 0 Real.pi :=
  ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
    have : (paduaGridA m idx : ℝ) ≤ (m + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (paduaGridA_lt m idx)
    nlinarith [Real.pi_pos])⟩
private lemma paduaGridB_angle_mem {m : ℕ} (hm : 1 ≤ m) (idx : PaduaIndex m) :
    (paduaGridB m idx : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi :=
  ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by
    have : (paduaGridB m idx : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (paduaGridB_lt m idx)
    nlinarith [Real.pi_pos])⟩
theorem paduaNode_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (paduaNode m) := by
  intro idx₁ idx₂ h; have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h0 := congrArg (fun v : Vec2 ↦ v 0) h; have h1 := congrArg (fun v : Vec2 ↦ v 1) h
  rw [paduaNode_zero_eq_cos_grid, paduaNode_zero_eq_cos_grid] at h0
  rw [paduaNode_one_eq_cos_grid hm, paduaNode_one_eq_cos_grid hm] at h1
  have ha : paduaGridA m idx₁ = paduaGridA m idx₂ := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hm1_pos.ne').mp
      (Real.injOn_cos (paduaGridA_angle_mem idx₁) (paduaGridA_angle_mem idx₂) h0))
  have hb : paduaGridB m idx₁ = paduaGridB m idx₂ := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hm_pos.ne').mp
      (Real.injOn_cos (paduaGridB_angle_mem hm idx₁) (paduaGridB_angle_mem hm idx₂) h1))
  exact (paduaGridEquiv m).injective (Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)))
theorem card_paduaNodeFinset {m : ℕ} (hm : 1 ≤ m) : (paduaNodeFinset m).card = paduaDim m := by
  rw [paduaNodeFinset_def, Finset.card_image_of_injective _ (paduaNode_injective hm),
    Finset.card_univ, card_paduaIndex]
theorem paduaNodeFinset_subset_paduaSquare {m : ℕ} :
    ∀ x ∈ paduaNodeFinset m, x ∈ paduaSquare := fun x hx ↦ by
  rcases mem_paduaNodeFinset_iff.mp hx with ⟨idx, rfl⟩; exact paduaNode_mem_paduaSquare idx

/-! ### Section 3: Minimum Euclidean Separation of Padua Points -/

private lemma abs_cos_sub_cos_ge_one_sub_cos {u v h : ℝ}
    (hu : u ∈ Set.Icc 0 Real.pi) (hv : v ∈ Set.Icc 0 Real.pi)
    (hh0 : 0 ≤ h) (hhpi : h ≤ Real.pi) (huv : h ≤ |u - v|) :
    1 - Real.cos h ≤ |Real.cos u - Real.cos v| := by
  wlog hle : u ≤ v
  · rw [abs_sub_comm u v] at huv; rw [abs_sub_comm (Real.cos u)]
    exact this hv hu hh0 hhpi huv (le_of_not_ge hle)
  have hdiff : h ≤ v - u := by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at huv
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hv.2, hu.1])
    (by linarith : h / 2 ≤ (v - u) / 2)
  have hsin_le_sum : Real.sin (h / 2) ≤ Real.sin ((u + v) / 2) := by
    rcases le_or_gt ((u + v) / 2) (Real.pi / 2) with hs | hs
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs (by linarith [hu.1])
    · rw [← Real.sin_pi_sub ((u + v) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hv.2])
  have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : h / 2 ≤ Real.pi)
  have hcos_eq : Real.cos u - Real.cos v = 2 * Real.sin ((u + v) / 2) * Real.sin ((v - u) / 2) := by
    rw [Real.cos_sub_cos, show (u - v) / 2 = -((v - u) / 2) by ring, Real.sin_neg]; ring
  have hhalf : 1 - Real.cos h = 2 * Real.sin (h / 2) ^ 2 := by
    have := Real.cos_two_mul' (h / 2); have := Real.sin_sq_add_cos_sq (h / 2)
    rw [show 2 * (h / 2) = h by ring] at *; linarith
  have hmul : 2 * Real.sin (h / 2) ^ 2 ≤ 2 * Real.sin ((u + v) / 2) * Real.sin ((v - u) / 2) := by
    nlinarith
  rw [hhalf]; rw [← hcos_eq] at hmul; exact hmul.trans (le_abs_self _)

private lemma sq_cos_grid_diff_ge {n : ℕ} (hn : 1 ≤ n) {a b : ℕ}
    (ha : (a : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi)
    (hb : (b : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi)
    {k : ℕ} (hk : (k : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi) (hkab : k ≤ Int.natAbs ((a : ℤ) - b)) :
    (1 - Real.cos ((k : ℝ) * (Real.pi / (n : ℝ)))) ^ 2 ≤
      (Real.cos ((a : ℝ) * Real.pi / (n : ℝ)) - Real.cos ((b : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkabR : (k : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
      exact_mod_cast (by omega : k ≤ b - a)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]; exact_mod_cast (by omega : k ≤ a - b)
  have hbd := abs_cos_sub_cos_ge_one_sub_cos ha hb (div_nonneg (mul_nonneg (Nat.cast_nonneg k)
      Real.pi_pos.le) hn_pos.le) hk (by
    rw [show (a : ℝ) * Real.pi / (n : ℝ) - (b : ℝ) * Real.pi / (n : ℝ) =
        ((a : ℝ) - (b : ℝ)) * Real.pi / (n : ℝ) by ring,
      abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkabR Real.pi_pos.le) hn_pos.le)
  rw [← sq_abs (Real.cos ((a : ℝ) * Real.pi / (n : ℝ)) - _), ← mul_div_assoc]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one _)) hbd 2

private lemma one_sub_cos_two_mul_ge_sq_sum {m : ℕ} (hm : 2 ≤ m) :
    (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2 + (1 - Real.cos (Real.pi / (m : ℝ))) ^ 2 ≤
      (1 - Real.cos (2 * (Real.pi / (m + 1 : ℝ)))) ^ 2 := by
  by_cases hm2 : m = 2
  · subst hm2; have h23 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
      rw [Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    norm_num [Real.cos_pi_div_three, Real.cos_pi_div_two, h23]
  · have hm3 : 3 ≤ m := by omega
    set θ : ℝ := Real.pi / (m + 1 : ℝ); set φ : ℝ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt1 : θ < 0.8 := by
      have := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by exact_mod_cast (by omega : 4 ≤ m + 1) : (4 : ℝ) ≤ m + 1)
      linarith [Real.pi_lt_d2]
    have hθ2 : θ ^ 2 < 0.64 := by nlinarith
    have := Real.sin_gt_sub_cube hθ_pos
    have hsin_lb : 0.85 * θ ≤ Real.sin θ := by nlinarith
    have h2t_lb : 1.445 * θ ^ 2 ≤ 1 - Real.cos (2 * θ) := by
      rw [Real.cos_two_mul']; have := Real.sin_sq_add_cos_sq θ; nlinarith
    have h1θ_ub : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have h1φ_ub : 1 - Real.cos φ ≤ φ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
    have hφ_le : φ ≤ 4 / 3 * θ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm_le : (m + 1 : ℝ) / (m : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm3
        linarith
      rw [show φ = ((m + 1 : ℝ) / (m : ℝ)) * θ by dsimp [φ, θ]; field_simp]; nlinarith
    have := pow_le_pow_left₀ (by positivity) hφ_le 2
    have h1φ_le : 1 - Real.cos φ ≤ 8 / 9 * θ ^ 2 := by nlinarith
    have := pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one θ)) h1θ_ub 2
    have := pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one φ)) h1φ_le 2
    have := pow_le_pow_left₀ (by positivity) h2t_lb 2; nlinarith

private lemma paduaGrid_coord_sep {m : ℕ} {idx₁ idx₂ : PaduaIndex m} (hne : idx₁ ≠ idx₂) :
    (paduaGridA m idx₁ ≠ paduaGridA m idx₂ ∧ paduaGridB m idx₁ ≠ paduaGridB m idx₂) ∨
      (paduaGridA m idx₁ = paduaGridA m idx₂ ∧
        2 ≤ Int.natAbs ((paduaGridB m idx₁ : ℤ) - paduaGridB m idx₂)) ∨
      (paduaGridB m idx₁ = paduaGridB m idx₂ ∧
        2 ≤ Int.natAbs ((paduaGridA m idx₁ : ℤ) - paduaGridA m idx₂)) := by
  have hAB_ne : (paduaGridA m idx₁, paduaGridB m idx₁) ≠
      (paduaGridA m idx₂, paduaGridB m idx₂) := fun heq ↦
    hne ((paduaGridEquiv m).injective (Subtype.ext (Prod.ext (Fin.ext (Prod.ext_iff.mp heq).1)
      (Fin.ext (Prod.ext_iff.mp heq).2))))
  obtain ⟨_, hk₁⟩ := even_paduaGridA_add_paduaGridB m idx₁
  obtain ⟨_, hk₂⟩ := even_paduaGridA_add_paduaGridB m idx₂
  by_cases ha : paduaGridA m idx₁ = paduaGridA m idx₂
  · right; left; have : paduaGridB m idx₁ ≠ paduaGridB m idx₂ := fun hb ↦ hAB_ne (Prod.ext ha hb)
    exact ⟨ha, by omega⟩
  · by_cases hb : paduaGridB m idx₁ = paduaGridB m idx₂
    · right; right; exact ⟨hb, by omega⟩
    · left; exact ⟨ha, hb⟩

/-- Exact lower bound on the squared Euclidean distance between distinct Padua nodes (`m ≥ 2`). -/
theorem sq_norm_sub_paduaNode_ge {m : ℕ} (hm : 2 ≤ m) {idx₁ idx₂ : PaduaIndex m}
    (hne : idx₁ ≠ idx₂) :
    (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2 + (1 - Real.cos (Real.pi / (m : ℝ))) ^ 2 ≤
      ‖paduaNode m idx₁ - paduaNode m idx₂‖ ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [sq_norm_sub_eq, paduaNode_zero_eq_cos_grid, paduaNode_zero_eq_cos_grid,
    paduaNode_one_eq_cos_grid hm1, paduaNode_one_eq_cos_grid hm1]
  have ha₁ := paduaGridA_angle_mem idx₁; have ha₂ := paduaGridA_angle_mem idx₂
  have hb₁ := paduaGridB_angle_mem hm1 idx₁; have hb₂ := paduaGridB_angle_mem hm1 idx₂
  have hθpi : Real.pi / (m + 1 : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have hφpi : Real.pi / (m : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hm1)
  rcases paduaGrid_coord_sep hne with ⟨ha, hb⟩ | ⟨_, hb2⟩ | ⟨_, ha2⟩
  · have hdx := sq_cos_grid_diff_ge (n := m + 1) (k := 1) (by omega) (by push_cast; exact ha₁)
      (by push_cast; exact ha₂) (by push_cast; simp [hθpi]) (by omega)
    have hdy := sq_cos_grid_diff_ge (n := m) (k := 1) hm1 hb₁ hb₂ (by simp [hφpi]) (by omega)
    push_cast at hdx hdy; simp only [one_mul] at hdx hdy; exact add_le_add hdx hdy
  · have h2φpi : (2 : ℝ) * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]; have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith [Real.pi_pos]
    have hdy := sq_cos_grid_diff_ge (n := m) (k := 2) hm1 hb₁ hb₂ (by push_cast; exact h2φpi) hb2
    have hcos_lt : Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / (m + 1 : ℝ)) :=
      Real.strictAntiOn_cos ⟨by positivity, hθpi⟩ ⟨by positivity, hφpi⟩
        (div_lt_div_of_pos_left Real.pi_pos hm_pos (by linarith))
    have hsq : (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2 ≤
        (1 - Real.cos (Real.pi / (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith) 2
    have hcos_nn : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := Real.cos_nonneg_of_mem_Icc ⟨by
      linarith [Real.pi_pos, div_nonneg Real.pi_pos.le hm_pos.le], by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith [Real.pi_pos]⟩
    have h1c : 0 ≤ 1 - Real.cos (Real.pi / (m : ℝ)) := sub_nonneg.mpr (Real.cos_le_one _)
    have hle := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (1 - Real.cos (Real.pi / (m : ℝ))))
      (by linarith : 1 ≤ 1 + Real.cos (Real.pi / (m : ℝ)))
    have h4 : 4 * (1 - Real.cos (Real.pi / (m : ℝ))) ^ 2 ≤
        (1 - Real.cos (2 * (Real.pi / (m : ℝ)))) ^ 2 := by
      rw [show 1 - Real.cos (2 * (Real.pi / (m : ℝ))) =
          2 * (1 - Real.cos (Real.pi / (m : ℝ))) * (1 + Real.cos (Real.pi / (m : ℝ))) by
        rw [Real.cos_two_mul]; ring]
      exact (by ring : 4 * (1 - Real.cos (Real.pi / (m : ℝ))) ^ 2 =
        (2 * (1 - Real.cos (Real.pi / (m : ℝ)))) ^ 2) ▸ pow_le_pow_left₀ (by positivity) hle 2
    push_cast at hdy; nlinarith [sq_nonneg
      (Real.cos ((paduaGridA m idx₁ : ℝ) * Real.pi / (m + 1 : ℝ)) -
       Real.cos ((paduaGridA m idx₂ : ℝ) * Real.pi / (m + 1 : ℝ)))]
  · have h2θpi : ((2 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) ≤ Real.pi := by
      have hm1_ge : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
      push_cast at hm1_ge ⊢; rw [div_le_iff₀ hm1_pos]; nlinarith [Real.pi_pos]
    have hdx := sq_cos_grid_diff_ge (n := m + 1) (k := 2) (by omega) (by push_cast; exact ha₁)
      (by push_cast; exact ha₂) h2θpi ha2
    push_cast at hdx; nlinarith [one_sub_cos_two_mul_ge_sq_sum hm,
      sq_nonneg (Real.cos ((paduaGridB m idx₁ : ℝ) * Real.pi / (m : ℝ)) -
        Real.cos ((paduaGridB m idx₂ : ℝ) * Real.pi / (m : ℝ)))]

/-- Strict minimum Euclidean separation between distinct Padua nodes for every `m ≥ 1`. -/
theorem sq_norm_sub_paduaNode_gt {m : ℕ} (hm : 1 ≤ m) {idx₁ idx₂ : PaduaIndex m}
    (hne : idx₁ ≠ idx₂) :
    2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))) ^ 2 <
      ‖paduaNode m idx₁ - paduaNode m idx₂‖ ^ 2 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [show (2 : ℝ) * (1 - Real.cos (Real.pi / ((1 : ℕ) + 1 : ℝ))) ^ 2 = 2 by
        norm_num [Real.cos_pi_div_two],
      sq_norm_sub_eq, paduaNode_zero, paduaNode_zero, paduaNode_one, paduaNode_one]
    rcases idx₁ with ⟨⟨i₁, j₁⟩, hi₁⟩; rcases idx₂ with ⟨⟨i₂, j₂⟩, hi₂⟩
    have hpair : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hne (Subtype.ext h)
    rcases show (i₁ = 0 ∧ j₁ = 0) ∨ (i₁ = 0 ∧ j₁ = 1) ∨ (i₁ = 1 ∧ j₁ = 0) by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases show (i₂ = 0 ∧ j₂ = 0) ∨ (i₂ = 0 ∧ j₂ = 1) ∨ (i₂ = 1 ∧ j₂ = 0) by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | contradiction | norm_num [Real.cos_pi_div_two, Real.cos_pi]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hθpi : Real.pi / (m + 1 : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    have hφpi : Real.pi / (m : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hm)
    have hcos_lt : Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / (m + 1 : ℝ)) :=
      Real.strictAntiOn_cos ⟨by positivity, hθpi⟩ ⟨by positivity, hφpi⟩
        (div_lt_div_of_pos_left Real.pi_pos hm_pos (by linarith))
    have h1θ_pos : 0 < 1 - Real.cos (Real.pi / (m + 1 : ℝ)) := by
      have : Real.cos (Real.pi / (m + 1 : ℝ)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, hθpi⟩ (by positivity)
      simpa using this
    have hge := sq_norm_sub_paduaNode_ge hm2 hne; nlinarith

/-- Witness at `m = 1`: `‖paduaNode 1 (0, 0) - paduaNode 1 (1, 0)‖² = 4 < 5`. -/
theorem sq_norm_sub_paduaNode_one_eq_four :
    ‖paduaNode 1 ⟨(0, 0), by omega⟩ - paduaNode 1 ⟨(1, 0), by omega⟩‖ ^ 2 = 4 ∧
      (4 : ℝ) < (1 - Real.cos (Real.pi / (1 + 1 : ℝ))) ^ 2 +
        (1 - Real.cos (Real.pi / (1 : ℝ))) ^ 2 :=
  ⟨by rw [sq_norm_sub_eq, paduaNode_zero, paduaNode_zero, paduaNode_one, paduaNode_one]
      norm_num [Real.cos_pi], by norm_num [Real.cos_pi_div_two, Real.cos_pi]⟩

/-! ### Section 4: Lobatto & Padua Quadrature, Unisolvence, and Nodal Interpolant -/

/-- Clenshaw–Curtis (Lobatto) endpoint-halved quadrature weight. -/
noncomputable def lobattoWt (n : ℕ) (a : Fin (n + 1)) : ℝ :=
  if a = 0 ∨ a = Fin.last n then 1 / 2 else 1
lemma lobattoWt_pos (n : ℕ) (a : Fin (n + 1)) : 0 < lobattoWt n a := by
  dsimp [lobattoWt]; split_ifs <;> norm_num
lemma lobattoWt_le_one (n : ℕ) (a : Fin (n + 1)) : lobattoWt n a ≤ 1 := by
  dsimp [lobattoWt]; split_ifs <;> norm_num
private noncomputable def lobattoNode (n : ℕ) (a : Fin (n + 1)) : ℝ :=
  Real.cos ((a : ℝ) * Real.pi / (n : ℝ))
private noncomputable def lobattoQuad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ a : Fin (n + 1), lobattoWt n a * f (lobattoNode n a)
private lemma two_mul_sin_mul_cos (x y : ℝ) :
    2 * Real.sin x * Real.cos y = Real.sin (y + x) - Real.sin (y - x) := by
  rw [Real.sin_add, Real.sin_sub]; ring
private lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (y - x) - Real.cos (y + x) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma sum_lobattoWt_mul_eq {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ a : Fin (n + 1), lobattoWt n a * f a.1 =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.range n, (f a + f (a + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h1 : ∀ a : Fin k, lobattoWt (k + 1) a.succ.castSucc = 1 := fun a ↦ by
    dsimp [lobattoWt]; rw [ite_eq_right_iff.mpr]; rintro (h | h)
    · exact absurd (congrArg Fin.val h) (by simp)
    · exact absurd (congrArg Fin.val h) (by simp; omega)
  have h0 : lobattoWt (k + 1) (0 : Fin (k + 1)).castSucc = 1 / 2 := by simp [lobattoWt]
  have hl : lobattoWt (k + 1) (Fin.last (k + 1)) = 1 / 2 := by simp [lobattoWt]
  simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last, h0, hl, h1, one_mul,
    Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ f (a + 1)), Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' f k, Finset.sum_range_succ (fun a ↦ f (a + 1)) k]; ring

private lemma lobattoQuad_T_eq {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ 2 * n) :
    lobattoQuad n (fun x ↦ (Polynomial.Chebyshev.T ℝ (r : ℕ)).eval x) =
      if r = 0 ∨ r = 2 * n then 1 else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwt : ∑ a : Fin (n + 1), lobattoWt n a = (n : ℝ) := by
    have h := sum_lobattoWt_mul_eq hn (fun _ ↦ 1)
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h; linarith
  rw [lobattoQuad]; simp_rw [show ∀ a : Fin (n + 1),
      (Polynomial.Chebyshev.T ℝ r).eval (lobattoNode n a) =
        Real.cos ((a : ℝ) * ((r : ℝ) * Real.pi / (n : ℝ))) from fun a ↦ by
    dsimp [lobattoNode]; rw [Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring]
  by_cases hr0 : r = 0
  · subst hr0; simp [hwt, hn_pos.ne']
  · by_cases hr2n : r = 2 * n
    · subst hr2n
      simp_rw [show ∀ a : Fin (n + 1),
          Real.cos ((a : ℝ) * (((2 * n : ℕ) : ℝ) * Real.pi / (n : ℝ))) = 1 from fun a ↦ by
        rw [show (a : ℝ) * (((2 * n : ℕ) : ℝ) * Real.pi / (n : ℝ)) = (2 * a.1 : ℕ) * Real.pi by
            push_cast; field_simp [hn_pos.ne'], Real.cos_nat_mul_pi]; simp [pow_mul],
        mul_one]
      rw [hwt]; simp [hn_pos.ne']
    · simp only [hr0, hr2n, or_self, ↓reduceIte]; set θ : ℝ := (r : ℝ) * Real.pi / (n : ℝ)
      have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi
        (by have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0); positivity)
        (by rw [show θ / 2 = (r : ℝ) * Real.pi / (2 * (n : ℝ)) by dsimp [θ]; ring,
              div_lt_iff₀ (by positivity)]
            have : (r : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : r < 2 * n)
            nlinarith [Real.pi_pos])
      have hterm : ∀ a : ℕ, Real.sin (θ / 2) *
          (Real.cos ((a : ℝ) * θ) + Real.cos (((a + 1 : ℕ) : ℝ) * θ)) =
          Real.cos (θ / 2) * (Real.sin (((a + 1 : ℕ) : ℝ) * θ) - Real.sin ((a : ℝ) * θ)) :=
        fun a ↦ by
          rw [Nat.cast_add, Nat.cast_one, Real.cos_add_cos,
            show ((a : ℝ) * θ + ((a : ℝ) + 1) * θ) / 2 = (a : ℝ) * θ + θ / 2 by ring,
            show ((a : ℝ) * θ - ((a : ℝ) + 1) * θ) / 2 = -(θ / 2) by ring, Real.cos_neg,
            show Real.sin (θ / 2) * (2 * Real.cos ((a : ℝ) * θ + θ / 2) * Real.cos (θ / 2)) =
              Real.cos (θ / 2) * (2 * Real.sin (θ / 2) * Real.cos ((a : ℝ) * θ + θ / 2)) by ring,
            two_mul_sin_mul_cos,
            show (a : ℝ) * θ + θ / 2 + θ / 2 = ((a : ℝ) + 1) * θ by ring,
            show (a : ℝ) * θ + θ / 2 - θ / 2 = (a : ℝ) * θ by ring]
      have hsum : 2 * Real.sin (θ / 2) *
          ∑ a : Fin (n + 1), lobattoWt n a * Real.cos ((a : ℝ) * θ) =
          Real.cos (θ / 2) * (Real.sin ((n : ℝ) * θ) - Real.sin ((0 : ℕ) * θ)) := by
        rw [sum_lobattoWt_mul_eq hn (fun a ↦ Real.cos ((a : ℝ) * θ)),
          show 2 * Real.sin (θ / 2) * ((1 / 2 : ℝ) * ∑ a ∈ Finset.range n,
              (Real.cos ((a : ℝ) * θ) + Real.cos (((a + 1 : ℕ) : ℝ) * θ))) =
            ∑ a ∈ Finset.range n, Real.sin (θ / 2) *
              (Real.cos ((a : ℝ) * θ) + Real.cos (((a + 1 : ℕ) : ℝ) * θ)) by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_range_sub (fun a : ℕ ↦ Real.sin ((a : ℝ) * θ))]
      rw [show (n : ℝ) * θ = (r : ℕ) * Real.pi by dsimp [θ]; field_simp [hn_pos.ne'],
        Real.sin_nat_mul_pi, Nat.cast_zero, zero_mul, Real.sin_zero, sub_zero, mul_zero] at hsum
      rw [(mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hsin_pos.ne'), mul_zero]

private lemma lobattoQuad_T_eq_of_lt_four_mul {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    lobattoQuad n (fun x ↦ (Polynomial.Chebyshev.T ℝ (r : ℕ)).eval x) =
      if r = 0 ∨ r = 2 * n then 1 else 0 := by
  by_cases hr2n : r ≤ 2 * n
  · exact lobattoQuad_T_eq hn hr2n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; let s : ℕ := r - 2 * n
    have hs : lobattoQuad n (fun x ↦ (Polynomial.Chebyshev.T ℝ (r : ℕ)).eval x) =
        lobattoQuad n (fun x ↦ (Polynomial.Chebyshev.T ℝ (s : ℕ)).eval x) := by
      dsimp [lobattoQuad]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; dsimp [lobattoNode]
      rw [Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos,
        show ((r : ℕ) : ℤ) = (2 * n + s : ℕ) by omega,
        show (((2 * n + s : ℕ) : ℤ) : ℝ) * ((a : ℝ) * Real.pi / (n : ℝ)) =
          ((s : ℕ) : ℝ) * ((a : ℝ) * Real.pi / (n : ℝ)) + ((a.1 : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; field_simp [hn_pos.ne']; ring, Real.cos_add_int_mul_two_pi]; congr 1
    rw [hs, lobattoQuad_T_eq hn (by omega)]
    simp [show s ≠ 0 by omega, show s ≠ 2 * n by omega,
      show r ≠ 0 by omega, show r ≠ 2 * n by omega]

/-- Discrete Lobatto inner-product diagonal norm squared `‖T_j‖²_{Q_n}`. -/
@[expose] noncomputable def lobattoDiagWt (n j : ℕ) : ℝ := if j = 0 ∨ j = n then 1 else 1 / 2
lemma lobattoDiagWt_def (n j : ℕ) : lobattoDiagWt n j = if j = 0 ∨ j = n then 1 else 1 / 2 := rfl
private lemma lobattoDiagWt_pos (n j : ℕ) : 0 < lobattoDiagWt n j := by
  dsimp [lobattoDiagWt]; split_ifs <;> norm_num
private lemma lobattoQuad_add_const_mul {n : ℕ} (c : ℝ) (f g : ℝ → ℝ) :
    lobattoQuad n (fun x ↦ c * (f x + g x)) = c * (lobattoQuad n f + lobattoQuad n g) := by
  simp only [lobattoQuad, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma eval_T_mul_T_nat (j k : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ k).eval x =
      (1 / 2 : ℝ) * ((Polynomial.Chebyshev.T ℝ ((j + k : ℕ) : ℤ)).eval x +
        (Polynomial.Chebyshev.T ℝ ((Int.natAbs ((j : ℤ) - k) : ℕ) : ℤ)).eval x) := by
  simpa [Nat.cast_add] using Polynomial.Chebyshev.eval_T_mul_eval_T_nat_real j k x

private lemma lobattoQuad_T_mul_T_eq {n : ℕ} (hn : 1 ≤ n) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    lobattoQuad n (fun x ↦
        (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ k).eval x) =
      if j = k then lobattoDiagWt n j else 0 := by
  rw [show (fun x ↦ (Polynomial.Chebyshev.T ℝ j).eval x * (Polynomial.Chebyshev.T ℝ k).eval x) =
      fun x ↦ (1 / 2 : ℝ) * ((Polynomial.Chebyshev.T ℝ ((j + k : ℕ) : ℤ)).eval x +
        (Polynomial.Chebyshev.T ℝ ((Int.natAbs ((j : ℤ) - k) : ℕ) : ℤ)).eval x) from
      funext (eval_T_mul_T_nat j k),
    lobattoQuad_add_const_mul, lobattoQuad_T_eq hn (by omega), lobattoQuad_T_eq hn (by omega)]
  dsimp only [lobattoDiagWt]; by_cases hjk : j = k
  · subst hjk; rw [show Int.natAbs ((j : ℤ) - j) = 0 by omega]
    by_cases hj0 : j = 0 <;> by_cases hjn : j = n
    · omega
    · simp [hj0]; norm_num
    · simp [hjn, show n + n = 2 * n by omega]; norm_num
    · simp [hj0, hjn, show j + j ≠ 2 * n by omega]
  · simp [hjk, show j + k ≠ 2 * n by omega, show Int.natAbs ((j : ℤ) - k) ≠ 0 by omega,
      show Int.natAbs ((j : ℤ) - k) ≠ 2 * n by omega]; omega

private lemma lobattoQuad_T_triple_eq_zero {n : ℕ} (hn : 1 ≤ n) {j k : ℕ}
    (hj : j ≤ n) (hk : k ≤ n) (h : j + k < n ∨ (j < n ∧ k < n ∧ j + k ≠ n)) :
    lobattoQuad n (fun x ↦ (Polynomial.Chebyshev.T ℝ j).eval x *
      (Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ n).eval x) = 0 := by
  have heq : (fun x ↦ (Polynomial.Chebyshev.T ℝ j).eval x *
      (Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ n).eval x) =
      fun x ↦ (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * ((Polynomial.Chebyshev.T ℝ ((j + k + n : ℕ) : ℤ)).eval x +
          (Polynomial.Chebyshev.T ℝ ((Int.natAbs ((j + k : ℤ) - n) : ℕ) : ℤ)).eval x) +
        (1 / 2 : ℝ) * ((Polynomial.Chebyshev.T ℝ ((Int.natAbs ((j : ℤ) - k) + n : ℕ) : ℤ)).eval x +
          (Polynomial.Chebyshev.T ℝ
            ((Int.natAbs ((Int.natAbs ((j : ℤ) - k) : ℤ) - n) : ℕ) : ℤ)).eval x)) := by
    ext x; rw [eval_T_mul_T_nat j k x, mul_add, add_mul]
    have t1 := eval_T_mul_T_nat (j + k) n x
    have t2 := eval_T_mul_T_nat (Int.natAbs ((j : ℤ) - k)) n x
    simp only [Nat.cast_add] at t1 t2 ⊢; linarith
  have hj_lt : j < n := by rcases h with h | ⟨h1, _, _⟩ <;> omega
  have hk_lt : k < n := by rcases h with h | ⟨_, h2, _⟩ <;> omega
  have hjk_lt : Int.natAbs ((j : ℤ) - k) < n := by omega
  have hjk_lt' : |(j : ℤ) - k| < (n : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hjk_lt
  have habs_nn : (0 : ℤ) ≤ |(j : ℤ) - k| := abs_nonneg _
  rw [heq, lobattoQuad_add_const_mul, lobattoQuad_add_const_mul, lobattoQuad_add_const_mul,
    lobattoQuad_T_eq_of_lt_four_mul hn (by omega), lobattoQuad_T_eq_of_lt_four_mul hn (by omega),
    lobattoQuad_T_eq_of_lt_four_mul hn (by omega), lobattoQuad_T_eq_of_lt_four_mul hn (by omega)]
  have hn0 : n ≠ 0 := by omega
  have d1 : j + k + n ≠ 0 ∧ j + k + n ≠ 2 * n := by rcases h with h | ⟨_, _, _⟩ <;> omega
  have d2 : Int.natAbs ((j + k : ℤ) - n) ≠ 0 ∧ Int.natAbs ((j + k : ℤ) - n) ≠ 2 * n := by
    rcases h with h | ⟨_, _, _⟩ <;> omega
  have d3 : Int.natAbs ((j : ℤ) - k) + n ≠ 0 ∧ Int.natAbs ((j : ℤ) - k) + n ≠ 2 * n := by omega
  have d4 : |(j : ℤ) - k| - (n : ℤ) ≠ 0 ∧ Int.natAbs (|(j : ℤ) - k| - (n : ℤ)) ≠ 2 * n := by
    constructor <;> omega
  simp [d1, d2, d3, d4, hn0]

private noncomputable def paduaProdQuad (m : ℕ) (f : Vec2 → ℝ) : ℝ :=
  (1 / ((m + 1 : ℝ) * (m : ℝ))) * ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
    lobattoWt (m + 1) a * lobattoWt m b * f (vec2 (lobattoNode (m + 1) a) (lobattoNode m b))
private noncomputable def paduaQuad (m : ℕ) (f : Vec2 → ℝ) : ℝ :=
  (2 / ((m + 1 : ℝ) * (m : ℝ))) * ∑ idx : PaduaIndex m,
    lobattoWt (m + 1) ⟨paduaGridA m idx, paduaGridA_lt m idx⟩ *
      lobattoWt m ⟨paduaGridB m idx, paduaGridB_lt m idx⟩ * f (paduaNode m idx)

private lemma paduaQuad_eq_paduaProdQuad {m : ℕ} (hm : 1 ≤ m) (f : Vec2 → ℝ) :
    paduaQuad m f = paduaProdQuad m (fun x ↦ f x *
      (1 + (Polynomial.Chebyshev.T ℝ (m + 1)).eval (x 0) *
        (Polynomial.Chebyshev.T ℝ m).eval (x 1))) := by
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_prod : ∀ (a : Fin (m + 2)) (b : Fin (m + 1)),
      1 + (Polynomial.Chebyshev.T ℝ (m + 1)).eval (lobattoNode (m + 1) a) *
        (Polynomial.Chebyshev.T ℝ m).eval (lobattoNode m b) =
        if Even (a.1 + b.1) then (2 : ℝ) else 0 := fun a b ↦ by
    have ha : (Polynomial.Chebyshev.T ℝ (m + 1)).eval (lobattoNode (m + 1) a) = (-1 : ℝ) ^ a.1 := by
      dsimp [lobattoNode]; rw [Polynomial.Chebyshev.T_real_cos]; push_cast
      rw [show ((m : ℝ) + 1) * ((a.1 : ℝ) * Real.pi / ((m : ℝ) + 1)) = (a.1 : ℕ) * Real.pi by
        field_simp [hm1_pos.ne'], Real.cos_nat_mul_pi]
    have hb : (Polynomial.Chebyshev.T ℝ m).eval (lobattoNode m b) = (-1 : ℝ) ^ b.1 := by
      dsimp [lobattoNode]; rw [Polynomial.Chebyshev.T_real_cos]; push_cast
      rw [show (m : ℝ) * ((b.1 : ℝ) * Real.pi / (m : ℝ)) = (b.1 : ℕ) * Real.pi by
        field_simp [hm_pos.ne'], Real.cos_nat_mul_pi]
    rw [ha, hb, ← pow_add]; split_ifs with he
    · rw [he.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
  simp only [paduaProdQuad, vec2_zero, vec2_one]; simp_rw [hT_prod]
  rw [show ∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
      lobattoWt (m + 1) a * lobattoWt m b * (f (vec2 (lobattoNode (m + 1) a) (lobattoNode m b)) *
        (if Even (a.1 + b.1) then (2 : ℝ) else 0)) =
      2 * ∑ p : Fin (m + 2) × Fin (m + 1),
        (if Even (p.1.1 + p.2.1) then lobattoWt (m + 1) p.1 * lobattoWt m p.2 *
            f (vec2 (lobattoNode (m + 1) p.1) (lobattoNode m p.2)) else 0) by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring,
    ← mul_assoc, show (1 / ((m + 1 : ℝ) * (m : ℝ))) * 2 = 2 / ((m + 1 : ℝ) * (m : ℝ)) by ring,
    paduaQuad]; congr 1; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun idx _ ↦
      (⟨paduaGridA m idx, paduaGridA_lt m idx⟩, ⟨paduaGridB m idx, paduaGridB_lt m idx⟩))
    (fun idx _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, even_paduaGridA_add_paduaGridB m idx⟩)
    (fun _ _ _ _ heq ↦ (paduaGridEquiv m).injective (Subtype.ext heq))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hev⟩
      exact ⟨(paduaGridEquiv m).symm ⟨p, hev⟩, Finset.mem_univ _,
        congrArg Subtype.val ((paduaGridEquiv m).apply_symm_apply ⟨p, hev⟩)⟩)
    (fun idx _ ↦ by
      rw [show paduaNode m idx = vec2 (lobattoNode (m + 1) ⟨paduaGridA m idx, paduaGridA_lt m idx⟩)
          (lobattoNode m ⟨paduaGridB m idx, paduaGridB_lt m idx⟩) from vec2_ext
        (by rw [paduaNode_zero_eq_cos_grid]; dsimp [lobattoNode]; push_cast; rfl)
        (by rw [paduaNode_one_eq_cos_grid hm]; dsimp [lobattoNode])])

private lemma paduaProdQuad_sep {m : ℕ} (hm : 1 ≤ m) (g h : ℝ → ℝ) :
    paduaProdQuad m (fun x ↦ g (x 0) * h (x 1)) = lobattoQuad (m + 1) g * lobattoQuad m h := by
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simp only [paduaProdQuad, lobattoQuad, vec2_zero, vec2_one]
  rw [show (∑ a : Fin (m + 2), ∑ b : Fin (m + 1),
      lobattoWt (m + 1) a * lobattoWt m b * (g (lobattoNode (m + 1) a) * h (lobattoNode m b))) =
      (∑ a : Fin (m + 2), lobattoWt (m + 1) a * g (lobattoNode (m + 1) a)) *
        (∑ b : Fin (m + 1), lobattoWt m b * h (lobattoNode m b)) by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  push_cast; field_simp [hm1_pos.ne', hm_pos.ne']

/-- Tensor-product bivariate Chebyshev polynomial `T_i(x) * T_j(y)`. -/
noncomputable def cheb2D (i j : ℕ) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.Chebyshev.mvChebyshev ℝ ![i, j]
private lemma cheb2D_mem_restrictTotalDegree {m : ℕ} (idx : PaduaIndex m) :
    cheb2D idx.1.1 idx.1.2 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
  Polynomial.Chebyshev.mvChebyshev_mem_restrictTotalDegree (by simpa [Fin.sum_univ_two] using idx.2)
lemma evalVec2_cheb2D (i j : ℕ) (x : Vec2) :
    evalVec2 (cheb2D i j) x =
      (Polynomial.Chebyshev.T ℝ i).eval (x 0) * (Polynomial.Chebyshev.T ℝ j).eval (x 1) := by
  rw [evalVec2_def, cheb2D, Polynomial.Chebyshev.eval_mvChebyshev, Fin.prod_univ_two]; simp

private lemma paduaQuad_cheb2D_mul {m : ℕ} (hm : 1 ≤ m) (idx₁ idx₂ : PaduaIndex m) :
    paduaQuad m (fun x ↦ evalVec2 (cheb2D idx₁.1.1 idx₁.1.2) x *
        evalVec2 (cheb2D idx₂.1.1 idx₂.1.2) x) =
      if idx₁ = idx₂ then lobattoDiagWt (m + 1) idx₁.1.1 * lobattoDiagWt m idx₁.1.2 else 0 := by
  rw [paduaQuad_eq_paduaProdQuad hm,
    show paduaProdQuad m (fun x ↦ evalVec2 (cheb2D idx₁.1.1 idx₁.1.2) x *
        evalVec2 (cheb2D idx₂.1.1 idx₂.1.2) x *
          (1 + (Polynomial.Chebyshev.T ℝ (m + 1)).eval (x 0) *
            (Polynomial.Chebyshev.T ℝ m).eval (x 1))) =
      paduaProdQuad m (fun x ↦ ((Polynomial.Chebyshev.T ℝ idx₁.1.1).eval (x 0) *
          (Polynomial.Chebyshev.T ℝ idx₂.1.1).eval (x 0)) *
        ((Polynomial.Chebyshev.T ℝ idx₁.1.2).eval (x 1) *
          (Polynomial.Chebyshev.T ℝ idx₂.1.2).eval (x 1))) +
      paduaProdQuad m (fun x ↦ ((Polynomial.Chebyshev.T ℝ idx₁.1.1).eval (x 0) *
          (Polynomial.Chebyshev.T ℝ idx₂.1.1).eval (x 0) *
          (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval (x 0)) *
        ((Polynomial.Chebyshev.T ℝ idx₁.1.2).eval (x 1) *
          (Polynomial.Chebyshev.T ℝ idx₂.1.2).eval (x 1) *
          (Polynomial.Chebyshev.T ℝ m).eval (x 1))) by
      simp only [paduaProdQuad, evalVec2_cheb2D, Nat.cast_add, Nat.cast_one, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    paduaProdQuad_sep hm
      (fun u ↦ (Polynomial.Chebyshev.T ℝ idx₁.1.1).eval u *
        (Polynomial.Chebyshev.T ℝ idx₂.1.1).eval u)
      (fun v ↦ (Polynomial.Chebyshev.T ℝ idx₁.1.2).eval v *
        (Polynomial.Chebyshev.T ℝ idx₂.1.2).eval v),
    paduaProdQuad_sep hm
      (fun u ↦ (Polynomial.Chebyshev.T ℝ idx₁.1.1).eval u *
        (Polynomial.Chebyshev.T ℝ idx₂.1.1).eval u *
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval u)
      (fun v ↦ (Polynomial.Chebyshev.T ℝ idx₁.1.2).eval v *
        (Polynomial.Chebyshev.T ℝ idx₂.1.2).eval v *
        (Polynomial.Chebyshev.T ℝ m).eval v)]
  have hi1 : idx₁.1.1 ≤ m + 1 := by have := idx₁.2; omega
  have hi2 : idx₂.1.1 ≤ m + 1 := by have := idx₂.2; omega
  have hj1 : idx₁.1.2 ≤ m := by have := idx₁.2; omega
  have hj2 : idx₂.1.2 ≤ m := by have := idx₂.2; omega
  have hpert : lobattoQuad (m + 1) (fun u ↦
      (Polynomial.Chebyshev.T ℝ idx₁.1.1).eval u * (Polynomial.Chebyshev.T ℝ idx₂.1.1).eval u *
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval u) *
      lobattoQuad m (fun v ↦
        (Polynomial.Chebyshev.T ℝ idx₁.1.2).eval v * (Polynomial.Chebyshev.T ℝ idx₂.1.2).eval v *
          (Polynomial.Chebyshev.T ℝ m).eval v) = 0 := by
    by_cases hsum : idx₁.1.1 + idx₂.1.1 = m + 1
    · rw [lobattoQuad_T_triple_eq_zero hm hj1 hj2
        (Or.inl (by have := idx₁.2; have := idx₂.2; omega)), mul_zero]
    · rw [lobattoQuad_T_triple_eq_zero (by omega) hi1 hi2
        (Or.inr ⟨by have := idx₁.2; omega, by have := idx₂.2; omega, hsum⟩), zero_mul]
  rw [hpert, add_zero, lobattoQuad_T_mul_T_eq (by omega) hi1 hi2, lobattoQuad_T_mul_T_eq hm hj1 hj2]
  by_cases h : idx₁ = idx₂
  · subst h; simp
  · have : idx₁.1.1 ≠ idx₂.1.1 ∨ idx₁.1.2 ≠ idx₂.1.2 := by
      by_contra hc; push Not at hc; exact h (Subtype.ext (Prod.ext hc.1 hc.2))
    rcases this with h1 | h2 <;> simp [*]

private lemma paduaPoly_eq_sum_cheb2D {m : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    p = ∑ idx : PaduaIndex m,
      MvPolynomial.C (Polynomial.Chebyshev.mvChebyshevReprCoeff m p hp ![idx.1.1, idx.1.2]) *
        cheb2D idx.1.1 idx.1.2 := by
  refine (Polynomial.Chebyshev.mvPoly_fin_eq_sum_mvChebyshev hp).trans ?_
  refine Finset.sum_bij (fun α hα ↦ ⟨(α 0, α 1), by
      simpa [Fin.sum_univ_two] using Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff.mp hα⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ by
      ext k; fin_cases k <;> [exact congrArg (fun x : PaduaIndex m ↦ x.1.1) heq;
        exact congrArg (fun x : PaduaIndex m ↦ x.1.2) heq])
    (fun idx _ ↦ ⟨![idx.1.1, idx.1.2], Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff.mpr
      (by simpa [Fin.sum_univ_two] using idx.2), Subtype.ext (Prod.ext rfl rfl)⟩)
    (fun α _ ↦ by
      have hα : α = ![α 0, α 1] := by ext k; fin_cases k <;> rfl
      conv_lhs => rw [hα]
      rfl)

/-- Explicit closed-form Lagrange basis polynomial `L_ν ∈ ℙ_m(ℝ²)` at `paduaNode m ν` given by
the reproducing kernel for `paduaQuad m`. -/
noncomputable def paduaLagrangePoly (m : ℕ) (ν : PaduaIndex m) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((2 / ((m + 1 : ℝ) * (m : ℝ))) *
      lobattoWt (m + 1) ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ *
      lobattoWt m ⟨paduaGridB m ν, paduaGridB_lt m ν⟩) *
    ∑ idx : PaduaIndex m,
      MvPolynomial.C ((lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
        evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m ν)) * cheb2D idx.1.1 idx.1.2

theorem paduaLagrangePoly_mem_restrictTotalDegree (m : ℕ) (ν : PaduaIndex m) :
    paduaLagrangePoly m ν ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
  rw [paduaLagrangePoly, ← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun idx _ ↦ ?_)
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (cheb2D_mem_restrictTotalDegree idx)

theorem evalVec2_paduaLagrangePoly (m : ℕ) (ν : PaduaIndex m) (x : Vec2) :
    evalVec2 (paduaLagrangePoly m ν) x =
      ((2 / ((m + 1 : ℝ) * (m : ℝ))) *
        lobattoWt (m + 1) ⟨paduaGridA m ν, paduaGridA_lt m ν⟩ *
        lobattoWt m ⟨paduaGridB m ν, paduaGridB_lt m ν⟩) *
      ∑ idx : PaduaIndex m,
        (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ *
          evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m ν) *
          evalVec2 (cheb2D idx.1.1 idx.1.2) x := by
  rw [paduaLagrangePoly, evalVec2_mul, evalVec2_C, evalVec2_def, map_sum]
  congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← evalVec2_def]

private lemma paduaLagrangePoly_repro {m : ℕ} (hm : 1 ≤ m) {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    ∑ μ : PaduaIndex m, evalVec2 p (paduaNode m μ) • paduaLagrangePoly m μ = p := by
  set c : PaduaIndex m → ℝ := fun idx ↦
    Polynomial.Chebyshev.mvChebyshevReprCoeff m p hp ![idx.1.1, idx.1.2]
  have hp_exp : p = ∑ idx : PaduaIndex m, MvPolynomial.C (c idx) * cheb2D idx.1.1 idx.1.2 :=
    paduaPoly_eq_sum_cheb2D hp
  have hcoeff_eq : ∀ idx : PaduaIndex m,
      ∑ μ : PaduaIndex m, ((2 / ((m + 1 : ℝ) * (m : ℝ))) *
          lobattoWt (m + 1) ⟨paduaGridA m μ, paduaGridA_lt m μ⟩ *
          lobattoWt m ⟨paduaGridB m μ, paduaGridB_lt m μ⟩) *
          evalVec2 p (paduaNode m μ) * evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m μ) *
          (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹ = c idx := fun idx ↦ by
    have hp_eval : ∀ x : Vec2, evalVec2 p x =
        ∑ idx' : PaduaIndex m, c idx' * evalVec2 (cheb2D idx'.1.1 idx'.1.2) x := fun x ↦ by
      conv_lhs => rw [hp_exp]
      simp [evalVec2_def]
    have hquad_p : paduaQuad m (fun x ↦ evalVec2 p x * evalVec2 (cheb2D idx.1.1 idx.1.2) x) =
        c idx * (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2) := by
      rw [show paduaQuad m (fun x ↦ evalVec2 p x * evalVec2 (cheb2D idx.1.1 idx.1.2) x) =
          ∑ idx' : PaduaIndex m, c idx' * paduaQuad m (fun x ↦
            evalVec2 (cheb2D idx'.1.1 idx'.1.2) x * evalVec2 (cheb2D idx.1.1 idx.1.2) x) by
        simp_rw [hp_eval, paduaQuad]
        simp_rw [show ∀ μ : PaduaIndex m, lobattoWt (m + 1) ⟨paduaGridA m μ, paduaGridA_lt m μ⟩ *
            lobattoWt m ⟨paduaGridB m μ, paduaGridB_lt m μ⟩ *
            ((∑ idx' : PaduaIndex m, c idx' *
              evalVec2 (cheb2D idx'.1.1 idx'.1.2) (paduaNode m μ)) *
              evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m μ)) =
          ∑ idx' : PaduaIndex m, c idx' *
            (lobattoWt (m + 1) ⟨paduaGridA m μ, paduaGridA_lt m μ⟩ *
              lobattoWt m ⟨paduaGridB m μ, paduaGridB_lt m μ⟩ *
              (evalVec2 (cheb2D idx'.1.1 idx'.1.2) (paduaNode m μ) *
                evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m μ))) from fun μ ↦ by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 / ((m + 1 : ℝ) * (m : ℝ))) (c idx'),
          mul_assoc]]
      simp_rw [paduaQuad_cheb2D_mul hm]; simp
    have hwt_ne := (mul_pos (lobattoDiagWt_pos (m + 1) idx.1.1) (lobattoDiagWt_pos m idx.1.2)).ne'
    rw [← Finset.sum_mul, show (∑ μ : PaduaIndex m, (2 / ((m + 1 : ℝ) * (m : ℝ))) *
          lobattoWt (m + 1) ⟨paduaGridA m μ, paduaGridA_lt m μ⟩ *
          lobattoWt m ⟨paduaGridB m μ, paduaGridB_lt m μ⟩ *
          evalVec2 p (paduaNode m μ) * evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m μ)) =
        paduaQuad m (fun x ↦ evalVec2 p x * evalVec2 (cheb2D idx.1.1 idx.1.2) x) by
      simp only [paduaQuad, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hquad_p, mul_inv_cancel_right₀ hwt_ne]
  calc ∑ μ : PaduaIndex m, evalVec2 p (paduaNode m μ) • paduaLagrangePoly m μ
      = ∑ μ : PaduaIndex m, ∑ idx : PaduaIndex m, MvPolynomial.C ((2 / ((m + 1 : ℝ) * (m : ℝ))) *
            lobattoWt (m + 1) ⟨paduaGridA m μ, paduaGridA_lt m μ⟩ *
            lobattoWt m ⟨paduaGridB m μ, paduaGridB_lt m μ⟩ *
            evalVec2 p (paduaNode m μ) * evalVec2 (cheb2D idx.1.1 idx.1.2) (paduaNode m μ) *
            (lobattoDiagWt (m + 1) idx.1.1 * lobattoDiagWt m idx.1.2)⁻¹) *
          cheb2D idx.1.1 idx.1.2 := Finset.sum_congr rfl fun μ _ ↦ by
        rw [paduaLagrangePoly, MvPolynomial.smul_eq_C_mul, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← mul_assoc, ← map_mul, ← map_mul]; congr 2; ring
    _ = ∑ idx : PaduaIndex m, MvPolynomial.C (c idx) * cheb2D idx.1.1 idx.1.2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun idx _ ↦ by
          rw [← hcoeff_eq idx, map_sum, Finset.sum_mul]
    _ = p := hp_exp.symm

/-- **Unisolvence of the Padua points**: point evaluations at `paduaNode m` (`m ≥ 1`) form a
unisolvent degree-of-freedom family on `MvPolynomial.restrictTotalDegree (Fin 2) ℝ m`. -/
theorem isUnisolvent_paduaNode {m : ℕ} (hm : 1 ≤ m) :
    (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
      (fun idx : PaduaIndex m ↦ MvPolynomial.leval (fun k ↦ paduaNode m idx k)) := by
  have hdim : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) =
      Fintype.card (PaduaIndex m) := by
    rw [finrank_restrictTotalDegree_eq_paduaDim, card_paduaIndex]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  intro p hp hzero; simpa [evalVec2_eq_leval, hzero] using (paduaLagrangePoly_repro hm hp).symm

@[simp] theorem coe_nodalBasis_paduaNode {m : ℕ} (hm : 1 ≤ m) (ν : PaduaIndex m) :
    ((isUnisolvent_paduaNode hm).nodalBasis ν : MvPolynomial (Fin 2) ℝ) =
      paduaLagrangePoly m ν := by
  have hsum := paduaLagrangePoly_repro hm ((isUnisolvent_paduaNode hm).nodalBasis ν).2
  classical
  simp_rw [show ∀ μ : PaduaIndex m, evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis ν :
      MvPolynomial (Fin 2) ℝ) (paduaNode m μ) = if ν = μ then 1 else 0 from fun μ ↦ by
    by_cases hμ : ν = μ
    · subst hμ; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, evalVec2_eq_leval]
      exact (isUnisolvent_paduaNode hm).apply_nodalBasis_self ν
    · rw [ite_eq_right_iff.mpr fun h ↦ (hμ h).elim, evalVec2_eq_leval]
      exact (isUnisolvent_paduaNode hm).apply_nodalBasis_of_ne hμ] at hsum
  simpa using hsum.symm

/-- The bivariate nodal Padua interpolation operator `C(Ω, ℝ) →ₗ[ℝ] ℙ_m(ℝ²)`. -/
@[expose] noncomputable def paduaNodalInterp {m : ℕ} (hm : 1 ≤ m) :
    C(paduaSquare, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ m where
  toFun f := ∑ idx : PaduaIndex m,
    f ⟨paduaNode m idx, paduaNode_mem_paduaSquare idx⟩ •
      (isUnisolvent_paduaNode hm).nodalBasis idx
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

theorem paduaNodalInterp_def {m : ℕ} (hm : 1 ≤ m) (f : C(paduaSquare, ℝ)) :
    paduaNodalInterp hm f = ∑ idx : PaduaIndex m,
      f ⟨paduaNode m idx, paduaNode_mem_paduaSquare idx⟩ •
        (isUnisolvent_paduaNode hm).nodalBasis idx := rfl

@[simp] theorem evalVec2_paduaNodalInterp_paduaNode {m : ℕ} (hm : 1 ≤ m) (f : C(paduaSquare, ℝ))
    (ν : PaduaIndex m) :
    evalVec2 ((paduaNodalInterp hm f : MvPolynomial (Fin 2) ℝ)) (paduaNode m ν) =
      f ⟨paduaNode m ν, paduaNode_mem_paduaSquare ν⟩ := by
  classical
  rw [paduaNodalInterp_def, Submodule.coe_sum, evalVec2_eq_leval, map_sum]
  simp_rw [Submodule.coe_smul]
  calc ∑ idx : PaduaIndex m, MvPolynomial.leval (fun k ↦ paduaNode m ν k)
        (f ⟨paduaNode m idx, paduaNode_mem_paduaSquare idx⟩ •
          ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ))
      = ∑ idx : PaduaIndex m, f ⟨paduaNode m idx, paduaNode_mem_paduaSquare idx⟩ *
          if idx = ν then 1 else 0 := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul, smul_eq_mul]; congr 1
        by_cases h : idx = ν
        · subst h; rw [ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim]
          exact (isUnisolvent_paduaNode hm).apply_nodalBasis_self idx
        · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
          exact (isUnisolvent_paduaNode hm).apply_nodalBasis_of_ne h
    _ = f ⟨paduaNode m ν, paduaNode_mem_paduaSquare ν⟩ := by simp

@[simp] theorem paduaNodalInterp_polyToContinuousMap {m : ℕ} (hm : 1 ≤ m)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    paduaNodalInterp hm (polyToContinuousMap paduaSquare p) = p := by
  apply Subtype.ext; refine (isUnisolvent_paduaNode hm).eq_of_forall_apply_eq
    (paduaNodalInterp hm (polyToContinuousMap paduaSquare p)).2 p.2 fun ν ↦ ?_
  rw [← evalVec2_eq_leval, evalVec2_paduaNodalInterp_paduaNode, polyToContinuousMap_apply,
    evalVec2_eq_leval]

/-- Nodal Lebesgue function of the Padua points at `x : Vec2`: `∑ idx, |L_idx(x)|`. -/
@[expose] noncomputable def paduaNodalLebesgueFunction (m : ℕ) (hm : 1 ≤ m) (x : Vec2) : ℝ :=
  ∑ idx : PaduaIndex m,
    |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x|
theorem paduaNodalLebesgueFunction_def (m : ℕ) (hm : 1 ≤ m) (x : Vec2) :
    paduaNodalLebesgueFunction m hm x = ∑ idx : PaduaIndex m,
      |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x| := rfl
theorem continuous_paduaNodalLebesgueFunction (m : ℕ) (hm : 1 ≤ m) :
    Continuous (paduaNodalLebesgueFunction m hm) := by
  change Continuous fun x : Vec2 ↦ ∑ idx : PaduaIndex m,
    |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x|
  induction (Finset.univ : Finset (PaduaIndex m)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_evalVec2
        ((isUnisolvent_paduaNode hm).nodalBasis a : MvPolynomial (Fin 2) ℝ)).abs).add ih

/-- Nodal Lebesgue constant of the Padua points on `Ω = [-1, 1]²`. -/
@[expose] noncomputable def paduaNodalLebesgueConst (m : ℕ) (hm : 1 ≤ m) : ℝ :=
  sSup (Set.image (fun x ↦ ∑ idx : PaduaIndex m,
    |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x|)
    paduaSquare)
theorem paduaNodalLebesgueConst_def (m : ℕ) (hm : 1 ≤ m) :
    paduaNodalLebesgueConst m hm =
      sSup (Set.image (paduaNodalLebesgueFunction m hm) paduaSquare) := rfl
theorem paduaNodalLebesgueFunction_le_const {m : ℕ} (hm : 1 ≤ m) {x : Vec2}
    (hx : x ∈ paduaSquare) : paduaNodalLebesgueFunction m hm x ≤ paduaNodalLebesgueConst m hm := by
  rw [paduaNodalLebesgueConst_def]
  exact le_csSup (isCompact_paduaSquare.image
    (continuous_paduaNodalLebesgueFunction m hm)).bddAbove ⟨x, hx, rfl⟩

theorem one_le_paduaNodalLebesgueConst {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ paduaNodalLebesgueConst m hm := by
  obtain ⟨idx₀⟩ := (inferInstance : Inhabited (PaduaIndex m))
  have hval : paduaNodalLebesgueFunction m hm (paduaNode m idx₀) = 1 := by
    classical
    dsimp [paduaNodalLebesgueFunction]
    have hterm : ∀ idx : PaduaIndex m, |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx :
        MvPolynomial (Fin 2) ℝ) (paduaNode m idx₀)| = if idx = idx₀ then 1 else 0 := fun idx ↦ by
      by_cases h : idx = idx₀
      · subst h; rw [ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim, evalVec2_eq_leval,
          (isUnisolvent_paduaNode hm).apply_nodalBasis_self, abs_one]
      · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim, evalVec2_eq_leval,
          (isUnisolvent_paduaNode hm).apply_nodalBasis_of_ne h, abs_zero]
    simp_rw [hterm]; simp
  rw [← hval]; exact paduaNodalLebesgueFunction_le_const hm (paduaNode_mem_paduaSquare idx₀)

theorem supNormOn_paduaSquare_le_mul_paduaNodalLebesgueConst {m : ℕ} (hm : 1 ≤ m)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    {M : ℝ} (hM : ∀ idx : PaduaIndex m, |evalVec2 p (paduaNode m idx)| ≤ M) :
    supNormOn paduaSquare (evalVec2 p) ≤ paduaNodalLebesgueConst m hm * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM default)
  refine supNormOn_le paduaSquare_nonempty fun x hx ↦ ?_
  have hrec : p = (paduaNodalInterp hm (polyToContinuousMap paduaSquare ⟨p, hp⟩)).1 := by
    rw [paduaNodalInterp_polyToContinuousMap]
  rw [show evalVec2 p x = ∑ idx : PaduaIndex m, evalVec2 p (paduaNode m idx) *
      evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x by
    conv_lhs => rw [hrec, paduaNodalInterp_def, Submodule.coe_sum]
    simp [evalVec2_def]]
  calc |∑ idx : PaduaIndex m, evalVec2 p (paduaNode m idx) *
          evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x|
      ≤ ∑ idx : PaduaIndex m, M * |evalVec2 ((isUnisolvent_paduaNode hm).nodalBasis idx :
          MvPolynomial (Fin 2) ℝ) x| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun idx _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM idx) (abs_nonneg _))
    _ ≤ paduaNodalLebesgueConst m hm * M := by
        rw [← Finset.mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (paduaNodalLebesgueFunction_le_const hm hx) hM_nn

theorem norm_polyToContinuousMap_paduaNodalInterp_le {m : ℕ} (hm : 1 ≤ m)
    (f : C(paduaSquare, ℝ)) :
    ‖polyToContinuousMap paduaSquare (paduaNodalInterp hm f)‖ ≤
      paduaNodalLebesgueConst m hm * ‖f‖ := by
  rw [norm_polyToContinuousMap_eq_supNormOn paduaSquare_nonempty]
  refine supNormOn_paduaSquare_le_mul_paduaNodalLebesgueConst hm (paduaNodalInterp hm f).2
    fun idx ↦ ?_
  rw [evalVec2_paduaNodalInterp_paduaNode, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm f ⟨paduaNode m idx, paduaNode_mem_paduaSquare idx⟩

private lemma eval_nodalBasis_one {idx : PaduaIndex 1} (x : Vec2) :
    evalVec2 ((isUnisolvent_paduaNode le_rfl).nodalBasis idx : MvPolynomial (Fin 2) ℝ) x =
      if idx.1 = (0, 0) then (1 + 2 * x 0 + x 1) / 4
      else if idx.1 = (0, 1) then (1 - x 1) / 2 else (1 - 2 * x 0 + x 1) / 4 := by
  let i00 : PaduaIndex 1 := ⟨(0, 0), by omega⟩; let i01 : PaduaIndex 1 := ⟨(0, 1), by omega⟩
  let i10 : PaduaIndex 1 := ⟨(1, 0), by omega⟩
  have huniv : (Finset.univ : Finset (PaduaIndex 1)) = {i00, i01, i10} := by
    ext ⟨⟨i, j⟩, hij⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff, Subtype.ext_iff, Prod.ext_iff, i00, i01, i10]; omega
  rw [coe_nodalBasis_paduaNode le_rfl idx, paduaLagrangePoly, evalVec2_mul, evalVec2_C,
    evalVec2_def, map_sum]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, ← evalVec2_def]
  rw [show (∑ idx' : PaduaIndex 1, (lobattoDiagWt (1 + 1) idx'.1.1 * lobattoDiagWt 1 idx'.1.2)⁻¹ *
      evalVec2 (cheb2D idx'.1.1 idx'.1.2) (paduaNode 1 idx) *
      evalVec2 (cheb2D idx'.1.1 idx'.1.2) x) =
      ∑ idx' ∈ ({i00, i01, i10} : Finset (PaduaIndex 1)),
        (lobattoDiagWt (1 + 1) idx'.1.1 * lobattoDiagWt 1 idx'.1.2)⁻¹ *
          evalVec2 (cheb2D idx'.1.1 idx'.1.2) (paduaNode 1 idx) *
          evalVec2 (cheb2D idx'.1.1 idx'.1.2) x by rw [← huniv],
    Finset.sum_insert (by simp [i00, i01, i10]), Finset.sum_insert (by simp [i01, i10]),
    Finset.sum_singleton]
  rcases idx with ⟨⟨i, j⟩, hij⟩
  rcases show (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp [paduaGridA, paduaGridB, lobattoWt, lobattoDiagWt, evalVec2_cheb2D,
      i00, i01, i10, Fin.ext_iff]; norm_num; ring

/-- Exact nodal Lebesgue constant at `m = 1`: `paduaNodalLebesgueConst 1 le_rfl = 2`. -/
theorem paduaNodalLebesgueConst_one : paduaNodalLebesgueConst 1 le_rfl = 2 := by
  let i00 : PaduaIndex 1 := ⟨(0, 0), by omega⟩; let i01 : PaduaIndex 1 := ⟨(0, 1), by omega⟩
  let i10 : PaduaIndex 1 := ⟨(1, 0), by omega⟩
  have huniv : (Finset.univ : Finset (PaduaIndex 1)) = {i00, i01, i10} := by
    ext ⟨⟨i, j⟩, hij⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff, Subtype.ext_iff, Prod.ext_iff, i00, i01, i10]; omega
  have hfun : ∀ x : Vec2, paduaNodalLebesgueFunction 1 le_rfl x =
      |(1 + 2 * x 0 + x 1) / 4| + |(1 - x 1) / 2| + |(1 - 2 * x 0 + x 1) / 4| := fun x ↦ by
    dsimp [paduaNodalLebesgueFunction]
    rw [huniv, Finset.sum_insert (by simp [i00, i01, i10]),
      Finset.sum_insert (by simp [i01, i10]), Finset.sum_singleton,
      eval_nodalBasis_one, eval_nodalBasis_one, eval_nodalBasis_one]
    simp [i00, i01, i10]; ring
  refine le_antisymm ?_ ?_
  · rw [paduaNodalLebesgueConst_def]; refine csSup_le (paduaSquare_nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [mem_paduaSquare_iff] at hx
    rw [hfun, show |(1 - x 1) / 2| = (1 - x 1) / 2 from abs_of_nonneg (by linarith [hx.2.2])]
    rcases le_total 0 (1 + 2 * x 0 + x 1) with ha | ha <;>
      rcases le_total 0 (1 - 2 * x 0 + x 1) with hb | hb
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith [hx.1.1, hx.1.2]
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith [hx.1.2, hx.2.1]
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith [hx.1.1, hx.2.1]
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith [hx.2.1, hx.2.2]
  · have hx0 : vec2 1 (-1) ∈ paduaSquare := by simp [mem_paduaSquare_iff]
    rw [← show paduaNodalLebesgueFunction 1 le_rfl (vec2 1 (-1)) = 2 by rw [hfun]; norm_num]
    exact paduaNodalLebesgueFunction_le_const le_rfl hx0
end Papers.arxiv_2506_03025
end
