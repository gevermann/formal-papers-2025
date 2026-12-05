module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.PolynomialSpaces
public import Papers.arxiv_2506_20188.Verification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Degree-1 Raviart–Thomas Vector Elements on the Reference Triangle

This module formalizes the degree-1 Raviart–Thomas (`RT_1`) finite element space on `triangleCell`
and proves under standard Lean axioms that the point-evaluation realization `rt1PointElement` and
the Lebesgue integral-moment realization `rt1IntegralElement` are variants (`IsVariant`), via the
characterization `isVariantDual_of_closureDofSpan_eq`.

## Main declarations

* `Papers.arxiv_2506_20188.vec2`, `Papers.arxiv_2506_20188.rt1Gen`,
  `Papers.arxiv_2506_20188.rt1TriangleSpace`,
  `Papers.arxiv_2506_20188.linearIndependent_rt1Gen`,
  `Papers.arxiv_2506_20188.finrank_rt1TriangleSpace`, `Papers.arxiv_2506_20188.rt1GenBasis`,
  `Papers.arxiv_2506_20188.finite_rt1TriangleSpace`.
* `Papers.arxiv_2506_20188.mkDotDof`, `Papers.arxiv_2506_20188.rt1EntityOf`,
  `Papers.arxiv_2506_20188.rt1PointDofFun`, `Papers.arxiv_2506_20188.rt1PointDual`,
  `Papers.arxiv_2506_20188.rt1PointElement`.
* `Papers.arxiv_2506_20188.edgeMomentDof`, `Papers.arxiv_2506_20188.mkTriangleIntegralDof`,
  `Papers.arxiv_2506_20188.rt1IntegralDof`, `Papers.arxiv_2506_20188.rt1IntegralDual`,
  `Papers.arxiv_2506_20188.rt1IntegralElement`,
  `Papers.arxiv_2506_20188.isVariant_rt1_point_integral`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * ,  (lines 683–703): `vec2`, `rt1Gen`,
    `rt1TriangleSpace`, `rt1PointElement`, `rt1IntegralElement`, `isVariant_rt1_point_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement MeasureTheory
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Degree-1 Raviart–Thomas Space and Point-Evaluation Realization -/

section RaviartThomas1

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two real coordinates. -/
@[expose] def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl
@[simp, grind =] theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp, grind =] theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl

/-- Euclidean inner product formula for `vec2`. -/
@[simp, grind =] theorem inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- The eight spanning generators `(1,0), (x,0), (y,0), (0,1), (0,x), (0,y), (x²,xy), (xy,y²)` of
the degree-1 Raviart–Thomas space on the reference triangle. -/
@[expose] def rt1Gen : Fin 8 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ vec2 1 0 | 1 => fun x ↦ vec2 (x 0) 0 | 2 => fun x ↦ vec2 (x 1) 0
  | 3 => fun _ ↦ vec2 0 1 | 4 => fun x ↦ vec2 0 (x 0) | 5 => fun x ↦ vec2 0 (x 1)
  | 6 => fun x ↦ vec2 (x 0 ^ 2) (x 0 * x 1) | 7 => fun x ↦ vec2 (x 0 * x 1) (x 1 ^ 2)

theorem rt1Gen_0 (x : Fin 2 → ℝ) : rt1Gen 0 x = vec2 1 0 := rfl
theorem rt1Gen_1 (x : Fin 2 → ℝ) : rt1Gen 1 x = vec2 (x 0) 0 := rfl
theorem rt1Gen_2 (x : Fin 2 → ℝ) : rt1Gen 2 x = vec2 (x 1) 0 := rfl
theorem rt1Gen_3 (x : Fin 2 → ℝ) : rt1Gen 3 x = vec2 0 1 := rfl
theorem rt1Gen_4 (x : Fin 2 → ℝ) : rt1Gen 4 x = vec2 0 (x 0) := rfl
theorem rt1Gen_5 (x : Fin 2 → ℝ) : rt1Gen 5 x = vec2 0 (x 1) := rfl
theorem rt1Gen_6 (x : Fin 2 → ℝ) : rt1Gen 6 x = vec2 (x 0 ^ 2) (x 0 * x 1) := rfl
theorem rt1Gen_7 (x : Fin 2 → ℝ) : rt1Gen 7 x = vec2 (x 0 * x 1) (x 1 ^ 2) := rfl

/-- The degree-1 Raviart–Thomas vector polynomial space on the reference triangle. -/
@[expose] def rt1TriangleSpace : Submodule ℝ ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ (Set.range rt1Gen)

theorem rt1TriangleSpace_def : rt1TriangleSpace = Submodule.span ℝ (Set.range rt1Gen) := rfl

private lemma fin8_eq_zero {c : Fin 8 → ℝ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0)
    (h3 : c 3 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0) (h6 : c 6 = 0) (h7 : c 7 = 0) :
    ∀ i : Fin 8, c i = 0 := fun i ↦ by fin_cases i <;> assumption

/-- The eight generators `rt1Gen` are linearly independent over `ℝ`. -/
theorem linearIndependent_rt1Gen : LinearIndependent ℝ rt1Gen := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have e0 : ∀ a b : ℝ, c 0 + c 1 * a + c 2 * b + c 6 * a ^ 2 + c 7 * (a * b) = 0 := fun a b ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hc ![a, b])
    simp [Fin.sum_univ_eight, rt1Gen, vec2] at h; linarith
  have e1 : ∀ a b : ℝ, c 3 + c 4 * a + c 5 * b + c 6 * (a * b) + c 7 * b ^ 2 = 0 := fun a b ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun hc ![a, b])
    simp [Fin.sum_univ_eight, rt1Gen, vec2] at h; linarith
  have h00 := e0 0 0; have h10 := e0 1 0; have h20 := e0 2 0
  have h01 := e0 0 1; have h11 := e0 1 1; have g00 := e1 0 0
  have g10 := e1 1 0; have g01 := e1 0 1; have g02 := e1 0 2
  norm_num at h00 h10 h20 h01 h11 g00 g10 g01 g02
  exact fin8_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- The degree-1 Raviart–Thomas space `rt1TriangleSpace` has vector-space dimension `8`. -/
theorem finrank_rt1TriangleSpace : Module.finrank ℝ rt1TriangleSpace = 8 := by
  rw [rt1TriangleSpace_def, finrank_span_eq_card linearIndependent_rt1Gen, Fintype.card_fin]

/-- Canonical basis of `rt1TriangleSpace` indexed by `Fin 8`. -/
noncomputable def rt1GenBasis : Module.Basis (Fin 8) ℝ rt1TriangleSpace :=
  Module.Basis.span linearIndependent_rt1Gen

/-- `rt1TriangleSpace` is finite-dimensional over `ℝ`. -/
theorem finite_rt1TriangleSpace : Module.Finite ℝ rt1TriangleSpace :=
  Module.Finite.of_basis rt1GenBasis

/-- Basis expansion of any element of `rt1TriangleSpace` in terms of `rt1Gen`. -/
theorem rt1_eq_sum_rt1Gen (p : rt1TriangleSpace) :
    p.1 = ∑ i : Fin 8, rt1GenBasis.repr p i • rt1Gen i := by
  rw [congrArg Subtype.val (rt1GenBasis.sum_repr p).symm, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [SetLike.val_smul]; exact congrArg (_ • ·) (Module.Basis.coe_span_apply _ i)

/-- Every function in `rt1TriangleSpace` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_of_mem_rt1TriangleSpace
    {f : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)} (hf : f ∈ rt1TriangleSpace) : Continuous f := by
  refine Submodule.span_induction ?_ continuous_const
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) (fun _ _ _ h₁ ↦ continuous_const.smul h₁) hf
  rintro _ ⟨i, rfl⟩; fin_cases i <;>
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ by fin_cases j <;> dsimp <;> fun_prop)

/-- Sub-entity association for the eight degrees of freedom of degree-1 Raviart–Thomas on
`triangleCell`. -/
@[expose] def rt1EntityOf : Fin 8 → TriangleEntity
  | 0 | 1 => .e0 | 2 | 3 => .e1 | 4 | 5 => .e2 | 6 | 7 => .f0

/-- Pointwise inner-product evaluation functional `p ↦ w₀ * (p x)₀ + w₁ * (p x)₁`. -/
@[expose] def mkDotDof (x : Fin 2 → ℝ) (w₀ w₁ : ℝ) :
    ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ where
  toFun p := w₀ * p x 0 + w₁ * p x 1
  map_add' _ _ := by simp only [Pi.add_apply, WithLp.ofLp_add]; ring
  map_smul' _ _ := by
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem mkDotDof_apply (x : Fin 2 → ℝ) (w₀ w₁ : ℝ)
    (p : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :
    mkDotDof x w₀ w₁ p = w₀ * p x 0 + w₁ * p x 1 := rfl

/-- Point-evaluation degrees of freedom for degree-1 Raviart–Thomas on `triangleCell`. -/
@[expose] noncomputable def rt1PointDofFun :
    Fin 8 → ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ
  | 0 => mkDotDof ![2 / 3, 1 / 3] 1 1 | 1 => mkDotDof ![1 / 3, 2 / 3] 1 1
  | 2 => mkDotDof ![0, 1 / 3] (-1) 0  | 3 => mkDotDof ![0, 2 / 3] (-1) 0
  | 4 => mkDotDof ![1 / 3, 0] 0 (-1)  | 5 => mkDotDof ![2 / 3, 0] 0 (-1)
  | 6 => mkDotDof ![1 / 3, 1 / 3] 1 0 | 7 => mkDotDof ![1 / 3, 1 / 3] 0 1

theorem rt1PointDofFun_0 : rt1PointDofFun 0 = mkDotDof ![2 / 3, 1 / 3] 1 1 := rfl
theorem rt1PointDofFun_1 : rt1PointDofFun 1 = mkDotDof ![1 / 3, 2 / 3] 1 1 := rfl
theorem rt1PointDofFun_2 : rt1PointDofFun 2 = mkDotDof ![0, 1 / 3] (-1) 0 := rfl
theorem rt1PointDofFun_3 : rt1PointDofFun 3 = mkDotDof ![0, 2 / 3] (-1) 0 := rfl
theorem rt1PointDofFun_4 : rt1PointDofFun 4 = mkDotDof ![1 / 3, 0] 0 (-1) := rfl
theorem rt1PointDofFun_5 : rt1PointDofFun 5 = mkDotDof ![2 / 3, 0] 0 (-1) := rfl
theorem rt1PointDofFun_6 : rt1PointDofFun 6 = mkDotDof ![1 / 3, 1 / 3] 1 0 := rfl
theorem rt1PointDofFun_7 : rt1PointDofFun 7 = mkDotDof ![1 / 3, 1 / 3] 0 1 := rfl

/-- Helper establishing evaluation bijectivity on `rt1TriangleSpace` from injectivity on the
eight generators `rt1Gen`. -/
lemma evalBijective_of_rt1_inj (L : Fin 8 → Module.Dual ℝ rt1TriangleSpace)
    (hinj : ∀ c : Fin 8 → ℝ,
      (∀ j : Fin 8, L j ⟨∑ i : Fin 8, c i • rt1Gen i, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ = 0) → ∀ i : Fin 8, c i = 0) :
    Function.Bijective (fun (p : rt1TriangleSpace) (i : Fin 8) ↦ L i p) := by
  let T : rt1TriangleSpace →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun p i ↦ L i p, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp
    have hp_eq : p = ⟨∑ i : Fin 8, rt1GenBasis.repr p i • rt1Gen i, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :=
      Subtype.ext (rt1_eq_sum_rt1Gen p)
    have hcz := hinj (rt1GenBasis.repr p) fun j ↦ by
      rw [← hp_eq]; exact congrFun (LinearMap.mem_ker.mp hp) j
    exact Subtype.ext ((rt1_eq_sum_rt1Gen p).trans <|
      Finset.sum_eq_zero fun i _ ↦ by rw [hcz i, zero_smul])
  have _ : Module.Finite ℝ rt1TriangleSpace := finite_rt1TriangleSpace
  have hdim : Module.finrank ℝ rt1TriangleSpace = Module.finrank ℝ (Fin 8 → ℝ) := by
    rw [finrank_rt1TriangleSpace, Module.finrank_fin_fun]
  exact ⟨hTinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj⟩

/-- Dual basis of `rt1PointElement` on `triangleCell` and `rt1TriangleSpace`. -/
@[expose] noncomputable def rt1PointDual : CiarletDualBasis triangleCell rt1TriangleSpace where
  dim := 8
  dofs i := (rt1PointDofFun i).comp rt1TriangleSpace.subtype
  evalBijective := evalBijective_of_rt1_inj _ fun c hzero ↦ by
    have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
    have h4 := hzero 4; have h5 := hzero 5; have h6 := hzero 6; have h7 := hzero 7
    simp [rt1PointDofFun, mkDotDof, Fin.sum_univ_eight, rt1Gen, vec2] at h0 h1 h2 h3 h4 h5 h6 h7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    exact fin8_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  entityOf := rt1EntityOf
  dof_local i p q heq := by
    have hpq : ∀ x ∈ triangleCell.entitySet (rt1EntityOf i), p.1 x = q.1 x := fun _ hx ↦ heq hx
    fin_cases i <;> dsimp only [rt1PointDofFun, mkDotDof, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
    · rw [hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_e2.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_e2.mpr (by norm_num))]
    · rw [hpq _ (mem_triangleEntitySet_f0.mpr (mem_refTriangle_iff.mpr (by norm_num)))]
    · rw [hpq _ (mem_triangleEntitySet_f0.mpr (mem_refTriangle_iff.mpr (by norm_num)))]

theorem rt1PointDual_dim : rt1PointDual.dim = 8 := rfl

theorem rt1PointDual_dofs_apply (i : Fin rt1PointDual.dim) (p : rt1TriangleSpace) :
    rt1PointDual.dofs i p = rt1PointDofFun (Fin.cast rt1PointDual_dim i) p.1 := rfl

/-- Point-evaluation degree-1 Raviart–Thomas Ciarlet finite element on `triangleCell`. -/
@[expose] noncomputable def rt1PointElement : CiarletElement 2 (EuclideanSpace ℝ (Fin 2)) :=
  { cell := triangleCell, space := rt1TriangleSpace, dual := rt1PointDual }

@[simp] theorem rt1PointElement_dual : rt1PointElement.dual = rt1PointDual := rfl

/-! ### 2. Lebesgue Integral-Moment `RT_1` Element and Variant Equivalence -/

private lemma isClosed_refTriangle : IsClosed refTriangle := by
  have heq : refTriangle = {x : Fin 2 → ℝ | 0 ≤ x 0} ∩ ({x | 0 ≤ x 1} ∩ {x | x 0 + x 1 ≤ 1}) := by
    ext x; simp [mem_refTriangle_iff]
  rw [heq]
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

private lemma isCompact_refTriangle : IsCompact refTriangle :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    isClosed_refTriangle fun _ hx i _ ↦ by
      simp only [mem_refTriangle_iff] at hx
      fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩

/-- Edge moment functional `∫₀¹ t^k (w₀ p₀(x₀ + tv) + w₁ p₁(x₀ + tv)) dt` on `rt1TriangleSpace`. -/
noncomputable def edgeMomentDof (x₀ v : Fin 2 → ℝ) (w₀ w₁ : ℝ) (k : ℕ) :
    Module.Dual ℝ rt1TriangleSpace where
  toFun p := ∫ t in Set.Icc (0 : ℝ) 1,
    t ^ k * (w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1)
  map_add' p q := by
    have hcont : ∀ r : rt1TriangleSpace, Continuous (fun t : ℝ ↦
        t ^ k * (w₀ * r.1 (x₀ + t • v) 0 + w₁ * r.1 (x₀ + t • v) 1)) := fun r ↦ by
      have hr := continuous_of_mem_rt1TriangleSpace r.2
      have hγ : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
      exact (continuous_pow k).mul
        ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp (hr.comp hγ))).add
          (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp (hr.comp hγ))))
    have hadd : (fun t : ℝ ↦ t ^ k * (w₀ * (p + q).1 (x₀ + t • v) 0 +
        w₁ * (p + q).1 (x₀ + t • v) 1)) = fun t ↦
        t ^ k * (w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1) +
        t ^ k * (w₀ * q.1 (x₀ + t • v) 0 + w₁ * q.1 (x₀ + t • v) 1) := by
      ext t; simp only [Submodule.coe_add, Pi.add_apply, WithLp.ofLp_add]; ring
    rw [hadd]
    exact integral_add ((hcont p).continuousOn.integrableOn_compact isCompact_Icc)
      ((hcont q).continuousOn.integrableOn_compact isCompact_Icc)
  map_smul' c p := by
    have hsm : (fun t : ℝ ↦ t ^ k * (w₀ * (c • p).1 (x₀ + t • v) 0 +
        w₁ * (c • p).1 (x₀ + t • v) 1)) = fun t ↦
        c * (t ^ k * (w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1)) := by
      ext t; simp only [SetLike.val_smul, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]; ring
    rw [hsm, integral_const_mul]; rfl

/-- Interior component integral functional `∫_{refTriangle} (p x)_j dx` on `rt1TriangleSpace`. -/
noncomputable def mkTriangleIntegralDof (j : Fin 2) : Module.Dual ℝ rt1TriangleSpace where
  toFun p := ∫ x in refTriangle, p.1 x j
  map_add' p q := by
    have hint : ∀ r : rt1TriangleSpace, IntegrableOn (fun x ↦ r.1 x j) refTriangle volume :=
      fun r ↦ ((PiLp.continuous_apply 2 _ j).comp
        (continuous_of_mem_rt1TriangleSpace r.2)).continuousOn.integrableOn_compact
          isCompact_refTriangle
    exact integral_add (hint p) (hint q)
  map_smul' c _ := integral_const_mul c _

/-- Lebesgue integral-moment degrees of freedom for degree-1 Raviart–Thomas on `triangleCell`:
normal component moments against `1` and `t` on edges `e0, e1, e2`, and interior component
integrals over `refTriangle` on `f0`. -/
noncomputable def rt1IntegralDof : Fin 8 → Module.Dual ℝ rt1TriangleSpace
  | 0 => edgeMomentDof ![1, 0] ![-1, 1] 1 1 0 | 1 => edgeMomentDof ![1, 0] ![-1, 1] 1 1 1
  | 2 => edgeMomentDof ![0, 0] ![0, 1] (-1) 0 0 | 3 => edgeMomentDof ![0, 0] ![0, 1] (-1) 0 1
  | 4 => edgeMomentDof ![0, 0] ![1, 0] 0 (-1) 0 | 5 => edgeMomentDof ![0, 0] ![1, 0] 0 (-1) 1
  | 6 => mkTriangleIntegralDof 0 | 7 => mkTriangleIntegralDof 1

private lemma setIntegral_Icc_cubic (r a b c d : ℝ) (hr : 0 ≤ r) :
    ∫ t in Set.Icc (0 : ℝ) r, (a + b * t + c * t ^ 2 + d * t ^ 3) =
      a * r + b / 2 * r ^ 2 + c / 3 * r ^ 3 + d / 4 * r ^ 4 := by
  let F : ℝ → ℝ := fun s ↦ a * s + b / 2 * s ^ 2 + c / 3 * s ^ 3 + d / 4 * s ^ 4
  let f : ℝ → ℝ := fun t ↦ a + b * t + c * t ^ 2 + d * t ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F (f t) t := fun t _ ↦
    ((((hasDerivAt_id t).const_mul a).add ((hasDerivAt_pow 2 t).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (c / 3))).add
      ((hasDerivAt_pow 4 t).const_mul (d / 4)) |>.congr_deriv (by dsimp [f]; ring)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable 0 r)]
  dsimp [F]; ring

private lemma setIntegral_refTriangle_quad (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    ∫ x in refTriangle,
      (a₀ + a₁ * x 0 + a₂ * x 1 + a₃ * x 0 ^ 2 + a₄ * (x 0 * x 1) + a₅ * x 1 ^ 2) =
      a₀ / 2 + a₁ / 6 + a₂ / 6 + a₃ / 12 + a₄ / 24 + a₅ / 12 := by
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦
    a₀ + a₁ * x 0 + a₂ * x 1 + a₃ * x 0 ^ 2 + a₄ * (x 0 * x 1) + a₅ * x 1 ^ 2
  have hg_int : Integrable (refTriangle.indicator g) volume :=
    (integrable_indicator_iff isClosed_refTriangle.measurableSet).mpr
      ((by dsimp [g]; fun_prop : Continuous g).continuousOn.integrableOn_compact
        isCompact_refTriangle)
  have hmp := MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ refTriangle.indicator g ![z.1, z.2])
      (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hg_int
  have hstep1 : ∫ x in refTriangle, g x =
      ∫ z : ℝ × ℝ, refTriangle.indicator g ![z.1, z.2] ∂(volume.prod volume) := by
    rw [← integral_indicator isClosed_refTriangle.measurableSet]
    have heq : (fun x : Fin 2 → ℝ ↦ refTriangle.indicator g x) =
        fun x ↦ refTriangle.indicator g
          ![(MeasurableEquiv.finTwoArrow x).1, (MeasurableEquiv.finTwoArrow x).2] := by
      ext x; congr 1; ext i; fin_cases i <;> rfl
    rw [heq]
    exact hmp.integral_comp' (fun z : ℝ × ℝ ↦ refTriangle.indicator g ![z.1, z.2])
  rw [hstep1, integral_prod _ hprod_int]
  dsimp only
  have houter : (fun s : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator
      (fun u ↦ ∫ t : ℝ, refTriangle.indicator g ![u, t]) s) =
      (Set.Icc (0 : ℝ) 1).indicator fun s ↦
        (a₀ + a₂ / 2 + a₅ / 3) + (-a₀ + a₁ - a₂ + a₄ / 2 - a₅) * s +
          (-a₁ + a₂ / 2 + a₃ - a₄ + a₅) * s ^ 2 + (-a₃ + a₄ / 2 - a₅ / 3) * s ^ 3 := by
    ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      have hslice : (fun t : ℝ ↦ refTriangle.indicator g ![s, t]) =
          (Set.Icc (0 : ℝ) (1 - s)).indicator fun t ↦
            (a₀ + a₁ * s + a₃ * s ^ 2) + (a₂ + a₄ * s) * t + a₅ * t ^ 2 + 0 * t ^ 3 := by
        ext t
        have hmem : (![s, t] : Fin 2 → ℝ) ∈ refTriangle ↔ t ∈ Set.Icc (0 : ℝ) (1 - s) := by
          simp only [mem_refTriangle_iff, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨fun h ↦ ⟨h.2.1, by linarith⟩, fun h ↦ ⟨hs.1, h.1, by linarith⟩⟩
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]; dsimp [g]; ring
        · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
      rw [hslice, integral_indicator measurableSet_Icc,
        setIntegral_Icc_cubic (1 - s) _ _ _ 0 (by linarith [hs.2])]; ring
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  have hinner : (∫ s : ℝ, ∫ t : ℝ, refTriangle.indicator g ![s, t]) =
      ∫ s : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun s ↦
        (a₀ + a₂ / 2 + a₅ / 3) + (-a₀ + a₁ - a₂ + a₄ / 2 - a₅) * s +
          (-a₁ + a₂ / 2 + a₃ - a₄ + a₅) * s ^ 2 + (-a₃ + a₄ / 2 - a₅ / 3) * s ^ 3) s := by
    rw [← houter]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp [hs]
    · rw [Set.indicator_of_notMem hs,
        show (fun t : ℝ ↦ refTriangle.indicator g ![s, t]) = fun _ ↦ (0 : ℝ) by
          ext t; exact Set.indicator_of_notMem (f := g) fun ht ↦ hs <| by
            simp only [mem_refTriangle_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
            exact ⟨ht.1, by linarith⟩,
        integral_zero]
  rw [hinner, integral_indicator measurableSet_Icc, setIntegral_Icc_cubic 1 _ _ _ _ zero_le_one]
  ring

private lemma edgeMomentDof_affine_pair {x₀ v : Fin 2 → ℝ} {w₀ w₁ α β : ℝ} {p : rt1TriangleSpace}
    (haff : ∀ t : ℝ, w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1 = α + β * t) :
    edgeMomentDof x₀ v w₀ w₁ 0 p = (1 / 2 : ℝ) * mkDotDof (x₀ + (1 / 3 : ℝ) • v) w₀ w₁ p.1 +
        (1 / 2 : ℝ) * mkDotDof (x₀ + (2 / 3 : ℝ) • v) w₀ w₁ p.1 ∧
      edgeMomentDof x₀ v w₀ w₁ 1 p =
        (1 / 2 : ℝ) * mkDotDof (x₀ + (2 / 3 : ℝ) • v) w₀ w₁ p.1 := by
  have h0 : (fun t : ℝ ↦ t ^ 0 * (w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1)) =
      fun t ↦ α + β * t + 0 * t ^ 2 + 0 * t ^ 3 := by ext t; rw [haff t]; ring
  have h1 : (fun t : ℝ ↦ t ^ 1 * (w₀ * p.1 (x₀ + t • v) 0 + w₁ * p.1 (x₀ + t • v) 1)) =
      fun t ↦ 0 + α * t + β * t ^ 2 + 0 * t ^ 3 := by ext t; rw [haff t]; ring
  dsimp only [edgeMomentDof, mkDotDof, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h0, h1, setIntegral_Icc_cubic 1 _ _ _ _ zero_le_one,
    setIntegral_Icc_cubic 1 _ _ _ _ zero_le_one, haff (1 / 3), haff (2 / 3)]
  exact ⟨by ring, by ring⟩

private lemma rt1_edge_moment_relations (p : rt1TriangleSpace) :
    rt1IntegralDof 0 p = (1 / 2 : ℝ) * rt1PointDofFun 0 p.1 +
        (1 / 2 : ℝ) * rt1PointDofFun 1 p.1 ∧
    rt1IntegralDof 1 p = (1 / 2 : ℝ) * rt1PointDofFun 1 p.1 ∧
    rt1IntegralDof 2 p = (1 / 2 : ℝ) * rt1PointDofFun 2 p.1 +
        (1 / 2 : ℝ) * rt1PointDofFun 3 p.1 ∧
    rt1IntegralDof 3 p = (1 / 2 : ℝ) * rt1PointDofFun 3 p.1 ∧
    rt1IntegralDof 4 p = (1 / 2 : ℝ) * rt1PointDofFun 4 p.1 +
        (1 / 2 : ℝ) * rt1PointDofFun 5 p.1 ∧
    rt1IntegralDof 5 p = (1 / 2 : ℝ) * rt1PointDofFun 5 p.1 := by
  let c : Fin 8 → ℝ := fun i ↦ rt1GenBasis.repr p i
  have hp : p.1 = ∑ i : Fin 8, c i • rt1Gen i := rt1_eq_sum_rt1Gen p
  have h01 := edgeMomentDof_affine_pair (x₀ := ![1, 0]) (v := ![-1, 1]) (w₀ := 1) (w₁ := 1)
    (p := p) (α := c 0 + c 1 + c 3 + c 4 + c 6) (β := c 2 - c 1 + c 5 - c 4 + c 7 - c 6)
    fun t ↦ by rw [hp]; simp [Fin.sum_univ_eight, rt1Gen, vec2]; ring
  have h23 := edgeMomentDof_affine_pair (x₀ := ![0, 0]) (v := ![0, 1]) (w₀ := -1) (w₁ := 0)
    (p := p) (α := -c 0) (β := -c 2)
    fun t ↦ by rw [hp]; simp [Fin.sum_univ_eight, rt1Gen, vec2]; ring
  have h45 := edgeMomentDof_affine_pair (x₀ := ![0, 0]) (v := ![1, 0]) (w₀ := 0) (w₁ := -1)
    (p := p) (α := -c 3) (β := -c 4)
    fun t ↦ by rw [hp]; simp [Fin.sum_univ_eight, rt1Gen, vec2]; ring
  rw [show (![1, 0] + (1 / 3 : ℝ) • ![-1, 1] : Fin 2 → ℝ) = ![2 / 3, 1 / 3] by
        ext i; fin_cases i <;> norm_num,
      show (![1, 0] + (2 / 3 : ℝ) • ![-1, 1] : Fin 2 → ℝ) = ![1 / 3, 2 / 3] by
        ext i; fin_cases i <;> norm_num] at h01
  rw [show (![0, 0] + (1 / 3 : ℝ) • ![0, 1] : Fin 2 → ℝ) = ![0, 1 / 3] by
        ext i; fin_cases i <;> simp,
      show (![0, 0] + (2 / 3 : ℝ) • ![0, 1] : Fin 2 → ℝ) = ![0, 2 / 3] by
        ext i; fin_cases i <;> simp] at h23
  rw [show (![0, 0] + (1 / 3 : ℝ) • ![1, 0] : Fin 2 → ℝ) = ![1 / 3, 0] by
        ext i; fin_cases i <;> simp,
      show (![0, 0] + (2 / 3 : ℝ) • ![1, 0] : Fin 2 → ℝ) = ![2 / 3, 0] by
        ext i; fin_cases i <;> simp] at h45
  exact ⟨h01.1, h01.2, h23.1, h23.2, h45.1, h45.2⟩

/-- Dual basis of `rt1IntegralElement` on `triangleCell` and `rt1TriangleSpace`. -/
@[expose] noncomputable def rt1IntegralDual : CiarletDualBasis triangleCell rt1TriangleSpace where
  dim := 8
  dofs := rt1IntegralDof
  evalBijective := evalBijective_of_rt1_inj rt1IntegralDof fun c hzero ↦ by
    let p : rt1TriangleSpace := ⟨∑ i : Fin 8, c i • rt1Gen i, Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rt1_edge_moment_relations p
    have z0 := hzero 0; have z1 := hzero 1; have z2 := hzero 2; have z3 := hzero 3
    have z4 := hzero 4; have z5 := hzero 5
    change rt1IntegralDof _ p = 0 at z0 z1 z2 z3 z4 z5
    have p0 : rt1PointDofFun 0 p.1 = 0 := by linarith
    have p1 : rt1PointDofFun 1 p.1 = 0 := by linarith
    have p2 : rt1PointDofFun 2 p.1 = 0 := by linarith
    have p3 : rt1PointDofFun 3 p.1 = 0 := by linarith
    have p4 : rt1PointDofFun 4 p.1 = 0 := by linarith
    have p5 : rt1PointDofFun 5 p.1 = 0 := by linarith
    simp only [rt1PointDofFun, mkDotDof, Fin.isValue, one_div, one_mul, rt1Gen, vec2,
      Fin.sum_univ_eight, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_pow, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, neg_mul, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_add_rev, p]
      at p0 p1 p2 p3 p4 p5
    norm_num at p0 p1 p2 p3 p4 p5
    have z6 := hzero 6; have z7 := hzero 7
    change (∫ x in refTriangle, p.1 x 0) = 0 at z6
    change (∫ x in refTriangle, p.1 x 1) = 0 at z7
    rw [show (fun x : Fin 2 → ℝ ↦ p.1 x 0) = fun x ↦
          c 0 + c 1 * x 0 + c 2 * x 1 + c 6 * x 0 ^ 2 + c 7 * (x 0 * x 1) + 0 * x 1 ^ 2 by
        ext x; simp [p, Fin.sum_univ_eight, rt1Gen, vec2],
      setIntegral_refTriangle_quad] at z6
    rw [show (fun x : Fin 2 → ℝ ↦ p.1 x 1) = fun x ↦
          c 3 + c 4 * x 0 + c 5 * x 1 + 0 * x 0 ^ 2 + c 6 * (x 0 * x 1) + c 7 * x 1 ^ 2 by
        ext x; simp [p, Fin.sum_univ_eight, rt1Gen, vec2],
      setIntegral_refTriangle_quad] at z7
    exact fin8_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  entityOf := rt1EntityOf
  dof_local i p q heq := by
    have h0 : ∀ (k : ℕ) (x₀ v : Fin 2 → ℝ) (w₀ w₁ : ℝ)
        (hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ triangleCell.entitySet (rt1EntityOf i)),
        edgeMomentDof x₀ v w₀ w₁ k p = edgeMomentDof x₀ v w₀ w₁ k q := fun k x₀ v w₀ w₁ hsub ↦
      setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [heq (hsub t ht)]
    have he0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ![1, 0] + t • ![-1, 1] ∈ triangleCell.entitySet .e0 :=
      fun t ht ↦ by
        simp only [triangleCell_entitySet, mem_triangleEntitySet_e0, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith [ht.2], by linarith [ht.1], by ring⟩
    have he1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ![0, 0] + t • ![0, 1] ∈ triangleCell.entitySet .e1 :=
      fun t ht ↦ by
        simp only [triangleCell_entitySet, mem_triangleEntitySet_e1, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by ring, by linarith [ht.1], by linarith [ht.2]⟩
    have he2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ![0, 0] + t • ![1, 0] ∈ triangleCell.entitySet .e2 :=
      fun t ht ↦ by
        simp only [triangleCell_entitySet, mem_triangleEntitySet_e2, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by linarith [ht.1], by linarith [ht.2], by ring⟩
    fin_cases i <;> dsimp only [rt1IntegralDof]
    · exact h0 0 ![1, 0] ![-1, 1] 1 1 he0
    · exact h0 1 ![1, 0] ![-1, 1] 1 1 he0
    · exact h0 0 ![0, 0] ![0, 1] (-1) 0 he1
    · exact h0 1 ![0, 0] ![0, 1] (-1) 0 he1
    · exact h0 0 ![0, 0] ![1, 0] 0 (-1) he2
    · exact h0 1 ![0, 0] ![1, 0] 0 (-1) he2
    · exact setIntegral_congr_fun isClosed_refTriangle.measurableSet fun x hx ↦
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (heq hx)
    · exact setIntegral_congr_fun isClosed_refTriangle.measurableSet fun x hx ↦
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (heq hx)

theorem rt1IntegralDual_dim : rt1IntegralDual.dim = 8 := rfl

/-- Lebesgue integral-moment degree-1 Raviart–Thomas Ciarlet finite element on `triangleCell`. -/
@[expose] noncomputable def rt1IntegralElement : CiarletElement 2 (EuclideanSpace ℝ (Fin 2)) :=
  { cell := triangleCell, space := rt1TriangleSpace, dual := rt1IntegralDual }

@[simp] theorem rt1IntegralElement_dual : rt1IntegralElement.dual = rt1IntegralDual := rfl

private lemma span_pair_eq_of_half (l₀ l₁ m₀ m₁ : Module.Dual ℝ rt1TriangleSpace)
    (h₀ : m₀ = (1 / 2 : ℝ) • l₀ + (1 / 2 : ℝ) • l₁) (h₁ : m₁ = (1 / 2 : ℝ) • l₁) :
    Submodule.span ℝ ({l₀, l₁} : Set (Module.Dual ℝ rt1TriangleSpace)) =
      Submodule.span ℝ ({m₀, m₁} : Set (Module.Dual ℝ rt1TriangleSpace)) := by
  apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  · refine ⟨?_, ?_⟩
    · rw [show l₀ = (2 : ℝ) • m₀ - (2 : ℝ) • m₁ by ext p; rw [h₀, h₁]; simp]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [show l₁ = (2 : ℝ) • m₁ by ext p; rw [h₁]; simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · refine ⟨?_, ?_⟩
    · rw [h₀]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [h₁]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Explicit closure DOF index sets of any `RT_1` dual basis matching `rt1EntityOf`. -/
theorem rt1Dual_closureDofIndices (L : CiarletDualBasis triangleCell rt1TriangleSpace)
    (hdim : L.dim = 8) (hent : ∀ i : Fin 8, L.entityOf (Fin.cast hdim.symm i) = rt1EntityOf i) :
    L.closureDofIndices .v0 = ∅ ∧ L.closureDofIndices .v1 = ∅ ∧ L.closureDofIndices .v2 = ∅ ∧
    L.closureDofIndices .e0 = {Fin.cast hdim.symm 0, Fin.cast hdim.symm 1} ∧
    L.closureDofIndices .e1 = {Fin.cast hdim.symm 2, Fin.cast hdim.symm 3} ∧
    L.closureDofIndices .e2 = {Fin.cast hdim.symm 4, Fin.cast hdim.symm 5} ∧
    L.closureDofIndices .f0 = Finset.univ := by
  have hi (i : Fin L.dim) :
      (L.entityOf i : TriangleEntity) = rt1EntityOf (Fin.cast hdim i) := by
    simpa [Fin.cast_cast] using hent (Fin.cast hdim i)
  have hmem (i : Fin L.dim) (e : TriangleEntity) :
      i ∈ L.closureDofIndices (e : triangleCell.Entity) ↔
        rt1EntityOf (Fin.cast hdim i) ∈ triangleClosureSet e := by
    erw [CiarletDualBasis.mem_closureDofIndices_iff, triangleCell_closureSet]
    rw [hi i]; exact Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; rw [hmem]; obtain ⟨y, hy⟩ : ∃ y : Fin 8, Fin.cast hdim i = y := ⟨_, rfl⟩)
  · rw [hy]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_v0]
  · rw [hy]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_v1]
  · rw [hy]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_v2]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_e0]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_e1]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_e2]
  · simp only [Finset.mem_univ, iff_true, hy]
    fin_cases y <;> simp [rt1EntityOf, triangleClosureSet_f0]

/-- Equality of closure DOF dual spans between `rt1PointDual` and `rt1IntegralDual` on every
sub-entity of `triangleCell`. -/
theorem rt1_closureDofSpan_eq (e : triangleCell.Entity) :
    rt1PointDual.closureDofSpan e = rt1IntegralDual.closureDofSpan e := by
  have hrel := rt1_edge_moment_relations
  let iP : Fin 8 → Fin rt1PointDual.dim := Fin.cast rfl
  let iI : Fin 8 → Fin rt1IntegralDual.dim := Fin.cast rfl
  have hm0 : rt1IntegralDual.dofs (iI 0) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 0) +
      (1 / 2 : ℝ) • rt1PointDual.dofs (iP 1) := LinearMap.ext fun p ↦ (hrel p).1
  have hm1 : rt1IntegralDual.dofs (iI 1) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 1) :=
    LinearMap.ext fun p ↦ (hrel p).2.1
  have hm2 : rt1IntegralDual.dofs (iI 2) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 2) +
      (1 / 2 : ℝ) • rt1PointDual.dofs (iP 3) := LinearMap.ext fun p ↦ (hrel p).2.2.1
  have hm3 : rt1IntegralDual.dofs (iI 3) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 3) :=
    LinearMap.ext fun p ↦ (hrel p).2.2.2.1
  have hm4 : rt1IntegralDual.dofs (iI 4) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 4) +
      (1 / 2 : ℝ) • rt1PointDual.dofs (iP 5) := LinearMap.ext fun p ↦ (hrel p).2.2.2.2.1
  have hm5 : rt1IntegralDual.dofs (iI 5) = (1 / 2 : ℝ) • rt1PointDual.dofs (iP 5) :=
    LinearMap.ext fun p ↦ (hrel p).2.2.2.2.2
  rcases rt1Dual_closureDofIndices rt1PointDual rfl (fun _ ↦ rfl) with
    ⟨pv0, pv1, pv2, pe0, pe1, pe2, pf0⟩
  rcases rt1Dual_closureDofIndices rt1IntegralDual rfl (fun _ ↦ rfl) with
    ⟨iv0, iv1, iv2, ie0, ie1, ie2, if0⟩
  rw [CiarletDualBasis.closureDofSpan_def, CiarletDualBasis.closureDofSpan_def]
  change TriangleEntity at e; cases e
  · rw [pv0, iv0]; simp
  · rw [pv1, iv1]; simp
  · rw [pv2, iv2]; simp
  · rw [pe0, ie0]
    simpa [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using
      span_pair_eq_of_half _ _ _ _ hm0 hm1
  · rw [pe1, ie1]
    simpa [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using
      span_pair_eq_of_half _ _ _ _ hm2 hm3
  · rw [pe2, ie2]
    simpa [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using
      span_pair_eq_of_half _ _ _ _ hm4 hm5
  · rw [pf0, if0]
    simp [rt1PointDual.span_range_dofs, rt1IntegralDual.span_range_dofs]

/-- The point-evaluation Raviart–Thomas element `rt1PointElement` and the integral-moment
Raviart–Thomas element `rt1IntegralElement` are variants of each other. -/
theorem isVariant_rt1_point_integral : IsVariant rt1PointElement rt1IntegralElement := by
  refine ⟨rfl, rfl, ?_⟩
  change IsVariantDual rt1PointDual rt1IntegralDual
  exact isVariantDual_of_closureDofSpan_eq _ _ rt1_closureDofSpan_eq

end RaviartThomas1

end Papers.arxiv_2506_20188
