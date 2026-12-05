module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Spectral Barron spaces
   arising from quantum harmonic analysis", arXiv:2509.14676, https://arxiv.org/abs/2509.14676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Banach Contraction Principle and Peetre's Inequality

This module formalizes the metric fixed-point preliminaries and Peetre-type inequalities from
`arXiv:2509.14676`, proved completely under standard Lean axioms:

1. **Banach contraction principle**: Fixed-point characterization `x = f x` via
   `Function.IsFixedPt`, the contraction mapping predicate `IsContractionMap` requiring the
   existence of a real constant `h < 1` with `dist (f x) (f y) ≤ h * dist x y`, its equivalence
   with Mathlib's `ContractingWith`, and unique fixed-point existence on nonempty complete metric
   spaces (`banach_contraction_principle`).
2. **Peetre's inequality**: The quadratic triangle estimate
   `1 + a ^ 2 ≤ 2 * (1 + b ^ 2) * (1 + c ^ 2)` (`peetre_quadratic_step`), Peetre's inequality
   `((1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)) ^ s ≤ 2 ^ |s| * (1 + ‖x - y‖ ^ 2) ^ |s|` on
   `EuclideanSpace ℝ (Fin n)` (`peetre_inequality`) and general seminormed additive groups, and
   subadditive weight Peetre inequalities on abelian groups (`peetre_subadditive_rpow_le` and
   `IsSubadditiveSymmetricWeight.peetre_inequality`), together with positive Euclidean weight
   instances.

## Main declarations

- `Papers.arxiv_2509_14676.isFixedPt_iff_eq_apply`: bridge between `Function.IsFixedPt f x`
  and the equation `x = f x`.
- `Papers.arxiv_2509_14676.IsContractionMap`: metric-space contraction predicate with real
  contraction factor `h < 1`.
- `Papers.arxiv_2509_14676.isContractionMap_iff_exists_contractingWith`: equivalence between
  `IsContractionMap f` and `∃ K : ℝ≥0, K < 1 ∧ ContractingWith K f`.
- `Papers.arxiv_2509_14676.banach_contraction_principle`: unique fixed-point theorem for
  contraction maps on nonempty complete metric spaces.
- `Papers.arxiv_2509_14676.peetre_quadratic_step`: scalar quadratic estimate underlying
  Peetre's inequality.
- `Papers.arxiv_2509_14676.peetre_inequality`: Peetre's inequality on `EuclideanSpace ℝ (Fin n)`
  for arbitrary real exponents `s ∈ ℝ`.
- `Papers.arxiv_2509_14676.peetre_subadditive_rpow_le`: submultiplicative Peetre bound for
  `(1 + γ ξ ^ 2) ^ (s / 2)` when `γ` is nonnegative and subadditive on an abelian group `G`.
- `Papers.arxiv_2509_14676.IsSubadditiveSymmetricWeight`: positive, even, subadditive weight
  functions on abelian groups, equipped with full two-sided Peetre inequalities and canonical
  Euclidean instances.

## Source correspondence

- Preliminaries §2.4 (`qBarron_spaces.tex:188-195`): fixed-point
  equation `x = f x` (`isFixedPt_iff_eq_apply`) and contraction map definition
  (`IsContractionMap`).
- Preliminaries §2.4, `\label{BCP}` (`qBarron_spaces.tex:196-199`): Banach contraction principle
  (`banach_contraction_principle`, `banach_contraction_principle_eq`).
- Section 3 (`qBarron_spaces.tex:299-303`): Peetre's inequality on `ℝⁿ` (`peetre_inequality`).
- Section 3 (`qBarron_spaces.tex:320-321`): subadditive weight Peetre estimate on the dual group
  (`peetre_subadditive_rpow_le`, `IsSubadditiveSymmetricWeight`).

## Formalization Notes

- In `qBarron_spaces.tex:196-199`, a complete metric space `(X, d)` is tacitly
  taken to be nonempty (`[Nonempty X]`), following standard mathematical convention.
- In `qBarron_spaces.tex:320-321`, Peetre's inequality is applied to `(1 + γ ξ ^ 2) ^ (s / 2)` on
  an abelian group; for `s > 0` this requires subadditivity `γ (ξ + η) ≤ γ ξ + γ η`, captured
  sharply in `peetre_subadditive_rpow_le`.
-/

public section

namespace Papers.arxiv_2509_14676

open scoped NNReal

/-! ### Fixed points and contraction mappings -/

section Contraction

/-- A point `x` is a fixed point of `f` (`Function.IsFixedPt f x`) if and only if `x = f x`. -/
theorem isFixedPt_iff_eq_apply {X : Type*} (f : X → X) (x : X) :
    Function.IsFixedPt f x ↔ x = f x :=
  ⟨fun h ↦ h.eq.symm, fun h ↦ h.symm⟩

/-- A self-map `f : X → X` on a metric space `X` is a contraction map if there exists a real
constant `h < 1` such that `dist (f x) (f y) ≤ h * dist x y` for all `x, y : X`. -/
def IsContractionMap {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ h : ℝ, h < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ h * dist x y

theorem isContractionMap_def {X : Type*} [MetricSpace X] :
    IsContractionMap (X := X) =
      fun f ↦ ∃ h : ℝ, h < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ h * dist x y := by
  ext f
  rfl

@[simp]
theorem isContractionMap_iff {X : Type*} [MetricSpace X] (f : X → X) :
    IsContractionMap f ↔ ∃ h : ℝ, h < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ h * dist x y := by
  rfl

/-- Construct `IsContractionMap f` from an explicit real contraction constant `h < 1`. -/
theorem IsContractionMap.of_dist_le_mul {X : Type*} [MetricSpace X] {f : X → X} {h : ℝ}
    (hh : h < 1) (hdist : ∀ x y : X, dist (f x) (f y) ≤ h * dist x y) :
    IsContractionMap f :=
  ⟨h, hh, hdist⟩

/-- On a normed additive commutative group, a self-map `f` satisfying
`‖f x - f y‖ ≤ h * ‖x - y‖` for some `h < 1` is a contraction map. -/
theorem IsContractionMap.of_norm_sub_le_mul {E : Type*} [NormedAddCommGroup E] {f : E → E}
    {h : ℝ} (hh : h < 1) (hnorm : ∀ x y : E, ‖f x - f y‖ ≤ h * ‖x - y‖) :
    IsContractionMap f := by
  refine ⟨h, hh, fun x y ↦ ?_⟩
  simpa only [dist_eq_norm] using hnorm x y

/-- Every `ContractingWith K` self-map on a metric space satisfies `IsContractionMap`. -/
theorem isContractionMap_of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : ContractingWith K f) : IsContractionMap f :=
  ⟨K, by exact_mod_cast hf.1, hf.dist_le_mul⟩

/-- On any metric space, `IsContractionMap f` is equivalent to the existence of a nonnegative
Lipschitz constant `K : ℝ≥0` with `K < 1` and `ContractingWith K f`. -/
theorem isContractionMap_iff_exists_contractingWith {X : Type*} [MetricSpace X] (f : X → X) :
    IsContractionMap f ↔ ∃ K : ℝ≥0, K < 1 ∧ ContractingWith K f := by
  constructor
  · rintro ⟨h, hh, hdist⟩
    let K : ℝ≥0 := Real.toNNReal h
    have hK_coe : (K : ℝ) = max h 0 := Real.coe_toNNReal' h
    have hK_lt : K < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, hK_coe]
      exact max_lt hh zero_lt_one
    have hLip : LipschitzWith K f := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      calc
        dist (f x) (f y) ≤ h * dist x y := hdist x y
        _ ≤ max h 0 * dist x y := mul_le_mul_of_nonneg_right (le_max_left h 0) dist_nonneg
        _ = (K : ℝ) * dist x y := by rw [hK_coe]
    exact ⟨K, hK_lt, hK_lt, hLip⟩
  · rintro ⟨K, _, hContr⟩
    exact isContractionMap_of_contractingWith hContr

/-- Every contraction map on a metric space is continuous. -/
theorem IsContractionMap.continuous {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractionMap f) : Continuous f := by
  rcases (isContractionMap_iff_exists_contractingWith f).mp hf with ⟨K, _, hContr⟩
  exact hContr.toLipschitzWith.continuous

/-- Any two fixed points of a contraction map on a metric space coincide. -/
theorem IsContractionMap.fixedPoint_unique {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsContractionMap f) {x y : X} (hx : Function.IsFixedPt f x)
    (hy : Function.IsFixedPt f y) : x = y := by
  rcases (isContractionMap_iff_exists_contractingWith f).mp hf with ⟨K, _, hContr⟩
  exact hContr.fixedPoint_unique' hx hy

/-- **Banach contraction principle**: every contraction map `f : X → X` on a nonempty complete
metric space `X` admits a unique fixed point `x : X` satisfying `Function.IsFixedPt f x`. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} (hf : IsContractionMap f) :
    ∃! x : X, Function.IsFixedPt f x := by
  rcases (isContractionMap_iff_exists_contractingWith f).mp hf with ⟨K, _, hContr⟩
  exact ⟨hContr.fixedPoint f, hContr.fixedPoint_isFixedPt, fun y hy ↦ hContr.fixedPoint_unique hy⟩

/-- **Banach contraction principle** stated directly in terms of the fixed-point equation
`x = f x`. -/
theorem banach_contraction_principle_eq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (hf : IsContractionMap f) :
    ∃! x : X, x = f x := by
  simpa only [isFixedPt_iff_eq_apply] using banach_contraction_principle hf

end Contraction

/-! ### Peetre's inequality and subadditive weight bounds -/

section Peetre

/-- Quadratic triangle estimate underlying Peetre's inequality: if `0 ≤ a` and `a ≤ b + c`, then
`1 + a ^ 2 ≤ 2 * (1 + b ^ 2) * (1 + c ^ 2)`. -/
theorem peetre_quadratic_step {a b c : ℝ} (ha : 0 ≤ a) (h_tri : a ≤ b + c) :
    1 + a ^ 2 ≤ 2 * (1 + b ^ 2) * (1 + c ^ 2) := by
  have ha_sq : a ^ 2 ≤ (b + c) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (b - c), sq_nonneg (b * c)]

private lemma peetre_ratio_rpow_of_nonneg {a b c s : ℝ} (ha : 0 ≤ a) (h_tri : a ≤ b + c)
    (hs : 0 ≤ s) :
    ((1 + a ^ 2) / (1 + b ^ 2)) ^ s ≤ (2 : ℝ) ^ s * (1 + c ^ 2) ^ s := by
  have hb_pos : 0 < 1 + b ^ 2 := by positivity
  have hdiv_nonneg : 0 ≤ (1 + a ^ 2) / (1 + b ^ 2) := by positivity
  have hdiv_le : (1 + a ^ 2) / (1 + b ^ 2) ≤ 2 * (1 + c ^ 2) := by
    rw [div_le_iff₀ hb_pos]
    linarith [peetre_quadratic_step ha h_tri]
  calc
    ((1 + a ^ 2) / (1 + b ^ 2)) ^ s ≤ (2 * (1 + c ^ 2)) ^ s :=
      Real.rpow_le_rpow hdiv_nonneg hdiv_le hs
    _ = (2 : ℝ) ^ s * (1 + c ^ 2) ^ s :=
      Real.mul_rpow (by norm_num) (by positivity)

/-- Two-sided scalar Peetre ratio inequality: if `0 ≤ a`, `0 ≤ b`, `a ≤ b + c`, and `b ≤ a + c`,
then `((1 + a ^ 2) / (1 + b ^ 2)) ^ s ≤ 2 ^ |s| * (1 + c ^ 2) ^ |s|` for every `s : ℝ`. -/
theorem peetre_scalar_ratio_rpow {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b + c)
    (hba : b ≤ a + c) (s : ℝ) :
    ((1 + a ^ 2) / (1 + b ^ 2)) ^ s ≤ (2 : ℝ) ^ |s| * (1 + c ^ 2) ^ |s| := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact peetre_ratio_rpow_of_nonneg ha hab hs
  · have hns : 0 ≤ -s := by linarith
    have hu : 0 ≤ 1 + a ^ 2 := by positivity
    have hv : 0 ≤ 1 + b ^ 2 := by positivity
    have hdiv_nonneg : 0 ≤ (1 + a ^ 2) / (1 + b ^ 2) := div_nonneg hu hv
    have hflip :
        ((1 + a ^ 2) / (1 + b ^ 2)) ^ s = ((1 + b ^ 2) / (1 + a ^ 2)) ^ (-s) := by
      calc
        ((1 + a ^ 2) / (1 + b ^ 2)) ^ s = ((1 + a ^ 2) / (1 + b ^ 2)) ^ (-(-s)) := by ring_nf
        _ = (((1 + a ^ 2) / (1 + b ^ 2)) ^ (-s))⁻¹ := Real.rpow_neg hdiv_nonneg (-s)
        _ = ((1 + a ^ 2) ^ (-s) / (1 + b ^ 2) ^ (-s))⁻¹ := by rw [Real.div_rpow hu hv (-s)]
        _ = (1 + b ^ 2) ^ (-s) / (1 + a ^ 2) ^ (-s) := inv_div _ _
        _ = ((1 + b ^ 2) / (1 + a ^ 2)) ^ (-s) := (Real.div_rpow hv hu (-s)).symm
    rw [abs_of_neg hs, hflip]
    exact peetre_ratio_rpow_of_nonneg hb hba hns

/-- **Peetre's inequality** on any seminormed additive commutative group: for all `x, y` and
`s : ℝ`, `((1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)) ^ s ≤ 2 ^ |s| * (1 + ‖x - y‖ ^ 2) ^ |s|`. -/
theorem peetre_inequality_seminormed {E : Type*} [SeminormedAddCommGroup E] (x y : E) (s : ℝ) :
    ((1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)) ^ s ≤ (2 : ℝ) ^ |s| * (1 + ‖x - y‖ ^ 2) ^ |s| := by
  have hxy : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    simpa only [add_sub_cancel] using norm_add_le y (x - y)
  have hyx : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
  exact peetre_scalar_ratio_rpow (norm_nonneg x) (norm_nonneg y) hxy hyx s

/-- **Peetre's inequality** on Euclidean space `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`): for all
`x, y : EuclideanSpace ℝ (Fin n)` and `s : ℝ`,
`((1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)) ^ s ≤ 2 ^ |s| * (1 + ‖x - y‖ ^ 2) ^ |s|`. -/
theorem peetre_inequality {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ((1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2)) ^ s ≤ (2 : ℝ) ^ |s| * (1 + ‖x - y‖ ^ 2) ^ |s| :=
  peetre_inequality_seminormed x y s

/-- Subadditive weight Peetre estimate on an additive commutative group `G`: if `γ : G → ℝ` is
nonnegative and subadditive (`γ (ξ + η) ≤ γ ξ + γ η`), then for every `s ≥ 0` and `ξ, η : G`,
`(1 + γ ξ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ - η) ^ 2) ^ (s / 2)`.
-/
theorem peetre_subadditive_rpow_le {G : Type*} [AddCommGroup G] {γ : G → ℝ}
    (hγ_nonneg : ∀ ξ, 0 ≤ γ ξ) (hγ_sub : ∀ ξ η, γ (ξ + η) ≤ γ ξ + γ η) {s : ℝ} (hs : 0 ≤ s)
    (ξ η : G) :
    (1 + γ ξ ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ - η) ^ 2) ^ (s / 2) := by
  have htri : γ ξ ≤ γ η + γ (ξ - η) := by
    simpa only [add_sub_cancel] using hγ_sub η (ξ - η)
  have hquad : 1 + γ ξ ^ 2 ≤ 2 * (1 + γ η ^ 2) * (1 + γ (ξ - η) ^ 2) :=
    peetre_quadratic_step (hγ_nonneg ξ) htri
  have hs_half : 0 ≤ s / 2 := div_nonneg hs zero_le_two
  calc
    (1 + γ ξ ^ 2) ^ (s / 2)
        ≤ (2 * (1 + γ η ^ 2) * (1 + γ (ξ - η) ^ 2)) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) hquad hs_half
    _ = (2 * (1 + γ η ^ 2)) ^ (s / 2) * (1 + γ (ξ - η) ^ 2) ^ (s / 2) :=
      Real.mul_rpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ - η) ^ 2) ^ (s / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]

/-- A positive, symmetric, subadditive weight function `γ : G → ℝ` on an additive commutative
group `G`, modeling positive subadditive frequency weights `γ : G → (0, ∞)`. -/
structure IsSubadditiveSymmetricWeight {G : Type*} [AddCommGroup G] (γ : G → ℝ) : Prop where
  /-- Strict positivity `0 < γ ξ` at every group element. -/
  pos : ∀ ξ : G, 0 < γ ξ
  /-- Inversion symmetry `γ (-ξ) = γ ξ`. -/
  neg_eq : ∀ ξ : G, γ (-ξ) = γ ξ
  /-- Subadditivity `γ (ξ + η) ≤ γ ξ + γ η`. -/
  add_le : ∀ ξ η : G, γ (ξ + η) ≤ γ ξ + γ η

@[simp]
theorem isSubadditiveSymmetricWeight_iff {G : Type*} [AddCommGroup G] (γ : G → ℝ) :
    IsSubadditiveSymmetricWeight γ ↔
      (∀ ξ : G, 0 < γ ξ) ∧ (∀ ξ : G, γ (-ξ) = γ ξ) ∧ (∀ ξ η : G, γ (ξ + η) ≤ γ ξ + γ η) :=
  ⟨fun h ↦ ⟨h.pos, h.neg_eq, h.add_le⟩, fun ⟨hpos, hneg, hadd⟩ ↦ ⟨hpos, hneg, hadd⟩⟩

theorem isSubadditiveSymmetricWeight_def {G : Type*} [AddCommGroup G] :
    IsSubadditiveSymmetricWeight (G := G) =
      fun γ ↦
        (∀ ξ : G, 0 < γ ξ) ∧ (∀ ξ : G, γ (-ξ) = γ ξ) ∧ (∀ ξ η : G, γ (ξ + η) ≤ γ ξ + γ η) := by
  ext γ
  exact isSubadditiveSymmetricWeight_iff γ

/-- Every positive symmetric subadditive weight is nonnegative everywhere. -/
theorem IsSubadditiveSymmetricWeight.nonneg {G : Type*} [AddCommGroup G] {γ : G → ℝ}
    (hγ : IsSubadditiveSymmetricWeight γ) (ξ : G) : 0 ≤ γ ξ :=
  le_of_lt (hγ.pos ξ)

/-- Full two-sided Peetre inequality for any positive symmetric subadditive weight `γ : G → ℝ` and
any real exponent `s : ℝ`. -/
theorem IsSubadditiveSymmetricWeight.peetre_inequality {G : Type*} [AddCommGroup G] {γ : G → ℝ}
    (hγ : IsSubadditiveSymmetricWeight γ) (ξ η : G) (s : ℝ) :
    ((1 + γ ξ ^ 2) / (1 + γ η ^ 2)) ^ s ≤ (2 : ℝ) ^ |s| * (1 + γ (ξ - η) ^ 2) ^ |s| := by
  have hxy : γ ξ ≤ γ η + γ (ξ - η) := by
    simpa only [add_sub_cancel] using hγ.add_le η (ξ - η)
  have hyx : γ η ≤ γ ξ + γ (ξ - η) := by
    have h1 : γ η ≤ γ ξ + γ (η - ξ) := by
      simpa only [add_sub_cancel] using hγ.add_le ξ (η - ξ)
    have h2 : γ (η - ξ) = γ (ξ - η) := by
      rw [← neg_sub ξ η, hγ.neg_eq]
    linarith
  exact peetre_scalar_ratio_rpow (hγ.nonneg ξ) (hγ.nonneg η) hxy hyx s

/-- Submultiplicative half-exponent Peetre bound for a positive symmetric subadditive weight and
`s ≥ 0`. -/
theorem IsSubadditiveSymmetricWeight.peetre_rpow_half_le {G : Type*} [AddCommGroup G] {γ : G → ℝ}
    (hγ : IsSubadditiveSymmetricWeight γ) {s : ℝ} (hs : 0 ≤ s) (ξ η : G) :
    (1 + γ ξ ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ - η) ^ 2) ^ (s / 2) :=
  peetre_subadditive_rpow_le hγ.nonneg hγ.add_le hs ξ η

/-- On any seminormed additive commutative group `E` (including `EuclideanSpace ℝ (Fin n)`),
`x ↦ 1 + ‖x‖` is a positive, symmetric, subadditive weight. -/
theorem isSubadditiveSymmetricWeight_one_add_norm (E : Type*) [SeminormedAddCommGroup E] :
    IsSubadditiveSymmetricWeight (fun x : E ↦ 1 + ‖x‖) :=
  ⟨fun x ↦ by linarith [norm_nonneg x], fun x ↦ by simp [norm_neg],
    fun x y ↦ by linarith [norm_add_le x y]⟩

/-- On any seminormed additive commutative group `E` (including `EuclideanSpace ℝ (Fin n)`), the
Japanese bracket weight `x ↦ √(1 + ‖x‖ ^ 2)` is a positive, symmetric, subadditive weight. -/
theorem isSubadditiveSymmetricWeight_sqrt_one_add_norm_sq (E : Type*)
    [SeminormedAddCommGroup E] :
    IsSubadditiveSymmetricWeight (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  refine ⟨fun x ↦ Real.sqrt_pos.mpr (by positivity), fun x ↦ by simp [norm_neg], fun x y ↦ ?_⟩
  have hx_le : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hy_le : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hxy_sq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith [norm_add_le x y, norm_nonneg (x + y)]
  have hprod : ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) :=
    mul_le_mul hx_le hy_le (norm_nonneg y) (Real.sqrt_nonneg _)
  have h_sq : 1 + ‖x + y‖ ^ 2 ≤ (Real.sqrt (1 + ‖x‖ ^ 2) + Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖y‖ ^ 2 by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h_sq⟩

/-- Subadditive weight Peetre estimate on a multiplicative group `G`: if `γ : G → ℝ` is
nonnegative and subadditive (`γ (ξ * η) ≤ γ ξ + γ η`), then for every `s ≥ 0` and `ξ, η : G`,
`(1 + γ ξ ^ 2) ^ (s / 2) ≤
  2 ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ * η⁻¹) ^ 2) ^ (s / 2)`. -/
theorem peetre_mul_subadditive_rpow_le {G : Type*} [Group G] {γ : G → ℝ}
    (hγ_nonneg : ∀ ξ, 0 ≤ γ ξ) (hγ_sub : ∀ ξ η, γ (ξ * η) ≤ γ ξ + γ η) {s : ℝ} (hs : 0 ≤ s)
    (ξ η : G) :
    (1 + γ ξ ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ * η⁻¹) ^ 2) ^ (s / 2) := by
  have htri : γ ξ ≤ γ η + γ (ξ * η⁻¹) := by
    have h := hγ_sub (ξ * η⁻¹) η
    rw [inv_mul_cancel_right] at h
    linarith
  have hquad : 1 + γ ξ ^ 2 ≤ 2 * (1 + γ η ^ 2) * (1 + γ (ξ * η⁻¹) ^ 2) :=
    peetre_quadratic_step (hγ_nonneg ξ) htri
  have hs_half : 0 ≤ s / 2 := div_nonneg hs zero_le_two
  calc
    (1 + γ ξ ^ 2) ^ (s / 2)
        ≤ (2 * (1 + γ η ^ 2) * (1 + γ (ξ * η⁻¹) ^ 2)) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) hquad hs_half
    _ = (2 * (1 + γ η ^ 2)) ^ (s / 2) * (1 + γ (ξ * η⁻¹) ^ 2) ^ (s / 2) :=
      Real.mul_rpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ * η⁻¹) ^ 2) ^ (s / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]

/-- A positive, inversion-symmetric, subadditive weight function `γ : G → ℝ` on a multiplicative
group `G`, modeling positive subadditive frequency weights `γ : G → (0, ∞)` on `PontryaginDual`. -/
structure IsMulSubadditiveSymmetricWeight {G : Type*} [Group G] (γ : G → ℝ) : Prop where
  /-- Strict positivity `0 < γ ξ` at every group element. -/
  pos : ∀ ξ : G, 0 < γ ξ
  /-- Inversion symmetry `γ ξ⁻¹ = γ ξ`. -/
  inv_eq : ∀ ξ : G, γ ξ⁻¹ = γ ξ
  /-- Subadditivity `γ (ξ * η) ≤ γ ξ + γ η`. -/
  mul_le : ∀ ξ η : G, γ (ξ * η) ≤ γ ξ + γ η

@[simp]
theorem isMulSubadditiveSymmetricWeight_iff {G : Type*} [Group G] (γ : G → ℝ) :
    IsMulSubadditiveSymmetricWeight γ ↔
      (∀ ξ : G, 0 < γ ξ) ∧ (∀ ξ : G, γ ξ⁻¹ = γ ξ) ∧ (∀ ξ η : G, γ (ξ * η) ≤ γ ξ + γ η) :=
  ⟨fun h ↦ ⟨h.pos, h.inv_eq, h.mul_le⟩, fun ⟨hpos, hinv, hmul⟩ ↦ ⟨hpos, hinv, hmul⟩⟩

theorem isMulSubadditiveSymmetricWeight_def {G : Type*} [Group G] :
    IsMulSubadditiveSymmetricWeight (G := G) =
      fun γ ↦
        (∀ ξ : G, 0 < γ ξ) ∧ (∀ ξ : G, γ ξ⁻¹ = γ ξ) ∧ (∀ ξ η : G, γ (ξ * η) ≤ γ ξ + γ η) := by
  ext γ
  exact isMulSubadditiveSymmetricWeight_iff γ

/-- Every positive symmetric subadditive multiplicative weight is nonnegative everywhere. -/
theorem IsMulSubadditiveSymmetricWeight.nonneg {G : Type*} [Group G] {γ : G → ℝ}
    (hγ : IsMulSubadditiveSymmetricWeight γ) (ξ : G) : 0 ≤ γ ξ :=
  le_of_lt (hγ.pos ξ)

/-- Full two-sided Peetre inequality for any positive symmetric subadditive multiplicative weight
`γ : G → ℝ` and any real exponent `s : ℝ`. -/
theorem IsMulSubadditiveSymmetricWeight.peetre_inequality {G : Type*} [Group G] {γ : G → ℝ}
    (hγ : IsMulSubadditiveSymmetricWeight γ) (ξ η : G) (s : ℝ) :
    ((1 + γ ξ ^ 2) / (1 + γ η ^ 2)) ^ s ≤ (2 : ℝ) ^ |s| * (1 + γ (ξ * η⁻¹) ^ 2) ^ |s| := by
  have hxy : γ ξ ≤ γ η + γ (ξ * η⁻¹) := by
    have h := hγ.mul_le (ξ * η⁻¹) η
    rw [inv_mul_cancel_right] at h
    linarith
  have hyx : γ η ≤ γ ξ + γ (ξ * η⁻¹) := by
    have h1 := hγ.mul_le (η * ξ⁻¹) ξ
    rw [inv_mul_cancel_right] at h1
    have h2 : γ (η * ξ⁻¹) = γ (ξ * η⁻¹) := by
      rw [show η * ξ⁻¹ = (ξ * η⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv], hγ.inv_eq]
    linarith
  exact peetre_scalar_ratio_rpow (hγ.nonneg ξ) (hγ.nonneg η) hxy hyx s

/-- Submultiplicative half-exponent Peetre bound for a positive symmetric subadditive
multiplicative weight and `s ≥ 0`. -/
theorem IsMulSubadditiveSymmetricWeight.peetre_rpow_half_le {G : Type*} [Group G] {γ : G → ℝ}
    (hγ : IsMulSubadditiveSymmetricWeight γ) {s : ℝ} (hs : 0 ≤ s) (ξ η : G) :
    (1 + γ ξ ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (s / 2) * (1 + γ η ^ 2) ^ (s / 2) * (1 + γ (ξ * η⁻¹) ^ 2) ^ (s / 2) :=
  peetre_mul_subadditive_rpow_le hγ.nonneg hγ.mul_le hs ξ η

end Peetre

end Papers.arxiv_2509_14676
