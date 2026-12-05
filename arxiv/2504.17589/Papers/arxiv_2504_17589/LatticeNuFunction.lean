module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "MacWilliams Theory over Zk and nu-functions over Lattices", arXiv:2504.17589 (v1),
   https://arxiv.org/abs/2504.17589v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17589.Defs
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lattice Nu-Functions and the Ternary Construction A MacWilliams Identity

Formalization of the lattice $\nu$-function, Construction $A_k(C)$ lattices in Euclidean space,
the parameter symmetry property, Lemmas 3.1–3.4, and Theorem 4 (the MacWilliams-type identity for
the $\nu$-function of a ternary Construction $A_3(C)$ lattice), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2504_17589.l1Norm`: the $L^1$-norm $|x|_1 = \sum_{i=1}^n |x_i|$ on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2504_17589.nuFunction` and `Papers.arxiv_2504_17589.intNuFunction`: the
  lattice $\nu$-function $\nu_{\Lambda}(z) = \sum_{x \in \Lambda} z^{|x|_1}$ (for $z \ge 0$ via
  `Real.rpow`, and for integer-valued $L^1$-norms via integer powers for all $z \in \mathbb{R}$).
* `Papers.arxiv_2504_17589.constructionALattice`: the Construction $A_k(C)$ lattice in
  `EuclideanSpace ℝ (Fin n)` associated with a linear code $C \subseteq \mathbb{Z}_k^n$, together
  with its `IsZLattice ℝ` instance.
* `Papers.arxiv_2504_17589.alpha_beta_symmetry`: symmetry of the parameter relation
  $e^{-2\beta} = 3\tanh(\alpha)/(8 - 5\tanh(\alpha))$ (Property).
* `Papers.arxiv_2504_17589.nuFunction_three_smul`: scaling identity
  $\nu_{3L}(z) = \nu_L(z^3)$ (Lemma 3.1).
* `Papers.arxiv_2504_17589.dual_constructionALattice_three`: dual lattice formula
  $A_3(C)^* = \frac{1}{3} A_3(C^{\perp})$ (Lemma 3.2).
* `Papers.arxiv_2504_17589.nuFunction_constructionALattice_three`: expression of
  $\nu_{A_3(C)}(\tanh(\alpha/2))$ via the Hamming weight enumerator $W_C$ (Lemma 3.3).
* `Papers.arxiv_2504_17589.card_mul_covolume_constructionALattice_three`: determinant/covolume
  identity $|C|\det(A_3(C)) = 3^n$ (Lemma 3.4).
* `Papers.arxiv_2504_17589.ternary_lattice_nuFunction_macWilliams`: MacWilliams-type identity for
  the $\nu$-function of $A_3(C)$ (Theorem 4).

## Source correspondence

* `main.tex` lines 97–139 (Section 1.2, Construction $A_k$,
  Theorem 4, Property).
* `main.tex` lines 337–489 (Section 3, Lemmas 3.1–3.4, proof of
  Theorem 4).
-/

public section

namespace Papers.arxiv_2504_17589

open scoped BigOperators Pointwise

section LatticeDefs

/-- The $L^1$-norm $|x|_1 = \sum_{i=1}^n |x_i|$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

@[simp]
theorem l1Norm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := by
  unfold l1Norm
  rfl

/-- Homogeneity of the $L^1$-norm under real scalar multiplication. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm_apply, abs_mul, Finset.mul_sum]

/-- The lattice $\nu$-function $\nu_{\Lambda}(z) = \sum_{x \in \Lambda} z^{|x|_1}$, defined
using real exponentiation `Real.rpow` for $z \ge 0$. -/
noncomputable def nuFunction {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (z : ℝ) : ℝ :=
  ∑' x : Λ, z ^ l1Norm (x : EuclideanSpace ℝ (Fin n))

@[simp]
theorem nuFunction_apply {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (z : ℝ) :
    nuFunction Λ z = ∑' x : Λ, z ^ l1Norm (x : EuclideanSpace ℝ (Fin n)) := by
  unfold nuFunction
  rfl

/-- The lattice $\nu$-function using natural-number powers of floored coordinate magnitudes,
which agrees with `nuFunction` for integer lattices when $z \ge 0$ and remains valid for
negative real parameters $z < 0$. -/
noncomputable def intNuFunction {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (z : ℝ) : ℝ :=
  ∑' x : Λ, z ^ (∑ i : Fin n, ⌊|((x : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs

@[simp]
theorem intNuFunction_apply {n : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (z : ℝ) :
    intNuFunction Λ z =
      ∑' x : Λ, z ^ (∑ i : Fin n, ⌊|((x : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs := by
  unfold intNuFunction
  rfl

/-- The $\mathbb{Z}$-linear embedding of $\mathbb{Q}^n$ into `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def ratToEuclidean (n : ℕ) : (Fin n → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (x i : ℝ))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Helper embedding of an integer tuple `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def intVecToEuclidean {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (z i : ℝ))

@[simp]
private theorem intVecToEuclidean_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToEuclidean z i = (z i : ℝ) :=
  rfl

private theorem intVecToEuclidean_injective {n : ℕ} :
    Function.Injective (intVecToEuclidean (n := n)) := by
  intro z w h
  ext i
  exact Int.cast_injective (congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) h) i)

/-- The Construction $A_k(C)$ lattice in $\mathbb{R}^n$ associated with a linear code
$C \subseteq \mathbb{Z}_k^n$: the set of integer vectors $x \in \mathbb{Z}^n$ whose coordinatewise
reduction modulo $k$ belongs to $C$. -/
noncomputable def constructionALattice (k : ℕ) {n : ℕ}
    (C : Submodule (ZMod k) (Fin n → ZMod k)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.ConstructionA.lattice k C.toAddSubgroup).map (ratToEuclidean n)

/-- Membership characterization for `constructionALattice k C`. -/
theorem mem_constructionALattice {k n : ℕ} {C : Submodule (ZMod k) (Fin n → ZMod k)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice k C ↔
      ∃ z : Fin n → ℤ, (fun i ↦ (z i : ZMod k)) ∈ C ∧
        x = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (z i : ℝ)) := by
  simp only [constructionALattice, Submodule.mem_map, TauCeti.ConstructionA.mem_lattice,
    Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨q, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ext i; simp [ratToEuclidean]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun i ↦ (z i : ℚ), ⟨z, hz, rfl⟩, by ext i; simp [ratToEuclidean]⟩

/-- An integer vector lies in `constructionALattice k C` iff its modulo-$k$ reduction lies in
`C`. -/
theorem intCast_mem_constructionALattice {k n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    (z : Fin n → ℤ) :
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (z i : ℝ)) ∈ constructionALattice k C ↔
      (fun i ↦ (z i : ZMod k)) ∈ C := by
  rw [mem_constructionALattice]
  exact ⟨fun ⟨w, hw, h⟩ ↦ by simpa [intVecToEuclidean_injective h.symm] using hw,
    fun h ↦ ⟨z, h, rfl⟩⟩

private theorem intVecToEuclidean_mem_constructionALattice {k n : ℕ}
    (C : Submodule (ZMod k) (Fin n → ZMod k)) (z : Fin n → ℤ) :
    intVecToEuclidean z ∈ constructionALattice k C ↔ (fun i ↦ (z i : ZMod k)) ∈ C :=
  intCast_mem_constructionALattice C z

/-- Inclusion between Construction $A_k$ lattices corresponds to inclusion of codes. -/
theorem constructionALattice_le_constructionALattice_iff {k n : ℕ} [NeZero k]
    {C D : Submodule (ZMod k) (Fin n → ZMod k)} :
    constructionALattice k C ≤ constructionALattice k D ↔ C ≤ D := by
  constructor
  · intro h c hc
    have hmod : (fun i : Fin n ↦ (((c i).val : ℤ) : ZMod k)) = c := by
      ext i; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmem := (intVecToEuclidean_mem_constructionALattice D (fun i ↦ (c i).val)).mp
      (h ((intVecToEuclidean_mem_constructionALattice C _).mpr (by rwa [hmod])))
    rwa [hmod] at hmem
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := mem_constructionALattice.mp hx
    exact (intCast_mem_constructionALattice D z).mpr (h hz)

/-- The Construction $A_k$ lattice of the full code `⊤` is the standard integer lattice
spanned by `EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem constructionALattice_top_eq_span_basisFun (k n : ℕ) :
    constructionALattice k (⊤ : Submodule (ZMod k) (Fin n → ZMod k)) =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  ext x
  rw [mem_constructionALattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, -, rfl⟩
    exact ⟨z, by ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, Submodule.mem_top, by ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]⟩

instance instDiscreteTopologyConstructionALattice (k : ℕ) {n : ℕ}
    (C : Submodule (ZMod k) (Fin n → ZMod k)) :
    DiscreteTopology (constructionALattice k C) := by
  refine ZLattice.discreteTopology_of_norm_sq_mem_int_mul zero_lt_one fun x hx ↦ ?_
  obtain ⟨z, -, rfl⟩ := mem_constructionALattice.mp hx
  refine ⟨∑ i : Fin n, z i ^ 2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

instance instIsZLatticeConstructionALattice (k : ℕ) [NeZero k] {n : ℕ}
    (C : Submodule (ZMod k) (Fin n → ZMod k)) :
    IsZLattice ℝ (constructionALattice k C) where
  span_top := by
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    let vk : Fin n → ℤ := Pi.single (M := fun _ : Fin n ↦ ℤ) i (k : ℤ)
    have hmem : intVecToEuclidean vk ∈ constructionALattice k C := by
      rw [intVecToEuclidean_mem_constructionALattice]
      have h0 : (fun j : Fin n ↦ ((vk j : ℤ) : ZMod k)) = 0 := by
        ext j; by_cases hji : j = i <;> simp [vk, hji]
      exact h0 ▸ C.zero_mem
    have hvec : intVecToEuclidean vk =
        (k : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i := by
      ext j; by_cases hji : j = i <;> simp [vk, hji, EuclideanSpace.basisFun_apply]
    have hspan : (k : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i ∈
        Submodule.span ℝ (constructionALattice k C : Set (EuclideanSpace ℝ (Fin n))) :=
      hvec ▸ Submodule.subset_span hmem
    simpa [hk] using
      (Submodule.span ℝ (constructionALattice k C : Set (EuclideanSpace ℝ (Fin n)))).smul_mem
        (k : ℝ)⁻¹ hspan

/-- On `constructionALattice k C`, `nuFunction` agrees with `intNuFunction` for every real
parameter `z : ℝ`. -/
theorem nuFunction_constructionALattice_eq_intNuFunction {k n : ℕ}
    (C : Submodule (ZMod k) (Fin n → ZMod k)) (z : ℝ) :
    nuFunction (constructionALattice k C) z = intNuFunction (constructionALattice k C) z := by
  simp only [nuFunction_apply, intNuFunction_apply]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨w, -, hw⟩ := mem_constructionALattice.mp x.2
  have hcoord : ∀ i : Fin n, |((x : EuclideanSpace ℝ (Fin n)) i)| = ((w i).natAbs : ℝ) := by
    intro i
    have hxi : (x : EuclideanSpace ℝ (Fin n)) i = (w i : ℝ) := by
      simpa using congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) hw) i
    rw [hxi, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsum_floor :
      (∑ i : Fin n, ⌊|((x : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs = ∑ i : Fin n, (w i).natAbs := by
    simp_rw [hcoord, Int.floor_natCast]
    norm_cast
  rw [show l1Norm (x : EuclideanSpace ℝ (Fin n)) =
      ((∑ i : Fin n, ⌊|((x : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs : ℝ) by
    rw [hsum_floor, Nat.cast_sum]; simp only [l1Norm_apply, hcoord], Real.rpow_natCast]

end LatticeDefs

section HyperbolicIdentities

private lemma tanh_eq_exp_two (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  have htwo : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [Real.tanh_eq, Real.exp_neg, htwo]
  field_simp [Real.exp_ne_zero x]

private lemma three_tanh_div_eight_sub_five_tanh (x : ℝ) :
    3 * Real.tanh x / (8 - 5 * Real.tanh x) =
      (3 * Real.exp (2 * x) - 3) / (3 * Real.exp (2 * x) + 13) := by
  rw [tanh_eq_exp_two]
  have hpos := Real.exp_pos (2 * x)
  have hd1 : Real.exp (2 * x) + 1 ≠ 0 := by linarith
  have hd0 : 8 - 5 * ((Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1)) ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (Real.exp (2 * x) + 1)) h0
    field_simp [hd1] at hmul
    linarith
  rw [div_eq_div_iff hd0 (by linarith)]
  field_simp [hd1]
  ring

private lemma alpha_beta_poly_iff (α β : ℝ) :
    Real.exp (-2 * β) = 3 * Real.tanh α / (8 - 5 * Real.tanh α) ↔
      3 * Real.exp (2 * α) * Real.exp (2 * β) -
        3 * Real.exp (2 * α) - 3 * Real.exp (2 * β) - 13 = 0 := by
  rw [three_tanh_div_eight_sub_five_tanh, show (-2 * β : ℝ) = -(2 * β) by ring, Real.exp_neg,
    inv_eq_iff_eq_inv, inv_div]
  have hu := Real.exp_pos (2 * α)
  have hv := Real.exp_pos (2 * β)
  constructor
  · intro h
    have hne : 3 * Real.exp (2 * α) - 3 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h; linarith
    linarith [(eq_div_iff hne).mp h]
  · intro h
    have hne : 3 * Real.exp (2 * α) - 3 ≠ 0 := fun h0 ↦ by
      have : Real.exp (2 * α) = 1 := by linarith
      rw [this] at h; linarith
    rw [eq_div_iff hne]
    linarith

/-- Property (Section 1.2): symmetry of the parameter relation
$e^{-2\beta} = 3\tanh(\alpha)/(8 - 5\tanh(\alpha))$ between $\alpha$ and $\beta$. -/
theorem alpha_beta_symmetry (α β : ℝ) :
    Real.exp (-2 * β) = 3 * Real.tanh α / (8 - 5 * Real.tanh α) ↔
      Real.exp (-2 * α) = 3 * Real.tanh β / (8 - 5 * Real.tanh β) := by
  rw [alpha_beta_poly_iff α β, alpha_beta_poly_iff β α]
  constructor <;> intro h <;> linarith

private lemma pos_of_alpha_beta_rel {α β : ℝ}
    (hrel : Real.exp (-2 * β) = 3 * Real.tanh α / (8 - 5 * Real.tanh α)) :
    0 < α ∧ 0 < β := by
  have hpoly := (alpha_beta_poly_iff α β).mp hrel
  have hu := Real.exp_pos (2 * α)
  have hv := Real.exp_pos (2 * β)
  exact ⟨by linarith [Real.one_lt_exp_iff.mp (by nlinarith : 1 < Real.exp (2 * α))],
    by linarith [Real.one_lt_exp_iff.mp (by nlinarith : 1 < Real.exp (2 * β))]⟩

private lemma tanh_half_rat_eq (α : ℝ) :
    Real.tanh (α / 2) / (1 - Real.tanh (α / 2) + Real.tanh (α / 2) ^ 2) =
      Real.tanh α / (2 - Real.tanh α) := by
  have h1 : Real.tanh (α / 2) = (Real.exp α - 1) / (Real.exp α + 1) := by
    simpa [show 2 * (α / 2) = α by ring] using tanh_eq_exp_two (α / 2)
  have hsq : Real.exp (2 * α) = Real.exp α ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [h1, tanh_eq_exp_two α, hsq]
  have hu := Real.exp_pos α
  field_simp
  ring

private lemma tanh_div_two_sub_tanh_eq (x : ℝ) :
    Real.tanh x / (2 - Real.tanh x) = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 3) := by
  rw [tanh_eq_exp_two]
  have hd : Real.exp (2 * x) + 1 ≠ 0 := by linarith [Real.exp_pos (2 * x)]
  have hden : 2 - (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) =
      (Real.exp (2 * x) + 3) / (Real.exp (2 * x) + 1) := by field_simp [hd]; ring
  rw [hden, div_div_div_cancel_right₀ hd]

private lemma macWilliams_arg_of_alpha_beta_rel {α β : ℝ}
    (hrel : Real.exp (-2 * β) = 3 * Real.tanh α / (8 - 5 * Real.tanh α)) :
    let z := Real.tanh β / (2 - Real.tanh β)
    (1 - z) / (1 + 2 * z) = Real.tanh α / (2 - Real.tanh α) := by
  dsimp only
  have hpoly := (alpha_beta_poly_iff α β).mp hrel
  rw [tanh_div_two_sub_tanh_eq α, tanh_div_two_sub_tanh_eq β]
  have hu := Real.exp_pos (2 * α)
  have hv := Real.exp_pos (2 * β)
  have hd : Real.exp (2 * β) + 3 ≠ 0 := by linarith
  have hden : 1 + 2 * ((Real.exp (2 * β) - 1) / (Real.exp (2 * β) + 3)) ≠ 0 := by
    have : 1 + 2 * ((Real.exp (2 * β) - 1) / (Real.exp (2 * β) + 3)) =
        (3 * Real.exp (2 * β) + 1) / (Real.exp (2 * β) + 3) := by field_simp [hd]; ring
    rw [this]; exact div_ne_zero (by linarith) hd
  rw [div_eq_div_iff hden (by linarith)]
  field_simp [hd]
  ring_nf at hpoly ⊢
  linear_combination -hpoly

private lemma beta_factor_simplify (β : ℝ) :
    ((1 + Real.tanh (β / 2) ^ 3) / (1 - Real.tanh (β / 2) ^ 3)) *
        (1 + 2 * (Real.tanh β / (2 - Real.tanh β))) =
      (1 + Real.tanh (β / 2)) / (1 - Real.tanh (β / 2)) := by
  have h1 : Real.tanh (β / 2) = (Real.exp β - 1) / (Real.exp β + 1) := by
    simpa [show 2 * (β / 2) = β by ring] using tanh_eq_exp_two (β / 2)
  rw [h1, tanh_div_two_sub_tanh_eq β,
    show Real.exp (2 * β) = Real.exp β ^ 2 by rw [two_mul, Real.exp_add, sq]]
  set t := Real.exp β
  have ht : 0 < t := Real.exp_pos β
  have hd1 : t + 1 ≠ 0 := by linarith
  have hlt : (t - 1) / (t + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have habs : |(t - 1) / (t + 1)| < 1 :=
    abs_lt.mpr ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), hlt⟩
  have hpow3 : ((t - 1) / (t + 1)) ^ 3 < 1 :=
    (abs_lt.mp (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) habs (by decide))).2
  rw [show 1 + 2 * ((t ^ 2 - 1) / (t ^ 2 + 3)) = (3 * t ^ 2 + 1) / (t ^ 2 + 3) by
      field_simp [show t ^ 2 + 3 ≠ 0 by nlinarith]; ring,
    div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (sub_ne_zero.mpr hpow3.ne') (by nlinarith)) (sub_ne_zero.mpr hlt.ne')]
  field_simp [hd1]
  ring

end HyperbolicIdentities

section LemmasAndTheorem

/-- Lemma 3.1: For any lattice $L \subseteq \mathbb{R}^n$ and parameter $z \ge 0$,
$\nu_{3L}(z) = \nu_L(z^3)$. -/
theorem nuFunction_three_smul {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {z : ℝ} (hz : 0 ≤ z) :
    nuFunction ((3 : ℝ) • L) z = nuFunction L (z ^ (3 : ℝ)) := by
  let e : L ≃ ↥((3 : ℝ) • L) :=
    { toFun := fun y ↦ ⟨(3 : ℝ) • (y : EuclideanSpace ℝ (Fin n)),
        Submodule.smul_mem_pointwise_smul y.1 3 L y.2⟩
      invFun := fun x ↦ ⟨(3 : ℝ)⁻¹ • (x : EuclideanSpace ℝ (Fin n)), by
        obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.2
        simpa [← hxy] using hy⟩
      left_inv := fun y ↦ Subtype.ext (inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0) y.1)
      right_inv := fun x ↦ Subtype.ext (smul_inv_smul₀ (by norm_num : (3 : ℝ) ≠ 0) x.1) }
  simp only [nuFunction_apply]
  rw [← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  have hl1 : l1Norm ((e y : EuclideanSpace ℝ (Fin n))) =
      3 * l1Norm (y : EuclideanSpace ℝ (Fin n)) := by
    change l1Norm ((3 : ℝ) • (y : EuclideanSpace ℝ (Fin n))) = _
    rw [l1Norm_smul]; norm_num
  rw [hl1, Real.rpow_mul hz]

/-- Natural-power form of Lemma 3.1: $\nu_{3L}(z) = \nu_L(z^3)$ for $z \ge 0$. -/
theorem nuFunction_three_smul_nat {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {z : ℝ} (hz : 0 ≤ z) :
    nuFunction ((3 : ℝ) • L) z = nuFunction L (z ^ (3 : ℕ)) := by
  rw [nuFunction_three_smul L hz, ← Real.rpow_natCast]
  norm_num

/-- Lemma 3.2: For any ternary linear code $C \subseteq \mathbb{Z}_3^n$, the dual lattice of
$A_3(C)$ satisfies $A_3(C)^* = \frac{1}{3} A_3(C^{\perp})$. -/
theorem dual_constructionALattice_three {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    ZLattice.dual (constructionALattice 3 C) =
      ((1 / 3 : ℝ) • constructionALattice 3 C.euclideanDual) := by
  ext x
  rw [ZLattice.mem_dual, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    have hcoord : ∀ i : Fin n, ∃ m : ℤ, (3 : ℝ) * x i = (m : ℝ) := by
      intro i
      let ei : Fin n → ℤ := Pi.single (M := fun _ : Fin n ↦ ℤ) i 3
      have hmem : intVecToEuclidean ei ∈ constructionALattice 3 C := by
        rw [intVecToEuclidean_mem_constructionALattice]
        have h0 : (fun j : Fin n ↦ ((ei j : ℤ) : ZMod 3)) = 0 := by
          ext j; by_cases hji : j = i
          · simp only [Pi.zero_apply, ei, hji, Pi.single_eq_same]; decide
          · simp [ei, hji]
        exact h0 ▸ C.zero_mem
      obtain ⟨m, hm⟩ := hx _ hmem
      have hinner : inner ℝ x (intVecToEuclidean ei) = (3 : ℝ) * x i := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i]
        · simp [ei]
        · exact fun j _ hji ↦ by simp [ei, hji]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      exact ⟨m, by linarith⟩
    choose w hw using hcoord
    refine ⟨intVecToEuclidean w, ?_, ?_⟩
    · rw [intVecToEuclidean_mem_constructionALattice, Submodule.mem_euclideanDual]
      intro c hc
      let z : Fin n → ℤ := fun i ↦ (c i).val
      have hzC : (fun i ↦ (z i : ZMod 3)) ∈ C := by convert hc using 1; ext i; simp [z]
      obtain ⟨m, hm⟩ :=
        hx (intVecToEuclidean z) ((intVecToEuclidean_mem_constructionALattice C z).mpr hzC)
      have hinner : inner ℝ x (intVecToEuclidean z) = ∑ i : Fin n, x i * (z i : ℝ) := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      have hsum_real : ((∑ i : Fin n, w i * z i : ℤ) : ℝ) = ((3 * m : ℤ) : ℝ) := by
        push_cast
        have h1 : ∑ i : Fin n, (w i : ℝ) * (z i : ℝ) = (3 : ℝ) * ∑ i : Fin n, x i * (z i : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hw i]; ring
        linarith
      have hsum_int : ∑ i : Fin n, w i * z i = 3 * m := Int.cast_injective hsum_real
      have hdot : c ⬝ᵥ (fun i ↦ (w i : ZMod 3)) = ((∑ i : Fin n, w i * z i : ℤ) : ZMod 3) := by
        simp only [dotProduct, Int.cast_sum, Int.cast_mul, z]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hdot, hsum_int, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul]
    · ext i; simp only [PiLp.smul_apply, smul_eq_mul, intVecToEuclidean_apply]; linarith [hw i]
  · rintro ⟨y, hy, rfl⟩ v hv
    obtain ⟨w, hw, rfl⟩ := mem_constructionALattice.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_constructionALattice.mp hv
    have hmod : ((∑ i : Fin n, w i * z i : ℤ) : ZMod 3) = 0 := by
      simpa [dotProduct, mul_comm] using (Submodule.mem_euclideanDual.mp hw) _ hz
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod
    refine ⟨m, ?_⟩
    rw [PiLp.inner_apply]
    have hsum : ∑ i : Fin n,
        inner ℝ (((1 / 3 : ℝ) • (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (w j : ℝ))) i)
          ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (z j : ℝ)) i) =
        (1 / 3 : ℝ) * ((∑ i : Fin n, w i * z i : ℤ) : ℝ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, Real.inner_apply]
      change (1 / 3 : ℝ) * (w i : ℝ) * (z i : ℝ) = 1 / 3 * ((w i : ℝ) * (z i : ℝ))
      ring
    rw [hsum, hm]; push_cast; ring

private lemma summable_norm_oneDimZMod3 {z : ℝ} (hz : |z| < 1) (c : ZMod 3) :
    Summable fun m : ℤ ↦ ‖z ^ ((c.val : ℤ) + 3 * m).natAbs‖ := by
  have hz3 : ‖z ^ 3‖ < 1 := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
  have hgeom : Summable fun k : ℕ ↦ (|z| ^ 3) ^ k := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_norm_lt_one hz3
  rw [summable_int_iff_summable_nat_and_neg]
  have hc : c.val < 3 := ZMod.val_lt c
  constructor
  · refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, ← pow_mul]
    exact pow_le_pow_of_le_one (abs_nonneg z) hz.le (by omega)
  · rw [← summable_nat_add_iff 1]
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, ← pow_mul,
      show ((c.val : ℤ) + 3 * -((j + 1 : ℕ) : ℤ)).natAbs = 3 * (j + 1) - c.val by omega]
    exact pow_le_pow_of_le_one (abs_nonneg z) hz.le (by omega)

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (Int.negSucc k) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f]
  exact Summable.tsum_sum (hf.comp_injective Nat.cast_injective)
    (hf.comp_injective fun _ _ h ↦ Int.negSucc.inj h)

private lemma tsum_zpow_zmod3_eq {z : ℝ} (hz : |z| < 1) (c : ZMod 3) :
    (∑' m : ℤ, z ^ ((c.val : ℤ) + 3 * m).natAbs) =
      by classical exact
        if c = 0 then (1 + z ^ 3) / (1 - z ^ 3) else (z + z ^ 2) / (1 - z ^ 3) := by
  classical
  have hz3 : ‖z ^ 3‖ < 1 := by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
  have hd : 1 - z ^ 3 ≠ 0 := fun h0 ↦ by
    have : z ^ 3 = 1 := by linarith
    rw [this, norm_one] at hz3; linarith
  have hsplit : ∀ a b : ℕ,
      (∀ k : ℕ, ((c.val : ℤ) + 3 * (k : ℤ)).natAbs = a + 3 * k) →
      (∀ k : ℕ, ((c.val : ℤ) + 3 * (Int.negSucc k)).natAbs = b + 3 * k) →
      (∑' m : ℤ, z ^ ((c.val : ℤ) + 3 * m).natAbs) = (z ^ a + z ^ b) / (1 - z ^ 3) := by
    intro a b ha hb
    rw [tsum_int_split (summable_norm_oneDimZMod3 hz c).of_norm]
    have hpos : ∑' k : ℕ, z ^ ((c.val : ℤ) + 3 * (k : ℤ)).natAbs = z ^ a * (1 - z ^ 3)⁻¹ := by
      simp_rw [ha, pow_add, pow_mul, tsum_mul_left, tsum_geometric_of_norm_lt_one hz3]
    have hneg : ∑' k : ℕ, z ^ ((c.val : ℤ) + 3 * (Int.negSucc k)).natAbs =
        z ^ b * (1 - z ^ 3)⁻¹ := by
      simp_rw [hb, pow_add, pow_mul, tsum_mul_left, tsum_geometric_of_norm_lt_one hz3]
    rw [hpos, hneg]; field_simp [hd]
  have hcv : c.val < 3 := ZMod.val_lt c
  split_ifs with h0
  · have hv : c.val = 0 := by simp [h0]
    rw [hsplit 0 3 (fun _ ↦ by omega) (fun _ ↦ by omega), pow_zero]
  · have hv0 : c.val ≠ 0 := by simpa [ZMod.val_eq_zero] using h0
    rcases (by omega : c.val = 1 ∨ c.val = 2) with hv | hv
    · rw [hsplit 1 2 (fun _ ↦ by omega) (fun _ ↦ by omega), pow_one]
    · rw [hsplit 2 1 (fun _ ↦ by omega) (fun _ ↦ by omega), pow_one, add_comm]

/-- Bijection between `C × (Fin n → ℤ)` and `constructionALattice 3 C` via
`(c, m) ↦ (c.val + 3 * m)`. -/
private noncomputable def constructionALatticeThreeEquiv {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    C × (Fin n → ℤ) ≃ constructionALattice 3 C where
  toFun p := ⟨intVecToEuclidean (fun i ↦ ((p.1.1 i).val : ℤ) + 3 * p.2 i), by
    rw [intVecToEuclidean_mem_constructionALattice]
    convert p.1.2 using 1
    ext i; simp [show (3 : ZMod 3) = 0 from rfl]⟩
  invFun x :=
    let w := Classical.choose (mem_constructionALattice.mp x.2)
    have hw := Classical.choose_spec (mem_constructionALattice.mp x.2)
    ⟨⟨fun i ↦ (w i : ZMod 3), hw.1⟩, fun i ↦ w i / 3⟩
  left_inv p := by
    let x := intVecToEuclidean (fun i ↦ ((p.1.1 i).val : ℤ) + 3 * p.2 i)
    have hx : x ∈ constructionALattice 3 C :=
      (intVecToEuclidean_mem_constructionALattice C _).mpr <| by
        convert p.1.2 using 1; ext i; simp [show (3 : ZMod 3) = 0 from rfl]
    have hweq : Classical.choose (mem_constructionALattice.mp hx) =
        fun j ↦ ((p.1.1 j).val : ℤ) + 3 * p.2 j :=
      intVecToEuclidean_injective (Classical.choose_spec (mem_constructionALattice.mp hx)).2.symm
    ext i
    · dsimp only; rw [hweq]; simp [show (3 : ZMod 3) = 0 from rfl]
    · have hi := congrFun hweq i
      dsimp only at hi ⊢
      have hval : (p.1.1 i).val < 3 := ZMod.val_lt _
      omega
  right_inv x := by
    apply Subtype.ext
    set w := Classical.choose (mem_constructionALattice.mp x.2)
    have hw := Classical.choose_spec (mem_constructionALattice.mp x.2)
    have hfun : (fun i : Fin n ↦ ((w i : ZMod 3).val : ℤ) + 3 * (w i / 3)) = w := by
      ext i; rw [ZMod.val_intCast]; exact Int.emod_add_mul_ediv (w i) 3
    dsimp only; rw [hfun]; exact hw.2.symm

private lemma intNuFunction_constructionALattice_three_of_abs_lt_one {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) {z : ℝ} (hz : |z| < 1) :
    intNuFunction (constructionALattice 3 C) z =
      ((1 + z ^ 3) / (1 - z ^ 3)) ^ n * hammingWeightEnum 3 C (z / (1 - z + z ^ 2)) := by
  classical
  let e := constructionALatticeThreeEquiv C
  rw [intNuFunction_apply, ← e.tsum_eq]
  have hterm : ∀ p : C × (Fin n → ℤ),
      z ^ (∑ i : Fin n, ⌊|((e p : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs =
        ∏ i : Fin n, z ^ (((p.1.1 i).val : ℤ) + 3 * p.2 i).natAbs := by
    intro p
    have hcoord : ∀ i : Fin n,
        ⌊|((e p : EuclideanSpace ℝ (Fin n)) i)|⌋ =
          ((((p.1.1 i).val : ℤ) + 3 * p.2 i).natAbs : ℤ) := fun i ↦ by
      have h1 : |((e p : EuclideanSpace ℝ (Fin n)) i)| =
          ((((p.1.1 i).val : ℤ) + 3 * p.2 i).natAbs : ℝ) := by
        simp only [e, constructionALatticeThreeEquiv, Equiv.coe_fn_mk, intVecToEuclidean_apply]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]; exact Int.floor_natCast _
    have hsum : (∑ i : Fin n, ⌊|((e p : EuclideanSpace ℝ (Fin n)) i)|⌋).natAbs =
        ∑ i : Fin n, (((p.1.1 i).val : ℤ) + 3 * p.2 i).natAbs := by
      simp_rw [hcoord]; norm_cast
    rw [hsum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have hsummable_inner : ∀ c : C,
      Summable fun m : Fin n → ℤ ↦ ∏ i : Fin n, z ^ (((c.1 i).val : ℤ) + 3 * m i).natAbs :=
    fun c ↦ (TauCeti.summable_norm_prod_of_summable_norm
      (f := fun (i : Fin n) (m_i : ℤ) ↦ z ^ (((c.1 i).val : ℤ) + 3 * m_i).natAbs)
      (fun i ↦ summable_norm_oneDimZMod3 hz (c.1 i))).of_norm
  have hsummable_norm :
      Summable fun p : C × (Fin n → ℤ) ↦
        ‖∏ i : Fin n, z ^ (((p.1.1 i).val : ℤ) + 3 * p.2 i).natAbs‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun c ↦ TauCeti.summable_norm_prod_of_summable_norm
      (f := fun (i : Fin n) (m_i : ℤ) ↦ z ^ (((c.1 i).val : ℤ) + 3 * m_i).natAbs)
      (fun i ↦ summable_norm_oneDimZMod3 hz (c.1 i)),
      (hasSum_fintype fun c : C ↦
        ∑' m : Fin n → ℤ, ‖∏ i : Fin n, z ^ (((c.1 i).val : ℤ) + 3 * m i).natAbs‖).summable⟩
  rw [hsummable_norm.of_norm.tsum_prod' hsummable_inner,
    tsum_fintype, hammingWeightEnum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← TauCeti.prod_tsum_of_summable_norm
      (f := fun (i : Fin n) (m_i : ℤ) ↦ z ^ (((c.1 i).val : ℤ) + 3 * m_i).natAbs)
      (fun i ↦ summable_norm_oneDimZMod3 hz (c.1 i)),
    Finset.prod_congr rfl fun i _ ↦ tsum_zpow_zmod3_eq hz (c.1 i),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ ¬c.1 i = 0).card = hammingNorm c.1 := by
    simp [hammingNorm]
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ c.1 i = 0).card = n - hammingNorm c.1 := by
    have htot := Finset.card_filter_add_card_filter_not (p := fun i : Fin n ↦ c.1 i = 0)
      (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
  have hw_le : hammingNorm c.1 ≤ n := by simpa using hammingNorm_le_card_fintype (x := c.1)
  have hz3 : |z ^ 3| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
  have h1 : 1 - z ^ 3 ≠ 0 := fun h0 ↦ by linarith [(abs_lt.mp hz3).2]
  have h2 : 1 - z + z ^ 2 ≠ 0 := by linarith [(abs_lt.mp hz).2, sq_nonneg z]
  have hratio : (z + z ^ 2) / (1 - z ^ 3) =
      ((1 + z ^ 3) / (1 - z ^ 3)) * (z / (1 - z + z ^ 2)) := by
    rw [div_mul_div_comm, div_eq_div_iff h1 (mul_ne_zero h1 h2)]; ring
  rw [hcard_eq, hcard_ne, hratio, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hw_le]

/-- Helper form of Lemma 3.3 using `intNuFunction` for arbitrary real parameters $\alpha$. -/
theorem intNuFunction_constructionALattice_three {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (α : ℝ) :
    intNuFunction (constructionALattice 3 C) (Real.tanh (α / 2)) =
      ((1 + Real.tanh (α / 2) ^ 3) / (1 - Real.tanh (α / 2) ^ 3)) ^ n *
        hammingWeightEnum 3 C (Real.tanh α / (2 - Real.tanh α)) := by
  rw [intNuFunction_constructionALattice_three_of_abs_lt_one C (Real.abs_tanh_lt_one (α / 2)),
    tanh_half_rat_eq]

/-- Lemma 3.3: For any ternary linear code $C \subseteq \mathbb{Z}_3^n$ and any real parameter
$\alpha \in \mathbb{R}$,
$\nu_{A_3(C)}(\tanh(\alpha/2)) = \left(\frac{1 + \tanh^3(\alpha/2)}{1 - \tanh^3(\alpha/2)}\right)^n
W_C\left(\frac{\tanh \alpha}{2 - \tanh \alpha}\right)$. -/
theorem nuFunction_constructionALattice_three {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (α : ℝ) :
    nuFunction (constructionALattice 3 C) (Real.tanh (α / 2)) =
      ((1 + Real.tanh (α / 2) ^ 3) / (1 - Real.tanh (α / 2) ^ 3)) ^ n *
        hammingWeightEnum 3 C (Real.tanh α / (2 - Real.tanh α)) := by
  rw [nuFunction_constructionALattice_eq_intNuFunction C,
    intNuFunction_constructionALattice_three C α]

/-- Lemma 3.4: For any ternary linear code $C \subseteq \mathbb{Z}_3^n$,
$|C|\det(A_3(C)) = 3^n$. -/
theorem card_mul_covolume_constructionALattice_three {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    (Nat.card C : ℝ) * ZLattice.covolume (constructionALattice 3 C) = (3 : ℝ) ^ n := by
  let Λ := constructionALattice 3 C
  let Λ₀ := constructionALattice 3 (⊤ : Submodule (ZMod 3) (Fin n → ZMod 3))
  have hcov0 : ZLattice.covolume Λ₀ = 1 := by
    have hfd : MeasureTheory.IsAddFundamentalDomain Λ₀
        (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        MeasureTheory.volume := by
      rw [show Λ₀ = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) from
        constructionALattice_top_eq_span_basisFun 3 n]
      exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        MeasureTheory.volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ₀ MeasureTheory.volume hfd,
      (EuclideanSpace.basisFun (Fin n) ℝ).volume_real_fundamentalDomain]
  have hcov_rel : ZLattice.covolume Λ = (Λ.toAddSubgroup.relIndex Λ₀.toAddSubgroup : ℝ) := by
    have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' Λ Λ₀
      (constructionALattice_le_constructionALattice_iff.mpr le_top)
    rwa [hcov0, div_one] at hdiv
  let e : (Fin n → ℤ) ≃+ Λ₀.toAddSubgroup :=
    { toFun := fun z ↦
        ⟨intVecToEuclidean z,
          (intVecToEuclidean_mem_constructionALattice ⊤ z).mpr Submodule.mem_top⟩
      invFun := fun x i ↦ ⌊(x : EuclideanSpace ℝ (Fin n)) i⌋
      left_inv := fun z ↦ funext fun i ↦ Int.floor_intCast (z i)
      right_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨z, -, hz⟩ := mem_constructionALattice.mp x.2
        have hfun : (fun i : Fin n ↦ ⌊(x : EuclideanSpace ℝ (Fin n)) i⌋) = z := by
          ext i
          have hxi : (x : EuclideanSpace ℝ (Fin n)) i = (z i : ℝ) := by
            simpa using congrFun (congrArg (WithLp.equiv 2 (Fin n → ℝ)) hz) i
          rw [hxi, Int.floor_intCast]
        dsimp only; rw [hfun]; exact hz.symm
      map_add' := fun _ _ ↦ Subtype.ext (by ext i; simp) }
  let σ : (Fin n → ℤ) →+ (Fin n → ZMod 3) := (Int.castAddHom (ZMod 3)).compLeft (Fin n)
  have hcomap : (Λ.toAddSubgroup.addSubgroupOf Λ₀.toAddSubgroup).comap e.toAddMonoidHom =
      C.toAddSubgroup.comap σ := by
    ext z
    simp only [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_addSubgroupOf,
      Submodule.mem_toAddSubgroup, e, AddEquiv.coe_mk, Equiv.coe_fn_mk, σ]
    exact intVecToEuclidean_mem_constructionALattice C z
  have hrel_idx : Λ.toAddSubgroup.relIndex Λ₀.toAddSubgroup = C.toAddSubgroup.index := by
    rw [AddSubgroup.relIndex,
      ← (Λ.toAddSubgroup.addSubgroupOf Λ₀.toAddSubgroup).index_comap_of_surjective
        (f := e.toAddMonoidHom) e.surjective,
      hcomap, C.toAddSubgroup.index_comap_of_surjective
        (Function.Surjective.piMap fun _ ↦ ZMod.intCast_surjective)]
  have hcard : Nat.card C * C.toAddSubgroup.index = 3 ^ n := by
    simpa [show Nat.card (Fin n → ZMod 3) = 3 ^ n by simp] using
      AddSubgroup.card_mul_index C.toAddSubgroup
  rw [hcov_rel, hrel_idx]; exact_mod_cast hcard

/-- Theorem 4: MacWilliams-type identity for the $\nu$-function over the lattice $\Lambda = A_3(C)$
associated with a ternary linear code $C \subseteq \mathbb{Z}_3^n$:
$$3^n \nu_{\Lambda^*}(\tanh^3(\beta/2)) = \det(\Lambda)\left[\frac{(1+\tanh(\beta/2))
(1-\tanh^3(\alpha/2))}{(1-\tanh(\beta/2))(1+\tanh^3(\alpha/2))}\right]^n
\nu_{\Lambda}(\tanh(\alpha/2))$$
whenever $e^{-2\beta} = \frac{3\tanh(\alpha)}{8 - 5\tanh(\alpha)}$. -/
theorem ternary_lattice_nuFunction_macWilliams {n : ℕ}
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) {α β : ℝ}
    (hrel : Real.exp (-2 * β) = 3 * Real.tanh α / (8 - 5 * Real.tanh α)) :
    let Λ := constructionALattice 3 C
    (3 : ℝ) ^ n * nuFunction (ZLattice.dual Λ) (Real.tanh (β / 2) ^ 3) =
      ZLattice.covolume Λ *
        (((1 + Real.tanh (β / 2)) * (1 - Real.tanh (α / 2) ^ 3)) /
          ((1 - Real.tanh (β / 2)) * (1 + Real.tanh (α / 2) ^ 3))) ^ n *
        nuFunction Λ (Real.tanh (α / 2)) := by
  classical
  dsimp only
  set Λ := constructionALattice 3 C
  obtain ⟨hα_pos, hβ_pos⟩ := pos_of_alpha_beta_rel hrel
  have hα_half_nonneg : 0 ≤ Real.tanh (α / 2) := Real.tanh_nonneg (by linarith)
  have hβ_half_nonneg : 0 ≤ Real.tanh (β / 2) := Real.tanh_nonneg (by linarith)
  have hdual_smul : (3 : ℝ) • ZLattice.dual Λ = constructionALattice 3 C.euclideanDual := by
    rw [dual_constructionALattice_three C, smul_smul]; norm_num
  have hstep1 : nuFunction (ZLattice.dual Λ) (Real.tanh (β / 2) ^ 3) =
      nuFunction (constructionALattice 3 C.euclideanDual) (Real.tanh (β / 2)) := by
    rw [← nuFunction_three_smul_nat (ZLattice.dual Λ) hβ_half_nonneg, hdual_smul]
  have hstep2 : nuFunction (constructionALattice 3 C.euclideanDual) (Real.tanh (β / 2)) =
      ((1 + Real.tanh (β / 2) ^ 3) / (1 - Real.tanh (β / 2) ^ 3)) ^ n *
        hammingWeightEnum 3 C.euclideanDual (Real.tanh β / (2 - Real.tanh β)) :=
    nuFunction_constructionALattice_three C.euclideanDual β
  set zβ := Real.tanh β / (2 - Real.tanh β)
  have h3_sub : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  have hzβ_denom : 1 + (((3 : ℕ) : ℝ) - 1) * zβ ≠ 0 := by
    dsimp only [zβ]
    have hb1 : 2 - Real.tanh β ≠ 0 := by linarith [(abs_lt.mp (Real.abs_tanh_lt_one β)).2]
    have hb2 : 2 + Real.tanh β ≠ 0 := by linarith [(abs_lt.mp (Real.abs_tanh_lt_one β)).1]
    rw [show 1 + (((3 : ℕ) : ℝ) - 1) * (Real.tanh β / (2 - Real.tanh β)) =
      (2 + Real.tanh β) / (2 - Real.tanh β) by field_simp [hb1]; ring]
    exact div_ne_zero hb2 hb1
  have hmac := klemm_affine_macWilliams 3 C (z := zβ) hzβ_denom
  rw [h3_sub, macWilliams_arg_of_alpha_beta_rel hrel] at hmac
  have hstep3 : nuFunction Λ (Real.tanh (α / 2)) =
      ((1 + Real.tanh (α / 2) ^ 3) / (1 - Real.tanh (α / 2) ^ 3)) ^ n *
        hammingWeightEnum 3 C (Real.tanh α / (2 - Real.tanh α)) :=
    nuFunction_constructionALattice_three C α
  have hα_cubed_lt : Real.tanh (α / 2) ^ 3 < 1 :=
    pow_lt_one₀ hα_half_nonneg (Real.tanh_lt_one (α / 2)) (by decide)
  have hW_C : hammingWeightEnum 3 C (Real.tanh α / (2 - Real.tanh α)) =
      ((1 - Real.tanh (α / 2) ^ 3) / (1 + Real.tanh (α / 2) ^ 3)) ^ n *
        nuFunction Λ (Real.tanh (α / 2)) := by
    rw [hstep3, ← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm (1 - Real.tanh (α / 2) ^ 3),
      div_self (mul_ne_zero (by linarith [pow_nonneg hα_half_nonneg 3]) (by linarith)),
      one_pow, one_mul]
  have hcard_ne : (Nat.card C : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcov_eq : (3 : ℝ) ^ n * (Nat.card C : ℝ)⁻¹ = ZLattice.covolume Λ := by
    rw [← card_mul_covolume_constructionALattice_three C, mul_comm (Nat.card C : ℝ),
      mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one]
  rw [hstep1, hstep2, hmac, hW_C]
  have hleft :
      (3 : ℝ) ^ n * (((1 + Real.tanh (β / 2) ^ 3) / (1 - Real.tanh (β / 2) ^ 3)) ^ n *
        ((Nat.card C : ℝ)⁻¹ * (1 + 2 * zβ) ^ n *
          (((1 - Real.tanh (α / 2) ^ 3) / (1 + Real.tanh (α / 2) ^ 3)) ^ n *
            nuFunction Λ (Real.tanh (α / 2))))) =
      ((3 : ℝ) ^ n * (Nat.card C : ℝ)⁻¹) *
        ((((1 + Real.tanh (β / 2) ^ 3) / (1 - Real.tanh (β / 2) ^ 3)) * (1 + 2 * zβ)) *
          ((1 - Real.tanh (α / 2) ^ 3) / (1 + Real.tanh (α / 2) ^ 3))) ^ n *
        nuFunction Λ (Real.tanh (α / 2)) := by
    rw [mul_pow, mul_pow]; ring
  rw [hleft, hcov_eq, beta_factor_simplify β, div_mul_div_comm]

end LemmasAndTheorem

end Papers.arxiv_2504_17589
