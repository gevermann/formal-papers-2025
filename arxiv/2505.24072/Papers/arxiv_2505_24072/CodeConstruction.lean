module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, "Code-based
   $[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$", arXiv:2505.24072,
   https://arxiv.org/abs/2505.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2505_24072.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MacWilliams.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Code-Based $[k,1]$-Avoiders, MacWilliams Identity, and Counting Limitations

This module formalizes Subsection 2.1 and Section 4 of Benedek Kovács, *Code-based
$[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$* (`arXiv:2505.24072`), in Lean with
standard axioms.

## Main declarations

* Weight enumerator evaluation and binary MacWilliams identity:
  `weightEnumeratorEval`, `weightEnumeratorEval_eq_aeval`, `weightEnumeratorEval_eq_sum`,
  `macWilliams_integral`, `macWilliams_identity`.
* Code-based construction, avoider theorem, and affine-code extension:
  `codeBlockFlat`, `isKFlat_codeBlockFlat`, `codeBlockIndicator`, `codeSignature`,
  `codeBasedAvoider`, `ncard_codeBasedAvoider`, `isKTAvoider_codeBasedAvoider`,
  `thm_avoiderFromCode`, `remark_affine_avoiderFromCode`.
* Weight enumerator value counts and MacWilliams limitation:
  `numWeightEnumerators`, `numWeightEnumeratorValues`, `codeBasedSizes`, `macWilliamsLimitConst`,
  `prop_elementaryBound`, `prop_dualBound`, `ncard_codeBasedSizes_le`,
  `isBigO_codeBasedSizes`, `cor_macWilliams_limit`.
* Non-vacuity witness for the zero code of length $2$ at $k = 3$ in $\mathrm{AG}(4, 2)$.

## Source correspondence

* `main.tex`:
  * Section 1 & Subsection 2.1:
    `weightEnumeratorEval`, `macWilliams_integral`, `macWilliams_identity`.
  * Section 4 (`\label{con:codebased}`, Remark 4.2):
    `codeBlockFlat`, `codeBlockIndicator`, `codeSignature`, `codeBasedAvoider`,
    `ncard_codeBasedAvoider`, `isKTAvoider_codeBasedAvoider`, `thm_avoiderFromCode`,
    `remark_affine_avoiderFromCode`.
  * Section 4:
    `numWeightEnumerators`, `numWeightEnumeratorValues`, `codeBasedSizes`,
    `prop_elementaryBound`, `prop_dualBound`, `cor_macWilliams_limit`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_24072

open Finset Set
open scoped BigOperators

/-! ### 1. Weight enumerator evaluation and the binary MacWilliams identity -/

section WeightEnumeratorAndMacWilliams

/-- The bivariate weight enumerator $W_C(x, y) = \sum_{w=0}^{\ell} A_w x^w y^{\ell - w}$ of a
binary code $C \subseteq \mathbb{F}_2^\ell$ evaluated at $(x, y)$ in a commutative semiring $R$.
-/
def weightEnumeratorEval {ℓ : ℕ} {R : Type*} [CommSemiring R]
    (C : Set (Fin ℓ → ZMod 2)) (x y : R) : R :=
  ∑ w ∈ Finset.range (ℓ + 1), (C.weightDistribution w : R) * x ^ w * y ^ (ℓ - w)

/-- Definitional formula for `weightEnumeratorEval`. -/
theorem weightEnumeratorEval_def {ℓ : ℕ} {R : Type*} [CommSemiring R]
    (C : Set (Fin ℓ → ZMod 2)) (x y : R) :
    weightEnumeratorEval C x y =
      ∑ w ∈ Finset.range (ℓ + 1), (C.weightDistribution w : R) * x ^ w * y ^ (ℓ - w) :=
  (rfl)

/-- Evaluating `weightEnumeratorEval C x y` in a commutative ring coincides with evaluating the
canonical weight enumerator polynomial `Set.weightEnumerator C` with swapped variables `![y, x]`. -/
theorem weightEnumeratorEval_eq_aeval {ℓ : ℕ} {R : Type*} [CommRing R]
    (C : Set (Fin ℓ → ZMod 2)) (x y : R) :
    weightEnumeratorEval C x y = MvPolynomial.aeval ![y, x] C.weightEnumerator := by
  rw [weightEnumeratorEval_def, Set.weightEnumerator_def, map_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hC : MvPolynomial.aeval ![y, x] (MvPolynomial.C (C.weightDistribution w : ℤ)) =
      (C.weightDistribution w : R) := by simp
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hC]
  ring

/-- `weightEnumeratorEval C x y` equals the sum of $x^{\mathrm{wt}(c)} y^{\ell - \mathrm{wt}(c)}$
over all codewords $c \in C$. -/
theorem weightEnumeratorEval_eq_sum {ℓ : ℕ} {R : Type*} [CommSemiring R]
    (C : Set (Fin ℓ → ZMod 2)) (x y : R) :
    weightEnumeratorEval C x y =
      ∑ c ∈ C.toFinite.toFinset, x ^ hammingNorm c * y ^ (ℓ - hammingNorm c) := by
  rw [weightEnumeratorEval_def]
  have hmaps : ∀ c ∈ C.toFinite.toFinset, hammingNorm c ∈ Finset.range (ℓ + 1) := by
    intro c _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := c))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
    nsmul_eq_mul]
  have hcard : C.weightDistribution w = #{c ∈ C.toFinite.toFinset | hammingNorm c = w} :=
    Set.weightDistribution_eq_card_filter C.toFinite w
  rw [hcard, mul_assoc]

/-- Division-free binary MacWilliams identity over any commutative ring $R$:
$2^{\dim C} W_{C^\perp}(x, y) = W_C(y - x, y + x)$. -/
theorem macWilliams_integral {ℓ : ℕ} {R : Type*} [CommRing R]
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) (x y : R) :
    (2 : R) ^ Module.finrank (ZMod 2) C *
        weightEnumeratorEval (Submodule.euclideanDual C : Set (Fin ℓ → ZMod 2)) x y =
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) (y - x) (y + x) := by
  have hmac := TauCeti.aeval_macWilliams_identity
    (Submodule.natCard_mul_weightEnumerator_euclideanDual C) y x
  have hcard : Nat.card C = 2 ^ Module.finrank (ZMod 2) C := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod]
  rw [← weightEnumeratorEval_eq_aeval, ← weightEnumeratorEval_eq_aeval] at hmac
  have h2 : (Nat.card (ZMod 2) - 1 : R) = 1 := by
    rw [Nat.card_zmod]
    norm_num
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, h2, one_mul] at hmac
  exact hmac

/-- Binary MacWilliams identity over any characteristic-zero field $K$:
$W_{C^\perp}(x, y) = 2^{-\dim C} W_C(y - x, y + x)$. -/
theorem macWilliams_identity {ℓ : ℕ} {K : Type*} [Field K] [CharZero K]
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) (x y : K) :
    weightEnumeratorEval (Submodule.euclideanDual C : Set (Fin ℓ → ZMod 2)) x y =
      (2 ^ Module.finrank (ZMod 2) C : K)⁻¹ *
        weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) (y - x) (y + x) := by
  have hne : (2 : K) ^ Module.finrank (ZMod 2) C ≠ 0 := pow_ne_zero _ two_ne_zero
  have hmac := macWilliams_integral (R := K) C x y
  rw [← hmac, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end WeightEnumeratorAndMacWilliams

/-! ### 2. Code-based construction and affine-code extension -/

section CodeBasedConstruction

/-- The $i$-th block flat $F_i \subseteq \mathbb{F}_2^{\ell(k-1)}$ consisting of all vectors equal
to $1$ on the $(k-1)$ coordinates of block $i$. -/
def codeBlockFlat {k ℓ : ℕ} (i : Fin ℓ) :
    AffineSubspace (ZMod 2) (Fin (ℓ * (k - 1)) → ZMod 2) where
  carrier :=
    {x | ∀ j : Fin (k - 1),
      x ⟨i.1 * (k - 1) + j.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
          (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k - 1) i.2)⟩ = 1}
  smul_vsub_vadd_mem' := fun r x₁ x₂ x₃ hx₁ hx₂ hx₃ j ↦ by
    have h1 : x₁ ⟨i.1 * (k - 1) + j.1, _⟩ = 1 := hx₁ j
    have h2 : x₂ ⟨i.1 * (k - 1) + j.1, _⟩ = 1 := hx₂ j
    have h3 : x₃ ⟨i.1 * (k - 1) + j.1, _⟩ = 1 := hx₃ j
    simp [vsub_eq_sub, vadd_eq_add, h1, h2, h3]

/-- Definitional carrier formula for `codeBlockFlat`. -/
theorem codeBlockFlat_def {k ℓ : ℕ} (i : Fin ℓ) :
    (codeBlockFlat (k := k) i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) =
      {x | ∀ j : Fin (k - 1),
        x ⟨i.1 * (k - 1) + j.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
            (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k - 1) i.2)⟩ = 1} :=
  (rfl)

/-- Membership characterization for `codeBlockFlat`. -/
@[simp, grind =]
theorem mem_codeBlockFlat_iff {k ℓ : ℕ} (i : Fin ℓ) (x : Fin (ℓ * (k - 1)) → ZMod 2) :
    x ∈ codeBlockFlat (k := k) i ↔
      ∀ j : Fin (k - 1),
        x ⟨i.1 * (k - 1) + j.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
            (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k - 1) i.2)⟩ = 1 :=
  (Iff.rfl)

private lemma zmod2_eq_zero_or_one' : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Exact dimension of `codeBlockFlat i`: it is an $(\ell(k-1) - (k-1))$-flat for all
$k, \ell \in \mathbb{N}$ and $i \in \mathrm{Fin}\,\ell$. -/
theorem isKFlat_codeBlockFlat_exact {k ℓ : ℕ} (i : Fin ℓ) :
    IsKFlat (ℓ * (k - 1) - (k - 1)) (codeBlockFlat (k := k) i) := by
  let x₀ : Fin (ℓ * (k - 1)) → ZMod 2 := fun _ ↦ 1
  have hx₀ : x₀ ∈ codeBlockFlat (k := k) i := fun _ ↦ rfl
  let idx : Fin (k - 1) → Fin (ℓ * (k - 1)) := fun j ↦
    ⟨i.1 * (k - 1) + j.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
        (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k - 1) i.2)⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp only [idx] at hv; omega)
  let S : Finset (Fin (ℓ * (k - 1))) := Finset.univ.image idx
  have hS_card : S.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  have hdir_mem : ∀ v : Fin (ℓ * (k - 1)) → ZMod 2,
      v ∈ (codeBlockFlat (k := k) i).direction ↔ ∀ m ∈ S, v m = 0 := fun v ↦ by
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀, vadd_eq_add, mem_codeBlockFlat_iff]
    constructor
    · intro h m hm
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      have hj := h j
      simp only [Pi.add_apply, x₀] at hj
      rcases zmod2_eq_zero_or_one' (v (idx j)) with h0 | h1
      · exact h0
      · rw [h1] at hj; exact absurd hj (by decide)
    · intro h j
      have hv : v (idx j) = 0 := h (idx j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      change v (idx j) + x₀ (idx j) = 1
      rw [hv]
      rfl
  let e : (codeBlockFlat (k := k) i).direction ≃ₗ[ZMod 2]
      ({m : Fin (ℓ * (k - 1)) // m ∉ S} → ZMod 2) :=
    { toFun := fun v m ↦ v.1 m.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun m ↦ if hm : m ∉ S then g ⟨m, hm⟩ else 0, (hdir_mem _).mpr fun m hm ↦ by simp [hm]⟩
      left_inv := fun v ↦ by
        ext m
        by_cases hm : m ∉ S
        · simp [hm]
        · rw [not_not] at hm
          simp [hm, (hdir_mem v.1).mp v.2 m hm]
      right_inv := fun g ↦ by ext m; simp [m.2] }
  rw [isKFlat_iff]
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe, hS_card]

/-- When $2 \le k$ and $2 \le \ell$, the block flat `codeBlockFlat i` has dimension
$\ell(k-1) - k + 1$. -/
theorem isKFlat_codeBlockFlat {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    IsKFlat (ℓ * (k - 1) - k + 1) (codeBlockFlat (k := k) i) := by
  have hkn : k ≤ ℓ * (k - 1) := by
    calc k ≤ 2 * (k - 1) := by omega
      _ ≤ ℓ * (k - 1) := Nat.mul_le_mul_right (k - 1) hℓ
  have hdim : ℓ * (k - 1) - (k - 1) = ℓ * (k - 1) - k + 1 := by omega
  simpa [hdim] using isKFlat_codeBlockFlat_exact (k := k) i

/-- Indicator function $I_i : \mathbb{F}_2^{\ell(k-1)} \to \mathbb{F}_2$ of the $i$-th block flat.
-/
def codeBlockIndicator {k ℓ : ℕ} (i : Fin ℓ) : (Fin (ℓ * (k - 1)) → ZMod 2) → ZMod 2 :=
  Set.indicator (codeBlockFlat (k := k) i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) 1

/-- Definitional formula for `codeBlockIndicator`. -/
theorem codeBlockIndicator_def {k ℓ : ℕ} (i : Fin ℓ) :
    codeBlockIndicator (k := k) i =
      Set.indicator (codeBlockFlat (k := k) i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) 1 :=
  (rfl)

/-- Evaluating `codeBlockIndicator i` at $x$ yields $1$ if $x \in F_i$ and $0$ otherwise. -/
@[simp, grind =]
theorem codeBlockIndicator_apply {k ℓ : ℕ} (i : Fin ℓ) (x : Fin (ℓ * (k - 1)) → ZMod 2)
    [Decidable (x ∈ codeBlockFlat (k := k) i)] :
    codeBlockIndicator (k := k) i x = if x ∈ codeBlockFlat (k := k) i then 1 else 0 := by
  by_cases hx : x ∈ codeBlockFlat (k := k) i
  · simp [codeBlockIndicator_def, hx]
  · simp [codeBlockIndicator_def, hx]

/-- Signature map $\mathbf{s} : \mathbb{F}_2^{\ell(k-1)} \to \mathbb{F}_2^\ell$ collecting the
block indicators $(I_0(x), \dots, I_{\ell-1}(x))$. -/
def codeSignature {k ℓ : ℕ} (x : Fin (ℓ * (k - 1)) → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun i ↦ codeBlockIndicator (k := k) i x

/-- Definitional formula for `codeSignature`. -/
theorem codeSignature_def {k ℓ : ℕ} (x : Fin (ℓ * (k - 1)) → ZMod 2) :
    codeSignature (k := k) x = fun i ↦ codeBlockIndicator (k := k) i x :=
  (rfl)

/-- Coordinate evaluation of `codeSignature`. -/
@[simp, grind =]
theorem codeSignature_apply {k ℓ : ℕ} (x : Fin (ℓ * (k - 1)) → ZMod 2) (i : Fin ℓ) :
    codeSignature (k := k) x i = codeBlockIndicator (k := k) i x :=
  (rfl)

/-- The code-based construction
$S_C(k) = \{x \in \mathbb{F}_2^{\ell(k-1)} \mid \mathbf{s}(x) \notin C\}$. -/
def codeBasedAvoider {k ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) :
    Set (Fin (ℓ * (k - 1)) → ZMod 2) :=
  {x | codeSignature (k := k) x ∉ C}

/-- Definitional formula for `codeBasedAvoider`. -/
theorem codeBasedAvoider_def {k ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) :
    codeBasedAvoider (k := k) C = {x | codeSignature (k := k) x ∉ C} :=
  (rfl)

/-- Membership characterization for `codeBasedAvoider`. -/
@[simp, grind =]
theorem mem_codeBasedAvoider_iff {k ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2))
    (x : Fin (ℓ * (k - 1)) → ZMod 2) :
    x ∈ codeBasedAvoider (k := k) C ↔ codeSignature (k := k) x ∉ C :=
  (Iff.rfl)

private lemma ncard_codeSignature_fiber {k ℓ : ℕ} (c : Fin ℓ → ZMod 2) :
    {x : Fin (ℓ * (k - 1)) → ZMod 2 | codeSignature (k := k) x = c}.ncard =
      (1 : ℕ) ^ hammingNorm c * (2 ^ (k - 1) - 1) ^ (ℓ - hammingNorm c) := by
  classical
  let m := k - 1
  let e : (Fin (ℓ * m) → ZMod 2) ≃ (Fin ℓ → Fin m → ZMod 2) :=
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2))).symm.trans (Equiv.curry _ _ _)
  have he_apply : ∀ (x : Fin (ℓ * m) → ZMod 2) (i : Fin ℓ) (j : Fin m),
      e x i j =
        x ⟨i.1 * m + j.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
            (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m i.2)⟩ := fun x i j ↦ by
    change x (finProdFinEquiv (i, j)) = _
    congr 1
    exact Fin.ext (by simp; ring)
  let fib (i : Fin ℓ) : Set (Fin m → ZMod 2) :=
    if c i = 0 then {y | y ≠ fun _ ↦ 1} else {y | y = fun _ ↦ 1}
  have hfib_card : ∀ i : Fin ℓ, (fib i).ncard = if c i = 0 then 2 ^ m - 1 else 1 := fun i ↦ by
    by_cases hci : c i = 0
    · simp only [fib, hci, ↓reduceIte]
      have hcomp : {y : Fin m → ZMod 2 | y ≠ fun _ ↦ 1} =
          ({fun _ : Fin m ↦ (1 : ZMod 2)} : Set _)ᶜ := by
        ext y; simp
      rw [hcomp, Set.ncard_compl, Set.ncard_singleton, Nat.card_fun, Nat.card_zmod,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    · simp only [fib, hci, ↓reduceIte]
      have hsing : {y : Fin m → ZMod 2 | y = fun _ ↦ 1} = {fun _ ↦ 1} := by ext y; simp
      rw [hsing, Set.ncard_singleton]
  have hmem_iff : ∀ x : Fin (ℓ * m) → ZMod 2,
      codeSignature (k := k) x = c ↔ ∀ i : Fin ℓ, e x i ∈ fib i := fun x ↦ by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [codeSignature_apply, codeBlockIndicator_apply]
    rcases zmod2_eq_zero_or_one' (c i) with h0 | h1
    · simp only [fib, h0, ↓reduceIte, Set.mem_ofPred_eq, ne_eq, funext_iff, not_forall]
      constructor
      · intro h
        by_contra hall
        push Not at hall
        have hxmem : x ∈ codeBlockFlat (k := k) i := fun j ↦ by
          rw [← he_apply x i j]; exact hall j
        rw [ite_eq_left hxmem] at h
        exact one_ne_zero h
      · rintro ⟨j, hj⟩
        have hnot : x ∉ codeBlockFlat (k := k) i := fun hmem ↦ by
          apply hj; rw [he_apply x i j]; exact hmem j
        exact ite_eq_right hnot
    · simp only [fib, h1, funext_iff]
      have hne0 : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_right hne0]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h j
        by_cases hxmem : x ∈ codeBlockFlat (k := k) i
        · rw [he_apply x i j]; exact hxmem j
        · rw [ite_eq_right hxmem] at h
          exact absurd h zero_ne_one
      · intro h
        have hxmem : x ∈ codeBlockFlat (k := k) i := fun j ↦ by
          rw [← he_apply x i j]; exact h j
        exact ite_eq_left hxmem
  let equivPi : ↥{x : Fin (ℓ * m) → ZMod 2 | codeSignature (k := k) x = c} ≃
      (∀ i : Fin ℓ, ↥(fib i)) :=
    { toFun := fun x i ↦ ⟨e x.1 i, (hmem_iff x.1).mp x.2 i⟩
      invFun := fun f ↦ ⟨e.symm (fun i ↦ (f i).1), (hmem_iff _).mpr fun i ↦ by
        have hi := (f i).2
        rw [show e (e.symm (fun i ↦ (f i).1)) i = (f i).1 from
          congrFun (e.apply_symm_apply _) i]
        exact hi⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr equivPi, Nat.card_pi]
  simp_rw [Nat.card_coe_set_eq, hfib_card]
  have hprod := TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm c (2 ^ m - 1) (1 : ℕ)
  rw [Fintype.card_fin] at hprod
  rw [hprod, mul_comm]

private lemma ncard_codeSignature_mem_eq_weightEnumeratorEval {k ℓ : ℕ}
    (C : Set (Fin ℓ → ZMod 2)) :
    {x : Fin (ℓ * (k - 1)) → ZMod 2 | codeSignature (k := k) x ∈ C}.ncard =
      weightEnumeratorEval C (1 : ℕ) (2 ^ (k - 1) - 1) := by
  classical
  let T : Set (Fin (ℓ * (k - 1)) → ZMod 2) := {x | codeSignature (k := k) x ∈ C}
  rw [weightEnumeratorEval_eq_sum]
  have hcard_T : T.ncard = T.toFinite.toFinset.card := Set.ncard_eq_toFinset_card T T.toFinite
  have hmaps : ∀ x ∈ T.toFinite.toFinset, codeSignature (k := k) x ∈ C.toFinite.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact hx
  rw [hcard_T, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← Set.ncard_coe_finset]
  rw [show (({x ∈ T.toFinite.toFinset | codeSignature (k := k) x = c} :
      Finset (Fin (ℓ * (k - 1)) → ZMod 2)) : Set (Fin (ℓ * (k - 1)) → ZMod 2)) =
      {x : Fin (ℓ * (k - 1)) → ZMod 2 | codeSignature (k := k) x = c} from by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [h]; exact (Set.Finite.mem_toFinset _).mp hc, h⟩⟩]
  exact ncard_codeSignature_fiber c

/-- Cardinality of the code-based avoider:
$\lvert S_C(k)\rvert = 2^{\ell(k-1)} - W_C(1, 2^{k-1} - 1)$ for every $k, \ell \in \mathbb{N}$
and $C \subseteq \mathbb{F}_2^\ell$. -/
theorem ncard_codeBasedAvoider {k ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) :
    (codeBasedAvoider (k := k) C).ncard =
      2 ^ (ℓ * (k - 1)) - weightEnumeratorEval C (1 : ℕ) (2 ^ (k - 1) - 1) := by
  classical
  let T : Set (Fin (ℓ * (k - 1)) → ZMod 2) := {x | codeSignature (k := k) x ∈ C}
  have hcompl : (codeBasedAvoider (k := k) C)ᶜ = T := by
    ext x; simp [T, mem_codeBasedAvoider_iff]
  have hsum := Set.ncard_add_ncard_compl (codeBasedAvoider (k := k) C) (Set.toFinite _)
  rw [hcompl, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ncard_codeSignature_mem_eq_weightEnumeratorEval] at hsum
  omega

private lemma isKTAvoider_of_lt_dim {n k : ℕ} (hkn : n < k) (S : Set (Fin n → ZMod 2)) :
    IsKTAvoider k 1 S := by
  rw [isKTAvoider_iff_forall]
  intro F hF
  have hle := hF.le_dim
  omega

private lemma syndrome_eq_one_iff_mem_symmDiffFin {k ℓ d' : ℕ}
    (H : Matrix (Fin d') (Fin ℓ) (ZMod 2)) (r : Fin d') :
    ∃ (a : ℕ) (F : Fin a → AffineSubspace (ZMod 2) (Fin (ℓ * (k - 1)) → ZMod 2)),
      (∀ i, ∃ j : Fin ℓ, F i = codeBlockFlat (k := k) j) ∧
      ∀ x : Fin (ℓ * (k - 1)) → ZMod 2,
        Matrix.mulVec H (codeSignature (k := k) x) r = 1 ↔
          x ∈ symmDiffFin fun i ↦ (F i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) := by
  classical
  let supp : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ H r j = 1
  let e : Fin supp.card ≃ supp := supp.equivFin.symm
  refine ⟨supp.card, fun i ↦ codeBlockFlat (k := k) (e i).1, fun i ↦ ⟨(e i).1, rfl⟩, fun x ↦ ?_⟩
  rw [mem_symmDiffFin_iff_sum_indicator]
  have hsum : Matrix.mulVec H (codeSignature (k := k) x) r =
      ∑ i : Fin supp.card, Set.indicator
        (codeBlockFlat (k := k) (e i).1 : Set (Fin (ℓ * (k - 1)) → ZMod 2)) 1 x := by
    rw [Matrix.mulVec_apply]
    change (∑ j : Fin ℓ, H r j * codeSignature (k := k) x j) =
      ∑ i : Fin supp.card, Set.indicator
        (codeBlockFlat (k := k) (e i).1 : Set (Fin (ℓ * (k - 1)) → ZMod 2)) 1 x
    have hterm : ∀ j : Fin ℓ,
        H r j * codeSignature (k := k) x j =
          if j ∈ supp then codeBlockIndicator (k := k) j x else 0 := fun j ↦ by
      rcases zmod2_eq_zero_or_one' (H r j) with h0 | h1
      · have hnot : j ∉ supp := by simp [supp, h0]
        simp [h0, hnot]
      · have hmem : j ∈ supp := by simp [supp, h1]
        simp [h1, hmem, codeSignature_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_coe_sort supp]
    exact Fintype.sum_equiv e.symm
      (fun j : supp ↦ codeBlockIndicator (k := k) j.1 x)
      (fun i : Fin supp.card ↦ Set.indicator
        (codeBlockFlat (k := k) (e i).1 : Set (Fin (ℓ * (k - 1)) → ZMod 2)) 1 x)
      fun j ↦ by rw [codeBlockIndicator_def, Equiv.apply_symm_apply]
  rw [hsum]

/-- For $k \ge 3$, $\ell \ge 1$, and any binary linear code $C \le \mathbb{F}_2^\ell$, the
code-based set $S_C(k) \subseteq \mathbb{F}_2^{\ell(k-1)}$ is a $[k, 1]$-avoider. -/
theorem isKTAvoider_codeBasedAvoider {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) :
    IsKTAvoider k 1 (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · exact isKTAvoider_of_lt_dim (by rw [one_mul]; omega) _
  · obtain ⟨H, hH, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
    have hmem_C : ∀ y : Fin ℓ → ZMod 2, y ∈ C ↔ Matrix.mulVec H y = 0 :=
      TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH
    have hrep : ∀ r : Fin (Fintype.card (Fin ℓ) - Module.finrank (ZMod 2) C),
        ∃ (a : ℕ) (F : Fin a → AffineSubspace (ZMod 2) (Fin (ℓ * (k - 1)) → ZMod 2)),
          (∀ i, IsKFlat (ℓ * (k - 1) - k + 1) (F i)) ∧
          ∀ x, Matrix.mulVec H (codeSignature (k := k) x) r = 1 ↔
            x ∈ symmDiffFin fun i ↦ (F i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) := fun r ↦ by
      obtain ⟨a, F, hF_eq, hiff⟩ := syndrome_eq_one_iff_mem_symmDiffFin (k := k) H r
      refine ⟨a, F, fun i ↦ ?_, hiff⟩
      rcases hF_eq i with ⟨j, hj⟩
      rw [hj]
      exact isKFlat_codeBlockFlat (by omega) hℓ2 j
    choose a F hF_flat hF_iff using hrep
    have hset_eq : codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2)) =
        ⋃ r : Fin (Fintype.card (Fin ℓ) - Module.finrank (ZMod 2) C),
          symmDiffFin fun i ↦ (F r i : Set (Fin (ℓ * (k - 1)) → ZMod 2)) := by
      ext x
      rw [mem_codeBasedAvoider_iff, SetLike.mem_coe, hmem_C, Set.mem_iUnion, funext_iff, not_forall]
      refine exists_congr fun r ↦ ?_
      rw [← hF_iff r x, Pi.zero_apply]
      rcases zmod2_eq_zero_or_one' (Matrix.mulVec H (codeSignature (k := k) x) r) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hset_eq]
    have hkn : k ≤ ℓ * (k - 1) := by
      calc k ≤ 2 * (k - 1) := by omega
        _ ≤ ℓ * (k - 1) := Nat.mul_le_mul_right (k - 1) hℓ2
    exact isKTAvoider_one_union_symmDiffFin_flats (by omega) hkn hF_flat

/-- Code-based avoider construction: for $k \ge 3$, $\ell \ge 1$, and any binary linear code
$C \le \mathbb{F}_2^\ell$, `codeBasedAvoider C` is a $[k, 1]$-avoider in $\mathbb{F}_2^{\ell(k-1)}$
of cardinality $2^{\ell(k-1)} - W_C(1, 2^{k-1} - 1)$. -/
theorem isKTAvoider_and_ncard_codeBasedAvoider {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) :
    IsKTAvoider k 1 (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))) ∧
      (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))).ncard =
        2 ^ (ℓ * (k - 1)) -
          weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) (1 : ℕ) (2 ^ (k - 1) - 1) :=
  ⟨isKTAvoider_codeBasedAvoider hk hℓ C, ncard_codeBasedAvoider (C : Set (Fin ℓ → ZMod 2))⟩

/-- Existence of a $[k, 1]$-avoider in $\mathbb{F}_2^{\ell(k-1)}$ of cardinality
$2^{\ell(k-1)} - W_C(1, 2^{k-1} - 1)$ for every $k \ge 3$, $\ell \ge 1$, and binary linear code
$C \le \mathbb{F}_2^\ell$. -/
theorem thm_avoiderFromCode {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) :
    ∃ S : Set (Fin (ℓ * (k - 1)) → ZMod 2),
      IsKTAvoider k 1 S ∧
      S.ncard = 2 ^ (ℓ * (k - 1)) -
        weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) (1 : ℕ) (2 ^ (k - 1) - 1) :=
  ⟨codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2)),
    isKTAvoider_and_ncard_codeBasedAvoider hk hℓ C⟩

private lemma hasEvenKProfile_univ {n k : ℕ} (hk : 1 ≤ k) :
    HasEvenKProfile k (Set.univ : Set (Fin n → ZMod 2)) := by
  rw [hasEvenKProfile_iff]
  rintro t ht
  rcases mem_kProfile_iff.mp ht with ⟨F, hF, rfl⟩
  rw [Set.univ_inter, hF.ncard_eq, ← Nat.sub_add_cancel hk, pow_succ]
  exact ⟨2 ^ (k - 1), by ring⟩

/-- Extension to binary affine codes: for $k \ge 3$, $\ell \ge 1$, and any nonempty affine
subspace $C \subseteq \mathbb{F}_2^\ell$, `codeBasedAvoider C` is a $[k, 1]$-avoider in
$\mathbb{F}_2^{\ell(k-1)}$ of cardinality $2^{\ell(k-1)} - W_C(1, 2^{k-1} - 1)$. -/
theorem remark_affine_avoiderFromCode {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    (C : AffineSubspace (ZMod 2) (Fin ℓ → ZMod 2))
    (hC : (C : Set (Fin ℓ → ZMod 2)).Nonempty) :
    IsKTAvoider k 1 (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))) ∧
      (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))).ncard =
        2 ^ (ℓ * (k - 1)) -
          weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) (1 : ℕ) (2 ^ (k - 1) - 1) := by
  refine ⟨?_, ncard_codeBasedAvoider (C : Set (Fin ℓ → ZMod 2))⟩
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · exact isKTAvoider_of_lt_dim (by rw [one_mul]; omega) _
  · obtain ⟨x₀, hx₀⟩ := hC
    obtain ⟨H, hH, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C.direction
    have hmem_L : ∀ v : Fin ℓ → ZMod 2, v ∈ C.direction ↔ Matrix.mulVec H v = 0 :=
      TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH
    have hmem_C : ∀ y : Fin ℓ → ZMod 2, y ∈ C ↔ Matrix.mulVec H y = Matrix.mulVec H x₀ := fun y ↦ by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub, hmem_L,
        Matrix.mulVec_sub, sub_eq_zero]
    have hkn : k ≤ ℓ * (k - 1) := by
      calc k ≤ 2 * (k - 1) := by omega
        _ ≤ ℓ * (k - 1) := Nat.mul_le_mul_right (k - 1) hℓ2
    let fiber (r : Fin (Fintype.card (Fin ℓ) - Module.finrank (ZMod 2) C.direction)) :
        Set (Fin (ℓ * (k - 1)) → ZMod 2) :=
      {x | Matrix.mulVec H (codeSignature (k := k) x) r ≠ Matrix.mulVec H x₀ r}
    have hset_eq : codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2)) = ⋃ r, fiber r := by
      ext x
      rw [mem_codeBasedAvoider_iff, SetLike.mem_coe, hmem_C, Set.mem_iUnion, funext_iff, not_forall]
      rfl
    rw [hset_eq]
    refine isKTAvoider_one_iUnion fun r ↦ ?_
    obtain ⟨a, F, hF_eq, hiff⟩ := syndrome_eq_one_iff_mem_symmDiffFin (k := k) H r
    let T_r : Set (Fin (ℓ * (k - 1)) → ZMod 2) :=
      symmDiffFin fun i ↦ (F i : Set (Fin (ℓ * (k - 1)) → ZMod 2))
    have hT_even : HasEvenKProfile k T_r := by
      refine hasEvenKProfile_symmDiffFin fun i ↦ ?_
      rcases hF_eq i with ⟨j, hj⟩
      rw [hj]
      exact obs_subspace_even_kProfile (by omega) hkn (isKFlat_codeBlockFlat (by omega) hℓ2 j)
    rcases zmod2_eq_zero_or_one' (Matrix.mulVec H x₀ r) with hr0 | hr1
    · have hfib : fiber r = T_r := by
        ext x
        change Matrix.mulVec H (codeSignature (k := k) x) r ≠ Matrix.mulVec H x₀ r ↔ x ∈ T_r
        rw [hr0, ← hiff x]
        rcases zmod2_eq_zero_or_one' (Matrix.mulVec H (codeSignature (k := k) x) r) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hfib]
      exact hT_even.isKTAvoider_one
    · let fam : Fin 2 → Set (Fin (ℓ * (k - 1)) → ZMod 2) := fun j ↦ if j = 0 then T_r else Set.univ
      have hfib : fiber r = symmDiffFin fam := by
        ext x
        rw [mem_symmDiffFin_iff_sum_indicator, Fin.sum_univ_two]
        change Matrix.mulVec H (codeSignature (k := k) x) r ≠ Matrix.mulVec H x₀ r ↔ _
        rw [hr1]
        have hfam0 : fam 0 = T_r := rfl
        have hfam1 : fam 1 = Set.univ := ite_eq_right (by decide)
        rw [hfam0, hfam1, Set.indicator_univ, Pi.one_apply]
        by_cases hxT : x ∈ T_r
        · have hx1 : Matrix.mulVec H (codeSignature (k := k) x) r = 1 := (hiff x).mpr hxT
          rw [Set.indicator_of_mem hxT, Pi.one_apply, hx1]
          constructor <;> intro h
          · exact absurd rfl h
          · exact absurd h (by decide)
        · have hxne1 : Matrix.mulVec H (codeSignature (k := k) x) r ≠ 1 :=
            fun h ↦ hxT ((hiff x).mp h)
          rw [Set.indicator_of_notMem hxT, zero_add]
          exact ⟨fun _ ↦ rfl, fun _ ↦ hxne1⟩
      rw [hfib]
      have hall : ∀ j : Fin 2, HasEvenKProfile k (fam j) := fun j ↦ by
        fin_cases j
        · exact hT_even
        · exact hasEvenKProfile_univ (by omega)
      exact (hasEvenKProfile_symmDiffFin hall).isKTAvoider_one

end CodeBasedConstruction

/-! ### 3. Counting bounds on $N_\ell(a, b)$ and MacWilliams limitation -/

section CountingBounds

/-- The number $N_\ell$ of distinct bivariate weight enumerator polynomials
$W_C(x, y) = \sum_{w=0}^\ell A_w x^w y^{\ell - w}$ arising from binary linear codes
$C \le \mathbb{F}_2^\ell$. -/
def numWeightEnumerators (ℓ : ℕ) : ℕ :=
  {p : MvPolynomial (Fin 2) ℤ |
    ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2))
        (MvPolynomial.X 0) (MvPolynomial.X 1) = p}.ncard

/-- Definitional formula for `numWeightEnumerators`. -/
theorem numWeightEnumerators_def (ℓ : ℕ) :
    numWeightEnumerators ℓ =
      {p : MvPolynomial (Fin 2) ℤ |
        ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
          weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2))
            (MvPolynomial.X 0) (MvPolynomial.X 1) = p}.ncard :=
  (rfl)

/-- `numWeightEnumerators ℓ` agrees with the number of distinct canonical `Set.weightEnumerator`
polynomials of binary linear codes of length $\ell$. -/
theorem numWeightEnumerators_eq_ncard_weightEnumerator (ℓ : ℕ) :
    numWeightEnumerators ℓ =
      {p : MvPolynomial (Fin 2) ℤ |
        ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
          (C : Set (Fin ℓ → ZMod 2)).weightEnumerator = p}.ncard := by
  classical
  let f := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (R := ℤ)
  have hf_inj : Function.Injective f := MvPolynomial.rename_injective _ (Equiv.injective _)
  have hswap : ∀ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      f ((C : Set (Fin ℓ → ZMod 2)).weightEnumerator) =
        weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2))
          (MvPolynomial.X 0) (MvPolynomial.X 1) := fun C ↦ by
    rw [weightEnumeratorEval_eq_aeval]
    change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (C : Set (Fin ℓ → ZMod 2)).weightEnumerator =
      MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]
        (C : Set (Fin ℓ → ZMod 2)).weightEnumerator
    rw [MvPolynomial.rename_eq_aeval]
    refine DFunLike.congr (congrArg MvPolynomial.aeval ?_) rfl
    funext i
    fin_cases i <;> rfl
  have himg : {p : MvPolynomial (Fin 2) ℤ |
      ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
        weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2))
          (MvPolynomial.X 0) (MvPolynomial.X 1) = p} =
      f '' {p : MvPolynomial (Fin 2) ℤ |
        ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
          (C : Set (Fin ℓ → ZMod 2)).weightEnumerator = p} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨C, rfl⟩
      exact ⟨(C : Set (Fin ℓ → ZMod 2)).weightEnumerator, ⟨C, rfl⟩, hswap C⟩
    · rintro ⟨q, ⟨C, rfl⟩, rfl⟩
      exact ⟨C, (hswap C).symm⟩
  rw [numWeightEnumerators_def, himg, Set.ncard_image_of_injective _ hf_inj]

/-- The number $N_\ell(a, b)$ of distinct values $W_C(a, b) \in \mathbb{Z}$ attained by binary
linear codes $C \le \mathbb{F}_2^\ell$. -/
def numWeightEnumeratorValues (ℓ : ℕ) (a b : ℤ) : ℕ :=
  {v : ℤ | ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
    weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b = v}.ncard

/-- Definitional formula for `numWeightEnumeratorValues`. -/
theorem numWeightEnumeratorValues_def (ℓ : ℕ) (a b : ℤ) :
    numWeightEnumeratorValues ℓ a b =
      {v : ℤ | ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
        weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b = v}.ncard :=
  (rfl)

/-- The set of cardinalities of $[k, 1]$-avoiders in $\mathbb{F}_2^n$ produced by the code-based
construction from binary linear codes $C \le \mathbb{F}_2^\ell$ with $\ell \ge 1$ and
$\ell(k - 1) = n$. -/
def codeBasedSizes (n k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (ℓ : ℕ) (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)),
    1 ≤ ℓ ∧ ℓ * (k - 1) = n ∧
    (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))).ncard = m}

/-- Definitional formula for `codeBasedSizes`. -/
theorem codeBasedSizes_def (n k : ℕ) :
    codeBasedSizes n k =
      {m : ℕ | ∃ (ℓ : ℕ) (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)),
        1 ≤ ℓ ∧ ℓ * (k - 1) = n ∧
        (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))).ncard = m} :=
  (rfl)

/-- Membership characterization for `codeBasedSizes`. -/
@[simp, grind =]
theorem mem_codeBasedSizes_iff (n k m : ℕ) :
    m ∈ codeBasedSizes n k ↔
      ∃ (ℓ : ℕ) (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)),
        1 ≤ ℓ ∧ ℓ * (k - 1) = n ∧
        (codeBasedAvoider (k := k) (C : Set (Fin ℓ → ZMod 2))).ncard = m :=
  (Iff.rfl)

/-- Base $c_k = (2^{k-1} - 1)^{1/(k-1)}$ governing the MacWilliams upper bound on the number of
code-based avoider sizes. -/
def macWilliamsLimitConst (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - 1) - 1) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))

/-- Definitional formula for `macWilliamsLimitConst`. -/
theorem macWilliamsLimitConst_def (k : ℕ) :
    macWilliamsLimitConst k =
      ((2 : ℝ) ^ (k - 1) - 1) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
  (rfl)

private lemma finite_submodule_zmod2 (ℓ : ℕ) :
    Finite (Submodule (ZMod 2) (Fin ℓ → ZMod 2)) :=
  Finite.of_injective (fun C : Submodule (ZMod 2) (Fin ℓ → ZMod 2) ↦ (C : Set (Fin ℓ → ZMod 2)))
    SetLike.coe_injective

private lemma gcd_pow_dvd_weightEnumeratorEval {ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) (a b : ℤ) :
    ((Int.gcd a b : ℤ) ^ ℓ) ∣ weightEnumeratorEval C a b := by
  rw [weightEnumeratorEval_def]
  refine Finset.dvd_sum fun w hw ↦ ?_
  have hw_le : w ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hga : (Int.gcd a b : ℤ) ^ w ∣ a ^ w := pow_dvd_pow_of_dvd (Int.gcd_dvd_left a b) w
  have hgb : (Int.gcd a b : ℤ) ^ (ℓ - w) ∣ b ^ (ℓ - w) :=
    pow_dvd_pow_of_dvd (Int.gcd_dvd_right a b) (ℓ - w)
  have hpow : (Int.gcd a b : ℤ) ^ ℓ = (Int.gcd a b : ℤ) ^ w * (Int.gcd a b : ℤ) ^ (ℓ - w) := by
    rw [← pow_add, Nat.add_sub_cancel' hw_le]
  rw [hpow, mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hga hgb) _

private lemma weightDistribution_le_choose {ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) (w : ℕ) :
    C.weightDistribution w ≤ Nat.choose ℓ w := by
  classical
  let supp : (Fin ℓ → ZMod 2) → Finset (Fin ℓ) := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  have hsupp_inj : Function.Injective supp := fun x y h ↦ funext fun i ↦ by
    have hi : i ∈ supp x ↔ i ∈ supp y := by rw [h]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases zmod2_eq_zero_or_one' (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one' (y i) with hy | hy
    · rw [hx, hy]
    · exact absurd (hi.mpr (by rw [hy]; decide)) (by simp [hx])
    · exact absurd (hi.mp (by rw [hx]; decide)) (by simp [hy])
    · rw [hx, hy]
  let f : {x : Fin ℓ → ZMod 2 // x ∈ C ∧ hammingNorm x = w} →
      ↥((Finset.univ : Finset (Fin ℓ)).powersetCard w) := fun x ↦
    ⟨supp x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa [supp, hammingNorm] using x.2.2⟩⟩
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (hsupp_inj (congrArg Subtype.val h))
  rw [Set.weightDistribution_def]
  calc Nat.card {x : Fin ℓ → ZMod 2 // x ∈ C ∧ hammingNorm x = w}
      ≤ Nat.card ↥((Finset.univ : Finset (Fin ℓ)).powersetCard w) :=
        Nat.card_le_card_of_injective f hf_inj
    _ = ((Finset.univ : Finset (Fin ℓ)).powersetCard w).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.choose ℓ w := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma abs_weightEnumeratorEval_le {ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2)) (a b : ℤ) :
    |weightEnumeratorEval C a b| ≤ (|a| + |b|) ^ ℓ := by
  rw [weightEnumeratorEval_def]
  calc |∑ w ∈ Finset.range (ℓ + 1), (C.weightDistribution w : ℤ) * a ^ w * b ^ (ℓ - w)|
      ≤ ∑ w ∈ Finset.range (ℓ + 1), |(C.weightDistribution w : ℤ) * a ^ w * b ^ (ℓ - w)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w ∈ Finset.range (ℓ + 1), (C.weightDistribution w : ℤ) * |a| ^ w * |b| ^ (ℓ - w) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_pow, abs_pow]
    _ ≤ ∑ w ∈ Finset.range (ℓ + 1), (Nat.choose ℓ w : ℤ) * |a| ^ w * |b| ^ (ℓ - w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hch : (C.weightDistribution w : ℤ) ≤ (Nat.choose ℓ w : ℤ) :=
          Int.ofNat_le.mpr (weightDistribution_le_choose C w)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hch (pow_nonneg (abs_nonneg a) w))
          (pow_nonneg (abs_nonneg b) (ℓ - w))
    _ = (|a| + |b|) ^ ℓ := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring

private lemma one_le_weightEnumeratorEval_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (C : Submodule (ZMod 2) (Fin ℓ → ZMod 2)) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b := by
  rw [weightEnumeratorEval_def, Finset.sum_range_succ']
  have h0 : (C : Set (Fin ℓ → ZMod 2)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero C.zero_mem
  have hb_pow : (1 : ℤ) ≤ b ^ ℓ :=
    le_trans (by omega) (le_self_pow₀ (by omega : 1 ≤ b) (Nat.ne_of_gt hℓ))
  have hrest : 0 ≤ ∑ w ∈ Finset.range ℓ,
      ((C : Set (Fin ℓ → ZMod 2)).weightDistribution (w + 1) : ℤ) *
        a ^ (w + 1) * b ^ (ℓ - (w + 1)) := by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg ha.le _))
      (pow_nonneg hb.le _)
  simp only [h0, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  omega

private lemma weightEnumeratorEval_neg_neg {ℓ : ℕ} (C : Set (Fin ℓ → ZMod 2))
    {a b : ℤ} (ha : a < 0) (hb : b < 0) :
    weightEnumeratorEval C a b = (-1 : ℤ) ^ ℓ * weightEnumeratorEval C |a| |b| := by
  rw [weightEnumeratorEval_def, weightEnumeratorEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have ha_abs : a = (-1 : ℤ) * |a| := by rw [abs_of_neg ha]; ring
  have hb_abs : b = (-1 : ℤ) * |b| := by rw [abs_of_neg hb]; ring
  have hpow : (-1 : ℤ) ^ w * (-1 : ℤ) ^ (ℓ - w) = (-1 : ℤ) ^ ℓ := by
    rw [← pow_add, Nat.add_sub_cancel' hw_le]
  calc (C.weightDistribution w : ℤ) * a ^ w * b ^ (ℓ - w)
      = (C.weightDistribution w : ℤ) * ((-1 : ℤ) * |a|) ^ w * ((-1 : ℤ) * |b|) ^ (ℓ - w) := by
          rw [← ha_abs, ← hb_abs]
    _ = ((-1 : ℤ) ^ w * (-1 : ℤ) ^ (ℓ - w)) *
          ((C.weightDistribution w : ℤ) * |a| ^ w * |b| ^ (ℓ - w)) := by
          rw [mul_pow, mul_pow]; ring
    _ = (-1 : ℤ) ^ ℓ * ((C.weightDistribution w : ℤ) * |a| ^ w * |b| ^ (ℓ - w)) := by rw [hpow]

/-- Elementary upper bound on the number of distinct weight enumerator values $N_\ell(a, b)$ for
nonzero integers $a, b$ and $\ell \ge 1$. -/
theorem prop_elementaryBound {ℓ : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hℓ : 1 ≤ ℓ) :
    (0 < a * b →
      (numWeightEnumeratorValues ℓ a b : ℝ) ≤
        (((|a| + |b| : ℤ) : ℝ) / (Int.gcd a b : ℝ)) ^ ℓ) ∧
    (a * b < 0 →
      (numWeightEnumeratorValues ℓ a b : ℝ) ≤
        2 * (((|a| + |b| : ℤ) : ℝ) / (Int.gcd a b : ℝ)) ^ ℓ + 1) := by
  classical
  let _ : Finite (Submodule (ZMod 2) (Fin ℓ → ZMod 2)) := finite_submodule_zmod2 ℓ
  let g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left b ha
  have hg_int_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
  have hpow_pos : (0 : ℤ) < (g : ℤ) ^ ℓ := pow_pos hg_int_pos ℓ
  have hgdvd : g ∣ a.natAbs + b.natAbs :=
    Nat.dvd_add (Int.natCast_dvd.mp (Int.gcd_dvd_left a b))
      (Int.natCast_dvd.mp (Int.gcd_dvd_right a b))
  let K : ℕ := (a.natAbs + b.natAbs) / g
  have hKg : K * g = a.natAbs + b.natAbs := Nat.div_mul_cancel hgdvd
  have hab_eq : |a| + |b| = (K : ℤ) * (g : ℤ) := by
    rw [← Int.natCast_natAbs a, ← Int.natCast_natAbs b]
    exact_mod_cast hKg.symm
  have hab_pow : (|a| + |b|) ^ ℓ = (K : ℤ) ^ ℓ * (g : ℤ) ^ ℓ := by
    rw [hab_eq, mul_pow]
  have hK_real : (((|a| + |b| : ℤ) : ℝ) / (g : ℝ)) = (K : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hab_eq, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_cancel_right₀ _ hg_ne]
  let S : Set ℤ :=
    {v : ℤ | ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b = v}
  have hS_fin : S.Finite := by
    change (Set.range fun C : Submodule (ZMod 2) (Fin ℓ → ZMod 2) ↦
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b).Finite
    exact Set.finite_range _
  have hS_card : numWeightEnumeratorValues ℓ a b = S.ncard := (rfl)
  constructor
  · intro hab
    let sgn : ℤ := if 0 < a then 1 else (-1 : ℤ) ^ ℓ
    have hsgn_sq : sgn * sgn = 1 := by
      by_cases ha0 : 0 < a
      · simp [sgn, ha0]
      · simp [sgn, ha0, ← mul_pow]
    let f : ℤ → ℤ := fun v ↦ (sgn * v) / (g : ℤ) ^ ℓ
    have hf_range : ∀ v ∈ S, f v ∈ Finset.Icc (1 : ℤ) ((K : ℤ) ^ ℓ) := by
      rintro v ⟨C, rfl⟩
      have hdvd : (g : ℤ) ^ ℓ ∣ sgn * weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b :=
        dvd_mul_of_dvd_right
          (gcd_pow_dvd_weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b) sgn
      have hbounds : 1 ≤ sgn * weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b ∧
          sgn * weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b ≤
            (K : ℤ) ^ ℓ * (g : ℤ) ^ ℓ := by
        rcases mul_pos_iff.mp hab with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · have hs1 : sgn = 1 := ite_eq_left ha0
          rw [hs1, one_mul, ← hab_pow]
          exact ⟨one_le_weightEnumeratorEval_of_pos hℓ C ha0 hb0,
            (le_abs_self _).trans (abs_weightEnumeratorEval_le _ a b)⟩
        · have hsgn : sgn = (-1 : ℤ) ^ ℓ := ite_eq_right (not_lt.mpr ha0.le)
          rw [hsgn, weightEnumeratorEval_neg_neg _ ha0 hb0, ← mul_assoc, ← mul_pow]
          simp only [neg_mul, one_mul, neg_neg, one_pow, ← hab_pow]
          have ha_pos : 0 < |a| := abs_pos.mpr ha
          have hb_pos : 0 < |b| := abs_pos.mpr hb
          have hle := abs_weightEnumeratorEval_le (C : Set (Fin ℓ → ZMod 2)) |a| |b|
          rw [abs_abs, abs_abs] at hle
          exact ⟨one_le_weightEnumeratorEval_of_pos hℓ C ha_pos hb_pos, (le_abs_self _).trans hle⟩
      rcases hdvd with ⟨q, hq⟩
      have hfq : f (weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b) = q := by
        dsimp only [f]
        rw [hq, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      rw [hfq, Finset.mem_Icc]
      rw [hq] at hbounds
      refine ⟨?_, ?_⟩
      · nlinarith [hbounds.1, hpow_pos]
      · nlinarith [hbounds.2, hpow_pos]
    have hf_inj : Set.InjOn f hS_fin.toFinset := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₁)
      have hv₂' : v₂ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₂)
      rcases hv₁' with ⟨C₁, rfl⟩
      rcases hv₂' with ⟨C₂, rfl⟩
      obtain ⟨q₁, hq₁⟩ := dvd_mul_of_dvd_right
        (gcd_pow_dvd_weightEnumeratorEval (C₁ : Set (Fin ℓ → ZMod 2)) a b) sgn
      obtain ⟨q₂, hq₂⟩ := dvd_mul_of_dvd_right
        (gcd_pow_dvd_weightEnumeratorEval (C₂ : Set (Fin ℓ → ZMod 2)) a b) sgn
      have hq1_eq : f (weightEnumeratorEval (C₁ : Set (Fin ℓ → ZMod 2)) a b) = q₁ := by
        dsimp only [f]; rw [hq₁, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      have hq2_eq : f (weightEnumeratorEval (C₂ : Set (Fin ℓ → ZMod 2)) a b) = q₂ := by
        dsimp only [f]; rw [hq₂, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      rw [hq1_eq, hq2_eq] at heq
      have hmul : sgn * weightEnumeratorEval (C₁ : Set (Fin ℓ → ZMod 2)) a b =
          sgn * weightEnumeratorEval (C₂ : Set (Fin ℓ → ZMod 2)) a b := by
        rw [hq₁, hq₂, heq]
      have hmul2 := congrArg (sgn * ·) hmul
      simpa only [← mul_assoc, hsgn_sq, one_mul] using hmul2
    have hcard_le : S.ncard ≤ (Finset.Icc (1 : ℤ) ((K : ℤ) ^ ℓ)).card := by
      rw [Set.ncard_eq_toFinset_card S hS_fin]
      exact Finset.card_le_card_of_injOn f (fun v hv ↦ hf_range v (hS_fin.mem_toFinset.mp hv))
        hf_inj
    have hIcc : (Finset.Icc (1 : ℤ) ((K : ℤ) ^ ℓ)).card = K ^ ℓ := by
      rw [Int.card_Icc]
      have h1 : ((K : ℤ) ^ ℓ + 1 - 1) = ((K ^ ℓ : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]
    rw [hS_card, hK_real]
    have hle : S.ncard ≤ K ^ ℓ := hcard_le.trans_eq hIcc
    exact_mod_cast hle
  · intro _
    let f : ℤ → ℤ := fun v ↦ v / (g : ℤ) ^ ℓ
    have hf_range : ∀ v ∈ S, f v ∈ Finset.Icc (-((K : ℤ) ^ ℓ)) ((K : ℤ) ^ ℓ) := by
      rintro v ⟨C, rfl⟩
      obtain ⟨q, hq⟩ := gcd_pow_dvd_weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b
      have hfq : f (weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b) = q := by
        dsimp only [f]; rw [hq, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      have habs := abs_weightEnumeratorEval_le (C : Set (Fin ℓ → ZMod 2)) a b
      rw [hq, abs_mul, abs_of_pos hpow_pos, hab_pow] at habs
      have hq_abs : |q| ≤ (K : ℤ) ^ ℓ := by nlinarith [habs, hpow_pos]
      rw [hfq, Finset.mem_Icc]
      exact abs_le.mp hq_abs
    have hf_inj : Set.InjOn f hS_fin.toFinset := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₁)
      have hv₂' : v₂ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₂)
      rcases hv₁' with ⟨C₁, rfl⟩
      rcases hv₂' with ⟨C₂, rfl⟩
      obtain ⟨q₁, hq₁⟩ := gcd_pow_dvd_weightEnumeratorEval (C₁ : Set (Fin ℓ → ZMod 2)) a b
      obtain ⟨q₂, hq₂⟩ := gcd_pow_dvd_weightEnumeratorEval (C₂ : Set (Fin ℓ → ZMod 2)) a b
      have hq1_eq : f (weightEnumeratorEval (C₁ : Set (Fin ℓ → ZMod 2)) a b) = q₁ := by
        dsimp only [f]; rw [hq₁, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      have hq2_eq : f (weightEnumeratorEval (C₂ : Set (Fin ℓ → ZMod 2)) a b) = q₂ := by
        dsimp only [f]; rw [hq₂, Int.mul_ediv_cancel_left _ hpow_pos.ne']
      rw [hq1_eq, hq2_eq] at heq
      rw [hq₁, hq₂, heq]
    have hcard_le : S.ncard ≤ (Finset.Icc (-((K : ℤ) ^ ℓ)) ((K : ℤ) ^ ℓ)).card := by
      rw [Set.ncard_eq_toFinset_card S hS_fin]
      exact Finset.card_le_card_of_injOn f (fun v hv ↦ hf_range v (hS_fin.mem_toFinset.mp hv))
        hf_inj
    have hIcc : (Finset.Icc (-((K : ℤ) ^ ℓ)) ((K : ℤ) ^ ℓ)).card = 2 * K ^ ℓ + 1 := by
      rw [Int.card_Icc]
      have h1 : ((K : ℤ) ^ ℓ + 1 - -((K : ℤ) ^ ℓ)) = ((2 * K ^ ℓ + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, Int.toNat_natCast]
    rw [hS_card, hK_real]
    have hle : S.ncard ≤ 2 * K ^ ℓ + 1 := hcard_le.trans_eq hIcc
    exact_mod_cast hle

/-- Dual MacWilliams upper bound on $N_\ell(a, b)$ when $\lvert a\rvert < b$ and $\ell \ge 1$. -/
theorem prop_dualBound {ℓ : ℕ} {a b : ℤ} (hab : |a| < b) (hℓ : 1 ≤ ℓ) :
    (numWeightEnumeratorValues ℓ a b : ℝ) ≤
      (ℓ + 1 : ℝ) * ((2 * b : ℝ) / (Int.gcd (b - a) (b + a) : ℝ)) ^ ℓ := by
  classical
  let _ : Finite (Submodule (ZMod 2) (Fin ℓ → ZMod 2)) := finite_submodule_zmod2 ℓ
  have hba_pos : 0 < b - a := by linarith [(abs_lt.mp hab).2]
  have hba_add_pos : 0 < b + a := by linarith [(abs_lt.mp hab).1]
  have helem :=
    (prop_elementaryBound hba_pos.ne' hba_add_pos.ne' hℓ).1 (mul_pos hba_pos hba_add_pos)
  have hsum_abs : |b - a| + |b + a| = 2 * b := by
    rw [abs_of_pos hba_pos, abs_of_pos hba_add_pos]
    ring
  rw [hsum_abs] at helem
  push_cast at helem
  let S : Set ℤ :=
    {v : ℤ | ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b = v}
  let T : Set ℤ :=
    {w : ℤ | ∃ D : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      weightEnumeratorEval (D : Set (Fin ℓ → ZMod 2)) (b - a) (b + a) = w}
  have hS_fin : S.Finite := by
    change (Set.range fun C : Submodule (ZMod 2) (Fin ℓ → ZMod 2) ↦
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) a b).Finite
    exact Set.finite_range _
  have hT_fin : T.Finite := by
    change (Set.range fun D : Submodule (ZMod 2) (Fin ℓ → ZMod 2) ↦
      weightEnumeratorEval (D : Set (Fin ℓ → ZMod 2)) (b - a) (b + a)).Finite
    exact Set.finite_range _
  have hfib : ∀ v ∈ S, ∃ d ∈ Finset.range (ℓ + 1), ∃ w ∈ T, (2 : ℤ) ^ (ℓ - d) * v = w := by
    rintro v ⟨C, rfl⟩
    let D := Submodule.euclideanDual C
    have hsum_dim := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin] at hsum_dim
    have hd_le : Module.finrank (ZMod 2) C ≤ ℓ := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le C
    have hD_dim : Module.finrank (ZMod 2) D = ℓ - Module.finrank (ZMod 2) C := by
      dsimp only [D]; omega
    refine ⟨Module.finrank (ZMod 2) C, Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le),
      weightEnumeratorEval (D : Set (Fin ℓ → ZMod 2)) (b - a) (b + a), ⟨D, rfl⟩, ?_⟩
    have hmac := macWilliams_integral (R := ℤ) D a b
    rw [Submodule.euclideanDual_euclideanDual, hD_dim] at hmac
    exact hmac
  let pick : ℤ → ℕ × ℤ := fun v ↦
    if hv : v ∈ S then
      let d := (hfib v hv).choose
      let w := (hfib v hv).choose_spec.2.choose
      (d, w)
    else (0, 0)
  have hpick_mem : ∀ v ∈ hS_fin.toFinset,
      pick v ∈ (Finset.range (ℓ + 1)) ×ˢ hT_fin.toFinset := fun v hv ↦ by
    have hvS : v ∈ S := hS_fin.mem_toFinset.mp hv
    simp only [pick, hvS, ↓reduceDIte]
    exact Finset.mem_product.mpr
      ⟨(hfib v hvS).choose_spec.1, hT_fin.mem_toFinset.mpr (hfib v hvS).choose_spec.2.choose_spec.1⟩
  have hpick_inj : Set.InjOn pick hS_fin.toFinset := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    have hv₁S : v₁ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₁)
    have hv₂S : v₂ ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_coe.mp hv₂)
    have hp₁ : (2 : ℤ) ^ (ℓ - (pick v₁).1) * v₁ = (pick v₁).2 := by
      simpa only [pick, hv₁S, ↓reduceDIte] using (hfib v₁ hv₁S).choose_spec.2.choose_spec.2
    have hp₂ : (2 : ℤ) ^ (ℓ - (pick v₂).1) * v₂ = (pick v₂).2 := by
      simpa only [pick, hv₂S, ↓reduceDIte] using (hfib v₂ hv₂S).choose_spec.2.choose_spec.2
    rw [heq] at hp₁
    have hpow_ne : (2 : ℤ) ^ (ℓ - (pick v₂).1) ≠ 0 := pow_ne_zero _ (by decide)
    exact mul_left_cancel₀ hpow_ne (hp₁.trans hp₂.symm)
  have hcard_le : numWeightEnumeratorValues ℓ a b ≤
      (ℓ + 1) * numWeightEnumeratorValues ℓ (b - a) (b + a) := by
    change S.ncard ≤ (ℓ + 1) * T.ncard
    rw [Set.ncard_eq_toFinset_card S hS_fin, Set.ncard_eq_toFinset_card T hT_fin]
    calc hS_fin.toFinset.card
        ≤ ((Finset.range (ℓ + 1)) ×ˢ hT_fin.toFinset).card :=
          Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
      _ = (ℓ + 1) * hT_fin.toFinset.card := by rw [Finset.card_product, Finset.card_range]
  have hcard_real : (numWeightEnumeratorValues ℓ a b : ℝ) ≤
      (ℓ + 1 : ℝ) * (numWeightEnumeratorValues ℓ (b - a) (b + a) : ℝ) := by
    exact_mod_cast hcard_le
  exact hcard_real.trans (mul_le_mul_of_nonneg_left helem (by positivity))

/-- The MacWilliams base constant $c_k = (2^{k-1} - 1)^{1/(k-1)}$ is strictly less than $2$ for
$k \ge 3$. -/
theorem macWilliamsLimitConst_lt_two {k : ℕ} (hk : 3 ≤ k) :
    macWilliamsLimitConst k < 2 := by
  rw [macWilliamsLimitConst_def]
  have hk1 : 1 ≤ k - 1 := by omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hk1
    linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by positivity
  have hlt : ((2 : ℝ) ^ (k - 1) - 1) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) <
      ((2 : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
    Real.rpow_lt_rpow hpow_pos.le (by linarith) hexp_pos
  have hrhs : ((2 : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul (by norm_num)]
    have hne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hne, Real.rpow_one]
  rwa [hrhs] at hlt

/-- Positivity of `macWilliamsLimitConst k` for $k \ge 3$. -/
theorem macWilliamsLimitConst_pos {k : ℕ} (hk : 3 ≤ k) :
    0 < macWilliamsLimitConst k := by
  rw [macWilliamsLimitConst_def]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  exact Real.rpow_pos_of_pos hpow_pos _

private lemma macWilliamsLimitConst_pow_sub_one {k : ℕ} (hk : 3 ≤ k) :
    macWilliamsLimitConst k ^ (k - 1) = (2 : ℝ) ^ (k - 1) - 1 := by
  rw [macWilliamsLimitConst_def, ← Real.rpow_natCast]
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul hpow_nn, one_div_mul_cancel hne, Real.rpow_one]

/-- Explicit MacWilliams bound on the number of code-based avoider sizes in $\mathbb{F}_2^n$
when $k \ge 3$, $n \ge 1$, and $k - 1 \mid n$. -/
theorem ncard_codeBasedSizes_le {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (hdvd : k - 1 ∣ n) :
    ((codeBasedSizes n k).ncard : ℝ) ≤
      (n / (k - 1) + 1 : ℝ) * macWilliamsLimitConst k ^ n := by
  classical
  let _ : Finite (Submodule (ZMod 2) (Fin (n / (k - 1)) → ZMod 2)) :=
    finite_submodule_zmod2 (n / (k - 1))
  let ℓ : ℕ := n / (k - 1)
  have hℓ_mul : ℓ * (k - 1) = n := Nat.div_mul_cancel hdvd
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hℓ0, zero_mul] at hℓ_mul
    exact absurd hℓ_mul.symm (Nat.ne_of_gt hn)
  let b : ℤ := (2 ^ (k - 1) : ℤ) - 1
  have hb_gt : |(1 : ℤ)| < b := by
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by decide) (by omega)
    dsimp only [b]; rw [abs_one]; omega
  let T : Set ℤ :=
    {v : ℤ | ∃ C : Submodule (ZMod 2) (Fin ℓ → ZMod 2),
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) 1 b = v}
  have hT_fin : T.Finite := by
    change (Set.range fun C : Submodule (ZMod 2) (Fin ℓ → ZMod 2) ↦
      weightEnumeratorEval (C : Set (Fin ℓ → ZMod 2)) 1 b).Finite
    exact Set.finite_range _
  let S : Set ℕ := codeBasedSizes n k
  have hS_sub : S ⊆ Set.Iic (2 ^ n) := fun m hm ↦ by
    rcases (mem_codeBasedSizes_iff n k m).mp hm with ⟨ℓ', C', _, hℓ'n, rfl⟩
    rw [Set.mem_Iic, ← hℓ'n]
    have := Set.ncard_le_ncard
      (Set.subset_univ (codeBasedAvoider (k := k) (C' : Set (Fin ℓ' → ZMod 2)))) (Set.toFinite _)
    simpa [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Fintype.card_fin] using this
  have hS_fin : S.Finite := (Set.finite_Iic (2 ^ n)).subset hS_sub
  let g : ℕ → ℤ := fun m ↦ (2 ^ n : ℤ) - (m : ℤ)
  have hg_inj : Set.InjOn g hS_fin.toFinset := fun m₁ _ m₂ _ heq ↦ by
    dsimp only [g] at heq
    omega
  have hg_mem : ∀ m ∈ hS_fin.toFinset, g m ∈ hT_fin.toFinset := fun m hm ↦ by
    have hmS : m ∈ S := hS_fin.mem_toFinset.mp hm
    rcases (mem_codeBasedSizes_iff n k m).mp hmS with ⟨ℓ', C', _, hℓ'n, rfl⟩
    have hℓ'_eq : ℓ' = ℓ :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) (hℓ'n.trans hℓ_mul.symm)
    subst hℓ'_eq
    have hcard := ncard_codeBasedAvoider (k := k) (C' : Set (Fin ℓ → ZMod 2))
    have hle_two : weightEnumeratorEval (C' : Set (Fin ℓ → ZMod 2)) (1 : ℕ) (2 ^ (k - 1) - 1) ≤
        2 ^ n := by
      rw [← ncard_codeSignature_mem_eq_weightEnumeratorEval (k := k) (C' : Set (Fin ℓ → ZMod 2))]
      have hle_pow := Set.ncard_le_ncard
        (Set.subset_univ {x : Fin (ℓ * (k - 1)) → ZMod 2 |
          codeSignature (k := k) x ∈ (C' : Set (Fin ℓ → ZMod 2))}) (Set.toFinite _)
      simpa [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Fintype.card_fin, hℓ'n] using hle_pow
    rw [hT_fin.mem_toFinset]
    refine ⟨C', ?_⟩
    dsimp only [g]
    rw [hcard, hℓ'n]
    have hcast_eq : ((weightEnumeratorEval (C' : Set (Fin ℓ → ZMod 2)) (1 : ℕ)
        (2 ^ (k - 1) - 1) : ℕ) : ℤ) =
        weightEnumeratorEval (C' : Set (Fin ℓ → ZMod 2)) (1 : ℤ) b := by
      simp only [weightEnumeratorEval_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
        Nat.cast_id]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hb_cast : ((2 ^ (k - 1) - 1 : ℕ) : ℤ) = b := by
        have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.cast_sub h1, Nat.cast_pow]
        rfl
      rw [hb_cast]
    rw [← hcast_eq, Nat.cast_sub hle_two]
    push_cast
    ring
  have hncard_le : (codeBasedSizes n k).ncard ≤ numWeightEnumeratorValues ℓ 1 b := by
    change S.ncard ≤ T.ncard
    rw [Set.ncard_eq_toFinset_card S hS_fin, Set.ncard_eq_toFinset_card T hT_fin]
    exact Finset.card_le_card_of_injOn g hg_mem hg_inj
  have hdual := prop_dualBound (ℓ := ℓ) hb_gt hℓ_pos
  have hg_dvd : 2 ∣ Int.gcd (b - 1) (b + 1) := by
    have h2_add : (2 : ℤ) ∣ b + 1 := by
      have h1 : b + 1 = (2 : ℤ) ^ (k - 1) := by dsimp only [b]; ring
      rw [h1]
      exact dvd_pow_self (2 : ℤ) (by omega)
    have h2_sub : (2 : ℤ) ∣ b - 1 := by
      have h2 : b - 1 = (b + 1) - 2 := by ring
      rw [h2]
      exact dvd_sub h2_add (dvd_refl 2)
    exact Int.dvd_gcd h2_sub h2_add
  have hb_sub_ne : b - 1 ≠ 0 := by rw [abs_one] at hb_gt; omega
  have hg_pos : 0 < Int.gcd (b - 1) (b + 1) :=
    Int.gcd_pos_of_ne_zero_left (b + 1) hb_sub_ne
  have h2_le_gcd : (2 : ℝ) ≤ (Int.gcd (b - 1) (b + 1) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hg_pos hg_dvd
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    rw [abs_one] at hb_gt
    exact_mod_cast (by omega : (0 : ℤ) < b)
  have hfrac_le : (2 * (b : ℝ)) / (Int.gcd (b - 1) (b + 1) : ℝ) ≤ (b : ℝ) := by
    calc (2 * (b : ℝ)) / (Int.gcd (b - 1) (b + 1) : ℝ)
        ≤ (2 * (b : ℝ)) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2_le_gcd
      _ = (b : ℝ) := by ring
  have hb_eq_real : (b : ℝ) = (2 : ℝ) ^ (k - 1) - 1 := by
    dsimp only [b]; push_cast; rfl
  have hpow_c : (b : ℝ) ^ ℓ = macWilliamsLimitConst k ^ n := by
    rw [hb_eq_real, ← macWilliamsLimitConst_pow_sub_one hk, ← pow_mul, mul_comm (k - 1) ℓ, hℓ_mul]
  have hℓ_real : (ℓ : ℝ) = (n : ℝ) / ((k : ℝ) - 1) := by
    have hk_sub : (k : ℝ) - 1 ≠ 0 := by
      have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [eq_div_iff hk_sub]
    have hmul_real : ((ℓ * (k - 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hℓ_mul
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hmul_real
    exact hmul_real
  calc ((codeBasedSizes n k).ncard : ℝ)
      ≤ (numWeightEnumeratorValues ℓ 1 b : ℝ) := by exact_mod_cast hncard_le
    _ ≤ (ℓ + 1 : ℝ) * ((2 * (b : ℝ)) / (Int.gcd (b - 1) (b + 1) : ℝ)) ^ ℓ := hdual
    _ ≤ (ℓ + 1 : ℝ) * (b : ℝ) ^ ℓ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hfrac_le ℓ
    _ = (n / (k - 1) + 1 : ℝ) * macWilliamsLimitConst k ^ n := by
        rw [hpow_c, hℓ_real]

/-- Asymptotic limitation: for fixed $k \ge 3$, as $n \to \infty$ along multiples of $k - 1$,
the number of code-based avoider sizes in $\mathbb{F}_2^n$ is $O(n \cdot c_k^n)$. -/
theorem isBigO_codeBasedSizes {k : ℕ} (hk : 3 ≤ k) :
    (fun n ↦ if (k - 1) ∣ n then ((codeBasedSizes n k).ncard : ℝ) else 0) =O[Filter.atTop]
      fun n ↦ (n : ℝ) * macWilliamsLimitConst k ^ n := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hc_pos : 0 < macWilliamsLimitConst k := macWilliamsLimitConst_pos hk
  have hrhs_nn : 0 ≤ (n : ℝ) * macWilliamsLimitConst k ^ n := by positivity
  rw [Real.norm_of_nonneg hrhs_nn]
  by_cases hdvd : (k - 1) ∣ n
  · rw [ite_eq_left hdvd, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hbound := ncard_codeBasedSizes_le hk hn hdvd
    have hlin : (n / (k - 1) + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
        have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hdiv_le : (n : ℝ) / ((k : ℝ) - 1) ≤ (n : ℝ) :=
        div_le_self (Nat.cast_nonneg n) hk1
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc ((codeBasedSizes n k).ncard : ℝ)
        ≤ (n / (k - 1) + 1 : ℝ) * macWilliamsLimitConst k ^ n := hbound
      _ ≤ (2 * (n : ℝ)) * macWilliamsLimitConst k ^ n :=
          mul_le_mul_of_nonneg_right hlin (pow_nonneg hc_pos.le n)
      _ = 2 * ((n : ℝ) * macWilliamsLimitConst k ^ n) := by ring
  · rw [ite_eq_right hdvd, norm_zero]
    positivity

/-- MacWilliams limitation on the code-based construction: for $k \ge 3$, setting
$c_k = (2^{k-1} - 1)^{1/(k-1)}$, we have $c_k < 2$, the explicit bound
$\lvert\mathrm{codeBasedSizes}(n, k)\rvert \le (n/(k-1) + 1) c_k^n$ whenever $k - 1 \mid n$ and
$n \ge 1$, and the asymptotic bound $O(n c_k^n)$ as $n \to \infty$. -/
theorem cor_macWilliams_limit {k : ℕ} (hk : 3 ≤ k) :
    let c_k : ℝ := ((2 : ℝ) ^ (k - 1) - 1) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))
    c_k < 2 ∧
    (∀ n, 1 ≤ n → (k - 1) ∣ n →
      ((codeBasedSizes n k).ncard : ℝ) ≤ (n / (k - 1) + 1 : ℝ) * c_k ^ n) ∧
    ((fun n ↦ if (k - 1) ∣ n then ((codeBasedSizes n k).ncard : ℝ) else 0) =O[Filter.atTop]
      fun n ↦ (n : ℝ) * c_k ^ n) :=
  ⟨macWilliamsLimitConst_lt_two hk,
    fun _ hn hdvd ↦ ncard_codeBasedSizes_le hk hn hdvd,
    isBigO_codeBasedSizes hk⟩

end CountingBounds

/-! ### 4. Non-vacuity witness in $\mathrm{AG}(4, 2)$ -/

section NonVacuity

/-- Non-vacuity witness for the code-based construction: taking $\ell = 2$, $k = 3$, and the zero
code $C = \perp \le \mathbb{F}_2^2$ gives a nonempty, proper $[3, 1]$-avoider in $\mathbb{F}_2^4$
of cardinality $2^4 - 3^2 = 7$. -/
theorem nonvacuity_codeBasedAvoider_4 :
    let C : Submodule (ZMod 2) (Fin 2 → ZMod 2) := ⊥
    let S : Set (Fin 4 → ZMod 2) := codeBasedAvoider (k := 3) (C : Set (Fin 2 → ZMod 2))
    S.Nonempty ∧ S ≠ Set.univ ∧ IsKTAvoider 3 1 S ∧ S.ncard = 7 := by
  classical
  dsimp only
  refine ⟨?_, ?_, isKTAvoider_codeBasedAvoider (k := 3) (ℓ := 2) (by omega) (by omega) ⊥, ?_⟩
  · refine ⟨fun _ ↦ 1, ?_⟩
    rw [mem_codeBasedAvoider_iff, SetLike.mem_coe, Submodule.mem_bot]
    intro h
    have h0 : codeSignature (k := 3) (ℓ := 2) (fun _ : Fin 4 ↦ (1 : ZMod 2)) 0 = 0 := by
      rw [h]; rfl
    have h1 : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ codeBlockFlat (k := 3) (ℓ := 2) 0 := fun _ ↦ rfl
    rw [codeSignature_apply, codeBlockIndicator_apply, ite_eq_left h1] at h0
    exact one_ne_zero h0
  · intro h
    have h0 : (0 : Fin 4 → ZMod 2) ∈
        codeBasedAvoider (k := 3)
          ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2)) := by
      rw [h]; trivial
    rw [mem_codeBasedAvoider_iff, SetLike.mem_coe, Submodule.mem_bot] at h0
    apply h0
    ext i
    rw [codeSignature_apply, codeBlockIndicator_apply]
    have hnot : (0 : Fin 4 → ZMod 2) ∉ codeBlockFlat (k := 3) (ℓ := 2) i := fun hmem ↦ by
      have hz := hmem 0
      exact zero_ne_one hz
    exact ite_eq_right hnot
  · have hcard := ncard_codeBasedAvoider (k := 3)
      ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))
    have heval_int :
        ((weightEnumeratorEval ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))
            (1 : ℕ) 3 : ℕ) : ℤ) =
          weightEnumeratorEval ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))
            (1 : ℤ) 3 := by
      simp only [weightEnumeratorEval_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
        Nat.cast_id]
      rfl
    have heval9 :
        weightEnumeratorEval ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))
          (1 : ℤ) 3 = 9 := by
      rw [weightEnumeratorEval_eq_aeval]
      simp only [TauCeti.weightEnumerator_bot, Fintype.card_fin, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero]
      norm_num
    have heval_nat :
        weightEnumeratorEval ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) : Set (Fin 2 → ZMod 2))
          (1 : ℕ) 3 = 9 := by
      exact_mod_cast heval_int.trans heval9
    rw [hcard, show (2 ^ (3 - 1) - 1 : ℕ) = 3 by norm_num, heval_nat]
    norm_num

end NonVacuity

end Papers.arxiv_2505_24072

