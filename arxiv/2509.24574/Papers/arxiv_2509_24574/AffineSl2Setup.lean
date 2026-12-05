module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Loop
public import TauCeti.Algebra.Lie.Extension.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import Papers.arxiv_2509_24574.Section3Setup

/-!
# Setup for Whittaker Modules over the Affine Lie Algebra $\widehat{\mathfrak{sl}_2}$

Formalization of the $\mathfrak{sl}_2(\mathbb{C})$ basis and trace form, the untwisted affine
Lie algebra $\widehat{\mathfrak{sl}_2}$, the Whittaker pair
$(\widehat{\mathfrak{sl}_2}, \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{k})$,
and the PBW basis of $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ from Section 5 (lines 1225–1243)
of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The Lie Algebra $\mathfrak{sl}_2(\mathbb{C})$ and Invariant Symmetric Forms -/

/-- The complex Lie algebra $\mathfrak{sl}_2(\mathbb{C})$ of traceless $2 \times 2$ complex
matrices. -/
abbrev Sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

/-- Standard raising generator $\mathrm{e} = E_{01} \in \mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def sl2E : Sl2 := TauCeti.slFinTwoBasis ℂ 0

/-- Standard lowering generator $\mathrm{f} = E_{10} \in \mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def sl2F : Sl2 := TauCeti.slFinTwoBasis ℂ 1

/-- Standard Cartan generator $\mathrm{h} = E_{00} - E_{11} \in \mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def sl2H : Sl2 := TauCeti.slFinTwoBasis ℂ 2

@[simp]
theorem lie_sl2E_sl2F : ⁅sl2E, sl2F⁆ = sl2H :=
  TauCeti.lie_slFinTwoBasis_zero_one ℂ

@[simp]
theorem lie_sl2F_sl2E : ⁅sl2F, sl2E⁆ = -sl2H := by
  rw [← lie_skew, lie_sl2E_sl2F]

@[simp]
theorem lie_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E :=
  TauCeti.lie_slFinTwoBasis_two_zero ℂ

@[simp]
theorem lie_sl2E_sl2H : ⁅sl2E, sl2H⁆ = -((2 : ℂ) • sl2E) := by
  rw [← lie_skew, lie_sl2H_sl2E]

@[simp]
theorem lie_sl2H_sl2F : ⁅sl2H, sl2F⁆ = -((2 : ℂ) • sl2F) :=
  TauCeti.lie_slFinTwoBasis_two_one ℂ

@[simp]
theorem lie_sl2F_sl2H : ⁅sl2F, sl2H⁆ = (2 : ℂ) • sl2F := by
  rw [← neg_neg ((2 : ℂ) • sl2F), ← lie_sl2H_sl2F, lie_skew]

/-- For any Lie-invariant bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$,
$\Phi(\mathrm{e}, \mathrm{e}) = 0$. -/
theorem bilinForm_sl2E_sl2E (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) :
    Φ sl2E sl2E = 0 := by
  have h1 : Φ ⁅sl2H, sl2E⁆ sl2E = -(Φ sl2E ⁅sl2H, sl2E⁆) := hΦ sl2H sl2E sl2E
  rw [lie_sl2H_sl2E] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h4 : (4 : ℂ) * Φ sl2E sl2E = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- For any Lie-invariant bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$,
$\Phi(\mathrm{e}, \mathrm{h}) = 0$. -/
theorem bilinForm_sl2E_sl2H (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) :
    Φ sl2E sl2H = 0 := by
  have h1 : Φ ⁅sl2H, sl2E⁆ sl2H = -(Φ sl2E ⁅sl2H, sl2H⁆) := hΦ sl2H sl2E sl2H
  rw [lie_sl2H_sl2E, lie_self, map_zero] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, neg_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

/-- For any Lie-invariant bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$,
$\Phi(\mathrm{f}, \mathrm{f}) = 0$. -/
theorem bilinForm_sl2F_sl2F (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) :
    Φ sl2F sl2F = 0 := by
  have h1 : Φ ⁅sl2H, sl2F⁆ sl2F = -(Φ sl2F ⁅sl2H, sl2F⁆) := hΦ sl2H sl2F sl2F
  rw [lie_sl2H_sl2F] at h1
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  have h4 : (4 : ℂ) * Φ sl2F sl2F = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- For any Lie-invariant bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$,
$\Phi(\mathrm{f}, \mathrm{h}) = 0$. -/
theorem bilinForm_sl2F_sl2H (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) :
    Φ sl2F sl2H = 0 := by
  have h1 : Φ ⁅sl2H, sl2F⁆ sl2H = -(Φ sl2F ⁅sl2H, sl2H⁆) := hΦ sl2H sl2F sl2H
  rw [lie_sl2H_sl2F, lie_self, map_zero] at h1
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    neg_zero, neg_eq_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by norm_num)

/-- The canonical trace form $(X, Y) \mapsto \mathrm{tr}(XY)$ on $\mathfrak{sl}_2(\mathbb{C})$. -/
@[expose] noncomputable def sl2TraceForm : LinearMap.BilinForm ℂ Sl2 where
  toFun x :=
    { toFun := fun y ↦ (x.val * y.val).trace
      map_add' := fun y z ↦ by simp [mul_add, Matrix.trace_add]
      map_smul' := fun c y ↦ by simp [Matrix.trace_smul] }
  map_add' x y := by
    ext z
    simp [add_mul, Matrix.trace_add]
  map_smul' c x := by
    ext z
    simp [Matrix.trace_smul]

@[simp]
theorem sl2TraceForm_apply (x y : Sl2) : sl2TraceForm x y = (x.val * y.val).trace := rfl

theorem sl2TraceForm_isSymm : sl2TraceForm.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [sl2TraceForm_apply]
  exact Matrix.trace_mul_comm x.val y.val

theorem sl2TraceForm_lieInvariant : sl2TraceForm.lieInvariant Sl2 := by
  intro x y z
  simp only [sl2TraceForm_apply, LieAlgebra.SpecialLinear.sl_bracket, sub_mul, mul_sub,
    Matrix.trace_sub]
  rw [mul_assoc, Matrix.trace_mul_comm x.val (y.val * z.val), mul_assoc y.val z.val x.val,
    ← mul_assoc y.val x.val z.val]
  ring

theorem sl2TraceForm_sl2E_sl2F : sl2TraceForm sl2E sl2F = 1 := by
  simp [sl2TraceForm_apply, sl2E, sl2F]

theorem sl2TraceForm_nondegenerate :
    ∀ x : Sl2, (∀ y : Sl2, sl2TraceForm x y = 0) → x = 0 := by
  intro x hx
  have he := hx sl2E
  have hf := hx sl2F
  have hh := hx sl2H
  simp only [sl2TraceForm_apply, sl2E, sl2F, sl2H, TauCeti.slFinTwoBasis_zero,
    TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_singleSubSingle,
    Matrix.single_apply, Matrix.sub_apply] at he hf hh
  norm_num at he hf hh
  have hx11 : x.val 1 1 = -x.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero x
  have hx11' : x.val 1 1 = 0 := by rw [hx11, hh, neg_zero]
  refine Subtype.ext ?_
  ext a b
  fin_cases a <;> fin_cases b
  · exact hh
  · exact hf
  · exact he
  · exact hx11'

/-! ### 2. The Affine Lie Algebra $\widehat{\mathfrak{sl}_2}$ and its Generators -/

/-- The 2-cocycle on the loop algebra $\mathfrak{sl}_2 \otimes \mathbb{C}[t, t^{-1}]$ induced by
an invariant symmetric bilinear form $\Phi$ on $\mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable abbrev AffineSl2Cocycle (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :=
  LieAlgebra.LoopAlgebra.twoCocycleOfBilinear ℂ ℤ Sl2 Φ hΦ hΦs

/-- The untwisted affine Lie algebra
$\widehat{\mathfrak{sl}_2} = \mathfrak{sl}_2 \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathbb{C}\mathbf{k}$ associated to an invariant symmetric bilinear form $\Phi$ on
$\mathfrak{sl}_2(\mathbb{C})$. -/
abbrev AffineSl2 (Φ : LinearMap.BilinForm ℂ Sl2)
    (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm) :=
  LieAlgebra.ofTwoCocycle (AffineSl2Cocycle Φ hΦ hΦs)

section AffineSl2Setup

variable (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)

/-- The loop element $x \otimes t^k \in \widehat{\mathfrak{sl}_2}$ for $x \in \mathfrak{sl}_2$ and
$k \in \mathbb{Z}$. -/
@[expose] noncomputable def affineSl2Loop (x : Sl2) (k : ℤ) : AffineSl2 Φ hΦ hΦs :=
  LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs) (AddMonoidAlgebra.single k 1 ⊗ₜ[ℂ] x, 0)

/-- The basis element $\mathrm{e} \otimes t^k \in \widehat{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def eLoop (k : ℤ) : AffineSl2 Φ hΦ hΦs :=
  affineSl2Loop Φ hΦ hΦs sl2E k

/-- The basis element $\mathrm{f} \otimes t^k \in \widehat{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def fLoop (k : ℤ) : AffineSl2 Φ hΦ hΦs :=
  affineSl2Loop Φ hΦ hΦs sl2F k

/-- The basis element $\mathrm{h} \otimes t^k \in \widehat{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def hLoop (k : ℤ) : AffineSl2 Φ hΦ hΦs :=
  affineSl2Loop Φ hΦ hΦs sl2H k

/-- The canonical central element $\mathbf{k} \in \widehat{\mathfrak{sl}_2}$. -/
@[expose] noncomputable def kCenter : AffineSl2 Φ hΦ hΦs :=
  LieAlgebra.ofTwoCocycle.centralElement (AffineSl2Cocycle Φ hΦ hΦs)

@[simp]
theorem lie_kCenter_right (z : AffineSl2 Φ hΦ hΦs) : ⁅z, kCenter Φ hΦ hΦs⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℂ (AffineSl2 Φ hΦ hΦs) (AffineSl2 Φ hΦ hΦs)
    (kCenter Φ hΦ hΦs)).mp
    (LieAlgebra.ofTwoCocycle.centralElement_mem_center (AffineSl2Cocycle Φ hΦ hΦs)) z

@[simp]
theorem lie_kCenter_left (z : AffineSl2 Φ hΦ hΦs) : ⁅kCenter Φ hΦ hΦs, z⁆ = 0 := by
  rw [← lie_skew, lie_kCenter_right, neg_zero]

/-- General Lie bracket $[x \otimes t^k, y \otimes t^l]$ in $\widehat{\mathfrak{sl}_2}$. -/
theorem lie_affineSl2Loop (x y : Sl2) (k l : ℤ) :
    ⁅affineSl2Loop Φ hΦ hΦs x k, affineSl2Loop Φ hΦ hΦs y l⁆ =
      affineSl2Loop Φ hΦ hΦs ⁅x, y⁆ (k + l) +
        (if k + l = 0 then (l : ℂ) * Φ x y else 0) • kCenter Φ hΦ hΦs := by
  let c := AffineSl2Cocycle Φ hΦ hΦs
  have h1 :
      ⁅affineSl2Loop Φ hΦ hΦs x k, affineSl2Loop Φ hΦ hΦs y l⁆ =
        LieAlgebra.ofProd c
          (⁅AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x,
              AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y⁆,
            (c : LieModule.Cohomology.twoCochain ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2)
                (_root_.TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ))
              (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x)
              (AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y)) := by
    apply (LieAlgebra.ofProd c).symm.injective
    simp only [affineSl2Loop, LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply,
      trivial_lie_zero, sub_zero, add_zero]
    rfl
  have hloop_br :
      ⁅AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x,
          AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y⁆ =
        AddMonoidAlgebra.single (k + l) (1 : ℂ) ⊗ₜ[ℂ] ⁅x, y⁆ := by
    simp only [LieAlgebra.ExtendScalars.bracket_tmul,
      AddMonoidAlgebra.single_mul_single, one_mul]
  have hcocycle :
      _root_.TrivialLieModule.equiv ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ
          ((c : LieModule.Cohomology.twoCochain ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2)
              (_root_.TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ))
            (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] x)
            (AddMonoidAlgebra.single l (1 : ℂ) ⊗ₜ[ℂ] y)) =
        if k + l = 0 then (l : ℂ) * Φ x y else 0 := by
    simp only [c, LieAlgebra.LoopAlgebra.twoCocycleOfBilinear_coe,
      LieAlgebra.LoopAlgebra.twoCochainOfBilinear_apply_apply,
      LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
      LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, zsmul_eq_mul]
    by_cases hkl : k + l = 0
    · have hneg : -l = k := by omega
      simp [hkl, hneg]
    · have hneg : k ≠ -l := by omega
      simp [hkl, hneg]
  rw [h1, hloop_br, LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement, hcocycle]
  rfl

@[simp]
theorem lie_eLoop_eLoop (k l : ℤ) :
    ⁅eLoop Φ hΦ hΦs k, eLoop Φ hΦ hΦs l⁆ = 0 := by
  rw [eLoop, eLoop, lie_affineSl2Loop, lie_self, bilinForm_sl2E_sl2E Φ hΦ]
  simp only [mul_zero, ite_self, zero_smul, add_zero]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  simp [affineSl2Loop]

@[simp]
theorem lie_eLoop_hLoop (k l : ℤ) :
    ⁅eLoop Φ hΦ hΦs k, hLoop Φ hΦ hΦs l⁆ = (-2 : ℂ) • eLoop Φ hΦ hΦs (k + l) := by
  rw [eLoop, hLoop, lie_affineSl2Loop, lie_sl2E_sl2H, bilinForm_sl2E_sl2H Φ hΦ]
  simp only [mul_zero, ite_self, zero_smul, add_zero]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  simp only [affineSl2Loop, eLoop, ← LieAlgebra.of_smul, Equiv.symm_apply_apply,
    Prod.smul_mk, smul_zero, TensorProduct.tmul_smul, ← neg_smul]

@[simp]
theorem lie_hLoop_eLoop (k l : ℤ) :
    ⁅hLoop Φ hΦ hΦs k, eLoop Φ hΦ hΦs l⁆ = (2 : ℂ) • eLoop Φ hΦ hΦs (k + l) := by
  rw [← lie_skew, lie_eLoop_hLoop, add_comm l k, neg_smul, neg_neg]

@[simp]
theorem lie_eLoop_fLoop (k l : ℤ) :
    ⁅eLoop Φ hΦ hΦs k, fLoop Φ hΦ hΦs l⁆ =
      hLoop Φ hΦ hΦs (k + l) +
        (if k + l = 0 then (l : ℂ) * Φ sl2E sl2F else 0) • kCenter Φ hΦ hΦs := by
  rw [eLoop, fLoop, lie_affineSl2Loop, lie_sl2E_sl2F]
  rfl

@[simp]
theorem lie_fLoop_eLoop (k l : ℤ) :
    ⁅fLoop Φ hΦ hΦs k, eLoop Φ hΦ hΦs l⁆ =
      -hLoop Φ hΦ hΦs (k + l) +
        (if k + l = 0 then (l : ℂ) * Φ sl2F sl2E else 0) • kCenter Φ hΦ hΦs := by
  rw [← lie_skew, lie_eLoop_fLoop, add_comm l k, neg_add, ← neg_smul, hΦs.eq sl2F sl2E]
  by_cases hkl : k + l = 0
  · have hk : k = -l := by omega
    simp [hk]
  · simp [hkl]

@[simp]
theorem lie_hLoop_hLoop (k l : ℤ) :
    ⁅hLoop Φ hΦ hΦs k, hLoop Φ hΦ hΦs l⁆ =
      (if k + l = 0 then (l : ℂ) * Φ sl2H sl2H else 0) • kCenter Φ hΦ hΦs := by
  rw [hLoop, hLoop, lie_affineSl2Loop, lie_self]
  have h0 : affineSl2Loop Φ hΦ hΦs 0 (k + l) = 0 := by
    apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
    simp [affineSl2Loop]
  rw [h0, zero_add]

@[simp]
theorem lie_hLoop_fLoop (k l : ℤ) :
    ⁅hLoop Φ hΦ hΦs k, fLoop Φ hΦ hΦs l⁆ = (-2 : ℂ) • fLoop Φ hΦ hΦs (k + l) := by
  have hFH : Φ sl2H sl2F = 0 := by
    rw [hΦs.eq]
    exact bilinForm_sl2F_sl2H Φ hΦ
  rw [hLoop, fLoop, lie_affineSl2Loop, lie_sl2H_sl2F, hFH]
  simp only [mul_zero, ite_self, zero_smul, add_zero]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  simp only [affineSl2Loop, fLoop, ← LieAlgebra.of_smul, Equiv.symm_apply_apply,
    Prod.smul_mk, smul_zero, TensorProduct.tmul_smul, ← neg_smul]

@[simp]
theorem lie_fLoop_hLoop (k l : ℤ) :
    ⁅fLoop Φ hΦ hΦs k, hLoop Φ hΦ hΦs l⁆ = (2 : ℂ) • fLoop Φ hΦ hΦs (k + l) := by
  rw [← lie_skew, lie_hLoop_fLoop, add_comm l k, neg_smul, neg_neg]

@[simp]
theorem lie_fLoop_fLoop (k l : ℤ) :
    ⁅fLoop Φ hΦ hΦs k, fLoop Φ hΦ hΦs l⁆ = 0 := by
  rw [fLoop, fLoop, lie_affineSl2Loop, lie_self, bilinForm_sl2F_sl2F Φ hΦ]
  simp only [mul_zero, ite_self, zero_smul, add_zero]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  simp [affineSl2Loop]

/-- Index type for the standard basis
$\{\mathrm{e} \otimes t^k, \mathrm{h} \otimes t^k, \mathrm{f} \otimes t^k \mid k \in \mathbb{Z}\}
\cup \{\mathbf{k}\}$ of $\widehat{\mathfrak{sl}_2}$. -/
inductive AffineSl2Idx : Type
  | eIdx (k : ℤ)
  | hIdx (k : ℤ)
  | fIdx (k : ℤ)
  | kIdx
  deriving DecidableEq

private def affineSl2IdxEquiv : AffineSl2Idx ≃ (ℤ × Fin 3) ⊕ Unit where
  toFun
    | .eIdx k => Sum.inl (k, 0)
    | .fIdx k => Sum.inl (k, 1)
    | .hIdx k => Sum.inl (k, 2)
    | .kIdx => Sum.inr ()
  invFun
    | Sum.inl (k, 0) => .eIdx k
    | Sum.inl (k, 1) => .fIdx k
    | Sum.inl (k, 2) => .hIdx k
    | Sum.inr () => .kIdx
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, i⟩ | ⟨⟩
    · fin_cases i <;> rfl
    · rfl

/-- The standard `ℂ`-basis of $\widehat{\mathfrak{sl}_2}$. -/
noncomputable def affineSl2Basis : Module.Basis AffineSl2Idx ℂ (AffineSl2 Φ hΦ hΦs) :=
  let bLoop : Module.Basis (ℤ × Fin 3) ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) :=
    (AddMonoidAlgebra.basis ℤ ℂ).tensorProduct (TauCeti.slFinTwoBasis ℂ)
  let bCenter : Module.Basis Unit ℂ
      (_root_.TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ) :=
    (Module.Basis.singleton Unit ℂ).map
      (_root_.TrivialLieModule.equiv ℂ (LieAlgebra.loopAlgebra ℂ ℤ Sl2) ℂ).symm
  ((bLoop.prod bCenter).reindex affineSl2IdxEquiv.symm).map
    (LieAlgebra.ofProdLinearEquiv (AffineSl2Cocycle Φ hΦ hΦs))

@[simp]
theorem affineSl2Basis_eIdx (k : ℤ) :
    affineSl2Basis Φ hΦ hΦs (.eIdx k) = eLoop Φ hΦ hΦs k := by
  rw [affineSl2Basis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp [affineSl2IdxEquiv, eLoop, affineSl2Loop, sl2E]

@[simp]
theorem affineSl2Basis_fIdx (k : ℤ) :
    affineSl2Basis Φ hΦ hΦs (.fIdx k) = fLoop Φ hΦ hΦs k := by
  rw [affineSl2Basis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp [affineSl2IdxEquiv, fLoop, affineSl2Loop, sl2F]

@[simp]
theorem affineSl2Basis_hIdx (k : ℤ) :
    affineSl2Basis Φ hΦ hΦs (.hIdx k) = hLoop Φ hΦ hΦs k := by
  rw [affineSl2Basis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp [affineSl2IdxEquiv, hLoop, affineSl2Loop, sl2H]

@[simp]
theorem affineSl2Basis_kIdx :
    affineSl2Basis Φ hΦ hΦs .kIdx = kCenter Φ hΦ hΦs := by
  rw [affineSl2Basis, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  apply (LieAlgebra.ofProd (AffineSl2Cocycle Φ hΦ hΦs)).symm.injective
  simp [affineSl2IdxEquiv, kCenter]

/-! ### 3. Whittaker Pair $(\widehat{\mathfrak{sl}_2}, \mathrm{e}\otimes\mathcal{A} \oplus
\mathbb{C}\mathbf{k})$ and PBW Basis -/

/-- The abelian Lie subalgebra
$\mathfrak{a} = \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{k} \subseteq
\widehat{\mathfrak{sl}_2}$. -/
noncomputable def affineSl2Subalg : LieSubalgebra ℂ (AffineSl2 Φ hΦ hΦs) where
  __ := Submodule.span ℂ ({kCenter Φ hΦ hΦs} ∪ Set.range (eLoop Φ hΦ hΦs))
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hu with rfl | ⟨k, rfl⟩ <;> rcases hv with rfl | ⟨l, rfl⟩
        · simp
        · simp
        · simp
        · rw [lie_eLoop_eLoop]; exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

theorem kCenter_mem_affineSl2Subalg :
    kCenter Φ hΦ hΦs ∈ affineSl2Subalg Φ hΦ hΦs :=
  Submodule.subset_span (Or.inl rfl)

theorem eLoop_mem_affineSl2Subalg (k : ℤ) :
    eLoop Φ hΦ hΦs k ∈ affineSl2Subalg Φ hΦ hΦs :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

/-- The subalgebra $\mathfrak{a} = \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathbb{C}\mathbf{k}$ is commutative. -/
theorem lie_affineSl2Subalg_eq_zero (x y : affineSl2Subalg Φ hΦ hΦs) :
    ⁅x, y⁆ = 0 := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  apply Subtype.ext
  change ⁅x, y⁆ = 0
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hu with rfl | ⟨k, rfl⟩ <;> rcases hv with rfl | ⟨l, rfl⟩ <;> simp
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [lie_smul, ih, smul_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [smul_lie, ih, smul_zero]

/-- The complementary submodule
$\mathfrak{b} = \mathrm{h} \otimes \mathbb{C}[t, t^{-1}] \oplus
\mathrm{f} \otimes \mathbb{C}[t, t^{-1}] \subseteq \widehat{\mathfrak{sl}_2}$. -/
noncomputable def affineSl2Compl : Submodule ℂ (AffineSl2 Φ hΦ hΦs) :=
  Submodule.span ℂ (Set.range (hLoop Φ hΦ hΦs) ∪ Set.range (fLoop Φ hΦ hΦs))

theorem hLoop_mem_affineSl2Compl (k : ℤ) :
    hLoop Φ hΦ hΦs k ∈ affineSl2Compl Φ hΦ hΦs :=
  Submodule.subset_span (Or.inl ⟨k, rfl⟩)

theorem fLoop_mem_affineSl2Compl (k : ℤ) :
    fLoop Φ hΦ hΦs k ∈ affineSl2Compl Φ hΦ hΦs :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

private def isComplIdx : AffineSl2Idx → Prop
  | .hIdx _ | .fIdx _ => True
  | .eIdx _ | .kIdx => False

private lemma affineSl2Compl_eq_span_idx :
    affineSl2Compl Φ hΦ hΦs =
      Submodule.span ℂ (affineSl2Basis Φ hΦ hΦs '' {i | isComplIdx i}) := by
  apply le_antisymm
  · rw [affineSl2Compl, Submodule.span_le]
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨.hIdx k, trivial, affineSl2Basis_hIdx Φ hΦ hΦs k⟩
    · exact Submodule.subset_span ⟨.fIdx k, trivial, affineSl2Basis_fIdx Φ hΦ hΦs k⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | hIdx k =>
      rw [affineSl2Basis_hIdx]
      exact hLoop_mem_affineSl2Compl Φ hΦ hΦs k
    | fIdx k =>
      rw [affineSl2Basis_fIdx]
      exact fLoop_mem_affineSl2Compl Φ hΦ hΦs k
    | eIdx _ | kIdx => exact absurd hi id

private lemma affineSl2Subalg_eq_span_compl_idx :
    (affineSl2Subalg Φ hΦ hΦs : Submodule ℂ (AffineSl2 Φ hΦ hΦs)) =
      Submodule.span ℂ (affineSl2Basis Φ hΦ hΦs '' {i | ¬ isComplIdx i}) := by
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨.kIdx, by simp [isComplIdx], affineSl2Basis_kIdx Φ hΦ hΦs⟩
    · exact Submodule.subset_span ⟨.eIdx k, by simp [isComplIdx], affineSl2Basis_eIdx Φ hΦ hΦs k⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | eIdx k =>
      rw [affineSl2Basis_eIdx]
      exact eLoop_mem_affineSl2Subalg Φ hΦ hΦs k
    | kIdx =>
      rw [affineSl2Basis_kIdx]
      exact kCenter_mem_affineSl2Subalg Φ hΦ hΦs
    | hIdx _ | fIdx _ => exact absurd trivial hi

private lemma isCompl_basis_span_compl_sl2 {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) :
    IsCompl (Submodule.span ℂ (b '' s)) (Submodule.span ℂ (b '' {i | i ∉ s})) := by
  classical
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    have hcoeff1 : ∀ y ∈ Submodule.span ℂ (b '' s), ∀ i ∉ s, (b.repr y) i = 0 := by
      intro y hy i hi
      induction hy using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, hj, rfl⟩
        rw [b.repr_self, Finsupp.single_apply]
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hji]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, Finsupp.add_apply, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [map_smul, Finsupp.smul_apply, ih, smul_zero]
    have hcoeff2 : ∀ y ∈ Submodule.span ℂ (b '' {i | i ∉ s}), ∀ i ∈ s, (b.repr y) i = 0 := by
      intro y hy i hi
      induction hy using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, hj, rfl⟩
        rw [b.repr_self, Finsupp.single_apply]
        have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [hji]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, Finsupp.add_apply, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [map_smul, Finsupp.smul_apply, ih, smul_zero]
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    rw [Submodule.mem_bot]
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    by_cases hi : i ∈ s
    · exact hcoeff2 x hx2 i hi
    · exact hcoeff1 x hx1 i hi
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    · exact Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

/-- Direct sum decomposition $\widehat{\mathfrak{sl}_2} = \mathfrak{b} \oplus \mathfrak{a}$. -/
theorem isCompl_affineSl2Compl_affineSl2Subalg :
    IsCompl (affineSl2Compl Φ hΦ hΦs)
      (affineSl2Subalg Φ hΦ hΦs : Submodule ℂ (AffineSl2 Φ hΦ hΦs)) := by
  rw [affineSl2Compl_eq_span_idx, affineSl2Subalg_eq_span_compl_idx]
  exact isCompl_basis_span_compl_sl2 (affineSl2Basis Φ hΦ hΦs) {i | isComplIdx i}

private noncomputable def affineSl2Upper : Submodule ℂ (AffineSl2 Φ hΦ hΦs) :=
  Submodule.span ℂ
    ({kCenter Φ hΦ hΦs} ∪ Set.range (eLoop Φ hΦ hΦs) ∪ Set.range (hLoop Φ hΦ hΦs))

private lemma lie_affineSl2Subalg_mem_upper {x z : AffineSl2 Φ hΦ hΦs}
    (hx : x ∈ affineSl2Subalg Φ hΦ hΦs) :
    ⁅x, z⁆ ∈ affineSl2Upper Φ hΦ hΦs := by
  rw [← (affineSl2Basis Φ hΦ hΦs).linearCombination_repr z, Finsupp.linearCombination_apply,
    Finsupp.sum, lie_sum]
  refine Submodule.sum_mem (affineSl2Upper Φ hΦ hΦs) fun i _ ↦ ?_
  rw [lie_smul]
  refine Submodule.smul_mem (affineSl2Upper Φ hΦ hΦs) _ ?_
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨k, rfl⟩
    · simp
    · cases i with
      | eIdx l => simp
      | kIdx => simp
      | hIdx l =>
        rw [affineSl2Basis_hIdx, lie_eLoop_hLoop]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inl (Or.inr ⟨k + l, rfl⟩)))
      | fIdx l =>
        rw [affineSl2Basis_fIdx, lie_eLoop_fLoop]
        exact Submodule.add_mem _
          (Submodule.subset_span (Or.inr ⟨k + l, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl rfl))))
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

private lemma lie_affineSl2Subalg_upper_mem_subalg {x y : AffineSl2 Φ hΦ hΦs}
    (hx : x ∈ affineSl2Subalg Φ hΦ hΦs) (hy : y ∈ affineSl2Upper Φ hΦ hΦs) :
    ⁅x, y⁆ ∈ affineSl2Subalg Φ hΦ hΦs := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    rcases hv with (rfl | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · exact (affineSl2Subalg Φ hΦ hΦs).lie_mem hx (kCenter_mem_affineSl2Subalg Φ hΦ hΦs)
    · exact (affineSl2Subalg Φ hΦ hΦs).lie_mem hx (eLoop_mem_affineSl2Subalg Φ hΦ hΦs l)
    · induction hx using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl | ⟨k, rfl⟩
        · simp
        · rw [lie_eLoop_hLoop]
          exact Submodule.smul_mem
            (affineSl2Subalg Φ hΦ hΦs : Submodule ℂ (AffineSl2 Φ hΦ hΦs)) (-2 : ℂ)
            (eLoop_mem_affineSl2Subalg Φ hΦ hΦs (k + l))
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih

/-- **Section 5 (line 1234)**:
$(\widehat{\mathfrak{sl}_2}, \mathrm{e}\otimes\mathbb{C}[t,t^{-1}]\oplus\mathbb{C}\mathbf{k})$
is a Whittaker pair. -/
theorem affineSl2WhittakerPair :
    IsWhittakerPair (AffineSl2 Φ hΦ hΦs) (affineSl2Subalg Φ hΦ hΦs) := by
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨2, fun xs hxs ↦ ?_⟩
    rcases xs with _ | ⟨x₂, _ | ⟨x₁, _ | ⟨_, _⟩⟩⟩
    · simp at hxs
    · simp at hxs
    · simp only [List.foldr_cons, List.foldr_nil]
      change Submodule.Quotient.mk
        ⁅(x₂ : AffineSl2 Φ hΦ hΦs), ⁅(x₁ : AffineSl2 Φ hΦ hΦs), z⁆⁆ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact lie_affineSl2Subalg_upper_mem_subalg Φ hΦ hΦs x₂.property
        (lie_affineSl2Subalg_mem_upper Φ hΦ hΦs x₁.property)
    · simp at hxs
  · rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_iInf] at hx
    have hx1 := hx 1
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hx1
    have htriv :
        ⁅(⊤ : LieIdeal ℂ (affineSl2Subalg Φ hΦ hΦs)),
          (⊤ : LieIdeal ℂ (affineSl2Subalg Φ hΦ hΦs))⁆ = ⊥ := by
      rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
      rintro _ ⟨u, v, _, rfl⟩
      rw [lie_affineSl2Subalg_eq_zero]
      exact Submodule.zero_mem _
    rwa [htriv] at hx1

/-- Degree tags for the complementary submodule $\mathfrak{b}$: `hDeg` (`1`) is ordered above
`fDeg` (`0`) so that $\mathrm{h}$-generators precede $\mathrm{f}$-generators in sorted PBW
monomials. -/
inductive Sl2ComplDeg : Type
  | fDeg
  | hDeg
  deriving DecidableEq

instance : LT Sl2ComplDeg where
  lt a b := a = .fDeg ∧ b = .hDeg

instance : LE Sl2ComplDeg where
  le a b := a = b ∨ (a = .fDeg ∧ b = .hDeg)

instance : DecidableRel (· ≤ · : Sl2ComplDeg → Sl2ComplDeg → Prop)
  | .fDeg, .fDeg => isTrue (Or.inl rfl)
  | .fDeg, .hDeg => isTrue (Or.inr ⟨rfl, rfl⟩)
  | .hDeg, .fDeg => isFalse (by rintro (h | ⟨h, _⟩) <;> cases h)
  | .hDeg, .hDeg => isTrue (Or.inl rfl)

instance : DecidableRel (· < · : Sl2ComplDeg → Sl2ComplDeg → Prop)
  | .fDeg, .hDeg => isTrue ⟨rfl, rfl⟩
  | .fDeg, .fDeg => isFalse (by rintro ⟨_, h⟩; cases h)
  | .hDeg, .fDeg => isFalse (by rintro ⟨h, _⟩; cases h)
  | .hDeg, .hDeg => isFalse (by rintro ⟨h, _⟩; cases h)

instance : LinearOrder Sl2ComplDeg where
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [LE.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [LE.le]
  le_total a b := by
    cases a <;> cases b <;> simp [LE.le]
  lt_iff_le_not_ge a b := by
    cases a <;> cases b <;> simp [LT.lt, LE.le]
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance

@[simp]
theorem fDeg_lt_hDeg : Sl2ComplDeg.fDeg < Sl2ComplDeg.hDeg := ⟨rfl, rfl⟩

private noncomputable def basisOfSubmoduleSpanSl2 {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) :
    Module.Basis s ℂ (Submodule.span ℂ (b '' s)) :=
  (Module.Basis.span
    (b.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (Set.image_eq_range b s).symm))

private lemma coe_basisOfSubmoduleSpanSl2 {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) (x : s) :
    (basisOfSubmoduleSpanSl2 b s x : M) = b x.1 := by
  simp only [basisOfSubmoduleSpanSl2, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]
  rfl

/-- Ordered `ℂ`-basis of $\mathfrak{b} = \mathrm{h}\otimes\mathcal{A} \oplus
\mathrm{f}\otimes\mathcal{A}$ indexed by `PBWMode Sl2ComplDeg`. -/
noncomputable def affineSl2ComplBasis :
    Module.Basis (PBWMode Sl2ComplDeg) ℂ (affineSl2Compl Φ hΦ hΦs) :=
  let eSub := basisOfSubmoduleSpanSl2 (affineSl2Basis Φ hΦ hΦs) {i | isComplIdx i}
  let eDom : PBWMode Sl2ComplDeg ≃ {i | isComplIdx i} :=
    { toFun := fun p ↦ match p.deg with
        | .hDeg => ⟨.hIdx p.mode, trivial⟩
        | .fDeg => ⟨.fIdx p.mode, trivial⟩
      invFun := fun i ↦ match i.1 with
        | .hIdx k => ⟨.hDeg, k⟩
        | .fIdx k => ⟨.fDeg, k⟩
        | .eIdx _ => ⟨.fDeg, 0⟩
        | .kIdx => ⟨.fDeg, 0⟩
      left_inv := fun ⟨d, k⟩ ↦ by cases d <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by cases i <;> simp [isComplIdx] at hi ⊢ }
  (eSub.reindex eDom.symm).map
    (LinearEquiv.ofEq _ _ (affineSl2Compl_eq_span_idx Φ hΦ hΦs).symm)

@[simp]
theorem coe_affineSl2ComplBasis_hDeg (k : ℤ) :
    (affineSl2ComplBasis Φ hΦ hΦs ⟨.hDeg, k⟩ : AffineSl2 Φ hΦ hΦs) = hLoop Φ hΦ hΦs k := by
  rw [affineSl2ComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSl2]
  exact affineSl2Basis_hIdx Φ hΦ hΦs k

@[simp]
theorem coe_affineSl2ComplBasis_fDeg (k : ℤ) :
    (affineSl2ComplBasis Φ hΦ hΦs ⟨.fDeg, k⟩ : AffineSl2 Φ hΦ hΦs) = fLoop Φ hΦ hΦs k := by
  rw [affineSl2ComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSl2]
  exact affineSl2Basis_fIdx Φ hΦ hΦs k

/-- Ordered `ℂ`-basis of $\mathfrak{a} = \mathrm{e}\otimes\mathcal{A} \oplus
\mathbb{C}\mathbf{k}$ indexed by `WithBot ℤ` (`⊥ ↦ k`, `(k : WithBot ℤ) ↦ e ⊗ t^k`). -/
noncomputable def affineSl2SubalgBasis :
    Module.Basis (WithBot ℤ) ℂ (affineSl2Subalg Φ hΦ hΦs) :=
  let eSub := basisOfSubmoduleSpanSl2 (affineSl2Basis Φ hΦ hΦs) {i | ¬ isComplIdx i}
  let eDom : WithBot ℤ ≃ {i | ¬ isComplIdx i} :=
    { toFun := fun o ↦ match o with
        | ⊥ => ⟨AffineSl2Idx.kIdx, by simp [isComplIdx]⟩
        | (k : ℤ) => ⟨AffineSl2Idx.eIdx k, by simp [isComplIdx]⟩
      invFun := fun i ↦ match i.1 with
        | .kIdx => ⊥
        | .eIdx k => (k : WithBot ℤ)
        | .hIdx _ => ⊥
        | .fIdx _ => ⊥
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by cases i <;> simp [isComplIdx] at hi ⊢ }
  (eSub.reindex eDom.symm).map
    (LinearEquiv.ofEq _ _ (affineSl2Subalg_eq_span_compl_idx Φ hΦ hΦs).symm)

@[simp]
theorem coe_affineSl2SubalgBasis_bot :
    (affineSl2SubalgBasis Φ hΦ hΦs ⊥ : AffineSl2 Φ hΦ hΦs) = kCenter Φ hΦ hΦs := by
  rw [affineSl2SubalgBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSl2]
  exact affineSl2Basis_kIdx Φ hΦ hΦs

@[simp]
theorem coe_affineSl2SubalgBasis_coe (k : ℤ) :
    (affineSl2SubalgBasis Φ hΦ hΦs (k : WithBot ℤ) : AffineSl2 Φ hΦ hΦs) =
      eLoop Φ hΦ hΦs k := by
  rw [affineSl2SubalgBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSl2]
  exact affineSl2Basis_eIdx Φ hΦ hΦs k

/-- **Section 5 (lines 1235–1240)**: the Whittaker function on
$\mathfrak{a} = \mathrm{e} \otimes \mathbb{C}[t, t^{-1}] \oplus \mathbb{C}\mathbf{k}$
determined by $\phi \in \mathcal{A}^*$ and $\dot{k} \in \mathbb{C}$ via
$\mathrm{e} \otimes t^k \mapsto \phi(t^k)$ and $\mathbf{k} \mapsto \dot{k}$. -/
noncomputable def affineSl2WhittakerFun (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    WhittakerFunction (affineSl2Subalg Φ hΦ hΦs) :=
  WhittakerFunction.mkOfLinear
    ((affineSl2SubalgBasis Φ hΦ hΦs).constr ℂ fun o : WithBot ℤ ↦
      match o with
      | ⊥ => kDot
      | (k : ℤ) => φ (LaurentPolynomial.T k))
    fun x y ↦ by
      rw [lie_affineSl2Subalg_eq_zero, map_zero]

@[simp]
theorem affineSl2WhittakerFun_apply_kCenter (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
      ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩ = kDot := by
  have hk : (⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩ :
      affineSl2Subalg Φ hΦ hΦs) = affineSl2SubalgBasis Φ hΦ hΦs ⊥ :=
    Subtype.ext (coe_affineSl2SubalgBasis_bot Φ hΦ hΦs).symm
  rw [hk, affineSl2WhittakerFun, WhittakerFunction.mkOfLinear_apply,
    Module.Basis.constr_basis]

@[simp]
theorem affineSl2WhittakerFun_apply_eLoop (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (k : ℤ) :
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
      ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩ =
      φ (LaurentPolynomial.T k) := by
  have he : (⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩ :
      affineSl2Subalg Φ hΦ hΦs) = affineSl2SubalgBasis Φ hΦ hΦs (k : WithBot ℤ) :=
    Subtype.ext (coe_affineSl2SubalgBasis_coe Φ hΦ hΦs k).symm
  rw [he, affineSl2WhittakerFun, WhittakerFunction.mkOfLinear_apply,
    Module.Basis.constr_basis]

/-- The PBW basis of $W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ indexed by
`PBWMode Sl2ComplDeg →₀ ℕ`. -/
@[expose] noncomputable def affineSl2PBWBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    Module.Basis (PBWMode Sl2ComplDeg →₀ ℕ) ℂ
      (UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
  pbwBasisVec (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
    (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs)

theorem affineSl2PBWBasis_apply (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) :
    affineSl2PBWBasis Φ hΦ hΦs φ kDot α =
      pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
        (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs))
        (α.toMultiset.sort (· ≤ ·)) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) :=
  pbwBasisVec_apply (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
    (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs) α

@[simp]
theorem affineSl2PBWBasis_zero (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    affineSl2PBWBasis Φ hΦ hΦs φ kDot 0 =
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) :=
  pbwBasisVec_zero (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
    (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs)

theorem whittakerGen_affineSl2_ne_zero (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) ≠ 0 := by
  rw [← affineSl2PBWBasis_zero Φ hΦ hΦs φ kDot]
  exact (affineSl2PBWBasis Φ hΦ hΦs φ kDot).ne_zero 0

end AffineSl2Setup

end Papers.arxiv_2509_24574
