module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yelda Gülfırat, Mehmet Ünver, "New
   generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators",
   arXiv:2510.15605 (v1), https://arxiv.org/abs/2510.15605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Orthopair and Circular Complex $q$-Rung Fuzzy Sets

This module formalizes the fuzzy set structures from Sections 2 and 3 of Gülfırat and Ünver
(arXiv:2510.15605v1):
- Intuitionistic fuzzy sets (Definition 1, reused via canonical `IntuitionisticFuzzy.AIFS`),
- $q$-rung orthopair fuzzy sets (Definition 2, `QROFS`),
- Circular intuitionistic fuzzy sets (Definition 3, `CIFS`),
- Circular complex intuitionistic fuzzy sets (Definition 4, `CCIFS`),
- Circular complex $q$-rung orthopair fuzzy values and sets (Definition 8, `CCQROFV`, `CCQROFS`),
  including their neutral functions and Pythagorean ($q = 2$) and Fermatean ($q = 3$)
  specializations,
- The concrete CCPFS example on a three-element set (Example 1, `example1`).
-/

public section

namespace Papers.arxiv_2510_15605

open unitInterval

/-! ### Section 2: Classical Orthopair and Circular Fuzzy Set Structures -/

/-- Definition 2 (`Paperlatex.tex:160-175`, Yager 2016): a `q`-rung orthopair fuzzy set
(`q`-ROFS) on `X` for a real exponent `q` (standing hypothesis `q ≥ 1`) consists of
`μ, ν : X → I` satisfying `(μ x)^q + (ν x)^q ≤ 1` for every `x : X`. -/
@[ext]
structure QROFS (X : Type*) (q : ℝ) where
  /-- Membership degree function `μ_A : X → [0, 1]`. -/
  μ : X → I
  /-- Non-membership degree function `ν_A : X → [0, 1]`. -/
  ν : X → I
  /-- `q`-rung orthopair condition `(μ_A(x))^q + (ν_A(x))^q ≤ 1`. -/
  rung_le_one : ∀ x : X, (μ x : ℝ) ^ q + (ν x : ℝ) ^ q ≤ 1

/-- The `q`-rung sum `(μ_A(x))^q + (ν_A(x))^q` of a `q`-ROFS lies in `[0, 1]`. -/
theorem QROFS.rung_mem_Icc {X : Type*} {q : ℝ} (A : QROFS X q) (x : X) :
    (A.μ x : ℝ) ^ q + (A.ν x : ℝ) ^ q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (Real.rpow_nonneg (A.μ x).2.1 q) (Real.rpow_nonneg (A.ν x).2.1 q),
    A.rung_le_one x⟩

/-- Pythagorean fuzzy sets (`q = 2` specialization of `QROFS`, `Paperlatex.tex:178-179`). -/
abbrev PFS (X : Type*) : Type _ := QROFS X 2

/-- Fermatean fuzzy sets (`q = 3` specialization of `QROFS`, `Paperlatex.tex:179`). -/
abbrev FFS (X : Type*) : Type _ := QROFS X 3

/-- For `q = 1`, `QROFS X 1` is equivalent to the canonical Atanassov intuitionistic fuzzy set
carrier `IntuitionisticFuzzy.AIFS X` (Definition 1, `Paperlatex.tex:144-158, 177`). -/
def aifsEquivQROFSOne (X : Type*) : IntuitionisticFuzzy.AIFS X ≃ QROFS X 1 where
  toFun A :=
    { μ := fun x ↦ ⟨A.mem x, A.mem_mem_Icc x⟩
      ν := fun x ↦ ⟨A.nonMem x, A.nonMem_mem_Icc x⟩
      rung_le_one := fun x ↦ by
        simpa only [Real.rpow_one] using A.mem_add_nonMem_le_one x }
  invFun A :=
    { mem := fun x ↦ (A.μ x : ℝ)
      nonMem := fun x ↦ (A.ν x : ℝ)
      mem_nonneg := fun x ↦ (A.μ x).2.1
      nonMem_nonneg := fun x ↦ (A.ν x).2.1
      mem_add_nonMem_le_one := fun x ↦ by
        simpa only [Real.rpow_one] using A.rung_le_one x }
  left_inv A := by
    ext x <;> rfl
  right_inv A := by
    ext x <;> rfl

@[simp]
lemma coe_aifsEquivQROFSOne_apply_μ {X : Type*} (A : IntuitionisticFuzzy.AIFS X) (x : X) :
    ((aifsEquivQROFSOne X A).μ x : ℝ) = A.mem x := by rfl

@[simp]
lemma coe_aifsEquivQROFSOne_apply_ν {X : Type*} (A : IntuitionisticFuzzy.AIFS X) (x : X) :
    ((aifsEquivQROFSOne X A).ν x : ℝ) = A.nonMem x := by rfl

@[simp]
lemma aifsEquivQROFSOne_symm_apply_mem {X : Type*} (A : QROFS X 1) (x : X) :
    ((aifsEquivQROFSOne X).symm A).mem x = (A.μ x : ℝ) := by rfl

@[simp]
lemma aifsEquivQROFSOne_symm_apply_nonMem {X : Type*} (A : QROFS X 1) (x : X) :
    ((aifsEquivQROFSOne X).symm A).nonMem x = (A.ν x : ℝ) := by rfl

/-- Increasing the rung exponent `0 < q₁ ≤ q₂` enlarges the admissible domain of `q`-ROFSs
(`Paperlatex.tex:179-181`). -/
def QROFS.castRung {X : Type*} {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : QROFS X q₁) :
    QROFS X q₂ where
  μ := A.μ
  ν := A.ν
  rung_le_one := fun x ↦ by
    have hμ : (A.μ x : ℝ) ^ q₂ ≤ (A.μ x : ℝ) ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_ge' (A.μ x).2.1 (A.μ x).2.2 hq₁.le hq
    have hν : (A.ν x : ℝ) ^ q₂ ≤ (A.ν x : ℝ) ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_ge' (A.ν x).2.1 (A.ν x).2.2 hq₁.le hq
    linarith [A.rung_le_one x]

@[simp]
lemma QROFS.castRung_μ {X : Type*} {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (A : QROFS X q₁) (x : X) : (A.castRung hq₁ hq).μ x = A.μ x := by rfl

@[simp]
lemma QROFS.castRung_ν {X : Type*} {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (A : QROFS X q₁) (x : X) : (A.castRung hq₁ hq).ν x = A.ν x := by rfl

/-- Definition 3 (`Paperlatex.tex:183-195`, Atanassov 2020): a circular intuitionistic fuzzy set
(CIFS) on `X` equips an `IntuitionisticFuzzy.AIFS X` with a constant radius `r ∈ [0, 1]`. -/
@[ext]
structure CIFS (X : Type*) extends IntuitionisticFuzzy.AIFS X where
  /-- Common radius `r ∈ [0, 1]` around each membership/non-membership pair. -/
  r : I

/-- Definition 4 (`Paperlatex.tex:197-224`, Garg et al. 2025): a circular complex intuitionistic
fuzzy set (CCIFS) on `X` assigns complex-valued membership `μ_A`, non-membership `ν_A`, and
radius `r_A` with real and imaginary parts in `[0, 1]` satisfying the intuitionistic bounds in
each component. -/
@[ext]
structure CCIFS (X : Type*) where
  /-- Real part of membership function `μ_A^{Re} : X → [0, 1]`. -/
  μRe : X → I
  /-- Imaginary part of membership function `μ_A^{Im} : X → [0, 1]`. -/
  μIm : X → I
  /-- Real part of non-membership function `ν_A^{Re} : X → [0, 1]`. -/
  νRe : X → I
  /-- Imaginary part of non-membership function `ν_A^{Im} : X → [0, 1]`. -/
  νIm : X → I
  /-- Real part of complex radius `r_A^{Re} : X → [0, 1]`. -/
  rRe : X → I
  /-- Imaginary part of complex radius `r_A^{Im} : X → [0, 1]`. -/
  rIm : X → I
  /-- Real-part orthopair bound `μ_A^{Re}(x) + ν_A^{Re}(x) ≤ 1`. -/
  re_sum_le_one : ∀ x : X, (μRe x : ℝ) + (νRe x : ℝ) ≤ 1
  /-- Imaginary-part orthopair bound `μ_A^{Im}(x) + ν_A^{Im}(x) ≤ 1`. -/
  im_sum_le_one : ∀ x : X, (μIm x : ℝ) + (νIm x : ℝ) ≤ 1

/-! ### Section 3: Circular Complex $q$-Rung Orthopair Fuzzy Values and Sets -/

/-- Definition 8 (`Paperlatex.tex:312-357`): a circular complex `q`-rung orthopair fuzzy value
(CC`q`-ROFV) consists of complex membership `(μRe, μIm) ∈ I²`, complex non-membership
`(νRe, νIm) ∈ I²`, and real radius `r ∈ I`, satisfying the `q`-rung constraints in both the
real and imaginary parts. -/
@[ext]
structure CCQROFV (q : ℝ) where
  /-- Real part of membership degree `μ^{Re} ∈ [0, 1]`. -/
  μRe : I
  /-- Imaginary part of membership degree `μ^{Im} ∈ [0, 1]`. -/
  μIm : I
  /-- Real part of non-membership degree `ν^{Re} ∈ [0, 1]`. -/
  νRe : I
  /-- Imaginary part of non-membership degree `ν^{Im} ∈ [0, 1]`. -/
  νIm : I
  /-- Real radius `r ∈ [0, 1]`. -/
  r : I
  /-- Real-part `q`-rung constraint `(μ^{Re})^q + (ν^{Re})^q ≤ 1`. -/
  re_rung : (μRe : ℝ) ^ q + (νRe : ℝ) ^ q ≤ 1
  /-- Imaginary-part `q`-rung constraint `(μ^{Im})^q + (ν^{Im})^q ≤ 1`. -/
  im_rung : (μIm : ℝ) ^ q + (νIm : ℝ) ^ q ≤ 1

/-- Circular complex Pythagorean fuzzy value (`q = 2`, `Paperlatex.tex:359`). -/
abbrev CCPFV : Type := CCQROFV 2

/-- Circular complex Fermatean fuzzy value (`q = 3`, `Paperlatex.tex:359`). -/
abbrev CCFFV : Type := CCQROFV 3

/-- Real-part `q`-rung sum of a CC`q`-ROFV lies in `[0, 1]`. -/
theorem CCQROFV.re_rung_mem_Icc {q : ℝ} (A : CCQROFV q) :
    (A.μRe : ℝ) ^ q + (A.νRe : ℝ) ^ q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (Real.rpow_nonneg A.μRe.2.1 q) (Real.rpow_nonneg A.νRe.2.1 q), A.re_rung⟩

/-- Imaginary-part `q`-rung sum of a CC`q`-ROFV lies in `[0, 1]`. -/
theorem CCQROFV.im_rung_mem_Icc {q : ℝ} (A : CCQROFV q) :
    (A.μIm : ℝ) ^ q + (A.νIm : ℝ) ^ q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (Real.rpow_nonneg A.μIm.2.1 q) (Real.rpow_nonneg A.νIm.2.1 q), A.im_rung⟩

/-- Complex membership degree `μ = μ^{Re} + i μ^{Im}` of a CC`q`-ROFV. -/
def CCQROFV.μComplex {q : ℝ} (A : CCQROFV q) : ℂ := ⟨A.μRe, A.μIm⟩

/-- Complex non-membership degree `ν = ν^{Re} + i ν^{Im}` of a CC`q`-ROFV. -/
def CCQROFV.νComplex {q : ℝ} (A : CCQROFV q) : ℂ := ⟨A.νRe, A.νIm⟩

@[simp]
lemma CCQROFV.μComplex_re {q : ℝ} (A : CCQROFV q) : A.μComplex.re = (A.μRe : ℝ) := by rfl

@[simp]
lemma CCQROFV.μComplex_im {q : ℝ} (A : CCQROFV q) : A.μComplex.im = (A.μIm : ℝ) := by rfl

@[simp]
lemma CCQROFV.νComplex_re {q : ℝ} (A : CCQROFV q) : A.νComplex.re = (A.νRe : ℝ) := by rfl

@[simp]
lemma CCQROFV.νComplex_im {q : ℝ} (A : CCQROFV q) : A.νComplex.im = (A.νIm : ℝ) := by rfl

private lemma neutral_val_mem_Icc {q : ℝ} (hq : 0 < q) {a b : I}
    (hab : (a : ℝ) ^ q + (b : ℝ) ^ q ≤ 1) :
    (1 - (a : ℝ) ^ q - (b : ℝ) ^ q) ^ (1 / q) ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub_nonneg : 0 ≤ 1 - (a : ℝ) ^ q - (b : ℝ) ^ q := by linarith
  have hsub_le_one : 1 - (a : ℝ) ^ q - (b : ℝ) ^ q ≤ 1 := by
    have ha := Real.rpow_nonneg a.2.1 q
    have hb := Real.rpow_nonneg b.2.1 q
    linarith
  refine ⟨Real.rpow_nonneg hsub_nonneg _, ?_⟩
  exact Real.rpow_le_one hsub_nonneg hsub_le_one (by positivity)

/-- Real part of the neutral (hesitancy) degree `π^{Re} = (1 - (μ^{Re})^q - (ν^{Re})^q)^{1/q}`
(`Paperlatex.tex:337-344`). -/
noncomputable def CCQROFV.piRe {q : ℝ} (hq : 0 < q) (A : CCQROFV q) : I :=
  ⟨(1 - (A.μRe : ℝ) ^ q - (A.νRe : ℝ) ^ q) ^ (1 / q), neutral_val_mem_Icc hq A.re_rung⟩

/-- Imaginary part of the neutral (hesitancy) degree
`π^{Im} = (1 - (μ^{Im})^q - (ν^{Im})^q)^{1/q}` (`Paperlatex.tex:345-347`). -/
noncomputable def CCQROFV.piIm {q : ℝ} (hq : 0 < q) (A : CCQROFV q) : I :=
  ⟨(1 - (A.μIm : ℝ) ^ q - (A.νIm : ℝ) ^ q) ^ (1 / q), neutral_val_mem_Icc hq A.im_rung⟩

@[simp]
lemma CCQROFV.coe_piRe {q : ℝ} (hq : 0 < q) (A : CCQROFV q) :
    (A.piRe hq : ℝ) = (1 - (A.μRe : ℝ) ^ q - (A.νRe : ℝ) ^ q) ^ (1 / q) := by rfl

@[simp]
lemma CCQROFV.coe_piIm {q : ℝ} (hq : 0 < q) (A : CCQROFV q) :
    (A.piIm hq : ℝ) = (1 - (A.μIm : ℝ) ^ q - (A.νIm : ℝ) ^ q) ^ (1 / q) := by rfl

/-- The `q`-th powers of membership, non-membership, and neutral degree sum to `1` in the real
component. -/
theorem CCQROFV.re_pow_add_piRe_pow {q : ℝ} (hq : 0 < q) (A : CCQROFV q) :
    (A.μRe : ℝ) ^ q + (A.νRe : ℝ) ^ q + (A.piRe hq : ℝ) ^ q = 1 := by
  rw [CCQROFV.coe_piRe, ← Real.rpow_mul (by linarith [A.re_rung])]
  rw [one_div_mul_cancel hq.ne', Real.rpow_one]
  ring

/-- The `q`-th powers of membership, non-membership, and neutral degree sum to `1` in the
imaginary component. -/
theorem CCQROFV.im_pow_add_piIm_pow {q : ℝ} (hq : 0 < q) (A : CCQROFV q) :
    (A.μIm : ℝ) ^ q + (A.νIm : ℝ) ^ q + (A.piIm hq : ℝ) ^ q = 1 := by
  rw [CCQROFV.coe_piIm, ← Real.rpow_mul (by linarith [A.im_rung])]
  rw [one_div_mul_cancel hq.ne', Real.rpow_one]
  ring

/-- Definition 8 (`Paperlatex.tex:312-357`): a circular complex `q`-rung orthopair fuzzy set
(CC`q`-ROFS, also called `q`-CCIFS in the text) on `X` assigns a CC`q`-ROFV to each `x : X`. -/
@[ext]
structure CCQROFS (X : Type*) (q : ℝ) where
  /-- Real part of membership function `μ_A^{Re} : X → [0, 1]`. -/
  μRe : X → I
  /-- Imaginary part of membership function `μ_A^{Im} : X → [0, 1]`. -/
  μIm : X → I
  /-- Real part of non-membership function `ν_A^{Re} : X → [0, 1]`. -/
  νRe : X → I
  /-- Imaginary part of non-membership function `ν_A^{Im} : X → [0, 1]`. -/
  νIm : X → I
  /-- Radius function `r_A : X → [0, 1]`. -/
  r : X → I
  /-- Real-part `q`-rung constraint at every `x : X`. -/
  re_rung : ∀ x : X, (μRe x : ℝ) ^ q + (νRe x : ℝ) ^ q ≤ 1
  /-- Imaginary-part `q`-rung constraint at every `x : X`. -/
  im_rung : ∀ x : X, (μIm x : ℝ) ^ q + (νIm x : ℝ) ^ q ≤ 1

/-- Circular complex Pythagorean fuzzy set (`q = 2`, `Paperlatex.tex:359`). -/
abbrev CCPFS (X : Type*) : Type _ := CCQROFS X 2

/-- Circular complex Fermatean fuzzy set (`q = 3`, `Paperlatex.tex:359`). -/
abbrev CCFFS (X : Type*) : Type _ := CCQROFS X 3

/-- Evaluate a CC`q`-ROFS at an element `x : X` to obtain a CC`q`-ROFV. -/
def CCQROFS.eval {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) : CCQROFV q where
  μRe := A.μRe x
  μIm := A.μIm x
  νRe := A.νRe x
  νIm := A.νIm x
  r := A.r x
  re_rung := A.re_rung x
  im_rung := A.im_rung x

@[simp]
lemma CCQROFS.eval_μRe {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    (A.eval x).μRe = A.μRe x := by rfl

@[simp]
lemma CCQROFS.eval_μIm {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    (A.eval x).μIm = A.μIm x := by rfl

@[simp]
lemma CCQROFS.eval_νRe {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    (A.eval x).νRe = A.νRe x := by rfl

@[simp]
lemma CCQROFS.eval_νIm {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    (A.eval x).νIm = A.νIm x := by rfl

@[simp]
lemma CCQROFS.eval_r {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    (A.eval x).r = A.r x := by rfl

/-- Equivalence between `CCQROFS X q` and functions `X → CCQROFV q`. -/
def CCQROFS.equivFun (X : Type*) (q : ℝ) : CCQROFS X q ≃ (X → CCQROFV q) where
  toFun A x := A.eval x
  invFun f :=
    { μRe := fun x ↦ (f x).μRe
      μIm := fun x ↦ (f x).μIm
      νRe := fun x ↦ (f x).νRe
      νIm := fun x ↦ (f x).νIm
      r := fun x ↦ (f x).r
      re_rung := fun x ↦ (f x).re_rung
      im_rung := fun x ↦ (f x).im_rung }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma CCQROFS.equivFun_apply {X : Type*} {q : ℝ} (A : CCQROFS X q) (x : X) :
    CCQROFS.equivFun X q A x = A.eval x := by rfl

/-- Real part of the neutral function `π^{Re}` of a CC`q`-ROFS (`Paperlatex.tex:342-344`). -/
noncomputable def CCQROFS.piRe {X : Type*} {q : ℝ} (hq : 0 < q) (A : CCQROFS X q) (x : X) : I :=
  (A.eval x).piRe hq

/-- Imaginary part of the neutral function `π^{Im}` of a CC`q`-ROFS
(`Paperlatex.tex:345-347`). -/
noncomputable def CCQROFS.piIm {X : Type*} {q : ℝ} (hq : 0 < q) (A : CCQROFS X q) (x : X) : I :=
  (A.eval x).piIm hq

@[simp]
lemma CCQROFS.coe_piRe {X : Type*} {q : ℝ} (hq : 0 < q) (A : CCQROFS X q) (x : X) :
    (A.piRe hq x : ℝ) = (1 - (A.μRe x : ℝ) ^ q - (A.νRe x : ℝ) ^ q) ^ (1 / q) := by rfl

@[simp]
lemma CCQROFS.coe_piIm {X : Type*} {q : ℝ} (hq : 0 < q) (A : CCQROFS X q) (x : X) :
    (A.piIm hq x : ℝ) = (1 - (A.μIm x : ℝ) ^ q - (A.νIm x : ℝ) ^ q) ^ (1 / q) := by rfl

/-- For `q = 1`, a CC`1`-ROFS embeds into Garg et al.'s `CCIFS` by viewing the real radius
`r_A(x) ∈ [0, 1]` as the real-axis complex radius `(r_A(x), 0)` (`Paperlatex.tex:302-304`). -/
def CCQROFS.toCCIFS {X : Type*} (A : CCQROFS X 1) : CCIFS X where
  μRe := A.μRe
  μIm := A.μIm
  νRe := A.νRe
  νIm := A.νIm
  rRe := A.r
  rIm := fun _ ↦ 0
  re_sum_le_one := fun x ↦ by simpa only [Real.rpow_one] using A.re_rung x
  im_sum_le_one := fun x ↦ by simpa only [Real.rpow_one] using A.im_rung x

@[simp]
lemma CCQROFS.toCCIFS_rRe {X : Type*} (A : CCQROFS X 1) (x : X) :
    A.toCCIFS.rRe x = A.r x := by rfl

@[simp]
lemma CCQROFS.toCCIFS_rIm {X : Type*} (A : CCQROFS X 1) (x : X) :
    A.toCCIFS.rIm x = 0 := by rfl

/-- Increasing the rung exponent `0 < q₁ ≤ q₂` embeds `CCQROFV q₁` into `CCQROFV q₂`. -/
def CCQROFV.castRung {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) : CCQROFV q₂ where
  μRe := A.μRe
  μIm := A.μIm
  νRe := A.νRe
  νIm := A.νIm
  r := A.r
  re_rung := by
    have hμ := Real.rpow_le_rpow_of_exponent_ge' A.μRe.2.1 A.μRe.2.2 hq₁.le hq
    have hν := Real.rpow_le_rpow_of_exponent_ge' A.νRe.2.1 A.νRe.2.2 hq₁.le hq
    linarith [A.re_rung]
  im_rung := by
    have hμ := Real.rpow_le_rpow_of_exponent_ge' A.μIm.2.1 A.μIm.2.2 hq₁.le hq
    have hν := Real.rpow_le_rpow_of_exponent_ge' A.νIm.2.1 A.νIm.2.2 hq₁.le hq
    linarith [A.im_rung]

@[simp]
lemma CCQROFV.castRung_μRe {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) :
    (A.castRung hq₁ hq).μRe = A.μRe := by rfl

@[simp]
lemma CCQROFV.castRung_μIm {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) :
    (A.castRung hq₁ hq).μIm = A.μIm := by rfl

@[simp]
lemma CCQROFV.castRung_νRe {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) :
    (A.castRung hq₁ hq).νRe = A.νRe := by rfl

@[simp]
lemma CCQROFV.castRung_νIm {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) :
    (A.castRung hq₁ hq).νIm = A.νIm := by rfl

@[simp]
lemma CCQROFV.castRung_r {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (A : CCQROFV q₁) :
    (A.castRung hq₁ hq).r = A.r := by rfl

/-! ### Example 1 and Non-Vacuity Witnesses -/

private def mkI (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : I := ⟨x, h0, h1⟩

/-- Example 1 (`Paperlatex.tex:361-385`): the concrete CCPFS (`q = 2`) on `X = Fin 3` given by
`⟨x₁, (0.5, 0.3), (0.4, 0.2), 0.2⟩`, `⟨x₂, (0.6, 0.2), (0.4, 0.2), 0.3⟩`, and
`⟨x₃, (0.4, 0.4), (0.5, 0.3), 0.1⟩`. -/
noncomputable def example1 : CCPFS (Fin 3) where
  μRe
    | ⟨0, _⟩ => mkI (5 / 10) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkI (6 / 10) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkI (4 / 10) (by norm_num) (by norm_num)
  μIm
    | ⟨0, _⟩ => mkI (3 / 10) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkI (2 / 10) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkI (4 / 10) (by norm_num) (by norm_num)
  νRe
    | ⟨0, _⟩ => mkI (4 / 10) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkI (4 / 10) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkI (5 / 10) (by norm_num) (by norm_num)
  νIm
    | ⟨0, _⟩ => mkI (2 / 10) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkI (2 / 10) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkI (3 / 10) (by norm_num) (by norm_num)
  r
    | ⟨0, _⟩ => mkI (2 / 10) (by norm_num) (by norm_num)
    | ⟨1, _⟩ => mkI (3 / 10) (by norm_num) (by norm_num)
    | ⟨2, _⟩ => mkI (1 / 10) (by norm_num) (by norm_num)
  re_rung := fun x ↦ by
    fin_cases x <;> simp only [mkI] <;> norm_num
  im_rung := fun x ↦ by
    fin_cases x <;> simp only [mkI] <;> norm_num

/-- Non-vacuity witness: for every `q ≥ 1`, there exists a strictly interior CC`q`-ROFV with
all five coordinates strictly in `(0, 1)` and strict rung inequalities. -/
theorem exists_strictInterior_CCQROFV {q : ℝ} (hq : 1 ≤ q) :
    ∃ A : CCQROFV q,
      0 < (A.μRe : ℝ) ∧ (A.μRe : ℝ) < 1 ∧
      0 < (A.μIm : ℝ) ∧ (A.μIm : ℝ) < 1 ∧
      0 < (A.νRe : ℝ) ∧ (A.νRe : ℝ) < 1 ∧
      0 < (A.νIm : ℝ) ∧ (A.νIm : ℝ) < 1 ∧
      0 < (A.r : ℝ) ∧ (A.r : ℝ) < 1 ∧
      (A.μRe : ℝ) ^ q + (A.νRe : ℝ) ^ q < 1 ∧
      (A.μIm : ℝ) ^ q + (A.νIm : ℝ) ^ q < 1 := by
  have h13 : ((1 / 3 : ℝ)) ^ q ≤ 1 / 3 := by
    calc ((1 / 3 : ℝ)) ^ q ≤ ((1 / 3 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by norm_num) hq
      _ = 1 / 3 := Real.rpow_one _
  have h14 : ((1 / 4 : ℝ)) ^ q ≤ 1 / 4 := by
    calc ((1 / 4 : ℝ)) ^ q ≤ ((1 / 4 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by norm_num) hq
      _ = 1 / 4 := Real.rpow_one _
  refine ⟨⟨mkI (1 / 3) (by norm_num) (by norm_num),
    mkI (1 / 4) (by norm_num) (by norm_num),
    mkI (1 / 4) (by norm_num) (by norm_num),
    mkI (1 / 3) (by norm_num) (by norm_num),
    mkI (1 / 2) (by norm_num) (by norm_num),
    by simp only [mkI]; linarith,
    by simp only [mkI]; linarith⟩, ?_⟩
  simp only [mkI]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

end Papers.arxiv_2510_15605
