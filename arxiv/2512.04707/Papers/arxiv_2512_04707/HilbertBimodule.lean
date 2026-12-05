module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2512_04707.ParaLinear

/-!
# Hilbert Octonionic Bimodules, Riesz Representation, and Real Part Operators

This module formalizes Sections 2.4 and 2.5 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`).

## Main declarations

- `Papers.«arxiv-2512.04707».PreHilbertRightOctModule`: pre-Hilbert right `𝕆`-module compatible
  with Mathlib's `InnerProductSpace ℝ H` via `⟪u, v⟫_ℝ = octRe (octInner u v)`, together with
  `PreHilbertRightOctModule.Core` constructing the normed and real inner product structures from
  the raw algebraic axioms of Definition 2.9.
- `Papers.«arxiv-2512.04707».octInner`, `octInner_bundled`, `octInnerAssoc`: the right `𝕆`-inner
  product `⟨u, v⟩`, its bundled right para-linear functional `v ↦ ⟨u, v⟩`, and the second
  associator `B_p(u, v) := ⟨u, v⟩ p - ⟨u, v ◃ p⟩`.
- `Papers.«arxiv-2512.04707».instPreHilbertRightOctModuleDivisionOctonionReal`,
  `instOctBimodulePiLp2`, `instPreHilbertRightOctModulePiLp2`, `instOctBimoduleLp2`,
  `instPreHilbertRightOctModuleLp2`: canonical finite- and infinite-dimensional Hilbert
  `𝕆`-bimodule instances on `DivisionOctonionReal`, `PiLp 2`, and `lp _ 2`.
- `Papers.«arxiv-2512.04707».riesz_representation_rightParaLinear`: Theorem 2.11 Riesz
  representation for continuous right para-linear functionals on a Hilbert right `𝕆`-module.
- `Papers.«arxiv-2512.04707».octInner_eq_real_inner_smul_one`, `octInner_eq_sum_reSubmodule`:
  Theorem 2.12 tensor decomposition of the octonionic inner product over `Re H`.
- `Papers.«arxiv-2512.04707».real_inner_octSMulLeft`, `octInner_octSMulLeft_right`: Lemma 2.13
  adjointness of left octonionic scalar multiplication.
- `Papers.«arxiv-2512.04707».real_inner_reProj_symm`, `norm_reProj_le`, `reProjCLM`,
  `isClosed_reSubmodule`, `eq_zero_iff_octInner_eq_zero_on_reSubmodule`: Lemma 2.14 real-part
  self-adjointness, contractivity, closedness of `Re H`, and determination on `Re H`.

## Source correspondence (`arXiv:2512.04707v1`)

- Section 2.4 (`251103Oselfadjoint.tex:411-480`): Def. 2.8, Lemma 2.9, Thm. 2.10, Thm. 2.11.
- Section 2.5 (`251103Oselfadjoint.tex:482-546`): Lemma 2.12 and Lemma 2.13.
- See `README.md#formalization-notes` for details on source sign and argument-order adjustments
  (`Errata #1`–`#3`).
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

/-! ### Auxiliary Octonionic Norm, Continuity, and Self-Conjugacy Helpers -/

private theorem star_eq_self_iff_eq_octRe_smul_one {x : DivisionOctonionReal} :
    star x = x ↔ x = octRe x • (1 : DivisionOctonionReal) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, CayleyDickson.star_smul, star_one]⟩
  have h := add_star_eq_two_octRe x
  rw [hx, ← two_smul ℝ x, mul_smul] at h
  exact smul_right_injective DivisionOctonionReal two_ne_zero h

/-- Real part on `DivisionOctonionReal` equals the real inner product against `1`. -/
theorem octRe_eq_real_inner_one (x : DivisionOctonionReal) :
    octRe x = ⟪(1 : DivisionOctonionReal), x⟫_ℝ := by
  rw [real_inner_oct_eq_star_mul, star_one, one_mul]

/-- `|octRe x| ≤ ‖x‖` for every `x ∈ 𝕆`. -/
theorem norm_octRe_le (x : DivisionOctonionReal) : ‖octRe x‖ ≤ ‖x‖ := by
  have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
  calc ‖octRe x‖ = ‖⟪(1 : DivisionOctonionReal), x⟫_ℝ‖ := by rw [octRe_eq_real_inner_one]
    _ ≤ ‖(1 : DivisionOctonionReal)‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [h1, one_mul]

/-- The real-part functional `octRe` bundled as a continuous `ℝ`-linear map `𝕆 →L[ℝ] ℝ`. -/
noncomputable def octReCLM : DivisionOctonionReal →L[ℝ] ℝ :=
  octRe.mkContinuous 1 fun x ↦ by simpa using norm_octRe_le x

@[simp] theorem octReCLM_apply (x : DivisionOctonionReal) : octReCLM x = octRe x := by rfl
theorem continuous_octRe : Continuous octRe := octReCLM.continuous

/-- Octonionic conjugation bundled as a continuous `ℝ`-linear map `𝕆 →L[ℝ] 𝕆`. -/
noncomputable def octStarCLM : DivisionOctonionReal →L[ℝ] DivisionOctonionReal :=
  LinearMap.mkContinuous
    { toFun := star, map_add' := star_add,
      map_smul' := fun _ _ ↦ by simp [CayleyDickson.star_smul] }
    1 (fun x ↦ by simp)

@[simp] theorem octStarCLM_apply (x : DivisionOctonionReal) : octStarCLM x = star x := by rfl

/-! ### Section 2.4: Pre-Hilbert Right `𝕆`-Modules and Definition 2.9 -/

/-- Definition 2.9 (`251103Oselfadjoint.tex:414-436`, `\label{def:pre_hilbert}`):
a *pre-Hilbert right `𝕆`-module* is a right `𝕆`-module `H` equipped with a real inner product
space structure and a right `𝕆`-inner product `⟨·, ·⟩ : H →ₗ[ℝ] H →ₗ[ℝ] 𝕆` that is right
`𝕆`-para-linear in the second variable, `𝕆`-Hermitian (`⟨u, v⟩ = star ⟨v, u⟩`), and compatible
with the real inner product via `⟨u, v⟩_ℝ = Re ⟨u, v⟩`. -/
class PreHilbertRightOctModule (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RightOctModule H] where
  /-- The right `𝕆`-valued inner product `⟨u, v⟩ : H →ₗ[ℝ] H →ₗ[ℝ] 𝕆`. -/
  octInner : H →ₗ[ℝ] H →ₗ[ℝ] DivisionOctonionReal
  /-- Axiom (1): for each `u ∈ H`, `v ↦ ⟨u, v⟩` is right `𝕆`-para-linear. -/
  paraLinear_right : ∀ u : H, IsRightParaLinear (octInner u)
  /-- Axiom (2): `𝕆`-Hermiticity `⟨u, v⟩ = star ⟨v, u⟩`. -/
  octInner_symm : ∀ u v : H, octInner u v = star (octInner v u)
  /-- Compatibility `⟨u, v⟩_ℝ = Re ⟨u, v⟩` (`251103Oselfadjoint.tex:436`). -/
  real_inner_eq_re : ∀ u v : H, ⟪u, v⟫_ℝ = octRe (octInner u v)

/-- Shorthand for the right `𝕆`-valued inner product `PreHilbertRightOctModule.octInner`. -/
abbrev octInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RightOctModule H] [PreHilbertRightOctModule H] :
    H →ₗ[ℝ] H →ₗ[ℝ] DivisionOctonionReal :=
  PreHilbertRightOctModule.octInner

/-- Raw algebraic core for Definition 2.9(1)–(3) (`251103Oselfadjoint.tex:416-423`), before any
`NormedAddCommGroup` or `InnerProductSpace ℝ` structure is placed on `H`. -/
structure PreHilbertRightOctModule.Core (H : Type*) [AddCommGroup H] [Module ℝ H]
    [RightOctModule H] where
  /-- The right `𝕆`-valued inner product `⟨u, v⟩ : H →ₗ[ℝ] H →ₗ[ℝ] 𝕆`. -/
  octInner : H →ₗ[ℝ] H →ₗ[ℝ] DivisionOctonionReal
  /-- Axiom (1): for each `u ∈ H`, `v ↦ ⟨u, v⟩` is right `𝕆`-para-linear. -/
  paraLinear_right : ∀ u : H, IsRightParaLinear (octInner u)
  /-- Axiom (2): `𝕆`-Hermiticity `⟨u, v⟩ = star ⟨v, u⟩`. -/
  octInner_symm : ∀ u v : H, octInner u v = star (octInner v u)
  /-- Axiom (3a): nonnegativity `0 ≤ Re ⟨u, u⟩`. -/
  octInner_self_nonneg : ∀ u : H, 0 ≤ octRe (octInner u u)
  /-- Axiom (3b): definiteness `⟨u, u⟩ = 0 → u = 0`. -/
  octInner_self_eq_zero : ∀ u : H, octInner u u = 0 → u = 0

namespace PreHilbertRightOctModule.Core

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [RightOctModule H]

/-- Every `PreHilbertRightOctModule.Core` induces a Mathlib `InnerProductSpace.Core ℝ H`. -/
@[expose, implicit_reducible]
noncomputable def toInnerProductSpaceCore (c : PreHilbertRightOctModule.Core H) :
    InnerProductSpace.Core ℝ H where
  inner u v := octRe (c.octInner u v)
  conj_inner_symm u v := by
    change octRe (c.octInner v u) = octRe (c.octInner u v)
    rw [c.octInner_symm v u, octRe_star]
  re_inner_nonneg u := c.octInner_self_nonneg u
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp
  definite u hu := by
    apply c.octInner_self_eq_zero u
    have hself : c.octInner u u = octRe (c.octInner u u) • (1 : DivisionOctonionReal) :=
      star_eq_self_iff_eq_octRe_smul_one.mp (c.octInner_symm u u).symm
    have hu' : octRe (c.octInner u u) = 0 := hu
    rw [hself, hu', zero_smul]

/-- The `NormedAddCommGroup` induced by a `PreHilbertRightOctModule.Core`. -/
@[expose, implicit_reducible]
noncomputable def toNormedAddCommGroup (c : PreHilbertRightOctModule.Core H) :
    NormedAddCommGroup H :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ H _ _ _ c.toInnerProductSpaceCore

/-- The `InnerProductSpace ℝ H` induced by a `PreHilbertRightOctModule.Core`. -/
@[expose, implicit_reducible]
noncomputable def toInnerProductSpace (c : PreHilbertRightOctModule.Core H) :
    @InnerProductSpace ℝ H _ c.toNormedAddCommGroup.toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore { __ := c.toInnerProductSpaceCore }

/-- The full `PreHilbertRightOctModule H` induced by a `PreHilbertRightOctModule.Core`. -/
@[implicit_reducible]
noncomputable def toPreHilbertRightOctModule (c : PreHilbertRightOctModule.Core H) :
    @PreHilbertRightOctModule H c.toNormedAddCommGroup c.toInnerProductSpace ‹RightOctModule H› :=
  @PreHilbertRightOctModule.mk H c.toNormedAddCommGroup c.toInnerProductSpace ‹RightOctModule H›
    c.octInner c.paraLinear_right c.octInner_symm (fun _ _ ↦ rfl)

end PreHilbertRightOctModule.Core

section RightHilbertAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RightOctModule H] [PreHilbertRightOctModule H]

theorem octInner_symm (u v : H) : octInner u v = star (octInner v u) :=
  PreHilbertRightOctModule.octInner_symm u v

@[simp] theorem star_octInner (u v : H) : star (octInner u v) = octInner v u := by
  rw [octInner_symm u v, star_star]

theorem real_inner_eq_octRe (u v : H) : ⟪u, v⟫_ℝ = octRe (octInner u v) :=
  PreHilbertRightOctModule.real_inner_eq_re u v

theorem octRe_octInner (u v : H) : octRe (octInner u v) = ⟪u, v⟫_ℝ :=
  (PreHilbertRightOctModule.real_inner_eq_re u v).symm

theorem octInner_zero_left (v : H) : octInner (0 : H) v = 0 := by simp
theorem octInner_zero_right (u : H) : octInner u (0 : H) = 0 := by simp
theorem octInner_neg_left (u v : H) : octInner (-u) v = -octInner u v := by simp
theorem octInner_neg_right (u v : H) : octInner u (-v) = -octInner u v := by simp

/-- Self-inner-product identity `⟨u, u⟩ = ⟨u, u⟩_ℝ • 1`. -/
theorem octInner_self_eq_real_inner (u : H) :
    octInner u u = ⟪u, u⟫_ℝ • (1 : DivisionOctonionReal) := by
  rw [real_inner_eq_octRe]
  exact star_eq_self_iff_eq_octRe_smul_one.mp (star_octInner u u)

/-- Axiom (3) norm relation `⟨u, u⟩ = ‖u‖^2 • 1` (`251103Oselfadjoint.tex:420-422`). -/
theorem octInner_self (u : H) :
    octInner u u = (‖u‖ ^ 2) • (1 : DivisionOctonionReal) := by
  rw [octInner_self_eq_real_inner, real_inner_self_eq_norm_sq]

@[simp] theorem octRe_octInner_self (u : H) : octRe (octInner u u) = ‖u‖ ^ 2 := by
  rw [octRe_octInner, real_inner_self_eq_norm_sq]

theorem octRe_octInner_self_nonneg (u : H) : 0 ≤ octRe (octInner u u) := by
  rw [octRe_octInner_self]; exact sq_nonneg ‖u‖

/-- Norm formula `‖u‖ = √(Re ⟨u, u⟩)` (`251103Oselfadjoint.tex:422`). -/
theorem norm_eq_sqrt_octRe_octInner (u : H) : ‖u‖ = √(octRe (octInner u u)) := by
  rw [octRe_octInner_self, Real.sqrt_sq (norm_nonneg u)]

/-- Definiteness `⟨u, u⟩ = 0 ↔ u = 0` (`251103Oselfadjoint.tex:420`). -/
@[simp] theorem octInner_self_eq_zero {u : H} : octInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre := congr_arg octRe h
    rwa [octRe_octInner_self, map_zero, sq_eq_zero_iff, norm_eq_zero] at hre
  · rintro rfl; simp

/-- For each `u ∈ H`, `v ↦ ⟨u, v⟩` bundled as a `RightParaLinearMap H DivisionOctonionReal`. -/
noncomputable def octInner_bundled (u : H) : RightParaLinearMap H DivisionOctonionReal :=
  ⟨octInner u, PreHilbertRightOctModule.paraLinear_right u⟩

@[simp] theorem octInner_bundled_apply (u v : H) : octInner_bundled u v = octInner u v := by rfl
@[simp] theorem octInner_bundled_toLinearMap (u : H) :
    (octInner_bundled u).toLinearMap = octInner u := by rfl

/-- Equation (2.2) (`251103Oselfadjoint.tex:428`, `\label{eq:associator_H}`):
the second (right) associator `B_p(u, v) := B_p(⟨u, ·⟩, v) = ⟨u, v⟩ p - ⟨u, v ◃ p⟩`. -/
noncomputable def octInnerAssoc (p : DivisionOctonionReal) (u v : H) : DivisionOctonionReal :=
  secondRightAssoc p (octInner u) v

theorem octInnerAssoc_def (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u v = octInner u v * p - octInner u (v ◃ p) := by rfl

theorem octInnerAssoc_eq_secondRightAssoc (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u v = secondRightAssoc p (octInner u) v := by rfl

/-- Para-linearity of `v ↦ ⟨u, v⟩` implies `Re B_p(u, v) = 0`. -/
@[simp] theorem octRe_octInnerAssoc (p : DivisionOctonionReal) (u v : H) :
    octRe (octInnerAssoc p u v) = 0 := by
  have h := (octInner_bundled u).reProj_secondRightAssoc p v
  rw [reProj_oct_eq] at h
  have hre := congr_arg octRe h
  rwa [octRe_smul_one, map_zero] at hre

/-- Because `B_p(u, v)` is purely imaginary, `star (B_p(u, v)) = -B_p(u, v)`. -/
@[simp] theorem star_octInnerAssoc (p : DivisionOctonionReal) (u v : H) :
    star (octInnerAssoc p u v) = -octInnerAssoc p u v := by
  rw [star_eq_two_octRe_sub, octRe_octInnerAssoc, mul_zero, zero_smul, zero_sub]

@[simp] theorem octInnerAssoc_one (u v : H) : octInnerAssoc 1 u v = 0 :=
  secondRightAssoc_one (octInner u) v

@[simp] theorem octInnerAssoc_zero_left (u v : H) : octInnerAssoc 0 u v = 0 :=
  secondRightAssoc_zero_left (octInner u) v

@[simp] theorem octInnerAssoc_zero_middle (p : DivisionOctonionReal) (v : H) :
    octInnerAssoc p (0 : H) v = 0 := by simp [octInnerAssoc]

@[simp] theorem octInnerAssoc_zero_right (p : DivisionOctonionReal) (u : H) :
    octInnerAssoc p u (0 : H) = 0 := secondRightAssoc_zero_arg p (octInner u)

@[simp] theorem octInnerAssoc_neg_left (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc (-p) u v = -octInnerAssoc p u v := secondRightAssoc_neg_left p (octInner u) v

@[simp] theorem octInnerAssoc_neg_middle (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p (-u) v = -octInnerAssoc p u v := by
  rw [octInnerAssoc_eq_secondRightAssoc, map_neg, secondRightAssoc_neg_map]; rfl

@[simp] theorem octInnerAssoc_neg_right (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u (-v) = -octInnerAssoc p u v := secondRightAssoc_neg_arg p (octInner u) v

@[simp] theorem octInnerAssoc_star (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc (star p) u v = -octInnerAssoc p u v :=
  secondRightAssoc_star_eq_neg p (octInner u) v

/-! ### Lemma 2.10(1)–(3) & Cauchy–Schwarz on Pre-Hilbert Right `𝕆`-Modules -/

/-- Standard basis expansion `⟨u, v⟩ = ∑_{j=0}^7 ⟨u, v ◃ star e_j⟩_ℝ • e_j` of the right `𝕆`-inner
product in terms of the real inner product. -/
theorem octInner_eq_sum_eight (u v : H) :
    octInner u v = ∑ j : Fin 8, ⟪u, v ◃ star (octBasis j)⟫_ℝ • octBasis j := by
  have h := (octInner_bundled u).eq_sum_reProj v
  rw [octInner_bundled_apply] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [octInner_bundled_apply, reProj_oct_eq, octSMulRight_oct_apply, smul_mul_assoc, one_mul,
    real_inner_eq_octRe]

/-- Real-plus-imaginary decomposition `⟨u, v⟩ = ⟨u, v⟩_ℝ • 1 + ∑_{i=1}^7 ⟨u, v ◃ star e_i⟩_ℝ • e_i`
(`Theorem 2.5(2)` applied to `octInner_bundled u`). -/
theorem octInner_eq_sum (u v : H) :
    octInner u v = ⟪u, v⟫_ℝ • (1 : DivisionOctonionReal) +
      ∑ i : Fin 7, ⟪u, v ◃ star (octBasis i.succ)⟫_ℝ • octBasis i.succ := by
  rw [octInner_eq_sum_eight u v, Fin.sum_univ_succ, octBasis_zero, star_one, octSMulRight_one]

theorem octRe_octInner_octSMulRight (u v : H) (p : DivisionOctonionReal) :
    octRe (octInner u (v ◃ p)) = octRe (octInner u v * p) := by
  have h := octRe_octInnerAssoc p u v
  rw [octInnerAssoc_def, map_sub, sub_eq_zero] at h
  exact h.symm

/-- Lemma 2.10(2) (`251103Oselfadjoint.tex:448`, `\label{lem:inner_product}`):
`⟨u ◃ p, v⟩_ℝ = ⟨u, v ◃ star p⟩_ℝ` for all `u, v ∈ H` and `p ∈ 𝕆`. -/
theorem real_inner_octSMulRight (u v : H) (p : DivisionOctonionReal) :
    ⟪u ◃ p, v⟫_ℝ = ⟪u, v ◃ star p⟫_ℝ := by
  calc ⟪u ◃ p, v⟫_ℝ
      = ⟪v, u ◃ p⟫_ℝ := real_inner_comm _ _
    _ = octRe (octInner v (u ◃ p)) := real_inner_eq_octRe _ _
    _ = octRe (octInner v u * p) := octRe_octInner_octSMulRight v u p
    _ = octRe (star (octInner v u * p)) := (octRe_star _).symm
    _ = octRe (star p * octInner u v) := by rw [star_mul, star_octInner]
    _ = octRe (octInner u v * star p) := octRe_mul_comm _ _
    _ = octRe (octInner u (v ◃ star p)) := (octRe_octInner_octSMulRight u v (star p)).symm
    _ = ⟪u, v ◃ star p⟫_ℝ := (real_inner_eq_octRe _ _).symm

theorem real_inner_octSMulRight_right (u v : H) (p : DivisionOctonionReal) :
    ⟪u, v ◃ p⟫_ℝ = ⟪u ◃ star p, v⟫_ℝ := by
  rw [real_inner_octSMulRight, star_star]

/-- Norm multiplicativity `‖u ◃ p‖ = ‖u‖ * ‖p‖` of right octonion multiplication on any
pre-Hilbert right `𝕆`-module. -/
@[simp] theorem norm_octSMulRight (u : H) (p : DivisionOctonionReal) :
    ‖u ◃ p‖ = ‖u‖ * ‖p‖ := by
  have hsq : ‖u ◃ p‖ ^ 2 = (‖u‖ * ‖p‖) ^ 2 := by
    calc ‖u ◃ p‖ ^ 2
        = ⟪u ◃ p, u ◃ p⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u, (u ◃ p) ◃ star p⟫_ℝ := real_inner_octSMulRight u (u ◃ p) p
      _ = ⟪u, (‖p‖ ^ 2) • u⟫_ℝ := by rw [octSMulRight_mul_star]
      _ = ‖p‖ ^ 2 * ⟪u, u⟫_ℝ := real_inner_smul_right _ _ _
      _ = (‖u‖ * ‖p‖) ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg p))).mp hsq

/-- Right octonionic multiplication `(· ◃ p)` as a continuous `ℝ`-linear map `H →L[ℝ] H`. -/
noncomputable def octSMulRightCLM (p : DivisionOctonionReal) : H →L[ℝ] H :=
  ((RightOctModule.octSMulRight (M := H)).flip p).mkContinuous ‖p‖ fun u ↦ by
    rw [LinearMap.flip_apply, norm_octSMulRight, mul_comm]

@[simp] theorem octSMulRightCLM_apply (p : DivisionOctonionReal) (u : H) :
    octSMulRightCLM p u = u ◃ p := by rfl

theorem continuous_octSMulRight (p : DivisionOctonionReal) :
    Continuous fun u : H ↦ u ◃ p := (octSMulRightCLM p).continuous

/-- Lemma 2.10(1), corrected sign (`251103Oselfadjoint.tex:443`, `\label{lem:inner_product}`):
`B_p(u, v) = ∑_{i=1}^7 ⟨u, [v, p, e_i]⟩_ℝ • e_i`. -/
theorem octInnerAssoc_eq_sum (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u v =
      ∑ i : Fin 7, ⟪u, rightAssoc v p (octBasis i.succ)⟫_ℝ • octBasis i.succ := by
  have h := (octInner_bundled u).secondRightAssoc_eq_sum p v
  rw [octInner_bundled_toLinearMap, ← octInnerAssoc_eq_secondRightAssoc] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [octInner_bundled_apply, reProj_oct_eq, octSMulRight_oct_apply, smul_mul_assoc, one_mul,
    real_inner_eq_octRe]

/-- Equivalent form `B_p(u, v) = -∑_{i=1}^7 ⟨u, [v, e_i, p]⟩_ℝ • e_i` using `[v, p, e_i] =
-[v, e_i, p]`. -/
theorem octInnerAssoc_eq_neg_sum (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u v =
      -∑ i : Fin 7, ⟪u, rightAssoc v (octBasis i.succ) p⟫_ℝ • octBasis i.succ := by
  rw [octInnerAssoc_eq_sum p u v, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rightAssoc_swap v (octBasis i.succ) p, inner_neg_right, neg_smul, neg_neg]

private theorem rightAssoc_star_left {M : Type*} [AddCommGroup M] [Module ℝ M] [RightOctModule M]
    (v : M) (p q : DivisionOctonionReal) :
    rightAssoc v (star p) q = -rightAssoc v p q := by
  rw [star_eq_two_octRe_sub p, rightAssoc_def, octSMulRight_sub_right, octSMulRight_sub_left,
    octSMulRight_smul_one, octSMulRight_smul_left, sub_mul, smul_mul_assoc, one_mul,
    octSMulRight_sub_right, octSMulRight_smul_right, rightAssoc_def]
  abel

private theorem rightAssoc_star_right_gen {M : Type*} [AddCommGroup M] [Module ℝ M]
    [RightOctModule M] (v : M) (p q : DivisionOctonionReal) :
    rightAssoc v p (star q) = -rightAssoc v p q := by
  rw [rightAssoc_swap v p (star q), rightAssoc_star_left v (q := p), neg_neg, rightAssoc_swap]

/-- Lemma 2.10(1), Eq. (2.3) (`251103Oselfadjoint.tex:445`, `\label{lem:identity-inprod}`):
`⟨[u, p, q], v⟩_ℝ = -⟨u, [v, p, q]⟩_ℝ`. -/
theorem real_inner_rightAssoc_skew (u v : H) (p q : DivisionOctonionReal) :
    ⟪rightAssoc u p q, v⟫_ℝ = -⟪u, rightAssoc v p q⟫_ℝ := by
  rw [rightAssoc_def, inner_sub_left, real_inner_octSMulRight, real_inner_octSMulRight,
    real_inner_octSMulRight, star_mul, ← inner_sub_right, ← rightAssoc_def,
    rightAssoc_star_left, rightAssoc_star_right_gen, neg_neg, rightAssoc_swap v q p,
    inner_neg_right]

/-- Lemma 2.10(1), Eq. (2.4) (`251103Oselfadjoint.tex:446`, `\label{eq:Bp(uv)=-Bp(vu)}`):
`B_p(u, v) = -B_p(v, u)`. -/
theorem octInnerAssoc_skew (p : DivisionOctonionReal) (u v : H) :
    octInnerAssoc p u v = -octInnerAssoc p v u := by
  rw [octInnerAssoc_eq_sum p u v, octInnerAssoc_eq_sum p v u, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm _ u, real_inner_rightAssoc_skew, neg_smul]

/-- Redundancy of the Goldstine–Horwitz axiom (`251103Oselfadjoint.tex:430`):
`B_p(u, u) = 0` for all `p ∈ 𝕆` and `u ∈ H`. -/
@[simp] theorem octInnerAssoc_self (p : DivisionOctonionReal) (u : H) :
    octInnerAssoc p u u = 0 := by
  have h := octInnerAssoc_skew p u u
  have h2 : (2 : ℝ) • octInnerAssoc p u u = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Lemma 2.10(3), second identity (`251103Oselfadjoint.tex:449`, `\label{lem:inner_product}`):
`⟨u, v ◃ p⟩ = ⟨u, v⟩ p - B_p(u, v)`. -/
theorem octInner_octSMulRight_right (u v : H) (p : DivisionOctonionReal) :
    octInner u (v ◃ p) = octInner u v * p - octInnerAssoc p u v := by
  rw [octInnerAssoc_def, sub_sub_cancel]

/-- Lemma 2.10(3), first identity (`251103Oselfadjoint.tex:449`, `\label{lem:inner_product}`):
`⟨u ◃ p, v⟩ = star p * ⟨u, v⟩ - B_p(u, v)`. -/
theorem octInner_octSMulRight_left (u v : H) (p : DivisionOctonionReal) :
    octInner (u ◃ p) v = star p * octInner u v - octInnerAssoc p u v := by
  calc octInner (u ◃ p) v
      = star (octInner v (u ◃ p)) := octInner_symm _ _
    _ = star (octInner v u * p - octInnerAssoc p v u) := by rw [octInner_octSMulRight_right]
    _ = star p * star (octInner v u) - star (octInnerAssoc p v u) := by rw [star_sub, star_mul]
    _ = star p * octInner u v - octInnerAssoc p u v := by
        rw [star_octInner, octInnerAssoc_skew p v u, star_neg, star_octInnerAssoc, neg_neg]

/-- Octonionic Cauchy–Schwarz inequality `‖⟨u, v⟩‖ ≤ ‖u‖ * ‖v‖` on any pre-Hilbert right
`𝕆`-module `H`. -/
theorem norm_octInner_le (u v : H) : ‖octInner u v‖ ≤ ‖u‖ * ‖v‖ := by
  set q := octInner u v
  have hsq : ‖q‖ ^ 2 = ⟪u, v ◃ star q⟫_ℝ := by
    calc ‖q‖ ^ 2
        = octRe ((‖q‖ ^ 2) • (1 : DivisionOctonionReal)) := (octRe_smul_one _).symm
      _ = octRe (q * star q) := by
          rw [CayleyDickson.self_mul_star, CayleyDickson.norm_sq_eq_normSq]
      _ = octRe (octInner u (v ◃ star q)) := (octRe_octInner_octSMulRight u v (star q)).symm
      _ = ⟪u, v ◃ star q⟫_ℝ := (real_inner_eq_octRe _ _).symm
  have hle : ‖q‖ * ‖q‖ ≤ (‖u‖ * ‖v‖) * ‖q‖ := by
    calc ‖q‖ * ‖q‖
        = ‖q‖ ^ 2 := (sq ‖q‖).symm
      _ = ⟪u, v ◃ star q⟫_ℝ := hsq
      _ ≤ ‖u‖ * ‖v ◃ star q‖ := real_inner_le_norm u (v ◃ star q)
      _ = (‖u‖ * ‖v‖) * ‖q‖ := by rw [norm_octSMulRight, norm_star, mul_assoc]
  rcases eq_or_lt_of_le (norm_nonneg q) with hq0 | hq_pos
  · rw [← hq0]; exact mul_nonneg (norm_nonneg u) (norm_nonneg v)
  · exact le_of_mul_le_mul_right hle hq_pos

/-- `octInner` bundled as a continuous `ℝ`-bilinear map `H →L[ℝ] H →L[ℝ] 𝕆`. -/
noncomputable def octInnerCLM : H →L[ℝ] H →L[ℝ] DivisionOctonionReal :=
  octInner.mkContinuous₂ 1 fun u v ↦ by simpa using norm_octInner_le u v

@[simp] theorem octInnerCLM_apply (u v : H) : octInnerCLM u v = octInner u v := by rfl

theorem continuous_octInner : Continuous fun p : H × H ↦ octInner p.1 p.2 :=
  octInnerCLM.isBoundedBilinearMap.continuous

theorem continuous_octInner_right (u : H) : Continuous (octInner u) := (octInnerCLM u).continuous
theorem continuous_octInner_left (v : H) : Continuous fun u : H ↦ octInner u v :=
  (octInnerCLM.flip v).continuous

/-- For every `u ∈ H`, the operator norm of the functional `v ↦ ⟨u, v⟩` equals `‖u‖`. -/
@[simp] theorem norm_octInnerCLM_apply (u : H) : ‖octInnerCLM u‖ = ‖u‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) (norm_octInner_le u)
  · rcases eq_or_ne u 0 with rfl | hu
    · simp only [map_zero, norm_zero, le_rfl]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
      have hle : ‖u‖ * ‖u‖ ≤ ‖octInnerCLM u‖ * ‖u‖ := by
        calc ‖u‖ * ‖u‖
            = ‖(‖u‖ ^ 2) • (1 : DivisionOctonionReal)‖ := by
                rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (sq_nonneg ‖u‖), sq]
          _ = ‖octInnerCLM u u‖ := by rw [octInnerCLM_apply, octInner_self]
          _ ≤ ‖octInnerCLM u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (octInnerCLM u) u
      exact le_of_mul_le_mul_right hle hpos

/-! ### Theorem 2.11: Riesz Representation Theorem on Hilbert Right `𝕆`-Modules -/

/-- A right para-linear functional `f : H → 𝕆` is continuous if and only if its real part
`x ↦ octRe (f x)` is continuous. -/
theorem continuous_rightParaLinear_iff_continuous_octRe
    (f : RightParaLinearMap H DivisionOctonionReal) :
    Continuous f ↔ Continuous fun x : H ↦ octRe (f x) := by
  refine ⟨fun hf ↦ continuous_octRe.comp hf, fun hre ↦ ?_⟩
  have hfn : (f : H → DivisionOctonionReal) = fun x ↦
      ∑ j : Fin 8, octRe (f (x ◃ star (octBasis j))) • octBasis j := by
    funext x
    refine (f.eq_sum_reProj x).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [reProj_oct_eq, octSMulRight_oct_apply, smul_mul_assoc, one_mul]
  rw [hfn]
  have hsum : ∀ s : Finset (Fin 8),
      Continuous fun x : H ↦ ∑ j ∈ s, octRe (f (x ◃ star (octBasis j))) • octBasis j := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s _ ih =>
      simp only [Finset.sum_cons]
      exact ((hre.comp (continuous_octSMulRight (star (octBasis j)))).smul
        continuous_const).add ih
  exact hsum Finset.univ

/-- Theorem 2.11, corrected argument order (`251103Oselfadjoint.tex:454-462`, `\label{thm:riesz}`):
for every continuous right para-linear functional `f : RightParaLinearMap H DivisionOctonionReal`
on a complete Hilbert right `𝕆`-module `H`, there exists a unique `z ∈ H` such that
`f x = octInner z x` for all `x ∈ H`. -/
theorem riesz_representation_rightParaLinear [CompleteSpace H]
    {f : RightParaLinearMap H DivisionOctonionReal} (hf : Continuous f) :
    ∃! z : H, ∀ x : H, f x = octInner z x := by
  let φ : H →L[ℝ] ℝ := { toLinearMap := octRe.comp f.toLinearMap, cont := continuous_octRe.comp hf }
  let z : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hz_re : ∀ x : H, ⟪z, x⟫_ℝ = octRe (f x) := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hz_eq : f = octInner_bundled z := by
    apply RightParaLinearMap.ext_reProj; intro x
    rw [reProj_oct_eq, reProj_oct_eq, octInner_bundled_apply, octRe_octInner, hz_re]
  refine ⟨z, fun x ↦ by rw [hz_eq, octInner_bundled_apply], fun z' hz' ↦ ?_⟩
  have horth : ∀ x : H, ⟪z' - z, x⟫_ℝ = 0 := fun x ↦ by
    rw [inner_sub_left, real_inner_eq_octRe, ← hz' x, hz_re, sub_self]
  have h0 := horth (z' - z)
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0

/-- Variant of Theorem 2.11 assuming only continuity of `x ↦ octRe (f x)`. -/
theorem riesz_representation_of_continuous_octRe [CompleteSpace H]
    {f : RightParaLinearMap H DivisionOctonionReal}
    (hf : Continuous fun x : H ↦ octRe (f x)) :
    ∃! z : H, ∀ x : H, f x = octInner z x :=
  riesz_representation_rightParaLinear
    ((continuous_rightParaLinear_iff_continuous_octRe f).mpr hf)

end RightHilbertAPI

/-! ### Concrete Canonical Instances (`DivisionOctonionReal`, `PiLp 2`, and `lp _ 2`) -/

/-- Canonical `PreHilbertRightOctModule` structure on `DivisionOctonionReal` with
`octInner u v = star u * v`. -/
noncomputable instance instPreHilbertRightOctModuleDivisionOctonionReal :
    PreHilbertRightOctModule DivisionOctonionReal where
  octInner := (LinearMap.mul ℝ DivisionOctonionReal).comp octStarCLM.toLinearMap
  paraLinear_right u := by
    rw [isRightParaLinear_iff]; intro p x
    change reProj ((star u * x) * p - star u * (x * p)) = 0
    rw [← associator_apply, reProj_oct_eq, octRe_associator, zero_smul]
  octInner_symm u v := by
    change star u * v = star (star v * u)
    rw [star_mul, star_star]
  real_inner_eq_re u v := by simpa using real_inner_oct_eq_star_mul u v

@[simp] theorem octInner_oct_apply (u v : DivisionOctonionReal) :
    octInner u v = star u * v := by rfl

@[simp] theorem octInnerAssoc_oct_apply (p u v : DivisionOctonionReal) :
    octInnerAssoc p u v = associator (star u) v p := by
  rw [octInnerAssoc_def, octInner_oct_apply, octInner_oct_apply, octSMulRight_oct_apply,
    associator_apply]

theorem one_mem_reSubmodule_oct :
    (1 : DivisionOctonionReal) ∈ reSubmodule DivisionOctonionReal := by
  rw [mem_reSubmodule_iff]; intro p q; simp [associator_apply]

section PiLp2Instance

/-- Finite `n`-dimensional octonionic Hilbert space `𝕆^n := PiLp 2 (fun _ : Fin n ↦ 𝕆)`. -/
abbrev EuclideanOctSpace (n : ℕ) : Type :=
  PiLp 2 fun _ : Fin n ↦ DivisionOctonionReal

variable {ι : Type*}

/-- Coordinatewise right `𝕆`-scalar multiplication on `PiLp 2 (fun _ : ι ↦ 𝕆)`. -/
noncomputable def piLp2OctSMulRight :
    (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ]
      (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) where
  toFun x :=
    { toFun p := WithLp.toLp 2 fun i ↦ x i * p
      map_add' p q := PiLp.ext fun i ↦ mul_add (x i) p q
      map_smul' r p := PiLp.ext fun i ↦ mul_smul_comm r (x i) p }
  map_add' x y := LinearMap.ext fun p ↦ PiLp.ext fun i ↦ add_mul (x i) (y i) p
  map_smul' r x := LinearMap.ext fun p ↦ PiLp.ext fun i ↦ smul_mul_assoc r (x i) p

/-- Coordinatewise left `𝕆`-scalar multiplication on `PiLp 2 (fun _ : ι ↦ 𝕆)`. -/
noncomputable def piLp2OctSMulLeft :
    DivisionOctonionReal →ₗ[ℝ] (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) →ₗ[ℝ]
      (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) where
  toFun p :=
    { toFun x := WithLp.toLp 2 fun i ↦ p * x i
      map_add' x y := PiLp.ext fun i ↦ mul_add p (x i) (y i)
      map_smul' r x := PiLp.ext fun i ↦ mul_smul_comm r p (x i) }
  map_add' p q := LinearMap.ext fun x ↦ PiLp.ext fun i ↦ add_mul p q (x i)
  map_smul' r p := LinearMap.ext fun x ↦ PiLp.ext fun i ↦ smul_mul_assoc r p (x i)

/-- Canonical `OctBimodule` structure on `PiLp 2 (fun _ : ι ↦ DivisionOctonionReal)`. -/
noncomputable instance instOctBimodulePiLp2 :
    OctBimodule (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) where
  octSMulRight := piLp2OctSMulRight
  octSMulRight_one x := by refine PiLp.ext fun i ↦ mul_one (x i)
  rightAssoc_swap x p q := by
    refine PiLp.ext fun i ↦ ?_
    simpa [piLp2OctSMulRight, associator_apply] using associator_swap_right (x i) q p
  octSMulLeft := piLp2OctSMulLeft
  octSMulLeft_one x := by refine PiLp.ext fun i ↦ one_mul (x i)
  leftAssoc_swap p q x := by
    refine PiLp.ext fun i ↦ ?_
    simpa [piLp2OctSMulLeft, associator_apply] using associator_swap_left q p (x i)
  leftAssoc_eq_midAssoc p q x := by
    refine PiLp.ext fun i ↦ ?_
    change p * q * x i - p * (q * x i) = q * x i * p - q * (x i * p)
    exact (associator_cycle_left p q (x i)).symm
  midAssoc_eq_rightAssoc q x p := by
    refine PiLp.ext fun i ↦ ?_
    change q * x i * p - q * (x i * p) = x i * p * q - x i * (p * q)
    exact (associator_cycle_left q (x i) p).symm

@[simp] theorem piLp2_octSMulRight_apply (x : PiLp 2 fun _ : ι ↦ DivisionOctonionReal)
    (p : DivisionOctonionReal) (i : ι) : (x ◃ p) i = x i * p := by rfl

@[simp] theorem piLp2_octSMulLeft_apply (p : DivisionOctonionReal)
    (x : PiLp 2 fun _ : ι ↦ DivisionOctonionReal) (i : ι) : (p ▹ x) i = p * x i := by rfl

theorem piLp2_mem_reSubmodule_iff {x : PiLp 2 fun _ : ι ↦ DivisionOctonionReal} :
    x ∈ reSubmodule (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) ↔
      ∀ i : ι, x i ∈ reSubmodule DivisionOctonionReal := by
  simp only [mem_reSubmodule_iff_comm, PiLp.ext_iff, piLp2_octSMulLeft_apply,
    piLp2_octSMulRight_apply]
  exact ⟨fun h i p ↦ h p i, fun h p i ↦ h i p⟩

variable [Fintype ι]

/-- Coordinatewise `𝕆`-valued inner product `∑ i, star (u i) * v i` on `PiLp 2`. -/
noncomputable def piLp2OctInner :
    (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) →ₗ[ℝ]
      (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) →ₗ[ℝ] DivisionOctonionReal where
  toFun u :=
    { toFun v := ∑ i : ι, star (u i) * v i
      map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [mul_smul_comm, Finset.smul_sum] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [star_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp [CayleyDickson.star_smul, smul_mul_assoc, Finset.smul_sum]

/-- Canonical `PreHilbertRightOctModule` structure on `PiLp 2 (fun _ : ι ↦ DivisionOctonionReal)`.
Since `DivisionOctonionReal` is complete, `PiLp 2` is a finite-dimensional Hilbert `𝕆`-bimodule. -/
noncomputable instance instPreHilbertRightOctModulePiLp2 :
    PreHilbertRightOctModule (PiLp 2 fun _ : ι ↦ DivisionOctonionReal) where
  octInner := piLp2OctInner
  paraLinear_right u := by
    rw [isRightParaLinear_iff]; intro p x
    rw [secondRightAssoc_def, reProj_oct_eq, octSMulRight_oct_apply]
    dsimp only [piLp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
    have hz : ∑ i : ι, octRe (star (u i) * x i * p - star (u i) * ((x ◃ p) i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [piLp2_octSMulRight_apply, ← associator_apply, octRe_associator]
    rw [hz, zero_smul]
  octInner_symm u v := by
    dsimp only [piLp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]
  real_inner_eq_re u v := by
    rw [PiLp.inner_apply]
    dsimp only [piLp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_oct_eq_star_mul (u i) (v i)

@[simp] theorem octInner_piLp2_apply (u v : PiLp 2 fun _ : ι ↦ DivisionOctonionReal) :
    octInner u v = ∑ i : ι, star (u i) * v i := by rfl

end PiLp2Instance

section Lp2Instance

variable {ι : Type*}

/-- Coordinatewise right `𝕆`-scalar multiplication on `lp (fun _ : ι ↦ DivisionOctonionReal) 2`. -/
noncomputable def lp2OctSMulRight :
    lp (fun _ : ι ↦ DivisionOctonionReal) 2 →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ]
      lp (fun _ : ι ↦ DivisionOctonionReal) 2 where
  toFun x :=
    { toFun p := ⟨fun i ↦ x i * p, (‖p‖ • x).2.mono' fun i ↦ by simp [norm_smul, mul_comm]⟩
      map_add' p q := lp.ext <| funext fun i ↦ mul_add (x i) p q
      map_smul' r p := lp.ext <| funext fun i ↦ mul_smul_comm r (x i) p }
  map_add' x y := LinearMap.ext fun p ↦ lp.ext <| funext fun i ↦ add_mul (x i) (y i) p
  map_smul' r x := LinearMap.ext fun p ↦ lp.ext <| funext fun i ↦ smul_mul_assoc r (x i) p

/-- Coordinatewise left `𝕆`-scalar multiplication on `lp (fun _ : ι ↦ DivisionOctonionReal) 2`. -/
noncomputable def lp2OctSMulLeft :
    DivisionOctonionReal →ₗ[ℝ] lp (fun _ : ι ↦ DivisionOctonionReal) 2 →ₗ[ℝ]
      lp (fun _ : ι ↦ DivisionOctonionReal) 2 where
  toFun p :=
    { toFun x := ⟨fun i ↦ p * x i, (‖p‖ • x).2.mono' fun i ↦ by simp [norm_smul]⟩
      map_add' x y := lp.ext <| funext fun i ↦ mul_add p (x i) (y i)
      map_smul' r x := lp.ext <| funext fun i ↦ mul_smul_comm r p (x i) }
  map_add' p q := LinearMap.ext fun x ↦ lp.ext <| funext fun i ↦ add_mul p q (x i)
  map_smul' r p := LinearMap.ext fun x ↦ lp.ext <| funext fun i ↦ smul_mul_assoc r p (x i)

/-- Canonical `OctBimodule` structure on `lp (fun _ : ι ↦ DivisionOctonionReal) 2`. -/
noncomputable instance instOctBimoduleLp2 :
    OctBimodule (lp (fun _ : ι ↦ DivisionOctonionReal) 2) where
  octSMulRight := lp2OctSMulRight
  octSMulRight_one x := by apply lp.ext; funext i; exact mul_one (x i)
  rightAssoc_swap x p q := by
    apply lp.ext; funext i
    simp only [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]
    simpa [lp2OctSMulRight, associator_apply] using associator_swap_right (x i) q p
  octSMulLeft := lp2OctSMulLeft
  octSMulLeft_one x := by apply lp.ext; funext i; exact one_mul (x i)
  leftAssoc_swap p q x := by
    apply lp.ext; funext i
    simp only [lp.coeFn_sub, lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply]
    simpa [lp2OctSMulLeft, associator_apply] using associator_swap_left q p (x i)
  leftAssoc_eq_midAssoc p q x := by
    apply lp.ext; funext i
    simp only [leftAssoc_def, lp.coeFn_sub, Pi.sub_apply]
    change p * q * x i - p * (q * x i) = q * x i * p - q * (x i * p)
    exact (associator_cycle_left p q (x i)).symm
  midAssoc_eq_rightAssoc q x p := by
    apply lp.ext; funext i
    simp only [rightAssoc_def, lp.coeFn_sub, Pi.sub_apply]
    change q * x i * p - q * (x i * p) = x i * p * q - x i * (p * q)
    exact (associator_cycle_left q (x i) p).symm

@[simp] theorem lp2_octSMulRight_apply (x : lp (fun _ : ι ↦ DivisionOctonionReal) 2)
    (p : DivisionOctonionReal) (i : ι) : (x ◃ p) i = x i * p := by rfl

@[simp] theorem lp2_octSMulLeft_apply (p : DivisionOctonionReal)
    (x : lp (fun _ : ι ↦ DivisionOctonionReal) 2) (i : ι) : (p ▹ x) i = p * x i := by rfl

/-- Summability of `i ↦ star (u i) * v i` in `DivisionOctonionReal` for `u, v ∈ ℓ²(ι, 𝕆)`. -/
theorem lp2_summable_star_mul (u v : lp (fun _ : ι ↦ DivisionOctonionReal) 2) :
    Summable fun i : ι ↦ star (u i) * v i := by
  have hmul : Summable fun i : ι ↦ ‖u i‖ * ‖v i‖ :=
    lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) u v
  exact Summable.of_norm_bounded hmul fun i ↦ by simp

/-- Infinite-series `𝕆`-valued inner product `∑' i, star (u i) * v i` on `ℓ²(ι, 𝕆)`. -/
noncomputable def lp2OctInner :
    lp (fun _ : ι ↦ DivisionOctonionReal) 2 →ₗ[ℝ]
      lp (fun _ : ι ↦ DivisionOctonionReal) 2 →ₗ[ℝ] DivisionOctonionReal where
  toFun u :=
    { toFun v := ∑' i : ι, star (u i) * v i
      map_add' v₁ v₂ := by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (lp2_summable_star_mul u v₁).tsum_add (lp2_summable_star_mul u v₂)
      map_smul' r v := by
        simp only [lp.coeFn_smul, Pi.smul_apply, mul_smul_comm, RingHom.id_apply]
        exact ((r • ContinuousLinearMap.id ℝ DivisionOctonionReal).map_tsum
          (lp2_summable_star_mul u v)).symm }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
      star_add, add_mul]
    exact (lp2_summable_star_mul u₁ v).tsum_add (lp2_summable_star_mul u₂ v)
  map_smul' r u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
      CayleyDickson.star_smul, smul_mul_assoc, RingHom.id_apply]
    exact ((r • ContinuousLinearMap.id ℝ DivisionOctonionReal).map_tsum
      (lp2_summable_star_mul u v)).symm

/-- Canonical `PreHilbertRightOctModule` structure on `lp (fun _ : ι ↦ DivisionOctonionReal) 2`. -/
noncomputable instance instPreHilbertRightOctModuleLp2 :
    PreHilbertRightOctModule (lp (fun _ : ι ↦ DivisionOctonionReal) 2) where
  octInner := lp2OctInner
  paraLinear_right u := by
    rw [isRightParaLinear_iff]; intro p x
    rw [secondRightAssoc_def, reProj_oct_eq, octSMulRight_oct_apply]
    dsimp only [lp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    have hs1 : Summable fun i : ι ↦ (star (u i) * x i) * p := by
      simpa only [ContinuousLinearMap.flip_apply, CayleyDickson.mulL_apply] using
        (CayleyDickson.mulL.flip p).summable (lp2_summable_star_mul u x)
    have hsum1 : (∑' i : ι, star (u i) * x i) * p = ∑' i : ι, (star (u i) * x i) * p := by
      have h := (CayleyDickson.mulL.flip p).map_tsum (lp2_summable_star_mul u x)
      simpa only [ContinuousLinearMap.flip_apply, CayleyDickson.mulL_apply] using h
    have hs2 : Summable fun i : ι ↦ star (u i) * ((x ◃ p) i) := lp2_summable_star_mul u (x ◃ p)
    rw [hsum1, ← hs1.tsum_sub hs2]
    have hre_tsum := octReCLM.map_tsum (hs1.sub hs2)
    simp only [octReCLM_apply] at hre_tsum
    rw [hre_tsum]
    have hz : (∑' i : ι, octRe ((star (u i) * x i) * p - star (u i) * ((x ◃ p) i))) = 0 := by
      simp [lp2_octSMulRight_apply, ← associator_apply]
    rw [hz, zero_smul]
  octInner_symm u v := by
    dsimp only [lp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    have h := octStarCLM.map_tsum (lp2_summable_star_mul v u)
    simp only [octStarCLM_apply, star_mul, star_star] at h
    exact h.symm
  real_inner_eq_re u v := by
    rw [lp.inner_eq_tsum]
    dsimp only [lp2OctInner, LinearMap.coe_mk, AddHom.coe_mk]
    have h := octReCLM.map_tsum (lp2_summable_star_mul u v)
    simp only [octReCLM_apply] at h
    rw [h]
    exact tsum_congr fun i ↦ real_inner_oct_eq_star_mul (u i) (v i)

@[simp] theorem octInner_lp2_apply (u v : lp (fun _ : ι ↦ DivisionOctonionReal) 2) :
    octInner u v = ∑' i : ι, star (u i) * v i := by rfl

theorem lp2_mem_reSubmodule_iff {x : lp (fun _ : ι ↦ DivisionOctonionReal) 2} :
    x ∈ reSubmodule (lp (fun _ : ι ↦ DivisionOctonionReal) 2) ↔
      ∀ i : ι, x i ∈ reSubmodule DivisionOctonionReal := by
  simp only [mem_reSubmodule_iff_comm, lp.ext_iff, funext_iff, lp2_octSMulLeft_apply,
    lp2_octSMulRight_apply]
  exact ⟨fun h i p ↦ h p i, fun h p i ↦ h i p⟩

end Lp2Instance

/-! ### Errata #1 & #2 Counterexamples on `DivisionOctonionReal` -/

private theorem octInnerAssoc_fano_124 :
    octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) = (-2 : ℝ) • octBasis 7 := by
  rcases octBasis_mul_fano with ⟨f123, _, f176, f246, _, f347, _⟩
  have r176 := octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) f176
  have h16 : octBasis 1 * octBasis 6 = -octBasis 7 := r176.2.1
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  rw [octInnerAssoc_def, octInner_oct_apply, octInner_oct_apply, octSMulRight_oct_apply, he1,
    neg_mul, f123, neg_mul, f347, f246, neg_mul, h16, neg_neg]
  have h2 : (-2 : ℝ) = -(1 + 1) := by norm_num
  rw [h2, neg_smul, add_smul, one_smul]; abel

private theorem octInnerAssoc_fano_124_ne_zero :
    octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) ≠ 0 := by
  rw [octInnerAssoc_fano_124]
  intro h
  have hn := congr_arg norm h
  rw [norm_smul, norm_octBasis, mul_one, norm_zero, Real.norm_eq_abs] at hn
  norm_num at hn

/-- Erratum #1 counterexample (`251103Oselfadjoint.tex:443`):
on `H = DivisionOctonionReal` with `u = e_1`, `v = e_2`, `p = e_4`, the printed sign
`+∑_{i=1}^7 ⟨u, [v, e_i, p]⟩_ℝ • e_i` disagrees with `B_p(u, v) = (-2) • e_7`. -/
theorem octInnerAssoc_paper_sign_counterexample :
    octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) ≠
      ∑ i : Fin 7,
        ⟪octBasis 1, rightAssoc (octBasis 2) (octBasis i.succ) (octBasis 4)⟫_ℝ •
          octBasis i.succ := by
  intro h
  have hneg := octInnerAssoc_eq_neg_sum (octBasis 4) (octBasis 1) (octBasis 2)
  rw [← h] at hneg
  have h2 : (2 : ℝ) • octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
  exact octInnerAssoc_fano_124_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Erratum #2 counterexample (`251103Oselfadjoint.tex:460`):
there exists a continuous right para-linear functional `f : 𝕆 → 𝕆` (`x ↦ e_1 * x`) for which NO
`z ∈ 𝕆` satisfies `f(x) = ⟨x, z⟩` for all `x ∈ 𝕆` (whereas `f(x) = ⟨-e_1, x⟩` holds). -/
theorem riesz_paper_order_counterexample :
    ∃ f : RightParaLinearMap DivisionOctonionReal DivisionOctonionReal,
      Continuous f ∧
        ¬ ∃ z : DivisionOctonionReal, ∀ x : DivisionOctonionReal, f x = octInner x z := by
  refine ⟨octInner_bundled (-octBasis 1 : DivisionOctonionReal),
    continuous_octInner_right (-octBasis 1), ?_⟩
  rintro ⟨z, hz⟩
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have hz1 : z = octBasis 1 := by
    have h1 := hz 1
    rw [octInner_bundled_apply, octInner_oct_apply, octInner_oct_apply, star_neg, he1, neg_neg,
      mul_one, star_one, one_mul] at h1
    exact h1.symm
  have hze := hz (octBasis 1)
  rw [hz1, octInner_bundled_apply, octInner_self (octBasis 1), norm_octBasis, one_pow, one_smul,
    octInner_oct_apply, star_neg, he1, neg_neg, hsq] at hze
  have hre := congr_arg octRe hze
  rw [map_neg, octRe_one] at hre
  linarith

/-! ### Sections 2.4 (Lemma 2.10(4), Theorem 2.12) & 2.5 (Lemmas 2.13 & 2.14) -/

section BimoduleAlgebraHelpers

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [OctBimodule M]

/-- Mixed bimodule action on elements of `Re M`: `p ▹ (u ◃ q) = u ◃ (p * q)`. -/
theorem octSMulLeft_octSMulRight_of_mem_reSubmodule {u : M} (hu : u ∈ reSubmodule M)
    (p q : DivisionOctonionReal) :
    p ▹ (u ◃ q) = u ◃ (p * q) := by
  rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu p q),
    mem_reSubmodule_iff_comm.mp hu p,
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu p q)]

/-- Membership in `reSubmodule M` is equivalent to being fixed by `reProj`. -/
theorem mem_reSubmodule_iff_reProj_eq {x : M} :
    x ∈ reSubmodule M ↔ reProj x = x :=
  ⟨reProj_eq_self_of_mem, fun h ↦ h ▸ reProj_mem x⟩

end BimoduleAlgebraHelpers

section BimoduleHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- Lemma 2.10(4), right case (`251103Oselfadjoint.tex:450`, `\label{lem:inner_product}`):
if `v ∈ Re H`, then `B_p(u, v) = 0`. -/
theorem octInnerAssoc_eq_zero_of_mem_reSubmodule_right {v : H} (hv : v ∈ reSubmodule H)
    (p : DivisionOctonionReal) (u : H) :
    octInnerAssoc p u v = 0 :=
  (octInner_bundled u).secondRightAssoc_eq_zero_of_mem_reSubmodule hv p

/-- Lemma 2.10(4), left case (`251103Oselfadjoint.tex:450`, `\label{lem:inner_product}`):
if `u ∈ Re H`, then `B_p(u, v) = 0`. -/
theorem octInnerAssoc_eq_zero_of_mem_reSubmodule_left {u : H} (hu : u ∈ reSubmodule H)
    (p : DivisionOctonionReal) (v : H) :
    octInnerAssoc p u v = 0 := by
  rw [octInnerAssoc_skew, octInnerAssoc_eq_zero_of_mem_reSubmodule_right hu, neg_zero]

theorem octInner_octSMulRight_right_of_mem_reSubmodule {v : H} (hv : v ∈ reSubmodule H)
    (u : H) (p : DivisionOctonionReal) :
    octInner u (v ◃ p) = octInner u v * p := by
  rw [octInner_octSMulRight_right, octInnerAssoc_eq_zero_of_mem_reSubmodule_right hv, sub_zero]

theorem octInner_octSMulRight_left_of_mem_reSubmodule_right {v : H} (hv : v ∈ reSubmodule H)
    (u : H) (p : DivisionOctonionReal) :
    octInner (u ◃ p) v = star p * octInner u v := by
  rw [octInner_octSMulRight_left, octInnerAssoc_eq_zero_of_mem_reSubmodule_right hv, sub_zero]

theorem octInner_octSMulRight_right_of_mem_reSubmodule_left {u : H} (hu : u ∈ reSubmodule H)
    (v : H) (p : DivisionOctonionReal) :
    octInner u (v ◃ p) = octInner u v * p := by
  rw [octInner_octSMulRight_right, octInnerAssoc_eq_zero_of_mem_reSubmodule_left hu, sub_zero]

theorem octInner_octSMulRight_left_of_mem_reSubmodule {u : H} (hu : u ∈ reSubmodule H)
    (v : H) (p : DivisionOctonionReal) :
    octInner (u ◃ p) v = star p * octInner u v := by
  rw [octInner_octSMulRight_left, octInnerAssoc_eq_zero_of_mem_reSubmodule_left hu, sub_zero]

/-- Theorem 2.12(1) (`251103Oselfadjoint.tex:473`, `\label{thm:tensor_decomp}`):
for `u, v ∈ Re H`, the octonionic inner product `⟨u, v⟩` lies in `Re 𝕆 = ℝ • 1`. -/
theorem octInner_mem_reSubmodule {u v : H} (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) :
    octInner u v ∈ reSubmodule DivisionOctonionReal := by
  rw [mem_reSubmodule_iff]; intro p q
  rw [leftAssoc_oct_apply, associator_swap_right, neg_eq_zero, associator_apply, sub_eq_zero]
  have hway1 : octInner (u ◃ star p) (v ◃ q) = (p * octInner u v) * q := by
    rw [octInner_octSMulRight_right_of_mem_reSubmodule hv,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hv, star_star]
  have hway2 : octInner (v ◃ q) (u ◃ star p) = (star q * star (octInner u v)) * star p := by
    rw [octInner_octSMulRight_right_of_mem_reSubmodule hu,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hu, octInner_symm v u]
  have hway2' : octInner (u ◃ star p) (v ◃ q) = p * (octInner u v * q) := by
    rw [octInner_symm (u ◃ star p) (v ◃ q), hway2, star_mul, star_star, star_mul, star_star,
      star_star]
  exact hway1.symm.trans hway2'

/-- Theorem 2.12(1), explicit real-scalar form (`251103Oselfadjoint.tex:473`):
for `u, v ∈ Re H`, `⟨u, v⟩ = ⟨u, v⟩_ℝ • 1`. -/
theorem octInner_eq_real_inner_smul_one {u v : H}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) :
    octInner u v = ⟪u, v⟫_ℝ • (1 : DivisionOctonionReal) := by
  rw [← reProj_eq_self_of_mem (octInner_mem_reSubmodule hu hv), reProj_oct_eq, octRe_octInner]

theorem star_octInner_of_mem_reSubmodule {u v : H}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) :
    star (octInner u v) = octInner u v := by
  rw [octInner_eq_real_inner_smul_one hu hv, CayleyDickson.star_smul, star_one]

/-- Inner product of elementary tensor terms `u ◃ p` and `v ◃ q` (`u, v ∈ Re H`). -/
theorem octInner_octSMulRight_of_mem_reSubmodule {u v : H}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (p q : DivisionOctonionReal) :
    octInner (u ◃ p) (v ◃ q) = ⟪u, v⟫_ℝ • (star p * q) := by
  rw [octInner_octSMulRight_right_of_mem_reSubmodule hv,
    octInner_octSMulRight_left_of_mem_reSubmodule_right hv,
    octInner_eq_real_inner_smul_one hu hv, mul_smul_comm, mul_one, smul_mul_assoc]

/-- Inner product of left elementary tensor terms `p ▹ u` and `q ▹ v` (`u, v ∈ Re H`). -/
theorem octInner_octSMulLeft_of_mem_reSubmodule {u v : H}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (p q : DivisionOctonionReal) :
    octInner (p ▹ u) (q ▹ v) = ⟪u, v⟫_ℝ • (star p * q) := by
  rw [mem_reSubmodule_iff_comm.mp hu p, mem_reSubmodule_iff_comm.mp hv q,
    octInner_octSMulRight_of_mem_reSubmodule hu hv]

/-- Theorem 2.12(2) (`251103Oselfadjoint.tex:474-477`, `\label{thm:tensor_decomp}`):
for `x = ∑_{i=0}^7 e_i ▹ x_i` and `y = ∑_{j=0}^7 e_j ▹ y_j` with `x_i, y_j ∈ Re H`,
`⟨x, y⟩ = ∑_{i,j=0}^7 ⟨x_i, y_j⟩_ℝ • (star e_i * e_j)`. -/
theorem octInner_eq_sum_reSubmodule {x y : Fin 8 → H}
    (hx : ∀ i, x i ∈ reSubmodule H) (hy : ∀ j, y j ∈ reSubmodule H) :
    octInner (∑ i : Fin 8, octBasis i ▹ x i) (∑ j : Fin 8, octBasis j ▹ y j) =
      ∑ i : Fin 8, ∑ j : Fin 8, ⟪x i, y j⟫_ℝ • (star (octBasis i) * octBasis j) := by
  have h1 : octInner (∑ i : Fin 8, octBasis i ▹ x i) =
      ∑ i : Fin 8, octInner (octBasis i ▹ x i) := map_sum octInner _ _
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    octInner_octSMulLeft_of_mem_reSubmodule (hx i) (hy j) (octBasis i) (octBasis j)

/-- Right-action version of Theorem 2.12(2). -/
theorem octInner_eq_sum_reSubmodule_right {x y : Fin 8 → H}
    (hx : ∀ i, x i ∈ reSubmodule H) (hy : ∀ j, y j ∈ reSubmodule H) :
    octInner (∑ i : Fin 8, x i ◃ octBasis i) (∑ j : Fin 8, y j ◃ octBasis j) =
      ∑ i : Fin 8, ∑ j : Fin 8, ⟪x i, y j⟫_ℝ • (star (octBasis i) * octBasis j) := by
  have hx' : (∑ i : Fin 8, x i ◃ octBasis i) = ∑ i : Fin 8, octBasis i ▹ x i :=
    Finset.sum_congr rfl fun i _ ↦ (mem_reSubmodule_iff_comm.mp (hx i) (octBasis i)).symm
  have hy' : (∑ j : Fin 8, y j ◃ octBasis j) = ∑ j : Fin 8, octBasis j ▹ y j :=
    Finset.sum_congr rfl fun j _ ↦ (mem_reSubmodule_iff_comm.mp (hy j) (octBasis j)).symm
  rw [hx', hy', octInner_eq_sum_reSubmodule hx hy]

/-- Orthogonal real inner product expansion over `{e_0, ..., e_7}` with `Re H` coefficients. -/
theorem real_inner_sum_reSubmodule {x y : Fin 8 → H}
    (hx : ∀ i, x i ∈ reSubmodule H) (hy : ∀ j, y j ∈ reSubmodule H) :
    ⟪∑ i : Fin 8, octBasis i ▹ x i, ∑ j : Fin 8, octBasis j ▹ y j⟫_ℝ =
      ∑ i : Fin 8, ⟪x i, y i⟫_ℝ := by
  rw [real_inner_eq_octRe, octInner_eq_sum_reSubmodule hx hy, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  have hterm : ∀ j : Fin 8,
      octRe (⟪x i, y j⟫_ℝ • (star (octBasis i) * octBasis j)) =
        if i = j then ⟪x i, y j⟫_ℝ else 0 := fun j ↦ by
    rw [map_smul, smul_eq_mul, ← real_inner_oct_eq_star_mul, inner_octBasis]
    split_ifs <;> ring
  simp [hterm]

/-- Isometric norm-squared formula `‖∑_{i=0}^7 e_i ▹ x_i‖^2 = ∑_{i=0}^7 ‖x_i‖^2` for `x_i ∈ Re H`
(`Theorem 2.12`). -/
theorem norm_sq_sum_reSubmodule {x : Fin 8 → H} (hx : ∀ i, x i ∈ reSubmodule H) :
    ‖∑ i : Fin 8, octBasis i ▹ x i‖ ^ 2 = ∑ i : Fin 8, ‖x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_sum_reSubmodule hx hx]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x i)

/-! ### Section 2.5: Lemma 2.13 (Adjoint of Left Multiplication) & Erratum #3 -/

/-- Lemma 2.13(1) (`251103Oselfadjoint.tex:490`, `\label{lem:left_mult_adjoint}`):
`⟨u, star p ▹ v⟩_ℝ = ⟨p ▹ u, v⟩_ℝ` for all `u, v ∈ H` and `p ∈ 𝕆`. -/
theorem real_inner_octSMulLeft (p : DivisionOctonionReal) (u v : H) :
    ⟪u, star p ▹ v⟫_ℝ = ⟪p ▹ u, v⟫_ℝ := by
  have h_elem : ∀ {u₀ v₀ : H} (hu : u₀ ∈ reSubmodule H) (hv : v₀ ∈ reSubmodule H)
      (a b : DivisionOctonionReal),
      ⟪u₀ ◃ a, star p ▹ (v₀ ◃ b)⟫_ℝ = ⟪p ▹ (u₀ ◃ a), v₀ ◃ b⟫_ℝ := by
    intro u₀ v₀ hu hv a b
    rw [octSMulLeft_octSMulRight_of_mem_reSubmodule hv (star p) b,
      octSMulLeft_octSMulRight_of_mem_reSubmodule hu p a,
      real_inner_eq_octRe, real_inner_eq_octRe,
      octInner_octSMulRight_of_mem_reSubmodule hu hv a (star p * b),
      octInner_octSMulRight_of_mem_reSubmodule hu hv (p * a) b,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, star_mul, ← octRe_mul_assoc]
  conv_lhs => rw [eq_sum_reProj_octBasis u, eq_sum_reProj_octBasis v]
  conv_rhs => rw [eq_sum_reProj_octBasis u, eq_sum_reProj_octBasis v]
  rw [map_sum (LeftOctModule.octSMulLeft (star p)), map_sum (LeftOctModule.octSMulLeft p),
    sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    h_elem (reProj_mem _) (reProj_mem _) (octBasis i) (octBasis j)

theorem real_inner_octSMulLeft_left (p : DivisionOctonionReal) (u v : H) :
    ⟪p ▹ u, v⟫_ℝ = ⟪u, star p ▹ v⟫_ℝ := (real_inner_octSMulLeft p u v).symm

/-- Norm multiplicativity `‖p ▹ u‖ = ‖p‖ * ‖u‖` of left octonion multiplication on any
pre-Hilbert `𝕆`-bimodule. -/
@[simp] theorem norm_octSMulLeft (p : DivisionOctonionReal) (u : H) :
    ‖p ▹ u‖ = ‖p‖ * ‖u‖ := by
  have hsq : ‖p ▹ u‖ ^ 2 = (‖p‖ * ‖u‖) ^ 2 := by
    calc ‖p ▹ u‖ ^ 2
        = ⟪p ▹ u, p ▹ u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u, star p ▹ (p ▹ u)⟫_ℝ := real_inner_octSMulLeft_left p u (p ▹ u)
      _ = ⟪u, (‖p‖ ^ 2) • u⟫_ℝ := by rw [octSMulLeft_star_mul]
      _ = ‖p‖ ^ 2 * ⟪u, u⟫_ℝ := real_inner_smul_right _ _ _
      _ = (‖p‖ * ‖u‖) ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg p) (norm_nonneg u))).mp hsq

/-- Left octonionic multiplication `(p ▹ ·)` as a continuous `ℝ`-linear map `H →L[ℝ] H`. -/
noncomputable def octSMulLeftCLM (p : DivisionOctonionReal) : H →L[ℝ] H :=
  (LeftOctModule.octSMulLeft (M := H) p).mkContinuous ‖p‖ fun u ↦ by rw [norm_octSMulLeft]

@[simp] theorem octSMulLeftCLM_apply (p : DivisionOctonionReal) (u : H) :
    octSMulLeftCLM p u = p ▹ u := by rfl

theorem continuous_octSMulLeft (p : DivisionOctonionReal) :
    Continuous fun u : H ↦ p ▹ u := (octSMulLeftCLM p).continuous

/-- Lemma 2.13(2), corrected sign (`251103Oselfadjoint.tex:491`, `\label{lem:left_mult_adjoint}`):
`⟨u, star p ▹ v⟩ = ⟨p ▹ u, v⟩ - B_p(u, v)`. -/
theorem octInner_octSMulLeft_right (p : DivisionOctonionReal) (u v : H) :
    octInner u (star p ▹ v) = octInner (p ▹ u) v - octInnerAssoc p u v := by
  set w := octInner u (star p ▹ v) - octInner (p ▹ u) v
  have hw_re : octRe w = 0 := by
    rw [map_sub, octRe_octInner, octRe_octInner, real_inner_octSMulLeft, sub_self]
  have hw_decomp : w = -∑ k : Fin 7, octRe (w * octBasis k.succ) • octBasis k.succ := by
    conv_lhs => rw [oct_eq_sum_octBasis w]
    rw [Fin.sum_univ_succ, octBasis_zero, star_one, mul_one, hw_re, zero_smul, zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [star_octBasis_succ, mul_neg, map_neg, neg_smul]
  have hcoef : ∀ k : Fin 7,
      octRe (w * octBasis k.succ) = ⟪u, rightAssoc v p (octBasis k.succ)⟫_ℝ := fun k ↦ by
    have hmid : midAssoc (star p) v (octBasis k.succ) = rightAssoc v p (octBasis k.succ) := by
      rw [OctBimodule.midAssoc_eq_rightAssoc, rightAssoc_star_right_gen, rightAssoc_swap, neg_neg]
    calc octRe (w * octBasis k.succ)
        = octRe (octInner u (star p ▹ v) * octBasis k.succ) -
            octRe (octInner (p ▹ u) v * octBasis k.succ) := by rw [sub_mul, map_sub]
      _ = octRe (octInner u ((star p ▹ v) ◃ octBasis k.succ)) -
            octRe (octInner (p ▹ u) (v ◃ octBasis k.succ)) := by
            rw [octRe_octInner_octSMulRight, octRe_octInner_octSMulRight]
      _ = ⟪u, (star p ▹ v) ◃ octBasis k.succ⟫_ℝ - ⟪p ▹ u, v ◃ octBasis k.succ⟫_ℝ := by
            rw [octRe_octInner, octRe_octInner]
      _ = ⟪u, midAssoc (star p) v (octBasis k.succ)⟫_ℝ := by
            rw [real_inner_octSMulLeft_left, ← inner_sub_right, ← midAssoc_def]
      _ = ⟪u, rightAssoc v p (octBasis k.succ)⟫_ℝ := by rw [hmid]
  have hw_eq : w = -octInnerAssoc p u v := by
    rw [hw_decomp, octInnerAssoc_eq_sum]
    exact congr_arg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [hcoef k])
  calc octInner u (star p ▹ v)
      = w + octInner (p ▹ u) v := (sub_add_cancel _ _).symm
    _ = octInner (p ▹ u) v - octInnerAssoc p u v := by rw [hw_eq]; abel

/-- Equivalent rearranged form of Lemma 2.13(2):
`⟨p ▹ u, v⟩ = ⟨u, star p ▹ v⟩ + B_p(u, v)`. -/
theorem octInner_octSMulLeft_left (p : DivisionOctonionReal) (u v : H) :
    octInner (p ▹ u) v = octInner u (star p ▹ v) + octInnerAssoc p u v := by
  rw [octInner_octSMulLeft_right, sub_add_cancel]

/-! ### Section 2.5: Lemma 2.14 (Real Part Operator Properties) -/

/-- Lemma 2.14(1) (`251103Oselfadjoint.tex:525`, `\label{lem:re=re*}`):
the real-part projection `reProj` is self-adjoint with respect to `⟪·, ·⟫_ℝ`:
`⟪reProj x, y⟫_ℝ = ⟪x, reProj y⟫_ℝ`. -/
theorem real_inner_reProj_symm (x y : H) :
    ⟪reProj x, y⟫_ℝ = ⟪x, reProj y⟫_ℝ := by
  rw [reProj_eq_formula x, reProj_eq_formula y, inner_sub_left, inner_smul_left, inner_smul_left,
    sum_inner, inner_sub_right, inner_smul_right, inner_smul_right, inner_sum]
  simp only [conj_trivial]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_octSMulRight, real_inner_octSMulLeft_left, star_octBasis_succ,
    octSMulRight_neg_right, octSMulLeft_neg_left, octSMulLeft_neg_right, neg_neg,
    ← octBimodule_flex]

/-- Orthogonality `⟪reProj x, y - reProj y⟫_ℝ = 0` between `Re H` and `(1 - reProj) H`. -/
theorem real_inner_reProj_sub_self (x y : H) :
    ⟪reProj x, y - reProj y⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_reProj_symm x (reProj y), reProj_idempotent,
    real_inner_reProj_symm x y, sub_self]

/-- Pythagorean decomposition `‖x‖^2 = ‖reProj x‖^2 + ‖x - reProj x‖^2`. -/
theorem norm_sq_eq_norm_sq_reProj_add (x : H) :
    ‖x‖ ^ 2 = ‖reProj x‖ ^ 2 + ‖x - reProj x‖ ^ 2 := by
  have hx : x = reProj x + (x - reProj x) := by abel
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, real_inner_reProj_sub_self x x, mul_zero, add_zero]

/-- Contractivity `‖reProj x‖ ≤ ‖x‖` of the real-part projection (used in Theorem 5.7). -/
theorem norm_reProj_le (x : H) : ‖reProj x‖ ≤ ‖x‖ := by
  have hsq : ‖reProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_norm_sq_reProj_add x]; linarith [sq_nonneg ‖x - reProj x‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2

/-- `reProj` bundled as a continuous `ℝ`-linear projection `H →L[ℝ] H` of norm `≤ 1`. -/
noncomputable def reProjCLM : H →L[ℝ] H :=
  (reProj (M := H)).mkContinuous 1 fun x ↦ by simpa using norm_reProj_le x

@[simp] theorem reProjCLM_apply (x : H) : reProjCLM x = reProj x := by rfl

theorem norm_reProjCLM_le : ‖(reProjCLM : H →L[ℝ] H)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem continuous_reProj : Continuous (reProj : H → H) := (reProjCLM (H := H)).continuous

/-- `reSubmodule H` is a closed `ℝ`-linear subspace of `H`. -/
theorem isClosed_reSubmodule : IsClosed (reSubmodule H : Set H) := by
  have hset : (reSubmodule H : Set H) = {x : H | reProj x = x} := by
    ext x; exact mem_reSubmodule_iff_reProj_eq
  rw [hset]
  exact isClosed_eq continuous_reProj continuous_id

/-- In any complete Hilbert `𝕆`-bimodule `H`, `reSubmodule H` is a complete real Hilbert space. -/
instance instCompleteSpaceReSubmodule [CompleteSpace H] : CompleteSpace (reSubmodule H) :=
  isClosed_reSubmodule.completeSpace_coe

/-- Coordinate Parseval identity `‖m‖^2 = ∑_{j=0}^7 ‖reProj (star e_j ▹ m)‖^2`. -/
theorem norm_sq_eq_sum_reProj (m : H) :
    ‖m‖ ^ 2 = ∑ j : Fin 8, ‖reProj (star (octBasis j) ▹ m)‖ ^ 2 := by
  conv_lhs => rw [eq_sum_octBasis_reProj m]
  exact norm_sq_sum_reSubmodule fun j ↦ reProj_mem _

/-- Lemma 2.14(2) (`251103Oselfadjoint.tex:526`, `\label{lem:re=re*}`):
`x = 0` if and only if `⟨x, y⟩ = 0` for all `y ∈ Re H`. -/
theorem eq_zero_iff_octInner_eq_zero_on_reSubmodule {x : H} :
    x = 0 ↔ ∀ y ∈ reSubmodule H, octInner x y = 0 := by
  constructor
  · rintro rfl _ _; simp
  · intro h
    have hself : octInner x x = 0 := by
      conv_lhs => arg 2; rw [eq_sum_reProj_octBasis x]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [octInner_octSMulRight_right_of_mem_reSubmodule (reProj_mem _),
        h _ (reProj_mem _), zero_mul]
    exact octInner_self_eq_zero.mp hself

/-- Symmetric version of Lemma 2.14(2): `x = 0 ↔ ∀ y ∈ Re H, ⟨y, x⟩ = 0`. -/
theorem eq_zero_iff_octInner_left_eq_zero_on_reSubmodule {x : H} :
    x = 0 ↔ ∀ y ∈ reSubmodule H, octInner y x = 0 := by
  rw [eq_zero_iff_octInner_eq_zero_on_reSubmodule]
  exact forall₂_congr fun y _ ↦ ⟨fun h ↦ by rw [octInner_symm y x, h, star_zero],
    fun h ↦ by rw [octInner_symm x y, h, star_zero]⟩

/-- Real-inner-product orthogonality against `Re H` characterizes `reProj x = 0`. -/
theorem reProj_eq_zero_iff_real_inner_eq_zero_on_reSubmodule {x : H} :
    reProj x = 0 ↔ ∀ y ∈ reSubmodule H, ⟪x, y⟫_ℝ = 0 := by
  constructor
  · intro hx y hy
    rw [← reProj_eq_self_of_mem hy, ← real_inner_reProj_symm, hx, inner_zero_left]
  · intro h
    have h0 : ⟪reProj x, reProj x⟫_ℝ = 0 := by
      rw [real_inner_reProj_symm, reProj_idempotent]
      exact h (reProj x) (reProj_mem x)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0

end BimoduleHilbert

/-! ### Erratum #3 Counterexample on `DivisionOctonionReal` -/

/-- Erratum #3 counterexample (`251103Oselfadjoint.tex:491`):
on `H = DivisionOctonionReal` with `u = e_1`, `v = e_2`, `p = e_4`, the printed `+` sign
`⟨u, star p ▹ v⟩ = ⟨p ▹ u, v⟩ + B_p(u, v)` fails (`e_7 ≠ -3 • e_7`). -/
theorem octInner_octSMulLeft_paper_sign_counterexample :
    octInner (octBasis 1) (star (octBasis 4) ▹ octBasis 2) ≠
      octInner (octBasis 4 ▹ octBasis 1) (octBasis 2) +
        octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) := by
  rw [octInner_octSMulLeft_right]
  intro h
  have hsum : octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) +
      octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) = 0 := by
    calc octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2) +
          octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2)
        = (octInner (octBasis 4 ▹ octBasis 1) (octBasis 2) +
            octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2)) -
          (octInner (octBasis 4 ▹ octBasis 1) (octBasis 2) -
            octInnerAssoc (octBasis 4) (octBasis 1) (octBasis 2)) := by abel
      _ = 0 := by rw [← h, sub_self]
  rw [← two_smul ℝ] at hsum
  exact octInnerAssoc_fano_124_ne_zero ((smul_eq_zero.mp hsum).resolve_left two_ne_zero)

end Papers.arxiv_2512_04707
