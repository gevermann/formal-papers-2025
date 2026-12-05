module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.Analysis.Quaternion.SSpectrum
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
public import TauCeti.Analysis.Quaternion.Basic

/-!
# Preliminaries on Quaternionic Operator Banach Algebras and Axially Reduced Domains

This module formalizes the foundational operator-algebraic and axial-slice preliminaries of
Sections 1--2 of `arXiv:2510.19523` under standard Lean axioms:

1. **Operator Banach algebra structure (`E →L[ℍᵐᵒᵖ] E`)**: Tate normed-ring instances on
   $\mathbb{H}$ and $\mathbb{H}^{\mathrm{op}}$ together with the real normed-algebra structure on
   bounded right-linear operators $E \to_L[\mathbb{H}^{\mathrm{op}}] E$, enabling direct use of
   quadratic $S$-pencils, the $S$-resolvent set, and the $S$-spectrum.
2. **Slice commutants and axially symmetric reduced sets**: the imaginary unit direction
   $I_q \in \mathbb{S}$, identification of the complex slice $\mathbb{C}_{I_q}$ with the
   commutant of $q \in \mathbb{H} \setminus \mathbb{R}$, and the topological correspondence between
   axially symmetric subsets $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ and reduced
   subsets $\Omega_{\mathrm{red}} \subseteq \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$.

## Main declarations

- `Papers.arxiv_2510_19523.instNormedAlgebraRealQuatCLM`,
  `Papers.arxiv_2510_19523.norm_restrictScalars_real`: real `NormedAlgebra` structure and
  operator-norm compatibility on `E →L[ℍᵐᵒᵖ] E`.
- `Papers.arxiv_2510_19523.imagUnit`, `Papers.arxiv_2510_19523.complexSlice`,
  `Papers.arxiv_2510_19523.complexSlice_imagUnit_eq_commutant`: slice direction and commutant
  characterization.
- `Papers.arxiv_2510_19523.axiallyReducedSet`, `Papers.arxiv_2510_19523.axialCompletion`,
  `Papers.arxiv_2510_19523.isOpen_axiallyReducedSet`,
  `Papers.arxiv_2510_19523.isConnected_axiallyReducedSet`,
  `Papers.arxiv_2510_19523.isConnected_axialCompletion`: axially symmetric reduction
  $\Omega_{\mathrm{red}}$, axial completion, openness, and connectedness.

## Source correspondence

Corresponds to `sn-article.tex` (Section 2, lines 246--279):
- Imaginary unit sphere, slice $\mathbb{C}_{I_q}$, and commutant (lines 256--268): `imagUnit`,
  `complexSlice`, `complexSlice_imagUnit_eq_commutant`
- Definition 2.1 (lines 274--279): `axiallyReducedSet`, `axialCompletion`,
  `isOpen_axiallyReducedSet`, `isConnected_axiallyReducedSet`, `isConnected_axialCompletion`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace RightActions ENNReal NNReal TauCeti.RingOpNorm

namespace Papers.arxiv_2510_19523

/-! ### 1. Operator Banach Algebra Setup (`E →L[ℍᵐᵒᵖ] E`) -/

section OperatorBanachAlgebra

/-- The real quaternions $\mathbb{H}$ form a Tate normed ring via their real normed-algebra
structure. -/
scoped instance instIsTateQuat : TauCeti.NormedRing.IsTate ℍ :=
  TauCeti.NormedRing.IsTate.of_normedAlgebra ℝ

/-- The opposite ring $\mathbb{H}^{\mathrm{op}}$ forms a Tate normed ring via its real
normed-algebra structure. -/
scoped instance instIsTateQuatOp : TauCeti.NormedRing.IsTate ℍᵐᵒᵖ :=
  TauCeti.NormedRing.IsTate.of_normedAlgebra ℝ

/-- Right multiplication by quaternions on $\mathbb{H}$ scales the norm multiplicatively. -/
scoped instance instNormSMulClassQuatOpQuat : NormSMulClass ℍᵐᵒᵖ ℍ where
  norm_smul q x := by
    change ‖x * unop q‖ = ‖q‖ * ‖x‖
    rw [norm_mul, norm_unop, mul_comm]

/-- Real scalars and right quaternionic multiplication form a scalar tower on $\mathbb{H}$. -/
scoped instance instIsScalarTowerRealQuatOpQuat : IsScalarTower ℝ ℍᵐᵒᵖ ℍ where
  smul_assoc r q x := by
    change x * (r • unop q) = r • (x * unop q)
    exact mul_smul_comm r x (unop q)

/-- Right quaternionic scalar multiplication commutes with real scalar multiplication whenever
$\mathbb{R} \to \mathbb{H}^{\mathrm{op}} \to E$ is a scalar tower. -/
scoped instance instSMulCommClassQuatOpReal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] : SMulCommClass ℍᵐᵒᵖ ℝ E where
  smul_comm q r x := by
    have hr : (r • (1 : ℍᵐᵒᵖ)) • x = r • x := by rw [smul_assoc, one_smul]
    calc q • (r • x)
        = q • ((r • (1 : ℍᵐᵒᵖ)) • x) := by rw [hr]
      _ = (q * (r • (1 : ℍᵐᵒᵖ))) • x := (mul_smul q _ x).symm
      _ = (r • q) • x := by rw [mul_smul_comm, mul_one]
      _ = r • (q • x) := smul_assoc r q x

/-- Real scalar multiplication commutes with right quaternionic scalar multiplication whenever
$\mathbb{R} \to \mathbb{H}^{\mathrm{op}} \to E$ is a scalar tower. -/
scoped instance instSMulCommClassRealQuatOp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] : SMulCommClass ℝ ℍᵐᵒᵖ E :=
  SMulCommClass.symm ℍᵐᵒᵖ ℝ E

/-- Bounded right-linear operators on a normed right $\mathbb{H}$-module form a normed
$\mathbb{R}$-algebra under the operator norm. -/
noncomputable scoped instance instNormedAlgebraRealQuatCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] :
    NormedAlgebra ℝ (E →L[ℍᵐᵒᵖ] E) where
  norm_smul_le r T := by
    refine ContinuousLinearMap.ringOpNorm_le_bound (r • T)
      (mul_nonneg (norm_nonneg r) (ContinuousLinearMap.ringOpNorm_nonneg T)) fun x ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_ringOpNorm T x) (norm_nonneg r)

/-- The real operator norm of the $\mathbb{R}$-scalar restriction of
$T : E \to_L[\mathbb{H}^{\mathrm{op}}] E$ coincides with the quaternionic operator norm $\|T\|$. -/
theorem norm_restrictScalars_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]
    (T : E →L[ℍᵐᵒᵖ] E) :
    @norm (E →L[ℝ] E) ContinuousLinearMap.hasOpNorm (T.restrictScalars ℝ) = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound (T.restrictScalars ℝ)
      (ContinuousLinearMap.ringOpNorm_nonneg T) fun x ↦ ?_
    exact ContinuousLinearMap.le_ringOpNorm T x
  · refine ContinuousLinearMap.ringOpNorm_le_bound T
      (ContinuousLinearMap.opNorm_nonneg (T.restrictScalars ℝ)) fun x ↦ ?_
    exact ContinuousLinearMap.le_opNorm (T.restrictScalars ℝ) x

end OperatorBanachAlgebra

/-! ### 2. Slice Commutant & Axially Symmetric Reduced Sets -/

section SliceAndAxialReduction

/-- Canonical imaginary unit direction $I_q \in \mathbb{S}$ of a quaternion $q \in \mathbb{H}$,
equal to $\|\mathrm{Im}(q)\|^{-1} \mathrm{Im}(q)$ when $\mathrm{Im}(q) \neq 0$ and defaulting to
$\mathbf{i} = \langle 0, 1, 0, 0 \rangle$ on the real axis. -/
noncomputable def imagUnit (q : ℍ) : ℍ :=
  by classical exact if q.im = 0 then ⟨0, 1, 0, 0⟩ else ‖q.im‖⁻¹ • q.im

/-- Definitional unfolding of `imagUnit`. -/
theorem imagUnit_def (q : ℍ) :
    imagUnit q = by classical exact
      if q.im = 0 then ⟨0, 1, 0, 0⟩ else ‖q.im‖⁻¹ • q.im :=
  rfl

/-- When $\mathrm{Im}(q) = 0$, `imagUnit q` evaluates to $\mathbf{i} =
\langle 0, 1, 0, 0 \rangle$. -/
@[simp, grind =]
theorem imagUnit_of_im_eq_zero {q : ℍ} (hq : q.im = 0) :
    imagUnit q = ⟨0, 1, 0, 0⟩ := by
  classical
  simp [imagUnit_def, hq]

/-- When $\mathrm{Im}(q) \neq 0$, `imagUnit q = ‖q.im‖⁻¹ • q.im`. -/
theorem imagUnit_of_im_ne_zero {q : ℍ} (hq : q.im ≠ 0) :
    imagUnit q = ‖q.im‖⁻¹ • q.im := by
  classical
  simp [imagUnit_def, hq]

/-- For every $q \in \mathbb{H}$, `imagUnit q` belongs to the imaginary unit $2$-sphere
$\mathbb{S}$. -/
theorem imagUnit_mem_imaginaryUnitSphere (q : ℍ) :
    imagUnit q ∈ Quaternion.imaginaryUnitSphere := by
  by_cases hq : q.im = 0
  · rw [imagUnit_of_im_eq_zero hq]
    exact Quaternion.imI_mem_imaginaryUnitSphere
  · rw [imagUnit_of_im_ne_zero hq, Quaternion.mem_imaginaryUnitSphere_iff]
    have hpos : 0 < ‖q.im‖ := norm_pos_iff.mpr hq
    refine ⟨by simp, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- The imaginary part of `Quaternion.stdUpperHalfRep q` equals $\|\mathrm{Im}(q)\|$. -/
@[simp, grind =]
theorem im_stdUpperHalfRep_eq_norm_im (q : ℍ) :
    (Quaternion.stdUpperHalfRep q).im = ‖q.im‖ := by
  rw [Quaternion.im_stdUpperHalfRep]
  have hsq : ‖q.im‖ ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg q.im)]

/-- Embedding `Quaternion.stdUpperHalfRep ω` into $\mathbb{H}$ gives
$\mathrm{Re}(\omega) + \|\mathrm{Im}(\omega)\| \mathbf{i}$. -/
theorem coe_stdUpperHalfRep (ω : ℍ) :
    (Quaternion.stdUpperHalfRep ω : ℍ) = (ω.re : ℍ) + ‖ω.im‖ • (⟨0, 1, 0, 0⟩ : ℍ) := by
  rw [← Quaternion.sliceEmbed_imI, Quaternion.sliceEmbed_def, Quaternion.re_stdUpperHalfRep,
    im_stdUpperHalfRep_eq_norm_im]

/-- Every quaternion $q \in \mathbb{H}$ is recovered from `Quaternion.stdUpperHalfRep q` along
`imagUnit q`. -/
@[simp, grind =]
theorem sliceEmbed_imagUnit_stdUpperHalfRep (q : ℍ) :
    Quaternion.sliceEmbed (imagUnit q) (Quaternion.stdUpperHalfRep q) = q := by
  rw [Quaternion.sliceEmbed_def, Quaternion.re_stdUpperHalfRep, im_stdUpperHalfRep_eq_norm_im]
  by_cases hq : q.im = 0
  · have hq0 : ‖q.im‖ = 0 := by simp [hq]
    rw [hq0, zero_smul, add_zero]
    simpa [hq] using Quaternion.re_add_im q
  · have hpos : 0 < ‖q.im‖ := norm_pos_iff.mpr hq
    rw [imagUnit_of_im_ne_zero hq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
      Quaternion.re_add_im]

/-- A quaternion lies in the image of $\mathbb{R} \hookrightarrow \mathbb{H}$ if and only if its
imaginary part vanishes. -/
theorem mem_range_coe_real_iff_im_eq_zero {q : ℍ} :
    q ∈ Set.range ((↑) : ℝ → ℍ) ↔ q.im = 0 := by
  refine ⟨?_, fun hq ↦ ⟨q.re, by simpa [hq] using Quaternion.re_add_im q⟩⟩
  rintro ⟨r, rfl⟩
  exact Quaternion.im_coe r

/-- The complex slice $\mathbb{C}_I = \{a + b I \mid a, b \in \mathbb{R}\} \subseteq \mathbb{H}$
spanned by $1$ and $I \in \mathbb{H}$. -/
def complexSlice (I : ℍ) : Set ℍ :=
  Set.range (Quaternion.sliceEmbed I)

/-- Definitional unfolding of `complexSlice`. -/
theorem complexSlice_def (I : ℍ) :
    complexSlice I = Set.range (Quaternion.sliceEmbed I) :=
  rfl

/-- Membership characterization for `complexSlice I`. -/
@[simp, grind =]
theorem mem_complexSlice_iff {I p : ℍ} :
    p ∈ complexSlice I ↔ ∃ z : ℂ, Quaternion.sliceEmbed I z = p :=
  Iff.rfl

/-- For every $q \in \mathbb{H}$, `Quaternion.sliceStarAlgHom (imagUnit_mem_imaginaryUnitSphere q)`
embeds $\mathbb{C}$ onto `complexSlice (imagUnit q)`. -/
@[simp, grind =]
theorem range_sliceStarAlgHom_imagUnit (q : ℍ) :
    Set.range (Quaternion.sliceStarAlgHom (imagUnit_mem_imaginaryUnitSphere q)) =
      complexSlice (imagUnit q) :=
  rfl

/-- For every $q \in \mathbb{H}$ and $z \in \mathbb{C}$, `Quaternion.sliceEmbed (imagUnit q)` is
norm-preserving. -/
@[simp, grind =]
theorem norm_sliceEmbed_imagUnit (q : ℍ) (z : ℂ) :
    ‖Quaternion.sliceEmbed (imagUnit q) z‖ = ‖z‖ :=
  Quaternion.norm_sliceEmbed (imagUnit_mem_imaginaryUnitSphere q) z

/-- For every $q \in \mathbb{H}$ and $z \in \mathbb{C}$, `Quaternion.sliceStarAlgHom` along
`imagUnit q` is norm-preserving. -/
@[grind =]
theorem norm_sliceStarAlgHom_imagUnit (q : ℍ) (z : ℂ) :
    ‖Quaternion.sliceStarAlgHom (imagUnit_mem_imaginaryUnitSphere q) z‖ = ‖z‖ :=
  Quaternion.norm_sliceEmbed (imagUnit_mem_imaginaryUnitSphere q) z

/-- For any non-real quaternion $q \in \mathbb{H}$ ($\mathrm{Im}(q) \neq 0$), the complex slice
`complexSlice (imagUnit q)` coincides with the multiplicative commutant $\{p \in \mathbb{H} \mid
p q = q p\}$. -/
theorem complexSlice_imagUnit_eq_commutant {q : ℍ} (hq : q.im ≠ 0) :
    complexSlice (imagUnit q) = {p : ℍ | p * q = q * p} := by
  set I : ℍ := imagUnit q
  have hI : I ∈ Quaternion.imaginaryUnitSphere := imagUnit_mem_imaginaryUnitSphere q
  ext p
  simp only [mem_complexSlice_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    conv_lhs => rw [← sliceEmbed_imagUnit_stdUpperHalfRep q]
    conv_rhs => rw [← sliceEmbed_imagUnit_stdUpperHalfRep q]
    rw [← Quaternion.sliceEmbed_mul hI, mul_comm z, Quaternion.sliceEmbed_mul hI]
  · intro hpq
    have hq_eq : q = (q.re : ℍ) + ‖q.im‖ • I := by
      simpa [Quaternion.sliceEmbed_def] using (sliceEmbed_imagUnit_stdUpperHalfRep q).symm
    have hpI_smul : ‖q.im‖ • (p * I) = ‖q.im‖ • (I * p) := by
      have h1 := hpq
      rw [hq_eq, mul_add, add_mul, ← Quaternion.coe_commutes q.re p, mul_smul_comm,
        smul_mul_assoc] at h1
      exact add_left_cancel h1
    have hpI : p * I = I * p :=
      smul_right_injective ℍ (norm_ne_zero_iff.mpr hq) hpI_smul
    obtain ⟨J, hJ, hIJ⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal I
    obtain ⟨⟨z, w⟩, hp_split⟩ := (Quaternion.sliceSplitCLE hI hJ hIJ).surjective p
    dsimp only [Quaternion.sliceSplitCLE_apply] at hp_split
    subst hp_split
    have hzI : Quaternion.sliceEmbed I z * I = I * Quaternion.sliceEmbed I z := by
      conv_lhs => rhs; rw [← Quaternion.sliceEmbed_I I]
      conv_rhs => lhs; rw [← Quaternion.sliceEmbed_I I]
      rw [← Quaternion.sliceEmbed_mul hI, mul_comm z, Quaternion.sliceEmbed_mul hI]
    have hwI : Quaternion.sliceEmbed I w * I = I * Quaternion.sliceEmbed I w := by
      conv_lhs => rhs; rw [← Quaternion.sliceEmbed_I I]
      conv_rhs => lhs; rw [← Quaternion.sliceEmbed_I I]
      rw [← Quaternion.sliceEmbed_mul hI, mul_comm w, Quaternion.sliceEmbed_mul hI]
    have hanti : J * I = -(I * J) := by
      rw [Quaternion.anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ, neg_neg]
    have hlhs : (Quaternion.sliceEmbed I z + Quaternion.sliceEmbed I w * J) * I =
        Quaternion.sliceEmbed I z * I - Quaternion.sliceEmbed I w * (I * J) := by
      rw [add_mul, mul_assoc, hanti, mul_neg, sub_eq_add_neg]
    have hrhs : I * (Quaternion.sliceEmbed I z + Quaternion.sliceEmbed I w * J) =
        Quaternion.sliceEmbed I z * I + Quaternion.sliceEmbed I w * (I * J) := by
      rw [mul_add, ← hzI, ← mul_assoc, ← hwI, mul_assoc]
    rw [hlhs, hrhs] at hpI
    set b : ℍ := Quaternion.sliceEmbed I w * (I * J)
    have hb2 : (2 : ℝ) • b = 0 := by
      rw [two_smul]
      exact add_left_cancel (a := Quaternion.sliceEmbed I z * I) <| by
        calc Quaternion.sliceEmbed I z * I + (b + b)
            = (Quaternion.sliceEmbed I z * I + b) + b := (add_assoc _ b b).symm
          _ = (Quaternion.sliceEmbed I z * I - b) + b := by rw [← hpI]
          _ = Quaternion.sliceEmbed I z * I + 0 := by rw [sub_add_cancel, add_zero]
    have hb0 : b = 0 := (smul_eq_zero.mp hb2).resolve_left two_ne_zero
    have hIJ_ne : I * J ≠ 0 := mul_ne_zero
      (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hI)
      (Quaternion.ne_zero_of_mem_imaginaryUnitSphere hJ)
    have hw0 : Quaternion.sliceEmbed I w = 0 := (mul_eq_zero.mp hb0).resolve_right hIJ_ne
    exact ⟨z, by simp [hw0]⟩

/-- Commutant characterization of `complexSlice (imagUnit q)` stated for
$q \notin \mathrm{range}(\mathbb{R} \hookrightarrow \mathbb{H})$. -/
theorem complexSlice_imagUnit_eq_commutant_of_notMem_range_coe {q : ℍ}
    (hq : q ∉ Set.range ((↑) : ℝ → ℍ)) :
    complexSlice (imagUnit q) = {p : ℍ | p * q = q * p} :=
  complexSlice_imagUnit_eq_commutant (mt mem_range_coe_real_iff_im_eq_zero.mpr hq)

/-- Axially symmetric reduced subset $\Omega_{\mathrm{red}} = \{\mathrm{Re}(\omega) + i
\|\mathrm{Im}(\omega)\| \mid \omega \in \Omega_q\} \subseteq \mathbb{C}$ of a subset
$\Omega_q \subseteq \mathbb{H}$. -/
noncomputable def axiallyReducedSet (Ω_q : Set ℍ) : Set ℂ :=
  Quaternion.stdUpperHalfRep '' Ω_q

/-- Definitional unfolding of `axiallyReducedSet`. -/
theorem axiallyReducedSet_def (Ω_q : Set ℍ) :
    axiallyReducedSet Ω_q = Quaternion.stdUpperHalfRep '' Ω_q :=
  rfl

/-- Membership characterization for `axiallyReducedSet Ω_q`. -/
@[simp, grind =]
theorem mem_axiallyReducedSet_iff {Ω_q : Set ℍ} {z : ℂ} :
    z ∈ axiallyReducedSet Ω_q ↔ ∃ q ∈ Ω_q, Quaternion.stdUpperHalfRep q = z :=
  Iff.rfl

/-- Axial completion $\{q \in \mathbb{H} \mid \mathrm{stdUpperHalfRep}(q) \in \Omega\} \subseteq
\mathbb{H}$ of a complex subset $\Omega \subseteq \mathbb{C}$. -/
def axialCompletion (Ω : Set ℂ) : Set ℍ :=
  {q : ℍ | Quaternion.stdUpperHalfRep q ∈ Ω}

/-- Definitional unfolding of `axialCompletion`. -/
theorem axialCompletion_def (Ω : Set ℂ) :
    axialCompletion Ω = {q : ℍ | Quaternion.stdUpperHalfRep q ∈ Ω} :=
  rfl

/-- Membership characterization for `axialCompletion Ω`. -/
@[simp, grind =]
theorem mem_axialCompletion_iff {Ω : Set ℂ} {q : ℍ} :
    q ∈ axialCompletion Ω ↔ Quaternion.stdUpperHalfRep q ∈ Ω :=
  Iff.rfl

/-- The upper-half-plane reduction map `Quaternion.stdUpperHalfRep : ℍ → ℂ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_stdUpperHalfRep : Continuous Quaternion.stdUpperHalfRep := by
  have him : Continuous (QuaternionAlgebra.im : ℍ → ℍ) := by
    have heq : (QuaternionAlgebra.im : ℍ → ℍ) = fun q : ℍ ↦ q - q.re • (1 : ℍ) := by
      ext q : 1
      have h := Quaternion.re_add_im q
      rw [← Algebra.algebraMap_eq_smul_one]
      exact eq_sub_of_add_eq' h
    rw [heq]
    exact continuous_id.sub (Quaternion.continuous_re.smul continuous_const)
  have hrep : Quaternion.stdUpperHalfRep =
      fun q : ℍ ↦ (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I := by
    ext q : 1
    exact Complex.ext (by simp) (by simp)
  rw [hrep]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
    ((Complex.continuous_ofReal.comp (continuous_norm.comp him)).mul continuous_const)

/-- Two quaternions have the same `stdUpperHalfRep` if and only if they belong to the same axial
$2$-sphere. -/
theorem stdUpperHalfRep_eq_iff_mem_sAxialSphere {p q : ℍ} :
    Quaternion.stdUpperHalfRep p = Quaternion.stdUpperHalfRep q ↔
      p ∈ Quaternion.sAxialSphere q := by
  rw [Complex.ext_iff, Quaternion.re_stdUpperHalfRep, Quaternion.re_stdUpperHalfRep,
    im_stdUpperHalfRep_eq_norm_im, im_stdUpperHalfRep_eq_norm_im,
    Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq]

/-- For $z \in \mathbb{C}$ with $\mathrm{Im}(z) \ge 0$, `stdUpperHalfRep (z : ℍ) = z`. -/
theorem stdUpperHalfRep_coeComplex {z : ℂ} (hz : 0 ≤ z.im) :
    Quaternion.stdUpperHalfRep (z : ℍ) = z :=
  (Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar hz (Quaternion.IsQuatSimilar.refl _)).symm

/-- For $I \in \mathbb{S}$ and $z \in \mathbb{C}$ with $\mathrm{Im}(z) \ge 0$,
`stdUpperHalfRep (sliceEmbed I z) = z`. -/
theorem stdUpperHalfRep_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {z : ℂ} (hz : 0 ≤ z.im) :
    Quaternion.stdUpperHalfRep (Quaternion.sliceEmbed I z) = z := by
  have hmem : Quaternion.sliceEmbed I z ∈ Quaternion.sAxialSphere (z : ℍ) := by
    rw [← Quaternion.sliceEmbed_imI]
    exact Quaternion.sliceEmbed_mem_sAxialSphere_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere
      hI z
  rw [stdUpperHalfRep_eq_iff_mem_sAxialSphere.mpr hmem, stdUpperHalfRep_coeComplex hz]

/-- Every axial completion `axialCompletion Ω` is axially symmetric in $\mathbb{H}$. -/
theorem isAxiallySymmetric_axialCompletion (Ω : Set ℂ) :
    Quaternion.IsAxiallySymmetric (axialCompletion Ω) := by
  intro p hp q hq
  rw [mem_axialCompletion_iff, stdUpperHalfRep_eq_iff_mem_sAxialSphere.mpr hq]
  exact hp

/-- If $\Omega \subseteq \{z \in \mathbb{C} \mid \mathrm{Im}(z) \ge 0\}$, reducing the axial
completion of $\Omega$ recovers $\Omega$. -/
theorem axiallyReducedSet_axialCompletion {Ω : Set ℂ} (hΩ : Ω ⊆ {z : ℂ | 0 ≤ z.im}) :
    axiallyReducedSet (axialCompletion Ω) = Ω := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hq
  · intro z hz
    exact ⟨(z : ℍ), by simpa [mem_axialCompletion_iff, stdUpperHalfRep_coeComplex (hΩ hz)] using hz,
      stdUpperHalfRep_coeComplex (hΩ hz)⟩

/-- For any axially symmetric set $\Omega_q \subseteq \mathbb{H}$, completing its reduced set
recovers $\Omega_q$. -/
theorem axialCompletion_axiallyReducedSet {Ω_q : Set ℍ}
    (hΩ : Quaternion.IsAxiallySymmetric Ω_q) :
    axialCompletion (axiallyReducedSet Ω_q) = Ω_q := by
  refine Subset.antisymm ?_ ?_
  · intro q hq
    obtain ⟨p, hp, hpq⟩ := hq
    exact hΩ hp (stdUpperHalfRep_eq_iff_mem_sAxialSphere.mp hpq.symm)
  · intro q hq
    exact ⟨q, hq, rfl⟩

/-- If $\Omega_q \subseteq \mathbb{H}$ is disjoint from $\mathbb{R}$, then its reduced set lies in
the strict upper half-plane $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem axiallyReducedSet_subset_upperHalfPlane {Ω_q : Set ℍ}
    (hdisj : Disjoint Ω_q (Set.range ((↑) : ℝ → ℍ))) :
    axiallyReducedSet Ω_q ⊆ {z : ℂ | 0 < z.im} := by
  rintro _ ⟨q, hq, rfl⟩
  have hnot : q ∉ Set.range ((↑) : ℝ → ℍ) := Disjoint.notMem_of_mem_left hdisj hq
  have him : q.im ≠ 0 := mt mem_range_coe_real_iff_im_eq_zero.mpr hnot
  simpa [im_stdUpperHalfRep_eq_norm_im] using norm_pos_iff.mpr him

/-- If $\Omega_q \subseteq \mathbb{H}$ is open and disjoint from $\mathbb{R}$, then
`axiallyReducedSet Ω_q` is open in $\mathbb{C}$. -/
theorem isOpen_axiallyReducedSet {Ω_q : Set ℍ} (hopen : IsOpen Ω_q)
    (hdisj : Disjoint Ω_q (Set.range ((↑) : ℝ → ℍ))) :
    IsOpen (axiallyReducedSet Ω_q) := by
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨q₀, hq₀, rfl⟩
  have hz₀_pos : 0 < (Quaternion.stdUpperHalfRep q₀).im :=
    axiallyReducedSet_subset_upperHalfPlane hdisj ⟨q₀, hq₀, rfl⟩
  set I : ℍ := imagUnit q₀
  have hI : I ∈ Quaternion.imaginaryUnitSphere := imagUnit_mem_imaginaryUnitSphere q₀
  set U : Set ℂ := {z : ℂ | 0 < z.im} ∩ Quaternion.sliceEmbed I ⁻¹' Ω_q
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (hopen.preimage (Quaternion.continuous_sliceEmbed I))
  have hz₀U : Quaternion.stdUpperHalfRep q₀ ∈ U :=
    ⟨hz₀_pos, by simpa [I, sliceEmbed_imagUnit_stdUpperHalfRep q₀] using hq₀⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hz₀U) fun z ⟨hz_pos, hzΩ⟩ ↦ ?_
  exact ⟨Quaternion.sliceEmbed I z, hzΩ, stdUpperHalfRep_sliceEmbed hI hz_pos.le⟩

/-- If $\Omega_q \subseteq \mathbb{H}$ is connected, then `axiallyReducedSet Ω_q` is connected in
$\mathbb{C}$. -/
theorem isConnected_axiallyReducedSet {Ω_q : Set ℍ} (hconn : IsConnected Ω_q) :
    IsConnected (axiallyReducedSet Ω_q) :=
  hconn.image Quaternion.stdUpperHalfRep continuous_stdUpperHalfRep.continuousOn

/-- If $\Omega \subseteq \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, then `axialCompletion Ω`
is disjoint from $\mathbb{R} \subseteq \mathbb{H}$. -/
theorem disjoint_axialCompletion_coe_real {Ω : Set ℂ} (hΩ : Ω ⊆ {z : ℂ | 0 < z.im}) :
    Disjoint (axialCompletion Ω) (Set.range ((↑) : ℝ → ℍ)) := by
  refine Set.disjoint_left.mpr fun q hq ⟨r, hr⟩ ↦ ?_
  subst hr
  have hpos : 0 < (Quaternion.stdUpperHalfRep (r : ℍ)).im := hΩ hq
  simp [im_stdUpperHalfRep_eq_norm_im] at hpos

/-- If $\Omega \subseteq \mathbb{C}$ is open, then `axialCompletion Ω` is open in $\mathbb{H}$. -/
theorem isOpen_axialCompletion {Ω : Set ℂ} (hopen : IsOpen Ω) :
    IsOpen (axialCompletion Ω) :=
  hopen.preimage continuous_stdUpperHalfRep

private theorem sphereChord_ne_zero {a b : ℍ}
    (ha : a ∈ Quaternion.imaginaryUnitSphere) (hb : b ∈ Quaternion.imaginaryUnitSphere)
    (hab : a + b ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • a + t • b ≠ 0 := by
  intro h0
  have heq : (1 - t) • a = (-t) • b := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hnorm : |1 - t| = |-t| := by
    have := congrArg norm heq
    simpa [norm_smul, Real.norm_eq_abs, ha.2, hb.2] using this
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_neg, abs_of_nonneg ht.1] at hnorm
  have ht2 : t = 1 / 2 := by linarith
  subst ht2
  have hsum : (1 / 2 : ℝ) • (a + b) = 0 := by
    calc (1 / 2 : ℝ) • (a + b) = (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
          rw [smul_add]; norm_num
      _ = 0 := h0
  exact hab ((smul_eq_zero.mp hsum).resolve_left (by norm_num))

private noncomputable def sphereArc (a b : ℍ) : Set ℍ :=
  (fun t : ℝ ↦ ‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)) '' Set.Icc (0 : ℝ) 1

private theorem sphereArc_props {a b : ℍ}
    (ha : a ∈ Quaternion.imaginaryUnitSphere) (hb : b ∈ Quaternion.imaginaryUnitSphere)
    (hab : a + b ≠ 0) :
    a ∈ sphereArc a b ∧ b ∈ sphereArc a b ∧
      sphereArc a b ⊆ Quaternion.imaginaryUnitSphere ∧ IsPreconnected (sphereArc a b) := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ha.2]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hb.2]⟩, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hne := sphereChord_ne_zero ha hb hab ht
    have hpos : 0 < ‖(1 - t) • a + t • b‖ := norm_pos_iff.mpr hne
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · refine isPreconnected_Icc.image _ ?_
    have hchord : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hinv : ContinuousOn (fun t : ℝ ↦ ‖(1 - t) • a + t • b‖⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ (continuous_norm.comp hchord).continuousOn fun t ht ↦
        norm_ne_zero_iff.mpr (sphereChord_ne_zero ha hb hab ht)
    exact hinv.smul hchord.continuousOn

/-- The imaginary unit $2$-sphere $\mathbb{S} \subseteq \mathbb{H}$ is connected. -/
theorem isConnected_imaginaryUnitSphere :
    IsConnected Quaternion.imaginaryUnitSphere := by
  refine ⟨Quaternion.nonempty_imaginaryUnitSphere, ?_⟩
  set i₀ : ℍ := ⟨0, 1, 0, 0⟩
  set j₀ : ℍ := ⟨0, 0, 1, 0⟩
  have hi₀ : i₀ ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  have hj₀ : j₀ ∈ Quaternion.imaginaryUnitSphere := Quaternion.imJ_mem_imaginaryUnitSphere
  have hlink : ∀ y ∈ Quaternion.imaginaryUnitSphere,
      ∃ C ⊆ Quaternion.imaginaryUnitSphere, IsPreconnected C ∧ i₀ ∈ C ∧ y ∈ C := by
    intro y hy
    by_cases hiy : i₀ + y ≠ 0
    · obtain ⟨h1, h2, h3, h4⟩ := sphereArc_props hi₀ hy hiy
      exact ⟨sphereArc i₀ y, h3, h4, h1, h2⟩
    · push Not at hiy
      have hy_eq : y = -i₀ := eq_neg_of_add_eq_zero_right hiy
      subst hy_eq
      have hij : i₀ + j₀ ≠ 0 := fun h ↦ by
        have hm := congrArg QuaternionAlgebra.imI h
        simp [i₀, j₀] at hm
      have hji : j₀ + (-i₀) ≠ 0 := fun h ↦ by
        have hm := congrArg QuaternionAlgebra.imJ h
        simp [i₀, j₀] at hm
      obtain ⟨ha1, hb1, hs1, hp1⟩ := sphereArc_props hi₀ hj₀ hij
      obtain ⟨ha2, hb2, hs2, hp2⟩ := sphereArc_props hj₀
        (Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hi₀) hji
      refine ⟨sphereArc i₀ j₀ ∪ sphereArc j₀ (-i₀), Set.union_subset hs1 hs2,
        hp1.union j₀ hb1 ha2 hp2, Or.inl ha1, Or.inr hb2⟩
  intro u v hu hv hcov ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  rcases hcov hi₀ with hi₀u | hi₀v
  · obtain ⟨C, hCS, hpC, hi₀C, hbC⟩ := hlink b hbS
    obtain ⟨w, hwC, hwuv⟩ :=
      hpC u v hu hv (hCS.trans hcov) ⟨i₀, hi₀C, hi₀u⟩ ⟨b, hbC, hbv⟩
    exact ⟨w, hCS hwC, hwuv⟩
  · obtain ⟨C, hCS, hpC, hi₀C, haC⟩ := hlink a haS
    obtain ⟨w, hwC, hwuv⟩ :=
      hpC u v hu hv (hCS.trans hcov) ⟨a, haC, hau⟩ ⟨i₀, hi₀C, hi₀v⟩
    exact ⟨w, hCS hwC, hwuv⟩

/-- If $\Omega \subseteq \{z \in \mathbb{C} \mid \mathrm{Im}(z) \ge 0\}$ is connected, then
`axialCompletion Ω` is connected in $\mathbb{H}$. -/
theorem isConnected_axialCompletion_of_im_nonneg {Ω : Set ℂ}
    (hΩ : Ω ⊆ {z : ℂ | 0 ≤ z.im}) (hconn : IsConnected Ω) :
    IsConnected (axialCompletion Ω) := by
  let Φ : ℂ × ℍ → ℍ := fun p ↦ Quaternion.sliceEmbed p.2 p.1
  have hΦ_cont : Continuous Φ := by
    have heq : Φ = fun p : ℂ × ℍ ↦ (p.1.re : ℍ) + p.1.im • p.2 := rfl
    rw [heq]
    exact ((Quaternion.continuous_coe.comp (Complex.continuous_re.comp continuous_fst))).add
      ((Complex.continuous_im.comp continuous_fst).smul continuous_snd)
  have himg : Φ '' (Ω ×ˢ Quaternion.imaginaryUnitSphere) = axialCompletion Ω := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, I⟩, ⟨hz, hI⟩, rfl⟩
      rw [mem_axialCompletion_iff]
      simpa [Φ, stdUpperHalfRep_sliceEmbed hI (hΩ hz)] using hz
    · intro q hq
      exact ⟨(Quaternion.stdUpperHalfRep q, imagUnit q),
        ⟨hq, imagUnit_mem_imaginaryUnitSphere q⟩, sliceEmbed_imagUnit_stdUpperHalfRep q⟩
  rw [← himg]
  exact (hconn.prod isConnected_imaginaryUnitSphere).image Φ hΦ_cont.continuousOn

/-- If $\Omega \subseteq \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, then
`axialCompletion Ω` is connected in $\mathbb{H}$. -/
theorem isConnected_axialCompletion {Ω : Set ℂ}
    (hΩ : Ω ⊆ {z : ℂ | 0 < z.im}) (hconn : IsConnected Ω) :
    IsConnected (axialCompletion Ω) :=
  isConnected_axialCompletion_of_im_nonneg (fun _ hz ↦ Set.mem_ofPred_eq.mpr
    (le_of_lt (Set.mem_ofPred_eq.mp (hΩ hz)))) hconn

end SliceAndAxialReduction

end Papers.arxiv_2510_19523
