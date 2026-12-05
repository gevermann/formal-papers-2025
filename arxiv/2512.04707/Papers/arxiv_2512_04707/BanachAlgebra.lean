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

public import Papers.arxiv_2512_04707.Adjoint

/-!
# The Involutive Banach Algebra of Octonionic Para-Linear Operators

This module formalizes Section 5 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».isClosed_setOf_isRightParaLinear`,
  `Papers.«arxiv-2512.04707».isRightParaLinear_of_tendsto`,
  `Papers.«arxiv-2512.04707».instCompleteSpaceContinuousRightParaLinearMap`: operator-norm
  closedness of right para-linearity and Banach completeness of
  `ContinuousRightParaLinearMap H₁ H₂`.
- `Papers.«arxiv-2512.04707».instOctBimoduleContinuousRightParaLinearMap`,
  `Papers.«arxiv-2512.04707».mem_reSubmodule_continuousRightParaLinearMap_iff`,
  `Papers.«arxiv-2512.04707».norm_octSMulLeft_op`,
  `Papers.«arxiv-2512.04707».norm_octSMulRight_op`,
  `Papers.«arxiv-2512.04707».NormedOctBimodule`: Banach `𝕆`-bimodule structure, characterization of
  `\mathrm{Re}\,\mathscr{B}_{\mathcal{RO}}(H_1, H_2) = \mathscr{B}_{\mathbb{O}}(H_1, H_2)`, and
  exact norm multiplicativity `‖r ▹ T‖ = ‖r‖ * ‖T‖ = ‖T ◃ r‖`.
- `Papers.«arxiv-2512.04707».OctAlgebra`, `Papers.«arxiv-2512.04707».octAlgEmbed`,
  `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap.regComp`,
  `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap.norm_regComp_le`,
  `Papers.«arxiv-2512.04707».instOctAlgebraContinuousRightParaLinearMap`,
  `Papers.«arxiv-2512.04707».RescaledParaAlg`: `𝕆`-algebra class, canonical `𝕆`-embedding
  `p ↦ p ▹ e`, bounded regular composition `S ⊚ T` with `‖S ⊚ T‖ ≤ 8 * ‖S‖ * ‖T‖`, `𝕆`-algebra
  structure on `\mathscr{B}_{\mathcal{RO}}(H)`, and submultiplicative Banach `𝕆`-algebra norm
  `‖T‖' := 8 * ‖T‖`.
- `Papers.«arxiv-2512.04707».OctInvolutiveAlgebra`,
  `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap.adjoint_octSMulLeft`,
  `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap.adjoint_octSMulRight`,
  `Papers.«arxiv-2512.04707».ContinuousRightParaLinearMap.adjoint_regComp`,
  `Papers.«arxiv-2512.04707».instOctInvolutiveAlgebraContinuousRightParaLinearMap`: involutive
  `𝕆`-algebra class and the adjoint identities `(r ▹ T)^* = T^* ◃ \overline{r}`,
  `(T ◃ r)^* = \overline{r} ▹ T^*`, and `(T ⊚ S)^* = S^* ⊚ T^*`.
- `Papers.«arxiv-2512.04707».real_inner_compAssoc_adjoint_duality`,
  `Papers.«arxiv-2512.04707».real_inner_secondRightAssoc_adjoint_of_duality`,
  `Papers.«arxiv-2512.04707».real_inner_rightAssoc_skew_of_duality`: general associator-adjoint
  duality `⟪[S, T, x]_⊚, y⟫_ℝ = ⟪x, [T^*, S^*, y]_⊚⟫_ℝ` and its specializations to `S = L_p` and
  `T = L_q`.

## Source correspondence

- Subsection 5.1 (`251103Oselfadjoint.tex:804-917`):
  - Equations (5.1)–(5.2) (`:808-815`, `\label{eq:f p}`, `\label{eq:p f}`, `\label{eq:re LO=O}`):
    `ContinuousRightParaLinearMap.octSMulRight_apply`,
    `ContinuousRightParaLinearMap.octSMulLeft_apply`,
    `mem_reSubmodule_continuousRightParaLinearMap_iff`.
  - Equations (5.3)–(5.5) and Lemma 5.1 (`:820-863`, `\label{eq:T p}`, `\label{eq:p T}`): algebraic
    counterparts in `ParaLinear.lean`; bounded forms `octSMulLeft_apply_inv`,
    `octSMulRight_apply_inv`.
  - Theorem 5.2 (`:865-895`, `\label{thm:B(H)complete}`): `isClosed_setOf_isRightParaLinear`,
    `isRightParaLinear_of_tendsto`, `instCompleteSpaceContinuousRightParaLinearMap`.
  - Theorem 5.3 (`:899-916`, `\label{thm:B-O-Module}`):
    `instOctBimoduleContinuousRightParaLinearMap`, `norm_octSMulLeft_op`, `norm_octSMulRight_op`,
    `NormedOctBimodule`, `instNormedOctBimoduleContinuousRightParaLinearMap`.
- Subsection 5.2 (`251103Oselfadjoint.tex:921-1020`):
  - Definition 5.4 (`:923-932`, `\label{def:O alg}`): `OctAlgebra`.
  - Remark 5.5 (`:935-943`, `\label{rem:Oalg almost linear}`): `octAlgEmbed`, `octAlgEmbed_one`,
    `octAlgEmbed_mul`, `octAlgEmbed_injective`.
  - Equations (5.8)–(5.9) (`:947-954`, `\label{eq:re [fgh]=0}`):
    `ContinuousRightParaLinearMap.tripleRegAssoc`,
    `ContinuousRightParaLinearMap.reProj_tripleRegAssoc_eq_zero`.
  - Theorem 5.6 (`:961-990`, `\label{thm:OBanach}`):
    `instOctAlgebraContinuousRightParaLinearMap`.
  - Theorem 5.7 (`:995-1019`, `\label{thm:norm_estimate}`):
    `ContinuousRightParaLinearMap.norm_regComp_le`, `RescaledParaAlg`,
    `RescaledParaAlg.norm_octMul_le`.
- Subsection 5.3 (`251103Oselfadjoint.tex:1022-1132`):
  - Definition 5.8 (`:1024-1033`, `\label{def:involutive_algebra}`): `OctInvolutiveAlgebra`.
  - Theorem 5.9 (`:1038-1088`, `\label{thm:involutive_algebra}`):
    `ContinuousRightParaLinearMap.adjoint_octSMulLeft`,
    `ContinuousRightParaLinearMap.adjoint_octSMulRight`,
    `ContinuousRightParaLinearMap.adjoint_regComp`,
    `instOctInvolutiveAlgebraContinuousRightParaLinearMap`,
    `instOctInvolutiveAlgebraRescaledParaAlg`.
  - Corollary 5.10 (`:1095-1109`, `\label{cor:associator_adjoint_duality}`):
    `real_inner_compAssoc_adjoint_duality`.
  - Remark 5.11 (`:1112-1132`): `real_inner_secondRightAssoc_adjoint_of_duality`,
    `real_inner_rightAssoc_skew_of_duality`.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

private theorem norm_oct_inv (r : DivisionOctonionReal) : ‖r⁻¹‖ = ‖r‖⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp [CayleyDickson.inv_def]
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    rw [CayleyDickson.inv_def, ← CayleyDickson.norm_sq_eq_normSq, norm_smul, norm_inv, norm_pow,
      Real.norm_of_nonneg (norm_nonneg r), norm_star]
    field_simp [hpos.ne']

/-! ### Banach `𝕆`-Bimodule Structure on `ContinuousRightParaLinearMap` -/

section Completeness

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [RightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
  [PreHilbertRightOctModule H₂]

private theorem continuous_reProj_secondRightAssoc (p : DivisionOctonionReal) (x : H₁) :
    Continuous fun S : H₁ →L[ℝ] H₂ ↦ reProj (secondRightAssoc p S.toLinearMap x) := by
  have hfun : (fun S : H₁ →L[ℝ] H₂ ↦ reProj (secondRightAssoc p S.toLinearMap x)) =
      fun S : H₁ →L[ℝ] H₂ ↦ reProj (S x ◃ p - S (x ◃ p)) := rfl
  rw [hfun]
  exact continuous_reProj.comp
    (((continuous_octSMulRight p).comp (ContinuousLinearMap.apply ℝ H₂ x).continuous).sub
      (ContinuousLinearMap.apply ℝ H₂ (x ◃ p)).continuous)

/-- The set `{T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap}` of bounded right para-linear
operators is closed in the operator-norm topology on `H₁ →L[ℝ] H₂`. -/
theorem isClosed_setOf_isRightParaLinear :
    IsClosed {T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap} := by
  have hset : {T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap} =
      ⋂ (p : DivisionOctonionReal) (x : H₁),
        {T : H₁ →L[ℝ] H₂ | reProj (secondRightAssoc p T.toLinearMap x) = 0} := by
    ext T; simp [isRightParaLinear_iff]
  rw [hset]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun x ↦
    isClosed_eq (continuous_reProj_secondRightAssoc p x) continuous_const

/-- Any operator-norm limit of bounded right para-linear operators along a nontrivial filter is
again right para-linear. -/
theorem isRightParaLinear_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {T_n : ι → H₁ →L[ℝ] H₂} {T : H₁ →L[ℝ] H₂}
    (hpara : ∀ n, IsRightParaLinear (T_n n).toLinearMap)
    (htend : Filter.Tendsto T_n l (nhds T)) :
    IsRightParaLinear T.toLinearMap :=
  isClosed_setOf_isRightParaLinear.mem_of_tendsto htend (Filter.Eventually.of_forall hpara)

/-- Isometric equivalence between `ContinuousRightParaLinearMap H₁ H₂` and the closed subtype
`({T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap} : Set (H₁ →L[ℝ] H₂))`. -/
noncomputable def ContinuousRightParaLinearMap.isometryEquivSubtype :
    ContinuousRightParaLinearMap H₁ H₂ ≃ᵢ
      ({T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap} : Set (H₁ →L[ℝ] H₂)) where
  toFun T := ⟨T.toContinuousLinearMap, T.paraLinear⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv T := by cases T; rfl
  right_inv S := by cases S; rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- When the codomain `H₂` is complete, `ContinuousRightParaLinearMap H₁ H₂` is a complete Banach
space under the operator norm. -/
instance instCompleteSpaceContinuousRightParaLinearMap [CompleteSpace H₂] :
    CompleteSpace (ContinuousRightParaLinearMap H₁ H₂) := by
  have : CompleteSpace ({T : H₁ →L[ℝ] H₂ | IsRightParaLinear T.toLinearMap} :
      Set (H₁ →L[ℝ] H₂)) :=
    (isClosed_setOf_isRightParaLinear (H₁ := H₁) (H₂ := H₂)).completeSpace_coe
  exact (ContinuousRightParaLinearMap.isometryEquivSubtype (H₁ := H₁) (H₂ := H₂)).completeSpace

end Completeness

section NormedBimoduleExt

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [OctBimodule H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [OctBimodule H₂]

namespace ContinuousRightParaLinearMap

/-- Bundled bounded right para-linear operator constructed from an algebraic `RightParaLinearMap`
together with an operator-norm bound `‖f x‖ ≤ C * ‖x‖`. -/
noncomputable def ofRightParaLinearMap (f : RightParaLinearMap H₁ H₂) (C : ℝ)
    (hC : ∀ x : H₁, ‖f x‖ ≤ C * ‖x‖) : ContinuousRightParaLinearMap H₁ H₂ where
  toContinuousLinearMap := f.toLinearMap.mkContinuous C fun x ↦ by
    rw [RightParaLinearMap.coe_toLinearMap_apply]; exact hC x
  paraLinear' := by simpa using f.paraLinear

@[simp]
theorem coe_ofRightParaLinearMap_apply (f : RightParaLinearMap H₁ H₂) (C : ℝ)
    (hC : ∀ x : H₁, ‖f x‖ ≤ C * ‖x‖) (x : H₁) :
    ofRightParaLinearMap f C hC x = f x := by
  rw [← coe_toContinuousLinearMap_apply]
  exact (LinearMap.mkContinuous_apply f.toLinearMap C
    (fun y ↦ by rw [RightParaLinearMap.coe_toLinearMap_apply]; exact hC y) x).trans
    (RightParaLinearMap.coe_toLinearMap_apply f x)

@[simp]
theorem toRightParaLinearMap_ofRightParaLinearMap (f : RightParaLinearMap H₁ H₂) (C : ℝ)
    (hC : ∀ x : H₁, ‖f x‖ ≤ C * ‖x‖) :
    (ofRightParaLinearMap f C hC).toRightParaLinearMap = f := by
  ext x; simp

theorem norm_ofRightParaLinearMap_le (f : RightParaLinearMap H₁ H₂) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : H₁, ‖f x‖ ≤ C * ‖x‖) :
    ‖ofRightParaLinearMap f C hC‖ ≤ C :=
  (ofRightParaLinearMap f C hC).opNorm_le_bound hC0 fun x ↦ by
    rw [coe_ofRightParaLinearMap_apply]; exact hC x

/-- Two bounded right para-linear operators agreeing on `reSubmodule H₁` are equal. -/
theorem ext_reSubmodule {S T : ContinuousRightParaLinearMap H₁ H₂}
    (h : ∀ u ∈ reSubmodule H₁, S u = T u) : S = T :=
  toRightParaLinearMap_injective (RightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    simpa using h u hu)

/-- Two bounded right para-linear operators whose pointwise `reProj` values agree are equal. -/
theorem ext_reProj {S T : ContinuousRightParaLinearMap H₁ H₂}
    (h : ∀ x : H₁, reProj (S x) = reProj (T x)) : S = T :=
  toRightParaLinearMap_injective (RightParaLinearMap.ext_reProj fun x ↦ by simpa using h x)

end ContinuousRightParaLinearMap

end NormedBimoduleExt

/-- A normed `𝕆`-bimodule in which both left and right octonionic scalar multiplications are norm
multiplicative: `‖r ▹ x‖ = ‖r‖ * ‖x‖` and `‖x ◃ r‖ = ‖r‖ * ‖x‖`. -/
class NormedOctBimodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [OctBimodule E] : Prop where
  /-- Left octonionic scalar multiplication is norm multiplicative. -/
  norm_octSMulLeft_eq : ∀ (r : DivisionOctonionReal) (x : E), ‖r ▹ x‖ = ‖r‖ * ‖x‖
  /-- Right octonionic scalar multiplication is norm multiplicative. -/
  norm_octSMulRight_eq : ∀ (r : DivisionOctonionReal) (x : E), ‖x ◃ r‖ = ‖r‖ * ‖x‖

/-- Combined norm-multiplicativity statement on any `NormedOctBimodule`. -/
theorem NormedOctBimodule.norm_octSMul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [OctBimodule E] [NormedOctBimodule E] (r : DivisionOctonionReal) (x : E) :
    ‖r ▹ x‖ = ‖r‖ * ‖x‖ ∧ ‖x ◃ r‖ = ‖r‖ * ‖x‖ :=
  ⟨NormedOctBimodule.norm_octSMulLeft_eq r x, NormedOctBimodule.norm_octSMulRight_eq r x⟩

/-- Every pre-Hilbert `𝕆`-bimodule is a `NormedOctBimodule`. -/
instance instNormedOctBimoduleOfPreHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [OctBimodule H] [PreHilbertRightOctModule H] :
    NormedOctBimodule H where
  norm_octSMulLeft_eq r x := norm_octSMulLeft r x
  norm_octSMulRight_eq r x := by rw [norm_octSMulRight, mul_comm]

section OperatorOctBimodule
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁] [PreHilbertRightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂] [PreHilbertRightOctModule H₂]

/-- Pointwise operator-norm bound `‖(r ▹ T.toRightParaLinearMap) x‖ ≤ ‖r‖ * ‖T‖ * ‖x‖` derived from
the generalized Moufang inversion formula for para-linear maps. -/
theorem norm_octSMulLeft_toRightParaLinearMap_apply_le (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    ‖(r ▹ T.toRightParaLinearMap) x‖ ≤ ‖r‖ * ‖T‖ * ‖x‖ := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    rw [T.toRightParaLinearMap.octSMulLeft_apply_inv hr x, norm_octSMulRight, norm_octSMulLeft,
      ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply]
    calc ‖r‖ * ‖T (x ◃ r⁻¹)‖ * ‖r‖
        ≤ ‖r‖ * (‖T‖ * ‖x ◃ r⁻¹‖) * ‖r‖ := by gcongr; exact T.le_opNorm (x ◃ r⁻¹)
      _ = ‖r‖ * (‖T‖ * (‖x‖ * ‖r‖⁻¹)) * ‖r‖ := by rw [norm_octSMulRight, norm_oct_inv]
      _ = ‖r‖ * ‖T‖ * ‖x‖ * (‖r‖⁻¹ * ‖r‖) := by ring
      _ = ‖r‖ * ‖T‖ * ‖x‖ := by rw [inv_mul_cancel₀ hr_ne, mul_one]

/-- Pointwise operator-norm bound `‖(T.toRightParaLinearMap ◃ r) x‖ ≤ ‖r‖ * ‖T‖ * ‖x‖` derived from
the generalized Moufang inversion formula for para-linear maps. -/
theorem norm_octSMulRight_toRightParaLinearMap_apply_le
    (T : ContinuousRightParaLinearMap H₁ H₂) (r : DivisionOctonionReal) (x : H₁) :
    ‖(T.toRightParaLinearMap ◃ r) x‖ ≤ ‖r‖ * ‖T‖ * ‖x‖ := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    rw [T.toRightParaLinearMap.octSMulRight_apply_inv hr x, norm_octSMulRight, norm_oct_inv,
      ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply]
    calc ‖T ((r ▹ x) ◃ r)‖ * ‖r‖⁻¹
        ≤ (‖T‖ * ‖(r ▹ x) ◃ r‖) * ‖r‖⁻¹ := by gcongr; exact T.le_opNorm ((r ▹ x) ◃ r)
      _ = (‖T‖ * (‖r‖ * ‖x‖ * ‖r‖)) * ‖r‖⁻¹ := by rw [norm_octSMulRight, norm_octSMulLeft]
      _ = ‖r‖ * ‖T‖ * ‖x‖ * (‖r‖ * ‖r‖⁻¹) := by ring
      _ = ‖r‖ * ‖T‖ * ‖x‖ := by rw [mul_inv_cancel₀ hr_ne, mul_one]

/-- Bilinear left `𝕆`-action on `ContinuousRightParaLinearMap H₁ H₂`. -/
noncomputable def ContinuousRightParaLinearMap.octSMulLeftMap :
    DivisionOctonionReal →ₗ[ℝ] ContinuousRightParaLinearMap H₁ H₂ →ₗ[ℝ]
      ContinuousRightParaLinearMap H₁ H₂ where
  toFun r :=
    { toFun T := ContinuousRightParaLinearMap.ofRightParaLinearMap
          (r ▹ T.toRightParaLinearMap) (‖r‖ * ‖T‖)
          (norm_octSMulLeft_toRightParaLinearMap_apply_le r T)
      map_add' _ _ := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp
      map_smul' _ _ := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦
    ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦
    ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp

/-- Bilinear right `𝕆`-action on `ContinuousRightParaLinearMap H₁ H₂`. -/
noncomputable def ContinuousRightParaLinearMap.octSMulRightMap :
    ContinuousRightParaLinearMap H₁ H₂ →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ]
      ContinuousRightParaLinearMap H₁ H₂ where
  toFun T :=
    { toFun r := ContinuousRightParaLinearMap.ofRightParaLinearMap
          (T.toRightParaLinearMap ◃ r) (‖r‖ * ‖T‖)
          (norm_octSMulRight_toRightParaLinearMap_apply_le T r)
      map_add' _ _ := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp
      map_smul' _ _ := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦
    ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦
    ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by simp

private theorem toRightParaLinearMap_octSMulLeftMap (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    (ContinuousRightParaLinearMap.octSMulLeftMap r T).toRightParaLinearMap =
      r ▹ T.toRightParaLinearMap := by simp [ContinuousRightParaLinearMap.octSMulLeftMap]

private theorem toRightParaLinearMap_octSMulRightMap (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) :
    (ContinuousRightParaLinearMap.octSMulRightMap T r).toRightParaLinearMap =
      T.toRightParaLinearMap ◃ r := by simp [ContinuousRightParaLinearMap.octSMulRightMap]

/-- Canonical `𝕆`-bimodule structure on `ContinuousRightParaLinearMap H₁ H₂` via
`(r ▹ T)(x) = r ▹ T(x) + B_r(T, x)` and `(T ◃ r)(x) = T(r ▹ x) - B_r(T, x)`. -/
noncomputable instance instOctBimoduleContinuousRightParaLinearMap :
    OctBimodule (ContinuousRightParaLinearMap H₁ H₂) where
  octSMulRight := ContinuousRightParaLinearMap.octSMulRightMap
  octSMulRight_one T := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    rw [toRightParaLinearMap_octSMulRightMap, octSMulRight_one]
  rightAssoc_swap T p q := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    simp only [ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
      ContinuousRightParaLinearMap.toRightParaLinearMap_neg, toRightParaLinearMap_octSMulRightMap]
    exact rightAssoc_swap T.toRightParaLinearMap p q
  octSMulLeft := ContinuousRightParaLinearMap.octSMulLeftMap
  octSMulLeft_one T := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    rw [toRightParaLinearMap_octSMulLeftMap, octSMulLeft_one]
  leftAssoc_swap p q T := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    simp only [ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
      ContinuousRightParaLinearMap.toRightParaLinearMap_neg, toRightParaLinearMap_octSMulLeftMap]
    exact leftAssoc_swap p q T.toRightParaLinearMap
  leftAssoc_eq_midAssoc p q T := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    change (ContinuousRightParaLinearMap.octSMulLeftMap (p * q) T -
        ContinuousRightParaLinearMap.octSMulLeftMap p
          (ContinuousRightParaLinearMap.octSMulLeftMap q T)).toRightParaLinearMap =
      (ContinuousRightParaLinearMap.octSMulRightMap
          (ContinuousRightParaLinearMap.octSMulLeftMap q T) p -
        ContinuousRightParaLinearMap.octSMulLeftMap q
          (ContinuousRightParaLinearMap.octSMulRightMap T p)).toRightParaLinearMap
    simp only [ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
      toRightParaLinearMap_octSMulLeftMap, toRightParaLinearMap_octSMulRightMap]
    exact OctBimodule.leftAssoc_eq_midAssoc p q T.toRightParaLinearMap
  midAssoc_eq_rightAssoc q T p := ContinuousRightParaLinearMap.toRightParaLinearMap_injective <| by
    change (ContinuousRightParaLinearMap.octSMulRightMap
          (ContinuousRightParaLinearMap.octSMulLeftMap q T) p -
        ContinuousRightParaLinearMap.octSMulLeftMap q
          (ContinuousRightParaLinearMap.octSMulRightMap T p)).toRightParaLinearMap =
      (ContinuousRightParaLinearMap.octSMulRightMap
          (ContinuousRightParaLinearMap.octSMulRightMap T p) q -
        ContinuousRightParaLinearMap.octSMulRightMap T (p * q)).toRightParaLinearMap
    simp only [ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
      toRightParaLinearMap_octSMulLeftMap, toRightParaLinearMap_octSMulRightMap]
    exact OctBimodule.midAssoc_eq_rightAssoc q T.toRightParaLinearMap p

namespace ContinuousRightParaLinearMap

@[simp] theorem toRightParaLinearMap_octSMulLeft (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    (r ▹ T).toRightParaLinearMap = r ▹ T.toRightParaLinearMap :=
  toRightParaLinearMap_octSMulLeftMap r T

@[simp] theorem toRightParaLinearMap_octSMulRight (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) :
    (T ◃ r).toRightParaLinearMap = T.toRightParaLinearMap ◃ r :=
  toRightParaLinearMap_octSMulRightMap T r

/-- Pointwise formula `(r ▹ T)(x) = r ▹ T(x) + B_r(T, x)` for left octonionic scalar multiplication
on `ContinuousRightParaLinearMap H₁ H₂`. -/
theorem octSMulLeft_apply (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    (r ▹ T) x = r ▹ T x + secondRightAssoc r T.toContinuousLinearMap.toLinearMap x := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulLeft,
    RightParaLinearMap.octSMulLeft_apply, coe_toRightParaLinearMap_apply,
    toLinearMap_toRightParaLinearMap]

/-- Pointwise formula `(T ◃ r)(x) = T(r ▹ x) - B_r(T, x)` for right octonionic scalar
multiplication on `ContinuousRightParaLinearMap H₁ H₂`. -/
theorem octSMulRight_apply (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) (x : H₁) :
    (T ◃ r) x = T (r ▹ x) - secondRightAssoc r T.toContinuousLinearMap.toLinearMap x := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulRight,
    RightParaLinearMap.octSMulRight_apply, coe_toRightParaLinearMap_apply,
    toLinearMap_toRightParaLinearMap]

@[simp] theorem octSMulLeft_apply_of_mem_reSubmodule (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) {u : H₁} (hu : u ∈ reSubmodule H₁) :
    (r ▹ T) u = r ▹ T u := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulLeft,
    RightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule r T.toRightParaLinearMap hu,
    coe_toRightParaLinearMap_apply]

@[simp] theorem octSMulRight_apply_of_mem_reSubmodule (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) {u : H₁} (hu : u ∈ reSubmodule H₁) :
    (T ◃ r) u = T u ◃ r := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulRight,
    RightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule T.toRightParaLinearMap r hu,
    coe_toRightParaLinearMap_apply]

/-- Generalized Moufang inversion formula `(r ▹ T)(x) = (r ▹ T(x ◃ r⁻¹)) ◃ r` for `r ≠ 0`. -/
theorem octSMulLeft_apply_inv (T : ContinuousRightParaLinearMap H₁ H₂)
    {r : DivisionOctonionReal} (hr : r ≠ 0) (x : H₁) :
    (r ▹ T) x = (r ▹ T (x ◃ r⁻¹)) ◃ r := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulLeft,
    T.toRightParaLinearMap.octSMulLeft_apply_inv hr x, coe_toRightParaLinearMap_apply]

/-- Generalized Moufang inversion formula `(T ◃ r)(x) = T((r ▹ x) ◃ r) ◃ r⁻¹` for `r ≠ 0`. -/
theorem octSMulRight_apply_inv (T : ContinuousRightParaLinearMap H₁ H₂)
    {r : DivisionOctonionReal} (hr : r ≠ 0) (x : H₁) :
    (T ◃ r) x = T ((r ▹ x) ◃ r) ◃ r⁻¹ := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_octSMulRight,
    T.toRightParaLinearMap.octSMulRight_apply_inv hr x, coe_toRightParaLinearMap_apply]

@[simp] theorem reProj_toRightParaLinearMap (T : ContinuousRightParaLinearMap H₁ H₂) :
    (reProj T).toRightParaLinearMap = reProj T.toRightParaLinearMap := by
  have hsum : (∑ i : Fin 7, (octBasis i.succ ▹ T) ◃ octBasis i.succ).toRightParaLinearMap =
      ∑ i : Fin 7, ((octBasis i.succ ▹ T) ◃ octBasis i.succ).toRightParaLinearMap := by
    let forgetAdd : ContinuousRightParaLinearMap H₁ H₂ →+ RightParaLinearMap H₁ H₂ :=
      { toFun := toRightParaLinearMap, map_zero' := toRightParaLinearMap_zero,
        map_add' := toRightParaLinearMap_add }
    exact map_sum forgetAdd (fun i : Fin 7 ↦ (octBasis i.succ ▹ T) ◃ octBasis i.succ) Finset.univ
  rw [reProj_eq_formula T, reProj_eq_formula T.toRightParaLinearMap, toRightParaLinearMap_sub,
    toRightParaLinearMap_smul, toRightParaLinearMap_smul, hsum]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toRightParaLinearMap_octSMulRight, toRightParaLinearMap_octSMulLeft]

@[simp] theorem reProj_apply_of_mem_reSubmodule (T : ContinuousRightParaLinearMap H₁ H₂) {u : H₁}
    (hu : u ∈ reSubmodule H₁) : (reProj T) u = reProj (T u) := by
  rw [← coe_toRightParaLinearMap_apply, reProj_toRightParaLinearMap,
    RightParaLinearMap.reProj_apply_of_mem_reSubmodule T.toRightParaLinearMap hu,
    coe_toRightParaLinearMap_apply]

end ContinuousRightParaLinearMap

/-- A bounded right para-linear operator lies in `reSubmodule (ContinuousRightParaLinearMap H₁ H₂)`
if and only if it is right `𝕆`-linear. -/
theorem mem_reSubmodule_continuousRightParaLinearMap_iff {T : ContinuousRightParaLinearMap H₁ H₂} :
    T ∈ reSubmodule (ContinuousRightParaLinearMap H₁ H₂) ↔
      IsRightOctLinear T.toContinuousLinearMap.toLinearMap := by
  rw [mem_reSubmodule_iff_comm, ← T.toLinearMap_toRightParaLinearMap,
    ← mem_reSubmodule_rightParaLinearMap_iff, mem_reSubmodule_iff_comm]
  refine forall_congr' fun p ↦ ?_
  rw [← ContinuousRightParaLinearMap.toRightParaLinearMap_injective.eq_iff,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulLeft,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulRight]

private theorem norm_octSMulLeft_op_le (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) : ‖r ▹ T‖ ≤ ‖r‖ * ‖T‖ :=
  (r ▹ T).opNorm_le_bound (mul_nonneg (norm_nonneg r) (norm_nonneg T)) fun x ↦ by
    rw [← ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
      ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulLeft]
    exact norm_octSMulLeft_toRightParaLinearMap_apply_le r T x

private theorem norm_octSMulRight_op_le (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) : ‖T ◃ r‖ ≤ ‖r‖ * ‖T‖ :=
  (T ◃ r).opNorm_le_bound (mul_nonneg (norm_nonneg r) (norm_nonneg T)) fun x ↦ by
    rw [← ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
      ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulRight]
    exact norm_octSMulRight_toRightParaLinearMap_apply_le T r x

/-- Exact operator-norm multiplicativity `‖r ▹ T‖ = ‖r‖ * ‖T‖` for left octonionic scalar
multiplication on `ContinuousRightParaLinearMap H₁ H₂`. -/
@[simp] theorem norm_octSMulLeft_op (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) : ‖r ▹ T‖ = ‖r‖ * ‖T‖ := by
  by_cases hr : r = 0
  · subst hr; simp
  · apply le_antisymm (norm_octSMulLeft_op_le r T)
    have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hinv : ‖T‖ ≤ ‖r‖⁻¹ * ‖r ▹ T‖ := by
      calc ‖T‖ = ‖r⁻¹ ▹ (r ▹ T)‖ := by rw [octSMulLeft_inv_cancel hr T]
        _ ≤ ‖r⁻¹‖ * ‖r ▹ T‖ := norm_octSMulLeft_op_le r⁻¹ (r ▹ T)
        _ = ‖r‖⁻¹ * ‖r ▹ T‖ := by rw [norm_oct_inv]
    calc ‖r‖ * ‖T‖ ≤ ‖r‖ * (‖r‖⁻¹ * ‖r ▹ T‖) := mul_le_mul_of_nonneg_left hinv hpos.le
      _ = (‖r‖ * ‖r‖⁻¹) * ‖r ▹ T‖ := by ring
      _ = ‖r ▹ T‖ := by rw [mul_inv_cancel₀ hpos.ne', one_mul]

/-- Exact operator-norm multiplicativity `‖T ◃ r‖ = ‖r‖ * ‖T‖` for right octonionic scalar
multiplication on `ContinuousRightParaLinearMap H₁ H₂`. -/
@[simp] theorem norm_octSMulRight_op (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) : ‖T ◃ r‖ = ‖r‖ * ‖T‖ := by
  by_cases hr : r = 0
  · subst hr; simp
  · apply le_antisymm (norm_octSMulRight_op_le T r)
    have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hinv : ‖T‖ ≤ ‖r‖⁻¹ * ‖T ◃ r‖ := by
      calc ‖T‖ = ‖(T ◃ r) ◃ r⁻¹‖ := by rw [octSMulRight_inv_cancel T hr]
        _ ≤ ‖r⁻¹‖ * ‖T ◃ r‖ := norm_octSMulRight_op_le (T ◃ r) r⁻¹
        _ = ‖r‖⁻¹ * ‖T ◃ r‖ := by rw [norm_oct_inv]
    calc ‖r‖ * ‖T‖ ≤ ‖r‖ * (‖r‖⁻¹ * ‖T ◃ r‖) := mul_le_mul_of_nonneg_left hinv hpos.le
      _ = (‖r‖ * ‖r‖⁻¹) * ‖T ◃ r‖ := by ring
      _ = ‖T ◃ r‖ := by rw [mul_inv_cancel₀ hpos.ne', one_mul]

/-- `ContinuousRightParaLinearMap H₁ H₂` is a `NormedOctBimodule`, hence a Banach `𝕆`-bimodule
whenever `H₂` is complete. -/
instance instNormedOctBimoduleContinuousRightParaLinearMap :
    NormedOctBimodule (ContinuousRightParaLinearMap H₁ H₂) where
  norm_octSMulLeft_eq := norm_octSMulLeft_op
  norm_octSMulRight_eq r T := norm_octSMulRight_op T r

end OperatorOctBimodule

section EndomorphismIdLeftMul
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- On `ContinuousRightParaLinearMap H H`, left octonionic action on the identity operator equals
`leftMulCLM H p`. -/
@[simp] theorem octSMulLeft_id_eq_leftMulCLM (p : DivisionOctonionReal) :
    p ▹ ContinuousRightParaLinearMap.id H = leftMulCLM H p := by
  apply ContinuousRightParaLinearMap.toRightParaLinearMap_injective
  rw [ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulLeft,
    ContinuousRightParaLinearMap.toRightParaLinearMap_id, toRightParaLinearMap_leftMulCLM]
  exact octSMulLeft_id_eq_leftMulParaMap p

/-- On `ContinuousRightParaLinearMap H H`, right octonionic action on the identity operator equals
`leftMulCLM H p`. -/
@[simp] theorem octSMulRight_id_eq_leftMulCLM (p : DivisionOctonionReal) :
    ContinuousRightParaLinearMap.id H ◃ p = leftMulCLM H p := by
  apply ContinuousRightParaLinearMap.toRightParaLinearMap_injective
  rw [ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulRight,
    ContinuousRightParaLinearMap.toRightParaLinearMap_id, toRightParaLinearMap_leftMulCLM]
  exact octSMulRight_id_eq_leftMulParaMap p

end EndomorphismIdLeftMul

/-! ### `𝕆`-Algebras and Canonical `𝕆`-Embedding -/

/-- An `𝕆`-algebra: an `𝕆`-bimodule `U` equipped with an `ℝ`-bilinear para-bilinear multiplication
and a unit element `octUnit ∈ reSubmodule U` satisfying `(p ▹ octUnit) * x = p ▹ x` and
`x * (p ▹ octUnit) = x ◃ p`. -/
class OctAlgebra (U : Type*) [AddCommGroup U] [Module ℝ U] [OctBimodule U] where
  /-- Underlying `ℝ`-bilinear multiplication `U →ₗ[ℝ] U →ₗ[ℝ] U`. -/
  octMul : U →ₗ[ℝ] U →ₗ[ℝ] U
  /-- Distinguished unit element `e ∈ Re U`. -/
  octUnit : U
  /-- Left multiplication `b ↦ octMul a b` is right para-linear. -/
  paraLinear_left : ∀ a : U, IsRightParaLinear (octMul a)
  /-- Right multiplication `a ↦ octMul a b` is left para-linear. -/
  paraLinear_right : ∀ b : U, IsLeftParaLinear (octMul.flip b)
  /-- The unit element belongs to the associative real part `reSubmodule U`. -/
  octUnit_mem_re : octUnit ∈ reSubmodule U
  /-- Left scalar-unit law `(p ▹ e) * x = p ▹ x`. -/
  mul_octSMul_unit_left : ∀ (p : DivisionOctonionReal) (x : U),
    octMul (p ▹ octUnit) x = p ▹ x
  /-- Right scalar-unit law `x * (p ▹ e) = x ◃ p`. -/
  mul_octSMul_unit_right : ∀ (x : U) (p : DivisionOctonionReal),
    octMul x (p ▹ octUnit) = x ◃ p

section OctAlgebraAPI

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [OctBimodule U] [OctAlgebra U]

/-- Left identity law `octMul octUnit x = x` in an `𝕆`-algebra. -/
@[simp]
theorem OctAlgebra.mul_unit_left (x : U) : OctAlgebra.octMul OctAlgebra.octUnit x = x := by
  simpa using OctAlgebra.mul_octSMul_unit_left (1 : DivisionOctonionReal) x

/-- Right identity law `octMul x octUnit = x` in an `𝕆`-algebra. -/
@[simp]
theorem OctAlgebra.mul_unit_right (x : U) : OctAlgebra.octMul x OctAlgebra.octUnit = x := by
  simpa using OctAlgebra.mul_octSMul_unit_right x (1 : DivisionOctonionReal)

/-- Right-action form `(e ◃ p) * x = p ▹ x` of the left scalar-unit law. -/
theorem OctAlgebra.mul_octSMulRight_unit_left (p : DivisionOctonionReal) (x : U) :
    OctAlgebra.octMul ((OctAlgebra.octUnit : U) ◃ p) x = p ▹ x := by
  rw [← mem_reSubmodule_iff_comm.mp OctAlgebra.octUnit_mem_re p]
  exact OctAlgebra.mul_octSMul_unit_left p x

/-- Right-action form `x * (e ◃ p) = x ◃ p` of the right scalar-unit law. -/
theorem OctAlgebra.mul_octSMulRight_unit_right (x : U) (p : DivisionOctonionReal) :
    OctAlgebra.octMul x ((OctAlgebra.octUnit : U) ◃ p) = x ◃ p := by
  rw [← mem_reSubmodule_iff_comm.mp OctAlgebra.octUnit_mem_re p]
  exact OctAlgebra.mul_octSMul_unit_right x p

variable (U) in
/-- Canonical `ℝ`-linear map `p ↦ p ▹ e` embedding `DivisionOctonionReal` into an
`𝕆`-algebra `U`. -/
def octAlgEmbed : DivisionOctonionReal →ₗ[ℝ] U :=
  (LeftOctModule.octSMulLeft (M := U)).flip (OctAlgebra.octUnit : U)

theorem octAlgEmbed_def :
    octAlgEmbed U = (LeftOctModule.octSMulLeft (M := U)).flip (OctAlgebra.octUnit : U) := by rfl

@[simp]
theorem octAlgEmbed_apply (p : DivisionOctonionReal) :
    octAlgEmbed U p = p ▹ (OctAlgebra.octUnit : U) := by rfl

theorem octAlgEmbed_one : octAlgEmbed U 1 = (OctAlgebra.octUnit : U) := by simp

/-- Multiplicativity `octAlgEmbed U (p * q) = octMul (octAlgEmbed U p) (octAlgEmbed U q)` of the
canonical octonionic map `p ↦ p ▹ e`. -/
theorem octAlgEmbed_mul (p q : DivisionOctonionReal) :
    octAlgEmbed U (p * q) = OctAlgebra.octMul (octAlgEmbed U p) (octAlgEmbed U q) := by
  have hassoc : (p * q) ▹ (OctAlgebra.octUnit : U) = p ▹ (q ▹ (OctAlgebra.octUnit : U)) :=
    sub_eq_zero.mp (mem_reSubmodule_iff.mp OctAlgebra.octUnit_mem_re p q)
  rw [octAlgEmbed_apply, hassoc, ← OctAlgebra.mul_octSMul_unit_left p, octAlgEmbed_apply,
    octAlgEmbed_apply]

/-- When `(OctAlgebra.octUnit : U) ≠ 0`, the canonical homomorphism `octAlgEmbed U : 𝕆 →ₗ[ℝ] U` is
injective. -/
theorem octAlgEmbed_injective (hunit : (OctAlgebra.octUnit : U) ≠ 0) :
    Function.Injective (octAlgEmbed U) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [octAlgEmbed_apply] at hp
  by_contra hp_ne
  apply hunit
  calc (OctAlgebra.octUnit : U)
      = p⁻¹ ▹ (p ▹ (OctAlgebra.octUnit : U)) := (octSMulLeft_inv_cancel hp_ne _).symm
    _ = p⁻¹ ▹ (0 : U) := by rw [hp]
    _ = 0 := octSMulLeft_zero_right p⁻¹

end OctAlgebraAPI

/-- `DivisionOctonionReal` is itself an `𝕆`-algebra under octonion multiplication and unit `1`. -/
noncomputable instance instOctAlgebraDivisionOctonionReal : OctAlgebra DivisionOctonionReal where
  octMul := LinearMap.mul ℝ DivisionOctonionReal
  octUnit := 1
  paraLinear_left a := by
    rw [isRightParaLinear_iff]; intro p x
    change reProj ((a * x) * p - a * (x * p)) = 0
    rw [← associator_apply, reProj_oct_eq, octRe_associator, zero_smul]
  paraLinear_right b := by
    rw [isLeftParaLinear_iff]; intro p a
    rw [secondLeftAssoc_def, LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.mul_apply',
      LinearMap.mul_apply', octSMulLeft_oct_apply, octSMulLeft_oct_apply, ← associator_apply,
      reProj_oct_eq, octRe_associator, zero_smul]
  octUnit_mem_re := one_mem_reSubmodule_oct
  mul_octSMul_unit_left p x := by simp
  mul_octSMul_unit_right x p := by simp

/-! ### Bounded Regular Composition, `𝕆`-Algebra Structure, and Rescaled Banach Algebra -/

section BoundedRegularComposition

section ThreeSpaces

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
  [PreHilbertRightOctModule H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [OctBimodule H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [OctBimodule H₃]
  [PreHilbertRightOctModule H₃]

/-- Pointwise norm estimate `‖(S ⊚ T)(x)‖ ≤ 8 * ‖S‖ * ‖T‖ * ‖x‖` for bounded right para-linear
operators `S` and `T`. -/
theorem norm_regComp_apply_le (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    ‖regComp S.toRightParaLinearMap T.toContinuousLinearMap.toLinearMap x‖ ≤
      8 * ‖S‖ * ‖T‖ * ‖x‖ := by
  rw [regComp_apply]
  simp only [ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
    ContinuousLinearMap.coe_coe, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]
  calc ‖∑ i : Fin 8, octBasis i ▹ reProj (S (T (x ◃ star (octBasis i))))‖
      ≤ ∑ i : Fin 8, ‖octBasis i ▹ reProj (S (T (x ◃ star (octBasis i))))‖ := norm_sum_le _ _
    _ = ∑ i : Fin 8, ‖reProj (S (T (x ◃ star (octBasis i))))‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_octSMulLeft, norm_octBasis, one_mul]
    _ ≤ ∑ i : Fin 8, ‖S‖ * ‖T‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖reProj (S (T (x ◃ star (octBasis i))))‖
            ≤ ‖S (T (x ◃ star (octBasis i)))‖ := norm_reProj_le _
          _ ≤ ‖S‖ * ‖T (x ◃ star (octBasis i))‖ := S.le_opNorm _
          _ ≤ ‖S‖ * (‖T‖ * ‖x ◃ star (octBasis i)‖) :=
              mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg S)
          _ = ‖S‖ * ‖T‖ * ‖x‖ := by
              rw [norm_octSMulRight, norm_star, norm_octBasis, mul_one, mul_assoc]
    _ = 8 * ‖S‖ * ‖T‖ * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

namespace ContinuousRightParaLinearMap

/-- Bounded regular composition `S.regComp T : ContinuousRightParaLinearMap H₁ H₃` of bounded right
para-linear operators `S` and `T`. -/
noncomputable def regComp (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    ContinuousRightParaLinearMap H₁ H₃ :=
  ofRightParaLinearMap
    (Papers.arxiv_2512_04707.regComp S.toRightParaLinearMap
      T.toContinuousLinearMap.toLinearMap)
    (8 * ‖S‖ * ‖T‖) (norm_regComp_apply_le S T)

@[simp]
theorem toRightParaLinearMap_regComp (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    (S.regComp T).toRightParaLinearMap =
      Papers.arxiv_2512_04707.regComp S.toRightParaLinearMap
        T.toContinuousLinearMap.toLinearMap := by
  simp [regComp]

/-- Pointwise evaluation of bounded regular composition via algebraic `regComp`. -/
theorem regComp_apply (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    S.regComp T x =
      Papers.arxiv_2512_04707.regComp S.toRightParaLinearMap
        T.toContinuousLinearMap.toLinearMap x := by
  rw [← coe_toRightParaLinearMap_apply, toRightParaLinearMap_regComp]

@[simp]
theorem regComp_apply_of_mem_reSubmodule (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) {u : H₁} (hu : u ∈ reSubmodule H₁) :
    S.regComp T u = S (T u) := by
  rw [regComp_apply, ← T.toLinearMap_toRightParaLinearMap,
    Papers.arxiv_2512_04707.regComp_apply_of_mem_reSubmodule
      S.toRightParaLinearMap T.toRightParaLinearMap hu,
    coe_toRightParaLinearMap_apply, coe_toRightParaLinearMap_apply]

@[simp]
theorem reProj_regComp_apply (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) :
    reProj (S.regComp T x) = reProj (S (T x)) := by
  rw [regComp_apply, Papers.arxiv_2512_04707.reProj_regComp_apply,
    coe_toRightParaLinearMap_apply, ContinuousLinearMap.coe_coe, coe_toContinuousLinearMap_apply]

/-- Submultiplicative constant-`8` operator-norm estimate `‖S.regComp T‖ ≤ 8 * ‖S‖ * ‖T‖`. -/
theorem norm_regComp_le (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    ‖S.regComp T‖ ≤ 8 * ‖S‖ * ‖T‖ :=
  norm_ofRightParaLinearMap_le _
    (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg S)) (norm_nonneg T))
    (norm_regComp_apply_le S T)

/-- Expansion `(S.regComp T)(∑_{i=0}^7 e_i ▹ x_i) = ∑_{i=0}^7 S(T x_i) ◃ e_i` for real-part
components `x_i ∈ reSubmodule H₁`. -/
theorem regComp_apply_sum_reSubmodule (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) {x : Fin 8 → H₁}
    (hx : ∀ i, x i ∈ reSubmodule H₁) :
    S.regComp T (∑ i : Fin 8, octBasis i ▹ x i) =
      ∑ i : Fin 8, S (T (x i)) ◃ octBasis i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mem_reSubmodule_iff_comm.mp (hx i) (octBasis i),
    ← coe_toRightParaLinearMap_apply (S.regComp T),
    (S.regComp T).toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule (hx i) (octBasis i),
    coe_toRightParaLinearMap_apply, regComp_apply_of_mem_reSubmodule S T (hx i)]

theorem regComp_add_left (S₁ S₂ : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    (S₁ + S₂).regComp T = S₁.regComp T + S₂.regComp T :=
  toRightParaLinearMap_injective <| by simp [Papers.arxiv_2512_04707.regComp_add_left]

theorem regComp_add_right (S : ContinuousRightParaLinearMap H₂ H₃)
    (T₁ T₂ : ContinuousRightParaLinearMap H₁ H₂) :
    S.regComp (T₁ + T₂) = S.regComp T₁ + S.regComp T₂ :=
  toRightParaLinearMap_injective <| by simp [Papers.arxiv_2512_04707.regComp_add_right]

theorem regComp_smul_left (r : ℝ) (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) : (r • S).regComp T = r • S.regComp T :=
  toRightParaLinearMap_injective <| by simp [Papers.arxiv_2512_04707.regComp_smul_left]

theorem regComp_smul_right (r : ℝ) (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) : S.regComp (r • T) = r • S.regComp T :=
  toRightParaLinearMap_injective <| by simp [Papers.arxiv_2512_04707.regComp_smul_right]

/-- Bounded regular composition bundled as an `ℝ`-bilinear map. -/
noncomputable def regCompLinearMap :
    ContinuousRightParaLinearMap H₂ H₃ →ₗ[ℝ]
      ContinuousRightParaLinearMap H₁ H₂ →ₗ[ℝ] ContinuousRightParaLinearMap H₁ H₃ where
  toFun S :=
    { toFun T := S.regComp T
      map_add' := regComp_add_right S
      map_smul' r T := regComp_smul_right r S T }
  map_add' S₁ S₂ := LinearMap.ext (regComp_add_left S₁ S₂)
  map_smul' r S := LinearMap.ext (regComp_smul_left r S)

@[simp] theorem regCompLinearMap_apply (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) : regCompLinearMap S T = S.regComp T := by rfl

end ContinuousRightParaLinearMap
end ThreeSpaces

section TwoSpaces
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁] [PreHilbertRightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂] [PreHilbertRightOctModule H₂]

namespace ContinuousRightParaLinearMap

@[simp] theorem regComp_id_left (T : ContinuousRightParaLinearMap H₁ H₂) :
    (ContinuousRightParaLinearMap.id H₂).regComp T = T := by
  apply toRightParaLinearMap_injective
  rw [toRightParaLinearMap_regComp, toRightParaLinearMap_id, ← T.toLinearMap_toRightParaLinearMap]
  exact Papers.arxiv_2512_04707.regComp_id_left T.toRightParaLinearMap

@[simp] theorem regComp_id_right (S : ContinuousRightParaLinearMap H₁ H₂) :
    S.regComp (ContinuousRightParaLinearMap.id H₁) = S := by
  apply toRightParaLinearMap_injective
  rw [toRightParaLinearMap_regComp, toContinuousLinearMap_id]
  exact Papers.arxiv_2512_04707.regComp_id_right S.toRightParaLinearMap

@[simp] theorem regComp_leftMulCLM_left (p : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) : (leftMulCLM H₂ p).regComp T = p ▹ T := by
  apply toRightParaLinearMap_injective
  rw [toRightParaLinearMap_regComp, toRightParaLinearMap_leftMulCLM,
    ← T.toLinearMap_toRightParaLinearMap, toRightParaLinearMap_octSMulLeft]
  exact regComp_leftMulParaMap_left p T.toRightParaLinearMap

@[simp] theorem regComp_leftMulCLM_right (S : ContinuousRightParaLinearMap H₁ H₂)
    (p : DivisionOctonionReal) : S.regComp (leftMulCLM H₁ p) = S ◃ p := by
  apply toRightParaLinearMap_injective
  rw [toRightParaLinearMap_regComp, toContinuousLinearMap_leftMulCLM,
    toLinearMap_octSMulLeftCLM, ← leftMulParaMap_toLinearMap, toRightParaLinearMap_octSMulRight]
  exact regComp_leftMulParaMap_right S.toRightParaLinearMap p

end ContinuousRightParaLinearMap
end TwoSpaces

section FourSpaces
variable {H₁ H₂ H₃ H₄ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁] [PreHilbertRightOctModule H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂] [PreHilbertRightOctModule H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [OctBimodule H₃] [PreHilbertRightOctModule H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] [OctBimodule H₄] [PreHilbertRightOctModule H₄]

namespace ContinuousRightParaLinearMap

/-- Bounded operator triple associator `[F, G, K] := (F ⊚ G) ⊚ K - F ⊚ (G ⊚ K)`. -/
noncomputable def tripleRegAssoc (F : ContinuousRightParaLinearMap H₃ H₄)
    (G : ContinuousRightParaLinearMap H₂ H₃) (K : ContinuousRightParaLinearMap H₁ H₂) :
    ContinuousRightParaLinearMap H₁ H₄ :=
  (F.regComp G).regComp K - F.regComp (G.regComp K)

theorem tripleRegAssoc_def (F : ContinuousRightParaLinearMap H₃ H₄)
    (G : ContinuousRightParaLinearMap H₂ H₃) (K : ContinuousRightParaLinearMap H₁ H₂) :
    tripleRegAssoc F G K = (F.regComp G).regComp K - F.regComp (G.regComp K) := by rfl

@[simp] theorem toRightParaLinearMap_tripleRegAssoc (F : ContinuousRightParaLinearMap H₃ H₄)
    (G : ContinuousRightParaLinearMap H₂ H₃) (K : ContinuousRightParaLinearMap H₁ H₂) :
    (tripleRegAssoc F G K).toRightParaLinearMap =
      regCompTripleAssoc F.toRightParaLinearMap G.toRightParaLinearMap K.toRightParaLinearMap := by
  rw [tripleRegAssoc_def, toRightParaLinearMap_sub, toRightParaLinearMap_regComp,
    toRightParaLinearMap_regComp, toRightParaLinearMap_regComp,
    ← (G.regComp K).toLinearMap_toRightParaLinearMap, toRightParaLinearMap_regComp,
    ← G.toLinearMap_toRightParaLinearMap, ← K.toLinearMap_toRightParaLinearMap,
    regCompTripleAssoc_def]

/-- Vanishing of the operator real part `reProj [F, G, K] = 0` of the bounded regular-composition
associator. -/
@[simp] theorem reProj_tripleRegAssoc_eq_zero (F : ContinuousRightParaLinearMap H₃ H₄)
    (G : ContinuousRightParaLinearMap H₂ H₃) (K : ContinuousRightParaLinearMap H₁ H₂) :
    reProj (tripleRegAssoc F G K) = 0 := by
  apply toRightParaLinearMap_injective
  rw [reProj_toRightParaLinearMap, toRightParaLinearMap_tripleRegAssoc,
    reProj_regComp_assoc_eq_zero, toRightParaLinearMap_zero]

end ContinuousRightParaLinearMap
end FourSpaces

section EndomorphismAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- Left regular composition `S ↦ T.regComp S` on `ContinuousRightParaLinearMap H H` is right
para-linear. -/
theorem isRightParaLinear_regCompLinearMap_left (T : ContinuousRightParaLinearMap H H) :
    IsRightParaLinear (ContinuousRightParaLinearMap.regCompLinearMap (H₁ := H) T) := by
  rw [isRightParaLinear_iff]; intro p S
  apply ContinuousRightParaLinearMap.toRightParaLinearMap_injective
  rw [ContinuousRightParaLinearMap.reProj_toRightParaLinearMap,
    ContinuousRightParaLinearMap.toRightParaLinearMap_zero, secondRightAssoc_def,
    ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulRight,
    ContinuousRightParaLinearMap.regCompLinearMap_apply,
    ContinuousRightParaLinearMap.regCompLinearMap_apply,
    ContinuousRightParaLinearMap.toRightParaLinearMap_regComp,
    ContinuousRightParaLinearMap.toRightParaLinearMap_regComp,
    ← S.toLinearMap_toRightParaLinearMap, ← (S ◃ p).toLinearMap_toRightParaLinearMap,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulRight,
    ← regCompParaLinear_apply, ← regCompParaLinear_apply, ← secondRightAssoc_def]
  exact isRightParaLinear_iff.mp
    (isRightParaLinear_regCompParaLinear_left T.toRightParaLinearMap) p S.toRightParaLinearMap

/-- Right regular composition `S ↦ S.regComp T` on `ContinuousRightParaLinearMap H H` is left
para-linear. -/
theorem isLeftParaLinear_regCompLinearMap_right (T : ContinuousRightParaLinearMap H H) :
    IsLeftParaLinear ((ContinuousRightParaLinearMap.regCompLinearMap (H₃ := H)).flip T) := by
  rw [isLeftParaLinear_iff]; intro p S
  apply ContinuousRightParaLinearMap.toRightParaLinearMap_injective
  rw [ContinuousRightParaLinearMap.reProj_toRightParaLinearMap,
    ContinuousRightParaLinearMap.toRightParaLinearMap_zero, secondLeftAssoc_def,
    LinearMap.flip_apply, LinearMap.flip_apply,
    ContinuousRightParaLinearMap.toRightParaLinearMap_sub,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulLeft,
    ContinuousRightParaLinearMap.regCompLinearMap_apply,
    ContinuousRightParaLinearMap.regCompLinearMap_apply,
    ContinuousRightParaLinearMap.toRightParaLinearMap_regComp,
    ContinuousRightParaLinearMap.toRightParaLinearMap_regComp,
    ContinuousRightParaLinearMap.toRightParaLinearMap_octSMulLeft,
    ← T.toLinearMap_toRightParaLinearMap,
    ← regCompParaLinear_apply, ← regCompParaLinear_apply,
    ← LinearMap.flip_apply (f := regCompParaLinear),
    ← LinearMap.flip_apply (f := regCompParaLinear), ← secondLeftAssoc_def]
  exact isLeftParaLinear_iff.mp
    (isLeftParaLinear_regCompParaLinear_right T.toRightParaLinearMap) p S.toRightParaLinearMap

/-- `ContinuousRightParaLinearMap H H` is an `𝕆`-algebra under regular composition and unit `id`. -/
noncomputable instance instOctAlgebraContinuousRightParaLinearMap :
    OctAlgebra (ContinuousRightParaLinearMap H H) where
  octMul := ContinuousRightParaLinearMap.regCompLinearMap
  octUnit := ContinuousRightParaLinearMap.id H
  paraLinear_left := isRightParaLinear_regCompLinearMap_left
  paraLinear_right := isLeftParaLinear_regCompLinearMap_right
  octUnit_mem_re := by
    rw [mem_reSubmodule_continuousRightParaLinearMap_iff, isRightOctLinear_iff]; intro p x; simp
  mul_octSMul_unit_left p T := by
    rw [ContinuousRightParaLinearMap.regCompLinearMap_apply, octSMulLeft_id_eq_leftMulCLM,
      ContinuousRightParaLinearMap.regComp_leftMulCLM_left]
  mul_octSMul_unit_right T p := by
    rw [ContinuousRightParaLinearMap.regCompLinearMap_apply, octSMulLeft_id_eq_leftMulCLM,
      ContinuousRightParaLinearMap.regComp_leftMulCLM_right]

theorem octAlgEmbed_continuousRightParaLinearMap_eq_leftMulCLM (p : DivisionOctonionReal) :
    octAlgEmbed (ContinuousRightParaLinearMap H H) p = leftMulCLM H p := by
  rw [octAlgEmbed_apply]; exact octSMulLeft_id_eq_leftMulCLM p

end EndomorphismAlgebra
end BoundedRegularComposition

section RescaledBanachAlgebra

/-- Type wrapper equipping `ContinuousRightParaLinearMap H H` with the rescaled submultiplicative
norm `‖A‖ := 8 * ‖A.toOp‖` under which regular composition satisfies `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
structure RescaledParaAlg (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [OctBimodule H] where
  /-- Constructor wrapping a bounded right para-linear endomorphism. -/
  ofOp ::
  /-- Underlying bounded right para-linear endomorphism in `ContinuousRightParaLinearMap H H`. -/
  toOp : ContinuousRightParaLinearMap H H

namespace RescaledParaAlg
section NormedStructure
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [OctBimodule H]

/-- Extensionality for `RescaledParaAlg H`. -/
@[ext] theorem ext {A B : RescaledParaAlg H} (h : A.toOp = B.toOp) : A = B := by
  cases A; cases B; congr

/-- The forgetful map `toOp` is injective. -/
theorem toOp_injective :
    Function.Injective (toOp : RescaledParaAlg H → ContinuousRightParaLinearMap H H) :=
  fun _ _ h ↦ ext h

/-- Zero element of `RescaledParaAlg H`. -/
instance instZero : Zero (RescaledParaAlg H) := ⟨⟨0⟩⟩
/-- Addition on `RescaledParaAlg H`. -/
instance instAdd : Add (RescaledParaAlg H) := ⟨fun A B ↦ ⟨A.toOp + B.toOp⟩⟩
/-- Negation on `RescaledParaAlg H`. -/
instance instNeg : Neg (RescaledParaAlg H) := ⟨fun A ↦ ⟨-A.toOp⟩⟩
/-- Subtraction on `RescaledParaAlg H`. -/
instance instSub : Sub (RescaledParaAlg H) := ⟨fun A B ↦ ⟨A.toOp - B.toOp⟩⟩
/-- Real scalar multiplication on `RescaledParaAlg H`. -/
instance instSMulReal : SMul ℝ (RescaledParaAlg H) := ⟨fun r A ↦ ⟨r • A.toOp⟩⟩
/-- Natural-number scalar multiplication on `RescaledParaAlg H`. -/
instance instSMulNat : SMul ℕ (RescaledParaAlg H) := ⟨fun n A ↦ ⟨n • A.toOp⟩⟩
/-- Integer scalar multiplication on `RescaledParaAlg H`. -/
instance instSMulInt : SMul ℤ (RescaledParaAlg H) := ⟨fun n A ↦ ⟨n • A.toOp⟩⟩

@[simp] theorem toOp_zero : (0 : RescaledParaAlg H).toOp = 0 := by rfl
@[simp] theorem toOp_add (A B : RescaledParaAlg H) : (A + B).toOp = A.toOp + B.toOp := by rfl
@[simp] theorem toOp_neg (A : RescaledParaAlg H) : (-A).toOp = -A.toOp := by rfl
@[simp] theorem toOp_sub (A B : RescaledParaAlg H) : (A - B).toOp = A.toOp - B.toOp := by rfl
@[simp] theorem toOp_smul (r : ℝ) (A : RescaledParaAlg H) : (r • A).toOp = r • A.toOp := by rfl
@[simp] theorem ofOp_toOp (A : RescaledParaAlg H) : ofOp A.toOp = A := by cases A; rfl

/-- Additive commutative group structure on `RescaledParaAlg H`. -/
instance instAddCommGroup : AddCommGroup (RescaledParaAlg H) :=
  toOp_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Real vector space structure on `RescaledParaAlg H`. -/
instance instModuleReal : Module ℝ (RescaledParaAlg H) :=
  Function.Injective.module ℝ { toFun := toOp, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    toOp_injective (fun _ _ ↦ by rfl)

/-- Scaling linear map `A ↦ (8 : ℝ) • A.toOp` inducing the submultiplicative norm. -/
def scaleLinearMap : RescaledParaAlg H →ₗ[ℝ] ContinuousRightParaLinearMap H H where
  toFun A := (8 : ℝ) • A.toOp
  map_add' A B := smul_add 8 A.toOp B.toOp
  map_smul' r A := smul_comm 8 r A.toOp

/-- `scaleLinearMap` is injective. -/
theorem scaleLinearMap_injective : Function.Injective (scaleLinearMap (H := H)) := fun _ _ h ↦
  ext (smul_right_injective (ContinuousRightParaLinearMap H H) (by norm_num : (8 : ℝ) ≠ 0) h)

/-- Rescaled operator norm `‖A‖ = 8 * ‖A.toOp‖` induced via `A ↦ (8 : ℝ) • A.toOp`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RescaledParaAlg H) :=
  NormedAddCommGroup.induced (RescaledParaAlg H) (ContinuousRightParaLinearMap H H)
    scaleLinearMap.toAddMonoidHom scaleLinearMap_injective

/-- Induced `NormedSpace ℝ` structure on `RescaledParaAlg H`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (RescaledParaAlg H) :=
  NormedSpace.induced ℝ (RescaledParaAlg H) (ContinuousRightParaLinearMap H H) scaleLinearMap

/-- Defining equation `‖A‖ = 8 * ‖A.toOp‖` for the rescaled norm on `RescaledParaAlg H`. -/
theorem norm_def (A : RescaledParaAlg H) : ‖A‖ = 8 * ‖A.toOp‖ := by
  change ‖(8 : ℝ) • A.toOp‖ = 8 * ‖A.toOp‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]

@[simp] theorem norm_ofOp (T : ContinuousRightParaLinearMap H H) : ‖ofOp T‖ = 8 * ‖T‖ :=
  norm_def (ofOp T)

/-- Linear isometric equivalence `A ↦ (8 : ℝ) • A.toOp` between `RescaledParaAlg H` and
`ContinuousRightParaLinearMap H H`. -/
noncomputable def scaleLinearIsometryEquiv :
    RescaledParaAlg H ≃ₗᵢ[ℝ] ContinuousRightParaLinearMap H H where
  toFun := scaleLinearMap
  invFun T := ⟨(8⁻¹ : ℝ) • T⟩
  map_add' := scaleLinearMap.map_add
  map_smul' := scaleLinearMap.map_smul
  left_inv A := ext <| by
    change (8⁻¹ : ℝ) • (8 : ℝ) • A.toOp = A.toOp; rw [inv_smul_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]
  right_inv T := by
    change (8 : ℝ) • (8⁻¹ : ℝ) • T = T; rw [smul_inv_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]
  norm_map' _ := by rfl

end NormedStructure

section PreHilbertAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- When `H` is complete, `RescaledParaAlg H` is a complete Banach space. -/
instance instCompleteSpace [CompleteSpace H] : CompleteSpace (RescaledParaAlg H) :=
  (scaleLinearIsometryEquiv (H := H)).toIsometryEquiv.completeSpace

/-- Left `𝕆`-action on `RescaledParaAlg H`. -/
noncomputable def rescaledOctSMulLeft :
    DivisionOctonionReal →ₗ[ℝ] RescaledParaAlg H →ₗ[ℝ] RescaledParaAlg H where
  toFun p :=
    { toFun A := ⟨p ▹ A.toOp⟩
      map_add' A B := ext (octSMulLeft_add_right p A.toOp B.toOp)
      map_smul' r A := ext (octSMulLeft_smul_right r p A.toOp) }
  map_add' p q := LinearMap.ext fun A ↦ ext (octSMulLeft_add_left p q A.toOp)
  map_smul' r p := LinearMap.ext fun A ↦ ext (octSMulLeft_smul_left r p A.toOp)

/-- Right `𝕆`-action on `RescaledParaAlg H`. -/
noncomputable def rescaledOctSMulRight :
    RescaledParaAlg H →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] RescaledParaAlg H where
  toFun A :=
    { toFun p := ⟨A.toOp ◃ p⟩
      map_add' p q := ext (octSMulRight_add_right A.toOp p q)
      map_smul' r p := ext (octSMulRight_smul_right r A.toOp p) }
  map_add' A B := LinearMap.ext fun p ↦ ext (octSMulRight_add_left A.toOp B.toOp p)
  map_smul' r A := LinearMap.ext fun p ↦ ext (octSMulRight_smul_left r A.toOp p)

@[simp] private theorem toOp_rescaledOctSMulLeft (p : DivisionOctonionReal)
    (A : RescaledParaAlg H) : (rescaledOctSMulLeft p A).toOp = p ▹ A.toOp := by rfl

@[simp] private theorem toOp_rescaledOctSMulRight (A : RescaledParaAlg H)
    (p : DivisionOctonionReal) : (rescaledOctSMulRight A p).toOp = A.toOp ◃ p := by rfl

/-- Transported `𝕆`-bimodule structure on `RescaledParaAlg H`. -/
noncomputable instance instOctBimodule : OctBimodule (RescaledParaAlg H) where
  octSMulRight := rescaledOctSMulRight
  octSMulRight_one A := by apply toOp_injective; simp
  rightAssoc_swap A p q := by
    apply toOp_injective; simp only [toOp_sub, toOp_neg, toOp_rescaledOctSMulRight]
    exact rightAssoc_swap A.toOp p q
  octSMulLeft := rescaledOctSMulLeft
  octSMulLeft_one A := by apply toOp_injective; simp
  leftAssoc_swap p q A := by
    apply toOp_injective; simp only [toOp_sub, toOp_neg, toOp_rescaledOctSMulLeft]
    exact leftAssoc_swap p q A.toOp
  leftAssoc_eq_midAssoc p q A := by
    apply toOp_injective
    change (rescaledOctSMulLeft (p * q) A -
        rescaledOctSMulLeft p (rescaledOctSMulLeft q A)).toOp =
      (rescaledOctSMulRight (rescaledOctSMulLeft q A) p -
        rescaledOctSMulLeft q (rescaledOctSMulRight A p)).toOp
    simp only [toOp_sub, toOp_rescaledOctSMulLeft, toOp_rescaledOctSMulRight]
    exact OctBimodule.leftAssoc_eq_midAssoc p q A.toOp
  midAssoc_eq_rightAssoc q A p := by
    apply toOp_injective
    change (rescaledOctSMulRight (rescaledOctSMulLeft q A) p -
        rescaledOctSMulLeft q (rescaledOctSMulRight A p)).toOp =
      (rescaledOctSMulRight (rescaledOctSMulRight A p) q -
        rescaledOctSMulRight A (p * q)).toOp
    simp only [toOp_sub, toOp_rescaledOctSMulLeft, toOp_rescaledOctSMulRight]
    exact OctBimodule.midAssoc_eq_rightAssoc q A.toOp p

@[simp] theorem toOp_octSMulLeft (p : DivisionOctonionReal) (A : RescaledParaAlg H) :
    (p ▹ A).toOp = p ▹ A.toOp := by rfl

@[simp] theorem toOp_octSMulRight (A : RescaledParaAlg H) (p : DivisionOctonionReal) :
    (A ◃ p).toOp = A.toOp ◃ p := by rfl

@[simp] theorem toOp_reProj (A : RescaledParaAlg H) : (reProj A).toOp = reProj A.toOp := by
  have hsum : (∑ i : Fin 7, (octBasis i.succ ▹ A) ◃ octBasis i.succ).toOp =
      ∑ i : Fin 7, ((octBasis i.succ ▹ A) ◃ octBasis i.succ).toOp := by
    let toOpAdd : RescaledParaAlg H →+ ContinuousRightParaLinearMap H H :=
      { toFun := toOp, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    exact map_sum toOpAdd (fun i : Fin 7 ↦ (octBasis i.succ ▹ A) ◃ octBasis i.succ) Finset.univ
  rw [reProj_eq_formula A, reProj_eq_formula A.toOp, toOp_sub, toOp_smul, toOp_smul, hsum]
  simp only [toOp_octSMulRight, toOp_octSMulLeft]

/-- `RescaledParaAlg H` is a `NormedOctBimodule` under the rescaled norm `‖A‖ = 8 * ‖A.toOp‖`. -/
instance instNormedOctBimodule : NormedOctBimodule (RescaledParaAlg H) where
  norm_octSMulLeft_eq p A := by rw [norm_def, norm_def, toOp_octSMulLeft, norm_octSMulLeft_op]; ring
  norm_octSMulRight_eq p A := by
    rw [norm_def, norm_def, toOp_octSMulRight, norm_octSMulRight_op]; ring

/-- Regular-composition multiplication on `RescaledParaAlg H`. -/
noncomputable def rescaledOctMul :
    RescaledParaAlg H →ₗ[ℝ] RescaledParaAlg H →ₗ[ℝ] RescaledParaAlg H where
  toFun A :=
    { toFun B := ⟨A.toOp.regComp B.toOp⟩
      map_add' B₁ B₂ := ext (ContinuousRightParaLinearMap.regComp_add_right A.toOp B₁.toOp B₂.toOp)
      map_smul' r B := ext (ContinuousRightParaLinearMap.regComp_smul_right r A.toOp B.toOp) }
  map_add' A₁ A₂ := LinearMap.ext fun B ↦
    ext (ContinuousRightParaLinearMap.regComp_add_left A₁.toOp A₂.toOp B.toOp)
  map_smul' r A := LinearMap.ext fun B ↦
    ext (ContinuousRightParaLinearMap.regComp_smul_left r A.toOp B.toOp)

@[simp] private theorem toOp_rescaledOctMul (A B : RescaledParaAlg H) :
    (rescaledOctMul A B).toOp = A.toOp.regComp B.toOp := by rfl

/-- `RescaledParaAlg H` is an `𝕆`-algebra under regular composition and unit `⟨id⟩`. -/
noncomputable instance instOctAlgebra : OctAlgebra (RescaledParaAlg H) where
  octMul := rescaledOctMul
  octUnit := ⟨ContinuousRightParaLinearMap.id H⟩
  paraLinear_left A := by
    rw [isRightParaLinear_iff]; intro p B; apply toOp_injective
    have h := isRightParaLinear_iff.mp (isRightParaLinear_regCompLinearMap_left A.toOp) p B.toOp
    rw [secondRightAssoc_def] at h
    rw [toOp_reProj, toOp_zero, secondRightAssoc_def, toOp_sub, toOp_octSMulRight,
      toOp_rescaledOctMul, toOp_rescaledOctMul, toOp_octSMulRight]
    exact h
  paraLinear_right B := by
    rw [isLeftParaLinear_iff]; intro p A; apply toOp_injective
    have h := isLeftParaLinear_iff.mp (isLeftParaLinear_regCompLinearMap_right B.toOp) p A.toOp
    rw [secondLeftAssoc_def, LinearMap.flip_apply, LinearMap.flip_apply] at h
    rw [toOp_reProj, toOp_zero, secondLeftAssoc_def, LinearMap.flip_apply, LinearMap.flip_apply,
      toOp_sub, toOp_octSMulLeft, toOp_rescaledOctMul, toOp_rescaledOctMul, toOp_octSMulLeft]
    exact h
  octUnit_mem_re := by
    rw [mem_reSubmodule_iff_comm]; intro p; apply toOp_injective
    rw [toOp_octSMulLeft, toOp_octSMulRight, octSMulLeft_id_eq_leftMulCLM,
      octSMulRight_id_eq_leftMulCLM]
  mul_octSMul_unit_left p A := by
    apply toOp_injective
    rw [toOp_rescaledOctMul, toOp_octSMulLeft, toOp_octSMulLeft, octSMulLeft_id_eq_leftMulCLM,
      ContinuousRightParaLinearMap.regComp_leftMulCLM_left]
  mul_octSMul_unit_right A p := by
    apply toOp_injective
    rw [toOp_rescaledOctMul, toOp_octSMulLeft, toOp_octSMulRight, octSMulLeft_id_eq_leftMulCLM,
      ContinuousRightParaLinearMap.regComp_leftMulCLM_right]

@[simp] theorem toOp_octMul (A B : RescaledParaAlg H) :
    (OctAlgebra.octMul A B).toOp = A.toOp.regComp B.toOp := by rfl

@[simp] theorem toOp_octUnit :
    (OctAlgebra.octUnit : RescaledParaAlg H).toOp = ContinuousRightParaLinearMap.id H := by rfl

/-- Exact Banach-algebra submultiplicativity `‖OctAlgebra.octMul A B‖ ≤ ‖A‖ * ‖B‖` on
`RescaledParaAlg H`. -/
theorem norm_octMul_le (A B : RescaledParaAlg H) :
    ‖OctAlgebra.octMul A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [norm_def, norm_def, norm_def, toOp_octMul]
  calc 8 * ‖A.toOp.regComp B.toOp‖
      ≤ 8 * (8 * ‖A.toOp‖ * ‖B.toOp‖) :=
        mul_le_mul_of_nonneg_left (A.toOp.norm_regComp_le B.toOp) (by norm_num)
    _ = (8 * ‖A.toOp‖) * (8 * ‖B.toOp‖) := by ring

end PreHilbertAlgebra

end RescaledParaAlg

end RescaledBanachAlgebra

/-! ### Involutive `𝕆`-Algebras and Associator-Adjoint Duality -/

/-- An involutive `𝕆`-algebra: an `𝕆`-algebra `U` equipped with a real-linear involution
`octInv : U →ₗ[ℝ] U` satisfying `(r ▹ x)^* = x^* ◃ \overline{r}`, `(x ◃ r)^* = \overline{r} ▹ x^*`,
`(x^*)^* = x`, and `(x * y)^* = y^* * x^*`. -/
class OctInvolutiveAlgebra (U : Type*) [AddCommGroup U] [Module ℝ U] [OctBimodule U]
    extends OctAlgebra U where
  /-- Real-linear involution `* : U →ₗ[ℝ] U`. -/
  octInv : U →ₗ[ℝ] U
  /-- Conjugate-linearity on left octonionic scalar multiplication: `(r ▹ x)^* = x^* ◃ star r`. -/
  octInv_octSMulLeft : ∀ (r : DivisionOctonionReal) (x : U),
    octInv (r ▹ x) = octInv x ◃ star r
  /-- Conjugate-linearity on right octonionic scalar multiplication: `(x ◃ r)^* = star r ▹ x^*`. -/
  octInv_octSMulRight : ∀ (x : U) (r : DivisionOctonionReal),
    octInv (x ◃ r) = star r ▹ octInv x
  /-- Double-involution law `(x^*)^* = x`. -/
  octInv_octInv : ∀ x : U, octInv (octInv x) = x
  /-- Anti-multiplicativity `(x * y)^* = y^* * x^*`. -/
  octInv_octMul : ∀ x y : U, octInv (octMul x y) = octMul (octInv y) (octInv x)

section OctInvolutiveAlgebraAPI

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [OctBimodule U] [OctInvolutiveAlgebra U]

/-- In any involutive `𝕆`-algebra, the unit element is fixed by the involution: `e^* = e`. -/
@[simp]
theorem OctInvolutiveAlgebra.octInv_octUnit :
    OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U) = OctAlgebra.octUnit := by
  calc OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U)
      = OctAlgebra.octMul (OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U))
          OctAlgebra.octUnit := (OctAlgebra.mul_unit_right _).symm
    _ = OctAlgebra.octMul (OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U))
          (OctInvolutiveAlgebra.octInv
            (OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U))) := by
        rw [OctInvolutiveAlgebra.octInv_octInv]
    _ = OctInvolutiveAlgebra.octInv
          (OctAlgebra.octMul (OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U))
            OctAlgebra.octUnit) := (OctInvolutiveAlgebra.octInv_octMul _ _).symm
    _ = OctInvolutiveAlgebra.octInv
          (OctInvolutiveAlgebra.octInv (OctAlgebra.octUnit : U)) := by
        rw [OctAlgebra.mul_unit_right]
    _ = OctAlgebra.octUnit := OctInvolutiveAlgebra.octInv_octInv _

/-- The canonical embedding `octAlgEmbed U : 𝕆 →ₗ[ℝ] U` intertwines `star` and `octInv`. -/
theorem octInv_octAlgEmbed (p : DivisionOctonionReal) :
    OctInvolutiveAlgebra.octInv (octAlgEmbed U p) = octAlgEmbed U (star p) := by
  rw [octAlgEmbed_apply, OctInvolutiveAlgebra.octInv_octSMulLeft,
    OctInvolutiveAlgebra.octInv_octUnit,
    ← mem_reSubmodule_iff_comm.mp OctAlgebra.octUnit_mem_re (star p), octAlgEmbed_apply]

end OctInvolutiveAlgebraAPI

/-- `DivisionOctonionReal` is an involutive `𝕆`-algebra with octonion conjugation `star`. -/
noncomputable instance instOctInvolutiveAlgebraDivisionOctonionReal :
    OctInvolutiveAlgebra DivisionOctonionReal where
  octInv := octStarCLM.toLinearMap
  octInv_octSMulLeft r x := by simp [star_mul]
  octInv_octSMulRight x r := by simp [star_mul]
  octInv_octInv x := by simp
  octInv_octMul x y := by
    change octStarCLM (x * y) = octStarCLM y * octStarCLM x
    simp [star_mul]

section AdjointBimoduleAndComposition

section TwoCompleteSpaces

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
  [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
  [PreHilbertRightOctModule H₂] [CompleteSpace H₂]

namespace ContinuousRightParaLinearMap

/-- Conjugate-linearity `(r ▹ T)^* = T^* ◃ star r` of the bundled adjoint with respect to left
octonionic scalar multiplication. -/
@[simp]
theorem adjoint_octSMulLeft (r : DivisionOctonionReal)
    (T : ContinuousRightParaLinearMap H₁ H₂) :
    (r ▹ T).adjoint = T.adjoint ◃ star r := by
  refine ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  calc ⟪x, (r ▹ T).adjoint y⟫_ℝ
      = ⟪(r ▹ T) x, y⟫_ℝ := real_inner_adjoint_right (r ▹ T) x y
    _ = ⟪r ▹ T x + secondRightAssoc r T.toContinuousLinearMap.toLinearMap x, y⟫_ℝ := by
        rw [octSMulLeft_apply]
    _ = ⟪r ▹ T x, y⟫_ℝ + ⟪y, secondRightAssoc r T.toContinuousLinearMap.toLinearMap x⟫_ℝ := by
        rw [inner_add_left, real_inner_comm (secondRightAssoc _ _ _) y]
    _ = ⟪T x, star r ▹ y⟫_ℝ +
          ⟪x, secondRightAssoc r (paraAdjoint T.toContinuousLinearMap).toLinearMap y⟫_ℝ := by
        rw [← real_inner_octSMulLeft r (T x) y,
          real_inner_secondRightAssoc_paraAdjoint T.toContinuousLinearMap r x y]
    _ = ⟪x, T.adjoint (star r ▹ y)⟫_ℝ -
          ⟪x, secondRightAssoc (star r) T.adjoint.toContinuousLinearMap.toLinearMap y⟫_ℝ := by
        rw [real_inner_adjoint_right T x (star r ▹ y), toContinuousLinearMap_adjoint,
          secondRightAssoc_star_eq_neg, inner_neg_right, sub_neg_eq_add]
    _ = ⟪x, (T.adjoint ◃ star r) y⟫_ℝ := by
        rw [← inner_sub_right, ← octSMulRight_apply]

/-- Conjugate-linearity `(T ◃ r)^* = star r ▹ T^*` of the bundled adjoint with respect to right
octonionic scalar multiplication. -/
@[simp]
theorem adjoint_octSMulRight (T : ContinuousRightParaLinearMap H₁ H₂)
    (r : DivisionOctonionReal) :
    (T ◃ r).adjoint = star r ▹ T.adjoint := by
  apply adjoint.injective
  rw [adjoint_adjoint, adjoint_octSMulLeft, adjoint_adjoint, star_star]

end ContinuousRightParaLinearMap

end TwoCompleteSpaces

section ThreeCompleteSpaces

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
  [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
  [PreHilbertRightOctModule H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [OctBimodule H₃]
  [PreHilbertRightOctModule H₃] [CompleteSpace H₃]

namespace ContinuousRightParaLinearMap

/-- Anti-multiplicativity `(T.regComp S).adjoint = S.adjoint.regComp T.adjoint` of the bundled
adjoint under regular composition. -/
@[simp]
theorem adjoint_regComp (T : ContinuousRightParaLinearMap H₂ H₃)
    (S : ContinuousRightParaLinearMap H₁ H₂) :
    (T.regComp S).adjoint = S.adjoint.regComp T.adjoint := by
  refine ext_reSubmodule fun y hy ↦ ?_
  symm
  rw [← sub_eq_zero, eq_zero_iff_octInner_left_eq_zero_on_reSubmodule]
  intro x hx
  have h1 : octInner x ((S.adjoint.regComp T.adjoint) y) = octInner (T (S x)) y := by
    rw [regComp_apply_of_mem_reSubmodule S.adjoint T.adjoint hy,
      octInner_adjoint_right S x (T.adjoint y),
      tripleAssoc_vanishing S x (T.adjoint y) (Or.inr (Or.inl hx)), sub_zero,
      octInner_adjoint_right T (S x) y,
      tripleAssoc_vanishing T (S x) y (Or.inr (Or.inr hy)), sub_zero]
  have h2 : octInner x ((T.regComp S).adjoint y) = octInner (T (S x)) y := by
    rw [octInner_adjoint_right (T.regComp S) x y,
      tripleAssoc_vanishing (T.regComp S) x y (Or.inr (Or.inl hx)), sub_zero,
      regComp_apply_of_mem_reSubmodule T S hx]
  rw [map_sub, h1, h2, sub_self]

end ContinuousRightParaLinearMap

/-- Associator-adjoint duality `⟪[S, T, x]_⊚, y⟫_ℝ = ⟪x, [T^*, S^*, y]_⊚⟫_ℝ` for bounded right
para-linear operators `S` and `T`. -/
theorem real_inner_compAssoc_adjoint_duality
    (S : ContinuousRightParaLinearMap H₂ H₃)
    (T : ContinuousRightParaLinearMap H₁ H₂) (x : H₁) (y : H₃) :
    ⟪compAssoc S.toRightParaLinearMap T.toContinuousLinearMap.toLinearMap x, y⟫_ℝ =
      ⟪x, compAssoc T.adjoint.toRightParaLinearMap
        S.adjoint.toContinuousLinearMap.toLinearMap y⟫_ℝ := by
  calc ⟪compAssoc S.toRightParaLinearMap T.toContinuousLinearMap.toLinearMap x, y⟫_ℝ
      = ⟪S.regComp T x - S (T x), y⟫_ℝ := by
        rw [compAssoc_def, ← ContinuousRightParaLinearMap.regComp_apply,
          ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
          ContinuousLinearMap.coe_coe,
          ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]
    _ = ⟪S.regComp T x, y⟫_ℝ - ⟪S (T x), y⟫_ℝ := inner_sub_left _ _ _
    _ = ⟪x, (S.regComp T).adjoint y⟫_ℝ - ⟪T x, S.adjoint y⟫_ℝ := by
        rw [← ContinuousRightParaLinearMap.real_inner_adjoint_right (S.regComp T) x y,
          ← ContinuousRightParaLinearMap.real_inner_adjoint_right S (T x) y]
    _ = ⟪x, (T.adjoint.regComp S.adjoint) y⟫_ℝ - ⟪x, T.adjoint (S.adjoint y)⟫_ℝ := by
        rw [ContinuousRightParaLinearMap.adjoint_regComp,
          ← ContinuousRightParaLinearMap.real_inner_adjoint_right T x (S.adjoint y)]
    _ = ⟪x, (T.adjoint.regComp S.adjoint) y - T.adjoint (S.adjoint y)⟫_ℝ :=
        (inner_sub_right _ _ _).symm
    _ = ⟪x, compAssoc T.adjoint.toRightParaLinearMap
          S.adjoint.toContinuousLinearMap.toLinearMap y⟫_ℝ := by
        rw [compAssoc_def, ← ContinuousRightParaLinearMap.regComp_apply,
          ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
          ContinuousLinearMap.coe_coe,
          ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]

end ThreeCompleteSpaces

section InvolutiveInstancesAndSpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

/-- `ContinuousRightParaLinearMap H H` is an involutive `𝕆`-algebra under regular composition and
the bundled adjoint. -/
noncomputable instance instOctInvolutiveAlgebraContinuousRightParaLinearMap :
    OctInvolutiveAlgebra (ContinuousRightParaLinearMap H H) where
  octInv := ContinuousRightParaLinearMap.adjoint.toLinearEquiv.toLinearMap
  octInv_octSMulLeft r T := by exact ContinuousRightParaLinearMap.adjoint_octSMulLeft r T
  octInv_octSMulRight T r := by exact ContinuousRightParaLinearMap.adjoint_octSMulRight T r
  octInv_octInv T := by exact ContinuousRightParaLinearMap.adjoint_adjoint T
  octInv_octMul S T := by exact ContinuousRightParaLinearMap.adjoint_regComp S T

/-- Real-linear adjoint involution on `RescaledParaAlg H`. -/
noncomputable def RescaledParaAlg.rescaledOctInv :
    RescaledParaAlg H →ₗ[ℝ] RescaledParaAlg H where
  toFun A := ⟨A.toOp.adjoint⟩
  map_add' A B := RescaledParaAlg.ext (ContinuousRightParaLinearMap.adjoint.map_add A.toOp B.toOp)
  map_smul' r A := RescaledParaAlg.ext (ContinuousRightParaLinearMap.adjoint.map_smul r A.toOp)

/-- `RescaledParaAlg H` is an involutive Banach `𝕆`-algebra with isometric involution. -/
noncomputable instance instOctInvolutiveAlgebraRescaledParaAlg :
    OctInvolutiveAlgebra (RescaledParaAlg H) where
  octInv := RescaledParaAlg.rescaledOctInv
  octInv_octSMulLeft r A := by
    apply RescaledParaAlg.ext
    exact ContinuousRightParaLinearMap.adjoint_octSMulLeft r A.toOp
  octInv_octSMulRight A r := by
    apply RescaledParaAlg.ext
    exact ContinuousRightParaLinearMap.adjoint_octSMulRight A.toOp r
  octInv_octInv A := by
    apply RescaledParaAlg.ext
    exact ContinuousRightParaLinearMap.adjoint_adjoint A.toOp
  octInv_octMul A B := by
    apply RescaledParaAlg.ext
    exact ContinuousRightParaLinearMap.adjoint_regComp A.toOp B.toOp

@[simp]
theorem RescaledParaAlg.toOp_octInv (A : RescaledParaAlg H) :
    (OctInvolutiveAlgebra.octInv A).toOp = A.toOp.adjoint := by rfl

/-- The involution on `RescaledParaAlg H` is norm-preserving: `‖octInv A‖ = ‖A‖`. -/
@[simp]
theorem RescaledParaAlg.norm_octInv (A : RescaledParaAlg H) :
    ‖OctInvolutiveAlgebra.octInv A‖ = ‖A‖ := by
  rw [RescaledParaAlg.norm_def, RescaledParaAlg.norm_def, RescaledParaAlg.toOp_octInv,
    ContinuousRightParaLinearMap.norm_adjoint]

/-- Specializing `real_inner_compAssoc_adjoint_duality` to `S = leftMulCLM H₂ p` recovers the
second-associator duality `⟪B_p(T, x), y⟫_ℝ = ⟪x, B_p(T^*, y)⟫_ℝ`. -/
theorem real_inner_secondRightAssoc_adjoint_of_duality
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [OctBimodule H₁]
    [PreHilbertRightOctModule H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [OctBimodule H₂]
    [PreHilbertRightOctModule H₂] [CompleteSpace H₂]
    (p : DivisionOctonionReal) (T : ContinuousRightParaLinearMap H₁ H₂)
    (x : H₁) (y : H₂) :
    ⟪secondRightAssoc p T.toContinuousLinearMap.toLinearMap x, y⟫_ℝ =
      ⟪x, secondRightAssoc p T.adjoint.toContinuousLinearMap.toLinearMap y⟫_ℝ := by
  have hdual := real_inner_compAssoc_adjoint_duality (leftMulCLM H₂ p) T x y
  have hlhs : compAssoc (leftMulCLM H₂ p).toRightParaLinearMap
      T.toContinuousLinearMap.toLinearMap x =
        secondRightAssoc p T.toContinuousLinearMap.toLinearMap x := by
    rw [toRightParaLinearMap_leftMulCLM, ← T.toLinearMap_toRightParaLinearMap,
      compAssoc_leftMulParaMap_left]
  have hrhs : compAssoc T.adjoint.toRightParaLinearMap
      (leftMulCLM H₂ p).adjoint.toContinuousLinearMap.toLinearMap y =
        secondRightAssoc p T.adjoint.toContinuousLinearMap.toLinearMap y := by
    rw [paraAdjoint_octSMulLeftCLM, toContinuousLinearMap_leftMulCLM,
      toLinearMap_octSMulLeftCLM, ← leftMulParaMap_toLinearMap,
      compAssoc_leftMulParaMap_right, T.adjoint.toLinearMap_toRightParaLinearMap,
      secondRightAssoc_star_eq_neg, neg_neg]
  rwa [hlhs, hrhs] at hdual

/-- Further specializing `real_inner_secondRightAssoc_adjoint_of_duality` to `T = leftMulCLM H q`
recovers the skew-adjointness `⟪[x, p, q], y⟫_ℝ = -⟪x, [y, p, q]⟫_ℝ` (and equivalently
`⟪[x, q, p], y⟫_ℝ = -⟪x, [y, q, p]⟫_ℝ`) of the module associator. -/
theorem real_inner_rightAssoc_skew_of_duality (x y : H) (p q : DivisionOctonionReal) :
    ⟪rightAssoc x p q, y⟫_ℝ = -⟪x, rightAssoc y p q⟫_ℝ ∧
    ⟪rightAssoc x q p, y⟫_ℝ = -⟪x, rightAssoc y q p⟫_ℝ := by
  have hstep : ∀ a b : DivisionOctonionReal,
      ⟪rightAssoc x a b, y⟫_ℝ = -⟪x, rightAssoc y a b⟫_ℝ := fun a b ↦ by
    have hdual := real_inner_secondRightAssoc_adjoint_of_duality a (leftMulCLM H b) x y
    have hlhs : secondRightAssoc a (leftMulCLM H b).toContinuousLinearMap.toLinearMap x =
        rightAssoc x a b := by
      rw [toContinuousLinearMap_leftMulCLM, toLinearMap_octSMulLeftCLM,
        secondRightAssoc_octSMulLeft, OctBimodule.midAssoc_eq_rightAssoc]
    have hrhs : secondRightAssoc a (leftMulCLM H b).adjoint.toContinuousLinearMap.toLinearMap y =
        -rightAssoc y a b := by
      rw [paraAdjoint_octSMulLeftCLM, toContinuousLinearMap_leftMulCLM,
        toLinearMap_octSMulLeftCLM, secondRightAssoc_octSMulLeft,
        OctBimodule.midAssoc_eq_rightAssoc, star_eq_two_octRe_sub b, rightAssoc_def,
        octSMulRight_sub_right, mul_sub, octSMulRight_sub_right, octSMulRight_smul_right,
        octSMulRight_one, mul_smul_comm, mul_one, octSMulRight_smul_right, rightAssoc_def]
      abel
    rw [hlhs, hrhs, inner_neg_right] at hdual
    exact hdual
  exact ⟨hstep p q, hstep q p⟩

end InvolutiveInstancesAndSpecializations

end AdjointBimoduleAndComposition

end Papers.arxiv_2512_04707
