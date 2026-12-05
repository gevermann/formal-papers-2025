module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20440.RotationalReduction3D
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Symplectic Quotient and Natural Coordinates in Three Dimensions

Subsection 2.2 (`\label{Sec:3-d}`, `main.tex` L303–332) of Bruno & Segreto (`arXiv:2511.20440`):
collinear bundle $S_3 \to B_3$ (`collinearBundle3D_isEquivariantlyTrivial`,
`constraintSurface3DEquivTrivial`), 4D embedding (`constraintSurface3D_model_finrank`,
`constraintSurface3D_isSmoothEmbedding`, `constraintSurface3D_range_mfderiv`), quotient
`symplecticQuotient3DHomeomorph`, reduced form $\tilde{\omega}_3 = f(\rho)^{-1}\, d\rho \wedge dr$
(`(2.26)`), uniqueness, kernel characterization, and spherical parametrization
`sphericalParam3D_isNaturalReductionChart` (`(2.25)`).
-/

public section
open Bundle Set
open TauCeti (SmoothForm SmoothBundleForm SmoothTwoForm SymplecticForm)
open TauCeti.Manifold (mfderiv_subtype_val tangentSpaceOpenEquiv tangentSpaceOpenEquiv_apply)
open NormedSpace (fromTangentSpace fromTangentSpace_apply fromTangentSpace_symm_apply)
open ContinuousLinearEquiv (coe_coe apply_symm_apply)
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology
namespace Papers.arxiv_2511_20440
attribute [local instance] instSO3ChartedSpace instSO3LieGroup instSO3CompactSpace
  instSO3MulActionVec3 instSO3ContMDiffSMulVec3 instSO3ContMDiffSMulPhaseProd
  instSO3MulActionConfigSpace3D instSO3ContMDiffSMulConfigSpace3D instSO3MulActionPhaseSpace3D
  instSO3ContMDiffSMulPhaseSpace3D instSO3ProperSMulPhaseSpace3D Matrix.linftyOpTopologicalSpace
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₄" => ModelWithCorners.prod 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
local notation "I₆" => 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
private noncomputable def proj3' (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
private noncomputable def projQ3 (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (proj3' i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
private noncomputable def projP3 (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (proj3' i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
@[simp] private lemma projQ3_apply (i) (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : projQ3 i v = v.1 i := rfl
@[simp] private lemma projP3_apply (i) (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : projP3 i v = v.2 i := rfl
private lemma vec3_sq_sum_ne_zero' {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := fun h0 ↦ hq <| funext fun i ↦ by
  have _ := sq_nonneg (q 0); have _ := sq_nonneg (q 1); have _ := sq_nonneg (q 2)
  fin_cases i <;> exact sq_eq_zero_iff.mp (by dsimp; linarith)
private lemma contDiff_dot3 : ContDiff ℝ ∞ (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 ⬝ᵥ y.2) := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((projQ3 0).contDiff.mul (projP3 0).contDiff).add ((projQ3 1).contDiff.mul
    (projP3 1).contDiff)).add ((projQ3 2).contDiff.mul (projP3 2).contDiff)
private lemma contDiff_sqSum3 : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) :=
  (((proj3' 0).contDiff.pow 2).add ((proj3' 1).contDiff.pow 2)).add ((proj3' 2).contDiff.pow 2)
private lemma so3_dot_smul (g : SO3) (u v : Fin 3 → ℝ) : (g • u) ⬝ᵥ (g • v) = u ⬝ᵥ v := by
  simpa [so3_smul_vec3_def] using (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec).1 g.2.1 u v
private lemma dot_smul_div_sq {q : Fin 3 → ℝ} (hq : q ≠ 0) (α : ℝ) :
    (q ⬝ᵥ (α • q)) / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) = α := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  field_simp [vec3_sq_sum_ne_zero' hq]
private lemma crossProduct_sub_smul_eq_zero {q u v : Fin 3 → ℝ} {α : ℝ}
    (h : crossProduct u (α • q) + crossProduct q v = 0) : crossProduct q (v - α • u) = 0 := by
  ext i; have hi := congr_fun h i; fin_cases i <;> simp [crossProduct] at hi ⊢ <;> linarith

/-! ### 1. Collinear line bundle $S_3 \to B_3$, equivariant trivialization, and 4D embedding -/
/-- Collinear fiber $V_q = \mathrm{span}_{\mathbb{R}}(q)$ over
$q \in B_3 = \mathbb{R}^3 \setminus \{0\}$ (`main.tex`, eq. `(2.22)`). -/
abbrev collinearFiber3D (q : configSpace3D) :
    Submodule ℝ (Bundle.Trivial configSpace3D (Fin 3 → ℝ) q) := Submodule.span ℝ {q.1}
/-- Global nowhere-vanishing section $\sigma(q) = q$ (`main.tex`, eq. `(2.23)`). -/
def collinearFrame3D (_ : Fin 1) (q : configSpace3D) :
    Bundle.Trivial configSpace3D (Fin 3 → ℝ) q := q.1
private lemma contMDiff_configSpace3D_trivialMk :
    ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (fun q : configSpace3D ↦
      (Bundle.TotalSpace.mk' (Fin 3 → ℝ) q q.1 :
        Bundle.TotalSpace (Fin 3 → ℝ) (Bundle.Trivial configSpace3D (Fin 3 → ℝ)))) :=
  fun _ ↦ (Bundle.contMDiffAt_section_iff _).mpr contMDiff_subtype_val.contMDiffAt
/-- Smooth subbundle local frame structure for `collinearFiber3D` over `configSpace3D`. -/
theorem collinearHasFrames3D : TauCeti.HasLocalContMDiffSubbundleFrames 𝓘(ℝ, Fin 3 → ℝ) ∞
    (Fin 3 → ℝ) (Fin 1) collinearFiber3D := by
  rw [TauCeti.hasLocalContMDiffSubbundleFrames_iff]; intro q; refine ⟨Set.univ, isOpen_univ,
    Set.mem_univ q, collinearFrame3D, ⟨fun _ ↦ contMDiff_configSpace3D_trivialMk.continuous
      |>.continuousOn, fun {x} _ ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          smul_eq_zero] at hc; exact hc.resolve_right ((mem_configSpace3D_iff _).mp x.2),
      fun {x} _ ↦ by simp [collinearFrame3D, Set.range_const]⟩,
    fun _ ↦ contMDiff_configSpace3D_trivialMk.contMDiffOn⟩
/-- The $SO(3)$-action preserves the collinear fiber $V_q = \mathrm{span}(q)$. -/
lemma so3_mem_collinearFiber3D (g : SO3) {q : configSpace3D} {p : Fin 3 → ℝ}
    (hp : p ∈ collinearFiber3D q) : g • p ∈ collinearFiber3D (g • q) := by
  rw [Submodule.mem_span_singleton] at hp ⊢; obtain ⟨α, rfl⟩ := hp
  exact ⟨α, by rw [so3_smul_vec3_def, Matrix.mulVec_smul, coe_so3_smul_configSpace3D]⟩
/-- Dependent `TotalSpace` equality on `collinearFiber3D` from base and vector equality. -/
lemma totalSpace_mk_collinear3D_ext {q₁ q₂ : configSpace3D} (hq : q₁ = q₂)
    {p₁ : collinearFiber3D q₁} {p₂ : collinearFiber3D q₂} (hp : (p₁ : Fin 3 → ℝ) = p₂) :
    (Bundle.TotalSpace.mk' (Fin 1 → ℝ) q₁ p₁ :
      Bundle.TotalSpace (Fin 1 → ℝ) (fun q ↦ collinearFiber3D q)) =
    Bundle.TotalSpace.mk' (Fin 1 → ℝ) q₂ p₂ := by subst hq; exact congrArg _ (Subtype.ext hp)
/-- Local $SO(3)$ action on the collinear subbundle over $B_3$. -/
local instance instMulActionSO3Collinear3D :
    MulAction SO3 (Bundle.TotalSpace (Fin 1 → ℝ) (fun q ↦ collinearFiber3D q)) where
  smul g u := Bundle.TotalSpace.mk' (Fin 1 → ℝ) (g • u.proj) ⟨g.1 *ᵥ (u.2 : Fin 3 → ℝ), by
    rw [← so3_smul_vec3_def]; exact so3_mem_collinearFiber3D g u.2.2⟩
  one_smul u := totalSpace_mk_collinear3D_ext (one_smul SO3 u.proj) (by simp)
  mul_smul g h u := totalSpace_mk_collinear3D_ext (mul_smul g h u.proj) (by
    change (g * h).1 *ᵥ (u.2 : Fin 3 → ℝ) = g.1 *ᵥ (h.1 *ᵥ (u.2 : Fin 3 → ℝ))
    simp [Matrix.mulVec_mulVec])
/-- `collinearFiber3D` is a smooth $SO(3)$-invariant vector bundle and is equivariantly trivial
via the invariant section $\sigma(q) = (q, q)$ (`main.tex`, L307–315). -/
theorem collinearBundle3D_isEquivariantlyTrivial :
    let _ := TauCeti.subbundleTopology (Fin 3 → ℝ) (F' := Fin 1 → ℝ) collinearFiber3D
    let _ := collinearHasFrames3D.fiberBundle
    IsEquivariantlyTrivialBundle SO3 𝓘(ℝ, Fin 3 → ℝ) configSpace3D (Fin 1 → ℝ)
      (fun q ↦ collinearFiber3D q) := by
  let _ := TauCeti.subbundleTopology (Fin 3 → ℝ) (F' := Fin 1 → ℝ) collinearFiber3D
  let _ := collinearHasFrames3D.fiberBundle; let _ := collinearHasFrames3D.vectorBundle
  let _ := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ) fun q ↦ collinearFiber3D q
  have _ := collinearHasFrames3D.contMDiffVectorBundle
  let T := Bundle.TotalSpace (Fin 1 → ℝ) fun q ↦ collinearFiber3D q; let IG := 𝓘(ℝ, SO3LieModel)
  have hsnd : ContMDiff (ModelWithCorners.prod I₃ 𝓘(ℝ, Fin 1 → ℝ)) I₃ ∞
      (fun u : T ↦ (u.2 : Fin 3 → ℝ)) := fun u ↦
    (Bundle.contMDiffAt_totalSpace_iff.mp (collinearHasFrames3D.contMDiff_totalSpace_inclusion u)).2
  have hsmul : ContMDiffSMul IG (ModelWithCorners.prod I₃ 𝓘(ℝ, Fin 1 → ℝ)) ∞ SO3 T := ⟨fun p ↦
    (collinearHasFrames3D.contMDiffAt_totalSpace_mk le_rfl (Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨((contMDiff_smul (I := IG) (I' := I₃) (G := SO3) (M := configSpace3D) (n := ∞)).comp
        (contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd))) p,
       ((contMDiff_smul (I := IG) (I' := I₃) (G := SO3) (M := Fin 3 → ℝ) (n := ∞)).comp
        (contMDiff_fst.prodMk (hsnd.comp contMDiff_snd))) p⟩)
      fun q ↦ so3_mem_collinearFiber3D q.1 q.2.2.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ totalSpace_mk_collinear3D_ext rfl rfl)⟩
  have hInv : IsInvariantVectorBundle SO3 IG I₃ configSpace3D (Fin 1 → ℝ)
      (fun q ↦ collinearFiber3D q) := ⟨fun _ _ ↦ rfl, fun g _ ↦ ⟨⟨⟨fun v ↦
    ⟨g.1 *ᵥ (v : Fin 3 → ℝ), by rw [← so3_smul_vec3_def]; exact so3_mem_collinearFiber3D g v.2⟩,
    fun _ _ ↦ Subtype.ext (by simp [Matrix.mulVec_add])⟩,
    fun _ _ ↦ Subtype.ext (by simp [Matrix.mulVec_smul])⟩, fun _ ↦ rfl⟩⟩
  refine isEquivariantlyTrivialBundle_of_invariantGlobalFrame (Pi.basisFun ℝ (Fin 1)) hInv
    ⟨fun _ q ↦ ⟨q.1, Submodule.subset_span (Set.mem_singleton q.1)⟩,
      ⟨fun {q} _ ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          smul_eq_zero] at hc; exact hc.resolve_right fun h0 ↦
            ((mem_configSpace3D_iff _).mp q.2) (congrArg Subtype.val h0),
      fun {q} _ v _ ↦ by
        obtain ⟨α, _⟩ := Submodule.mem_span_singleton.mp v.2
        rw [Set.range_unique, Submodule.mem_span_singleton]; exact ⟨α, Subtype.ext (by simpa)⟩,
      fun _ ↦ ContMDiff.contMDiffOn fun q ↦ collinearHasFrames3D.contMDiffAt_totalSpace_mk le_rfl
        (contMDiff_configSpace3D_trivialMk q) fun _ ↦ Submodule.subset_span (by simp)⟩,
      fun _ ↦ (isInvariantSection_iff _).mpr fun _ _ ↦
        totalSpace_mk_collinear3D_ext rfl (by simp)⟩
/-- Smooth embedding of the collinear subbundle total space into the trivial bundle over $B_3$. -/
theorem collinearBundle3D_totalSpace_isSmoothEmbedding :
    let _ := TauCeti.subbundleTopology (Fin 3 → ℝ) (F' := Fin 1 → ℝ) collinearFiber3D
    let _ := collinearHasFrames3D.fiberBundle; let _ := collinearHasFrames3D.vectorBundle
    let _ := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ) fun q ↦ collinearFiber3D q
    have _ := collinearHasFrames3D.contMDiffVectorBundle
    Manifold.IsSmoothEmbedding (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ))
      (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
      (fun u : Bundle.TotalSpace (Fin 1 → ℝ) (fun q ↦ collinearFiber3D q) ↦
        (⟨u.proj, u.2⟩ : Bundle.TotalSpace (Fin 3 → ℝ)
          (Bundle.Trivial configSpace3D (Fin 3 → ℝ)))) :=
  let _ := TauCeti.subbundleTopology (Fin 3 → ℝ) (F' := Fin 1 → ℝ) collinearFiber3D
  let _ := collinearHasFrames3D.fiberBundle; let _ := collinearHasFrames3D.vectorBundle
  let _ := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ) fun q ↦ collinearFiber3D q
  have _ := collinearHasFrames3D.contMDiffVectorBundle
  TauCeti.isSmoothEmbedding_totalSpace_subbundle
    collinearHasFrames3D.contMDiff_totalSpace_inclusion
/-- Constraint surface $S_3 = \mu^{-1}(0) \subset \mathcal{M}_3$ (`main.tex`, eq. `(2.22)`). -/
noncomputable abbrev constraintSurface3D (f_mom : (Fin 3 → ℝ) → ℝ) : Set phaseSpace3D :=
  maggioreMomentMap3D f_mom ⁻¹' {0}
/-- Membership characterization for `constraintSurface3D f_mom` as $\mu(x) = 0$. -/
lemma mem_constraintSurface3D_iff (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    x ∈ constraintSurface3D f_mom ↔ maggioreMomentMap3D f_mom x = 0 := Iff.rfl
/-- Collinearity characterization $\mu(q, p) = 0 \iff p \in \mathrm{span}_{\mathbb{R}}(q)$
(`main.tex`, eq. `(2.22)`). -/
theorem mem_constraintSurface3D_iff_collinear {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    (x : phaseSpace3D) : x ∈ constraintSurface3D f_mom ↔ x.1.2 ∈ Submodule.span ℝ {x.1.1} := by
  rw [mem_constraintSurface3D_iff, maggioreMomentMap3D_eq_zero_iff, maggioreJ3D_eq_zero_iff hf0,
    crossProduct_eq_zero_iff_exists_smul ((mem_phaseSpace3D_iff _).mp x.2),
    Submodule.mem_span_singleton]; exact exists_congr fun _ ↦ eq_comm
/-- Scalar collinearity $\mu(q, p) = 0 \iff \exists \alpha \in \mathbb{R},\; p = \alpha q$. -/
theorem mem_constraintSurface3D_iff_exists_smul {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (x : phaseSpace3D) :
    x ∈ constraintSurface3D f_mom ↔ ∃ α : ℝ, x.1.2 = α • x.1.1 := by
  rw [mem_constraintSurface3D_iff_collinear hf0, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm
/-- Induced $SO(3)$-action on $S_3 = \mu^{-1}(0)$ for rotationally invariant `f_mom`. -/
noncomputable def smulConstraintSurface3D {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    (g : SO3) (x : constraintSurface3D f_mom) : constraintSurface3D f_mom :=
  ⟨g • x.1, (mem_constraintSurface3D_iff _ _).mpr <| (maggioreMomentMap3D_eq_zero_iff _ _).mpr <|
    by rw [coe_so3_smul_phaseSpace3D, maggioreJ3D_so3_equivariant hf_inv,
      (maggioreMomentMap3D_eq_zero_iff _ _).mp x.2, Matrix.mulVec_zero]⟩
@[simp] lemma smulConstraintSurface3D_val {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) (g : SO3)
    (x : constraintSurface3D f_mom) : (smulConstraintSurface3D hf_inv g x).1 = g • x.1 := by rfl
/-- Induced `MulAction SO3 (constraintSurface3D f_mom)` when `f_mom` is $SO(3)$-invariant. -/
@[instance_reducible] noncomputable def mulActionConstraintSurface3D {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    MulAction SO3 (constraintSurface3D f_mom) where
  smul := smulConstraintSurface3D hf_inv
  one_smul x := Subtype.ext (one_smul SO3 x.1); mul_smul g h x := Subtype.ext (mul_smul g h x.1)
private noncomputable def phaseEmbedFromTrivial (y : configSpace3D × ℝ) : phaseSpace3D :=
  ⟨(y.1.1, y.2 • y.1.1), (mem_phaseSpace3D_iff _).mpr ((mem_configSpace3D_iff _).mp y.1.2)⟩
private noncomputable def phaseLeftRetract (x : phaseSpace3D) : configSpace3D × ℝ :=
  (⟨x.1.1, (mem_configSpace3D_iff _).mpr ((mem_phaseSpace3D_iff _).mp x.2)⟩,
    (x.1.1 ⬝ᵥ x.1.2) / (x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2))
private lemma contMDiff_phaseEmbedFromTrivial : ContMDiff I₄ I₆ ∞ phaseEmbedFromTrivial :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff phaseSpace3D _).mp <| (contMDiff_subtype_val.comp
    contMDiff_fst).prodMk_space (contMDiff_snd.smul (contMDiff_subtype_val.comp contMDiff_fst))
private lemma contMDiff_phaseLeftRetract : ContMDiff I₆ I₄ ∞ phaseLeftRetract := by
  have hq : ContMDiff I₆ I₃ ∞ (fun x : phaseSpace3D ↦ x.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_subtype_val
  refine ((Manifold.IsSmoothEmbedding.of_opens (I := I₃) (n := ∞)
    configSpace3D).contMDiff_iff_comp.mpr hq).prodMk (((contDiff_dot3.contMDiff.comp
    contMDiff_subtype_val).mul fun x ↦ (contDiffAt_id.inv (vec3_sq_sum_ne_zero'
    ((mem_phaseSpace3D_iff _).mp x.2))).contMDiffAt.comp x
    (contDiff_sqSum3.contMDiff.comp hq x)).congr fun _ ↦ (div_eq_mul_inv _ _).symm)
/-- Global homeomorphism $S_3 \simeqₜ B_3 \times \mathbb{R}$ (`main.tex`, eq. `(2.22)`). -/
noncomputable def constraintSurface3DHomeomorph {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) : constraintSurface3D f_mom ≃ₜ (configSpace3D × ℝ) where
  toFun x := phaseLeftRetract x.1
  invFun y := ⟨phaseEmbedFromTrivial y,
    (mem_constraintSurface3D_iff_exists_smul hf0 _).mpr ⟨y.2, rfl⟩⟩
  left_inv x := Subtype.ext <| Subtype.ext <| Prod.ext rfl <| by
    obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
    change ((x.1.1.1 ⬝ᵥ x.1.1.2) / (x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2 + x.1.1.1 2 ^ 2)) •
      x.1.1.1 = x.1.1.2; rw [hp, dot_smul_div_sq ((mem_phaseSpace3D_iff _).mp x.1.2)]
  right_inv y := Prod.ext (Subtype.ext rfl)
    (dot_smul_div_sq ((mem_configSpace3D_iff _).mp y.1.2) y.2)
  continuous_toFun := contMDiff_phaseLeftRetract.continuous.comp continuous_subtype_val
  continuous_invFun := contMDiff_phaseEmbedFromTrivial.continuous.subtype_mk _
/-- 4-dimensional smooth charted-space structure on $S_3 = \mu^{-1}(0)$ pulled back from
$B_3 \times \mathbb{R}$ (`main.tex` L303). -/
@[instance_reducible] noncomputable def constraintSurface3DChartedSpace {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) :
    ChartedSpace (ModelProd (Fin 3 → ℝ) ℝ) (constraintSurface3D f_mom) :=
  (constraintSurface3DHomeomorph hf0).pullbackChartedSpace
/-- Smooth 4-manifold structure on $S_3 = \mu^{-1}(0)$. -/
theorem constraintSurface3D_isManifold {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0) :
    let _ := constraintSurface3DChartedSpace hf0
    IsManifold (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) ∞ (constraintSurface3D f_mom) :=
  (constraintSurface3DHomeomorph hf0).pullback_isManifold I₄ ∞
/-- Dimension $4$ of the constraint manifold $S_3$ (`main.tex`, L303). -/
theorem constraintSurface3D_model_finrank : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = 4 := by
  simp [Module.finrank_prod]
/-- $SO(3)$-equivariant diffeomorphism $S_3 \simeq^\infty B_3 \times \mathbb{R}$ induced by the
invariant section $\sigma(q) = (q, q)$ (`main.tex`, eqs. `(2.22)`–`(2.23)`). -/
noncomputable def constraintSurface3DEquivTrivial {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) : let _ := constraintSurface3DChartedSpace hf0
    constraintSurface3D f_mom ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ),
      𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)⟯ (configSpace3D × ℝ) :=
  (constraintSurface3DHomeomorph hf0).pullbackDiffeomorph I₄ ∞
@[simp] lemma constraintSurface3DEquivTrivial_apply {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) :
    constraintSurface3DEquivTrivial hf0 x =
      (⟨x.1.1.1, (mem_configSpace3D_iff _).mpr ((mem_phaseSpace3D_iff _).mp x.1.2)⟩,
        (x.1.1.1 ⬝ᵥ x.1.1.2) / (x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2 + x.1.1.1 2 ^ 2)) := by
  rw [constraintSurface3DEquivTrivial, Homeomorph.coe_pullbackDiffeomorph]; rfl
/-- Equivariance of `constraintSurface3DEquivTrivial` under $SO(3)$ (`main.tex`, L314). -/
theorem constraintSurface3DEquivTrivial_smul {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    (g : SO3) (x : constraintSurface3D f_mom) :
    constraintSurface3DEquivTrivial hf0 (smulConstraintSurface3D hf_inv g x) =
      (g • (constraintSurface3DEquivTrivial hf0 x).1,
        (constraintSurface3DEquivTrivial hf0 x).2) := by
  simp only [constraintSurface3DEquivTrivial_apply, smulConstraintSurface3D_val,
    coe_so3_smul_phaseSpace3D]; refine Prod.ext (Subtype.ext (by simp)) ?_
  have h1 := so3_dot_smul g x.1.1.1 x.1.1.2; have h2 := so3_dot_smul g x.1.1.1 x.1.1.1
  simp only [so3_smul_vec3_def] at h1
  simp only [dotProduct, Fin.sum_univ_three, ← sq, so3_smul_vec3_def] at h2; rw [h1, h2]
private lemma phaseEmbedFromTrivial_equiv {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    (x : constraintSurface3D f_mom) :
    phaseEmbedFromTrivial (constraintSurface3DEquivTrivial hf0 x) = x.1 := by
  rw [constraintSurface3DEquivTrivial, Homeomorph.coe_pullbackDiffeomorph]
  exact congrArg Subtype.val ((constraintSurface3DHomeomorph hf0).left_inv x)
/-- $S_3 = \mu^{-1}(0)$ is a smoothly embedded 4-dimensional submanifold of $\mathcal{M}_3$
(`main.tex`, L303). -/
theorem constraintSurface3D_isSmoothEmbedding {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0) :
    let _ := constraintSurface3DChartedSpace hf0
    Manifold.IsSmoothEmbedding (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞
      (Subtype.val : constraintSurface3D f_mom → phaseSpace3D) := by
  let _ := constraintSurface3DChartedSpace hf0; have _ := constraintSurface3D_isManifold hf0
  rw [show (Subtype.val : constraintSurface3D f_mom → phaseSpace3D) =
      phaseEmbedFromTrivial ∘ constraintSurface3DEquivTrivial hf0 from
    funext fun x ↦ (phaseEmbedFromTrivial_equiv hf0 x).symm]
  exact TauCeti.isSmoothEmbedding_comp_diffeomorph (constraintSurface3DEquivTrivial hf0)
    (contMDiff_phaseEmbedFromTrivial.isSmoothEmbedding_of_leftInverse (by simp : (1 : ℕ∞ω) ≤ ∞)
      (contMDiff_phaseLeftRetract.of_le (by simp)) fun y ↦
        Prod.ext (Subtype.ext rfl) (dot_smul_div_sq ((mem_configSpace3D_iff _).mp y.1.2) y.2))
private lemma hasFDerivAt_maggioreJ3D_at_zero {f_mom : (Fin 3 → ℝ) → ℝ} {q p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f_mom p) (hf0 : f_mom p ≠ 0) (hcp : crossProduct q p = 0)
    (i : Fin 3) : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ maggioreJ3D f_mom y i)
      ((f_mom p)⁻¹ • (∑ j : Fin 3, ∑ k : Fin 3, ((leviCivita3 i j k * p k) • projQ3 j +
        (leviCivita3 i j k * q j) • projP3 k))) (q, p) := by
  have hcross : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 i j k * y.1 j * y.2 k) (∑ j : Fin 3, ∑ k : Fin 3,
      ((leviCivita3 i j k * p k) • projQ3 j + (leviCivita3 i j k * q j) • projP3 k)) (q, p) :=
    (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ((projQ3 j).hasFDerivAt.const_mul
      (leviCivita3 i j k)).fun_mul (projP3 k).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp [projQ3_apply, projP3_apply, Fin.sum_univ_three]; ring)
  have hcp_i := congr_fun (leviCivita3_cross_eq_crossProduct q p) i; rw [hcp] at hcp_i
  exact ((((hasDerivAt_inv hf0).comp_hasFDerivAt (q, p) (hf.hasFDerivAt.comp (q, p)
    (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)).mul hcross).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by rw [maggioreJ3D_def]; rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [hcp_i])
private lemma mem_ker_maggioreJ3D_iff {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) (u : TangentSpace I₆ x.1) :
    let q := x.1.1.1; let p := x.1.1.2
    let du := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1 u)
    (mfderiv I₆ I₃ (maggioreJOnPhase3D f_mom) x.1 u = 0) ↔
      crossProduct du.1 p + crossProduct q du.2 = 0 := by
  intro q p du; have hcp := (maggioreJ3D_eq_zero_iff hf0 x.1.1).mp
    ((maggioreMomentMap3D_eq_zero_iff f_mom x.1).mp x.2)
  have hm : mfderiv I₆ I₃ (maggioreJOnPhase3D f_mom) x.1 u =
      fderiv ℝ (maggioreJ3D f_mom) x.1.1 du := by
    rw [show maggioreJOnPhase3D f_mom = maggioreJ3D f_mom ∘ Subtype.val from funext fun y ↦
        maggioreJOnPhase3D_apply f_mom y, mfderiv_comp_apply x.1
        ((contDiff_maggioreJ3D hf hf0).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) u,
      mfderiv_subtype_val, coe_coe, mfderiv_eq_fderiv]; rfl
  have hcomp (i : Fin 3) : fderiv ℝ (maggioreJ3D f_mom) x.1.1 du i =
      (f_mom p)⁻¹ * (crossProduct du.1 p + crossProduct q du.2) i := by
    rw [fderiv_pi (φ := fun j y ↦ maggioreJ3D f_mom y j) fun j ↦
      ((contDiff_pi.mp (contDiff_maggioreJ3D hf hf0) j).differentiable (by simp) x.1.1),
      ContinuousLinearMap.pi_apply,
      (hasFDerivAt_maggioreJ3D_at_zero (hf.differentiable (by simp) p) (hf0 p) hcp i).fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, projQ3_apply,
      projP3_apply, smul_eq_mul, Pi.add_apply]
    congr 1; fin_cases i <;> simp [Fin.sum_univ_three, leviCivita3_def, crossProduct] <;> ring
  rw [hm, funext hcomp]; change (f_mom p)⁻¹ • (crossProduct du.1 p + crossProduct q du.2) =
    (0 : Fin 3 → ℝ) ↔ _; rw [smul_eq_zero, or_iff_right (inv_ne_zero (hf0 p))]
private lemma mfderiv_phaseEmbedFromTrivial_apply (y : configSpace3D × ℝ)
    (w : TangentSpace I₄ y) :
    fromTangentSpace (phaseEmbedFromTrivial y).1 (tangentSpaceOpenEquiv (phaseEmbedFromTrivial y)
      (mfderiv I₄ I₆ phaseEmbedFromTrivial y w)) = (w.1, y.2 • w.1 + w.2 • y.1.1) := by
  let f : configSpace3D × ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun z ↦ (z.1.1, z.2 • z.1.1)
  have hval := (contMDiff_subtype_val (I := I₆) (n := ∞) (U := phaseSpace3D)).mdifferentiableAt
    (x := phaseEmbedFromTrivial y) (by simp)
  have hφ := contMDiff_phaseEmbedFromTrivial.mdifferentiableAt (x := y) (by simp)
  have hc := mfderiv_comp_apply y hval hφ w; rw [mfderiv_subtype_val, coe_coe] at hc
  rw [← hc, show Subtype.val ∘ phaseEmbedFromTrivial = f from rfl]
  change fromTangentSpace (f y) ((mfderiv I₄ I₆ f y) w) = _
  rw [fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply f y w]
  have hp := (show MDifferentiableAt I₄ I₆ f y from hval.comp y hφ).mvfderiv_prod_eq_add_apply w
  have h1 (v₁ : TangentSpace I₃ y.1) : mvfderiv I₃ (fun q : configSpace3D ↦ f (q, y.2)) y.1 v₁ =
      ((show Fin 3 → ℝ from v₁), y.2 • (show Fin 3 → ℝ from v₁)) := by
    have hg₁ : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q, y.2 • q)) ((ContinuousLinearMap.id ℝ _).prod
        (y.2 • ContinuousLinearMap.id ℝ _)) y.1.1 :=
      (hasFDerivAt_id _).prodMk ((hasFDerivAt_id _).const_smul y.2)
    rw [mvfderiv_apply_eq_mfderiv_apply, show (fun q : configSpace3D ↦ f (q, y.2)) =
        (fun q : Fin 3 → ℝ ↦ (q, y.2 • q)) ∘ Subtype.val from rfl, mfderiv_comp_apply y.1
        hg₁.differentiableAt.mdifferentiableAt
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_subtype_val,
      coe_coe, tangentSpaceOpenEquiv_apply, mfderiv_eq_fderiv, hg₁.fderiv]; rfl
  have h2 (v₂ : TangentSpace 𝓘(ℝ) y.2) : mvfderiv 𝓘(ℝ) (fun α : ℝ ↦ f (y.1, α)) y.2 v₂ =
      (0, (show ℝ from v₂) • y.1.1) := by
    have hg₂ : HasFDerivAt (fun α : ℝ ↦ f (y.1, α)) ((0 : ℝ →L[ℝ] (Fin 3 → ℝ)).prod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight y.1.1)) y.2 := (hasFDerivAt_const (𝕜 := ℝ)
      y.1.1 y.2).prodMk ((hasFDerivAt_id (𝕜 := ℝ) y.2).smul_const y.1.1)
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hg₂.fderiv]; rfl
  exact hp.trans ((congrArg₂ (· + ·) (h1 w.1) (h2 w.2)).trans (Prod.ext (add_zero _) rfl))
/-- Exact tangent-space characterization $T_x S_3 = \ker(d_x J)$ at every $x \in S_3$. -/
theorem constraintSurface3D_range_mfderiv {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) :
    let _ := constraintSurface3DChartedSpace hf0
    LinearMap.range (mfderiv (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (Subtype.val : constraintSurface3D f_mom → phaseSpace3D) x).toLinearMap =
      (mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ)
        (maggioreJOnPhase3D f_mom) x.1).ker := by
  let _ := constraintSurface3DChartedSpace hf0; have _ := constraintSurface3D_isManifold hf0
  ext u; refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [← hv, LinearMap.mem_ker]
    have hm : mfderiv I₄ I₃ (maggioreJOnPhase3D f_mom ∘ Subtype.val) x v = 0 := by
      rw [show (maggioreJOnPhase3D f_mom ∘ (Subtype.val : constraintSurface3D f_mom →
          phaseSpace3D)) = fun _ ↦ (0 : Fin 3 → ℝ) from funext fun z ↦
        (maggioreJOnPhase3D_apply f_mom z.1).trans
          ((maggioreMomentMap3D_eq_zero_iff f_mom z.1).mp z.2), mfderiv_const]; rfl
    rwa [mfderiv_comp x (((show maggioreJOnPhase3D f_mom = maggioreJ3D f_mom ∘ Subtype.val from
        funext fun y ↦ maggioreJOnPhase3D_apply f_mom y) ▸ (contDiff_maggioreJ3D hf
        hf0).contMDiff.comp contMDiff_subtype_val).mdifferentiableAt (by simp))
      ((constraintSurface3D_isSmoothEmbedding hf0).contMDiff.mdifferentiableAt (by simp))] at hm
  · set q := x.1.1.1
    obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
    let du := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1 u)
    obtain ⟨dα, hdα⟩ := (crossProduct_eq_zero_iff_exists_smul ((mem_phaseSpace3D_iff _).mp x.1.2)
      (du.2 - α • du.1)).mp (crossProduct_sub_smul_eq_zero (hp ▸
      (mem_ker_maggioreJ3D_iff hf hf0 x u).mp (LinearMap.mem_ker.mp hu)))
    let Φ := constraintSurface3DEquivTrivial hf0
    have hΦx : Φ x = (⟨q, (mem_configSpace3D_iff _).mpr ((mem_phaseSpace3D_iff _).mp x.1.2)⟩,
        α) := Prod.ext (Subtype.ext (by rw [constraintSurface3DEquivTrivial_apply])) (by
      rw [constraintSurface3DEquivTrivial_apply]; change (q ⬝ᵥ x.1.1.2) / _ = α
      rw [hp, dot_smul_div_sq ((mem_phaseSpace3D_iff _).mp x.1.2)])
    let w : TangentSpace I₄ (Φ x) := (du.1, dα)
    refine ⟨(Φ.symm_apply_apply x) ▸ mfderiv I₄ I₄ Φ.symm (Φ x) w, ?_⟩
    have hv_gen : ∀ (y : constraintSurface3D f_mom) (hy : Φ.symm (Φ x) = y), mfderiv I₄ I₄ Φ y
        (hy ▸ mfderiv I₄ I₄ Φ.symm (Φ x) w) = w := by
      rintro y rfl; rw [← mfderiv_comp_apply (Φ x) (Φ.contMDiff.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)),
        show (⇑Φ ∘ ⇑Φ.symm) = id from funext Φ.apply_symm_apply, mfderiv_id]; rfl
    change mfderiv I₄ I₆ Subtype.val x _ = u
    rw [show (Subtype.val : constraintSurface3D f_mom → phaseSpace3D) = phaseEmbedFromTrivial ∘ Φ
        from funext fun z ↦ (phaseEmbedFromTrivial_equiv hf0 z).symm, mfderiv_comp_apply x
        (contMDiff_phaseEmbedFromTrivial.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)), hv_gen x (Φ.symm_apply_apply x)]
    apply (tangentSpaceOpenEquiv (𝕜 := ℝ) x.1).injective
    apply (fromTangentSpace (𝕜 := ℝ) x.1.1).injective
    have hdu2 : α • du.1 + dα • q = du.2 := by rw [← hdα]; abel
    refine Eq.trans ?_ ((mfderiv_phaseEmbedFromTrivial_apply (Φ x) w).trans ((by rw [hΦx] :
      (w.1, (Φ x).2 • w.1 + w.2 • (Φ x).1.1) = (du.1, α • du.1 + dα • q)).trans
      (Prod.ext rfl hdu2)))
    rw [phaseEmbedFromTrivial_equiv hf0 x]

/-! ### 2. Orbit quotient $\mathcal{M}_3 \sslash SO(3) \simeq \mathbb{R}_+ \times \mathbb{R}$ -/
/-- Reduced quotient manifold $\mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.24)`). -/
def reducedPhaseSpace3D : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{y : ℝ × ℝ | 0 < y.1}, isOpen_lt continuous_const continuous_fst⟩
@[simp] lemma mem_reducedPhaseSpace3D (y : ℝ × ℝ) : y ∈ reducedPhaseSpace3D ↔ 0 < y.1 := Iff.rfl
/-- Ambient radial-momentum projection $(q, p) \mapsto (\|q\|, \langle q, p \rangle / \|q\|)$. -/
noncomputable def reducedProjAmbient3D (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ × ℝ :=
  (euclidNorm3 x.1, (x.1 ⬝ᵥ x.2) / euclidNorm3 x.1)
/-- Smooth quotient projection $\pi : S_3 \to \mathbb{R}_+ \times \mathbb{R}$
(`main.tex`, L315–326). -/
noncomputable def reducedProj3D (f_mom : (Fin 3 → ℝ) → ℝ) (x : constraintSurface3D f_mom) :
    reducedPhaseSpace3D :=
  ⟨reducedProjAmbient3D x.1.1, (euclidNorm3_pos_iff _).mpr ((mem_phaseSpace3D_iff _).mp x.1.2)⟩
/-- $SO(3)$-invariance of the quotient projection `reducedProj3D`. -/
lemma reducedProj3D_smul {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    (g : SO3) (x : constraintSurface3D f_mom) :
    reducedProj3D f_mom (smulConstraintSurface3D hf_inv g x) = reducedProj3D f_mom x := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change euclidNorm3 ((g • x.1 : phaseSpace3D).1.1) = euclidNorm3 x.1.1.1
    rw [coe_so3_smul_phaseSpace3D, so3_euclidNorm3_mulVec]
  · change ((g • x.1 : phaseSpace3D).1.1 ⬝ᵥ (g • x.1 : phaseSpace3D).1.2) /
      euclidNorm3 ((g • x.1 : phaseSpace3D).1.1) = _
    rw [coe_so3_smul_phaseSpace3D, so3_euclidNorm3_mulVec, ← so3_smul_vec3_def g x.1.1.1,
      ← so3_smul_vec3_def g x.1.1.2, so3_dot_smul]; rfl
private lemma contDiffAt_euclidNorm3 {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ euclidNorm3 v := by
  rw [show euclidNorm3 = fun q ↦ √(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) from funext fun q ↦
    (Real.sqrt_sq (euclidNorm3_nonneg q)).symm.trans (congrArg Real.sqrt (euclidNorm3_sq q))]
  exact contDiff_sqSum3.contDiffAt.sqrt (vec3_sq_sum_ne_zero' hv)
private lemma contDiffAt_reducedProjAmbient3D {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ reducedProjAmbient3D x :=
  have hr := (contDiffAt_euclidNorm3 hx).comp x contDiff_fst.contDiffAt
  hr.prodMk (contDiff_dot3.contDiffAt.div hr ((euclidNorm3_pos_iff _).mpr hx).ne')
/-- Smoothness of `reducedProj3D` on `constraintSurface3D`. -/
theorem contMDiff_reducedProj3D {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0) :
    let _ := constraintSurface3DChartedSpace hf0
    ContMDiff (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (reducedProj3D f_mom) := by
  intro _; have _ := constraintSurface3D_isManifold hf0
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff reducedPhaseSpace3D _).mp fun x ↦ ?_
  change ContMDiffAt I₄ I₂ ∞ (reducedProjAmbient3D ∘ fun z : constraintSurface3D f_mom ↦ z.1.1) x
  exact (contDiffAt_reducedProjAmbient3D ((mem_phaseSpace3D_iff _).mp x.1.2)).contMDiffAt.comp x
    (contMDiff_subtype_val.comp (constraintSurface3D_isSmoothEmbedding hf0).contMDiff).contMDiffAt
/-- Smooth global section $(r, \rho) \mapsto (r e_3, \rho e_3)$ of
$\pi : S_3 \to \mathbb{R}_+ \times \mathbb{R}$. -/
noncomputable def reducedSection3D (f_mom : (Fin 3 → ℝ) → ℝ) (hf0 : ∀ p, f_mom p ≠ 0)
    (y : reducedPhaseSpace3D) : constraintSurface3D f_mom :=
  have hy : 0 < y.1.1 := (mem_reducedPhaseSpace3D _).mp y.2
  ⟨⟨(y.1.1 • (Pi.single 2 1 : Fin 3 → ℝ), y.1.2 • (Pi.single 2 1 : Fin 3 → ℝ)),
    (mem_phaseSpace3D_iff _).mpr fun h0 ↦ hy.ne' (by simpa using congr_fun h0 2)⟩,
    (mem_constraintSurface3D_iff_exists_smul hf0 _).mpr
      ⟨y.1.2 / y.1.1, by simp [smul_smul, div_mul_cancel₀ _ hy.ne']⟩⟩
/-- Right-inverse identity `reducedProj3D f_mom (reducedSection3D f_mom hf0 y) = y`. -/
lemma reducedProj3D_reducedSection3D (f_mom : (Fin 3 → ℝ) → ℝ) (hf0 : ∀ p, f_mom p ≠ 0)
    (y : reducedPhaseSpace3D) : reducedProj3D f_mom (reducedSection3D f_mom hf0 y) = y := by
  have hy : 0 < y.1.1 := (mem_reducedPhaseSpace3D _).mp y.2
  have hr : euclidNorm3 (y.1.1 • (Pi.single 2 1 : Fin 3 → ℝ)) = y.1.1 :=
    (sq_eq_sq₀ (euclidNorm3_nonneg _) hy.le).mp (by rw [euclidNorm3_sq]; simp)
  refine Subtype.ext (Prod.ext hr ?_)
  simp only [reducedProj3D, reducedProjAmbient3D, reducedSection3D, hr, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num; exact mul_div_cancel_left₀ _ hy.ne'
private lemma dot_collinear_div_norm {q p : Fin 3 → ℝ} (hq : q ≠ 0) {α : ℝ} (hp : p = α • q) :
    (q ⬝ᵥ p) / euclidNorm3 q = α * euclidNorm3 q := by
  have hr_ne := ((euclidNorm3_pos_iff _).mpr hq).ne'
  rw [hp, show q ⬝ᵥ (α • q) = α * euclidNorm3 q ^ 2 by
    simp [dotProduct, Fin.sum_univ_three, euclidNorm3_sq]; ring]; field_simp [hr_ne]
/-- Every point of $S_3$ lies in the $SO(3)$-orbit of
`reducedSection3D f_mom hf0 (reducedProj3D f_mom x)`. -/
lemma exists_smul_eq_reducedSection3D {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    (x : constraintSurface3D f_mom) : ∃ g : SO3, smulConstraintSurface3D hf_inv g x =
      reducedSection3D f_mom hf0 (reducedProj3D f_mom x) := by
  have hq : x.1.1.1 ≠ 0 := (mem_phaseSpace3D_iff _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  obtain ⟨h, hh⟩ := exists_so3_smul_eq_norm_e3 hq; refine ⟨h, Subtype.ext (Subtype.ext ?_)⟩
  rw [smulConstraintSurface3D_val, coe_so3_smul_phaseSpace3D]; refine Prod.ext hh ?_
  change h.1 *ᵥ x.1.1.2 = ((x.1.1.1 ⬝ᵥ x.1.1.2) / euclidNorm3 x.1.1.1) •
    (Pi.single 2 1 : Fin 3 → ℝ)
  rw [dot_collinear_div_norm hq hp, hp, Matrix.mulVec_smul, hh, smul_smul]
/-- Homeomorphism $\mathcal{M}_3 \sslash SO(3) = S_3 / SO(3) \simeq
\mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.24)`). -/
noncomputable def symplecticQuotient3DHomeomorph {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    let _ := mulActionConstraintSurface3D hf_inv
    Quotient (MulAction.orbitRel SO3 (constraintSurface3D f_mom)) ≃ₜ reducedPhaseSpace3D :=
  let _ := mulActionConstraintSurface3D hf_inv; let _ := constraintSurface3DChartedSpace hf0
  have _ := constraintSurface3D_isManifold hf0
  { toFun := Quotient.lift (reducedProj3D f_mom) fun _ b ⟨g, hg⟩ ↦
      hg ▸ reducedProj3D_smul hf_inv g b
    invFun := fun y ↦ Quotient.mk _ (reducedSection3D f_mom hf0 y)
    left_inv := Quotient.ind fun x ↦
      have ⟨g, hg⟩ := exists_smul_eq_reducedSection3D hf0 hf_inv x; Quotient.sound ⟨g, hg⟩
    right_inv := reducedProj3D_reducedSection3D f_mom hf0
    continuous_toFun := (contMDiff_reducedProj3D hf0).continuous.quotient_lift _
    continuous_invFun := continuous_quotient_mk'.comp <| (((continuous_fst.comp
      continuous_subtype_val).smul continuous_const).prodMk ((continuous_snd.comp
      continuous_subtype_val).smul continuous_const)).subtype_mk _ |>.subtype_mk _ }

/-! ### 3. Reduced symplectic form $\tilde{\omega}_3 = f(\rho)^{-1} d\rho \wedge dr$ -/
private noncomputable def reducedCanonBilin3D : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun u w ↦ -(u.1 * w.2) + u.2 * w.1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
private noncomputable def reducedInvFn3D (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) : C^∞⟮I₂, ℝ × ℝ; ℝ⟯ :=
  ⟨fun y ↦ (f_mom ![0, 0, y.2])⁻¹, ((hf.comp ((funext fun y ↦ by ext i; fin_cases i <;> simp :
    (fun y : ℝ × ℝ ↦ (![0, 0, y.2] : Fin 3 → ℝ)) = fun y ↦ y.2 • Pi.single 2 1) ▸
    contDiff_snd.smul contDiff_const)).inv fun _ ↦ hf0 _).contMDiff⟩
/-- Ambient reduced two-form $\tilde{\omega}_3 = f(\rho)^{-1}\, d\rho \wedge dr$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def reducedAmbientTwoForm3D (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  SmoothForm.funSMulₗ (reducedInvFn3D f_mom hf hf0)
    (SmoothTwoForm.const reducedCanonBilin3D.toContinuousBilinearMap)
/-- Pointwise evaluation of `reducedAmbientTwoForm3D`. -/
theorem reducedAmbientTwoForm3D_eval₂ (f_mom : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) (y : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    SmoothBundleForm.eval₂ (reducedAmbientTwoForm3D f_mom hf hf0) y v w =
      (f_mom ![0, 0, y.2])⁻¹ * (v.2 * w.1 - v.1 * w.2) := by
  rw [reducedAmbientTwoForm3D, SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ]; dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply,
    SmoothTwoForm.const_apply _ (fun _ ↦ by simp [reducedCanonBilin3D]; ring) y v w]
  change (f_mom ![0, 0, y.2])⁻¹ * (-(v.1 * w.2) + v.2 * w.1) = _; ring
/-- Closedness of `reducedAmbientTwoForm3D` on $\mathbb{R} \times \mathbb{R}$. -/
theorem reducedAmbientTwoForm3D_isClosed (f_mom : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) : (reducedAmbientTwoForm3D f_mom hf hf0).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simp [Module.finrank_prod]) _
/-- Reduced symplectic form $\tilde{\omega}_3 = f(\rho)^{-1}\, d\rho \wedge dr$ on
$\mathcal{M}_3 \sslash SO(3) \simeq \mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.26)`). -/
noncomputable def reducedMaggioreTwoForm3D (f_mom : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) reducedPhaseSpace3D :=
  SmoothForm.mpullback (Subtype.val : reducedPhaseSpace3D → ℝ × ℝ)
    contMDiff_subtype_val (reducedAmbientTwoForm3D f_mom hf hf0)
/-- Pointwise evaluation of `reducedMaggioreTwoForm3D`. -/
theorem reducedMaggioreTwoForm3D_eval₂ (f_mom : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) (y : reducedPhaseSpace3D) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    SmoothBundleForm.eval₂ (reducedMaggioreTwoForm3D f_mom hf hf0) y v w =
      (f_mom ![0, 0, y.1.2])⁻¹ * (v.2 * w.1 - v.1 * w.2) := by
  rw [reducedMaggioreTwoForm3D, SmoothForm.eval₂_mpullback, reducedAmbientTwoForm3D_eval₂,
    mfderiv_subtype_val, coe_coe, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
/-- Closedness of `reducedMaggioreTwoForm3D`. -/
theorem reducedMaggioreTwoForm3D_isClosed (f_mom : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) : (reducedMaggioreTwoForm3D f_mom hf hf0).IsClosed :=
  (reducedAmbientTwoForm3D_isClosed f_mom hf hf0).mpullback _ _
/-- Symplecticity of `reducedMaggioreTwoForm3D` on `reducedPhaseSpace3D`. -/
theorem reducedMaggioreTwoForm3D_isSymplectic (f_mom : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) : (reducedMaggioreTwoForm3D f_mom hf hf0).IsSymplectic := by
  refine ⟨reducedMaggioreTwoForm3D_isClosed f_mom hf hf0, ?_⟩
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro y v hv
  let w₀ : TangentSpace I₂ y := (0, 1); let w₁ : TangentSpace I₂ y := (1, 0)
  have h1 := hv w₀; have h2 := hv w₁; rw [reducedMaggioreTwoForm3D_eval₂] at h1 h2
  exact Prod.ext (by simpa [w₀, hf0 _] using h1 : (v : ℝ × ℝ).1 = 0)
    (by simpa [w₁, hf0 _] using h2 : (v : ℝ × ℝ).2 = 0)
private lemma hasFDerivAt_reducedProjAmbient3D {q p : Fin 3 → ℝ} (hq : q ≠ 0) {α : ℝ}
    (hp : p = α • q) : HasFDerivAt reducedProjAmbient3D
      ((∑ i : Fin 3, (q i / euclidNorm3 q) • projQ3 i).prod
        (∑ i : Fin 3, (q i / euclidNorm3 q) • projP3 i)) (q, p) := by
  set r := euclidNorm3 q; have hr_ne := ((euclidNorm3_pos_iff _).mpr hq).ne'
  have hr2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = r ^ 2 := (euclidNorm3_sq q).symm
  have hsum : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2)
      ((2 * q 0) • projQ3 0 + (2 * q 1) • projQ3 1 + (2 * q 2) • projQ3 2) (q, p) :=
    ((((projQ3 0).hasFDerivAt.pow 2).add ((projQ3 1).hasFDerivAt.pow 2)).add
      ((projQ3 2).hasFDerivAt.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hr_der : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ euclidNorm3 y.1)
      (∑ i : Fin 3, (q i / r) • projQ3 i) (q, p) :=
    ((hsum.sqrt (hr2 ▸ pow_ne_zero 2 hr_ne)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ (Real.sqrt_sq (euclidNorm3_nonneg _)).symm.trans (congrArg Real.sqrt
        (euclidNorm3_sq y.1)))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp only [smul_apply, add_apply, projQ3_apply, smul_eq_mul, Fin.sum_univ_three, hr2]
      rw [Real.sqrt_sq ((euclidNorm3_pos_iff _).mpr hq).le]; dsimp only [r]; field_simp [hr_ne])
  have hdot : HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 ⬝ᵥ y.2)
      (∑ i : Fin 3, (p i • projQ3 i + q i • projP3 i)) (q, p) := (HasFDerivAt.fun_sum fun i _ ↦
    (projQ3 i).hasFDerivAt.fun_mul (projP3 i).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext
      fun _ ↦ by simp [projQ3_apply, projP3_apply, Fin.sum_univ_three]; ring)
  refine hr_der.prodMk ((hdot.mul ((hasDerivAt_inv hr_ne).comp_hasFDerivAt (q, p) hr_der))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
    |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, projQ3_apply,
        projP3_apply, hp, Pi.smul_apply, dotProduct, Fin.sum_univ_three]
      change (q 0 * (α * q 0) + q 1 * (α * q 1) + q 2 * (α * q 2)) * (-(r ^ 2)⁻¹ * _) +
        r⁻¹ * _ = _; field_simp [hr_ne]; rw [hr2]; field_simp [hr_ne]; ring))
private lemma mfderiv_reducedProj3D_apply {f_mom : (Fin 3 → ℝ) → ℝ} (hf0 : ∀ p, f_mom p ≠ 0)
    (x : constraintSurface3D f_mom) : let _ := constraintSurface3DChartedSpace hf0
    ∀ (u : TangentSpace I₄ x), let q := x.1.1.1
    let du := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1 (mfderiv I₄ I₆ Subtype.val x u))
    mfderiv I₄ I₂ (reducedProj3D f_mom) x u =
      ((q ⬝ᵥ du.1) / euclidNorm3 q, (q ⬝ᵥ du.2) / euclidNorm3 q) := by
  intro _ u q du; have _ := constraintSurface3D_isManifold hf0
  have hq : q ≠ 0 := (mem_phaseSpace3D_iff _).mp x.1.2
  obtain ⟨_, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  have hamb := (contDiffAt_reducedProjAmbient3D hq).contMDiffAt.mdifferentiableAt (by simp)
  have hval := (contMDiff_subtype_val (I := I₆) (U := phaseSpace3D) (n := ∞)).mdifferentiableAt
    (x := x.1) (by simp)
  have hc1 := mfderiv_comp_apply x ((contMDiff_subtype_val (I := I₂) (U := reducedPhaseSpace3D)
      (n := ∞)).mdifferentiableAt (x := reducedProj3D f_mom x) (by simp))
    ((contMDiff_reducedProj3D hf0).mdifferentiableAt (by simp)) u
  rw [mfderiv_subtype_val, coe_coe, show (Subtype.val : reducedPhaseSpace3D → ℝ × ℝ) ∘
      reducedProj3D f_mom = (reducedProjAmbient3D ∘ Subtype.val) ∘ Subtype.val from rfl,
    mfderiv_comp_apply x (hamb.comp x.1 hval) ((constraintSurface3D_isSmoothEmbedding
      hf0).contMDiff.mdifferentiableAt (by simp)) u, mfderiv_comp_apply x.1 hamb hval _,
    mfderiv_subtype_val, coe_coe, mfderiv_eq_fderiv,
    (hasFDerivAt_reducedProjAmbient3D hq hp).fderiv] at hc1
  refine (tangentSpaceOpenEquiv_apply (I := I₂) (reducedProj3D f_mom x) _).symm.trans ?_
  rw [← hc1]; simp only [ContinuousLinearMap.comp_apply, coe_coe, fromTangentSpace_symm_apply,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, projQ3_apply, projP3_apply,
    smul_eq_mul, dotProduct, Fin.sum_univ_three]; exact Prod.ext (by ring) (by ring)
/-- Pullback compatibility $\pi^* \tilde{\omega}_3 = \iota_{S_3}^* \omega_3$ on
$S_3 = \mu^{-1}(0)$ (`main.tex`, L326–329). -/
theorem pullback_reducedMaggioreTwoForm3D {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    let _ := constraintSurface3DChartedSpace hf0; have _ := constraintSurface3D_isManifold hf0
    SmoothForm.mpullback (reducedProj3D f_mom) (contMDiff_reducedProj3D hf0)
        (reducedMaggioreTwoForm3D f_mom hf hf0) =
      SmoothForm.mpullback (Subtype.val : constraintSurface3D f_mom → phaseSpace3D)
        (constraintSurface3D_isSmoothEmbedding hf0).contMDiff
        (maggioreTwoForm3D a_mom f_mom ha hf hf0) := by
  intro _ _; apply SmoothBundleForm.ext_eval₂; intro x v w; rw [SmoothForm.eval₂_mpullback,
    SmoothForm.eval₂_mpullback, reducedMaggioreTwoForm3D_eval₂, maggioreTwoForm3D_eval₂]
  set q := x.1.1.1; set p := x.1.1.2; have hq : q ≠ 0 := (mem_phaseSpace3D_iff _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  let toVec (u : TangentSpace I₄ x) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1 (mfderiv I₄ I₆ Subtype.val x u))
  have hcol (u : TangentSpace I₄ x) : ∃ β : ℝ, (toVec u).2 = α • (toVec u).1 + β • q := by
    obtain ⟨β, hβ⟩ := (crossProduct_eq_zero_iff_exists_smul hq ((toVec u).2 - α • (toVec u).1)).mp
      (crossProduct_sub_smul_eq_zero (hp ▸ (mem_ker_maggioreJ3D_iff hf hf0 x _).mp
        ((constraintSurface3D_range_mfderiv hf hf0 x).le ⟨u, rfl⟩)))
    exact ⟨β, by rw [← hβ]; abel⟩
  have hfrho : f_mom x.1.1.2 = f_mom ![0, 0, (q ⬝ᵥ x.1.1.2) / euclidNorm3 q] := by
    obtain ⟨h, hh⟩ := exists_so3_smul_eq_norm_e3 hq
    rw [dot_collinear_div_norm hq hp, ← hf_inv h x.1.1.2, hp, Matrix.mulVec_smul, hh]
    congr 1; ext i; fin_cases i <;> simp
  obtain ⟨_, hv2⟩ := hcol v; obtain ⟨_, hw2⟩ := hcol w
  rw [mfderiv_reducedProj3D_apply hf0 x v, mfderiv_reducedProj3D_apply hf0 x w,
    show (reducedProj3D f_mom x).1.2 = (q ⬝ᵥ p) / euclidNorm3 q from rfl, ← hfrho]
  simp only [gupBilinForm_apply, maggioreL3D_apply, (maggioreMomentMap3D_eq_zero_iff f_mom
    x.1).mp x.2, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hr_ne : euclidNorm3 x.1.1.1 ≠ 0 := ((euclidNorm3_pos_iff _).mpr hq).ne'
  rw [hv2, hw2]; dsimp only [q, p, toVec]
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hr_ne, hf0 x.1.1.2]; rw [euclidNorm3_sq x.1.1.1]; ring
/-- Surjectivity of $d\pi_x$ at every point $x \in S_3$ (`main.tex`, L318–326). -/
theorem surjective_mfderiv_reducedProj3D {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom)
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) :
    let _ := constraintSurface3DChartedSpace hf0; Function.Surjective
      (mfderiv (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) (reducedProj3D f_mom) x) := by
  intro _; have _ := constraintSurface3D_isManifold hf0; set q := x.1.1.1; set p := x.1.1.2
  have hq : q ≠ 0 := (mem_phaseSpace3D_iff _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  have hlift (w0 : (Fin 3 → ℝ) × (Fin 3 → ℝ))
      (hw0 : crossProduct w0.1 p + crossProduct q w0.2 = 0) :
      ∃ v : TangentSpace I₄ x, mfderiv I₄ I₂ (reducedProj3D f_mom) x v =
        (((q ⬝ᵥ w0.1) / euclidNorm3 q, (q ⬝ᵥ w0.2) / euclidNorm3 q) :
          TangentSpace I₂ (reducedProj3D f_mom x)) := by
    let u₀ : TangentSpace I₆ x.1 :=
      (tangentSpaceOpenEquiv x.1).symm ((fromTangentSpace x.1.1).symm w0)
    have hmem : u₀ ∈ (mfderiv I₆ I₃ (maggioreJOnPhase3D f_mom) x.1).ker := by
      refine (mem_ker_maggioreJ3D_iff hf hf0 x u₀).mpr ?_; dsimp only [u₀]
      rwa [apply_symm_apply, apply_symm_apply]
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I₄ x, mfderiv I₄ I₆ Subtype.val x v = u₀ :=
      (constraintSurface3D_range_mfderiv hf hf0 x).ge hmem
    exact ⟨v, by rw [mfderiv_reducedProj3D_apply hf0 x v, hv]
                 dsimp only [u₀]; rw [apply_symm_apply, apply_symm_apply]⟩
  obtain ⟨v₁, hv₁⟩ := hlift (q, 0)
    (by dsimp; rw [(crossProduct_eq_zero_iff_exists_smul hq p).mpr ⟨α, hp⟩, map_zero, add_zero])
  obtain ⟨v₂, hv₂⟩ := hlift (0, q) (by ext i; fin_cases i <;> simp [crossProduct] <;> ring)
  have hr_ne := ((euclidNorm3_pos_iff _).mpr hq).ne'
  have hnorm : (q ⬝ᵥ q) / euclidNorm3 q = euclidNorm3 q := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq, ← euclidNorm3_sq]
    rw [sq, mul_div_cancel_right₀ _ hr_ne]
  simp only [dotProduct_zero, zero_div, hnorm] at hv₁ hv₂; intro y; let y' : ℝ × ℝ := y
  refine ⟨(y'.1 / euclidNorm3 q) • v₁ + (y'.2 / euclidNorm3 q) • v₂, ?_⟩
  rw [map_add, map_smul, map_smul, hv₁, hv₂]; change ((y'.1 / euclidNorm3 q) •
    ((euclidNorm3 q, 0) : ℝ × ℝ) + (y'.2 / euclidNorm3 q) • ((0, euclidNorm3 q) : ℝ × ℝ)) = y'
  exact Prod.ext (by simp [div_mul_cancel₀ _ hr_ne]) (by simp [div_mul_cancel₀ _ hr_ne])
/-- **Uniqueness of the reduced symplectic form** $\tilde{\omega}_3$ via pullback along $\pi$. -/
theorem reducedMaggioreTwoForm3D_unique {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    {η : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) reducedPhaseSpace3D}
    (hη : let _ := constraintSurface3DChartedSpace hf0
      have _ := constraintSurface3D_isManifold hf0
      SmoothForm.mpullback (reducedProj3D f_mom) (contMDiff_reducedProj3D hf0) η =
      SmoothForm.mpullback (Subtype.val : constraintSurface3D f_mom → phaseSpace3D)
        (constraintSurface3D_isSmoothEmbedding hf0).contMDiff
        (maggioreTwoForm3D a_mom f_mom ha hf hf0)) :
    η = reducedMaggioreTwoForm3D f_mom hf hf0 := by
  let _ := constraintSurface3DChartedSpace hf0; have _ := constraintSurface3D_isManifold hf0
  apply SmoothBundleForm.ext_eval₂; intro y v w; let x := reducedSection3D f_mom hf0 y
  revert v w; rw [← reducedProj3D_reducedSection3D f_mom hf0 y]; intro v' w'
  obtain ⟨v, hv⟩ := surjective_mfderiv_reducedProj3D hf hf0 x v'
  obtain ⟨w, hw⟩ := surjective_mfderiv_reducedProj3D hf hf0 x w'
  have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ x v w)
    (hη.trans (pullback_reducedMaggioreTwoForm3D ha hf hf0 hf_inv).symm)
  rwa [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hv, hw] at hpt
/-- Null-space characterization of $\iota_{S_3}^* \omega_3$: its kernel equals $\ker(d\pi_x)$
everywhere on $S_3$. -/
theorem pullback_maggioreTwoForm3D_ker_eq {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    let _ := constraintSurface3DChartedSpace hf0; have _ := constraintSurface3D_isManifold hf0
    let ιS := (Subtype.val : constraintSurface3D f_mom → phaseSpace3D)
    (SmoothForm.mpullback ιS (constraintSurface3D_isSmoothEmbedding hf0).contMDiff
        (maggioreTwoForm3D a_mom f_mom ha hf hf0)).IsClosed ∧
      ∀ x : constraintSurface3D f_mom, LinearMap.ker ((SmoothForm.mpullback ιS
          (constraintSurface3D_isSmoothEmbedding hf0).contMDiff
          (maggioreTwoForm3D a_mom f_mom ha hf hf0)).bilinFormAt x) =
        (mfderiv (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) (reducedProj3D f_mom) x).ker := by
  intro _ _; exact (SmoothTwoForm.isSymplectic_iff_of_mpullback_eq (contMDiff_reducedProj3D hf0)
    (fun y ↦ ⟨reducedSection3D f_mom hf0 y, reducedProj3D_reducedSection3D f_mom hf0 y⟩)
    (surjective_mfderiv_reducedProj3D hf hf0) (pullback_reducedMaggioreTwoForm3D ha hf hf0
    hf_inv)).mp (reducedMaggioreTwoForm3D_isSymplectic f_mom hf hf0)

/-! ### 4. Spherical parametrization `(2.25)` and `IsNaturalReductionChart` -/
/-- Spherical parametrization of the 3D constraint surface $S_3$ (`main.tex`, eq. `(2.25)`):
$q = r (\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)$,
$p = \rho (\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)$. -/
noncomputable def sphericalParam3D (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let u := ![Real.sin t.2.1 * Real.cos t.2.2, Real.sin t.2.1 * Real.sin t.2.2, Real.cos t.2.1]
  (t.1.1 0 • u, t.1.2 0 • u)
/-- Every spherical parameter point lands in the zero locus $J = 0$. -/
theorem sphericalParam3D_mem_zero (f_mom : (Fin 3 → ℝ) → ℝ)
    (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ)) : maggioreJ3D f_mom (sphericalParam3D t) = 0 := by
  ext i; simp only [Pi.zero_apply, maggioreJ3D_eq_inv_smul_crossProduct, Pi.smul_apply,
    smul_eq_mul, mul_eq_zero]
  right; fin_cases i <;> simp [sphericalParam3D, crossProduct] <;> ring
/-- Parameter domain $\{(r, \rho, \theta, \phi) \mid r > 0\}$ for `sphericalParam3D`. -/
def sphericalDomain3D : TopologicalSpace.Opens (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ)) :=
  ⟨{t | 0 < t.1.1 0}, isOpen_lt continuous_const ((continuous_apply 0).comp
    (continuous_fst.comp continuous_fst))⟩
private lemma sphericalParam3D_unit_sq (θ φ : ℝ) :
    (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2 = 1 := by
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ
private lemma sphericalParam3D_fst_sq_sum (t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ)) :
    (sphericalParam3D t).1 0 ^ 2 + (sphericalParam3D t).1 1 ^ 2 + (sphericalParam3D t).1 2 ^ 2 =
      t.1.1 0 ^ 2 := by
  dsimp [sphericalParam3D]; linear_combination t.1.1 0 ^ 2 * sphericalParam3D_unit_sq t.2.1 t.2.2
private lemma sphericalParam3D_proj (t : sphericalDomain3D) :
    euclidNorm3 (sphericalParam3D t.1).1 = t.1.1.1 0 ∧
      ((sphericalParam3D t.1).1 ⬝ᵥ (sphericalParam3D t.1).2) / t.1.1.1 0 = t.1.1.2 0 := by
  refine ⟨(sq_eq_sq₀ (euclidNorm3_nonneg _) t.2.le).mp
    (by rw [euclidNorm3_sq, sphericalParam3D_fst_sq_sum]), ?_⟩
  rw [show (sphericalParam3D t.1).1 ⬝ᵥ (sphericalParam3D t.1).2 = t.1.1.1 0 * t.1.1.2 0 from by
    simp only [dotProduct, Fin.sum_univ_three]; dsimp [sphericalParam3D]
    linear_combination t.1.1.1 0 * t.1.1.2 0 * sphericalParam3D_unit_sq t.1.2.1 t.1.2.2,
    mul_div_cancel_left₀ _ t.2.ne']
/-- Spherical parametrization lifted to $\mathcal{M}_3$ (`phaseSpace3D`). -/
noncomputable def sphericalParamOnPhaseSpace3D (t : sphericalDomain3D) : phaseSpace3D :=
  ⟨sphericalParam3D t.1, (mem_phaseSpace3D_iff _).mpr fun h0 ↦ t.2.ne' (sq_eq_zero_iff.mp <| by
    have hn := sphericalParam3D_fst_sq_sum t.1; simp [congr_fun h0] at hn; exact hn.symm)⟩
/-- Global chart map $(r, \rho) \mapsto (![r], ![ρ])$ on `reducedPhaseSpace3D`. -/
def reducedGlobalChart3D (y : (⊤ : TopologicalSpace.Opens reducedPhaseSpace3D)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![y.1.1.1], ![y.1.1.2])
private lemma mfderiv_reducedGlobalChart3D
    (y : (⊤ : TopologicalSpace.Opens reducedPhaseSpace3D)) (u : TangentSpace I₂ y) :
    fromTangentSpace (reducedGlobalChart3D y)
      (mfderiv I₂ 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) reducedGlobalChart3D y u) =
      (![(u : ℝ × ℝ).1], ![(u : ℝ × ℝ).2]) := by
  let L : (ℝ × ℝ) →L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := ((ContinuousLinearMap.fst ℝ ℝ
    ℝ).smulRight (fun _ ↦ 1)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fun _ ↦ 1))
  have hcomp : reducedGlobalChart3D = L ∘ ((Subtype.val : reducedPhaseSpace3D → ℝ × ℝ) ∘
      Subtype.val) := funext fun z ↦ Prod.ext (funext fun i ↦ by fin_cases i; simp [L,
    reducedGlobalChart3D]) (funext fun i ↦ by fin_cases i; simp [L, reducedGlobalChart3D])
  have hd := (contMDiff_subtype_val (I := I₂) (n := ∞)).mdifferentiableAt (x := y) (by simp)
  have hd' := (contMDiff_subtype_val (I := I₂) (n := ∞)).mdifferentiableAt (x := y.1) (by simp)
  rw [hcomp, mfderiv_comp_apply y L.differentiableAt.mdifferentiableAt (hd'.comp y hd) u,
    mfderiv_comp_apply y hd' hd u, mfderiv_subtype_val, mfderiv_subtype_val, coe_coe, coe_coe,
    mfderiv_eq_fderiv, L.fderiv, fromTangentSpace_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply]
  exact Prod.ext (funext fun i ↦ by fin_cases i; exact mul_one _)
    (funext fun i ↦ by fin_cases i; exact mul_one _)
private lemma contDiff_sphericalParam3D : ContDiff ℝ ∞ sphericalParam3D := by
  have hu : ContDiff ℝ ∞ (fun t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ) ↦
      ![Real.sin t.2.1 * Real.cos t.2.2, Real.sin t.2.1 * Real.sin t.2.2,
        Real.cos t.2.1]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul
        (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))
    · exact (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul
        (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd))
    · exact Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd)
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact ((p0.contDiff.comp (contDiff_fst.comp contDiff_fst)).smul hu).prodMk
    ((p0.contDiff.comp (contDiff_snd.comp contDiff_fst)).smul hu)
private lemma isLocalDiffeomorph_reducedGlobalChart3D :
    IsLocalDiffeomorph I₂ 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ reducedGlobalChart3D := by
  let e : (ℝ × ℝ) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hchart : reducedGlobalChart3D =
      ⇑e ∘ (Subtype.val ∘ (Subtype.val : _ → reducedPhaseSpace3D)) :=
    funext fun y ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
      (funext fun i ↦ by fin_cases i; rfl)
  rw [hchart, isLocalDiffeomorph_iff]; intro y
  exact ((isLocalDiffeomorph_iff.mp TauCeti.isLocalDiffeomorph_subtype_val y).comp I₂ (ℝ × ℝ)
    (isLocalDiffeomorph_iff.mp TauCeti.isLocalDiffeomorph_subtype_val _)).comp
      𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ))
      (isLocalDiffeomorph_iff.mp e.toDiffeomorph.isLocalDiffeomorph _)
private lemma injective_reducedGlobalChart3D : Function.Injective reducedGlobalChart3D := by
  intro y₁ y₂ h
  exact Subtype.ext (Subtype.ext (Prod.ext (congrFun (Prod.mk.inj h).1 0)
    (congrFun (Prod.mk.inj h).2 0)))
private lemma sphericalParam3D_surj_on_constraintSurface {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) :
    ∃ t : sphericalDomain3D, sphericalParamOnPhaseSpace3D t = x.1 := by
  set q := x.1.1.1; set p := x.1.1.2
  have hq : q ≠ 0 := (mem_phaseSpace3D_iff _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  set r := euclidNorm3 q
  have hr : 0 < r := (euclidNorm3_pos_iff _).mpr hq
  set θ := Real.arccos (q 2 / r)
  set z : ℂ := ⟨q 0, q 1⟩
  set φ := z.arg
  have hq2_le : q 2 ^ 2 ≤ r ^ 2 := by
    rw [euclidNorm3_sq]; linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hq2_bd : -1 ≤ q 2 / r ∧ q 2 / r ≤ 1 := by
    have h := abs_le_of_sq_le_sq' hq2_le hr.le
    exact ⟨(le_div_iff₀ hr).mpr (by linarith [h.1]), (div_le_iff₀ hr).mpr (by linarith [h.2])⟩
  have hcosθ : Real.cos θ = q 2 / r := Real.cos_arccos hq2_bd.1 hq2_bd.2
  have hsinθ : Real.sin θ = ‖z‖ / r := by
    rw [Real.sin_arccos, Complex.norm_eq_sqrt_sq_add_sq]
    have h1 : 1 - (q 2 / r) ^ 2 = (q 0 ^ 2 + q 1 ^ 2) / r ^ 2 := by
      have hr2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = r ^ 2 := (euclidNorm3_sq q).symm
      field_simp [hr.ne']; linarith
    rw [h1, Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hr.le]
  have h0 : Real.sin θ * Real.cos φ = q 0 / r := by
    by_cases hz : z = 0
    · have hq0 : q 0 = 0 := congrArg Complex.re hz
      simp [hsinθ, hz, hq0]
    · rw [hsinθ, Complex.cos_arg hz, show z.re = q 0 from rfl]
      field_simp [norm_ne_zero_iff.mpr hz, hr.ne']
  have h1 : Real.sin θ * Real.sin φ = q 1 / r := by
    by_cases hz : z = 0
    · have hq1 : q 1 = 0 := congrArg Complex.im hz
      simp [hsinθ, hz, hq1]
    · rw [hsinθ, Complex.sin_arg, show z.im = q 1 from rfl]
      field_simp [norm_ne_zero_iff.mpr hz, hr.ne']
  let u : Fin 3 → ℝ :=
    ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
  have hu : r • u = q := by
    ext i; fin_cases i
    · simp [u, h0, mul_div_cancel₀ _ hr.ne']
    · simp [u, h1, mul_div_cancel₀ _ hr.ne']
    · simp [u, hcosθ, mul_div_cancel₀ _ hr.ne']
  refine ⟨⟨((![r], ![α * r]), (θ, φ)), hr⟩, Subtype.ext (Prod.ext hu ?_)⟩
  change (α * r) • u = p
  rw [mul_smul, hu]; exact hp.symm
/-- The global chart `(r, ρ)` on $\mathcal{M}_3 \sslash SO(3) \simeq \mathbb{R}_+ \times
\mathbb{R}$ induced by `sphericalParam3D` is a **natural reduction chart**
(`IsNaturalReductionChart`, `main.tex`, L154–156 and 318–329). -/
theorem sphericalParam3D_isNaturalReductionChart {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    let _ := constraintSurface3DChartedSpace hf0
    IsNaturalReductionChart (I := 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))) (I_Q := 𝓘(ℝ, ℝ × ℝ))
      (I_Θ := 𝓘(ℝ, ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (ℝ × ℝ)))
      (Subtype.val : phaseSpace3D → (Fin 3 → ℝ) × (Fin 3 → ℝ))
      (maggioreMomentMap3D f_mom) (reducedProj3D f_mom) (maggioreTwoForm3D a_mom f_mom ha hf hf0)
      (reducedMaggioreTwoForm3D f_mom hf hf0) (⊤ : TopologicalSpace.Opens reducedPhaseSpace3D)
      reducedGlobalChart3D sphericalParamOnPhaseSpace3D (fun t : sphericalDomain3D ↦ t.1.1) := by
  intro _; have _ := constraintSurface3D_isManifold hf0
  have hEmbS := constraintSurface3D_isSmoothEmbedding hf0
  have hparam : ContMDiff _ I₆ ∞ sphericalParamOnPhaseSpace3D :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff phaseSpace3D _).mp
      (contDiff_sphericalParam3D.contMDiff.comp contMDiff_subtype_val)
  refine
    { param_mem_zero := fun t ↦ by simp [sphericalParamOnPhaseSpace3D,
        maggioreMomentMap3D_eq_zero_iff, sphericalParam3D_mem_zero]
      proj_mem_domain := fun _ ↦ trivial
      chartX_comp_proj := fun t ↦ by
        obtain ⟨hr, hρ⟩ := sphericalParam3D_proj t; simp only [reducedGlobalChart3D,
          reducedProj3D, reducedProjAmbient3D, sphericalParamOnPhaseSpace3D]
        exact Prod.ext (funext fun i ↦ by fin_cases i; exact hr)
          (funext fun i ↦ by fin_cases i; rw [hr, hρ]; rfl)
      coord_isLocalDiffeomorph := TauCeti.isLocalDiffeomorph_subtype_val
      chartX_isLocalDiffeomorph := isLocalDiffeomorph_reducedGlobalChart3D
      chartX_injective := injective_reducedGlobalChart3D
      param_contMDiff := hparam
      πparam_contMDiff := (contMDiff_reducedProj3D hf0).comp (hEmbS.contMDiff_iff_comp.mpr hparam)
      surj_on_domain := fun y ↦ by
        have hy : 0 < y.1.1.1 := (mem_reducedPhaseSpace3D _).mp y.1.2
        obtain ⟨hr, hρ⟩ := sphericalParam3D_proj ⟨((![y.1.1.1], ![y.1.1.2]), (0, 0)), hy⟩
        refine ⟨⟨((![y.1.1.1], ![y.1.1.2]), (0, 0)), hy⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp only [reducedProj3D, reducedProjAmbient3D, sphericalParamOnPhaseSpace3D]
        exact Prod.ext hr (by rw [hr, hρ]; rfl)
      param_surj_on_domain := fun x _ ↦ sphericalParam3D_surj_on_constraintSurface hf0 x
      pullback_compat := by
        let g : sphericalDomain3D → constraintSurface3D f_mom := fun t ↦
          ⟨sphericalParamOnPhaseSpace3D t, by simp [sphericalParamOnPhaseSpace3D,
            maggioreMomentMap3D_eq_zero_iff, sphericalParam3D_mem_zero]⟩
        have hg : ContMDiff _ I₄ ∞ g := hEmbS.contMDiff_iff_comp.mpr hparam
        apply SmoothBundleForm.ext_eval₂; intro t v w
        have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ (SmoothForm.mpullback g hg φ) t v w)
          (pullback_reducedMaggioreTwoForm3D ha hf hf0 hf_inv)
        simp only [SmoothForm.eval₂_mpullback] at hpt ⊢; simp_rw [← mfderiv_comp_apply t
          ((contMDiff_reducedProj3D hf0).mdifferentiableAt (by simp)) (hg.mdifferentiableAt
          (by simp)), ← mfderiv_comp_apply t (hEmbS.contMDiff.mdifferentiableAt (by simp))
          (hg.mdifferentiableAt (by simp))] at hpt; exact hpt.symm
      darboux_preserved := fun hdarb ↦ by
        have hf_rho (ρ : ℝ) : f_mom ![0, 0, ρ] = 1 := by
          let x₀ : phaseSpace3D := ⟨(![0, 0, 1], ![0, 0, ρ]), (mem_phaseSpace3D_iff _).mpr
            fun h ↦ by simpa using congr_fun h 2⟩
          let v₀ : TangentSpace I₆ x₀ := (![0, 0, 1], 0)
          let w₀ : TangentSpace I₆ x₀ := (0, ![0, 0, 1])
          have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ x₀ v₀ w₀) hdarb
          erw [SmoothForm.eval₂_mpullback] at hpt
          rw [maggioreTwoForm3D_eval₂, SymplecticForm.fromTangentSpace_constSmooth_apply,
            gupLinearSymplecticForm_apply, mfderiv_subtype_val, coe_coe, fromTangentSpace_apply,
            fromTangentSpace_apply, tangentSpaceOpenEquiv_apply,
            tangentSpaceOpenEquiv_apply] at hpt
          simp only [gupBilinForm_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, inv_one, one_pow, mul_zero, zero_mul, add_zero,
            zero_add, x₀, v₀, w₀] at hpt
          rw [show (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 from rfl] at hpt
          exact inv_eq_one.mp (neg_inj.mp (by linarith))
        apply SmoothBundleForm.ext_eval₂; intro y v w; rw [SmoothForm.eval₂_mpullback,
          SmoothForm.eval₂_mpullback, reducedMaggioreTwoForm3D_eval₂,
          SymplecticForm.fromTangentSpace_constSmooth_apply, gupLinearSymplecticForm_apply,
          mfderiv_reducedGlobalChart3D, mfderiv_reducedGlobalChart3D, hf_rho y.1.1.2]
        simp [gupBilinForm_apply]; ring }
end Papers.arxiv_2511_20440
end
