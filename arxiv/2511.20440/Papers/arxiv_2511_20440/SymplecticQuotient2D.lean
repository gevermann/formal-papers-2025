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

public import Papers.arxiv_2511_20440.RotationalReduction2D
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Symplectic Quotient and Natural Coordinates in Two Dimensions

Subsection 2.1 (`\label{Sec:2-d}`, `main.tex` L214–259) of Bruno & Segreto (`arXiv:2511.20440`):
collinear bundle $S_2 \to B_2$ (`collinearBundle2D_isEquivariantlyTrivial`,
`constraintSurface2DEquivTrivial`), quotient `symplecticQuotient2DHomeomorph`, naive-norm
obstructions, signed-norm charts `signedNormChart1`/`2`, reduced form $\tilde{\omega}_2 =
-f(\rho)^{-1}\,dr \wedge d\rho$, uniqueness, and `polarParam2D_isNaturalReductionChart`.
-/

public section

open Bundle Set
open TauCeti (SmoothForm SmoothBundleForm SmoothTwoForm SymplecticForm)
open TauCeti.Manifold (mfderiv_subtype_val tangentSpaceOpenEquiv tangentSpaceOpenEquiv_apply)
open NormedSpace (fromTangentSpace fromTangentSpace_apply fromTangentSpace_symm_apply)
open ContinuousLinearEquiv (coe_coe apply_symm_apply)
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2511_20440
attribute [local instance] instChartedSpaceSO2 instIsManifoldSO2 instLieGroupSO2
  instLieGroupMinSO2 instMulActionSO2Vec instMulActionSO2Config instMulActionSO2Phase
  instContMDiffSMulSO2Vec instContMDiffSMulSO2Prod instContMDiffSMulSO2Config
  instContMDiffSMulSO2Phase instProperSMulSO2Phase instLieRingReal instLieAlgebraReal
local notation "SO2" => Matrix.specialOrthogonalGroup (Fin 2) ℝ
private noncomputable def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
private noncomputable def projQ (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (proj2 i).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
private noncomputable def projP (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (proj2 i).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
@[simp] private lemma proj2_apply (i : Fin 2) (v : Fin 2 → ℝ) : proj2 i v = v i := rfl
@[simp] private lemma projQ_apply (i) (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : projQ i v = v.1 i := rfl
@[simp] private lemma projP_apply (i) (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : projP i v = v.2 i := rfl
private lemma vec2_ne_zero_sq_sum {q : Fin 2 → ℝ} (hq : q ≠ 0) : q 0 ^ 2 + q 1 ^ 2 ≠ 0 :=
  fun h0 ↦ let h := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
  hq (by ext i; fin_cases i <;> simp [sq_eq_zero_iff.mp h.1, sq_eq_zero_iff.mp h.2])
private lemma so2_dot_smul (g : SO2) (u v : Fin 2 → ℝ) :
    (g • u) 0 * (g • v) 0 + (g • u) 1 * (g • v) 1 = u 0 * v 0 + u 1 * v 1 := by
  have hg := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  simp only [so2_smul_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hg.1,
    show g.1 1 0 = -g.1 0 1 by linarith [hg.2.1]]
  linear_combination (u 0 * v 0 + u 1 * v 1) * hg.2.2

/-! ### 1. Collinear line bundle $S_2 \to B_2$ and equivariant trivialization -/

/-- Fiber $V_q = \mathrm{span}_{\mathbb{R}}(q)$ over $q \in \mathbb{R}^2 \setminus \{0\}$
(`main.tex`, eq. `(2.11)`). -/
abbrev collinearFiber2D (q : configSpace2D) :
    Submodule ℝ (Bundle.Trivial configSpace2D (Fin 2 → ℝ) q) := Submodule.span ℝ {q.1}
/-- Global nowhere-vanishing section $\sigma(q) = q$ (`main.tex`, lines 218–223). -/
def collinearFrame2D (_ : Fin 1) (q : configSpace2D) :
    Bundle.Trivial configSpace2D (Fin 2 → ℝ) q := q.1
private lemma contMDiff_configSpace2D_trivialMk :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) ∞
      (fun q : configSpace2D ↦ (Bundle.TotalSpace.mk' (Fin 2 → ℝ) q q.1 :
        Bundle.TotalSpace (Fin 2 → ℝ) (Bundle.Trivial configSpace2D (Fin 2 → ℝ)))) :=
  fun _ ↦ (Bundle.contMDiffAt_section_iff _).mpr contMDiff_subtype_val.contMDiffAt
/-- Smooth subbundle local frame structure for `collinearFiber2D` over `configSpace2D`. -/
theorem collinearHasFrames2D :
    TauCeti.HasLocalContMDiffSubbundleFrames 𝓘(ℝ, Fin 2 → ℝ) ∞ (Fin 2 → ℝ) (Fin 1)
      collinearFiber2D := by
  rw [TauCeti.hasLocalContMDiffSubbundleFrames_iff]; intro q
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ q, collinearFrame2D, ⟨fun _ ↦
    contMDiff_configSpace2D_trivialMk.continuous.continuousOn, fun {x} _ ↦
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_eq_zero] at hc; exact hc.resolve_right ((mem_configSpace2D _).mp x.2),
    fun {x} _ ↦ by simp [collinearFrame2D, Set.range_const]⟩,
    fun _ ↦ contMDiff_configSpace2D_trivialMk.contMDiffOn⟩
/-- The $SO(2)$-action preserves the collinear fiber $V_q = \mathrm{span}(q)$. -/
lemma so2_mem_collinearFiber2D (g : SO2) {q : configSpace2D} {p : Fin 2 → ℝ}
    (hp : p ∈ collinearFiber2D q) : g • p ∈ collinearFiber2D (g • q) := by
  rw [Submodule.mem_span_singleton] at hp ⊢; obtain ⟨α, rfl⟩ := hp
  exact ⟨α, by ext i; simp [so2_smul_vec, Matrix.mulVec_smul]⟩
/-- Dependent `TotalSpace` equality on `collinearFiber2D` from base and vector equality. -/
lemma totalSpace_mk_collinear_ext {q₁ q₂ : configSpace2D} (hq : q₁ = q₂)
    {p₁ : collinearFiber2D q₁} {p₂ : collinearFiber2D q₂} (hp : (p₁ : Fin 2 → ℝ) = p₂) :
    (Bundle.TotalSpace.mk' (Fin 1 → ℝ) q₁ p₁ :
      Bundle.TotalSpace (Fin 1 → ℝ) (fun q ↦ collinearFiber2D q)) =
    Bundle.TotalSpace.mk' (Fin 1 → ℝ) q₂ p₂ := by
  subst hq; exact congrArg (Bundle.TotalSpace.mk' (Fin 1 → ℝ) q₁) (Subtype.ext hp)
/-- $SO(2)$-action on the total space of the collinear line bundle. -/
local instance instMulActionSO2Collinear :
    MulAction SO2 (Bundle.TotalSpace (Fin 1 → ℝ) (fun q ↦ collinearFiber2D q)) where
  smul g u := Bundle.TotalSpace.mk' (Fin 1 → ℝ) (g • u.proj)
    ⟨g • (u.2 : Fin 2 → ℝ), so2_mem_collinearFiber2D g u.2.2⟩
  one_smul _ := totalSpace_mk_collinear_ext (one_smul SO2 _) (one_smul SO2 _)
  mul_smul g h _ := totalSpace_mk_collinear_ext (mul_smul g h _) (mul_smul g h _)

/-- `collinearFiber2D` is a smooth $SO(2)$-invariant bundle and is equivariantly trivial via
`isEquivariantlyTrivialBundle_of_invariantGlobalFrame` (`main.tex`, lines 217–225). -/
theorem collinearBundle2D_isEquivariantlyTrivial :
    let _ := TauCeti.subbundleTopology (Fin 2 → ℝ) (F' := Fin 1 → ℝ) collinearFiber2D
    let _ := collinearHasFrames2D.fiberBundle
    IsEquivariantlyTrivialBundle SO2 𝓘(ℝ, Fin 2 → ℝ) configSpace2D (Fin 1 → ℝ)
      (fun q ↦ collinearFiber2D q) := by
  let _ := TauCeti.subbundleTopology (Fin 2 → ℝ) (F' := Fin 1 → ℝ) collinearFiber2D
  let _ := collinearHasFrames2D.fiberBundle; let _ := collinearHasFrames2D.vectorBundle
  let _ := VectorBundle.restrictScalars ℝ ℝ (Fin 1 → ℝ) fun q ↦ collinearFiber2D q
  have _ := collinearHasFrames2D.contMDiffVectorBundle
  let T := Bundle.TotalSpace (Fin 1 → ℝ) fun q ↦ collinearFiber2D q
  have hsnd : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (fun u : T ↦ (u.2 : Fin 2 → ℝ)) := fun u ↦
    (Bundle.contMDiffAt_totalSpace_iff.mp (collinearHasFrames2D.contMDiff_totalSpace_inclusion u)).2
  have hsmul : ContMDiffSMul (𝓡 1) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ SO2 T := ⟨fun p ↦
    collinearHasFrames2D.contMDiffAt_totalSpace_mk le_rfl (Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨((contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, Fin 2 → ℝ)) (G := SO2) (M := configSpace2D)
        (n := ∞)).comp (contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd))) p,
       ((contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, Fin 2 → ℝ)) (G := SO2) (M := Fin 2 → ℝ)
        (n := ∞)).comp (contMDiff_fst.prodMk (hsnd.comp contMDiff_snd))) p⟩)
      fun q ↦ so2_mem_collinearFiber2D q.1 q.2.2.2⟩
  have hInv : IsInvariantVectorBundle SO2 (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) configSpace2D (Fin 1 → ℝ)
      (fun q ↦ collinearFiber2D q) :=
    ⟨fun _ _ ↦ rfl, fun g _ ↦ ⟨⟨⟨fun v ↦ ⟨g • (v : Fin 2 → ℝ), so2_mem_collinearFiber2D g v.2⟩,
      fun _ _ ↦ Subtype.ext (by ext i; simp [so2_smul_vec])⟩,
      fun _ _ ↦ Subtype.ext (by ext i; simp [so2_smul_vec, Matrix.mulVec_smul])⟩, fun _ ↦ rfl⟩⟩
  let σ : Fin 1 → ∀ q : configSpace2D, collinearFiber2D q :=
    fun _ q ↦ ⟨q.1, Submodule.subset_span (Set.mem_singleton q.1)⟩
  refine isEquivariantlyTrivialBundle_of_invariantGlobalFrame (Pi.basisFun ℝ (Fin 1)) hInv
    ⟨σ, ⟨fun {q} _ ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_eq_zero] at hc
      exact hc.resolve_right fun h0 ↦ ((mem_configSpace2D _).mp q.2) (congrArg Subtype.val h0),
      fun {q} _ v _ ↦ by
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp v.2
        rw [Set.range_unique, Submodule.mem_span_singleton]
        exact ⟨α, Subtype.ext (by simpa [σ] using hα)⟩,
      fun _ ↦ ContMDiff.contMDiffOn fun q ↦ collinearHasFrames2D.contMDiffAt_totalSpace_mk le_rfl
        (contMDiff_configSpace2D_trivialMk q) fun _ ↦ Submodule.subset_span (by simp)⟩,
      fun _ ↦ (isInvariantSection_iff _).mpr fun _ _ ↦ totalSpace_mk_collinear_ext rfl rfl⟩

/-- Explicit $SO(2)$-action on $S_2 = J^{-1}(0)$ when $f$ is rotationally invariant. -/
noncomputable def smulConstraintSurface2D {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p)
    (g : SO2) (x : constraintSurface2D f) : constraintSurface2D f :=
  ⟨g • x.1, (angMomOnPhaseSpace2D_smul hf_inv g x.1).trans x.2⟩
@[simp] lemma smulConstraintSurface2D_val {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) (g : SO2)
    (x : constraintSurface2D f) : (smulConstraintSurface2D hf_inv g x).1 = g • x.1 := by rfl

/-- $SO(2)$-equivariant diffeomorphism $S_2 \simeq^\infty (\mathbb{R}^2 \setminus \{0\}) \times
\mathbb{R}$ induced by $\sigma(q) = (q, q)$ (`main.tex`, eq. `(2.12)`). -/
noncomputable def constraintSurface2DEquivTrivial {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) :
    let _ := constraintSurface2DChartedSpace hf hf0
    constraintSurface2D f ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, ℝ)⟯
      (configSpace2D × ℝ) :=
  let _ := constraintSurface2DChartedSpace hf hf0; have _ := constraintSurface2D_isManifold hf hf0
  let hEmbS := constraintSurface2D_isSmoothEmbedding hf hf0
  { toFun := fun x ↦ (⟨x.1.1.1, (mem_configSpace2D _).mpr ((mem_phaseSpace2D _).mp x.1.2)⟩,
      (x.1.1.1 0 * x.1.1.2 0 + x.1.1.1 1 * x.1.1.2 1) / (x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2))
    invFun := fun y ↦ ⟨⟨(y.1.1, y.2 • y.1.1), (mem_phaseSpace2D _).mpr ((mem_configSpace2D _).mp
      y.1.2)⟩, (mem_constraintSurface2D_iff_exists_smul hf0 _).mpr ⟨y.2, rfl⟩⟩
    left_inv := fun x ↦ by
      obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
      refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_)); dsimp only
      rw [show (x.1.1.1 0 * x.1.1.2 0 + x.1.1.1 1 * x.1.1.2 1) /
          (x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2) = α by
        rw [hp]; simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [vec2_ne_zero_sq_sum ((mem_phaseSpace2D _).mp x.1.2)]]; exact hp.symm
    right_inv := fun y ↦ Prod.ext (Subtype.ext rfl) (by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [vec2_ne_zero_sq_sum ((mem_configSpace2D _).mp y.1.2)])
    contMDiff_toFun := by
      have hx := contMDiff_subtype_val.comp hEmbS.contMDiff
      have hq := contDiff_fst.contMDiff.comp hx; have hp := contDiff_snd.contMDiff.comp hx
      let pr (i : Fin 2) := (proj2 i).contDiff (n := ∞) |>.contMDiff
      refine ((Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, Fin 2 → ℝ)) (n := ∞)
        configSpace2D).contMDiff_iff_comp.mpr hq).prodMk ?_; simp only [div_eq_mul_inv]
      exact ((((pr 0).comp hq).mul ((pr 0).comp hp)).add (((pr 1).comp hq).mul
        ((pr 1).comp hp))).mul fun x ↦ (contDiffAt_id.inv (vec2_ne_zero_sq_sum
          ((mem_phaseSpace2D _).mp x.1.2))).contMDiffAt.comp x (((((pr 0).comp hq).pow 2).add
            (((pr 1).comp hq).pow 2)) x)
    contMDiff_invFun := hEmbS.contMDiff_iff_comp.mpr
      ((TauCeti.ContMDiff.subtypeVal_comp_iff phaseSpace2D _).mp <| by
        have h1 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
            (fun y : configSpace2D × ℝ ↦ y.1.1) := contMDiff_subtype_val.comp contMDiff_fst
        exact (((ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).contDiff.contMDiff.comp
          h1).add ((ContinuousLinearMap.inr ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).contDiff.contMDiff.comp
          (contMDiff_snd.smul h1))).congr fun _ ↦ Prod.ext (add_zero _).symm (zero_add _).symm) }
@[simp] lemma constraintSurface2DEquivTrivial_apply {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : constraintSurface2D f) :
    constraintSurface2DEquivTrivial hf hf0 x = (⟨x.1.1.1, (mem_configSpace2D _).mpr
      ((mem_phaseSpace2D _).mp x.1.2)⟩, (x.1.1.1 0 * x.1.1.2 0 + x.1.1.1 1 * x.1.1.2 1) /
        (x.1.1.1 0 ^ 2 + x.1.1.1 1 ^ 2)) := by dsimp only [constraintSurface2DEquivTrivial]; rfl
/-- Equivariance of `constraintSurface2DEquivTrivial` under $SO(2)$ (`main.tex`, line 225). -/
theorem constraintSurface2DEquivTrivial_smul {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p)
    (g : SO2) (x : constraintSurface2D f) :
    constraintSurface2DEquivTrivial hf hf0 (smulConstraintSurface2D hf_inv g x) =
      (g • (constraintSurface2DEquivTrivial hf hf0 x).1,
        (constraintSurface2DEquivTrivial hf hf0 x).2) := by
  simp only [constraintSurface2DEquivTrivial_apply, smulConstraintSurface2D_val,
    so2_smul_phase_val, so2_smul_prod]
  refine Prod.ext (Subtype.ext rfl) ?_; rw [so2_dot_smul, sq, sq, so2_dot_smul, ← sq, ← sq]

/-! ### 2. Euclidean norm, reduced quotient $\mathcal{M}_2 \sslash SO(2)$, and naive norm -/

/-- Euclidean norm $\sqrt{v_0^2 + v_1^2}$ on $\mathbb{R}^2$ (`(2.15)`–`(2.16)`). -/
noncomputable def euclidNorm2D (v : Fin 2 → ℝ) : ℝ := √(v 0 ^ 2 + v 1 ^ 2)
@[simp] lemma euclidNorm2D_nonneg (v : Fin 2 → ℝ) : 0 ≤ euclidNorm2D v := Real.sqrt_nonneg _
/-- Square of the 2D Euclidean norm: $\|v\|_2^2 = v_0^2 + v_1^2$. -/
lemma euclidNorm2D_sq (v : Fin 2 → ℝ) : euclidNorm2D v ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  Real.sq_sqrt (by positivity)
/-- Positivity of `euclidNorm2D` for nonzero $v \in \mathbb{R}^2$. -/
lemma euclidNorm2D_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < euclidNorm2D v :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (vec2_ne_zero_sq_sum hv).symm)
/-- Nonvanishing of `euclidNorm2D` for nonzero $v \in \mathbb{R}^2$. -/
lemma euclidNorm2D_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : euclidNorm2D v ≠ 0 :=
  (euclidNorm2D_pos hv).ne'
/-- $SO(2)$-invariance of `euclidNorm2D`. -/
lemma euclidNorm2D_smul (g : SO2) (v : Fin 2 → ℝ) :
    euclidNorm2D (g • v) = euclidNorm2D v := by simp only [euclidNorm2D, sq]; rw [so2_dot_smul]
/-- Homogeneity $\|t v\|_2 = |t| \|v\|_2$ of `euclidNorm2D`. -/
lemma euclidNorm2D_scalar_smul (t : ℝ) (v : Fin 2 → ℝ) :
    euclidNorm2D (t • v) = |t| * euclidNorm2D v := by
  simp only [euclidNorm2D, Pi.smul_apply, smul_eq_mul]
  rw [show (t * v 0) ^ 2 + (t * v 1) ^ 2 = t ^ 2 * (v 0 ^ 2 + v 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
/-- Smoothness of `euclidNorm2D` away from $0 \in \mathbb{R}^2$. -/
lemma contDiffAt_euclidNorm2D {v : Fin 2 → ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ euclidNorm2D v :=
  (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).contDiffAt.sqrt
    (vec2_ne_zero_sq_sum hv)
private lemma dot_div_norm_eq {q p : Fin 2 → ℝ} (hq : q ≠ 0) {α : ℝ} (hp : p = α • q) :
    (q 0 * p 0 + q 1 * p 1) / euclidNorm2D q = α * euclidNorm2D q := by
  rw [hp]; simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [euclidNorm2D_ne_zero hq]; linear_combination α * (euclidNorm2D_sq q).symm
private noncomputable def so2ToAxis (q : Fin 2 → ℝ) (hq : q ≠ 0) : SO2 :=
  let r := euclidNorm2D q
  ⟨!![q 0 / r, q 1 / r; -(q 1 / r), q 0 / r], by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; refine ⟨rfl, (neg_neg _).symm, ?_⟩
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (euclidNorm2D_ne_zero hq))]
    exact (euclidNorm2D_sq q).symm⟩
private lemma so2ToAxis_smul_smul {q : Fin 2 → ℝ} (hq : q ≠ 0) (α : ℝ) :
    so2ToAxis q hq • (α • q) = ![α * euclidNorm2D q, 0] := by
  ext i; fin_cases i <;> simp only [so2_smul_vec, so2ToAxis, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul, Fin.zero_eta, Fin.mk_one]
  · field_simp [euclidNorm2D_ne_zero hq]; linear_combination α * (euclidNorm2D_sq q).symm
  · ring

/-- Reduced quotient manifold $\mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.13)`). -/
def reducedPhaseSpace2D : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{y : ℝ × ℝ | 0 < y.1}, isOpen_lt continuous_const continuous_fst⟩
@[simp] lemma mem_reducedPhaseSpace2D (y : ℝ × ℝ) : y ∈ reducedPhaseSpace2D ↔ 0 < y.1 := by rfl
/-- Ambient radial-momentum map $(q, p) \mapsto (\|q\|, \langle q, p \rangle / \|q\|)$. -/
noncomputable def reducedProjAmbient2D (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ × ℝ :=
  (euclidNorm2D x.1, (x.1 0 * x.2 0 + x.1 1 * x.2 1) / euclidNorm2D x.1)
/-- Smooth quotient projection $\pi : S_2 \to \mathbb{R}_+ \times \mathbb{R}$
(`main.tex`, lines 233–235). -/
noncomputable def reducedProj2D (f : (Fin 2 → ℝ) → ℝ)
    (x : constraintSurface2D f) : reducedPhaseSpace2D :=
  ⟨reducedProjAmbient2D x.1.1, euclidNorm2D_pos ((mem_phaseSpace2D _).mp x.1.2)⟩
/-- $SO(2)$-invariance of the quotient projection `reducedProj2D`. -/
lemma reducedProj2D_smul {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p)
    (g : SO2) (x : constraintSurface2D f) :
    reducedProj2D f (smulConstraintSurface2D hf_inv g x) = reducedProj2D f x :=
  Subtype.ext (Prod.ext (euclidNorm2D_smul g x.1.1.1) (by
    change ((g • x.1.1.1) 0 * (g • x.1.1.2) 0 + (g • x.1.1.1) 1 * (g • x.1.1.2) 1) /
      euclidNorm2D (g • x.1.1.1) = _; rw [euclidNorm2D_smul, so2_dot_smul]; rfl))
/-- Smoothness of `reducedProjAmbient2D` away from $q = 0$. -/
lemma contDiffAt_reducedProjAmbient2D {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hx : x.1 ≠ 0) :
    ContDiffAt ℝ ∞ reducedProjAmbient2D x :=
  have hr := (contDiffAt_euclidNorm2D hx).comp x contDiff_fst.contDiffAt
  hr.prodMk ((((projQ 0).contDiff.mul (projP 0).contDiff).add
    ((projQ 1).contDiff.mul (projP 1).contDiff)).contDiffAt.div hr (euclidNorm2D_ne_zero hx))
/-- Smoothness of the quotient projection `reducedProj2D` on $S_2$. -/
theorem contMDiff_reducedProj2D {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : let _ := constraintSurface2DChartedSpace hf hf0
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (reducedProj2D f) := by
  intro _; have _ := constraintSurface2D_isManifold hf hf0
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff reducedPhaseSpace2D _).mp fun x ↦ ?_
  change ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
    (reducedProjAmbient2D ∘ fun z : constraintSurface2D f ↦ z.1.1) x
  exact (contDiffAt_reducedProjAmbient2D ((mem_phaseSpace2D _).mp x.1.2)).contMDiffAt.comp x
    (contMDiff_subtype_val.comp (constraintSurface2D_isSmoothEmbedding hf
      hf0).contMDiff).contMDiffAt

/-- Smooth global section $(r, \rho) \mapsto ((r, 0), (\rho, 0))$ of $\pi : S_2 \to \mathbb{R}_+
\times \mathbb{R}$. -/
noncomputable def reducedSection2D (f : (Fin 2 → ℝ) → ℝ) (hf0 : ∀ p, f p ≠ 0)
    (y : reducedPhaseSpace2D) : constraintSurface2D f :=
  have hy := (mem_reducedPhaseSpace2D _).mp y.2;
  ⟨⟨(![y.1.1, 0], ![y.1.2, 0]), (mem_phaseSpace2D _).mpr fun h0 ↦
    hy.ne' (by simpa using congr_fun h0 0)⟩,
    (mem_constraintSurface2D_iff_exists_smul hf0 _).mpr ⟨y.1.2 / y.1.1, by
      ext i; fin_cases i <;> simp [Pi.smul_apply, div_mul_cancel₀ _ hy.ne']⟩⟩
/-- Right-inverse identity `reducedProj2D f (reducedSection2D f hf0 y) = y`. -/
lemma reducedProj2D_reducedSection2D (f : (Fin 2 → ℝ) → ℝ) (hf0 : ∀ p, f p ≠ 0)
    (y : reducedPhaseSpace2D) : reducedProj2D f (reducedSection2D f hf0 y) = y := by
  have hy := (mem_reducedPhaseSpace2D _).mp y.2
  have hr : euclidNorm2D ![y.1.1, 0] = y.1.1 := by simp [euclidNorm2D, Real.sqrt_sq hy.le]
  refine Subtype.ext (Prod.ext hr ?_)
  change (y.1.1 * y.1.2 + 0 * 0) / euclidNorm2D ![y.1.1, 0] = y.1.2; simp [hr, hy.ne']
/-- Every point of $S_2$ lies in the $SO(2)$-orbit of `reducedSection2D f hf0 (reducedProj2D f x)`.
-/
lemma exists_smul_eq_reducedSection2D {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) (x : constraintSurface2D f) :
    ∃ g : SO2, smulConstraintSurface2D hf_inv g x =
      reducedSection2D f hf0 (reducedProj2D f x) := by
  have hq : x.1.1.1 ≠ 0 := (mem_phaseSpace2D _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  refine ⟨so2ToAxis x.1.1.1 hq, Subtype.ext (Subtype.ext ?_)⟩
  rw [smulConstraintSurface2D_val, so2_smul_phase_val, so2_smul_prod]
  have h1 := so2ToAxis_smul_smul hq 1; rw [one_smul, one_mul] at h1; refine Prod.ext h1 ?_
  change so2ToAxis x.1.1.1 hq • x.1.1.2 =
    ![((x.1.1.1 0 * x.1.1.2 0 + x.1.1.1 1 * x.1.1.2 1) / euclidNorm2D x.1.1.1), 0]
  rw [dot_div_norm_eq hq hp, hp, so2ToAxis_smul_smul hq α]

/-- Induced $SO(2)$-action on $S_2 = J^{-1}(0)$ for rotationally invariant `f`. -/
@[instance_reducible] noncomputable def mulActionConstraintSurface2D {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) :
    MulAction SO2 (constraintSurface2D f) where
  smul := smulConstraintSurface2D hf_inv
  one_smul x := Subtype.ext (one_smul SO2 x.1); mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- Homeomorphism $\mathcal{M}_2 \sslash SO(2) = S_2 / SO(2) \simeq
\mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.13)`). -/
noncomputable def symplecticQuotient2DHomeomorph {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) :
    let _ := mulActionConstraintSurface2D hf_inv
    Quotient (MulAction.orbitRel SO2 (constraintSurface2D f)) ≃ₜ reducedPhaseSpace2D :=
  let _ := mulActionConstraintSurface2D hf_inv; let _ := constraintSurface2DChartedSpace hf hf0
  have _ := constraintSurface2D_isManifold hf hf0
  { toFun := Quotient.lift (reducedProj2D f) fun _ b ⟨g, hg⟩ ↦ hg ▸ reducedProj2D_smul hf_inv g b
    invFun := fun y ↦ Quotient.mk _ (reducedSection2D f hf0 y)
    left_inv := Quotient.ind fun x ↦ Quotient.sound (exists_smul_eq_reducedSection2D hf0 hf_inv x)
    right_inv := reducedProj2D_reducedSection2D f hf0
    continuous_toFun := (contMDiff_reducedProj2D hf hf0).continuous.quotient_lift _
    continuous_invFun := continuous_quotient_mk'.comp <| Continuous.subtype_mk
      (Continuous.subtype_mk (Continuous.prodMk
        (continuous_pi fun i ↦ by fin_cases i <;>
          first | exact continuous_fst.comp continuous_subtype_val | exact continuous_const)
        (continuous_pi fun i ↦ by fin_cases i <;>
          first | exact continuous_snd.comp continuous_subtype_val | exact continuous_const))
        _) _ }

/-- Naive radial coordinates $(q, p) \mapsto (\|q\|, \|p\|)$ (`main.tex`, line 244). -/
noncomputable def naiveNormCoords2D (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ × ℝ :=
  (euclidNorm2D x.1, euclidNorm2D x.2)
/-- $SO(2)$-invariance of `naiveNormCoords2D` along orbits (`main.tex`, line 244). -/
theorem naiveNormCoords2D_invariant (g : SO2) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    naiveNormCoords2D (g • x) = naiveNormCoords2D x :=
  Prod.ext (euclidNorm2D_smul g x.1) (euclidNorm2D_smul g x.2)
/-- Naive norm coordinates identify distinct $SO(2)$-orbits $(q, q)$ and $(q, -q)$ on $S_2$
(`main.tex`, lines 244–245). -/
theorem naiveNormCoords2D_not_inj_on_orbits {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0) :
    ∃ x₁ x₂ : constraintSurface2D f,
      naiveNormCoords2D x₁.1.1 = naiveNormCoords2D x₂.1.1 ∧ ¬ ∃ g : SO2, g • x₁.1 = x₂.1 := by
  have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congr_fun h 0
  refine ⟨⟨⟨(![1, 0], ![1, 0]), (mem_phaseSpace2D _).mpr h10⟩,
    (mem_constraintSurface2D_iff_exists_smul hf0 _).mpr ⟨1, by simp⟩⟩,
    ⟨⟨(![1, 0], ![-1, 0]), (mem_phaseSpace2D _).mpr h10⟩, (mem_constraintSurface2D_iff_exists_smul
      hf0 _).mpr ⟨-1, by ext i; fin_cases i <;> simp⟩⟩,
    by simp [naiveNormCoords2D, euclidNorm2D], fun ⟨g, hg⟩ ↦ ?_⟩
  have hp : g • (![1, 0] : Fin 2 → ℝ) = ![-1, 0] := congr_arg (fun y : phaseSpace2D ↦ y.1.2) hg
  rw [so2_action_free_on_vec h10 (congr_arg (fun y : phaseSpace2D ↦ y.1.1) hg), one_smul] at hp
  have h0 := congr_fun hp 0; norm_num at h0
/-- Along $t \mapsto (q, t q)$, `naiveNormCoords2D` is not differentiable at $t = 0$
(`main.tex`, line 245). -/
theorem naiveNormCoords2D_not_differentiableAt_zero {q : Fin 2 → ℝ} (hq : q ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (naiveNormCoords2D (q, t • q)).2) 0 := by
  intro hdiff
  rw [show (fun t : ℝ ↦ (naiveNormCoords2D (q, t • q)).2) = fun t ↦ euclidNorm2D q * |t| from
    funext fun t ↦ by simp [naiveNormCoords2D, euclidNorm2D_scalar_smul, mul_comm]] at hdiff
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    simpa [euclidNorm2D_ne_zero hq] using hdiff.const_mul (euclidNorm2D q)⁻¹
  have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ ((hasDerivWithinAt_id (0 : ℝ)
    (Set.Ici 0)).congr (fun _ h ↦ abs_of_nonneg h) (by simp)) habs.hasDerivAt.hasDerivWithinAt
  have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ ((hasDerivWithinAt_id (0 : ℝ)
    (Set.Iic 0)).neg.congr (fun _ h ↦ abs_of_nonpos h) (by simp)) habs.hasDerivAt.hasDerivWithinAt
  linarith

/-! ### 3. Two signed-norm global charts (`main.tex`, lines 245–255) -/

/-- Open domain $S_2 \cap \{q_0 \neq 0\}$ of the first signed-norm chart. -/
def signedNormDomain1 (f : (Fin 2 → ℝ) → ℝ) : Set (constraintSurface2D f) := {x | x.1.1.1 0 ≠ 0}
/-- Open domain $S_2 \cap \{q_1 \neq 0\}$ of the second signed-norm chart. -/
def signedNormDomain2 (f : (Fin 2 → ℝ) → ℝ) : Set (constraintSurface2D f) := {x | x.1.1.1 1 ≠ 0}
private lemma isOpen_signedNormDomain {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (k : Fin 2) : let _ := constraintSurface2DChartedSpace hf hf0
    IsOpen {x : constraintSurface2D f | x.1.1.1 k ≠ 0} := by
  intro _; have _ := constraintSurface2D_isManifold hf hf0
  exact isOpen_ne.preimage ((continuous_apply k).comp (continuous_fst.comp
    (continuous_subtype_val.comp
      (constraintSurface2D_isSmoothEmbedding hf hf0).contMDiff.continuous)))
/-- Openness of the first signed-norm chart domain $S_2 \cap \{q_0 \neq 0\}$. -/
theorem isOpen_signedNormDomain1 {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : let _ := constraintSurface2DChartedSpace hf hf0
    IsOpen (signedNormDomain1 f) := isOpen_signedNormDomain hf hf0 0
/-- Openness of the second signed-norm chart domain $S_2 \cap \{q_1 \neq 0\}$. -/
theorem isOpen_signedNormDomain2 {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : let _ := constraintSurface2DChartedSpace hf hf0
    IsOpen (signedNormDomain2 f) := isOpen_signedNormDomain hf hf0 1
/-- The two chart domains cover $S_2$. -/
theorem signedNormDomain1_union_signedNormDomain2 (f : (Fin 2 → ℝ) → ℝ) :
    signedNormDomain1 f ∪ signedNormDomain2 f = Set.univ := by
  ext x; simp only [Set.mem_union, signedNormDomain1, signedNormDomain2, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true]; by_contra h; push Not at h
  exact ((mem_phaseSpace2D _).mp x.1.2) (by ext i; fin_cases i <;> [exact h.1; exact h.2])

/-- First signed-norm chart $(r, \rho) = (\|q\|, \mathrm{sgn}(p_0 / q_0)\|p\|)$ (`eq. (2.15)`). -/
noncomputable def signedNormChart1 {f : (Fin 2 → ℝ) → ℝ} (x : constraintSurface2D f) : ℝ × ℝ :=
  (euclidNorm2D x.1.1.1, Real.sign (x.1.1.2 0 / x.1.1.1 0) * euclidNorm2D x.1.1.2)
/-- Second signed-norm chart $(r, \rho) = (\|q\|, \mathrm{sgn}(p_1 / q_1)\|p\|)$ (`(2.16)`). -/
noncomputable def signedNormChart2 {f : (Fin 2 → ℝ) → ℝ} (x : constraintSurface2D f) : ℝ × ℝ :=
  (euclidNorm2D x.1.1.1, Real.sign (x.1.1.2 1 / x.1.1.1 1) * euclidNorm2D x.1.1.2)
private lemma signedNormChart_eq (k : Fin 2) {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    {x : constraintSurface2D f} (hx : x.1.1.1 k ≠ 0) :
    (euclidNorm2D x.1.1.1, Real.sign (x.1.1.2 k / x.1.1.1 k) * euclidNorm2D x.1.1.2) =
      (reducedProj2D f x).1 ∧
    (euclidNorm2D x.1.1.1, Real.sign (x.1.1.2 k / x.1.1.1 k) * euclidNorm2D x.1.1.2) =
      (euclidNorm2D x.1.1.1, (x.1.1.2 k / x.1.1.1 k) * euclidNorm2D x.1.1.1) := by
  obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  have hdiv : x.1.1.2 k / x.1.1.1 k = α := by rw [hp]; simp [mul_div_cancel_right₀ _ hx]
  have hsign : Real.sign α * |α| = α := by
    obtain hn | rfl | hp' := lt_trichotomy α 0 <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]
  have hρ : Real.sign (x.1.1.2 k / x.1.1.1 k) * euclidNorm2D x.1.1.2 =
      α * euclidNorm2D x.1.1.1 := by rw [hdiv, hp, euclidNorm2D_scalar_smul, ← mul_assoc, hsign]
  exact ⟨Prod.ext rfl (hρ.trans (dot_div_norm_eq ((mem_phaseSpace2D _).mp x.1.2) hp).symm),
    Prod.ext rfl (by rw [hρ, hdiv])⟩
private lemma signedNormChart_contMDiffOn {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) {g : constraintSurface2D f → ℝ × ℝ} {U : Set (constraintSurface2D f)}
    (hg : ∀ x ∈ U, g x = (reducedProj2D f x).1) :
    let _ := constraintSurface2DChartedSpace hf hf0
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g U := by
  intro _; have _ := constraintSurface2D_isManifold hf hf0
  exact (contMDiff_subtype_val.comp (contMDiff_reducedProj2D hf hf0)).contMDiffOn.congr hg
/-- Identification of `signedNormChart1` with `reducedProj2D` and $(r, (p_0 / q_0) r)$ on
`signedNormDomain1`. -/
theorem signedNormChart1_eq_reducedProj2D {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    {x : constraintSurface2D f} (hx : x ∈ signedNormDomain1 f) :
    signedNormChart1 x = (reducedProj2D f x).1 ∧ signedNormChart1 x =
      (euclidNorm2D x.1.1.1, (x.1.1.2 0 / x.1.1.1 0) * euclidNorm2D x.1.1.1) :=
  signedNormChart_eq 0 hf0 hx
/-- Identification of `signedNormChart2` with `reducedProj2D` and $(r, (p_1 / q_1) r)$ on
`signedNormDomain2`. -/
theorem signedNormChart2_eq_reducedProj2D {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    {x : constraintSurface2D f} (hx : x ∈ signedNormDomain2 f) :
    signedNormChart2 x = (reducedProj2D f x).1 ∧ signedNormChart2 x =
      (euclidNorm2D x.1.1.1, (x.1.1.2 1 / x.1.1.1 1) * euclidNorm2D x.1.1.1) :=
  signedNormChart_eq 1 hf0 hx
/-- Smoothness of `signedNormChart1` on `signedNormDomain1`. -/
theorem signedNormChart1_contMDiffOn {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : let _ := constraintSurface2DChartedSpace hf hf0
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ signedNormChart1 (signedNormDomain1 f) :=
  signedNormChart_contMDiffOn hf hf0 fun _ hx ↦ (signedNormChart1_eq_reducedProj2D hf0 hx).1
/-- Smoothness of `signedNormChart2` on `signedNormDomain2`. -/
theorem signedNormChart2_contMDiffOn {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : let _ := constraintSurface2DChartedSpace hf hf0
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ signedNormChart2 (signedNormDomain2 f) :=
  signedNormChart_contMDiffOn hf hf0 fun _ hx ↦ (signedNormChart2_eq_reducedProj2D hf0 hx).1
/-- Agreement of the two signed-norm charts on $S_2 \cap \{q_0 \neq 0 \wedge q_1 \neq 0\}$
(`main.tex`, lines 252–255), showing the transition map is the identity. -/
theorem signedNormCharts_agree_on_overlap {f : (Fin 2 → ℝ) → ℝ} (hf0 : ∀ p, f p ≠ 0)
    {x : constraintSurface2D f} (hx : x ∈ signedNormDomain1 f ∩ signedNormDomain2 f) :
    signedNormChart1 x = signedNormChart2 x :=
  (signedNormChart1_eq_reducedProj2D hf0 hx.1).1.trans
    (signedNormChart2_eq_reducedProj2D hf0 hx.2).1.symm

/-! ### 4. Reduced symplectic form $\tilde{\omega}_2 = -f(\rho)^{-1} dr \wedge d\rho$ -/

private noncomputable def reducedCanonBilin2D : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun u w ↦ -(u.1 * w.2) + u.2 * w.1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
private noncomputable def reducedInvFn (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  ⟨fun y ↦ (f ![y.2, 0])⁻¹, have hl : (fun y : ℝ × ℝ ↦ (![y.2, 0] : Fin 2 → ℝ)) =
      fun y ↦ y.2 • Pi.single 0 1 := funext fun y ↦ by ext i; fin_cases i <;> simp
    ((hf.comp (hl ▸ contDiff_snd.smul contDiff_const)).inv fun _ ↦ hf0 _).contMDiff⟩

/-- Ambient reduced two-form $-f(\rho)^{-1}\, dr \wedge d\rho$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def reducedAmbientTwoForm2D (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  SmoothForm.funSMulₗ (reducedInvFn f hf hf0)
    (SmoothTwoForm.const reducedCanonBilin2D.toContinuousBilinearMap)
/-- Pointwise evaluation of `reducedAmbientTwoForm2D`. -/
theorem reducedAmbientTwoForm2D_eval₂ (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (y : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    SmoothBundleForm.eval₂ (reducedAmbientTwoForm2D f hf hf0) y v w =
      -(f ![y.2, 0])⁻¹ * (v.1 * w.2 - v.2 * w.1) := by
  rw [reducedAmbientTwoForm2D, SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply,
    SmoothTwoForm.const_apply _ (fun _ ↦ by simp [reducedCanonBilin2D]; ring) y v w]
  change (f ![y.2, 0])⁻¹ * (-(v.1 * w.2) + v.2 * w.1) = _; ring
/-- Closedness of `reducedAmbientTwoForm2D` ($d\tilde{\omega}_2 = 0$ on $\mathbb{R}^2$). -/
theorem reducedAmbientTwoForm2D_isClosed (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : (reducedAmbientTwoForm2D f hf hf0).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simp [Module.finrank_prod]) _

/-- Reduced symplectic form $\tilde{\omega}_2 = -f(\rho)^{-1}\, dr \wedge d\rho$ on
$\mathcal{M}_2 \sslash SO(2) \simeq \mathbb{R}_+ \times \mathbb{R}$ (`main.tex`, eq. `(2.14)`). -/
noncomputable def reducedMaggioreTwoForm2D (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) reducedPhaseSpace2D :=
  SmoothForm.mpullback (Subtype.val : reducedPhaseSpace2D → ℝ × ℝ)
    contMDiff_subtype_val (reducedAmbientTwoForm2D f hf hf0)
/-- Pointwise evaluation of `reducedMaggioreTwoForm2D`. -/
theorem reducedMaggioreTwoForm2D_eval₂ (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (y : reducedPhaseSpace2D) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    SmoothBundleForm.eval₂ (reducedMaggioreTwoForm2D f hf hf0) y v w =
      -(f ![y.1.2, 0])⁻¹ * (v.1 * w.2 - v.2 * w.1) := by
  rw [reducedMaggioreTwoForm2D, SmoothForm.eval₂_mpullback, reducedAmbientTwoForm2D_eval₂,
    mfderiv_subtype_val, coe_coe, tangentSpaceOpenEquiv_apply y v,
    tangentSpaceOpenEquiv_apply y w]
/-- Closedness of `reducedMaggioreTwoForm2D`. -/
theorem reducedMaggioreTwoForm2D_isClosed (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : (reducedMaggioreTwoForm2D f hf hf0).IsClosed :=
  (reducedAmbientTwoForm2D_isClosed f hf hf0).mpullback _ _
/-- Symplecticity of `reducedMaggioreTwoForm2D` on `reducedPhaseSpace2D`. -/
theorem reducedMaggioreTwoForm2D_isSymplectic (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) : (reducedMaggioreTwoForm2D f hf hf0).IsSymplectic := by
  refine ⟨reducedMaggioreTwoForm2D_isClosed f hf hf0, ?_⟩
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro y v hv
  let w₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) y := (0, 1); let w₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) y := (1, 0)
  have h1 := hv w₀; have h2 := hv w₁; rw [reducedMaggioreTwoForm2D_eval₂] at h1 h2
  exact Prod.ext (by simpa [w₀, hf0 _] using h1 : (v : ℝ × ℝ).1 = 0)
    (by simpa [w₁, hf0 _] using h2 : (v : ℝ × ℝ).2 = 0)

private lemma f_eq_f_rho_zero {f : (Fin 2 → ℝ) → ℝ}
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p)
    {q p : Fin 2 → ℝ} (hq : q ≠ 0) {α : ℝ} (hp : p = α • q) :
    f p = f ![(q 0 * p 0 + q 1 * p 1) / euclidNorm2D q, 0] := by
  rw [dot_div_norm_eq hq hp, ← hf_inv (so2ToAxis q hq) p, hp, so2ToAxis_smul_smul hq α]
private lemma hasFDerivAt_reducedProjAmbient2D {q p : Fin 2 → ℝ} (hq : q ≠ 0) {α : ℝ}
    (hp : p = α • q) : HasFDerivAt reducedProjAmbient2D
      (((q 0 / euclidNorm2D q) • projQ 0 + (q 1 / euclidNorm2D q) • projQ 1).prod
        ((q 0 / euclidNorm2D q) • projP 0 + (q 1 / euclidNorm2D q) • projP 1)) (q, p) := by
  set r := euclidNorm2D q; have hr_ne := euclidNorm2D_ne_zero hq
  have hr2 : q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := (euclidNorm2D_sq q).symm
  have hsum : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1 0 ^ 2 + y.1 1 ^ 2)
      ((2 * q 0) • projQ 0 + (2 * q 1) • projQ 1) (q, p) :=
    (((projQ 0).hasFDerivAt.pow 2).add ((projQ 1).hasFDerivAt.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hr_der : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ euclidNorm2D y.1)
      ((q 0 / r) • projQ 0 + (q 1 / r) • projQ 1) (q, p) :=
    (hsum.sqrt (hr2 ▸ pow_ne_zero 2 hr_ne)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      change (1 / (2 * r)) * (2 * q 0 * v.1 0 + 2 * q 1 * v.1 1) = _
      simp only [add_apply, smul_apply, smul_eq_mul, projQ_apply]; field_simp [hr_ne])
  refine hr_der.prodMk (((((projQ 0).hasFDerivAt.mul (projP 0).hasFDerivAt).add
    ((projQ 1).hasFDerivAt.mul (projP 1).hasFDerivAt)).mul
    ((hasDerivAt_inv hr_ne).comp_hasFDerivAt (q, p) hr_der)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _) |>.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_))
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, projQ_apply,
    projP_apply, hp, Pi.smul_apply]
  change (q 0 * (α * q 0) + q 1 * (α * q 1)) * (-(r ^ 2)⁻¹ * _) + r⁻¹ * (_ + _) = _
  field_simp [hr_ne]; rw [hr2]; field_simp [hr_ne]; ring
private lemma hasFDerivAt_angMom2D_at_zero {f : (Fin 2 → ℝ) → ℝ} {q p : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) (hJ : q 0 * p 1 - q 1 * p 0 = 0) :
    HasFDerivAt (angMom2D f)
      ((f p)⁻¹ • (p 1 • projQ 0 - p 0 • projQ 1 - q 1 • projP 0 + q 0 • projP 1)) (q, p) := by
  have hcross : HasFDerivAt (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1 0 * y.2 1 - y.1 1 * y.2 0)
      (p 1 • projQ 0 - p 0 • projQ 1 - q 1 • projP 0 + q 0 • projP 1) (q, p) :=
    (((projQ 0).hasFDerivAt.mul (projP 1).hasFDerivAt).sub
      ((projQ 1).hasFDerivAt.mul (projP 0).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp; ring)
  exact ((((hasDerivAt_inv hf0).comp_hasFDerivAt (q, p) (hf.hasFDerivAt.comp (q, p)
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt)).mul
    hcross).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    angMom2D_apply f y.1 y.2)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [hJ])
private lemma mem_ker_angMom_iff {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p, f p ≠ 0) (x : constraintSurface2D f)
    (u : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x.1) :
    let q := x.1.1.1; let p := x.1.1.2
    let du := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1 u)
    (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x.1 u = 0) ↔
      q 0 * du.2 1 - q 1 * du.2 0 - (p 0 * du.1 1 - p 1 * du.1 0) = 0 := by
  intro q p du; obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  have hdet : q 0 * p 1 - q 1 * p 0 = 0 := by have hp' : p = α • q := hp; rw [hp']; simp; ring
  have hstep : ∀ g : phaseSpace2D → ℝ, g = angMom2D f ∘ Subtype.val →
      (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) g x.1 u : ℝ) =
        mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMom2D f ∘ Subtype.val) x.1 u := by
    rintro g rfl; rfl
  change (_ : ℝ) = (0 : ℝ) ↔ _
  rw [show (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x.1 u : ℝ) =
      fderiv ℝ (angMom2D f) x.1.1 du by
    rw [hstep _ (funext (angMomOnPhaseSpace2D_apply f)), mfderiv_comp_apply x.1
      ((contDiff_angMom2D hf hf0).contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) u, mfderiv_subtype_val,
      coe_coe, mfderiv_eq_fderiv]; rfl,
    (hasFDerivAt_angMom2D_at_zero (hf.differentiable (by simp) p) (hf0 p) hdet).fderiv]
  simp only [smul_apply, add_apply, sub_apply, projQ_apply, projP_apply, smul_eq_mul]
  rw [show p 1 * du.1 0 - p 0 * du.1 1 - q 1 * du.2 0 + q 0 * du.2 1 = q 0 * du.2 1 -
      q 1 * du.2 0 - (p 0 * du.1 1 - p 1 * du.1 0) by ring,
    mul_eq_zero, or_iff_right (inv_ne_zero (hf0 p))]
private lemma mfderiv_reducedProj2D_apply {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : constraintSurface2D f) :
    let _ := constraintSurface2DChartedSpace hf hf0
    ∀ (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x),
    let q := x.1.1.1
    let du := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) Subtype.val x u))
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) (reducedProj2D f) x u =
      ((q 0 * du.1 0 + q 1 * du.1 1) / euclidNorm2D q,
        (q 0 * du.2 0 + q 1 * du.2 1) / euclidNorm2D q) := by
  intro _ u q du; have _ := constraintSurface2D_isManifold hf hf0
  have hq : q ≠ 0 := (mem_phaseSpace2D _).mp x.1.2
  obtain ⟨_, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  have hamb := (contDiffAt_reducedProjAmbient2D hq).contMDiffAt.mdifferentiableAt (by simp)
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (n := ∞)).mdifferentiableAt (x := x.1) (by simp)
  have hc1 := mfderiv_comp_apply x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_reducedProj2D hf hf0).mdifferentiableAt (by simp)) u
  rw [mfderiv_subtype_val, coe_coe, show (Subtype.val : reducedPhaseSpace2D → ℝ × ℝ) ∘
      reducedProj2D f = (reducedProjAmbient2D ∘ Subtype.val) ∘ Subtype.val from rfl,
    mfderiv_comp_apply x (hamb.comp x.1 hval) ((constraintSurface2D_isSmoothEmbedding hf
      hf0).contMDiff.mdifferentiableAt (by simp)) u, mfderiv_comp_apply x.1 hamb hval _,
    mfderiv_subtype_val, coe_coe, mfderiv_eq_fderiv,
    (hasFDerivAt_reducedProjAmbient2D hq hp).fderiv] at hc1
  refine (tangentSpaceOpenEquiv_apply (reducedProj2D f x) (mfderiv 𝓘(ℝ, Fin 3 → ℝ)
    𝓘(ℝ, ℝ × ℝ) (reducedProj2D f) x u)).symm.trans (hc1.symm.trans ?_)
  simp only [ContinuousLinearMap.comp_apply, coe_coe, fromTangentSpace_symm_apply,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, projQ_apply, projP_apply, smul_eq_mul]
  exact Prod.ext (by ring) (by ring)

/-- Pullback compatibility $\pi^* \tilde{\omega}_2 = \iota_{S_2}^* \omega_2$ on $S_2 = J^{-1}(0)$
(`main.tex`, eq. `(2.14)`). -/
theorem pullback_reducedMaggioreTwoForm2D {a f : (Fin 2 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) :
    let _ := constraintSurface2DChartedSpace hf hf0
    have _ := constraintSurface2D_isManifold hf hf0
    SmoothForm.mpullback (reducedProj2D f) (contMDiff_reducedProj2D hf hf0)
        (reducedMaggioreTwoForm2D f hf hf0) =
      SmoothForm.mpullback (Subtype.val : constraintSurface2D f → phaseSpace2D)
        (constraintSurface2D_isSmoothEmbedding hf hf0).contMDiff
        (maggioreTwoForm2D a f ha hf hf0) := by
  intro _ _; apply SmoothBundleForm.ext_eval₂; intro x v w
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, reducedMaggioreTwoForm2D_eval₂,
    maggioreTwoForm2D_eval₂]
  set q := x.1.1.1; set p := x.1.1.2; have hq : q ≠ 0 := (mem_phaseSpace2D _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  let toVec u := fromTangentSpace x.1.1 (tangentSpaceOpenEquiv x.1
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) Subtype.val x u))
  have hker u : q 0 * (toVec u).2 1 - q 1 * (toVec u).2 0 =
      α * (q 0 * (toVec u).1 1 - q 1 * (toVec u).1 0) := by
    have h0 := (mem_ker_angMom_iff hf hf0 x _).mp (by
      rw [← constraintSurface2D_range_mfderiv hf hf0 x]; exact ⟨u, rfl⟩ :
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) Subtype.val x u ∈
        (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ) (angMomOnPhaseSpace2D f) x.1).ker)
    change q 0 * (toVec u).2 1 - q 1 * (toVec u).2 0 -
      (p 0 * (toVec u).1 1 - p 1 * (toVec u).1 0) = 0 at h0
    have hp' : p = α • q := hp; rw [hp'] at h0; simp at h0; linarith
  rw [mfderiv_reducedProj2D_apply hf hf0 x v, mfderiv_reducedProj2D_apply hf hf0 x w,
    show (reducedProj2D f x).1.2 = (q 0 * p 0 + q 1 * p 1) / euclidNorm2D q from rfl,
    ← f_eq_f_rho_zero hf_inv hq hp]
  simp only [gupBilinForm_apply, maggioreL2D_apply, (angMomOnPhaseSpace2D_apply f x.1).symm.trans
    x.2, mul_zero, zero_mul, Fin.sum_univ_two, add_zero]
  rw [show ((q 0 * (toVec v).1 0 + q 1 * (toVec v).1 1) / euclidNorm2D q *
        ((q 0 * (toVec w).2 0 + q 1 * (toVec w).2 1) / euclidNorm2D q) -
      (q 0 * (toVec v).2 0 + q 1 * (toVec v).2 1) / euclidNorm2D q *
        ((q 0 * (toVec w).1 0 + q 1 * (toVec w).1 1) / euclidNorm2D q)) =
      (toVec v).1 0 * (toVec w).2 0 + (toVec v).1 1 * (toVec w).2 1 -
        ((toVec v).2 0 * (toVec w).1 0 + (toVec v).2 1 * (toVec w).1 1) by
    field_simp [euclidNorm2D_ne_zero hq]; rw [euclidNorm2D_sq q]
    linear_combination (q 0 * (toVec w).1 1 - q 1 * (toVec w).1 0) * hker v -
      (q 0 * (toVec v).1 1 - q 1 * (toVec v).1 0) * hker w]; ring

/-- Surjectivity of $d\pi_x$ at every point $x \in S_2$ (`main.tex`, line 235). -/
theorem surjective_mfderiv_reducedProj2D {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (x : constraintSurface2D f) :
    let _ := constraintSurface2DChartedSpace hf hf0
    Function.Surjective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) (reducedProj2D f) x) := by
  intro _; have _ := constraintSurface2D_isManifold hf hf0
  set q := x.1.1.1; set p := x.1.1.2; have hq : q ≠ 0 := (mem_phaseSpace2D _).mp x.1.2
  obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
  have hlift (w0 : (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (hw0 : q 0 * w0.2 1 - q 1 * w0.2 0 - (p 0 * w0.1 1 - p 1 * w0.1 0) = 0) :
      ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) (reducedProj2D f) x v =
          (((q 0 * w0.1 0 + q 1 * w0.1 1) / euclidNorm2D q,
            (q 0 * w0.2 0 + q 1 * w0.2 1) / euclidNorm2D q) :
            TangentSpace 𝓘(ℝ, ℝ × ℝ) (reducedProj2D f x)) := by
    let u₀ : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x.1 :=
      (tangentSpaceOpenEquiv x.1).symm ((fromTangentSpace x.1.1).symm w0)
    have hmem : u₀ ∈ (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ)
        (angMomOnPhaseSpace2D f) x.1).ker := by
      refine (mem_ker_angMom_iff hf hf0 x u₀).mpr ?_
      dsimp only [u₀]; rwa [apply_symm_apply, apply_symm_apply]
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) Subtype.val x v = u₀ := by
      rwa [← constraintSurface2D_range_mfderiv hf hf0 x] at hmem
    exact ⟨v, by
      rw [mfderiv_reducedProj2D_apply hf hf0 x v, hv]; dsimp only [u₀]
      rw [apply_symm_apply, apply_symm_apply]⟩
  obtain ⟨v₁, hv₁⟩ := hlift (q, 0) (by have hp' : p = α • q := hp; rw [hp']; simp; ring)
  obtain ⟨v₂, hv₂⟩ := hlift (0, q) (by simp; ring)
  have hr_ne := euclidNorm2D_ne_zero hq
  have hnorm : (q 0 * q 0 + q 1 * q 1) / euclidNorm2D q = euclidNorm2D q := by
    rw [← sq, ← sq, ← euclidNorm2D_sq q, sq, mul_div_cancel_right₀ _ hr_ne]
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_div, hnorm] at hv₁ hv₂
  intro y; let y' : ℝ × ℝ := y
  refine ⟨(y'.1 / euclidNorm2D q) • v₁ + (y'.2 / euclidNorm2D q) • v₂, ?_⟩
  rw [map_add, map_smul, map_smul, hv₁, hv₂]
  exact (Prod.ext (by simp [div_mul_cancel₀ _ hr_ne]) (by simp [div_mul_cancel₀ _ hr_ne]) :
    ((y'.1 / euclidNorm2D q) • ((euclidNorm2D q, 0) : ℝ × ℝ) +
      (y'.2 / euclidNorm2D q) • ((0, euclidNorm2D q) : ℝ × ℝ)) = y')

/-- **Uniqueness of the reduced symplectic form** via pullback along $\pi$. -/
theorem reducedMaggioreTwoForm2D_unique {a f : (Fin 2 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0) (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ),
      f (g • p) = f p) {η : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) reducedPhaseSpace2D}
    (hη : let _ := constraintSurface2DChartedSpace hf hf0
      have _ := constraintSurface2D_isManifold hf hf0
      SmoothForm.mpullback (reducedProj2D f) (contMDiff_reducedProj2D hf hf0) η =
      SmoothForm.mpullback (Subtype.val : constraintSurface2D f → phaseSpace2D)
        (constraintSurface2D_isSmoothEmbedding hf hf0).contMDiff
        (maggioreTwoForm2D a f ha hf hf0)) : η = reducedMaggioreTwoForm2D f hf hf0 := by
  let _ := constraintSurface2DChartedSpace hf hf0; have _ := constraintSurface2D_isManifold hf hf0
  apply SmoothBundleForm.ext_eval₂; intro y v w; let x := reducedSection2D f hf0 y
  revert v w; rw [← reducedProj2D_reducedSection2D f hf0 y]; intro v' w'
  obtain ⟨v, hv⟩ := surjective_mfderiv_reducedProj2D hf hf0 x v'
  obtain ⟨w, hw⟩ := surjective_mfderiv_reducedProj2D hf hf0 x w'
  have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ x v w)
    (hη.trans (pullback_reducedMaggioreTwoForm2D ha hf hf0 hf_inv).symm)
  rwa [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hv, hw] at hpt

/-- Null-space characterization of $\iota_{S_2}^* \omega_2$ via
`TauCeti.SmoothTwoForm.isSymplectic_iff_of_mpullback_eq`: it equals $\ker(d\pi_x)$ everywhere. -/
theorem pullback_maggioreTwoForm2D_ker_eq {a f : (Fin 2 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) :
    let _ := constraintSurface2DChartedSpace hf hf0
    have _ := constraintSurface2D_isManifold hf hf0
    let ιS := (Subtype.val : constraintSurface2D f → phaseSpace2D)
    (SmoothForm.mpullback ιS (constraintSurface2D_isSmoothEmbedding hf hf0).contMDiff
        (maggioreTwoForm2D a f ha hf hf0)).IsClosed ∧
      ∀ x : constraintSurface2D f, LinearMap.ker ((SmoothForm.mpullback ιS
        (constraintSurface2D_isSmoothEmbedding hf hf0).contMDiff
        (maggioreTwoForm2D a f ha hf hf0)).bilinFormAt x) =
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ × ℝ) (reducedProj2D f) x).ker := by
  intro _ _; exact (SmoothTwoForm.isSymplectic_iff_of_mpullback_eq
    (contMDiff_reducedProj2D hf hf0)
    (fun y ↦ ⟨reducedSection2D f hf0 y, reducedProj2D_reducedSection2D f hf0 y⟩)
    (surjective_mfderiv_reducedProj2D hf hf0) (pullback_reducedMaggioreTwoForm2D ha hf hf0
    hf_inv)).mp (reducedMaggioreTwoForm2D_isSymplectic f hf hf0)

/-- Parameter domain $\{(r, \rho, \theta) \mid r > 0\}$ for `polarParam2D` (`main.tex`, L233). -/
def polarDomain2D : TopologicalSpace.Opens (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) :=
  ⟨{t | 0 < t.1.1 0}, isOpen_lt continuous_const
    ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))⟩
private lemma polarParam2D_proj (t : polarDomain2D) :
    euclidNorm2D (polarParam2D t.1).1 = t.1.1.1 0 ∧
      ((polarParam2D t.1).1 0 * (polarParam2D t.1).2 0 +
        (polarParam2D t.1).1 1 * (polarParam2D t.1).2 1) / t.1.1.1 0 = t.1.1.2 0 := by
  set r := t.1.1.1 0; set ρ := t.1.1.2 0; set θ := t.1.2
  rw [show t.1 = ((![r], ![ρ]), θ) from Prod.ext (Prod.ext
    (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)) rfl]
  simp only [euclidNorm2D, polarParam2D_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq t.2.le],
    by rw [show (r * Real.cos θ) * (ρ * Real.cos θ) + (r * Real.sin θ) * (ρ * Real.sin θ) =
        r * ρ by linear_combination r * ρ * Real.cos_sq_add_sin_sq θ,
      mul_div_cancel_left₀ _ t.2.ne']⟩
/-- Polar parametrization lifted to $\mathcal{M}_2$ (`phaseSpace2D`). -/
noncomputable def polarParamOnPhaseSpace2D (t : polarDomain2D) : phaseSpace2D :=
  ⟨polarParam2D t.1, (mem_phaseSpace2D _).mpr fun h0 ↦ by
    have ht : 0 < t.1.1.1 0 := t.2; have h := (polarParam2D_proj t).1
    rw [h0, (by simp [euclidNorm2D] : euclidNorm2D 0 = 0)] at h; exact ht.ne h⟩
/-- Global chart map $(r, \rho) \mapsto (![r], ![ρ])$ on `reducedPhaseSpace2D`. -/
def reducedGlobalChart2D (y : (⊤ : TopologicalSpace.Opens reducedPhaseSpace2D)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![y.1.1.1], ![y.1.1.2])
private lemma mfderiv_reducedGlobalChart2D
    (y : (⊤ : TopologicalSpace.Opens reducedPhaseSpace2D)) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    fromTangentSpace (reducedGlobalChart2D y)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) reducedGlobalChart2D y u) =
      (![(u : ℝ × ℝ).1], ![(u : ℝ × ℝ).2]) := by
  let L : (ℝ × ℝ) →L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fun _ : Fin 1 ↦ (1 : ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hcomp : reducedGlobalChart2D = (L : (ℝ × ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∘
      ((Subtype.val : reducedPhaseSpace2D → ℝ × ℝ) ∘ Subtype.val) := funext fun z ↦
    Prod.ext (funext fun i ↦ by fin_cases i; simp [L, reducedGlobalChart2D])
      (funext fun i ↦ by fin_cases i; simp [L, reducedGlobalChart2D])
  have hd1 := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).mdifferentiableAt
    (x := y.1) (by simp)
  have hd2 := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).mdifferentiableAt
    (x := y) (by simp)
  rw [hcomp, mfderiv_comp_apply y L.differentiableAt.mdifferentiableAt (hd1.comp y hd2) u,
    mfderiv_comp_apply y hd1 hd2 u, mfderiv_subtype_val, mfderiv_subtype_val, coe_coe, coe_coe,
    mfderiv_eq_fderiv, L.fderiv, fromTangentSpace_apply, tangentSpaceOpenEquiv_apply y.1,
    tangentSpaceOpenEquiv_apply y u]
  exact Prod.ext (funext fun i ↦ by fin_cases i; exact mul_one _)
    (funext fun i ↦ by fin_cases i; exact mul_one _)

private def prodRealEquivFin1 : (ℝ × ℝ) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) where
  toFun p := (![p.1], ![p.2])
  invFun q := (q.1 0, q.2 0)
  map_add' _ _ := Prod.ext (funext fun i ↦ by fin_cases i; rfl)
    (funext fun i ↦ by fin_cases i; rfl)
  map_smul' _ _ := Prod.ext (funext fun i ↦ by fin_cases i; rfl)
    (funext fun i ↦ by fin_cases i; rfl)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i ↦ by fin_cases i; rfl)
    (funext fun i ↦ by fin_cases i; rfl)
  continuous_toFun :=
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_fst).prodMk
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_snd)
  continuous_invFun := ((continuous_apply 0).comp continuous_fst).prodMk
    ((continuous_apply 0).comp continuous_snd)

private lemma contDiff_polarParam2D : ContDiff ℝ ∞ polarParam2D := by
  have hr : ContDiff ℝ ∞ (fun t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ t.1.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_fst)
  have hρ : ContDiff ℝ ∞ (fun t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ t.1.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_fst)
  have hcos : ContDiff ℝ ∞ (fun t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ Real.cos t.2) :=
    Real.contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun t : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦ Real.sin t.2) :=
    Real.contDiff_sin.comp contDiff_snd
  have hfun : polarParam2D = fun t ↦
      (![t.1.1 0 * Real.cos t.2, t.1.1 0 * Real.sin t.2],
       ![t.1.2 0 * Real.cos t.2, t.1.2 0 * Real.sin t.2]) := funext polarParam2D_def
  rw [hfun]
  refine (contDiff_pi.mpr fun i ↦ ?_).prodMk (contDiff_pi.mpr fun i ↦ ?_)
  · fin_cases i
    · exact hr.mul hcos
    · exact hr.mul hsin
  · fin_cases i
    · exact hρ.mul hcos
    · exact hρ.mul hsin

/-- Global chart `(r, ρ)` on $\mathcal{M}_2 \sslash SO(2) \simeq \mathbb{R}_+ \times \mathbb{R}$
via `polarParam2D` is a `IsNaturalReductionChart` (`main.tex`, L154–156, 233–243). -/
theorem polarParam2D_isNaturalReductionChart {a f : (Fin 2 → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, f p ≠ 0)
    (hf_inv : ∀ (g : SO2) (p : Fin 2 → ℝ), f (g • p) = f p) :
    let _ := constraintSurface2DChartedSpace hf hf0
    IsNaturalReductionChart (I := 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))) (I_Q := 𝓘(ℝ, ℝ × ℝ))
      (I_Θ := 𝓘(ℝ, ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ)) (Subtype.val : phaseSpace2D → _)
      (angMomOnPhaseSpace2D f) (reducedProj2D f) (maggioreTwoForm2D a f ha hf hf0)
      (reducedMaggioreTwoForm2D f hf hf0) (⊤ : TopologicalSpace.Opens reducedPhaseSpace2D)
      reducedGlobalChart2D polarParamOnPhaseSpace2D (fun t : polarDomain2D ↦ t.1.1) := by
  intro _; have _ := constraintSurface2D_isManifold hf hf0
  have hEmbS := constraintSurface2D_isSmoothEmbedding hf hf0
  have hmem0 (t : polarDomain2D) :
      polarParamOnPhaseSpace2D t ∈ angMomOnPhaseSpace2D f ⁻¹' {0} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, angMomOnPhaseSpace2D_apply,
      polarParamOnPhaseSpace2D]; rw [angMom2D_apply, polarParam2D_mem_zero, mul_zero]
  have hparam :
      ContMDiff 𝓘(ℝ, ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞
        polarParamOnPhaseSpace2D :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff phaseSpace2D _).mp
      (contDiff_polarParam2D.contMDiff.comp contMDiff_subtype_val)
  have hπparam :
      ContMDiff 𝓘(ℝ, ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun θ ↦ reducedProj2D f ⟨polarParamOnPhaseSpace2D θ, hmem0 θ⟩) :=
    (contMDiff_reducedProj2D hf hf0).comp (hEmbS.contMDiff_iff_comp.mpr hparam)
  have hchartX : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞
      reducedGlobalChart2D := fun y ↦ by
    have hcomp :
        (⇑(prodRealEquivFin1.toContDiffDiffeomorph ∞) ∘
          (Subtype.val : reducedPhaseSpace2D → ℝ × ℝ) ∘
          (Subtype.val : (⊤ : TopologicalSpace.Opens reducedPhaseSpace2D) →
            reducedPhaseSpace2D)) = reducedGlobalChart2D := by
      rw [ContinuousLinearEquiv.coe_toContDiffDiffeomorph]; rfl
    rw [← hcomp]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ))
      (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
        (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) y)
        (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) y.1))
      ((prodRealEquivFin1.toContDiffDiffeomorph ∞).isLocalDiffeomorph y.1.1)
  have hpull :
      SmoothForm.mpullback polarParamOnPhaseSpace2D hparam (maggioreTwoForm2D a f ha hf hf0) =
        SmoothForm.mpullback (fun θ ↦ reducedProj2D f ⟨polarParamOnPhaseSpace2D θ, hmem0 θ⟩)
          hπparam (reducedMaggioreTwoForm2D f hf hf0) := by
    let g : polarDomain2D → constraintSurface2D f := fun t ↦ ⟨_, hmem0 t⟩
    have hg : ContMDiff _ _ ∞ g := hEmbS.contMDiff_iff_comp.mpr hparam
    apply SmoothBundleForm.ext_eval₂; intro t v w
    have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ t v w) (congrArg
      (SmoothForm.mpullback g hg) (pullback_reducedMaggioreTwoForm2D ha hf hf0 hf_inv))
    simp only [SmoothForm.eval₂_mpullback] at hpt ⊢
    simp_rw [← mfderiv_comp_apply t ((contMDiff_reducedProj2D hf hf0).mdifferentiableAt
      (by simp)) (hg.mdifferentiableAt (by simp)), ← mfderiv_comp_apply t
      (hEmbS.contMDiff.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at hpt
    exact hpt.symm
  refine
    { param_mem_zero := hmem0, proj_mem_domain := fun _ ↦ trivial
      chartX_comp_proj := fun t ↦ by
        obtain ⟨hr, hρ⟩ := polarParam2D_proj t; simp only [reducedGlobalChart2D, reducedProj2D,
          reducedProjAmbient2D, polarParamOnPhaseSpace2D]
        exact Prod.ext (funext fun i ↦ by fin_cases i; exact hr)
          (funext fun i ↦ by fin_cases i; rw [hr, hρ]; rfl)
      coord_isLocalDiffeomorph := TauCeti.isLocalDiffeomorph_subtype_val
      chartX_isLocalDiffeomorph := hchartX
      chartX_injective := fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext (Prod.ext
        (congr_fun (congr_arg Prod.fst h) 0) (congr_fun (congr_arg Prod.snd h) 0)))
      param_contMDiff := hparam
      πparam_contMDiff := hπparam
      surj_on_domain := fun y ↦ by
        obtain ⟨hr, hρ⟩ := polarParam2D_proj ⟨((![y.1.1.1], ![y.1.1.2]), 0), y.1.2⟩
        refine ⟨⟨((![y.1.1.1], ![y.1.1.2]), 0), y.1.2⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp only [reducedProj2D, reducedProjAmbient2D, polarParamOnPhaseSpace2D]
        exact Prod.ext hr (by rw [hr, hρ]; rfl)
      param_surj_on_domain := fun x _ ↦ by
        let q := x.1.1.1
        have hq : q ≠ 0 := (mem_phaseSpace2D _).mp x.1.2
        obtain ⟨α, hp⟩ := (mem_constraintSurface2D_iff_exists_smul hf0 x.1).mp x.2
        let z : ℂ := ⟨q 0, q 1⟩
        have hz : z ≠ 0 := fun hz0 ↦ hq (by
          ext i; fin_cases i
          · exact congrArg Complex.re hz0
          · exact congrArg Complex.im hz0)
        have hznorm : ‖z‖ = euclidNorm2D q := Complex.norm_eq_sqrt_sq_add_sq z
        have hr_pos : 0 < euclidNorm2D q := euclidNorm2D_pos hq
        have hr_ne : euclidNorm2D q ≠ 0 := hr_pos.ne'
        have hcos : euclidNorm2D q * Real.cos (Complex.arg z) = q 0 := by
          rw [Complex.cos_arg hz, hznorm]; exact mul_div_cancel₀ _ hr_ne
        have hsin : euclidNorm2D q * Real.sin (Complex.arg z) = q 1 := by
          rw [Complex.sin_arg, hznorm]; exact mul_div_cancel₀ _ hr_ne
        refine ⟨⟨((![euclidNorm2D q], ![α * euclidNorm2D q]), Complex.arg z), hr_pos⟩,
          Subtype.ext (Prod.ext ?_ ?_)⟩
        · dsimp only [polarParamOnPhaseSpace2D]
          rw [polarParam2D_def]
          ext i; fin_cases i
          · exact hcos
          · exact hsin
        · dsimp only [polarParamOnPhaseSpace2D]
          rw [polarParam2D_def, hp]
          ext i; fin_cases i
          · change (α * euclidNorm2D q) * Real.cos z.arg = α * q 0
            rw [mul_assoc, hcos]
          · change (α * euclidNorm2D q) * Real.sin z.arg = α * q 1
            rw [mul_assoc, hsin]
      pullback_compat := hpull
      darboux_preserved := fun hdarb ↦ by
        have hf_rho (ρ : ℝ) : f ![ρ, 0] = 1 := by
          let x₀ : phaseSpace2D := ⟨(![1, 0], ![ρ, 0]), by simp⟩
          let v₀ : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x₀ := (![1, 0], 0)
          let w₀ : TangentSpace 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) x₀ := (0, ![1, 0])
          have hpt := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ x₀ v₀ w₀) hdarb
          rw [SmoothForm.eval₂_mpullback, maggioreTwoForm2D_eval₂,
            SymplecticForm.fromTangentSpace_constSmooth_apply, gupLinearSymplecticForm_apply,
            mfderiv_subtype_val, coe_coe, fromTangentSpace_apply, fromTangentSpace_apply,
            tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply] at hpt
          simp only [gupBilinForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, inv_one, one_pow, mul_zero, zero_mul, add_zero,
            mul_one, x₀, v₀, w₀] at hpt; exact inv_eq_one.mp (neg_inj.mp (by linarith))
        apply SmoothBundleForm.ext_eval₂; intro y v w
        rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
          reducedMaggioreTwoForm2D_eval₂, SymplecticForm.fromTangentSpace_constSmooth_apply,
          gupLinearSymplecticForm_apply, mfderiv_reducedGlobalChart2D,
          mfderiv_reducedGlobalChart2D, hf_rho y.1.1.2]
        simp [gupBilinForm_apply]; ring }

end Papers.arxiv_2511_20440

end
