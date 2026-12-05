module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2504_03542.ChalmersMetcalf
public import Papers.arxiv_2504_03542.PolytopeNorms
public import Papers.arxiv_2504_03542.RealSubspaces

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2504_03542.RealFormPolytope
import Papers.arxiv_2504_03542.RealPolytopeApprox

/-!
# $2$-Strong Uniqueness of Minimal Projections in Real Subspaces and $\ell_1^n$

Formalization of $2$-strong uniqueness for unique minimal projections onto real subspaces of
complex polytope spaces with real vertices and adjoint complex polytope spaces with real facets,
together with applications to hyperplanes of $\ell_1^n$ and $1$-dimensional subspaces of
$\ell_\infty^n$ and $\ell_1^n$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset

public section

/-! ### Conjugation of projections under linear isometry equivalences -/

/-- Linear isometry equivalence conjugating continuous linear operators `X →L[𝕜] Y` by a linear
isometry equivalence `e : X ≃ₗᵢ[𝕜] X'`. -/
@[expose] noncomputable def projConjEquiv {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (e : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) :
    (X →L[𝕜] Y) ≃ₗᵢ[𝕜] (X' →L[𝕜] Y.map e.toLinearMap) :=
  let toCLM (P : X →L[𝕜] Y) : X' →L[𝕜] Y.map e.toLinearMap :=
    { toFun := fun x' ↦ ⟨e (P (e.symm x') : X), ⟨_, (P (e.symm x')).2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      cont := Continuous.subtype_mk
        (e.continuous.comp (continuous_subtype_val.comp (P.continuous.comp e.symm.continuous)))
        (fun x' ↦ ⟨_, (P (e.symm x')).2, rfl⟩) }
  { toFun := toCLM
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext (by simp [toCLM])
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext (by simp [toCLM])
    invFun := fun Q ↦
      { toFun := fun x ↦
          ⟨e.symm (Q (e x) : X'), by rcases (Q (e x)).2 with ⟨y, hy, hyz⟩; simpa [← hyz] using hy⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp)
        cont := Continuous.subtype_mk
          (e.symm.continuous.comp (continuous_subtype_val.comp (Q.continuous.comp e.continuous)))
          (fun x ↦ by rcases (Q (e x)).2 with ⟨y, hy, hyz⟩; simpa [← hyz] using hy) }
    left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext (by simp [toCLM])
    right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext (by simp [toCLM])
    norm_map' := fun P ↦ le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x' ↦ by
        change ‖e (P (e.symm x') : X)‖ ≤ ‖P‖ * ‖x'‖
        rw [e.norm_map]; exact (P.le_opNorm (e.symm x')).trans_eq (by rw [e.symm.norm_map]))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        have hval : ‖P x‖ = ‖toCLM P (e x)‖ := by
          change ‖(P x : X)‖ = ‖e (P (e.symm (e x)) : X)‖; rw [e.norm_map, e.symm_apply_apply]
        rw [hval]; exact ((toCLM P).le_opNorm (e x)).trans_eq (by rw [e.norm_map]; rfl)) }

/-- Definitional ambient-vector formula for `projConjEquiv`. -/
theorem projConjEquiv_def {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (e : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) (x' : X') :
    ((projConjEquiv e Y P x' : Y.map e.toLinearMap) : X') = e (P (e.symm x') : X) := rfl

/-- Evaluation formula for the underlying ambient vector of `projConjEquiv`. -/
@[simp]
theorem projConjEquiv_apply_coe {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (e : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) (x' : X') :
    ((projConjEquiv e Y P x' : Y.map e.toLinearMap) : X') = e (P (e.symm x') : X) := rfl

/-- `projConjEquiv e Y P` is a linear projection onto `Y.map e.toLinearMap` iff `P` is a linear
projection onto `Y`. -/
theorem isLinearProj_projConjEquiv_iff {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (e : X ≃ₗᵢ[𝕜] X') {Y : Submodule 𝕜 X} (P : X →L[𝕜] Y) :
    IsLinearProj (Y.map e.toLinearMap) (projConjEquiv e Y P) ↔ IsLinearProj Y P := by
  rw [isLinearProj_iff, isLinearProj_iff]
  refine ⟨fun h y ↦ Subtype.ext ?_, fun h z ↦ Subtype.ext ?_⟩
  · have hz := congrArg Subtype.val (h ⟨e y.1, ⟨y.1, y.2, rfl⟩⟩)
    simp only [projConjEquiv_apply_coe, e.symm_apply_apply] at hz; exact e.injective hz
  · rcases z.2 with ⟨y, hy, hyz⟩; rw [← hyz]
    change e (P (e.symm (e y)) : X) = e y; rw [e.symm_apply_apply]
    exact congrArg e (congrArg Subtype.val (h ⟨y, hy⟩))

/-- `projConjEquiv e Y P` is a minimal projection onto `Y.map e.toLinearMap` iff `P` is a minimal
projection onto `Y`. -/
theorem isMinimalProj_projConjEquiv_iff {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
    (e : X ≃ₗᵢ[𝕜] X') {Y : Submodule 𝕜 X} (P : X →L[𝕜] Y) :
    IsMinimalProj (Y.map e.toLinearMap) (projConjEquiv e Y P) ↔ IsMinimalProj Y P := by
  simp only [isMinimalProj_def, isLinearProj_projConjEquiv_iff, (projConjEquiv e Y).norm_map]
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, fun Q hQ ↦ ?_⟩, fun ⟨hP, hmin⟩ ↦ ⟨hP, fun Q' hQ' ↦ ?_⟩⟩
  · simpa only [(projConjEquiv e Y).norm_map] using
      hmin (projConjEquiv e Y Q) ((isLinearProj_projConjEquiv_iff e Q).mpr hQ)
  · obtain ⟨Q, rfl⟩ := (projConjEquiv e Y).surjective Q'
    rw [isLinearProj_projConjEquiv_iff] at hQ'
    simpa only [(projConjEquiv e Y).norm_map] using hmin Q hQ'

/-- `projConjEquiv e Y P` is an `α`-strongly unique minimal projection onto `Y.map e.toLinearMap`
iff `P` is an `α`-strongly unique minimal projection onto `Y`. -/
theorem isStronglyUniqueMinimalProj_projConjEquiv_iff {𝕜 X X' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] (e : X ≃ₗᵢ[𝕜] X') {Y : Submodule 𝕜 X}
    {α : ℝ} (P : X →L[𝕜] Y) :
    IsStronglyUniqueMinimalProj (Y.map e.toLinearMap) α (projConjEquiv e Y P) ↔
      IsStronglyUniqueMinimalProj Y α P := by
  simp only [isStronglyUniqueMinimalProj_def, isStronglyUniqueMinimalProjWith_def,
    isLinearProj_projConjEquiv_iff, (projConjEquiv e Y).norm_map]
  refine ⟨fun ⟨r, hP, hα, hr, hle⟩ ↦ ⟨r, hP, hα, hr, fun Q hQ ↦ ?_⟩,
    fun ⟨r, hP, hα, hr, hle⟩ ↦ ⟨r, hP, hα, hr, fun Q' hQ' ↦ ?_⟩⟩
  · have hstep := hle (projConjEquiv e Y Q) ((isLinearProj_projConjEquiv_iff e Q).mpr hQ)
    rwa [← map_sub, (projConjEquiv e Y).norm_map, (projConjEquiv e Y).norm_map] at hstep
  · obtain ⟨Q, rfl⟩ := (projConjEquiv e Y).surjective Q'
    rw [isLinearProj_projConjEquiv_iff] at hQ'
    simpa only [← map_sub, (projConjEquiv e Y).norm_map] using hle Q hQ'

private lemma unique_isMinimalProj_projConjEquiv_iff {𝕜 X X' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] (e : X ≃ₗᵢ[𝕜] X') {Y : Submodule 𝕜 X}
    (P : X →L[𝕜] Y) :
    (∀ Q' : X' →L[𝕜] Y.map e.toLinearMap,
        IsMinimalProj (Y.map e.toLinearMap) Q' → Q' = projConjEquiv e Y P) ↔
      (∀ Q : X →L[𝕜] Y, IsMinimalProj Y Q → Q = P) := by
  refine ⟨fun h Q hQ ↦ (projConjEquiv e Y).injective
      (h (projConjEquiv e Y Q) ((isMinimalProj_projConjEquiv_iff e Q).mpr hQ)),
    fun h Q' hQ' ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := (projConjEquiv e Y).surjective Q'
  rw [isMinimalProj_projConjEquiv_iff] at hQ'; exact congrArg (projConjEquiv e Y) (h Q hQ')

/-! ### Private real/imaginary operator parts and coordinate helpers -/

private lemma imagPartOf_add {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x y : X) :
    imagPartOf b (x + y) = imagPartOf b x + imagPartOf b y := by
  apply b.repr.injective; ext i; simp

private lemma repr_smul_real {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (r : ℝ) (x : X) (i : ι) :
    b.repr (r • x) i = (r : ℂ) * b.repr x i := by
  rw [← algebraMap_smul ℂ r x, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl

private lemma realPartOf_smul_complex {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (c : ℂ) (x : X) :
    realPartOf b (c • x) = c.re • realPartOf b x - c.im • imagPartOf b x := by
  apply b.repr.injective; ext i
  rw [repr_realPartOf, map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_smul_real, repr_smul_real,
    repr_realPartOf, repr_imagPartOf, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re]; push_cast; ring

private lemma imagPartOf_smul_complex {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (c : ℂ) (x : X) :
    imagPartOf b (c • x) = c.re • imagPartOf b x + c.im • realPartOf b x := by
  apply b.repr.injective; ext i
  rw [repr_imagPartOf, map_add, Finsupp.coe_add, Pi.add_apply, repr_smul_real, repr_smul_real,
    repr_imagPartOf, repr_realPartOf, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_im]; push_cast; ring

private noncomputable def opRealPart {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) : X →L[ℂ] Y :=
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        ⟨realPartOf b (L (realPartOf b x) : X), hY.realPartOf_mem (L _).2⟩ +
          Complex.I • ⟨realPartOf b (L (imagPartOf b x) : X), hY.realPartOf_mem (L _).2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Submodule.coe_smul, realPartOf_add, imagPartOf_add,
          map_add, smul_add]; module
      map_smul' := fun c _ ↦ Subtype.ext <| by
        have hR (r : ℝ) (z : X) : realPartOf b (L (r • z) : X) = r • realPartOf b (L z : X) := by
          have hL : (L (r • z) : X) = (r : ℂ) • (L z : X) := by
            rw [← algebraMap_smul ℂ r z, map_smul]; rfl
          rw [hL, ← Complex.coe_algebraMap, algebraMap_smul, realPartOf_smul_real]
        have hsmul (r : ℝ) (z : X) : r • z = (r : ℂ) • z := (algebraMap_smul ℂ r z).symm
        simp only [RingHom.id_apply, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
          realPartOf_smul_complex, imagPartOf_smul_complex, map_sub, map_add, realPartOf_sub,
          realPartOf_add, hR]
        simp only [hsmul]
        conv_rhs => rw [← Complex.re_add_im c]
        simp only [add_smul, smul_add, smul_smul]
        rw [show ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * Complex.I =
            -(c.im : ℂ) + Complex.I * (c.re : ℂ) by rw [add_mul, mul_assoc, Complex.I_mul_I]; ring]
        rw [show (c.im : ℂ) * Complex.I = Complex.I * (c.im : ℂ) from mul_comm _ _]
        module }

private lemma opRealPart_apply_of_mem_realSpan {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) {v : X} (hv : v ∈ realSpan b) :
    (opRealPart b hY L v : X) = realPartOf b (L v : X) := by
  have him : imagPartOf b v = 0 := by
    apply b.repr.injective; ext i; simp [(mem_realSpan_iff b).mp hv i]
  change realPartOf b (L (realPartOf b v) : X) +
      Complex.I • realPartOf b (L (imagPartOf b v) : X) = realPartOf b (L v : X)
  rw [(realPartOf_eq_self_iff b).mpr hv, him, map_zero, Submodule.coe_zero,
    realPartOf_zero, smul_zero, add_zero]

private lemma opRealPart_isReal {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) {v : X} (hv : v ∈ realSpan b) : (opRealPart b hY L v : X) ∈ realSpan b :=
  (opRealPart_apply_of_mem_realSpan b hY L hv) ▸ realPartOf_mem_realSpan b _

private noncomputable def opImagPart {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) : X →L[ℂ] Y := opRealPart b hY ((-Complex.I) • L)

private lemma opImagPart_apply_of_mem_realSpan {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) {v : X} (hv : v ∈ realSpan b) :
    (opImagPart b hY L v : X) = imagPartOf b (L v : X) := by
  rw [opImagPart, opRealPart_apply_of_mem_realSpan b hY _ hv, imagPartOf_eq_realPartOf_neg_I_smul]
  rfl

private lemma opImagPart_isReal {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) {v : X} (hv : v ∈ realSpan b) : (opImagPart b hY L v : X) ∈ realSpan b :=
  (opImagPart_apply_of_mem_realSpan b hY L hv) ▸ imagPartOf_mem_realSpan b _

private lemma opRealPart_add_I_smul_opImagPart {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    (L : X →L[ℂ] Y) : opRealPart b hY L + Complex.I • opImagPart b hY L = L := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  have hlin : (Y.subtypeL.comp (opRealPart b hY L + Complex.I • opImagPart b hY L)).toLinearMap =
      (Y.subtypeL.comp L).toLinearMap := b.ext fun i ↦ by
    have hbi : b i ∈ realSpan b := Submodule.subset_span ⟨i, rfl⟩
    change (opRealPart b hY L (b i) : X) + Complex.I • (opImagPart b hY L (b i) : X) = (L (b i) : X)
    rw [opRealPart_apply_of_mem_realSpan b hY L hbi,
      opImagPart_apply_of_mem_realSpan b hY L hbi, realPartOf_add_I_smul_imagPartOf]
  exact LinearMap.congr_fun hlin x

private lemma isLinearProj_opRealPart {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    {P : X →L[ℂ] Y} (hP : IsLinearProj Y P) : IsLinearProj Y (opRealPart b hY P) := by
  rw [isLinearProj_iff]; intro y; apply Subtype.ext
  have hPu := congrArg Subtype.val (hP.apply ⟨realPartOf b y.1, hY.realPartOf_mem y.2⟩)
  have hPv := congrArg Subtype.val (hP.apply ⟨imagPartOf b y.1, hY.imagPartOf_mem y.2⟩)
  change realPartOf b (P (realPartOf b y.1) : X) +
      Complex.I • realPartOf b (P (imagPartOf b y.1) : X) = y.1
  rw [hPu, hPv, (realPartOf_eq_self_iff b).mpr (realPartOf_mem_realSpan b _),
    (realPartOf_eq_self_iff b).mpr (imagPartOf_mem_realSpan b _), realPartOf_add_I_smul_imagPartOf]

private lemma opRealPart_mem_projAnnihilator {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    {L : X →L[ℂ] Y} (hL : L ∈ projAnnihilator Y) : opRealPart b hY L ∈ projAnnihilator Y := by
  rw [mem_projAnnihilator_iff]; intro y; apply Subtype.ext
  have hLu := congrArg Subtype.val ((mem_projAnnihilator_iff.mp hL) ⟨_, hY.realPartOf_mem y.2⟩)
  have hLv := congrArg Subtype.val ((mem_projAnnihilator_iff.mp hL) ⟨_, hY.imagPartOf_mem y.2⟩)
  change realPartOf b (L (realPartOf b y.1) : X) +
      Complex.I • realPartOf b (L (imagPartOf b y.1) : X) = 0
  simp [hLu, hLv]

/-! ### Theorem `twrprojreal`: $2$-strong uniqueness of minimal projections onto real subspaces -/

private lemma twrprojreal_core {ι X : Type*} [Finite ι] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (b : Module.Basis ι ℂ X) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (u : Fin N → X)
    (f : Fin M → StrongDual ℂ X) (hu_real : ∀ j, u j ∈ realSpan b) (hu_le : ∀ j, ‖u j‖ ≤ 1)
    (hf_real : ∀ k, IsRealFunctionalOf b (f k).toLinearMap) (hf_le : ∀ k, ‖f k‖ ≤ 1)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y)
    (hnorm_real : ∀ L : X →L[ℂ] Y, (∀ v ∈ realSpan b, (L v : X) ∈ realSpan b) →
      ∃ j k, ‖L‖ ≤ ‖f k (L (u j) : X)‖)
    {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P) (hP_real : ∀ v ∈ realSpan b, (P v : X) ∈ realSpan b)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) :
    IsStronglyUniqueMinimalProj Y 2 P := by
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  have : FiniteDimensional ℂ (X →L[ℂ] Y) := ContinuousLinearMap.finiteDimensional
  by_cases hY_bot : Y = ⊥
  · rw [isStronglyUniqueMinimalProj_iff]
    refine ⟨isLinearProj_iff.mp hP.isLinearProj, by norm_num, 1, zero_lt_one, fun Q _ ↦ ?_⟩
    have : Subsingleton Y := Submodule.subsingleton_iff_eq_bot.mpr hY_bot
    simp [ContinuousLinearMap.ext (fun _ ↦ Subsingleton.elim (Q _) (P _) : ∀ x, Q x = P x)]
  have hY_nontriv : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY_bot
  have hNM : 0 < N * M := mul_pos hN hM
  let e : Fin N × Fin M ≃ Fin (N * M) := finProdFinEquiv
  let Φ : (X →L[ℂ] Y) →ₗ[ℂ] (Fin (N * M) → ℂ) :=
    { toFun := fun L idx ↦ f (e.symm idx).2 (L (u (e.symm idx).1) : X)
      map_add' := fun _ _ ↦ by ext idx; simp [map_add]
      map_smul' := fun _ _ ↦ by ext idx; simp [map_smul] }
  have hΦ_le : ∀ L : X →L[ℂ] Y, ‖Φ L‖ ≤ ‖L‖ := fun L ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg L)).mpr fun idx ↦ ((f _).le_opNorm _).trans <| by
      simpa [one_mul, mul_one] using mul_le_mul (hf_le _)
        ((L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (hu_le _)))
        (norm_nonneg _) zero_le_one
  have hΦ_real_eq : ∀ L : X →L[ℂ] Y, (∀ v ∈ realSpan b, (L v : X) ∈ realSpan b) →
      ‖Φ L‖ = ‖L‖ := fun L hL_real ↦ by
    refine le_antisymm (hΦ_le L) ?_
    obtain ⟨j, k, hjk⟩ := hnorm_real L hL_real
    have hpi := norm_le_pi_norm (Φ L) (e (j, k))
    change ‖f (e.symm (e (j, k))).2 (L (u (e.symm (e (j, k))).1) : X)‖ ≤ ‖Φ L‖ at hpi
    rw [e.symm_apply_apply] at hpi; exact hjk.trans hpi
  have hΦ_vecRe : ∀ L : X →L[ℂ] Y, vecRe (Φ L) = Φ (opRealPart b hY L) := fun L ↦ by
    ext idx; let L₁ := opRealPart b hY L; let L₂ := opImagPart b hY L
    have h1_im : (f (e.symm idx).2 (L₁ (u (e.symm idx).1) : X)).im = 0 :=
      hf_real _ _ (opRealPart_isReal b hY L (hu_real _))
    have h2_im : (f (e.symm idx).2 (L₂ (u (e.symm idx).1) : X)).im = 0 :=
      hf_real _ _ (opImagPart_isReal b hY L (hu_real _))
    have heval : Φ L idx = f (e.symm idx).2 (L₁ (u (e.symm idx).1) : X) +
        Complex.I * f (e.symm idx).2 (L₂ (u (e.symm idx).1) : X) := by
      change f (e.symm idx).2 (L (u (e.symm idx).1) : X) = _
      nth_rw 1 [← opRealPart_add_I_smul_opImagPart b hY L]; simp [L₁, L₂, map_add, map_smul]
    simp only [vecRe_apply, Φ]; rw [heval]; dsimp only [L₁] at h1_im ⊢
    exact Complex.ext (by simp [h2_im]) h1_im.symm
  have hΦ_vecIm : ∀ L : X →L[ℂ] Y, vecIm (Φ L) = Φ (opImagPart b hY L) := fun L ↦ by
    ext idx
    have h1 : vecIm (Φ L) idx = (vecRe ((-Complex.I) • Φ L)) idx := by simp
    rw [h1, ← map_smul Φ (-Complex.I) L, hΦ_vecRe]; rfl
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro L hL0
    have h1 : opRealPart b hY L = 0 := norm_eq_zero.mp <| by
      rw [← hΦ_real_eq _ (fun _ hv ↦ opRealPart_isReal b hY L hv), ← hΦ_vecRe, hL0,
        show vecRe (0 : Fin (N * M) → ℂ) = 0 from funext fun _ ↦ by simp, norm_zero]
    have h2 : opImagPart b hY L = 0 := norm_eq_zero.mp <| by
      rw [← hΦ_real_eq _ (fun _ hv ↦ opImagPart_isReal b hY L hv), ← hΦ_vecIm, hL0,
        show vecIm (0 : Fin (N * M) → ℂ) = 0 from funext fun _ ↦ by simp, norm_zero]
    rw [← opRealPart_add_I_smul_opImagPart b hY L, h1, h2, smul_zero, add_zero]
  let W : Submodule ℂ (Fin (N * M) → ℂ) := (projAnnihilator Y).map Φ
  let bPi := Pi.basisFun ℂ (Fin (N * M))
  have hW_real : IsRealSubspaceOf bPi W := by
    rw [isRealSubspaceOf_one_iff_three]; rintro _ ⟨L, hL, rfl⟩
    rw [realPartOf_pi_basisFun, hΦ_vecRe]
    exact ⟨opRealPart b hY L, opRealPart_mem_projAnnihilator b hY hL, rfl⟩
  have hΦP_real : Φ P ∈ realSpan bPi := by
    rw [mem_realSpan_iff]; intro idx; simpa [bPi, Φ] using hf_real _ _ (hP_real _ (hu_real _))
  have hΦP_not_mem : Φ P ∉ W := by
    rintro ⟨L, hL, hLP⟩; obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have h0 := mem_projAnnihilator_iff.mp hL y
    rw [hΦ_inj hLP, hP.isLinearProj.apply y] at h0; exact hy h0
  have hΦP_norm : ‖Φ P‖ = ‖P‖ := hΦ_real_eq P hP_real
  have hP_pos : 0 < ‖Φ P‖ :=
    hΦP_norm ▸ lt_of_lt_of_le zero_lt_one (one_le_norm_of_isLinearProj hP.isLinearProj)
  have hre_sub (L : X →L[ℂ] Y) (hL : L ∈ projAnnihilator Y) :
      ‖P‖ ≤ ‖P - opRealPart b hY L‖ ∧ ‖P - opRealPart b hY L‖ ≤ ‖Φ P - Φ L‖ := by
    let L₁ := opRealPart b hY L
    have hL₁ : L₁ ∈ projAnnihilator Y := opRealPart_mem_projAnnihilator b hY hL
    have hproj : IsLinearProj Y (P - L₁) := isLinearProj_iff.mpr fun y ↦ by
      simp [hP.isLinearProj.apply y, mem_projAnnihilator_iff.mp hL₁ y]
    have hre_le : ‖Φ (P - L₁)‖ ≤ ‖Φ P - Φ L‖ := by
      rw [map_sub, ← hΦ_vecRe, pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro idx
      have hP_im : (Φ P idx).im = 0 := by simpa [Φ] using hf_real _ _ (hP_real _ (hu_real _))
      have heq : Φ P idx - vecRe (Φ L) idx = ((Φ P idx - Φ L idx).re : ℂ) :=
        Complex.ext (by simp) (by simp [hP_im])
      rw [Pi.sub_apply, heq, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (Φ P - Φ L) idx)
    exact ⟨hP.norm_le hproj, (hΦ_real_eq (P - L₁) fun v hv ↦
      (realSpan b).sub_mem (hP_real v hv) (opRealPart_isReal b hY L hv)).symm.trans_le hre_le⟩
  have huniq_W : NormedSpace.metricProjSet (W : Set (Fin (N * M) → ℂ)) (Φ P) = {0} := by
    simp only [Set.eq_singleton_iff_unique_mem,
      NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, W.zero_mem⟩]
    refine ⟨⟨W.zero_mem, ?_⟩, fun w ⟨hwW, hw_min⟩ ↦ ?_⟩
    · rintro _ ⟨L, hL, rfl⟩; rw [sub_zero, hΦP_norm]; exact (hre_sub L hL).1.trans (hre_sub L hL).2
    · rcases hwW with ⟨L, hL, rfl⟩
      have hle_P : ‖Φ P - Φ L‖ ≤ ‖Φ P‖ := by simpa using hw_min 0 W.zero_mem
      let L₁ := opRealPart b hY L; let L₂ := opImagPart b hY L
      have hL₁_mem : L₁ ∈ projAnnihilator Y := opRealPart_mem_projAnnihilator b hY hL
      have hL₂_mem : L₂ ∈ projAnnihilator Y :=
        opRealPart_mem_projAnnihilator b hY ((projAnnihilator Y).smul_mem (-Complex.I) hL)
      have hproj₁ : IsLinearProj Y (P - L₁) := isLinearProj_iff.mpr fun y ↦ by
        simp [hP.isLinearProj.apply y, mem_projAnnihilator_iff.mp hL₁_mem y]
      have hL₁_zero : L₁ = 0 := sub_eq_self.mp <| huniq (P - L₁)
        (isMinimalProj_iff.mpr ⟨isLinearProj_iff.mp hproj₁, fun _ hQ ↦
          ((hre_sub L hL).2.trans (hle_P.trans_eq hΦP_norm)).trans
            (hP.norm_le (isLinearProj_iff.mpr hQ))⟩)
      have hL_eq : L = Complex.I • L₂ := by
        simpa [L₁, L₂, hL₁_zero] using (opRealPart_add_I_smul_opImagPart b hY L).symm
      have hmax_zero : ∀ idx : Fin (N * M), ‖Φ P idx‖ = ‖Φ P‖ → Φ L₂ idx = 0 := by
        intro idx hidx
        have hP_im : (Φ P idx).im = 0 := by simpa [Φ] using hf_real _ _ (hP_real _ (hu_real _))
        have hL₂_im : (Φ L₂ idx).im = 0 := by
          simpa [Φ] using hf_real _ _ (opImagPart_isReal b hY L (hu_real _))
        have hsq_eq : ‖(Φ P - Φ L) idx‖ ^ 2 = (Φ P idx).re ^ 2 + (Φ L₂ idx).re ^ 2 := by
          rw [Pi.sub_apply, hL_eq, map_smul, Pi.smul_apply, smul_eq_mul,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hP_im, hL₂_im]; ring
        have hsq_le : (Φ P idx).re ^ 2 + (Φ L₂ idx).re ^ 2 ≤ ‖Φ P‖ ^ 2 :=
          hsq_eq ▸ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_le_pi_norm (Φ P - Φ L) idx).trans hle_P) 2
        have hP_sq : ‖Φ P idx‖ ^ 2 = (Φ P idx).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hP_im]; ring
        refine Complex.ext ?_ hL₂_im
        rw [Complex.zero_re]; nlinarith [sq_nonneg (Φ L₂ idx).re, hidx ▸ hP_sq]
      let Ssub : Finset (Fin (N * M)) := Finset.univ.filter fun idx ↦ ‖Φ P idx‖ < ‖Φ P‖
      let Msub : ℝ := if hS : Ssub.Nonempty then Ssub.sup' hS (fun idx ↦ ‖Φ P idx‖) else 0
      have hMsub_lt : Msub < ‖Φ P‖ := by
        dsimp [Msub]; split_ifs with hS
        · obtain ⟨idx, hidx, hmax⟩ := Ssub.exists_mem_eq_sup' hS (fun idx ↦ ‖Φ P idx‖)
          exact hmax ▸ (Finset.mem_filter.mp hidx).2
        · exact hP_pos
      let r : ℝ := (‖Φ P‖ - Msub) / (‖L₂‖ + 1)
      have hr_pos : 0 < r := div_pos (sub_pos.mpr hMsub_lt) (by positivity)
      have hP_rL₂_norm : ‖P - (r : ℂ) • L₂‖ ≤ ‖P‖ := by
        have hreal : ∀ v ∈ realSpan b, ((P - (r : ℂ) • L₂) v : X) ∈ realSpan b := fun v hv ↦ by
          change (P v : X) - ((r : ℂ) • L₂ v : X) ∈ realSpan b
          rw [show ((r : ℂ) • L₂ v : X) = r • (L₂ v : X) from (algebraMap_smul ℂ r _).symm]
          exact (realSpan b).sub_mem (hP_real v hv)
            ((realSpan b).smul_mem r (opImagPart_isReal b hY L hv))
        rw [← hΦ_real_eq _ hreal, ← hΦP_norm, map_sub, map_smul,
          pi_norm_le_iff_of_nonneg (norm_nonneg (Φ P))]
        intro idx; rcases lt_or_eq_of_le (norm_le_pi_norm (Φ P) idx) with hlt | heq
        · have hidxS : idx ∈ Ssub := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hlt⟩
          have hle_M : ‖Φ P idx‖ ≤ Msub := by
            simp only [Msub, show Ssub.Nonempty from ⟨idx, hidxS⟩, ↓reduceDIte]
            exact Finset.le_sup' (fun i ↦ ‖Φ P i‖) hidxS
          have hfrac : r * ‖L₂‖ ≤ ‖Φ P‖ - Msub := by
            dsimp [r]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [sub_pos.mpr hMsub_lt]
          have h2 : ‖((r : ℂ) • Φ L₂) idx‖ ≤ ‖Φ P‖ - Msub := by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr_pos.le]
            exact (mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (Φ L₂) idx).trans (hΦ_le L₂)) hr_pos.le).trans hfrac
          exact (norm_sub_le _ _).trans ((add_le_add hle_M h2).trans_eq (by ring))
        · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmax_zero idx heq, mul_zero, sub_zero, heq]
      have hL₂_zero : L₂ = 0 := by
        have hproj_r : IsLinearProj Y (P - (r : ℂ) • L₂) := isLinearProj_iff.mpr fun y ↦ by
          simp [hP.isLinearProj.apply y, mem_projAnnihilator_iff.mp hL₂_mem y]
        exact (smul_eq_zero.mp (sub_eq_self.mp <| huniq (P - (r : ℂ) • L₂) (isMinimalProj_iff.mpr
          ⟨isLinearProj_iff.mp hproj_r, fun _ hQ ↦
            hP_rL₂_norm.trans (hP.norm_le (isLinearProj_iff.mpr hQ))⟩))).resolve_left
          (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      rw [hL_eq, hL₂_zero, smul_zero, map_zero]
  have hf_pi := (isEssentialFacetSystem_pi hNM).isFacetSystem
  have hf_pi_real : ∀ k : Fin (N * M),
      IsRealFunctionalOf bPi (ContinuousLinearMap.proj (R := ℂ) k).toLinearMap := fun k v hv ↦ by
    simpa [bPi, Pi.basisFun_repr] using (mem_realSpan_iff bPi).mp hv k
  obtain ⟨-, r₀, hr₀_pos, hr₀⟩ := NormedSpace.isStronglyUniqueBestApprox_two_iff.mp
    (twrpolytope_of_isFacetSystem bPi hf_pi hf_pi_real W hW_real
      hΦP_real hΦP_not_mem huniq_W).2.1
  obtain ⟨K, hK_pos, hK⟩ := Φ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hΦ_inj)
  let c : ℝ := (K : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by exact_mod_cast hK_pos)
  rw [isStronglyUniqueMinimalProj_iff]
  refine ⟨isLinearProj_iff.mp hP.isLinearProj, by norm_num, r₀ * c ^ 2,
    mul_pos hr₀_pos (sq_pos_of_pos hc_pos), fun Q hQ ↦ ?_⟩
  simp only [Real.rpow_two]
  let L : X →L[ℂ] Y := P - Q
  have hL_ann : L ∈ projAnnihilator Y := mem_projAnnihilator_iff.mpr fun y ↦ by
    simp [L, hP.isLinearProj.apply y, hQ y]
  have hW_ineq := hr₀ (Φ L) ⟨L, hL_ann, rfl⟩
  simp only [sub_zero, ← map_sub, show P - L = Q from sub_sub_cancel P Q] at hW_ineq
  have hc_sq : c ^ 2 * ‖Q - P‖ ^ 2 ≤ ‖Φ L‖ ^ 2 := by
    rw [norm_sub_rev, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg L))
      (by simpa [c, dist_zero_right] using hK.mul_le_dist L 0) 2
  calc ‖P‖ ^ 2 + r₀ * c ^ 2 * ‖Q - P‖ ^ 2
      = ‖Φ P‖ ^ 2 + r₀ * (c ^ 2 * ‖Q - P‖ ^ 2) := by rw [hΦP_norm]; ring
    _ ≤ ‖Φ P‖ ^ 2 + r₀ * ‖Φ L‖ ^ 2 := by gcongr
    _ ≤ ‖Φ Q‖ ^ 2 := hW_ineq
    _ ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΦ_le Q) 2

private lemma opRealPart_norm_le_of_isVertexSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X}
    (hu : IsVertexSystem u) (hu_real : ∀ j : Fin N, u j ∈ realSpan b)
    {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y) (P : X →L[ℂ] Y) :
    ‖opRealPart b hY P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_
  obtain ⟨a, ha_eq, ha_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu x
  have hPre_uj (j : Fin N) : ‖opRealPart b hY P (u j)‖ ≤ ‖P‖ := by
    change ‖(opRealPart b hY P (u j) : X)‖ ≤ ‖P‖
    rw [opRealPart_apply_of_mem_realSpan b hY P (hu_real j)]
    exact (norm_realPartOf_le_of_isVertexSystem b hu hu_real _).trans
      ((P.le_opNorm (u j)).trans (mul_le_of_le_one_right (norm_nonneg P)
        (norm_le_one_of_isVertexSystem hu j)))
  calc ‖opRealPart b hY P x‖ = ‖∑ j : Fin N, a j • opRealPart b hY P (u j)‖ := by
        nth_rw 1 [ha_eq]; simp [map_sum, map_smul]
    _ ≤ ∑ j : Fin N, ‖a j‖ * ‖P‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hPre_uj j) (norm_nonneg _))
    _ = ‖P‖ * ‖x‖ := by rw [← Finset.sum_mul, ← ha_norm, mul_comm]

private lemma opRealPart_norm_le_of_isFacetSystem {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y) (P : X →L[ℂ] Y) :
    ‖opRealPart b hY P‖ ≤ ‖P‖ := by
  have : FiniteDimensional ℂ X := Module.Finite.of_basis b
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_
  obtain ⟨k, hk⟩ := hf.exists_norm_eq (opRealPart b hY P x : X)
  let gk : StrongDual ℂ X := (f k).comp (Y.subtypeL.comp P)
  let gkRe : StrongDual ℂ X := (f k).comp (Y.subtypeL.comp (opRealPart b hY P))
  have hg_norm : ‖gk‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z ↦
    ((f k).le_opNorm _).trans <| by
      simpa [one_mul] using mul_le_mul (hf.norm_le_one k) (P.le_opNorm z)
        (norm_nonneg _) zero_le_one
  obtain ⟨c, hc_eq, hc_norm⟩ :=
    exists_norm_eq_sum_of_isVertexSystem ((isVertexSystem_dual_iff_isFacetSystem f).mpr hf) gk
  have hg_eq : gkRe = ∑ m : Fin M, ((c m).re : ℂ) • f m := ContinuousLinearMap.ext fun z ↦
    LinearMap.congr_fun (b.ext fun i ↦ by
      have hbi : b i ∈ realSpan b := Submodule.subset_span ⟨i, rfl⟩
      change f k (opRealPart b hY P (b i) : X) = (∑ m : Fin M, ((c m).re : ℂ) • f m) (b i)
      have hre_k : f k (realPartOf b (P (b i) : X)) = ((gk (b i)).re : ℂ) :=
        (hf_real k).apply_realPartOf_eq (P (b i) : X)
      rw [opRealPart_apply_of_mem_realSpan b hY P hbi, hre_k, hc_eq]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Complex.re_sum]
      push_cast; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_im : (f m (b i)).im = 0 := hf_real m (b i) hbi
      have hfm : f m (b i) = ((f m (b i)).re : ℂ) := Complex.ext rfl hm_im
      rw [Complex.mul_re, hm_im, mul_zero, sub_zero, Complex.ofReal_mul, ← hfm]) z
  have hgkRe_norm : ‖gkRe‖ ≤ ‖P‖ := by
    rw [hg_eq]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦ ?_).trans
      (hc_norm.symm.trans_le hg_norm)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    simpa [mul_one] using mul_le_mul (Complex.abs_re_le_norm _) (hf.norm_le_one m)
      (norm_nonneg _) (norm_nonneg _)
  exact (hk ▸ gkRe.le_opNorm x).trans (mul_le_mul_of_nonneg_right hgkRe_norm (norm_nonneg x))

private lemma exists_sup_matrix_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {Y : Submodule ℂ X}
    (u : Fin N → X) (f : Fin M → StrongDual ℂ X) (L : X →L[ℂ] Y)
    (hle : ∀ x : X, ‖L x‖ ≤ (Finset.univ.sup'
      (have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
       have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
       Finset.univ_nonempty)
      fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖) * ‖x‖) :
    ∃ j k, ‖L‖ ≤ ‖f k (L (u j) : X)‖ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  obtain ⟨⟨j₀, k₀⟩, -, hjk₀⟩ := (Finset.univ : Finset (Fin N × Fin M)).exists_mem_eq_sup'
    Finset.univ_nonempty fun p ↦ ‖f p.2 (L (u p.1) : X)‖
  exact ⟨j₀, k₀, hjk₀ ▸ ContinuousLinearMap.opNorm_le_bound L
    ((norm_nonneg _).trans (Finset.le_sup' (fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖)
      (Finset.mem_univ (j₀, k₀)))) hle⟩

private lemma opRealPart_eq_self_of_norm_le {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {Y : Submodule ℂ X} (hY : IsRealSubspaceOf b Y)
    {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) (hnorm : ‖opRealPart b hY P‖ ≤ ‖P‖) :
    ∀ v ∈ realSpan b, (P v : X) ∈ realSpan b := fun _ hv ↦
  (huniq (opRealPart b hY P) (isMinimalProj_iff.mpr
    ⟨isLinearProj_iff.mp (isLinearProj_opRealPart b hY hP.isLinearProj),
     fun _ hQ ↦ hnorm.trans (hP.norm_le (isLinearProj_iff.mpr hQ))⟩)) ▸
    opRealPart_isReal b hY P hv

/-- **Theorem `twrprojreal`** (vertex-system case): if `X` has a complex polytope norm with a
real vertex system `u`, `Y ⊆ X` is a real subspace, and `P : X →L[ℂ] Y` is the unique minimal
projection onto `Y`, then `P` preserves the real form `realSpan b` and is `2`-strongly unique. -/
theorem twrprojreal_of_isVertexSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X}
    (hu : IsVertexSystem u) (hu_real : ∀ j : Fin N, u j ∈ realSpan b)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y) {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) :
    (∀ v ∈ realSpan b, (P v : X) ∈ realSpan b) ∧ IsStronglyUniqueMinimalProj Y 2 P := by
  have : Fintype ι := Fintype.ofFinite ι
  have hP_real := opRealPart_eq_self_of_norm_le b hY hP huniq
    (opRealPart_norm_le_of_isVertexSystem b hu hu_real hY P)
  refine ⟨hP_real, ?_⟩
  obtain ⟨M, f, hM_pos, hf_real, hf_le, hf_att⟩ :=
    exists_dual_real_norming_of_isVertexSystem b hu hu_real
  refine twrprojreal_core b hu.pos hM_pos u f hu_real (norm_le_one_of_isVertexSystem hu)
    hf_real hf_le Y hY (fun L hL_real ↦ exists_sup_matrix_norm hu.pos hM_pos u f L fun x ↦ ?_)
    hP hP_real huniq
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hu.pos
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM_pos
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖
  obtain ⟨a, ha_eq, ha_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu x
  have hL_uj (j : Fin N) : ‖L (u j)‖ ≤ C := by
    obtain ⟨k, hk⟩ := hf_att (L (u j) : X) (hL_real _ (hu_real j))
    exact (show ‖(L (u j) : X)‖ ≤ C from hk ▸
      Finset.le_sup' (fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖) (Finset.mem_univ (j, k)))
  calc ‖L x‖ = ‖∑ j : Fin N, a j • L (u j)‖ := by nth_rw 1 [ha_eq]; simp [map_sum, map_smul]
    _ ≤ ∑ j : Fin N, ‖a j‖ * C := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hL_uj j) (norm_nonneg _))
    _ = C * ‖x‖ := by rw [← Finset.sum_mul, ← ha_norm, mul_comm]

/-- **Theorem `twrprojreal`** (essential vertex-system corollary). -/
theorem twrprojreal_of_isEssentialVertexSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {N : ℕ} {u : Fin N → X}
    (hu : IsEssentialVertexSystem u) (hu_real : ∀ j : Fin N, u j ∈ realSpan b)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y) {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) :
    (∀ v ∈ realSpan b, (P v : X) ∈ realSpan b) ∧ IsStronglyUniqueMinimalProj Y 2 P :=
  twrprojreal_of_isVertexSystem b hu.isVertexSystem hu_real Y hY hP huniq

/-- **Theorem `twrprojreal`** (facet-system case): if `X` has an adjoint complex polytope norm
with a real facet system `f`, `Y ⊆ X` is a real subspace, and `P : X →L[ℂ] Y` is the unique
minimal projection onto `Y`, then `P` preserves `realSpan b` and is `2`-strongly unique. -/
theorem twrprojreal_of_isFacetSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y) {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) :
    (∀ v ∈ realSpan b, (P v : X) ∈ realSpan b) ∧ IsStronglyUniqueMinimalProj Y 2 P := by
  have : Fintype ι := Fintype.ofFinite ι
  have hP_real := opRealPart_eq_self_of_norm_le b hY hP huniq
    (opRealPart_norm_le_of_isFacetSystem b hf hf_real hY P)
  refine ⟨hP_real, ?_⟩
  obtain ⟨N, u, hN_pos, hu_real, hu_le, hu_att⟩ :=
    exists_primal_real_norming_of_isFacetSystem b hf hf_real
  refine twrprojreal_core b hN_pos hf.pos u f hu_real hu_le hf_real hf.norm_le_one Y hY
    (fun L hL_real ↦ exists_sup_matrix_norm hN_pos hf.pos u f L fun x ↦ ?_) hP hP_real huniq
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  have : Nonempty (Fin M) := hf.nonempty_fin
  obtain ⟨k, hk⟩ := hf.exists_norm_eq (L x : X)
  let gk : StrongDual ℂ X := (f k).comp (Y.subtypeL.comp L)
  obtain ⟨j, hj⟩ := hu_att gk fun v hv ↦ hf_real k _ (hL_real v hv)
  have hgk_le : ‖gk‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖ :=
    hj ▸ Finset.le_sup' (fun p : Fin N × Fin M ↦ ‖f p.2 (L (u p.1) : X)‖)
      (Finset.mem_univ (j, k))
  exact (show ‖L x‖ = ‖gk x‖ from by change ‖(L x : X)‖ = _; rw [← hk]; rfl).trans_le
    ((gk.le_opNorm x).trans (mul_le_mul_of_nonneg_right hgk_le (norm_nonneg x)))

/-- **Theorem `twrprojreal`** (essential facet-system corollary). -/
theorem twrprojreal_of_isEssentialFacetSystem {ι X : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {M : ℕ} {f : Fin M → StrongDual ℂ X}
    (hf : IsEssentialFacetSystem f) (hf_real : ∀ k : Fin M, IsRealFunctionalOf b (f k).toLinearMap)
    (Y : Submodule ℂ X) (hY : IsRealSubspaceOf b Y) {P : X →L[ℂ] Y} (hP : IsMinimalProj Y P)
    (huniq : ∀ Q : X →L[ℂ] Y, IsMinimalProj Y Q → Q = P) :
    (∀ v ∈ realSpan b, (P v : X) ∈ realSpan b) ∧ IsStronglyUniqueMinimalProj Y 2 P :=
  twrprojreal_of_isFacetSystem b hf.isFacetSystem hf_real Y hY hP huniq

/-! ### Theorem `twrl1proj` and $1$-dimensional subspaces of $\ell_\infty^n$ and $\ell_1^n$ -/

/-- Continuous linear functional `x ↦ ∑ j, f j * x j` on `ℓ₁^n = PiLp 1 (fun _ : Fin n ↦ ℂ)`. -/
@[expose] noncomputable def l1DotCLM {n : ℕ} (f : Fin n → ℂ) :
    StrongDual ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ j : Fin n, f j * x j
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    (∑ j : Fin n, ‖f j‖) fun x ↦ by
      change ‖∑ j : Fin n, f j * x j‖ ≤ (∑ j : Fin n, ‖f j‖) * ‖x‖
      exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_left
          (PiLp.norm_apply_le x j) (norm_nonneg (f j))).trans_eq (Finset.sum_mul _ _ _).symm

/-- Definitional formula for `l1DotCLM`. -/
theorem l1DotCLM_def {n : ℕ} (f : Fin n → ℂ) :
    ⇑(l1DotCLM f) = fun x ↦ ∑ j : Fin n, f j * x j := rfl

/-- Evaluation formula for `l1DotCLM`. -/
@[simp]
theorem l1DotCLM_apply {n : ℕ} (f : Fin n → ℂ) (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    l1DotCLM f x = ∑ j : Fin n, f j * x j := rfl

private noncomputable def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  classical
  dsimp [unitPhase]; split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr h0)]

private lemma unitPhase_mul_self (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  classical
  dsimp [unitPhase]; split_ifs with h0
  · simp [h0]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [div_mul_eq_mul_div, mul_comm _ z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; field_simp [hnz]

private noncomputable def diagIsometryPiLpOne {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1) :
    PiLp 1 (fun _ : Fin n ↦ ℂ) ≃ₗᵢ[ℂ] PiLp 1 (fun _ : Fin n ↦ ℂ) where
  toFun x := WithLp.toLp 1 fun j ↦ a j * x j
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp; ring
  invFun x := WithLp.toLp 1 fun j ↦ (a j)⁻¹ * x j
  left_inv x := by
    ext j; have h : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha j]; exact one_ne_zero)
    simp [← mul_assoc, inv_mul_cancel₀ h]
  right_inv x := by
    ext j; have h : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha j]; exact one_ne_zero)
    simp [← mul_assoc, mul_inv_cancel₀ h]
  norm_map' x := by
    rw [PiLp.norm_eq_sum (by norm_num), PiLp.norm_eq_sum (by norm_num)]; simp [ha]

private noncomputable def diagIsometryPi {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1) :
    (Fin n → ℂ) ≃ₗᵢ[ℂ] (Fin n → ℂ) where
  toFun x j := a j * x j
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp; ring
  invFun x j := (a j)⁻¹ * x j
  left_inv x := by
    ext j; have h : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha j]; exact one_ne_zero)
    simp [← mul_assoc, inv_mul_cancel₀ h]
  right_inv x := by
    ext j; have h : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha j]; exact one_ne_zero)
    simp [← mul_assoc, mul_inv_cancel₀ h]
  norm_map' x := by
    have hnn : ∀ j : Fin n, ‖a j‖₊ = 1 := fun j ↦ NNReal.coe_injective (by simpa using ha j)
    simp [Pi.norm_def, hnn]

/-- **Theorem `twrl1proj`**: if a minimal projection `P` onto a hyperplane `ker (l1DotCLM f)` of
complex `ℓ₁^n` (`f ≠ 0`) is unique, then `P` is `2`-strongly unique. -/
theorem twrl1proj {n : ℕ} {f : Fin n → ℂ} (hf : f ≠ 0)
    {P : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] LinearMap.ker (l1DotCLM f).toLinearMap}
    (hP : IsMinimalProj (LinearMap.ker (l1DotCLM f).toLinearMap) P)
    (huniq : ∀ Q, IsMinimalProj (LinearMap.ker (l1DotCLM f).toLinearMap) Q → Q = P) :
    IsStronglyUniqueMinimalProj (LinearMap.ker (l1DotCLM f).toLinearMap) 2 P := by
  classical
  have hn_pos : 0 < n := by
    obtain ⟨j₀, _⟩ : ∃ j₀ : Fin n, f j₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
    exact j₀.pos
  let a : Fin n → ℂ := fun j ↦ if f j = 0 then 1 else f j / (‖f j‖ : ℂ)
  have ha : ∀ j : Fin n, ‖a j‖ = 1 := fun j ↦ by
    dsimp [a]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0)]
  let U := diagIsometryPiLpOne a ha
  let fR : Fin n → ℂ := fun j ↦ (‖f j‖ : ℂ)
  have hf_eq (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) : l1DotCLM f x = l1DotCLM fR (U x) := by
    simp only [l1DotCLM_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change f j * x j = (‖f j‖ : ℂ) * (a j * x j); dsimp [a]; split_ifs with h0
    · simp [h0]
    · rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  have hY_map : (LinearMap.ker (l1DotCLM f).toLinearMap).map U.toLinearMap =
      LinearMap.ker (l1DotCLM fR).toLinearMap := by
    ext z; simp only [Submodule.mem_map, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_coe, LinearMap.mem_ker]
    change (∃ x, l1DotCLM f x = 0 ∧ U x = z) ↔ l1DotCLM fR z = 0
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ (hf_eq x).symm.trans hx,
      fun hz ↦ ⟨U.symm z, (hf_eq _).trans (by rwa [U.apply_symm_apply]), U.apply_symm_apply z⟩⟩
  let b := PiLp.basisFun 1 ℂ (Fin n)
  have hY_real_sub : IsRealSubspaceOf b
      ((LinearMap.ker (l1DotCLM f).toLinearMap).map U.toLinearMap) := by
    rw [hY_map, isRealSubspaceOf_one_iff_three]; intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change l1DotCLM fR v = 0 at hv; change l1DotCLM fR (realPartOf b v) = 0
    rw [l1DotCLM_apply] at hv ⊢
    have hre_sum : ∑ j : Fin n, ‖f j‖ * (v j).re = 0 := by
      simpa [fR, Complex.re_sum] using congrArg Complex.re hv
    have hsum_eq : ∑ j : Fin n, fR j * (realPartOf b v) j =
        ((∑ j : Fin n, ‖f j‖ * (v j).re : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (realPartOf b v) j = ((v j).re : ℂ) := by
        simpa [b, PiLp.basisFun_repr] using repr_realPartOf b v j
      simp [fR, hc]
    rw [hsum_eq, hre_sum, Complex.ofReal_zero]
  rw [← isStronglyUniqueMinimalProj_projConjEquiv_iff U P]
  exact (twrprojreal_of_isVertexSystem b (isEssentialVertexSystem_piLp_one hn_pos).isVertexSystem
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) _ hY_real_sub
    ((isMinimalProj_projConjEquiv_iff U P).mpr hP)
    ((unique_isMinimalProj_projConjEquiv_iff U P).mpr huniq)).2

/-- **Theorem `twrl1proj`** (general nonzero `StrongDual` form). -/
theorem twrl1proj_strongDual {n : ℕ} {g : StrongDual ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))}
    (hg : g ≠ 0) {P : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] LinearMap.ker g.toLinearMap}
    (hP : IsMinimalProj (LinearMap.ker g.toLinearMap) P)
    (huniq : ∀ Q, IsMinimalProj (LinearMap.ker g.toLinearMap) Q → Q = P) :
    IsStronglyUniqueMinimalProj (LinearMap.ker g.toLinearMap) 2 P := by
  let b := PiLp.basisFun 1 ℂ (Fin n)
  let f : Fin n → ℂ := fun j ↦ g (b j)
  have hg_eq : g = l1DotCLM f := ContinuousLinearMap.ext fun x ↦ by
    have hx : x = ∑ j : Fin n, x j • b j := by
      simpa [b, PiLp.basisFun_repr] using (b.sum_repr x).symm
    conv_lhs => rw [hx]
    simp [f, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hf_ne : f ≠ 0 := fun h0 ↦ hg (hg_eq.trans (by simp [h0, ContinuousLinearMap.ext_iff]))
  revert P hP huniq; rw [hg_eq]; intro P hP huniq; exact twrl1proj hf_ne hP huniq

private lemma exists_span_singleton_of_finrank_eq_one {X : Type*} [AddCommGroup X] [Module ℂ X]
    {Y : Submodule ℂ X} (hdim : Module.finrank ℂ Y = 1) :
    ∃ y : X, y ≠ 0 ∧ Y = Submodule.span ℂ ({y} : Set X) := by
  have : Module.Finite ℂ Y := Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  have : Nontrivial Y := Module.finrank_pos_iff (R := ℂ).mp (hdim ▸ zero_lt_one)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  have hy : y₀.1 ≠ 0 := fun h ↦ hy₀ (Subtype.ext h)
  exact ⟨y₀.1, hy, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr y₀.2))
    (by rw [finrank_span_singleton hy, hdim])).symm⟩

/-- Uniqueness of a minimal projection onto a `1`-dimensional subspace of `ℓ_∞^n` is equivalent
to `2`-strong uniqueness. -/
theorem unique_isMinimalProj_iff_two_stronglyUnique_pi {n : ℕ}
    (Y : Submodule ℂ (Fin n → ℂ)) (hdim : Module.finrank ℂ Y = 1) (P : (Fin n → ℂ) →L[ℂ] Y) :
    (IsMinimalProj Y P ∧ ∀ Q : (Fin n → ℂ) →L[ℂ] Y, IsMinimalProj Y Q → Q = P) ↔
      IsStronglyUniqueMinimalProj Y 2 P := by
  refine ⟨fun ⟨hP, huniq⟩ ↦ ?_, fun h ↦ ⟨h.isMinimalProj, fun _ hQ ↦ h.eq_of_isMinimalProj hQ⟩⟩
  obtain ⟨y, hy_ne, hY_span⟩ := exists_span_singleton_of_finrank_eq_one hdim
  have hn_pos : 0 < n := by
    by_contra hn0; obtain rfl := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hn0)
    exact hy_ne (Subsingleton.elim y 0)
  let U := diagIsometryPi (fun j ↦ unitPhase (y j)) (fun j ↦ norm_unitPhase (y j))
  have hY_map_real : IsRealSubspace (Y.map U.toLinearMap) := by
    rw [hY_span, Submodule.map_span, Set.image_singleton]
    refine isRealSubspace_span_of_forall_isRealVec fun _ h ↦ ?_
    rcases Set.mem_singleton_iff.mp h with rfl; intro j
    change (unitPhase (y j) * y j).im = 0; rw [unitPhase_mul_self, Complex.ofReal_im]
  have hf_real : ∀ k : Fin n, IsRealFunctionalOf (Pi.basisFun ℂ (Fin n))
      (ContinuousLinearMap.proj (R := ℂ) k).toLinearMap := fun k v hv ↦ by
    simpa [Pi.basisFun_repr] using (mem_realSpan_iff (Pi.basisFun ℂ (Fin n))).mp hv k
  rw [← isStronglyUniqueMinimalProj_projConjEquiv_iff U P]
  exact (twrprojreal_of_isFacetSystem (Pi.basisFun ℂ (Fin n))
    (isEssentialFacetSystem_pi hn_pos).isFacetSystem hf_real (Y.map U.toLinearMap) hY_map_real
    ((isMinimalProj_projConjEquiv_iff U P).mpr hP)
    ((unique_isMinimalProj_projConjEquiv_iff U P).mpr huniq)).2

/-- Uniqueness of a minimal projection onto a `1`-dimensional subspace of `ℓ_1^n` is equivalent
to `2`-strong uniqueness. -/
theorem unique_isMinimalProj_iff_two_stronglyUnique_piLp_one {n : ℕ}
    (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))) (hdim : Module.finrank ℂ Y = 1)
    (P : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] Y) :
    (IsMinimalProj Y P ∧ ∀ Q : PiLp 1 (fun _ : Fin n ↦ ℂ) →L[ℂ] Y, IsMinimalProj Y Q → Q = P) ↔
      IsStronglyUniqueMinimalProj Y 2 P := by
  refine ⟨fun ⟨hP, huniq⟩ ↦ ?_, fun h ↦ ⟨h.isMinimalProj, fun _ hQ ↦ h.eq_of_isMinimalProj hQ⟩⟩
  obtain ⟨y, hy_ne, hY_span⟩ := exists_span_singleton_of_finrank_eq_one hdim
  have hn_pos : 0 < n := by
    by_contra hn0; obtain rfl := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hn0)
    exact hy_ne (Subsingleton.elim y 0)
  let U := diagIsometryPiLpOne (fun j ↦ unitPhase (y j)) (fun j ↦ norm_unitPhase (y j))
  let b := PiLp.basisFun 1 ℂ (Fin n)
  have hUy_real : U y ∈ realSpan b := by
    rw [mem_realSpan_iff]; intro j
    change (unitPhase (y j) * y j).im = 0; rw [unitPhase_mul_self, Complex.ofReal_im]
  have hY_map_real : IsRealSubspaceOf b (Y.map U.toLinearMap) := by
    refine ⟨1, fun _ ↦ U y, fun _ ↦ hUy_real, linearIndependent_unique_iff.mpr
      (fun h ↦ hy_ne (U.injective (h.trans (map_zero U).symm))), ?_⟩
    rw [hY_span, Submodule.map_span, Set.image_singleton, Set.range_const]; rfl
  rw [← isStronglyUniqueMinimalProj_projConjEquiv_iff U P]
  exact (twrprojreal_of_isVertexSystem b (isEssentialVertexSystem_piLp_one hn_pos).isVertexSystem
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) (Y.map U.toLinearMap) hY_map_real
    ((isMinimalProj_projConjEquiv_iff U P).mpr hP)
    ((unique_isMinimalProj_projConjEquiv_iff U P).mpr huniq)).2

end

end Papers.arxiv_2504_03542
