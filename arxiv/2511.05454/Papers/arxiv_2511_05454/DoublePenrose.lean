module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.PenroseQuasi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The Double Penrose Configuration: Projective Equivalence and Quartic Ideals

Section 4.3 of Kettinger (arXiv:2511.05454) under standard Lean axioms:

* The 80-point double-Penrose configuration $\mathcal{D} = \mathcal{P} \cup \mathcal{Q}$
  (`doublePenrose80Set`, `doublePenrose80Set_ncard`).
* The projective transformation $A \in \mathrm{PGL}(4, \mathbb{C})$ (`doublePenroseAMat`,
  `doublePenroseAPGL`) carrying $\mathcal{P}$ bijectively onto $\mathcal{Q}$
  (`doublePenroseAPGL_maps_penrose40Set`).
* The defining quartic polynomial ideals $I_{\mathcal{P}}$ (`penroseIdealP`), $I_{\mathcal{Q}}$
  (`penroseIdealQ`), and $I_{\mathcal{D}} = I_{\mathcal{P}} \cap I_{\mathcal{Q}}$
  (`doublePenroseIdealD`) in $\mathbb{C}[x, y, z, w]$, together with proofs that $I_{\mathcal{P}}$
  vanishes on $\mathcal{P}$, $I_{\mathcal{Q}}$ vanishes on $\mathcal{Q}$, and $I_{\mathcal{D}}$
  vanishes on $\mathcal{D}$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix

/-! ### 1. The 80-Point Double Penrose Configuration $\mathcal{D} = \mathcal{P} \cup \mathcal{Q}$
-/

section DoublePenroseSet

/-- The 80-point double-Penrose configuration $\mathcal{D} = \mathcal{P} \cup \mathcal{Q}$
in $\mathbb{P}^3_{\mathbb{C}}$. -/
noncomputable def doublePenrose80Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  penrose40Set t ht ∪ quasiPenrose40Set t ht

/-- Definitional unfolding of `doublePenrose80Set`. -/
theorem doublePenrose80Set_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    doublePenrose80Set t ht = penrose40Set t ht ∪ quasiPenrose40Set t ht := by rfl

/-- Membership in `doublePenrose80Set t ht`. -/
@[simp]
theorem mem_doublePenrose80Set_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ doublePenrose80Set t ht ↔ P ∈ penrose40Set t ht ∨ P ∈ quasiPenrose40Set t ht :=
  Iff.rfl

/-- `doublePenrose80Set t ht` is finite. -/
theorem doublePenrose80Set_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (doublePenrose80Set t ht).Finite :=
  (penrose40Set_finite t ht).union (quasiPenrose40Set_finite t ht)

/-- `doublePenrose80Set t ht` has cardinality $80$. -/
theorem doublePenrose80Set_ncard (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (doublePenrose80Set t ht).ncard = 80 := by
  rw [doublePenrose80Set_def, Set.ncard_union_eq (penrose40Set_disjoint_quasiPenrose40Set t ht)
    (penrose40Set_finite t ht) (quasiPenrose40Set_finite t ht),
    penrose40Set_ncard, quasiPenrose40Set_ncard]

end DoublePenroseSet

/-! ### 2. Projective Equivalence $A \cdot \mathcal{P} = \mathcal{Q}$ -/

section ProjectiveEquivalence

/-- The $4 \times 4$ matrix $A$ carrying $\mathcal{P}$ bijectively onto $\mathcal{Q}$
in $\mathbb{P}^3_{\mathbb{C}}$. -/
def doublePenroseAMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 0], ![-1, 1, 0, 0]]

/-- Unapplied definitional equality for `doublePenroseAMat`. -/
theorem doublePenroseAMat_def : doublePenroseAMat =
    Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 0], ![-1, 1, 0, 0]] := by rfl

/-- Exact determinant of `doublePenroseAMat`: $\det(A) = 4$. -/
theorem doublePenroseAMat_det : doublePenroseAMat.det = 4 := by
  rw [doublePenroseAMat_def, Matrix.det_fin_four]
  norm_num

/-- `doublePenroseAMat` is invertible ($\det(A) \neq 0$). -/
theorem doublePenroseAMat_det_ne_zero : doublePenroseAMat.det ≠ 0 := by
  rw [doublePenroseAMat_det]; norm_num

/-- The projective transformation $A \in \mathrm{PGL}(4, \mathbb{C})$ defined by
`doublePenroseAMat`. -/
noncomputable def doublePenroseAPGL : PGL(4, ℂ) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero doublePenroseAMat doublePenroseAMat_det_ne_zero)

/-- Unapplied definitional equality for `doublePenroseAPGL`. -/
theorem doublePenroseAPGL_def :
    doublePenroseAPGL = Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.mkOfDetNeZero doublePenroseAMat
        doublePenroseAMat_det_ne_zero) := by rfl

private lemma projectivization_mk_eq_of_prop (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {u v : Fin 4 → EisensteinInt} (hu : penroseVecC t ht u ≠ 0) (hv : penroseVecC t ht v ≠ 0)
    (hvk : ∃ k : Fin 4, v k ≠ 0) (hprop : ∀ a b : Fin 4, u a * v b = u b * v a) :
    Projectivization.mk ℂ (penroseVecC t ht u) hu =
      Projectivization.mk ℂ (penroseVecC t ht v) hv := by
  obtain ⟨k, hvk0⟩ := hvk
  obtain ⟨a, ha0⟩ := Function.ne_iff.mp hu
  have hua0 : u a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have huk0 : u k ≠ 0 := fun h ↦ by
    have hmul := hprop a k; rw [h, zero_mul] at hmul
    rcases mul_eq_zero.mp hmul with h1 | h2 <;> [exact hua0 h1; exact hvk0 h2]
  have hcuk : penroseVecC t ht u k ≠ 0 := fun h ↦
    huk0 (eisensteinToComplex_injective t ht ((penroseVecC_apply t ht u k ▸ h).trans
      (map_zero _).symm))
  have hcvk : penroseVecC t ht v k ≠ 0 := fun h ↦
    hvk0 (eisensteinToComplex_injective t ht ((penroseVecC_apply t ht v k ▸ h).trans
      (map_zero _).symm))
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (penroseVecC t ht u k / penroseVecC t ht v k) (div_ne_zero hcuk hcvk),
    funext fun j ↦ ?_⟩
  have hj := congrArg (eisensteinToComplex t ht) (hprop j k)
  simp only [map_mul, ← penroseVecC_apply] at hj
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  field_simp [hcvk]
  rw [mul_comm (penroseVecC t ht v k)]
  exact hj.symm

private lemma projLineEmbed_paramEquiv_ptOfVec (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10)
    (pr : EisensteinInt × EisensteinInt) (hpr : pr.1 ≠ 0 ∨ pr.2 ≠ 0) :
    let v : Fin 4 → EisensteinInt := fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k
    ∃ hv : penroseVecC t ht v ≠ 0,
      projLineEmbed (penroseLine t ht i)
          ((penroseParamLine t ht i).paramEquiv
            (ptOfVec (eisensteinToComplex t ht) pr.1 pr.2)) =
        Projectivization.mk ℂ (penroseVecC t ht v) hv := by
  dsimp only
  set v : Fin 4 → EisensteinInt := fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k
  have hvc : penroseVecC t ht v =
      eisensteinToComplex t ht pr.1 • (penroseParamLine t ht i).p₀ +
        eisensteinToComplex t ht pr.2 • (penroseParamLine t ht i).p₁ := by
    ext k
    simp only [v, penroseVecC_apply, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      penroseParamLine_p₀, penroseParamLine_p₁]
  have hv : penroseVecC t ht v ≠ 0 := by
    intro h0
    have hli := Fintype.linearIndependent_iff.mp (penroseParamLine t ht i).linIndep
      ![eisensteinToComplex t ht pr.1, eisensteinToComplex t ht pr.2]
      (by simpa [Fin.sum_univ_two] using hvc.symm.trans h0)
    rcases hpr with h1 | h2
    · exact eisensteinToComplex_ne_zero t ht h1 (by simpa using hli 0)
    · exact eisensteinToComplex_ne_zero t ht h2 (by simpa using hli 1)
  refine ⟨hv, ?_⟩
  rw [ptOfVec_def]
  by_cases hv0 : eisensteinToComplex t ht pr.2 = 0
  · have hpr2 : pr.2 = 0 := eisensteinToComplex_injective t ht (hv0.trans (map_zero _).symm)
    have hpr1 : pr.1 ≠ 0 := hpr.resolve_right (not_not.mpr hpr2)
    have hc1 : eisensteinToComplex t ht pr.1 ≠ 0 := eisensteinToComplex_ne_zero t ht hpr1
    simp only [hv0, ↓reduceIte, ParamLine.paramEquiv_infty, projLineEmbed_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (eisensteinToComplex t ht pr.1) hc1)⁻¹, funext fun k ↦ ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul,
      penroseVecC_apply, v, hpr2, zero_mul, add_zero, map_mul, penroseParamLine_p₀]
    field_simp [hc1]
  · simp only [hv0, ↓reduceIte, ParamLine.paramEquiv_coe, projLineEmbed_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (eisensteinToComplex t ht pr.2) hv0)⁻¹, funext fun k ↦ ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, penroseParamLine_p₀, penroseParamLine_p₁, penroseVecC_apply, v, map_add,
      map_mul]
    field_simp [hv0]

private noncomputable def penrose40ParamPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) : ℙ ℂ (Fin 4 → ℂ) :=
  projLineEmbed (penroseLine t ht i)
    ((penroseParamLine t ht i).paramEquiv
      (if i.1 < 8 then penroseXPt t ht m else penroseYPt t ht m))

private lemma penrose40ParamPt_eq_mk (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) :
    ∃ hv : penroseVecC t ht (penroseLineVecE i m) ≠ 0,
      penrose40ParamPt t ht i m =
        Projectivization.mk ℂ (penroseVecC t ht (penroseLineVecE i m)) hv := by
  have hpr : (if i.1 < 8 then penroseXE m else penroseYE m).1 ≠ 0 ∨
      (if i.1 < 8 then penroseXE m else penroseYE m).2 ≠ 0 := by
    by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte] <;>
      [exact penroseXE_ne_zero m; exact penroseYE_ne_zero m]
  obtain ⟨hv, heq⟩ := projLineEmbed_paramEquiv_ptOfVec t ht i _ hpr
  have hv' : penroseVecC t ht (penroseLineVecE i m) ≠ 0 := by rw [penroseLineVecE_def]; exact hv
  refine ⟨hv', ?_⟩
  have hmk_eq : Projectivization.mk ℂ (penroseVecC t ht _) hv =
      Projectivization.mk ℂ (penroseVecC t ht (penroseLineVecE i m)) hv' := by
    rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by simp [penroseLineVecE_def]⟩
  refine Eq.trans ?_ (heq.trans hmk_eq)
  dsimp only [penrose40ParamPt]
  by_cases hi : i.1 < 8 <;> simp [hi, penroseXPt_apply, penroseYPt_apply]

private lemma quasiPenrose40Point_eq_mk (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) :
    ∃ hv : penroseVecC t ht (quasiLineVecE i m) ≠ 0,
      quasiPenrose40Point t ht i m =
        Projectivization.mk ℂ (penroseVecC t ht (quasiLineVecE i m)) hv := by
  have hpr : (if i.1 < 8 then penroseQuasiXE m else penroseQuasiYE m).1 ≠ 0 ∨
      (if i.1 < 8 then penroseQuasiXE m else penroseQuasiYE m).2 ≠ 0 := by
    by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte] <;>
      [exact penroseQuasiXE_ne_zero m; exact penroseQuasiYE_ne_zero m]
  obtain ⟨hv, heq⟩ := projLineEmbed_paramEquiv_ptOfVec t ht i _ hpr
  have hv' : penroseVecC t ht (quasiLineVecE i m) ≠ 0 := by rw [quasiLineVecE_def]; exact hv
  refine ⟨hv', ?_⟩
  have hmk_eq : Projectivization.mk ℂ (penroseVecC t ht _) hv =
      Projectivization.mk ℂ (penroseVecC t ht (quasiLineVecE i m)) hv' := by
    rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by simp [quasiLineVecE_def]⟩
  refine Eq.trans ?_ (heq.trans hmk_eq)
  rw [quasiPenrose40Point_def]
  by_cases hi : i.1 < 8 <;> simp [hi, penroseQuasiXPt_apply, penroseQuasiYPt_apply]

private lemma penrose40ParamPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (fun p : Fin 10 × Fin 4 ↦ penrose40ParamPt t ht p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hi : i₁ = i₂ := by
    by_contra hne
    have hinter := areSkew_iff_inter_eq_empty.mp (penroseLines_pairwise_skew t ht i₁ i₂ hne)
    have hm1 : penrose40ParamPt t ht i₁ j₁ ∈
        ((penroseLine t ht i₁).coe : Set (ℙ ℂ (Fin 4 → ℂ))) := projLineEmbed_mem _ _
    have hm2 : penrose40ParamPt t ht i₂ j₂ ∈
        ((penroseLine t ht i₂).coe : Set (ℙ ℂ (Fin 4 → ℂ))) := projLineEmbed_mem _ _
    dsimp only at h
    rw [← h] at hm2
    exact Set.notMem_empty _ (hinter ▸ Set.mem_inter hm1 hm2)
  subst hi
  have hpt := (penroseParamLine t ht i₁).paramEquiv.injective (projLineEmbed_injective _ h)
  have hj : j₁ = j₂ := by
    by_cases hi8 : i₁.1 < 8
    · simp only [hi8, ↓reduceIte] at hpt; exact penroseXPt_injective t ht hpt
    · simp only [hi8, ↓reduceIte] at hpt; exact penroseYPt_injective t ht hpt
  exact Prod.ext rfl hj

private lemma range_penrose40ParamPt_eq (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Set.range (fun p : Fin 10 × Fin 4 ↦ penrose40ParamPt t ht p.1 p.2) = penrose40Set t ht := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (penrose40Set_finite t ht)
  · rintro _ ⟨⟨i, m⟩, rfl⟩
    dsimp only [penrose40ParamPt]
    by_cases hi : i.1 < 8
    · simp only [hi, ↓reduceIte]
      exact penroseParamLine_paramEquiv_X_mem_penrose40Set t ht i hi m
    · simp only [hi, ↓reduceIte]
      exact penroseParamLine_paramEquiv_Y_mem_penrose40Set t ht i (Nat.not_lt.mp hi) m
  · rw [Set.ncard_range_of_injective (penrose40ParamPt_injective t ht), penrose40Set_ncard]
    simp

private lemma doublePenroseAMatE_mulVec_complex (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (v : Fin 4 → EisensteinInt) :
    (Matrix.GeneralLinearGroup.mkOfDetNeZero doublePenroseAMat doublePenroseAMat_det_ne_zero) •
        penroseVecC t ht v =
      penroseVecC t ht (doublePenroseAMatE *ᵥ v) := by
  ext j
  change (doublePenroseAMat *ᵥ penroseVecC t ht v) j = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, penroseVecC_apply, map_add, map_mul]
  fin_cases j <;>
    simp [doublePenroseAMat_def, doublePenroseAMatE_def]

/-- The projective transformation $A \in \mathrm{PGL}(4, \mathbb{C})$ maps $\mathcal{P}$
bijectively onto $\mathcal{Q}$ (`Q^T = A P^T`). -/
theorem doublePenroseAPGL_maps_penrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (fun P ↦ doublePenroseAPGL • P) '' penrose40Set t ht = quasiPenrose40Set t ht := by
  have hpt (p : Fin 10 × Fin 4) :
      doublePenroseAPGL • penrose40ParamPt t ht p.1 p.2 =
        quasiPenrose40Point t ht (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2 := by
    obtain ⟨hv, hP⟩ := penrose40ParamPt_eq_mk t ht p.1 p.2
    obtain ⟨hw, hQ⟩ := quasiPenrose40Point_eq_mk t ht
      (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2
    rw [hP, hQ, doublePenroseAPGL_def, Projectivization.PGL.mk_smul_mk]
    have hsmul := doublePenroseAMatE_mulVec_complex t ht (penroseLineVecE p.1 p.2)
    have hmk_eq : Projectivization.mk ℂ
          (Matrix.GeneralLinearGroup.mkOfDetNeZero doublePenroseAMat
            doublePenroseAMat_det_ne_zero • penroseVecC t ht (penroseLineVecE p.1 p.2))
          ((smul_ne_zero_iff_ne _).2 hv) =
        Projectivization.mk ℂ (penroseVecC t ht (doublePenroseAMatE *ᵥ penroseLineVecE p.1 p.2))
          (hsmul ▸ (smul_ne_zero_iff_ne _).2 hv) := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [hsmul]⟩
    rw [hmk_eq]
    exact projectivization_mk_eq_of_prop t ht _ hw
      (quasiLineVecE_ne_zero (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2)
      (doublePenroseAMatE_maps_lineVecE p)
  rw [← range_penrose40ParamPt_eq t ht]
  ext R
  simp only [Set.mem_image, Set.mem_range, mem_quasiPenrose40Set_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨(doublePenroseMapIdx p).1, (doublePenroseMapIdx p).2, hpt p⟩
  · rintro ⟨i, m, rfl⟩
    obtain ⟨p, hp⟩ := doublePenroseMapIdx_bijective.surjective (i, m)
    refine ⟨penrose40ParamPt t ht p.1 p.2, ⟨p, rfl⟩, ?_⟩
    rw [hpt p, hp]

/-- A point $P \in \mathbb{P}^3_{\mathbb{C}}$ lies in $\mathcal{P}$ iff $A \cdot P$ lies in
$\mathcal{Q}$. -/
theorem doublePenroseAPGL_smul_mem_quasiPenrose40Set_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (P : ℙ ℂ (Fin 4 → ℂ)) :
    doublePenroseAPGL • P ∈ quasiPenrose40Set t ht ↔ P ∈ penrose40Set t ht := by
  rw [← doublePenroseAPGL_maps_penrose40Set t ht]
  exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ (MulAction.injective doublePenroseAPGL hQP) ▸ hQ,
    fun hP ↦ ⟨P, hP, rfl⟩⟩

end ProjectiveEquivalence

/-! ### 3. Quartic Ideals $I_{\mathcal{P}}$, $I_{\mathcal{Q}}$, and $I_{\mathcal{D}}$ -/

section QuarticIdeals

/-- The ideal $I_{\mathcal{P}} \subseteq \mathbb{C}[x, y, z, w]$ generated by five quartics
vanishing on $\mathcal{P}$. -/
noncomputable def penroseIdealP : Ideal (MvPolynomial (Fin 4) ℂ) :=
  let x : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  Ideal.span
    { x * y * z * w,
      x ^ 3 * w + y ^ 3 * w + z ^ 3 * w,
      x ^ 3 * z - y ^ 3 * z + z * w ^ 3,
      x * y ^ 3 - x * z ^ 3 + x * w ^ 3,
      x ^ 3 * y - y * z ^ 3 - y * w ^ 3 }

/-- Unapplied definitional equality for `penroseIdealP`. -/
theorem penroseIdealP_def : penroseIdealP =
    let x : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
    let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
    Ideal.span
      { x * y * z * w,
        x ^ 3 * w + y ^ 3 * w + z ^ 3 * w,
        x ^ 3 * z - y ^ 3 * z + z * w ^ 3,
        x * y ^ 3 - x * z ^ 3 + x * w ^ 3,
        x ^ 3 * y - y * z ^ 3 - y * w ^ 3 } := by rfl

/-- The ideal $I_{\mathcal{Q}} \subseteq \mathbb{C}[x, y, z, w]$ generated by five quartics
vanishing on $\mathcal{Q}$. -/
noncomputable def penroseIdealQ : Ideal (MvPolynomial (Fin 4) ℂ) :=
  let x : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  Ideal.span
    { x ^ 2 * z ^ 2 - y ^ 2 * z ^ 2 - x ^ 2 * w ^ 2 + y ^ 2 * w ^ 2,
      x ^ 4 + 2 * x ^ 3 * y - 2 * x * y ^ 3 - y ^ 4 - 2 * x * z ^ 3 + 2 * y * z ^ 3 -
        6 * x * z * w ^ 2 + 6 * y * z * w ^ 2,
      x ^ 4 - 2 * x ^ 3 * y + 2 * x * y ^ 3 - y ^ 4 - 6 * x * z ^ 2 * w - 6 * y * z ^ 2 * w -
        2 * x * w ^ 3 - 2 * y * w ^ 3,
      6 * x ^ 2 * y * z + 2 * y ^ 3 * z + z ^ 4 + 6 * x ^ 2 * y * w + 2 * y ^ 3 * w -
        2 * z ^ 3 * w + 2 * z * w ^ 3 - w ^ 4,
      2 * x ^ 3 * z + 6 * x * y ^ 2 * z + z ^ 4 - 2 * x ^ 3 * w - 6 * x * y ^ 2 * w +
        2 * z ^ 3 * w - 2 * z * w ^ 3 - w ^ 4 }

/-- Unapplied definitional equality for `penroseIdealQ`. -/
theorem penroseIdealQ_def : penroseIdealQ =
    let x : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
    let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
    Ideal.span
      { x ^ 2 * z ^ 2 - y ^ 2 * z ^ 2 - x ^ 2 * w ^ 2 + y ^ 2 * w ^ 2,
        x ^ 4 + 2 * x ^ 3 * y - 2 * x * y ^ 3 - y ^ 4 - 2 * x * z ^ 3 + 2 * y * z ^ 3 -
          6 * x * z * w ^ 2 + 6 * y * z * w ^ 2,
        x ^ 4 - 2 * x ^ 3 * y + 2 * x * y ^ 3 - y ^ 4 - 6 * x * z ^ 2 * w - 6 * y * z ^ 2 * w -
          2 * x * w ^ 3 - 2 * y * w ^ 3,
        6 * x ^ 2 * y * z + 2 * y ^ 3 * z + z ^ 4 + 6 * x ^ 2 * y * w + 2 * y ^ 3 * w -
          2 * z ^ 3 * w + 2 * z * w ^ 3 - w ^ 4,
        2 * x ^ 3 * z + 6 * x * y ^ 2 * z + z ^ 4 - 2 * x ^ 3 * w - 6 * x * y ^ 2 * w +
          2 * z ^ 3 * w - 2 * z * w ^ 3 - w ^ 4 } := by rfl

/-- The intersection ideal $I_{\mathcal{D}} = I_{\mathcal{P}} \cap I_{\mathcal{Q}}$ in
$\mathbb{C}[x, y, z, w]$. -/
noncomputable def doublePenroseIdealD : Ideal (MvPolynomial (Fin 4) ℂ) :=
  penroseIdealP ⊓ penroseIdealQ

/-- Unapplied definitional equality for `doublePenroseIdealD`. -/
theorem doublePenroseIdealD_def :
    doublePenroseIdealD = penroseIdealP ⊓ penroseIdealQ := by rfl

/-- Membership in `doublePenroseIdealD`. -/
@[simp]
theorem mem_doublePenroseIdealD_iff (f : MvPolynomial (Fin 4) ℂ) :
    f ∈ doublePenroseIdealD ↔ f ∈ penroseIdealP ∧ f ∈ penroseIdealQ := Iff.rfl

private lemma penroseIdealP_le_ker_eval {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) (c : ℂˣ) :
    penroseIdealP ≤
      RingHom.ker (MvPolynomial.eval (c • penroseVecC t ht (penroseLineVecE i m))) := by
  rw [penroseIdealP_def, Ideal.span_le]
  intro g hg
  rw [SetLike.mem_coe, RingHom.mem_ker]
  obtain ⟨h0, h1, h2, h3, h4⟩ := penroseLineVecE_vanishes_IP i m
  have hc0 := congrArg (eisensteinToComplex t ht) h0
  have hc1 := congrArg (eisensteinToComplex t ht) h1
  have hc2 := congrArg (eisensteinToComplex t ht) h2
  have hc3 := congrArg (eisensteinToComplex t ht) h3
  have hc4 := congrArg (eisensteinToComplex t ht) h4
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hc0 hc1 hc2 hc3 hc4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Units.smul_def,
      Pi.smul_apply, smul_eq_mul, penroseVecC_apply]
  · linear_combination (c : ℂ) ^ 4 * hc0
  · linear_combination (c : ℂ) ^ 4 * hc1
  · linear_combination (c : ℂ) ^ 4 * hc2
  · linear_combination (c : ℂ) ^ 4 * hc3
  · linear_combination (c : ℂ) ^ 4 * hc4

private lemma penroseIdealQ_le_ker_eval {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) (c : ℂˣ) :
    penroseIdealQ ≤ RingHom.ker (MvPolynomial.eval (c • penroseVecC t ht (quasiLineVecE i m))) := by
  rw [penroseIdealQ_def, Ideal.span_le]
  intro g hg
  rw [SetLike.mem_coe, RingHom.mem_ker]
  obtain ⟨h0, h1, h2, h3, h4⟩ := quasiLineVecE_vanishes_IQ i m
  have hc0 := congrArg (eisensteinToComplex t ht) h0
  have hc1 := congrArg (eisensteinToComplex t ht) h1
  have hc2 := congrArg (eisensteinToComplex t ht) h2
  have hc3 := congrArg (eisensteinToComplex t ht) h3
  have hc4 := congrArg (eisensteinToComplex t ht) h4
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hc0 hc1 hc2 hc3 hc4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      Units.smul_def, Pi.smul_apply, smul_eq_mul, penroseVecC_apply]
  · linear_combination (c : ℂ) ^ 4 * hc0
  · linear_combination (c : ℂ) ^ 4 * hc1
  · linear_combination (c : ℂ) ^ 4 * hc2
  · linear_combination (c : ℂ) ^ 4 * hc3
  · linear_combination (c : ℂ) ^ 4 * hc4

/-- Every polynomial in $I_{\mathcal{P}}$ vanishes on every homogeneous representative of every
point of $\mathcal{P}$. -/
theorem eval_eq_zero_of_mem_penroseIdealP {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ penrose40Set t ht)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) (hmk : Projectivization.mk ℂ v hv = P)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ penroseIdealP) :
    MvPolynomial.eval v f = 0 := by
  rw [← range_penrose40ParamPt_eq t ht] at hP
  obtain ⟨⟨i, m⟩, rfl⟩ := hP
  obtain ⟨hu, hpm⟩ := penrose40ParamPt_eq_mk t ht i m
  dsimp only at hmk
  rw [hpm, Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  rw [← hc]
  exact penroseIdealP_le_ker_eval ht i m c hf

/-- Every polynomial in $I_{\mathcal{P}}$ vanishes on `P.rep` for every $P \in \mathcal{P}$. -/
theorem eval_rep_eq_zero_of_mem_penroseIdealP {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ penrose40Set t ht)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ penroseIdealP) :
    MvPolynomial.eval P.rep f = 0 :=
  eval_eq_zero_of_mem_penroseIdealP ht hP (Projectivization.rep_ne_zero P)
    (Projectivization.mk_rep P) hf

/-- Every polynomial in $I_{\mathcal{Q}}$ vanishes on every homogeneous representative of every
point of $\mathcal{Q}$. -/
theorem eval_eq_zero_of_mem_penroseIdealQ {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ quasiPenrose40Set t ht)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) (hmk : Projectivization.mk ℂ v hv = P)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ penroseIdealQ) :
    MvPolynomial.eval v f = 0 := by
  rw [mem_quasiPenrose40Set_iff] at hP
  obtain ⟨i, m, rfl⟩ := hP
  obtain ⟨hu, hpm⟩ := quasiPenrose40Point_eq_mk t ht i m
  rw [hpm, Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  rw [← hc]
  exact penroseIdealQ_le_ker_eval ht i m c hf

/-- Every polynomial in $I_{\mathcal{Q}}$ vanishes on `P.rep` for every $P \in \mathcal{Q}$. -/
theorem eval_rep_eq_zero_of_mem_penroseIdealQ {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ quasiPenrose40Set t ht)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ penroseIdealQ) :
    MvPolynomial.eval P.rep f = 0 :=
  eval_eq_zero_of_mem_penroseIdealQ ht hP (Projectivization.rep_ne_zero P)
    (Projectivization.mk_rep P) hf

/-- Every polynomial in $I_{\mathcal{D}} = I_{\mathcal{P}} \cap I_{\mathcal{Q}}$ vanishes on
every homogeneous representative of every point of $\mathcal{D} = \mathcal{P} \cup \mathcal{Q}$.
-/
theorem eval_eq_zero_of_mem_doublePenroseIdealD {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ doublePenrose80Set t ht)
    {v : Fin 4 → ℂ} (hv : v ≠ 0) (hmk : Projectivization.mk ℂ v hv = P)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ doublePenroseIdealD) :
    MvPolynomial.eval v f = 0 := by
  rw [mem_doublePenrose80Set_iff] at hP
  rw [mem_doublePenroseIdealD_iff] at hf
  rcases hP with hP40 | hQ40
  · exact eval_eq_zero_of_mem_penroseIdealP ht hP40 hv hmk hf.1
  · exact eval_eq_zero_of_mem_penroseIdealQ ht hQ40 hv hmk hf.2

/-- Every polynomial in $I_{\mathcal{D}} = I_{\mathcal{P}} \cap I_{\mathcal{Q}}$ vanishes on
`P.rep` for every $P \in \mathcal{D}$. -/
theorem eval_rep_eq_zero_of_mem_doublePenroseIdealD {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    {P : ℙ ℂ (Fin 4 → ℂ)} (hP : P ∈ doublePenrose80Set t ht)
    {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ doublePenroseIdealD) :
    MvPolynomial.eval P.rep f = 0 :=
  eval_eq_zero_of_mem_doublePenroseIdealD ht hP (Projectivization.rep_ne_zero P)
    (Projectivization.mk_rep P) hf

end QuarticIdeals

end Papers.arxiv_2511_05454
