module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Papers.arxiv_2512_00238.ElkoDualOperators

/-!
# Explicit $G_\Omega$ Mapping Groups: $G_{\mathcal{F}}$, $G_{\Xi^\dagger}$, and $G_{\mathcal{H}}$

Formalization of Section 3.1 (`\label{algebras}`, Table 2 `\label{tab_G}`, line 530) and
Section 5 (line 639) of Cavalcanti and Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.dualUnitG`, `dualUnitF`, `dualUnitXiDagger`, `dualUnitH`, and
  `dualUnitHInv`: the `GL(4, ℂ)` units corresponding to `𝒢(φ)`, `ℱ(θ, φ)`, `Ξ†(p^μ)`, `ℋ(p^μ)`,
  and `ℋ⁻¹(p^μ)`.
* `Papers.arxiv_2512_00238.groupGF` and `Papers.arxiv_2512_00238.groupGF_mulEquiv_kleinFour`:
  the four-element admissible mapping group `G_ℱ = ⟨𝒢, ℱ⟩` and its isomorphism with the Klein
  four-group `K_4 ≅ ZMod 2 × ZMod 2`.
* `Papers.arxiv_2512_00238.groupGXiDagger` and
  `Papers.arxiv_2512_00238.groupGXiDagger_mulEquiv_kleinFour`: the four-element admissible mapping
  group `G_{Ξ†} = ⟨𝒢, Ξ†⟩` and its isomorphism with `K_4`.
* `Papers.arxiv_2512_00238.groupGH`, `groupGF_le_groupGH`, `infinite_groupGH`, and
  `groupGF_lt_groupGH`: the infinite admissible mapping group
  `G_ℋ = ⟨ℱ, 𝒢, ℋ, ℋ⁻¹⟩`, properly containing `G_ℱ`.
* `Papers.arxiv_2512_00238.groupGF_entry_norm_le_one`,
  `Papers.arxiv_2512_00238.groupGXiDagger_entry_norm_gt_one`, and
  `Papers.arxiv_2512_00238.unbounded_elkoXiDagger_family`: uniform entrywise boundedness of
  `G_ℱ` versus unboundedness of the on-shell `G_{Ξ†}` family (Section 3.1, line 530).
* `Papers.arxiv_2512_00238.omegaEquivClass_groupGF_subset_groupGH`,
  `Papers.arxiv_2512_00238.omegaEquivClass_groupGF_ssubset_groupGH`, and
  `Papers.arxiv_2512_00238.exists_omegaEquivClass_groupGF_ssubset_groupGH`: strict coarsening
  of `Ω`-equivalence classes from `G_ℱ` to `G_ℋ` (Section 5, line 639).

## Source correspondence

* Section 3.1, Table 2: `groupGF`, `groupGF_mulEquiv_kleinFour`,
  `groupGXiDagger`, `groupGXiDagger_mulEquiv_kleinFour`.
* Section 3.1 (line 530): `groupGH`, `groupGF_le_groupGH`, `infinite_groupGH`,
  `groupGF_lt_groupGH`, `groupGF_entry_norm_le_one`, `groupGXiDagger_entry_norm_gt_one`,
  `unbounded_elkoXiDagger_family`.
* Section 5 (line 639): `omegaEquivClass_groupGF_subset_groupGH`,
  `omegaEquivClass_groupGF_ssubset_groupGH`, `exists_omegaEquivClass_groupGF_ssubset_groupGH`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) (inherited via
`ElkoDualOperators`).
-/

public section

namespace Papers.arxiv_2512_00238

open Complex Matrix
open scoped Matrix

private lemma exp_I_mul_mul_neg (φ : ℝ) :
    Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_neg_I_mul_mul (φ : ℝ) :
    Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma sin_sq_add_cos_sq_complex (θ : ℝ) :
    (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

private lemma norm_exp_neg_I_mul (φ : ℝ) : ‖Complex.exp (-(I * (φ : ℂ)))‖ = 1 := by
  have h : -(I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-φ)

/-! ### The Three Particular $G_\Omega$ Subgroups in `GL(4, ℂ)` (Table 2) -/

/-- The invertible `GL(4, ℂ)` element corresponding to `𝒢(φ)`. -/
noncomputable def dualUnitG {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (θ φ : ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  ⟨dualMapG m E p θ φ, dualMapG m E p θ φ,
    dualMapG_mul_self hm hE θ φ, dualMapG_mul_self hm hE θ φ⟩

/-- Definition of `dualUnitG`. -/
theorem dualUnitG_def {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (θ φ : ℝ) :
    dualUnitG (p := p) hm hE θ φ =
      ⟨dualMapG m E p θ φ, dualMapG m E p θ φ,
        dualMapG_mul_self hm hE θ φ, dualMapG_mul_self hm hE θ φ⟩ := by rfl

/-- The invertible `GL(4, ℂ)` element corresponding to `ℱ(θ, φ)`. -/
noncomputable def dualUnitF {m E p : ℝ} (hm : m ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  ⟨dualMapF m E p θ φ, dualMapF m E p θ φ,
    dualMapF_mul_self hm hp θ φ, dualMapF_mul_self hm hp θ φ⟩

/-- Definition of `dualUnitF`. -/
theorem dualUnitF_def {m E p : ℝ} (hm : m ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    dualUnitF (E := E) hm hp θ φ =
      ⟨dualMapF m E p θ φ, dualMapF m E p θ φ,
        dualMapF_mul_self hm hp θ φ, dualMapF_mul_self hm hp θ φ⟩ := by rfl

/-- The invertible `GL(4, ℂ)` element corresponding to `Ξ†(p^μ)`. -/
noncomputable def dualUnitXiDagger {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  ⟨elkoXiDagger m E p θ φ, elkoXiDagger m E p θ φ,
    elkoXiDagger_mul_self hm hshell θ φ, elkoXiDagger_mul_self hm hshell θ φ⟩

/-- Definition of `dualUnitXiDagger`. -/
theorem dualUnitXiDagger_def {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    dualUnitXiDagger hm hshell θ φ =
      ⟨elkoXiDagger m E p θ φ, elkoXiDagger m E p θ φ,
        elkoXiDagger_mul_self hm hshell θ φ, elkoXiDagger_mul_self hm hshell θ φ⟩ := by rfl

/-- The invertible `GL(4, ℂ)` element corresponding to `ℋ(p^μ)`. -/
noncomputable def dualUnitH {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  ⟨dualMapH m E p θ φ, dualMapHInv m E p θ φ,
    (dualMapH_mul_dualMapHInv hm hshell θ φ).1, (dualMapH_mul_dualMapHInv hm hshell θ φ).2⟩

/-- Definition of `dualUnitH`. -/
theorem dualUnitH_def {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    dualUnitH hm hshell θ φ =
      ⟨dualMapH m E p θ φ, dualMapHInv m E p θ φ,
        (dualMapH_mul_dualMapHInv hm hshell θ φ).1,
        (dualMapH_mul_dualMapHInv hm hshell θ φ).2⟩ := by rfl

/-- The invertible `GL(4, ℂ)` element corresponding to `ℋ⁻¹(p^μ)`. -/
noncomputable def dualUnitHInv {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  (dualUnitH hm hshell θ φ)⁻¹

/-- Definition of `dualUnitHInv`. -/
theorem dualUnitHInv_def {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    dualUnitHInv hm hshell θ φ = (dualUnitH hm hshell θ φ)⁻¹ := by rfl

/-- The subgroup `G_ℱ = ⟨𝒢, ℱ⟩ ≤ GL(4, ℂ)` (Section 3.1, Table 2 left). -/
noncomputable def groupGF {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  Subgroup.closure {dualUnitG (p := p) hm hE θ φ, dualUnitF (E := E) hm hp θ φ}

/-- Definition of `groupGF`. -/
theorem groupGF_def {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    groupGF hm hE hp θ φ =
      Subgroup.closure {dualUnitG (p := p) hm hE θ φ, dualUnitF (E := E) hm hp θ φ} := by rfl

/-- The subgroup `G_{Ξ†} = ⟨𝒢, Ξ†⟩ ≤ GL(4, ℂ)` (Section 3.1, Table 2 right). -/
noncomputable def groupGXiDagger {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  Subgroup.closure {dualUnitG (p := p) hm hE θ φ, dualUnitXiDagger hm hshell θ φ}

/-- Definition of `groupGXiDagger`. -/
theorem groupGXiDagger_def {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    groupGXiDagger hm hE hshell θ φ =
      Subgroup.closure {dualUnitG (p := p) hm hE θ φ, dualUnitXiDagger hm hshell θ φ} := by rfl

/-- The subgroup `G_ℋ = ⟨ℱ, 𝒢, ℋ, ℋ⁻¹⟩ ≤ GL(4, ℂ)` (Section 3.1, line 530). -/
noncomputable def groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) :=
  Subgroup.closure {dualUnitF (E := E) hm hp θ φ, dualUnitG (p := p) hm hE θ φ,
    dualUnitH hm hshell θ φ, dualUnitHInv hm hshell θ φ}

/-- Definition of `groupGH`. -/
theorem groupGH_def {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    groupGH hm hE hp hshell θ φ =
      Subgroup.closure {dualUnitF (E := E) hm hp θ φ, dualUnitG (p := p) hm hE θ φ,
        dualUnitH hm hshell θ φ, dualUnitHInv hm hshell θ φ} := by rfl

/-- `G_ℱ` is an admissible `G_Ω` group with respect to `Ξ(p^μ)`. -/
theorem isAdmissibleOmegaSubgroup_groupGF {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmegaSubgroup (elkoXi m E p θ φ) (groupGF hm hE hp θ φ) := by
  rw [groupGF_def,
    isAdmissibleOmegaSubgroup_closure_iff (isReferenceDualMatrix_elkoXi hm hshell θ φ)]
  · intro g₁ hg₁ g₂ hg₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact Commute.refl _
    · exact Units.ext (commute_dualMapF_dualMapG m E p θ φ).symm.eq
    · exact Units.ext (commute_dualMapF_dualMapG m E p θ φ).eq
    · exact Commute.refl _
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact isAdmissibleOmega_dualMapG hm hshell θ φ
    · exact isAdmissibleOmega_dualMapF hm hshell θ φ

/-- `G_{Ξ†}` is an admissible `G_Ω` group with respect to `Ξ(p^μ)`. -/
theorem isAdmissibleOmegaSubgroup_groupGXiDagger {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmegaSubgroup (elkoXi m E p θ φ) (groupGXiDagger hm hE hshell θ φ) := by
  rw [groupGXiDagger_def,
    isAdmissibleOmegaSubgroup_closure_iff (isReferenceDualMatrix_elkoXi hm hshell θ φ)]
  · intro g₁ hg₁ g₂ hg₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact Commute.refl _
    · exact Units.ext (commute_dualMapG_elkoXiDagger hm hshell θ φ).eq
    · exact Units.ext (commute_dualMapG_elkoXiDagger hm hshell θ φ).symm.eq
    · exact Commute.refl _
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact isAdmissibleOmega_dualMapG hm hshell θ φ
    · exact isAdmissibleOmega_elkoXiDagger hm hshell θ φ

private lemma commute_dualMapH_with_generators {m E p : ℝ} (hm : m ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Commute (dualMapH m E p θ φ) (dualMapF m E p θ φ) ∧
    Commute (dualMapH m E p θ φ) (dualMapG m E p θ φ) := by
  have hxiD : elkoXiDagger m E p θ φ = weylGamma 0 * elkoXi m E p θ φ * weylGamma 0 := by
    rw [← elkoXi_conjTranspose_eq, elkoXi_def, Matrix.conjTranspose_conjTranspose]
  have hH : dualMapH m E p θ φ =
      ((m ^ 2 : ℝ) : ℂ) •
        ((elkoXi m E p θ φ * weylGamma 0) * (elkoXi m E p θ φ * weylGamma 0)) := by
    rw [dualMapH_def, hxiD]
    simp only [mul_assoc]
  have hcomm_U :
      Commute ((elkoXi m E p θ φ * weylGamma 0) * (elkoXi m E p θ φ * weylGamma 0))
        (weylGamma 0 * elkoXi m E p θ φ) := by
    rw [Commute, SemiconjBy]
    simp only [mul_assoc]
    rw [← mul_assoc (weylGamma 0) (weylGamma 0), weylGamma_zero_mul_self, one_mul,
      ← mul_assoc (elkoXi m E p θ φ) (elkoXi m E p θ φ), elkoXi_mul_self hm hshell, one_mul,
      ← mul_assoc (weylGamma 0) (weylGamma 0), weylGamma_zero_mul_self, one_mul, mul_one]
  have hcomm_V :
      Commute ((elkoXi m E p θ φ * weylGamma 0) * (elkoXi m E p θ φ * weylGamma 0))
        (elkoXi m E p θ φ * weylGamma 0) :=
    (Commute.refl (elkoXi m E p θ φ * weylGamma 0)).mul_left (Commute.refl _)
  refine ⟨?_, ?_⟩
  · rw [Commute, SemiconjBy, hH, dualMapF_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((m ^ 2 : ℝ) : ℂ)]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, hcomm_U.eq, hcomm_V.eq]
  · rw [Commute, SemiconjBy, hH, dualMapG_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((m ^ 2 : ℝ) : ℂ)]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, hcomm_U.eq, hcomm_V.eq]

/-- `G_ℋ` is an admissible `G_Ω` group with respect to `Ξ(p^μ)`. -/
theorem isAdmissibleOmegaSubgroup_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsAdmissibleOmegaSubgroup (elkoXi m E p θ φ) (groupGH hm hE hp hshell θ φ) := by
  have hHcomm := commute_dualMapH_with_generators hm hshell θ φ
  have hHF : Commute (dualUnitH hm hshell θ φ) (dualUnitF (E := E) hm hp θ φ) :=
    Units.ext hHcomm.1.eq
  have hHG : Commute (dualUnitH hm hshell θ φ) (dualUnitG (p := p) hm hE θ φ) :=
    Units.ext hHcomm.2.eq
  have hFG : Commute (dualUnitF (E := E) hm hp θ φ) (dualUnitG (p := p) hm hE θ φ) :=
    Units.ext (commute_dualMapF_dualMapG m E p θ φ).eq
  rw [groupGH_def, dualUnitHInv_def,
    isAdmissibleOmegaSubgroup_closure_iff (isReferenceDualMatrix_elkoXi hm hshell θ φ)]
  · intro g₁ hg₁ g₂ hg₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁ hg₂
    rcases hg₁ with rfl | rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl | rfl <;>
      first
      | exact Commute.refl _
      | exact hFG | exact hFG.symm
      | exact hHF | exact hHF.symm | exact hHF.inv_left | exact hHF.symm.inv_right
      | exact hHG | exact hHG.symm | exact hHG.inv_left | exact hHG.symm.inv_right
      | exact (Commute.refl (dualUnitH hm hshell θ φ)).inv_right
      | exact (Commute.refl (dualUnitH hm hshell θ φ)).inv_left
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact isAdmissibleOmega_dualMapF hm hshell θ φ
    · exact isAdmissibleOmega_dualMapG hm hshell θ φ
    · exact isAdmissibleOmega_dualMapH hm hshell θ φ
    · exact isAdmissibleOmega_dualMapHInv hm hshell θ φ

/-- `G_ℱ` is a subgroup of `G_ℋ` (Section 3.1, line 530). -/
theorem groupGF_le_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    groupGF hm hE hp θ φ ≤ groupGH hm hE hp hshell θ φ := by
  rw [groupGF_def, groupGH_def, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)

/-- Elements of the subgroup generated by two commuting involutions `a, b` lie in
`{1, a, b, a * b}`. -/
private lemma mem_closure_commuting_involutions {G : Type*} [Group G] {a b g : G}
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : Commute a b)
    (hg : g ∈ Subgroup.closure ({a, b} : Set G)) :
    g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
  have haa : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have hbab : b * (a * b) = a := by rw [← mul_assoc, ← hcomm.eq, mul_assoc, hb, mul_one]
  have haba : (a * b) * a = b := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, ha, one_mul]
  have habb : (a * b) * b = a := by rw [mul_assoc, hb, mul_one]
  have hab2 : (a * b) * (a * b) = 1 := by rw [mul_assoc, hbab, ha]
  let K : Subgroup G :=
    { carrier := {1, a, b, a * b}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
          rw [hx, hy] <;>
          simp only [one_mul, mul_one, ha, hb, ← hcomm.eq, haa, hbab, haba, habb, hab2,
            true_or, or_true]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with hx | hx | hx | hx <;> rw [hx] <;>
          simp only [inv_one, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb,
            inv_eq_of_mul_eq_one_right hab2, true_or, or_true] }
  have hle : Subgroup.closure ({a, b} : Set G) ≤ K := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact (hle hg : g ∈ ({1, a, b, a * b} : Set G))

/-- Any two distinct commuting involutions in a group generate a subgroup isomorphic to the
Klein four-group `K_4 ≅ ZMod 2 × ZMod 2`. -/
private noncomputable def kleinFourMulEquiv {G : Type*} [Group G] (a b : G)
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : Commute a b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      Subgroup.closure ({a, b} : Set G) := by
  have hab1 : a * b ≠ 1 := fun h =>
    hab (calc a = a * (b * b) := by rw [hb, mul_one]
          _ = (a * b) * b := (mul_assoc _ _ _).symm
          _ = b := by rw [h, one_mul])
  have hab_a : a * b ≠ a := fun h => hb1 (mul_left_cancel (h.trans (mul_one a).symm))
  have hab_b : a * b ≠ b := fun h => ha1 (mul_right_cancel (h.trans (one_mul b).symm))
  let elem : ZMod 2 × ZMod 2 → G := fun p =>
    (if p.1 = 0 then 1 else a) * (if p.2 = 0 then 1 else b)
  have helem_mem : ∀ p : ZMod 2 × ZMod 2, elem p ∈ Subgroup.closure ({a, b} : Set G) := by
    rintro ⟨x, y⟩
    refine Subgroup.mul_mem _ ?_ ?_ <;>
      split_ifs <;> first | exact Subgroup.one_mem _ | exact Subgroup.subset_closure (by simp)
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hba : b * a = a * b := hcomm.eq.symm
  have haab : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have hbab : b * (a * b) = a := by rw [← mul_assoc, hba, mul_assoc, hb, mul_one]
  have helem_mul : ∀ x₁ y₁ x₂ y₂ : ZMod 2,
      elem (x₁ + x₂, y₁ + y₂) = elem (x₁, y₁) * elem (x₂, y₂) := by
    intro x₁ y₁ x₂ y₂
    rcases hz2 x₁ with rfl | rfl <;> rcases hz2 y₁ with rfl | rfl <;>
      rcases hz2 x₂ with rfl | rfl <;> rcases hz2 y₂ with rfl | rfl <;>
      simp [elem, h11, ha, hb, hba, haab, hbab, mul_assoc]
  have helem_inj : Function.Injective elem := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    rcases hz2 x₁ with rfl | rfl <;> rcases hz2 y₁ with rfl | rfl <;>
      rcases hz2 x₂ with rfl | rfl <;> rcases hz2 y₂ with rfl | rfl <;>
      simp only [elem, ↓reduceIte, one_ne_zero, one_mul, mul_one] at h <;>
      first
      | rfl
      | exact absurd h ha1.symm | exact absurd h hb1.symm | exact absurd h hab1.symm
      | exact absurd h ha1 | exact absurd h hab | exact absurd h hab_a.symm
      | exact absurd h hb1 | exact absurd h hab.symm | exact absurd h hab_b.symm
      | exact absurd h hab1 | exact absurd h hab_a | exact absurd h hab_b
  let φ : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →*
      Subgroup.closure ({a, b} : Set G) :=
    { toFun := fun p => ⟨elem (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2),
        helem_mem _⟩
      map_one' := by ext1; simp [elem]
      map_mul' := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        exact Subtype.ext (helem_mul _ _ _ _) }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hp := helem_inj (congrArg Subtype.val h)
    exact Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hp))
      (Multiplicative.toAdd.injective (congrArg Prod.snd hp))
  · rintro ⟨g, hg⟩
    rcases mem_closure_commuting_involutions ha hb hcomm hg with rfl | rfl | rfl | rfl
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), Subtype.ext (by simp [φ, elem])⟩
    · exact ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), Subtype.ext (by simp [φ, elem])⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 1), Subtype.ext (by simp [φ, elem])⟩
    · exact ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), Subtype.ext (by simp [φ, elem])⟩

/-- **Section 3.1, Table 2 (left)**: `G_ℱ = {I, 𝒢, ℱ, ℱ 𝒢}` is isomorphic to the Klein
four-group `K_4 ≅ ZMod 2 × ZMod 2`. -/
noncomputable def groupGF_mulEquiv_kleinFour {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (θ φ : ℝ) :
    groupGF hm hE hp θ φ ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hG1 : dualUnitG (p := p) hm hE θ φ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 0
    simp only [dualUnitG_def, dualMapG_eq_matrix hm hE θ φ, Units.val_one, Matrix.one_apply_eq,
      blockFour_apply_0_0, Matrix.zero_apply, zero_ne_one] at h00
  have hF1 : dualUnitF (E := E) hm hp θ φ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 0
    simp only [dualUnitF_def, dualMapF_eq_I_smul_appendixMatrix hm hp θ φ,
      dualMapFAppendix_def, Matrix.smul_apply, smul_eq_mul, blockFour_apply_0_0,
      Matrix.zero_apply, mul_zero, Units.val_one, Matrix.one_apply_eq, zero_ne_one] at h00
  have hGF : dualUnitG (p := p) hm hE θ φ ≠ dualUnitF (E := E) hm hp θ φ := by
    intro h
    have h03 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 3
    have h12 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 1) 2
    simp only [dualUnitG_def, dualUnitF_def, dualMapG_eq_matrix hm hE θ φ,
      dualMapF_eq_I_smul_appendixMatrix hm hp θ φ, dualMapFAppendix_def, Matrix.smul_apply,
      smul_eq_mul, blockFour_apply_0_3, blockFour_apply_1_2, matTwo_apply_zero_one,
      matTwo_apply_one_zero] at h03 h12
    have hcos1 : (Real.cos θ : ℂ) = -1 := mul_right_cancel₀
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) (by linear_combination -h03)
    have hcos2 : (Real.cos θ : ℂ) = 1 := mul_right_cancel₀
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) (by linear_combination -h12)
    have : (-1 : ℂ) = 1 := hcos1.symm.trans hcos2
    norm_num at this
  exact (kleinFourMulEquiv (dualUnitG (p := p) hm hE θ φ) (dualUnitF (E := E) hm hp θ φ)
    (Units.ext (dualMapG_mul_self hm hE θ φ)) (Units.ext (dualMapF_mul_self hm hp θ φ))
    (Units.ext (commute_dualMapF_dualMapG m E p θ φ).symm.eq) hG1 hF1 hGF).symm

/-- **Section 3.1, Table 2 (right)**: `G_{Ξ†} = {I, 𝒢, Ξ†, 𝒢 Ξ†}` is isomorphic to the Klein
four-group `K_4 ≅ ZMod 2 × ZMod 2`. -/
noncomputable def groupGXiDagger_mulEquiv_kleinFour {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    groupGXiDagger hm hE hshell θ φ ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hG1 : dualUnitG (p := p) hm hE θ φ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 0
    simp only [dualUnitG_def, dualMapG_eq_matrix hm hE θ φ, Units.val_one, Matrix.one_apply_eq,
      blockFour_apply_0_0, Matrix.zero_apply, zero_ne_one] at h00
  have hXi1 : dualUnitXiDagger hm hshell θ φ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 0
    have h22 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 2) 2
    simp only [dualUnitXiDagger_def, elkoXiDagger_def, elkoXiUpperBlock_def,
      elkoXiLowerBlock_def, Matrix.smul_apply, smul_eq_mul, blockFour_apply_0_0,
      blockFour_apply_2_2, matTwo_apply_zero_zero, Units.val_one, Matrix.one_apply_eq] at h00 h22
    have hsum : (0 : ℂ) = 2 := by linear_combination h00 + h22
    norm_num at hsum
  have hGXi : dualUnitG (p := p) hm hE θ φ ≠ dualUnitXiDagger hm hshell θ φ := by
    intro h
    have h03 := congrFun (congrFun (congrArg
      (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ => u.1) h) 0) 3
    simp only [dualUnitG_def, dualUnitXiDagger_def, dualMapG_eq_matrix hm hE θ φ, elkoXiDagger_def,
      blockFour_apply_0_3, matTwo_apply_zero_one, Matrix.zero_apply, neg_mul, neg_eq_zero,
      mul_eq_zero, Complex.I_ne_zero, Complex.exp_ne_zero, or_self] at h03
  exact (kleinFourMulEquiv (dualUnitG (p := p) hm hE θ φ) (dualUnitXiDagger hm hshell θ φ)
    (Units.ext (dualMapG_mul_self hm hE θ φ)) (Units.ext (elkoXiDagger_mul_self hm hshell θ φ))
    (Units.ext (commute_dualMapG_elkoXiDagger hm hshell θ φ).eq) hG1 hXi1 hGXi).symm

private lemma isKleinFour_of_mulEquiv {G : Type*} [Group G]
    (e : G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :
    IsKleinFour G where
  card_four := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exponent_two := by
    have : Finite G := Equiv.finite_iff e.toEquiv |>.mpr inferInstance
    have hdvd : Monoid.exponent G ∣ 2 := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      apply e.injective
      rw [map_pow, map_one, pow_two]
      have hz : ∀ z : Multiplicative (ZMod 2), z * z = 1 := fun z => by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
        fin_cases a <;> decide
      exact Prod.ext (hz _) (hz _)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exfalso
      let x := e.symm (Multiplicative.ofAdd (1 : ZMod 2), 1)
      have hx := Monoid.pow_exponent_eq_one x
      rw [h1, pow_one] at hx
      have hne : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ≠ 1 := by
        decide
      exact hne (by simpa [x] using congrArg e hx)
    · exact h2

/-- `groupGF` satisfies Mathlib's `IsKleinFour` predicate (Section 3.1, Table 2 left). -/
theorem isKleinFour_groupGF {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0) (θ φ : ℝ) :
    IsKleinFour (groupGF hm hE hp θ φ) :=
  isKleinFour_of_mulEquiv (groupGF_mulEquiv_kleinFour hm hE hp θ φ)

/-- `groupGXiDagger` satisfies Mathlib's `IsKleinFour` predicate (Section 3.1, Table 2 right). -/
theorem isKleinFour_groupGXiDagger {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    IsKleinFour (groupGXiDagger hm hE hshell θ φ) :=
  isKleinFour_of_mulEquiv (groupGXiDagger_mulEquiv_kleinFour hm hE hshell θ φ)

/-- **Section 3.1 (line 530)**: For non-zero momentum `p > 0` (`E > 0`, `E² - p² = m²`), `G_ℋ`
is of infinite order. -/
theorem infinite_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : 0 < E) (hp : 0 < p)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    Infinite (groupGH hm hE.ne' hp.ne' hshell θ φ) := by
  let hUnit : groupGH hm hE.ne' hp.ne' hshell θ φ :=
    ⟨dualUnitH hm hshell θ φ, Subgroup.subset_closure (by simp)⟩
  refine Infinite.of_injective (fun n : ℕ => hUnit ^ n) ?_
  intro a b hab
  wlog hle : a ≤ b generalizing a b
  · exact (this hab.symm (le_of_not_ge hle)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases hk : k = 0
  · simp [hk]
  · exfalso
    have hpow1 : (hUnit ^ k : groupGH hm hE.ne' hp.ne' hshell θ φ) = 1 := by
      apply mul_left_cancel (a := hUnit ^ a)
      rw [← pow_add, mul_one]
      exact hab.symm
    have hmat_pow : (dualMapH m E p θ φ) ^ k = 1 := by
      have := congrArg (fun x : groupGH hm hE.ne' hp.ne' hshell θ φ => (x.1 : Units _).1) hpow1
      simpa [hUnit, dualUnitH_def] using this
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      matTwo (Real.cos θ : ℂ) (Complex.exp (-(I * (φ : ℂ))) * (Real.sin θ : ℂ))
        (Complex.exp (I * (φ : ℂ)) * (Real.sin θ : ℂ)) (-(Real.cos θ : ℂ))
    have hP2 : P * P = 1 := by
      have htrig := sin_sq_add_cos_sq_complex θ
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [P, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
          matTwo_apply_zero_zero, matTwo_apply_zero_one, matTwo_apply_one_zero,
          matTwo_apply_one_one]
      · rw [Matrix.one_apply_eq]
        trans (Real.cos θ : ℂ) ^ 2 +
            (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ))) * (Real.sin θ : ℂ) ^ 2
        · ring
        · rw [exp_neg_I_mul_mul]; linear_combination htrig
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · rw [Matrix.one_apply_ne (by decide)]; ring
      · rw [Matrix.one_apply_eq]
        trans (Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ)))) *
            (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2
        · ring
        · rw [exp_I_mul_mul_neg]; linear_combination htrig
    let Q₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 + P) * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let Q₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 - P) * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      (((E + p) ^ 2 : ℝ) : ℂ) • Q₁ + (((E - p) ^ 2 : ℝ) : ℂ) • Q₂
    have hH₁_eq : H₁ = matTwo
        ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
        (2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        (2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
        ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H₁, Q₁, Q₂, P, Fin.zero_eta, Fin.mk_one, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_pow] <;> ring
    have he1 : Q₁ * Q₁ = Q₁ := by
      have h : (1 + P) * (1 + P) = (2 : ℂ) • (1 + P) := by
        simp only [add_mul, mul_add, one_mul, mul_one, hP2, two_smul]; abel
      simp only [Q₁, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← mul_assoc, h, smul_smul]; norm_num
    have he2 : Q₂ * Q₂ = Q₂ := by
      have h : (1 - P) * (1 - P) = (2 : ℂ) • (1 - P) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hP2, two_smul]; abel
      simp only [Q₂, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← mul_assoc, h, smul_smul]; norm_num
    have he12 : Q₁ * Q₂ = 0 := by
      have h : (1 + P) * (1 - P) = 0 := by
        simp only [add_mul, mul_sub, one_mul, mul_one, hP2]; abel
      simp only [Q₁, Q₂, Matrix.mul_smul, Matrix.smul_mul, mul_one, h, smul_zero]
    have he21 : Q₂ * Q₁ = 0 := by
      have h : (1 - P) * (1 + P) = 0 := by
        simp only [sub_mul, mul_add, one_mul, mul_one, hP2]; abel
      simp only [Q₁, Q₂, Matrix.mul_smul, Matrix.smul_mul, mul_one, h, smul_zero]
    have hH₁_pow : ∀ n : ℕ, H₁ ^ n =
        ((((E + p) ^ 2) ^ n : ℝ) : ℂ) • Q₁ + ((((E - p) ^ 2) ^ n : ℝ) : ℂ) • Q₂ := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, Complex.ofReal_one, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Q₂, P, Fin.zero_eta, Fin.mk_one] <;> ring
      | succ n ih =>
        rw [pow_succ, ih]
        simp only [H₁, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he1, he2,
          he12, he21, smul_zero, add_zero, zero_add]
        congr 1 <;> congr 1 <;> push_cast <;> ring
    have hH₁_k : H₁ ^ k = 1 := by
      have hblock : ∀ n : ℕ, (dualMapH m E p θ φ) ^ n =
          blockFour (H₁ ^ n) 0 0 ((matTwo
            ((E : ℂ) ^ 2 - 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)
            (-2 * Complex.exp (-(I * (φ : ℂ))) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
            (-2 * Complex.exp (I * (φ : ℂ)) * (E : ℂ) * (p : ℂ) * (Real.sin θ : ℂ))
            ((E : ℂ) ^ 2 + 2 * (p : ℂ) * (Real.cos θ : ℂ) * (E : ℂ) + (p : ℂ) ^ 2)) ^ n) := by
        intro n
        induction n with
        | zero => simp [blockFour_one]
        | succ n ih =>
          rw [pow_succ, ih, dualMapH_eq_matrix hm θ φ, hH₁_eq, blockFour_mul]
          simp only [zero_mul, mul_zero, zero_add, add_zero, ← pow_succ]
      rw [hblock k, blockFour_one] at hmat_pow
      ext i j; fin_cases i <;> fin_cases j
      · simpa using congrFun (congrFun hmat_pow 0) 0
      · simpa using congrFun (congrFun hmat_pow 0) 1
      · simpa using congrFun (congrFun hmat_pow 1) 0
      · simpa using congrFun (congrFun hmat_pow 1) 1
    have htr1 : Matrix.trace Q₁ = 1 := by simp [Q₁, P, Matrix.trace, Fin.sum_univ_two]; ring
    have htr2 : Matrix.trace Q₂ = 1 := by simp [Q₂, P, Matrix.trace, Fin.sum_univ_two]; ring
    have hlam1 : ((E + p) ^ 2) ^ k = (1 : ℝ) := by
      have h := congrArg Matrix.trace (show H₁ ^ k * Q₁ = Q₁ by rw [hH₁_k, one_mul])
      rw [hH₁_pow, add_mul, Matrix.smul_mul, Matrix.smul_mul, he1, he21, smul_zero, add_zero,
        Matrix.trace_smul, smul_eq_mul, htr1, mul_one] at h
      exact Complex.ofReal_injective h
    have hlam2 : ((E - p) ^ 2) ^ k = (1 : ℝ) := by
      have h := congrArg Matrix.trace (show H₁ ^ k * Q₂ = Q₂ by rw [hH₁_k, one_mul])
      rw [hH₁_pow, add_mul, Matrix.smul_mul, Matrix.smul_mul, he12, he2, smul_zero, zero_add,
        Matrix.trace_smul, smul_eq_mul, htr2, mul_one] at h
      exact Complex.ofReal_injective h
    have h_gt : ((E - p) ^ 2) ^ k < ((E + p) ^ 2) ^ k :=
      pow_lt_pow_left₀ (by nlinarith) (sq_nonneg _) hk
    linarith

/-- **Section 3.1 (line 530)**: For `p > 0` (`E > 0`, `E² - p² = m²`), `G_ℱ` is a proper
subgroup of `G_ℋ` (`G_ℱ < G_ℋ`). -/
theorem groupGF_lt_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : 0 < E) (hp : 0 < p)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    groupGF hm hE.ne' hp.ne' θ φ < groupGH hm hE.ne' hp.ne' hshell θ φ := by
  refine lt_of_le_of_ne (groupGF_le_groupGH hm hE.ne' hp.ne' hshell θ φ) ?_
  intro heq
  have hfin : Finite (groupGF hm hE.ne' hp.ne' θ φ) :=
    (groupGF_mulEquiv_kleinFour hm hE.ne' hp.ne' θ φ).toEquiv.finite_iff.mpr inferInstance
  have hinf : Infinite (groupGH hm hE.ne' hp.ne' hshell θ φ) :=
    infinite_groupGH hm hE hp hshell θ φ
  rw [← heq] at hinf
  exact @Finite.false _ hinf hfin

/-! ### Boundedness of `G_ℱ` vs Unboundedness of `G_{Ξ†}` (Section 3.1, line 530) -/

/-- **Section 3.1 (line 530)**: Every entry of every element of `G_ℱ = {I, 𝒢, ℱ, 𝒢ℱ}` has norm
at most `1`, uniformly across all parameters `(m, E, p, θ, φ)`. -/
theorem groupGF_entry_norm_le_one {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (θ φ : ℝ) :
    ∀ g ∈ groupGF hm hE hp θ φ, ∀ i j : Fin 4, ‖g.1 i j‖ ≤ 1 := by
  have ha : dualUnitG (p := p) hm hE θ φ * dualUnitG (p := p) hm hE θ φ = 1 :=
    Units.ext (dualMapG_mul_self hm hE θ φ)
  have hb : dualUnitF (E := E) hm hp θ φ * dualUnitF (E := E) hm hp θ φ = 1 :=
    Units.ext (dualMapF_mul_self hm hp θ φ)
  have hcomm : Commute (dualUnitG (p := p) hm hE θ φ) (dualUnitF (E := E) hm hp θ φ) :=
    Units.ext (commute_dualMapF_dualMapG m E p θ φ).symm.eq
  intro g hg i j
  rw [groupGF_def] at hg
  rcases mem_closure_commuting_involutions ha hb hcomm hg with rfl | rfl | rfl | rfl
  · by_cases hij : i = j
    · simp [hij]
    · simp [Matrix.one_apply_ne hij]
  · change ‖dualMapG m E p θ φ i j‖ ≤ 1
    rw [dualMapG_eq_matrix hm hE θ φ]
    fin_cases i <;> fin_cases j <;> simp [norm_exp_neg_I_mul]
  · change ‖dualMapF m E p θ φ i j‖ ≤ 1
    rw [dualMapF_eq_I_smul_appendixMatrix hm hp θ φ, dualMapFAppendix_def]
    fin_cases i <;> fin_cases j <;> simp [norm_exp_neg_I_mul, Real.abs_cos_le_one,
      Real.abs_sin_le_one, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · let F₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      matTwo (-(Real.sin θ : ℂ)) (Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
        (Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (Real.sin θ : ℂ)
    have hF₂ : matTwo (Real.sin θ : ℂ) (-Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ))
        (-Complex.exp (I * (φ : ℂ)) * (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)) = -F₁ := by
      ext r c; fin_cases r <;> fin_cases c <;> simp only [F₁, Matrix.neg_apply, Fin.zero_eta,
        Fin.mk_one, matTwo_apply_zero_zero, matTwo_apply_zero_one, matTwo_apply_one_zero,
        matTwo_apply_one_one] <;> ring
    have hBF₁ :
        matTwo 0 (-I * Complex.exp (-(I * (φ : ℂ)))) (I * Complex.exp (I * (φ : ℂ))) 0 * F₁ =
          matTwo (-I * (Real.cos θ : ℂ))
            (-I * Complex.exp (-(I * (φ : ℂ))) * (Real.sin θ : ℂ))
            (-I * Complex.exp (I * (φ : ℂ)) * (Real.sin θ : ℂ)) (I * (Real.cos θ : ℂ)) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp only [F₁, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
          matTwo_apply_zero_zero, matTwo_apply_zero_one, matTwo_apply_one_zero,
          matTwo_apply_one_one, zero_mul, add_zero, zero_add]
      · trans (-I * (Real.cos θ : ℂ)) *
            (Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)))
        · ring
        · rw [exp_neg_I_mul_mul, mul_one]
      · ring
      · trans (I * (Real.cos θ : ℂ)) *
            (Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ))))
        · ring
        · rw [exp_I_mul_mul_neg, mul_one]
    change ‖(dualMapG m E p θ φ * dualMapF m E p θ φ) i j‖ ≤ 1
    rw [dualMapG_eq_matrix hm hE θ φ, dualMapF_eq_I_smul_appendixMatrix hm hp θ φ,
      dualMapFAppendix_def, Matrix.mul_smul, blockFour_mul, hF₂, Matrix.mul_neg, hBF₁]
    simp only [zero_mul, mul_zero, zero_add, add_zero, smul_blockFour, smul_zero]
    fin_cases i <;> fin_cases j <;> simp [norm_exp_neg_I_mul, Real.abs_cos_le_one,
      Real.abs_sin_le_one, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- **Section 3.1 (line 530)**: Concrete on-shell witness (`m = 4, E = 5, p = 3, θ = 0, φ = 0`)
showing `G_{Ξ†}` contains an element with an entry of norm `2 > 1`, contrasting with
`groupGF_entry_norm_le_one`. -/
theorem groupGXiDagger_entry_norm_gt_one :
    ∃ (hm : (4 : ℝ) ≠ 0) (hE : (5 : ℝ) ≠ 0) (hshell : (5 : ℝ) ^ 2 - 3 ^ 2 = (4 : ℝ) ^ 2),
      dualUnitXiDagger hm hshell 0 0 ∈ groupGXiDagger hm hE hshell 0 0 ∧
        1 < ‖(dualUnitXiDagger hm hshell 0 0).1 1 0‖ := by
  refine ⟨by norm_num, by norm_num, by norm_num, Subgroup.subset_closure (by simp), ?_⟩
  rw [dualUnitXiDagger_def]
  simp only [elkoXiDagger_def, blockFour_apply_1_0, elkoXiUpperBlock_def, Matrix.smul_apply,
    matTwo_apply_one_zero, smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Real.cos_zero, Complex.ofReal_one, mul_one, Complex.ofReal_ofNat]
  have hval : -(I / (4 : ℂ)) * (-1 * ((5 : ℂ) + (3 : ℂ))) = (2 : ℂ) * I := by ring
  rw [hval, norm_mul, Complex.norm_I, mul_one]
  norm_num

/-- **Section 3.1 (line 530)**: Along the mass shell `E² - p² = m²`, the `G_{Ξ†}` family has
arbitrarily large matrix entries, reflecting the non-compactness of the momentum hyperboloid
in contrast with the compact angular parameters defining `G_ℱ`. -/
theorem unbounded_elkoXiDagger_family (R : ℝ) :
    ∃ (m E p θ φ : ℝ) (hm : m ≠ 0) (hE : E ≠ 0) (hshell : E ^ 2 - p ^ 2 = m ^ 2),
      ∃ g ∈ groupGXiDagger hm hE hshell θ φ, ∃ i j : Fin 4, R < ‖g.1 i j‖ := by
  let t : ℝ := max R 1 + 1
  have ht_pos : 0 < t := by have : 1 ≤ max R 1 := le_max_right R 1; linarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hRt : R < t := by have : R ≤ max R 1 := le_max_left R 1; linarith
  let E : ℝ := (t ^ 2 + 1) / (2 * t)
  let p : ℝ := (t ^ 2 - 1) / (2 * t)
  have hE : E ≠ 0 := (div_pos (by positivity : 0 < t ^ 2 + 1) (by positivity : 0 < 2 * t)).ne'
  have hshell : E ^ 2 - p ^ 2 = (1 : ℝ) ^ 2 := by
    simp only [E, p]; field_simp [ht_ne]; ring
  refine ⟨1, E, p, 0, 0, one_ne_zero, hE, hshell, dualUnitXiDagger one_ne_zero hshell 0 0,
    Subgroup.subset_closure (by simp), 1, 0, ?_⟩
  rw [dualUnitXiDagger_def]
  simp only [elkoXiDagger_def, blockFour_apply_1_0, elkoXiUpperBlock_def, Matrix.smul_apply,
    matTwo_apply_one_zero, smul_eq_mul, Complex.ofReal_one, div_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Real.cos_zero, mul_one]
  have hEp : E + p = t := by simp only [E, p]; field_simp [ht_ne]; ring
  have hval : -I * (-1 * ((E : ℂ) + (p : ℂ))) = I * (t : ℂ) := by
    have hEpC : (E : ℂ) + (p : ℂ) = (t : ℂ) := by exact_mod_cast hEp
    rw [hEpC]; ring
  rw [hval, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht_pos]
  exact hRt

/-! ### Section 5: Strict Coarsening of `Ω`-Equivalence Classes (`[ψ]_{G_ℱ} ⊂ [ψ]_{G_ℋ}`) -/

/-- **Section 5 (line 639)**: Every `G_ℱ`-equivalence class is contained in the corresponding
`G_ℋ`-equivalence class. -/
theorem omegaEquivClass_groupGF_subset_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : E ≠ 0) (hp : p ≠ 0)
    (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) (ψ : Fin 4 → ℂ) :
    omegaEquivClass (groupGF hm hE hp θ φ) ψ ⊆
      omegaEquivClass (groupGH hm hE hp hshell θ φ) ψ := by
  intro χ hχ
  rw [mem_omegaEquivClass_iff] at hχ ⊢
  exact omegaEquiv_of_le (groupGF_le_groupGH hm hE hp hshell θ φ) hχ

/-- **Section 5 (line 639)**: Concrete on-shell witness (`m = 4, E = 5, p = 3, θ = 0, φ = 0`,
`ψ₀ = Pi.single 0 1`) demonstrating that `G_ℋ` strictly coarsens the `Ω`-equivalence classes of
`G_ℱ`: `[ψ₀]_{G_ℱ} ⊂ [ψ₀]_{G_ℋ}`. -/
theorem omegaEquivClass_groupGF_ssubset_groupGH :
    ∃ (hm : (4 : ℝ) ≠ 0) (hE : (5 : ℝ) ≠ 0) (hp : (3 : ℝ) ≠ 0)
      (hshell : (5 : ℝ) ^ 2 - 3 ^ 2 = (4 : ℝ) ^ 2),
      omegaEquivClass (groupGF hm hE hp 0 0) (Pi.single (0 : Fin 4) (1 : ℂ)) ⊂
        omegaEquivClass (groupGH hm hE hp hshell 0 0) (Pi.single (0 : Fin 4) (1 : ℂ)) := by
  have hm : (4 : ℝ) ≠ 0 := by norm_num
  have hE : (5 : ℝ) ≠ 0 := by norm_num
  have hp : (3 : ℝ) ≠ 0 := by norm_num
  have hshell : (5 : ℝ) ^ 2 - 3 ^ 2 = (4 : ℝ) ^ 2 := by norm_num
  refine ⟨hm, hE, hp, hshell, Set.ssubset_iff_exists.mpr ?_⟩
  refine ⟨omegaEquivClass_groupGF_subset_groupGH hm hE hp hshell 0 0 _, ?_⟩
  let ψ₀ : Fin 4 → ℂ := Pi.single (0 : Fin 4) (1 : ℂ)
  let χ : Fin 4 → ℂ := dualUnitH hm hshell 0 0 • ψ₀
  refine ⟨χ, ?_, ?_⟩
  · rw [mem_omegaEquivClass_iff, omegaEquiv_def]
    exact ⟨⟨dualUnitH hm hshell 0 0, Subgroup.subset_closure (by simp)⟩, rfl⟩
  · intro hmem
    rw [mem_omegaEquivClass_iff, omegaEquiv_def] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hcoord := congrFun hg 0
    have hg0 : ((g : Matrix.GeneralLinearGroup (Fin 4) ℂ) • ψ₀) 0 = g.1.1 0 0 := by
      change (g.1.1.mulVec (Pi.single (0 : Fin 4) (1 : ℂ))) 0 = g.1.1 0 0
      rw [Matrix.mulVec_single, Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.col_apply]
    have hχ0 : χ 0 = (64 : ℂ) := by
      change (dualMapH 4 5 3 0 0).mulVec (Pi.single (0 : Fin 4) (1 : ℂ)) 0 = (64 : ℂ)
      rw [Matrix.mulVec_single, Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.col_apply,
        dualMapH_eq_matrix hm 0 0]
      simp [Real.cos_zero]
      norm_num
    rw [hg0, hχ0] at hcoord
    have hle := groupGF_entry_norm_le_one hm hE hp 0 0 g.1 g.2 0 0
    rw [hcoord] at hle
    norm_num at hle

/-- **Section 5 (line 639)**: For every on-shell momentum (`m ≠ 0`, `0 < E`, `0 < p`,
`E² - p² = m²`) and every `(θ, φ)`, there exists a spinor `ψ` whose `G_ℋ`-equivalence class
strictly contains its `G_ℱ`-equivalence class. -/
theorem exists_omegaEquivClass_groupGF_ssubset_groupGH {m E p : ℝ} (hm : m ≠ 0) (hE : 0 < E)
    (hp : 0 < p) (hshell : E ^ 2 - p ^ 2 = m ^ 2) (θ φ : ℝ) :
    ∃ ψ : Fin 4 → ℂ,
      omegaEquivClass (groupGF hm hE.ne' hp.ne' θ φ) ψ ⊂
        omegaEquivClass (groupGH hm hE.ne' hp.ne' hshell θ φ) ψ := by
  by_contra hnone
  push Not at hnone
  have heq : ∀ ψ : Fin 4 → ℂ,
      omegaEquivClass (groupGF hm hE.ne' hp.ne' θ φ) ψ =
        omegaEquivClass (groupGH hm hE.ne' hp.ne' hshell θ φ) ψ := by
    intro ψ
    have hsub := omegaEquivClass_groupGF_subset_groupGH hm hE.ne' hp.ne' hshell θ φ ψ
    exact le_antisymm hsub (by
      intro x hx
      by_contra hnot
      exact hnone ψ (Set.ssubset_iff_exists.mpr ⟨hsub, x, hx, hnot⟩))
  have hfin_GF : Finite (groupGF hm hE.ne' hp.ne' θ φ) :=
    (groupGF_mulEquiv_kleinFour hm hE.ne' hp.ne' θ φ).toEquiv.finite_iff.mpr inferInstance
  have hfin_orbit : ∀ k : Fin 4,
      Finite (omegaEquivClass (groupGF hm hE.ne' hp.ne' θ φ) (Pi.single k (1 : ℂ))) := fun k => by
    rw [omegaEquivClass_def]
    exact (Set.finite_range _).to_subtype
  let emb : groupGH hm hE.ne' hp.ne' hshell θ φ →
      (k : Fin 4) → ↥(omegaEquivClass (groupGF hm hE.ne' hp.ne' θ φ) (Pi.single k (1 : ℂ))) :=
    fun g k => ⟨(g : Matrix.GeneralLinearGroup (Fin 4) ℂ) • Pi.single k (1 : ℂ), by
      rw [heq (Pi.single k (1 : ℂ)), mem_omegaEquivClass_iff, omegaEquiv_def]
      exact ⟨g, rfl⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    ext i j
    have hcoord := congrFun (congrArg Subtype.val (congrFun h j)) i
    have hmul : ∀ (A : Matrix.GeneralLinearGroup (Fin 4) ℂ),
        (A • (Pi.single j (1 : ℂ) : Fin 4 → ℂ)) i = A.1 i j := fun A => by
      change (A.1.mulVec (Pi.single j (1 : ℂ) : Fin 4 → ℂ)) i = A.1 i j
      rw [Matrix.mulVec_single, Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.col_apply]
    simpa only [emb, hmul] using hcoord
  exact @Finite.false _ (infinite_groupGH hm hE hp hshell θ φ) (Finite.of_injective emb hemb_inj)

end Papers.arxiv_2512_00238
