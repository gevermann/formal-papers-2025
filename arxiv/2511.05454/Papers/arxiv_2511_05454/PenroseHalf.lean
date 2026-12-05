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

public import Papers.arxiv_2511_05454.KleinConfiguration
public import Papers.arxiv_2511_05454.PenroseHalfData

import PaperLib.LinearAlgebra.Projectivization.CrossRatio

/-!
# The Half-Penrose Configuration Groupoid: Lemmas 1–2, Corollary 1, and Theorem `HPA4`

Section 4.1 of Kettinger (arXiv:2511.05454) under standard Lean axioms:

* Lemma 1 (`penroseAutX_eq_range`, `penroseAutX_iso_A4`): the 12 explicit matrices over
  $\mathbb{Z}[t]$ generate $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}}) \cong A_4$, and the odd
  transposition $(\infty \leftrightarrow 0)$ fixing $t, -t^2$ fails because it maps $-t^2 \mapsto
  -1 \notin X$ (`penroseX_transposition_obstruction`).
* Lemma 2 (`penroseAutY_eq_range`, `penroseAutY_iso_A4`): the 12 explicit matrices for $Y$
  generate $\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}}) \cong A_4$
  (`penroseY_transposition_obstruction`).
* Corollary 1 (`penroseLineStab_iso_A4`): for every line $L \in \mathcal{L}$ of the Penrose
  configuration, $\mathrm{Aut}_{L \cap \mathcal{P}}(L) \cong A_4$.
* Simple morphisms (`IsSimpleMorphism`): projective projections between three distinct lines.
* Theorem `HPA4` (`hpa4_distinct`, `hpa4`): every simple projection in the half-Penrose spread
  $\mathcal{E} = \{L_0, L_2, L_4, L_6, L_8\}$ preserves the 20-point configuration $\mathcal{P}^*$,
  the groupoids $(\mathcal{E}, \Pi^*)$ and $(\mathcal{E}, \Pi)$ are connected, and explicit
  loops of orders $3$ and $2$ generate $A_4$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### 1. Abstract 4-Point $A_4$ Stabilizer Characterization -/

section FourPointA4

private lemma mat2_mul_vec_ne_zero (M : Matrix (Fin 2) (Fin 2) EisensteinInt) (hM : M.det ≠ 0)
    {u v : EisensteinInt} (huv : u ≠ 0 ∨ v ≠ 0) :
    M 0 0 * u + M 0 1 * v ≠ 0 ∨ M 1 0 * u + M 1 1 * v ≠ 0 := by
  by_contra h
  rw [not_or, not_ne_iff, not_ne_iff] at h
  have hu : M.det * u = 0 := by
    rw [Matrix.det_fin_two]; linear_combination M 1 1 * h.1 - M 0 1 * h.2
  have hv : M.det * v = 0 := by
    rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h.1 + M 0 0 * h.2
  rcases huv with hu0 | hv0
  · exact hu0 ((mul_eq_zero.mp hu).resolve_left hM)
  · exact hv0 ((mul_eq_zero.mp hv).resolve_left hM)

private lemma pgl_action_on_ptOfVec {t : ℂ} (ht : t ^ 2 + t + 1 = 0)
    (M : Matrix (Fin 2) (Fin 2) EisensteinInt) (hM : M.det ≠ 0)
    {u v u' v' : EisensteinInt} (huv : u ≠ 0 ∨ v ≠ 0) (huv' : u' ≠ 0 ∨ v' ≠ 0)
    (hprop : (M 0 0 * u + M 0 1 * v) * v' = u' * (M 1 0 * u + M 1 1 * v)) :
    RingHom.mapPGL (eisensteinToComplex t ht) M (eisensteinToComplex_ne_zero t ht hM) •
        ptOfVec (eisensteinToComplex t ht) u v =
      ptOfVec (eisensteinToComplex t ht) u' v' := by
  have h_amb : eisensteinToComplex t ht u ≠ 0 ∨ eisensteinToComplex t ht v ≠ 0 :=
    huv.elim (fun h ↦ Or.inl (eisensteinToComplex_ne_zero t ht h))
      (fun h ↦ Or.inr (eisensteinToComplex_ne_zero t ht h))
  rw [RingHom.mapPGL_smul_ptOfVec _ M _ u v h_amb]
  exact (ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
    (mat2_mul_vec_ne_zero M hM huv) huv').mpr hprop

private lemma fourPoint_stab_eq_range_and_iso (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (ptsE : Fin 4 → EisensteinInt × EisensteinInt)
    (hpts_ne : ∀ j, (ptsE j).1 ≠ 0 ∨ (ptsE j).2 ≠ 0)
    (hpts_inj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2))
    (mats : Fin 12 → Matrix (Fin 2) (Fin 2) EisensteinInt)
    (hmats_det : ∀ k, (mats k).det ≠ 0)
    (hact : ∀ k j,
      (mats k 0 0 * (ptsE j).1 + mats k 0 1 * (ptsE j).2) * (ptsE (penroseEvenPerm k j)).2 =
        (ptsE (penroseEvenPerm k j)).1 *
          (mats k 1 0 * (ptsE j).1 + mats k 1 1 * (ptsE j).2))
    (h_no_swap : ¬ ∃ γ ∈ stabSetPGL (Set.range fun j ↦
        ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2),
      let pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
      γ • pts 0 = pts 1 ∧ γ • pts 1 = pts 0 ∧ γ • pts 2 = pts 2 ∧ γ • pts 3 = pts 3) :
    let pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
    let S := Set.range pts
    let pglOf := fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (mats k)
      (eisensteinToComplex_ne_zero t ht (hmats_det k))
    (stabSetPGL S : Set PGL(2, ℂ)) = Set.range pglOf ∧
      Function.Injective pglOf ∧ Nonempty (stabSetPGL S ≃* alternatingGroup (Fin 4)) := by
  dsimp only
  set pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
  set S := Set.range pts
  have hS3 : ∃ z₁ z₂ z₃ : OnePoint ℂ,
      z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ :=
    ⟨pts 0, pts 1, pts 2, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩,
      hpts_inj.ne (by decide), hpts_inj.ne (by decide), hpts_inj.ne (by decide)⟩
  set pglOf := fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (mats k)
    (eisensteinToComplex_ne_zero t ht (hmats_det k))
  have hpgl_act (k : Fin 12) (j : Fin 4) : pglOf k • pts j = pts (penroseEvenPerm k j) :=
    pgl_action_on_ptOfVec ht (mats k) (hmats_det k) (hpts_ne j)
      (hpts_ne (penroseEvenPerm k j)) (hact k j)
  have hpgl_mem (k : Fin 12) : pglOf k ∈ stabSetPGL S := by
    refine mem_stabSetPGL_of_finite (Set.finite_range pts) ?_
    rintro _ ⟨j, rfl⟩; exact ⟨penroseEvenPerm k j, (hpgl_act k j).symm⟩
  let eS : Fin 4 ≃ S := Equiv.ofBijective (fun j ↦ (⟨pts j, ⟨j, rfl⟩⟩ : S))
    ⟨fun a b h ↦ hpts_inj (congrArg Subtype.val h), fun ⟨_, j, rfl⟩ ↦ ⟨j, rfl⟩⟩
  let ePerm : Equiv.Perm S ≃* Equiv.Perm (Fin 4) :=
    { toEquiv := Equiv.permCongr eS.symm, map_mul' := fun σ τ ↦ Equiv.ext fun x ↦ by simp }
  let φ : stabSetPGL S →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp (stabSetPGL.toPerm S)
  have hφ_inj : Function.Injective φ := ePerm.injective.comp (stabSetPGL.toPerm_injective hS3)
  have hφ_apply (γ : stabSetPGL S) (j : Fin 4) : pts (φ γ j) = (γ : PGL(2, ℂ)) • pts j := by
    have h1 : eS (φ γ j) = stabSetPGL.toPerm S γ (eS j) := by simp [φ, ePerm, Equiv.permCongr_apply]
    rw [show pts (φ γ j) = (eS (φ γ j) : OnePoint ℂ) from rfl, h1, stabSetPGL.toPerm_apply_coe]
    rfl
  have hφ_pgl (k : Fin 12) : φ ⟨pglOf k, hpgl_mem k⟩ = penroseEvenPerm k :=
    Equiv.ext fun j ↦ hpts_inj ((hφ_apply ⟨pglOf k, hpgl_mem k⟩ j).trans (hpgl_act k j))
  have hle_A4 : alternatingGroup (Fin 4) ≤ φ.range := fun σ hσ ↦ by
    obtain ⟨k, hk⟩ := penroseEvenPerm_surjective ⟨σ, hσ⟩
    exact ⟨⟨pglOf k, hpgl_mem k⟩, (hφ_pgl k).trans hk⟩
  have hbad_not_swap : Equiv.swap (0 : Fin 4) 1 ∉ φ.range := fun ⟨γ, hγ⟩ ↦ h_no_swap ⟨γ, γ.2,
    by rw [← hφ_apply γ 0, hγ, Equiv.swap_apply_left],
    by rw [← hφ_apply γ 1, hγ, Equiv.swap_apply_right],
    by rw [← hφ_apply γ 2, hγ, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)],
    by rw [← hφ_apply γ 3, hγ, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]⟩
  have hrange_A4 : φ.range = alternatingGroup (Fin 4) :=
    subgroup_perm_fin_four_eq_alternating_of_le_ne_top hle_A4
      (fun htop ↦ hbad_not_swap (htop ▸ Subgroup.mem_top _))
  refine ⟨?_, ?_, ?_⟩
  · ext γ; refine ⟨fun hγ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hpgl_mem k⟩
    obtain ⟨k, hk⟩ := penroseEvenPerm_surjective ⟨φ ⟨γ, hγ⟩, hrange_A4 ▸ ⟨⟨γ, hγ⟩, rfl⟩⟩
    exact ⟨k, congrArg Subtype.val (hφ_inj ((hφ_pgl k).trans hk))⟩
  · intro j k hjk
    have hsub : (⟨pglOf j, hpgl_mem j⟩ : stabSetPGL S) = ⟨pglOf k, hpgl_mem k⟩ := Subtype.ext hjk
    exact penroseEvenPerm_injective ((hφ_pgl j).symm.trans ((congrArg φ hsub).trans (hφ_pgl k)))
  · refine ⟨MulEquiv.ofBijective (φ.codRestrict (alternatingGroup (Fin 4))
      (fun γ ↦ hrange_A4 ▸ ⟨γ, rfl⟩))
      ⟨fun _ _ hab ↦ hφ_inj (congrArg Subtype.val hab), fun σ ↦ by
        obtain ⟨γ, hγ⟩ := show σ.1 ∈ φ.range from hrange_A4.symm ▸ σ.2
        exact ⟨γ, Subtype.ext hγ⟩⟩⟩

private lemma fourPoint_transposition_obstruction (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (ptsE : Fin 4 → EisensteinInt × EisensteinInt)
    (hpts_ne : ∀ j, (ptsE j).1 ≠ 0 ∨ (ptsE j).2 ≠ 0)
    (hpts_inj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2))
    (badMat : Matrix (Fin 2) (Fin 2) EisensteinInt) (hbad_det : badMat.det ≠ 0)
    (hbad_012 :
      ((badMat 0 0 * (ptsE 0).1 + badMat 0 1 * (ptsE 0).2) * (ptsE 1).2 =
        (ptsE 1).1 * (badMat 1 0 * (ptsE 0).1 + badMat 1 1 * (ptsE 0).2)) ∧
      ((badMat 0 0 * (ptsE 1).1 + badMat 0 1 * (ptsE 1).2) * (ptsE 0).2 =
        (ptsE 0).1 * (badMat 1 0 * (ptsE 1).1 + badMat 1 1 * (ptsE 1).2)) ∧
      ((badMat 0 0 * (ptsE 2).1 + badMat 0 1 * (ptsE 2).2) * (ptsE 2).2 =
        (ptsE 2).1 * (badMat 1 0 * (ptsE 2).1 + badMat 1 1 * (ptsE 2).2)))
    (targetE : EisensteinInt × EisensteinInt) (htarget_ne : targetE.1 ≠ 0 ∨ targetE.2 ≠ 0)
    (hact_3 : (badMat 0 0 * (ptsE 3).1 + badMat 0 1 * (ptsE 3).2) * targetE.2 =
      targetE.1 * (badMat 1 0 * (ptsE 3).1 + badMat 1 1 * (ptsE 3).2))
    (hnot_mem : ∀ j : Fin 4, (ptsE j).1 * targetE.2 ≠ targetE.1 * (ptsE j).2) :
    let pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
    let γ₀ := RingHom.mapPGL (eisensteinToComplex t ht) badMat
      (eisensteinToComplex_ne_zero t ht hbad_det)
    let w := ptOfVec (eisensteinToComplex t ht) targetE.1 targetE.2
    (∃! γ : PGL(2, ℂ), γ • pts 0 = pts 1 ∧ γ • pts 1 = pts 0 ∧ γ • pts 2 = pts 2) ∧
      (γ₀ • pts 3 = w) ∧ (w ∉ Set.range pts) ∧
      (¬ ∃ γ ∈ stabSetPGL (Set.range pts),
        γ • pts 0 = pts 1 ∧ γ • pts 1 = pts 0 ∧ γ • pts 2 = pts 2 ∧ γ • pts 3 = pts 3) := by
  dsimp only
  set pts := fun j ↦ ptOfVec (eisensteinToComplex t ht) (ptsE j).1 (ptsE j).2
  set γ₀ := RingHom.mapPGL (eisensteinToComplex t ht) badMat
    (eisensteinToComplex_ne_zero t ht hbad_det)
  set w := ptOfVec (eisensteinToComplex t ht) targetE.1 targetE.2
  have h012 : γ₀ • pts 0 = pts 1 ∧ γ₀ • pts 1 = pts 0 ∧ γ₀ • pts 2 = pts 2 :=
    ⟨pgl_action_on_ptOfVec ht badMat hbad_det (hpts_ne 0) (hpts_ne 1) hbad_012.1,
      pgl_action_on_ptOfVec ht badMat hbad_det (hpts_ne 1) (hpts_ne 0) hbad_012.2.1,
      pgl_action_on_ptOfVec ht badMat hbad_det (hpts_ne 2) (hpts_ne 2) hbad_012.2.2⟩
  have huniq : ∃! γ : PGL(2, ℂ), γ • pts 0 = pts 1 ∧ γ • pts 1 = pts 0 ∧ γ • pts 2 = pts 2 :=
    ⟨γ₀, h012, fun γ hγ ↦ (OnePoint.existsUnique_pgl_smul_three
      (hpts_inj.ne (by decide : (0 : Fin 4) ≠ 1)) (hpts_inj.ne (by decide : (0 : Fin 4) ≠ 2))
      (hpts_inj.ne (by decide : (1 : Fin 4) ≠ 2)) (hpts_inj.ne (by decide : (1 : Fin 4) ≠ 0))
      (hpts_inj.ne (by decide : (1 : Fin 4) ≠ 2))
      (hpts_inj.ne (by decide : (0 : Fin 4) ≠ 2))).unique hγ h012⟩
  have h3 : γ₀ • pts 3 = w :=
    pgl_action_on_ptOfVec ht badMat hbad_det (hpts_ne 3) htarget_ne hact_3
  have hw : w ∉ Set.range pts := by
    rintro ⟨j, hj⟩
    rw [ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht)
      (hpts_ne j) htarget_ne] at hj
    exact hnot_mem j hj
  refine ⟨huniq, h3, hw, ?_⟩
  rintro ⟨γ, _, hg0, hg1, hg2, hg3⟩
  rw [huniq.unique ⟨hg0, hg1, hg2⟩ h012, h3] at hg3
  exact hw ⟨3, hg3.symm⟩

end FourPointA4

/-! ### 2. Lemma 1: $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}}) = G_X \cong A_4$ -/

section Lemma1AutX

/-- The 12 elements of $G_X \subseteq \mathrm{PGL}(2, \mathbb{C})$. -/
noncomputable def penroseGXPGL (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 12) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) (penroseGXMatE k)
    (eisensteinToComplex_ne_zero t ht (penroseGXMatE_det_ne_zero k))

/-- Unapplied definitional equality for `penroseGXPGL`. -/
theorem penroseGXPGL_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 12) :
    penroseGXPGL t ht k = RingHom.mapPGL (eisensteinToComplex t ht) (penroseGXMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGXMatE_det_ne_zero k)) := by rfl

/-- **Transposition obstruction for $X$** (`main.tex` L671–700): the unique projective map
$\gamma \in \mathrm{PGL}(2, \mathbb{C})$ swapping $\infty \leftrightarrow 0$ and fixing $t$
is $\begin{pmatrix} 0 & t^2 \\ 1 & 0 \end{pmatrix}$, which maps $-t^2 \mapsto -1 \notin X$;
hence no element of $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}})$ induces that transposition. -/
theorem penroseX_transposition_obstruction (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    let γ₀ := RingHom.mapPGL (eisensteinToComplex t ht) penroseSwapXMatE
      (eisensteinToComplex_ne_zero t ht penroseSwapXMatE_det_ne_zero)
    (∃! γ : PGL(2, ℂ),
      γ • penroseXPt t ht 0 = penroseXPt t ht 1 ∧
      γ • penroseXPt t ht 1 = penroseXPt t ht 0 ∧
      γ • penroseXPt t ht 2 = penroseXPt t ht 2) ∧
    (γ₀ • penroseXPt t ht 3 = ((-1 : ℂ) : OnePoint ℂ)) ∧
    (((-1 : ℂ) : OnePoint ℂ) ∉ penroseXSet t ht) ∧
    (¬ ∃ γ ∈ stabSetPGL (penroseXSet t ht),
      γ • penroseXPt t ht 0 = penroseXPt t ht 1 ∧
      γ • penroseXPt t ht 1 = penroseXPt t ht 0 ∧
      γ • penroseXPt t ht 2 = penroseXPt t ht 2 ∧
      γ • penroseXPt t ht 3 = penroseXPt t ht 3) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (penroseXE j).1 (penroseXE j).2) := by
    simpa only [← penroseXPt_apply] using penroseXPt_injective t ht
  have hm1 : ((-1 : ℂ) : OnePoint ℂ) = ptOfVec (eisensteinToComplex t ht) (-1) 1 := by
    rw [ptOfVec_of_ne_zero _ (by simp), map_neg, map_one, div_one]
  have h := fourPoint_transposition_obstruction t ht penroseXE penroseXE_ne_zero hinj
    penroseSwapXMatE penroseSwapXMatE_det_ne_zero penroseSwapXMatE_act_012 (-1, 1)
    (Or.inr one_ne_zero) penroseSwapXMatE_act_3_neg1 penroseXE_ne_neg_one
  have hS : Set.range (fun j ↦ penroseXPt t ht j) = penroseXSet t ht := by
    ext z; simp [penroseXPt_apply]
  simp only [← penroseXPt_apply, ← hm1] at h; rwa [hS] at h

private lemma penroseX_stab_bundle (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseXSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGXPGL t ht) ∧
      Function.Injective (penroseGXPGL t ht) ∧
      Nonempty (stabSetPGL (penroseXSet t ht) ≃* alternatingGroup (Fin 4)) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (penroseXE j).1 (penroseXE j).2) := by
    simpa only [← penroseXPt_apply] using penroseXPt_injective t ht
  have hS : Set.range (fun j ↦ ptOfVec (eisensteinToComplex t ht)
      (penroseXE j).1 (penroseXE j).2) = penroseXSet t ht := by ext z; simp [penroseXPt_apply]
  have hno := (penroseX_transposition_obstruction t ht).2.2.2
  simp only [penroseXPt_apply, ← hS] at hno
  have h := fourPoint_stab_eq_range_and_iso t ht penroseXE penroseXE_ne_zero hinj
    penroseGXMatE penroseGXMatE_det_ne_zero penroseGXMatE_act hno
  have hPGL : (fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (penroseGXMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGXMatE_det_ne_zero k))) = penroseGXPGL t ht :=
    funext fun k ↦ (penroseGXPGL_def t ht k).symm
  dsimp only at h; rw [hS, hPGL] at h; exact h

/-- **Lemma 1 (exact equality)**: $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}}) = G_X$. -/
theorem penroseAutX_eq_range (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseXSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGXPGL t ht) :=
  (penroseX_stab_bundle t ht).1

/-- The 12 explicit generators `penroseGXPGL t ht` are pairwise distinct in
$\mathrm{PGL}(2, \mathbb{C})$. -/
theorem penroseGXPGL_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseGXPGL t ht) :=
  (penroseX_stab_bundle t ht).2.1

/-- **Lemma 1 (group isomorphism)**: $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}}) \cong A_4$. -/
theorem penroseAutX_iso_A4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Nonempty (stabSetPGL (penroseXSet t ht) ≃* alternatingGroup (Fin 4)) :=
  (penroseX_stab_bundle t ht).2.2

end Lemma1AutX

/-! ### 3. Lemma 2: $\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}}) = G_Y \cong A_4$ -/

section Lemma2AutY

/-- The 12 elements of $G_Y \subseteq \mathrm{PGL}(2, \mathbb{C})$. -/
noncomputable def penroseGYPGL (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 12) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) (penroseGYMatE k)
    (eisensteinToComplex_ne_zero t ht (penroseGYMatE_det_ne_zero k))

/-- Unapplied definitional equality for `penroseGYPGL`. -/
theorem penroseGYPGL_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 12) :
    penroseGYPGL t ht k = RingHom.mapPGL (eisensteinToComplex t ht) (penroseGYMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGYMatE_det_ne_zero k)) := by rfl

/-- **Transposition obstruction for $Y$**: the unique projective map swapping $\infty
\leftrightarrow 0$ and fixing $-1$ is $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which maps
$t^2 \mapsto t \notin Y$. -/
theorem penroseY_transposition_obstruction (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    let γ₀ := RingHom.mapPGL (eisensteinToComplex t ht) penroseSwapYMatE
      (eisensteinToComplex_ne_zero t ht penroseSwapYMatE_det_ne_zero)
    (∃! γ : PGL(2, ℂ),
      γ • penroseYPt t ht 0 = penroseYPt t ht 1 ∧
      γ • penroseYPt t ht 1 = penroseYPt t ht 0 ∧
      γ • penroseYPt t ht 2 = penroseYPt t ht 2) ∧
    (γ₀ • penroseYPt t ht 3 = (t : OnePoint ℂ)) ∧
    ((t : OnePoint ℂ) ∉ penroseYSet t ht) ∧
    (¬ ∃ γ ∈ stabSetPGL (penroseYSet t ht),
      γ • penroseYPt t ht 0 = penroseYPt t ht 1 ∧
      γ • penroseYPt t ht 1 = penroseYPt t ht 0 ∧
      γ • penroseYPt t ht 2 = penroseYPt t ht 2 ∧
      γ • penroseYPt t ht 3 = penroseYPt t ht 3) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (penroseYE j).1 (penroseYE j).2) := by
    simpa only [← penroseYPt_apply] using penroseYPt_injective t ht
  have ht_eq : (t : OnePoint ℂ) =
      ptOfVec (eisensteinToComplex t ht) QuadraticAlgebra.omega 1 := by
    rw [ptOfVec_of_ne_zero _ (by simp), map_one, div_one, eisensteinToComplex_omega]
  have h := fourPoint_transposition_obstruction t ht penroseYE penroseYE_ne_zero hinj
    penroseSwapYMatE penroseSwapYMatE_det_ne_zero penroseSwapYMatE_act_012
    (QuadraticAlgebra.omega, 1) (Or.inr one_ne_zero) penroseSwapYMatE_act_3_omega penroseYE_ne_omega
  have hS : Set.range (fun j ↦ penroseYPt t ht j) = penroseYSet t ht := by
    ext z; simp [penroseYPt_apply]
  simp only [← penroseYPt_apply, ← ht_eq] at h; rwa [hS] at h

private lemma penroseY_stab_bundle (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseYSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGYPGL t ht) ∧
      Function.Injective (penroseGYPGL t ht) ∧
      Nonempty (stabSetPGL (penroseYSet t ht) ≃* alternatingGroup (Fin 4)) := by
  have hinj : Function.Injective
      (fun j ↦ ptOfVec (eisensteinToComplex t ht) (penroseYE j).1 (penroseYE j).2) := by
    simpa only [← penroseYPt_apply] using penroseYPt_injective t ht
  have hS : Set.range (fun j ↦ ptOfVec (eisensteinToComplex t ht)
      (penroseYE j).1 (penroseYE j).2) = penroseYSet t ht := by ext z; simp [penroseYPt_apply]
  have hno := (penroseY_transposition_obstruction t ht).2.2.2
  simp only [penroseYPt_apply, ← hS] at hno
  have h := fourPoint_stab_eq_range_and_iso t ht penroseYE penroseYE_ne_zero hinj
    penroseGYMatE penroseGYMatE_det_ne_zero penroseGYMatE_act hno
  have hPGL : (fun k ↦ RingHom.mapPGL (eisensteinToComplex t ht) (penroseGYMatE k)
      (eisensteinToComplex_ne_zero t ht (penroseGYMatE_det_ne_zero k))) = penroseGYPGL t ht :=
    funext fun k ↦ (penroseGYPGL_def t ht k).symm
  dsimp only at h; rw [hS, hPGL] at h; exact h

/-- **Lemma 2 (exact equality)**: $\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}}) = G_Y$. -/
theorem penroseAutY_eq_range (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (stabSetPGL (penroseYSet t ht) : Set PGL(2, ℂ)) = Set.range (penroseGYPGL t ht) :=
  (penroseY_stab_bundle t ht).1

/-- The 12 explicit generators `penroseGYPGL t ht` are pairwise distinct in
$\mathrm{PGL}(2, \mathbb{C})$. -/
theorem penroseGYPGL_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseGYPGL t ht) :=
  (penroseY_stab_bundle t ht).2.1

/-- **Lemma 2 (group isomorphism)**: $\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}}) \cong A_4$. -/
theorem penroseAutY_iso_A4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Nonempty (stabSetPGL (penroseYSet t ht) ≃* alternatingGroup (Fin 4)) :=
  (penroseY_stab_bundle t ht).2.2

end Lemma2AutY

/-! ### 4. Corollary 1: $\mathrm{Aut}_{L \cap \mathcal{P}}(L) \cong A_4$ (`main.tex` L744–749) -/

section Corollary1

/-- **Corollary 1** (`main.tex` L744–749): for every line $L_i \in \mathcal{L}$ of the Penrose
configuration, the projective stabilizer of $L_i \cap \mathcal{P}$ is isomorphic to $A_4$. -/
theorem penroseLineStab_iso_A4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    Nonempty (projLineStab (penroseLine t ht i) (penrose40Set t ht) ≃*
      alternatingGroup (Fin 4)) := by
  have hmem_iff (z : OnePoint ℂ) :
      Projectivization.map (penroseLine t ht i).coe.submodule.subtype
          (Submodule.subtype_injective _) ((penroseParamLine t ht i).paramEquiv z) ∈
          penrose40Set t ht ↔
        z ∈ (if i.1 < 8 then penroseXSet t ht else penroseYSet t ht) := by
    rw [← projLineEmbed_eq_map]
    have h := penroseLine_inter_penrose40 t ht i
      (projLineEmbed _ ((penroseParamLine t ht i).paramEquiv z))
    simp only [Set.mem_inter_iff, penroseLine_def, projLineEmbed_mem, true_and] at h
    rw [h]
    exact ⟨fun ⟨w, hw, heq⟩ ↦
        (penroseParamLine t ht i).paramEquiv.injective (projLineEmbed_injective _ heq) ▸ hw,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  let e₁ : projLineStab (penroseLine t ht i) (penrose40Set t ht) ≃*
      stabSetPGL (if i.1 < 8 then penroseXSet t ht else penroseYSet t ht) :=
    { toFun := fun f ↦ ⟨vertexGroupEquivPGL (penroseParamLine t ht i) f.1, by
        rw [mem_stabSetPGL_iff, vertexGroupEquivPGL_apply]; intro z
        have hf := (mem_projLineStab_iff _ _ _).mp f.2
          ((penroseParamLine t ht i).paramEquiv ((homToPGL f.1)⁻¹ • z))
        rw [← homToPGL_apply, smul_inv_smul, hmem_iff, hmem_iff] at hf
        exact hf.symm⟩
      invFun := fun γ ↦ ⟨(vertexGroupEquivPGL (penroseParamLine t ht i)).symm γ.1, by
        rw [mem_projLineStab_iff]; intro P
        obtain ⟨z, rfl⟩ := (penroseParamLine t ht i).paramEquiv.surjective P
        rw [← homToPGL_apply, homToPGL_vertexGroupEquivPGL_symm, hmem_iff, hmem_iff]
        exact mem_stabSetPGL_iff.mp (inv_mem γ.2) z⟩
      left_inv := fun f ↦ Subtype.ext
        ((vertexGroupEquivPGL (penroseParamLine t ht i)).symm_apply_apply f.1)
      right_inv := fun γ ↦ Subtype.ext
        ((vertexGroupEquivPGL (penroseParamLine t ht i)).apply_symm_apply γ.1)
      map_mul' := fun f g ↦ Subtype.ext
        (map_mul (vertexGroupEquivPGL (penroseParamLine t ht i)) f.1 g.1) }
  let castStab {S T : Set (OnePoint ℂ)} (hST : S = T) :
      stabSetPGL S ≃* stabSetPGL T :=
    { toFun := fun γ ↦ ⟨γ.1, hST ▸ γ.2⟩
      invFun := fun γ ↦ ⟨γ.1, hST.symm ▸ γ.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  by_cases hi : i.1 < 8
  · obtain ⟨e₂⟩ := penroseAutX_iso_A4 t ht
    exact ⟨(e₁.trans (castStab (by simp only [hi, ↓reduceIte]))).trans e₂⟩
  · obtain ⟨e₂⟩ := penroseAutY_iso_A4 t ht
    exact ⟨(e₁.trans (castStab (by simp only [hi, ↓reduceIte]))).trans e₂⟩

end Corollary1

/-! ### 5. Simple Morphisms (`main.tex` L756–758) -/

section SimpleMorphism

/-- A morphism `f : L₁ ⟶ L₃` in a line configuration `ℒ` is **simple** (`main.tex` L756–758)
if it equals $\pi(L_1, L_2, L_3)$ for pairwise distinct lines $L_1, L_2, L_3 \in \mathcal{L}$. -/
def IsSimpleMorphism {K : Type*} [Field K] (ℒ : Set (ProjLine K)) {L₁ L₃ : ProjLine K}
    (f : L₁ ⟶ L₃) : Prop :=
  L₁ ∈ ℒ ∧ L₃ ∈ ℒ ∧ ∃ L₂ ∈ ℒ, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
    ∃ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃), f = lineProjHom h₁₂ h₂₃

/-- Unapplied definitional equality for `IsSimpleMorphism`. -/
theorem isSimpleMorphism_def {K : Type*} [Field K] (ℒ : Set (ProjLine K)) {L₁ L₃ : ProjLine K}
    (f : L₁ ⟶ L₃) :
    IsSimpleMorphism ℒ f = (L₁ ∈ ℒ ∧ L₃ ∈ ℒ ∧ ∃ L₂ ∈ ℒ, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
      ∃ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃), f = lineProjHom h₁₂ h₂₃) := by rfl

/-- Characterization of `IsSimpleMorphism ℒ f`. -/
theorem isSimpleMorphism_iff {K : Type*} [Field K] (ℒ : Set (ProjLine K)) {L₁ L₃ : ProjLine K}
    (f : L₁ ⟶ L₃) :
    IsSimpleMorphism ℒ f ↔ L₁ ∈ ℒ ∧ L₃ ∈ ℒ ∧ ∃ L₂ ∈ ℒ, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
      ∃ (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃), f = lineProjHom h₁₂ h₂₃ := Iff.rfl

/-- Constructor for `IsSimpleMorphism` from skew lines `L₁, L₂, L₃ ∈ ℒ` with `L₁ ≠ L₃`. -/
theorem isSimpleMorphism_lineProjHom {K : Type*} [Field K] {ℒ : Set (ProjLine K)}
    {L₁ L₂ L₃ : ProjLine K} (hL₁ : L₁ ∈ ℒ) (hL₂ : L₂ ∈ ℒ) (hL₃ : L₃ ∈ ℒ)
    (h₁₂ : AreSkew L₁ L₂) (h₂₃ : AreSkew L₂ L₃) (hne : L₁ ≠ L₃) :
    IsSimpleMorphism ℒ (lineProjHom h₁₂ h₂₃) :=
  ⟨hL₁, hL₃, L₂, hL₂, h₁₂.ne, h₂₃.ne, hne, h₁₂, h₂₃, rfl⟩

/-- Every simple morphism in `ℒ` belongs to `lineConfigDistinctSubgroupoid ℒ`. -/
theorem IsSimpleMorphism.mem_distinctSubgroupoid {K : Type*} [Field K] {ℒ : Set (ProjLine K)}
    {L₁ L₃ : ProjLine K} {f : L₁ ⟶ L₃} (hf : IsSimpleMorphism ℒ f) :
    f ∈ (lineConfigDistinctSubgroupoid ℒ).arrows L₁ L₃ := by
  rcases hf with ⟨hL₁, hL₃, L₂, hL₂, _, _, h₁₃, h₁₂, h₂₃, rfl⟩
  exact lineProjHom_mem_lineConfigDistinctSubgroupoid hL₁ hL₂ hL₃ h₁₂ h₂₃ h₁₃

/-- Every simple morphism in `ℒ` belongs to `lineConfigSubgroupoid ℒ`. -/
theorem IsSimpleMorphism.mem_subgroupoid {K : Type*} [Field K] {ℒ : Set (ProjLine K)}
    {L₁ L₃ : ProjLine K} {f : L₁ ⟶ L₃} (hf : IsSimpleMorphism ℒ f) :
    f ∈ (lineConfigSubgroupoid ℒ).arrows L₁ L₃ :=
  (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le ℒ) hf.mem_distinctSubgroupoid

/-- The inverse of a simple morphism is simple. -/
theorem IsSimpleMorphism.symm {K : Type*} [Field K] {ℒ : Set (ProjLine K)}
    {L₁ L₃ : ProjLine K} {f : L₁ ⟶ L₃} (hf : IsSimpleMorphism ℒ f) :
    IsSimpleMorphism ℒ (inv f) := by
  rcases hf with ⟨hL₁, hL₃, L₂, hL₂, h₁₂ne, h₂₃ne, h₁₃ne, h₁₂, h₂₃, rfl⟩
  exact ⟨hL₃, hL₁, L₂, hL₂, h₂₃ne.symm, h₁₂ne.symm, h₁₃ne.symm, h₂₃.symm, h₁₂.symm,
    lineProjHom_symm h₁₂ h₂₃⟩

end SimpleMorphism

/-! ### 6. Theorem `HPA4`: Half-Penrose Groupoid $\mathrm{Aut}_{(\mathcal{E}, \Pi^*)} \cong A_4$ -/

section TheoremHPA4

private lemma halfPenrose_sig_invariant_lt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a < c) :
    ∀ z ∈ (if (halfPenroseIdx a).1 < 8 then penroseXSet t ht else penroseYSet t ht),
      (penroseParamLine t ht (halfPenroseIdx a)).signaturePGL
          (penroseParamLine t ht (halfPenroseIdx b))
          (penroseParamLine t ht (halfPenroseIdx c))
          (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab))
          (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc)) • z ∈
        (if (halfPenroseIdx c).1 < 8 then penroseXSet t ht else penroseYSet t ht) := by
  intro z hz
  rw [halfPts_mem_iff] at hz ⊢
  obtain ⟨j, rfl⟩ := hz
  have hdetE : (penroseSigMatE (halfPenroseIdx a) (halfPenroseIdx b)
      (halfPenroseIdx c)).det ≠ 0 := fun h0 ↦ by
    have hc := congrArg (eisensteinToComplex t ht) h0
    rw [RingHom.map_det, map_zero] at hc
    change ((penroseSigMatE _ _ _).map (eisensteinToComplex t ht)).det = 0 at hc
    rw [← penroseParamLine_signatureMatrix] at hc
    exact ((signatureMatrix_det_ne_zero_iff _ _ _).mpr
      ⟨penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab),
        penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc)⟩) hc
  have hsig : (penroseParamLine t ht (halfPenroseIdx a)).signaturePGL
        (penroseParamLine t ht (halfPenroseIdx b))
        (penroseParamLine t ht (halfPenroseIdx c))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc)) =
      RingHom.mapPGL (eisensteinToComplex t ht)
        (penroseSigMatE (halfPenroseIdx a) (halfPenroseIdx b) (halfPenroseIdx c))
        (eisensteinToComplex_ne_zero t ht hdetE) := by
    rw [ParamLine.signaturePGL_def, RingHom.mapPGL_def, pglOfMat_def]
    congr 1; exact Units.ext (penroseParamLine_signatureMatrix t ht _ _ _)
  obtain ⟨k, hk⟩ := halfPenrose_sig_invariant_lt_E hab hbc hac j
  rw [hsig]
  exact ⟨k, (pgl_action_on_ptOfVec ht _ hdetE (halfPtsE_ne_zero a j)
    (halfPtsE_ne_zero c k) hk).symm⟩

private lemma set_image_smul_eq {S₁ S₂ : Set (OnePoint ℂ)} (hfin : S₂.Finite)
    (hcard : S₁.ncard = S₂.ncard) (γ : PGL(2, ℂ))
    (hfwd : ∀ w ∈ S₁, γ • w ∈ S₂) (z : OnePoint ℂ) : γ • z ∈ S₂ ↔ z ∈ S₁ := by
  have himg : (fun w ↦ γ • w) '' S₁ = S₂ := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨w, hw, rfl⟩; exact hfwd w hw)
    (by rw [Set.ncard_image_of_injective _ (MulAction.injective γ), hcard]) hfin
  refine ⟨fun hmem ↦ ?_, hfwd z⟩
  obtain ⟨w, hw, hwz⟩ := himg ▸ hmem
  rwa [← MulAction.injective γ hwz]

private lemma halfPenrose_sig_preserves_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (z : OnePoint ℂ) :
    (penroseParamLine t ht (halfPenroseIdx a)).signaturePGL
        (penroseParamLine t ht (halfPenroseIdx b))
        (penroseParamLine t ht (halfPenroseIdx c))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc)) • z ∈
      (if (halfPenroseIdx c).1 < 8 then penroseXSet t ht else penroseYSet t ht) ↔
      z ∈ (if (halfPenroseIdx a).1 < 8 then penroseXSet t ht else penroseYSet t ht) := by
  set γ := (penroseParamLine t ht (halfPenroseIdx a)).signaturePGL
    (penroseParamLine t ht (halfPenroseIdx b)) (penroseParamLine t ht (halfPenroseIdx c))
    (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab))
    (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc))
  set Sa := if (halfPenroseIdx a).1 < 8 then penroseXSet t ht else penroseYSet t ht
  set Sc := if (halfPenroseIdx c).1 < 8 then penroseXSet t ht else penroseYSet t ht
  have hfin : ∀ i : Fin 5,
      (if (halfPenroseIdx i).1 < 8 then penroseXSet t ht else penroseYSet t ht).Finite := by
    intro i; by_cases hi : (halfPenroseIdx i).1 < 8 <;> simp only [hi, ↓reduceIte] <;>
      [exact penroseXSet_finite t ht; exact penroseYSet_finite t ht]
  have hcard : Sa.ncard = Sc.ncard := by
    have h4 : ∀ i : Fin 5,
        (if (halfPenroseIdx i).1 < 8 then penroseXSet t ht else penroseYSet t ht).ncard = 4 := by
      intro i; by_cases hi : (halfPenroseIdx i).1 < 8 <;> simp only [hi, ↓reduceIte] <;>
        [exact penroseX_card_four t ht; exact penroseY_card_four t ht]
    exact (h4 a).trans (h4 c).symm
  rcases lt_trichotomy a c with hac | rfl | hca
  · exact set_image_smul_eq (hfin c) hcard γ (halfPenrose_sig_invariant_lt t ht hab hbc hac) z
  · have hγ1 : γ = 1 := by
      dsimp only [γ]; rw [← homToPGL_lineProjHom, lineProjHom_self, homToPGL_id]
    simp [hγ1, Sa, Sc]
  · have hγinv : γ⁻¹ = (penroseParamLine t ht (halfPenroseIdx c)).signaturePGL
        (penroseParamLine t ht (halfPenroseIdx b)) (penroseParamLine t ht (halfPenroseIdx a))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hbc.symm))
        (penroseLines_pairwise_skew t ht _ _ (halfPenroseIdx_injective.ne hab.symm)) := by
      dsimp only [γ]
      rw [← homToPGL_lineProjHom, ← homToPGL_lineProjHom, ← homToPGL_inv, lineProjHom_symm]
    have hinv := set_image_smul_eq (hfin a) hcard.symm γ⁻¹
      (fun w hw ↦ hγinv ▸ halfPenrose_sig_invariant_lt t ht hbc.symm hab.symm hca w hw) (γ • z)
    simpa using hinv.symm

/-- Every simple projection in `halfPenroseLineSet t ht` maps $\mathcal{P}^* \cap L_1$
bijectively onto $\mathcal{P}^* \cap L_3$. -/
theorem halfPenrose_simple_preserves_20Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃} (hf : IsSimpleMorphism (halfPenroseLineSet t ht) f)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        halfPenrose20Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        halfPenrose20Set t ht := by
  rcases hf with ⟨hL₁, hL₃, L₂, hL₂, _, _, _, h₁₂, h₂₃, rfl⟩
  obtain ⟨a, rfl⟩ := mem_halfPenroseLineSet_exists hL₁
  obtain ⟨b, rfl⟩ := mem_halfPenroseLineSet_exists hL₂
  obtain ⟨c, rfl⟩ := mem_halfPenroseLineSet_exists hL₃
  have hab : a ≠ b := fun h ↦ h₁₂.ne (congrArg (penroseLine t ht ∘ halfPenroseIdx) h)
  have hbc : b ≠ c := fun h ↦ h₂₃.ne (congrArg (penroseLine t ht ∘ halfPenroseIdx) h)
  obtain ⟨z, rfl⟩ := (penroseParamLine t ht (halfPenroseIdx a)).paramEquiv.surjective P
  rw [← projLineEmbed_eq_map, ← projLineEmbed_eq_map, lineProjHom_paramEquiv,
    halfPenroseLine_inter_iff, halfPenroseLine_inter_iff]
  exact (halfPenrose_sig_preserves_iff t ht a b c hab hbc z).symm

private def halfPenrosePreservingSubgroupoid (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Subgroupoid (ProjLine ℂ) where
  arrows L₁ L₃ := {f : L₁ ⟶ L₃ | ∀ P : ℙ ℂ L₁.coe.submodule,
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        halfPenrose20Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        halfPenrose20Set t ht}
  inv {L₁ L₃} f hf P := by
    have h := hf ((inv f).toEquiv P); simpa [ProjLineHom.inv_toEquiv] using h.symm
  mul hf _ hg P := (hf P).trans (hg _)

/-- Every morphism in `lineConfigSubgroupoid (halfPenroseLineSet t ht)` preserves
`halfPenrose20Set t ht`. -/
theorem halfPenroseGroupoid_preserves_20Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃}
    (hf : f ∈ (lineConfigSubgroupoid (halfPenroseLineSet t ht)).arrows L₁ L₃)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        halfPenrose20Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        halfPenrose20Set t ht := by
  have hle : lineConfigSubgroupoid (halfPenroseLineSet t ht) ≤
      halfPenrosePreservingSubgroupoid t ht := by
    refine lineConfigSubgroupoid_le (fun L _ P ↦ by simp) ?_
    intro L₁ L₂ L₃ hL₁ hL₂ hL₃ h₁₂ h₂₃ P
    by_cases h13 : L₁ = L₃
    · subst h13; rw [lineProjHom_self h₁₂]; simp
    · exact halfPenrose_simple_preserves_20Set t ht
        (isSimpleMorphism_lineProjHom hL₁ hL₂ hL₃ h₁₂ h₂₃ h13) P
  exact (Subgroupoid.le_iff _ _).mp hle hf P

/-- Every morphism in `lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)` preserves
`halfPenrose20Set t ht`. -/
theorem halfPenroseDistinctGroupoid_preserves_20Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {L₁ L₃ : ProjLine ℂ} {f : L₁ ⟶ L₃}
    (hf : f ∈ (lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).arrows L₁ L₃)
    (P : ℙ ℂ L₁.coe.submodule) :
    Projectivization.map L₁.coe.submodule.subtype (Submodule.subtype_injective _) P ∈
        halfPenrose20Set t ht ↔
      Projectivization.map L₃.coe.submodule.subtype (Submodule.subtype_injective _) (f.toEquiv P) ∈
        halfPenrose20Set t ht :=
  halfPenroseGroupoid_preserves_20Set t ht
    ((Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le _) hf) P

/-- The distinct-triple half-Penrose groupoid $(\mathcal{E}, \Pi^*)$ is connected. -/
theorem halfPenroseDistinctGroupoid_connected (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    IsConnectedGroupoid ↑(lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).objs := by
  rw [isConnectedGroupoid_iff]
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigDistinctSubgroupoid_objs_iff] at hL₁ hL₂
  obtain ⟨a, rfl⟩ := mem_halfPenroseLineSet_exists hL₁
  obtain ⟨b, rfl⟩ := mem_halfPenroseLineSet_exists hL₂
  by_cases hab : a = b
  · subst hab; exact ⟨𝟙 _⟩
  · let m : Fin 5 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
    have hma : a ≠ m := by fin_cases a <;> fin_cases b <;> decide
    have hmb : m ≠ b := by fin_cases a <;> fin_cases b <;> decide
    have h12 := penroseLines_pairwise_skew t ht (halfPenroseIdx a) (halfPenroseIdx m)
      (halfPenroseIdx_injective.ne hma)
    have h23 := penroseLines_pairwise_skew t ht (halfPenroseIdx m) (halfPenroseIdx b)
      (halfPenroseIdx_injective.ne hmb)
    exact ⟨⟨lineProjHom h12 h23,
      lineProjHom_mem_lineConfigDistinctSubgroupoid (penroseLine_halfIdx_mem t ht a)
        (penroseLine_halfIdx_mem t ht m) (penroseLine_halfIdx_mem t ht b) h12 h23
        ((penroseLines_injective t ht).ne (halfPenroseIdx_injective.ne hab))⟩⟩

/-- The full half-Penrose groupoid $(\mathcal{E}, \Pi)$ is connected. -/
theorem halfPenroseGroupoid_connected (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    IsConnectedGroupoid ↑(lineConfigSubgroupoid (halfPenroseLineSet t ht)).objs := by
  rw [isConnectedGroupoid_iff]
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigSubgroupoid_objs_iff] at hL₁ hL₂
  obtain ⟨⟨f, hf⟩⟩ := isConnectedGroupoid_iff.mp (halfPenroseDistinctGroupoid_connected t ht)
    ⟨L₁, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₁⟩
    ⟨L₂, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₂⟩
  exact ⟨⟨f, (Subgroupoid.le_iff _ _).mp
    (lineConfigDistinctSubgroupoid_le (halfPenroseLineSet t ht)) hf⟩⟩

/-- The explicit loop $\pi(L_4, L_6, L_0) \circ \pi(L_0, L_2, L_4)$ (`main.tex` L817–820) has
signature proportional (by $-9$) to $\begin{pmatrix} t & 1 \\ 0 & t^2 \end{pmatrix}$ of order $3$
in $\mathrm{PGL}(2, \mathbb{C})$. -/
theorem halfPenrose_gen3_signature (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseParamLine t ht 4).signaturePGL (penroseParamLine t ht 6) (penroseParamLine t ht 0)
        (penroseLines_pairwise_skew t ht 4 6 (by decide))
        (penroseLines_pairwise_skew t ht 6 0 (by decide)) *
      (penroseParamLine t ht 0).signaturePGL (penroseParamLine t ht 2) (penroseParamLine t ht 4)
        (penroseLines_pairwise_skew t ht 0 2 (by decide))
        (penroseLines_pairwise_skew t ht 2 4 (by decide)) =
      RingHom.mapPGL (eisensteinToComplex t ht) halfGen3MatE
        (eisensteinToComplex_ne_zero t ht halfGen3MatE_det_ne_zero) := by
  rw [ParamLine.signaturePGL_def, ParamLine.signaturePGL_def, RingHom.mapPGL_def,
    ← pglOfMat_def, ← pglOfMat_def, pglOfMat_mul, pglOfMat_eq_iff]
  refine ⟨-(1 / 9 : ℂ), by norm_num, ?_⟩
  have hmul : (penroseParamLine t ht 4).signatureMatrix
        (penroseParamLine t ht 6) (penroseParamLine t ht 0) *
      (penroseParamLine t ht 0).signatureMatrix
        (penroseParamLine t ht 2) (penroseParamLine t ht 4) =
      (-9 : ℂ) • halfGen3MatE.map (eisensteinToComplex t ht) := by
    rw [penroseParamLine_signatureMatrix, penroseParamLine_signatureMatrix, ← Matrix.map_mul,
      halfPenrose_gen3_mat_eq]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_neg,
      map_ofNat]
  rw [hmul, smul_smul]; norm_num

/-- The explicit loop $\pi(L_4, L_6, L_0) \circ \pi(L_0, L_2, L_4) \circ \pi(L_4, L_8, L_0)
\circ \pi(L_0, L_2, L_4)$ (`main.tex` L820–822) has signature proportional (by $81$) to
$\begin{pmatrix} -1 & t \\ t & 1 \end{pmatrix}$ of order $2$ in $\mathrm{PGL}(2, \mathbb{C})$. -/
theorem halfPenrose_gen2_signature (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseParamLine t ht 4).signaturePGL (penroseParamLine t ht 6) (penroseParamLine t ht 0)
        (penroseLines_pairwise_skew t ht 4 6 (by decide))
        (penroseLines_pairwise_skew t ht 6 0 (by decide)) *
      (penroseParamLine t ht 0).signaturePGL (penroseParamLine t ht 2) (penroseParamLine t ht 4)
        (penroseLines_pairwise_skew t ht 0 2 (by decide))
        (penroseLines_pairwise_skew t ht 2 4 (by decide)) *
      (penroseParamLine t ht 4).signaturePGL (penroseParamLine t ht 8) (penroseParamLine t ht 0)
        (penroseLines_pairwise_skew t ht 4 8 (by decide))
        (penroseLines_pairwise_skew t ht 8 0 (by decide)) *
      (penroseParamLine t ht 0).signaturePGL (penroseParamLine t ht 2) (penroseParamLine t ht 4)
        (penroseLines_pairwise_skew t ht 0 2 (by decide))
        (penroseLines_pairwise_skew t ht 2 4 (by decide)) =
      RingHom.mapPGL (eisensteinToComplex t ht) halfGen2MatE
        (eisensteinToComplex_ne_zero t ht halfGen2MatE_det_ne_zero) := by
  simp only [ParamLine.signaturePGL_def, RingHom.mapPGL_def]
  rw [← pglOfMat_def, ← pglOfMat_def, ← pglOfMat_def, pglOfMat_mul, pglOfMat_mul, pglOfMat_mul,
    pglOfMat_eq_iff]
  refine ⟨(1 / 81 : ℂ), by norm_num, ?_⟩
  have hmul : (penroseParamLine t ht 4).signatureMatrix
        (penroseParamLine t ht 6) (penroseParamLine t ht 0) *
      (penroseParamLine t ht 0).signatureMatrix
        (penroseParamLine t ht 2) (penroseParamLine t ht 4) *
      (penroseParamLine t ht 4).signatureMatrix
        (penroseParamLine t ht 8) (penroseParamLine t ht 0) *
      (penroseParamLine t ht 0).signatureMatrix
        (penroseParamLine t ht 2) (penroseParamLine t ht 4) =
      (81 : ℂ) • halfGen2MatE.map (eisensteinToComplex t ht) := by
    simp only [penroseParamLine_signatureMatrix, ← Matrix.map_mul, halfPenrose_gen2_mat_eq]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  rw [hmul, smul_smul]; norm_num

private theorem halfPenrose_vertexGroup_iso_A4_of_le (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {S : Subgroupoid (ProjLine ℂ)} (hS : S ≤ lineConfigSubgroupoid (halfPenroseLineSet t ht))
    (h₀ : penroseLine t ht 0 ∈ S.objs)
    (hgen3 : lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 6 (by decide))
          (penroseLines_pairwise_skew t ht 6 0 (by decide)) ∈
        S.arrows (penroseLine t ht 0) (penroseLine t ht 0))
    (hgen2 : lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 8 (by decide))
          (penroseLines_pairwise_skew t ht 8 0 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 0 2 (by decide))
          (penroseLines_pairwise_skew t ht 2 4 (by decide)) ≫
        lineProjHom (penroseLines_pairwise_skew t ht 4 6 (by decide))
          (penroseLines_pairwise_skew t ht 6 0 (by decide)) ∈
        S.arrows (penroseLine t ht 0) (penroseLine t ht 0)) :
    Nonempty (((⟨penroseLine t ht 0, h₀⟩ : S.objs) ⟶ ⟨penroseLine t ht 0, h₀⟩) ≃*
      alternatingGroup (Fin 4)) := by
  let v₀ : S.objs := ⟨penroseLine t ht 0, h₀⟩
  let toStab : (v₀ ⟶ v₀) →* stabSetPGL (penroseXSet t ht) :=
    { toFun := fun f ↦ ⟨vertexGroupToPGL (penroseParamLine t ht 0) f.1, by
        rw [mem_stabSetPGL_iff]; intro z
        have hpres := halfPenroseGroupoid_preserves_20Set t ht
          ((Subgroupoid.le_iff _ _).mp hS f.2)
          ((penroseParamLine t ht 0).paramEquiv ((homToPGL f.1)⁻¹ • z))
        dsimp only [v₀] at hpres
        have hli (w : OnePoint ℂ) := halfPenroseLine_inter_iff t ht 0 w
        rw [halfPenroseIdx_zero] at hli
        rw [← projLineEmbed_eq_map, ← projLineEmbed_eq_map, ← homToPGL_apply f.1,
          smul_inv_smul, hli, hli] at hpres
        have hlt : (0 : Fin 10).1 < 8 := by decide
        simp only [hlt, ↓reduceIte] at hpres
        simpa only [vertexGroupToPGL_apply] using hpres⟩
      map_one' := Subtype.ext (vertexGroupToPGL (penroseParamLine t ht 0)).map_one
      map_mul' := fun f g ↦
        Subtype.ext ((vertexGroupToPGL (penroseParamLine t ht 0)).map_mul f.1 g.1) }
  obtain ⟨eA4⟩ := penroseAutX_iso_A4 t ht
  let φ : (v₀ ⟶ v₀) →* alternatingGroup (Fin 4) := eA4.toMonoidHom.comp toStab
  have hφ_inj : Function.Injective φ := eA4.injective.comp fun _ _ h ↦
    Subtype.ext (vertexGroupToPGL_injective (penroseParamLine t ht 0) (congrArg Subtype.val h))
  let g₃ : v₀ ⟶ v₀ := ⟨_, hgen3⟩
  let g₂ : v₀ ⟶ v₀ := ⟨_, hgen2⟩
  have h3_val : (toStab g₃ : PGL(2, ℂ)) =
      (RingHom.mapPGL (eisensteinToComplex t ht) halfGen3MatE
        (eisensteinToComplex_ne_zero t ht halfGen3MatE_det_ne_zero))⁻¹ := by
    change vertexGroupToPGL (penroseParamLine t ht 0) (lineProjHom _ _ ≫ lineProjHom _ _) = _
    rw [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom, homToPGL_lineProjHom,
      halfPenrose_gen3_signature]
  have h2_val : (toStab g₂ : PGL(2, ℂ)) =
      (RingHom.mapPGL (eisensteinToComplex t ht) halfGen2MatE
        (eisensteinToComplex_ne_zero t ht halfGen2MatE_det_ne_zero))⁻¹ := by
    change vertexGroupToPGL (penroseParamLine t ht 0)
      (lineProjHom _ _ ≫ lineProjHom _ _ ≫ lineProjHom _ _ ≫ lineProjHom _ _) = _
    simp only [vertexGroupToPGL_apply, homToPGL_comp, homToPGL_lineProjHom]
    rw [halfPenrose_gen2_signature]
  have h_ne_one {g : v₀ ⟶ v₀} {M : Matrix (Fin 2) (Fin 2) EisensteinInt}
      (hM : M.det ≠ 0) (hv : (toStab g : PGL(2, ℂ)) =
        (RingHom.mapPGL (eisensteinToComplex t ht) M (eisensteinToComplex_ne_zero t ht hM))⁻¹)
      (h01 : M 0 1 ≠ 0) : φ g ≠ 1 := fun h ↦ by
    have h1 : (toStab g : PGL(2, ℂ)) = 1 := congrArg
      (fun x : stabSetPGL (penroseXSet t ht) ↦ (x : PGL(2, ℂ)))
      (eA4.injective (h.trans (map_one eA4).symm))
    rw [hv, inv_eq_one, RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht)] at h1
    exact h01 h1.1
  have hg₃1 : φ g₃ ≠ 1 :=
    h_ne_one halfGen3MatE_det_ne_zero h3_val (by rw [halfGen3MatE_def]; simp)
  have hg₃3 : φ g₃ ^ 3 = 1 := by
    rw [← map_pow, ← map_one φ]; congr 1
    refine Subtype.ext (vertexGroupToPGL_injective (penroseParamLine t ht 0) ?_)
    change (toStab (g₃ ^ 3)).1 = (toStab 1).1
    rw [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one, h3_val, inv_pow, inv_eq_one,
      RingHom.mapPGL_pow, RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht),
      halfGen3MatE_pow_three]
    exact ⟨rfl, rfl, rfl⟩
  have hg₂1 : φ g₂ ≠ 1 := h_ne_one halfGen2MatE_det_ne_zero h2_val fun h ↦ by
    have hb : (halfGen2MatE 0 1).im = (0 : EisensteinInt).im := congrArg QuadraticAlgebra.im h
    rw [halfGen2MatE_def] at hb; simp at hb
  have hg₂2 : φ g₂ ^ 2 = 1 := by
    rw [← map_pow, ← map_one φ]; congr 1
    refine Subtype.ext (vertexGroupToPGL_injective (penroseParamLine t ht 0) ?_)
    change (toStab (g₂ ^ 2)).1 = (toStab 1).1
    rw [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one, h2_val, inv_pow, inv_eq_one,
      RingHom.mapPGL_pow, RingHom.mapPGL_eq_one_iff _ (eisensteinToComplex_injective t ht),
      halfGen2MatE_sq]
    exact ⟨by simp, by simp, by simp⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, MonoidHom.range_eq_top.mp
    (subgroup_alternatingGroup_fin_four_eq_top_of_orders
      ⟨g₂, rfl⟩ hg₂1 hg₂2 ⟨g₃, rfl⟩ hg₃1 hg₃3)⟩⟩

private lemma halfPenrose_distinct_arrow (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (a b c : Fin 10)
    (ha : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 := by decide)
    (hb : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by decide)
    (hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 := by decide)
    (hab : a ≠ b := by decide) (hbc : b ≠ c := by decide) (hac : a ≠ c := by decide) :
    lineProjHom (penroseLines_pairwise_skew t ht a b hab)
        (penroseLines_pairwise_skew t ht b c hbc) ∈
      (lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).arrows
        (penroseLine t ht a) (penroseLine t ht c) :=
  let mem_half {x : Fin 10} (hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8) :
      penroseLine t ht x ∈ halfPenroseLineSet t ht := by
    rw [mem_halfPenroseLineSet_iff]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  lineProjHom_mem_lineConfigDistinctSubgroupoid (mem_half ha) (mem_half hb) (mem_half hc)
    (penroseLines_pairwise_skew t ht a b hab) (penroseLines_pairwise_skew t ht b c hbc)
    ((penroseLines_injective t ht).ne hac)

/-- **Theorem `HPA4` (distinct-triple groupoid $(\mathcal{E}, \Pi^*)$)**: the group of the
restricted half-Penrose configuration groupoid is isomorphic to $A_4$. -/
theorem hpa4_distinct (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    HasGroupOfGroupoid ↑(lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).objs
      (alternatingGroup (Fin 4)) := by
  have h₀ : penroseLine t ht 0 ∈
      (lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr (by simp [mem_halfPenroseLineSet_iff])
  let S := lineConfigDistinctSubgroupoid (halfPenroseLineSet t ht)
  let h024 := halfPenrose_distinct_arrow t ht 0 2 4
  let h460 := halfPenrose_distinct_arrow t ht 4 6 0
  let h480 := halfPenrose_distinct_arrow t ht 4 8 0
  obtain ⟨e⟩ := halfPenrose_vertexGroup_iso_A4_of_le t ht
    (lineConfigDistinctSubgroupoid_le (halfPenroseLineSet t ht)) h₀
    (S.mul h024 h460) (S.mul h024 (S.mul h480 (S.mul h024 h460)))
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (halfPenroseDistinctGroupoid_connected t ht)
    ⟨penroseLine t ht 0, h₀⟩ e

/-- **Theorem `HPA4`**: the group of the half-Penrose configuration groupoid $(\mathcal{E}, \Pi)$
is isomorphic to $A_4$. -/
theorem hpa4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    HasGroupOfGroupoid ↑(lineConfigSubgroupoid (halfPenroseLineSet t ht)).objs
      (alternatingGroup (Fin 4)) := by
  have h₀ : penroseLine t ht 0 ∈ (lineConfigSubgroupoid (halfPenroseLineSet t ht)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr (by simp [mem_halfPenroseLineSet_iff])
  let S := lineConfigSubgroupoid (halfPenroseLineSet t ht)
  let h024 := (Subgroupoid.le_iff _ _).mp
    (lineConfigDistinctSubgroupoid_le (halfPenroseLineSet t ht))
    (halfPenrose_distinct_arrow t ht 0 2 4)
  let h460 := (Subgroupoid.le_iff _ _).mp
    (lineConfigDistinctSubgroupoid_le (halfPenroseLineSet t ht))
    (halfPenrose_distinct_arrow t ht 4 6 0)
  let h480 := (Subgroupoid.le_iff _ _).mp
    (lineConfigDistinctSubgroupoid_le (halfPenroseLineSet t ht))
    (halfPenrose_distinct_arrow t ht 4 8 0)
  obtain ⟨e⟩ := halfPenrose_vertexGroup_iso_A4_of_le t ht le_rfl h₀
    (S.mul h024 h460) (S.mul h024 (S.mul h480 (S.mul h024 h460)))
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (halfPenroseGroupoid_connected t ht)
    ⟨penroseLine t ht 0, h₀⟩ e

end TheoremHPA4

end Papers.arxiv_2511_05454
