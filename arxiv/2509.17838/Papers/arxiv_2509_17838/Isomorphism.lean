module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2509_17838.CoxeterErratum
public import Papers.arxiv_2509_17838.MatrixGroup

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Isomorphism $\mathcal{M}(n) \cong S_{n+1}$ and Orders of Full Products

Formalization of Sections 5--6 (`TheoremIsomorphism` and `SectionProofPropositionPodDI`) and
the order claims (`eqProdAllDI`) of `PropositionPodDI` in Bhat, Cobeli, Iwai, Ye, and
Zaharescu, *Twisted aughts of alternating involutions* (`arXiv:2509.17838v1`), under standard
Lean axioms.

## Main results

* `starPresentationToGroupM`, `permToGroupM`: the homomorphism $\Phi : S_{n+1} \to \mathcal{M}(n)$
  sending `(0, j + 1)` to $K_j$, constructed via the repaired star-transposition presentation
  `starPresentationRelators n`.
* `genGroupK_eq_groupM`: equality $\mathscr{G}_n(K) = \mathcal{M}(n)$.
* `perm_mulEquiv_groupM`, `groupM_mulEquiv_perm`, `genGroupK_mulEquiv_perm`: the canonical
  isomorphisms $\mathcal{M}(n) \cong S_{n+1}$ and $\mathscr{G}_n(K) \cong S_{n+1}$
  (`TheoremIsomorphism`), together with explicit evaluations on `matMZeroUnit` and `matMUnit`.
* `prodAllDownUnit`, `prodAllUpUnit`: the full descending and ascending products
  $K_n \cdots K_1$ and $K_1 \cdots K_n$ in $\mathcal{M}(n)$, mapped under
  `groupM_mulEquiv_perm` to `finRotate (n + 1)` and `(finRotate (n + 1))⁻¹`.
* `prodAllDown_pow_succ`, `prodAllUp_pow_succ`, `prodAllDown_order_minimal`,
  `prodAllUp_order_minimal`, `eqProdAllDI`: proof that $K_n \cdots K_1$ and $K_1 \cdots K_n$
  have exact multiplicative order $n + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Matrix
open scoped Nat

/-! ### Repaired Homomorphism $S_{n+1} \to \mathcal{M}(n)$ -/

/-- The canonical group homomorphism from `PresentedGroup (starPresentationRelators n)` to
`groupM n`, sending `PresentedGroup.of j` to `involutionKUnit n j`. -/
def starPresentationToGroupM (n : ℕ) :
    PresentedGroup (starPresentationRelators n) →* groupM n :=
  PresentedGroup.toGroup
    (f := fun j : Fin n ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩)
    fun r hr ↦ by
      rw [starPresentationRelators_def] at hr
      rcases hr with ⟨⟨i, j⟩, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
      · simp only [Function.uncurry, CoxeterMatrix.relation, map_pow, map_mul,
          FreeGroup.lift_apply_of, completeCoxeterMatrix_apply]
        split_ifs with hij'
        · subst hij'; rw [pow_one]; exact Subtype.ext (involutionKUnit_sq n i)
        · exact Subtype.ext (involutionKUnit_mul_cube hij')
      · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
        exact Subtype.ext (involutionKUnit_dist4_sq hij.symm hjk hik)

/-- Image of a generator `PresentedGroup.of j` under `starPresentationToGroupM n`. -/
@[simp] theorem starPresentationToGroupM_of (n : ℕ) (j : Fin n) :
    starPresentationToGroupM n (PresentedGroup.of j) =
      ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ :=
  PresentedGroup.toGroup.of _

/-- The canonical group homomorphism `Equiv.Perm (Fin (n + 1)) →* groupM n` sending each star
transposition `(0, j + 1)` to $K_j$. -/
noncomputable def permToGroupM (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* groupM n :=
  (starPresentationToGroupM n).comp (presentedStarPresentationEquiv n).symm.toMonoidHom

/-- Defining composition formula for `permToGroupM`. -/
theorem permToGroupM_def (n : ℕ) :
    permToGroupM n =
      (starPresentationToGroupM n).comp (presentedStarPresentationEquiv n).symm.toMonoidHom :=
  rfl

/-- `permToGroupM n` sends each star transposition `starSwap n j` to `involutionKUnit n j`. -/
@[simp] theorem permToGroupM_starSwap (n : ℕ) (j : Fin n) :
    permToGroupM n (starSwap n j) = ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ := by
  rw [permToGroupM_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    presentedStarPresentationEquiv_symm_starSwap, starPresentationToGroupM_of]

/-- Any homomorphism `Equiv.Perm (Fin (n + 1)) →* groupM n` sending `starSwap n j` to
`involutionKUnit n j` agrees with `permToGroupM n` (`eqIsomorphismCD`). -/
theorem permToGroupM_unique {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) →* groupM n)
    (hf : ∀ j : Fin n,
      f (starSwap n j) = ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩) :
    f = permToGroupM n := by
  have hcomp :
      f.comp (presentedStarPresentationEquiv n).toMonoidHom = starPresentationToGroupM n := by
    refine PresentedGroup.ext fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedStarPresentationEquiv_of,
      starPresentationToGroupM_of, hf]
  refine MonoidHom.ext fun σ ↦ ?_
  have hσ := congrArg (fun g : PresentedGroup (starPresentationRelators n) →* groupM n ↦
    g ((presentedStarPresentationEquiv n).symm σ)) hcomp
  simpa [permToGroupM_def] using hσ

/-! ### Equality $\mathscr{G}_n(K) = \mathcal{M}(n)$ and `TheoremIsomorphism` -/

/-- Matrix braid identity $K_i K_j K_i = M((i, j), h, 0)$ for distinct $i, j$. -/
theorem involutionK_braid_eq_matMZero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    involutionK n i * involutionK n j * involutionK n i = matMZero n (Equiv.swap i j) := by
  rw [involutionK_braid_eq hij]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, stdCol_mul_stdCol_transpose, Matrix.single_apply, matMZero_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj; simp [hij, hij.symm]
    · by_cases hab : a = b
      · subst hab; simp [hij, hij.symm]
      · simp [hbj, Ne.symm hbj, hab]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi; simp [hij, hij.symm, add_comm]
      · by_cases hab : a = b
        · subst hab; simp [hij, hij.symm]
        · simp [hbi, Ne.symm hbi, hab]
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      by_cases hab : a = b
      · subst hab; simp [Ne.symm hai, Ne.symm haj, ← two_mul, pow_mul]
      · simp [Ne.symm hai, Ne.symm haj, hab, Ne.symm hab]

/-- Unit braid identity $K_i K_j K_i = M((i, j), h, 0)$ in $\mathrm{GL}(n, \mathbb{Z})$. -/
theorem involutionKUnit_braid_eq_matMZeroUnit {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    involutionKUnit n i * involutionKUnit n j * involutionKUnit n i =
      matMZeroUnit n (Equiv.swap i j) :=
  Units.ext (involutionK_braid_eq_matMZero hij)

/-- Extension of $\sigma \in S_n$ to $S_{n+1}$ fixing `0` and acting on `Fin.succ`. -/
def liftPerm₀ {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ⁻¹ j).succ)
  left_inv := Fin.cases (by simp) (fun j ↦ by simp)
  right_inv := Fin.cases (by simp) (fun j ↦ by simp)

/-- `liftPerm₀ σ` fixes `0`. -/
@[simp] theorem liftPerm₀_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : liftPerm₀ σ 0 = 0 := rfl

/-- `liftPerm₀ σ` sends `j.succ` to `(σ j).succ`. -/
@[simp] theorem liftPerm₀_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPerm₀ σ j.succ = (σ j).succ := rfl

/-- `liftPerm₀` preserves the identity permutation. -/
@[simp] theorem liftPerm₀_one (n : ℕ) : liftPerm₀ (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.ext (Fin.cases (by simp) (fun j ↦ by simp))

/-- `liftPerm₀` preserves composition. -/
theorem liftPerm₀_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    liftPerm₀ (τ * σ) = liftPerm₀ τ * liftPerm₀ σ :=
  Equiv.ext (Fin.cases (by simp) (fun j ↦ by simp))

/-- `liftPerm₀` preserves inverses. -/
theorem liftPerm₀_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (liftPerm₀ σ)⁻¹ = liftPerm₀ σ⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [← liftPerm₀_mul, inv_mul_cancel, liftPerm₀_one])).symm

/-- `liftPerm₀` sends a transposition `(i, j)` to `(i.succ, j.succ)`. -/
theorem liftPerm₀_swap {n : ℕ} (i j : Fin n) :
    liftPerm₀ (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  refine Equiv.ext (Fin.cases ?_ (fun k ↦ ?_))
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  · by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective n |>.ne hki)
            (Fin.succ_injective n |>.ne hkj)]

/-- On the point stabilizer of `0`, `permToGroupM n` sends `liftPerm₀ σ` to
`matMZeroUnit n σ⁻¹`. -/
theorem permToGroupM_liftPerm₀ (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permToGroupM n (liftPerm₀ σ) = ⟨matMZeroUnit n σ⁻¹, Or.inl ⟨σ⁻¹, rfl⟩⟩ := by
  refine Equiv.Perm.swap_induction_on σ ?_ fun τ i j hij ih ↦ ?_
  · simp only [liftPerm₀_one, map_one, inv_one, matMZeroUnit_one]; rfl
  · rw [liftPerm₀_mul, map_mul, liftPerm₀_swap, ← starSwap_braid hij, map_mul, map_mul]
    simp_rw [permToGroupM_starSwap]
    rw [ih]
    refine Subtype.ext ?_
    change involutionKUnit n i * involutionKUnit n j * involutionKUnit n i *
        matMZeroUnit n τ⁻¹ = matMZeroUnit n (Equiv.swap i j * τ)⁻¹
    rw [involutionKUnit_braid_eq_matMZeroUnit hij, matMZeroUnit_mul, _root_.mul_inv_rev,
      Equiv.swap_inv]

/-- Every matrix `matMZeroUnit n σ` lies in the generated subgroup $\mathscr{G}_n(K)$. -/
theorem matMZeroUnit_mem_genGroupK (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    matMZeroUnit n σ ∈ genGroupK n := by
  refine Equiv.Perm.swap_induction_on σ ?_ fun τ i j hij hτ ↦ ?_
  · rw [matMZeroUnit_one]; exact one_mem (genGroupK n)
  · have hswap : matMZeroUnit n (Equiv.swap i j) ∈ genGroupK n := by
      rw [← involutionKUnit_braid_eq_matMZeroUnit hij]
      exact mul_mem (mul_mem (Subgroup.subset_closure ⟨i, rfl⟩)
        (Subgroup.subset_closure ⟨j, rfl⟩)) (Subgroup.subset_closure ⟨i, rfl⟩)
    rw [← matMZeroUnit_mul]
    exact mul_mem hτ hswap

/-- Inclusion $\mathcal{M}_0(n) \le \mathscr{G}_n(K)$. -/
theorem groupM0_le_genGroupK (n : ℕ) : groupM0 n ≤ genGroupK n := by
  rintro A ⟨σ, rfl⟩
  exact matMZeroUnit_mem_genGroupK n σ

/-- Every matrix `matMUnit n σ h ε` lies in $\mathscr{G}_n(K)$. -/
theorem matMUnit_mem_genGroupK (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matMUnit n σ h ε ∈ genGroupK n := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [matMUnit_zero_eq_matMZeroUnit]
    exact matMZeroUnit_mem_genGroupK n σ
  · have hε1 : ε = 1 := Fin.ext (by have := ε.2; have := Fin.val_ne_of_ne hε; omega)
    subst hε1
    have hfac : involutionKUnit n h * matMZeroUnit n σ = matMUnit n σ h 1 := by
      rw [involutionKUnit_eq_matMUnit, ← matMUnit_zero_eq_matMZeroUnit n σ h,
        matMUnit_one_mul_zero, mul_one]
    rw [← hfac]
    exact mul_mem (Subgroup.subset_closure ⟨h, rfl⟩) (matMZeroUnit_mem_genGroupK n σ)

/-- Equality $\mathscr{G}_n(K) = \mathcal{M}(n)$ of subgroups of $\mathrm{GL}(n, \mathbb{Z})$. -/
theorem genGroupK_eq_groupM (n : ℕ) : genGroupK n = groupM n := by
  refine le_antisymm (genGroupK_le_groupM n) ?_
  rintro A (⟨σ, rfl⟩ | ⟨σ, h, rfl⟩)
  · exact matMZeroUnit_mem_genGroupK n σ
  · exact matMUnit_mem_genGroupK n σ h 1

/-- Exact cardinality $\#\mathscr{G}_n(K) = (n + 1)!$. -/
theorem natCard_genGroupK (n : ℕ) : Nat.card (genGroupK n) = (n + 1)! := by
  rw [genGroupK_eq_groupM, natCard_groupM]

/-- `permToGroupM n : S_{n+1} →* M(n)` is surjective. -/
theorem permToGroupM_surjective (n : ℕ) : Function.Surjective (permToGroupM n) := by
  rintro ⟨A, (⟨σ, rfl⟩ | ⟨σ, h, rfl⟩)⟩
  · refine ⟨liftPerm₀ σ⁻¹, ?_⟩
    rw [permToGroupM_liftPerm₀, inv_inv]
  · refine ⟨starSwap n h * liftPerm₀ σ⁻¹, Subtype.ext ?_⟩
    rw [map_mul, permToGroupM_starSwap, permToGroupM_liftPerm₀, inv_inv]
    change involutionKUnit n h * matMZeroUnit n σ = matMUnit n σ h 1
    rw [involutionKUnit_eq_matMUnit, ← matMUnit_zero_eq_matMZeroUnit n σ h,
      matMUnit_one_mul_zero, mul_one]

/-- `permToGroupM n : S_{n+1} →* M(n)` is bijective (`TheoremIsomorphism`). -/
theorem permToGroupM_bijective (n : ℕ) : Function.Bijective (permToGroupM n) :=
  (Nat.bijective_iff_surjective_and_card (permToGroupM n)).mpr
    ⟨permToGroupM_surjective n, by rw [Nat.card_perm, Nat.card_fin, natCard_groupM]⟩

/-- Canonical group isomorphism $S_{n+1} \xrightarrow{\sim} \mathcal{M}(n)$
(`TheoremIsomorphism`). -/
noncomputable def perm_mulEquiv_groupM (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃* groupM n :=
  MulEquiv.ofBijective (permToGroupM n) (permToGroupM_bijective n)

/-- Canonical group isomorphism $\mathcal{M}(n) \xrightarrow{\sim} S_{n+1}$
(`TheoremIsomorphism`). -/
noncomputable def groupM_mulEquiv_perm (n : ℕ) : groupM n ≃* Equiv.Perm (Fin (n + 1)) :=
  (perm_mulEquiv_groupM n).symm

/-- Canonical group isomorphism $\mathscr{G}_n(K) \xrightarrow{\sim} S_{n+1}$. -/
noncomputable def genGroupK_mulEquiv_perm (n : ℕ) : genGroupK n ≃* Equiv.Perm (Fin (n + 1)) :=
  (MulEquiv.subgroupCongr (genGroupK_eq_groupM n)).trans (groupM_mulEquiv_perm n)

/-- `perm_mulEquiv_groupM n` sends each star transposition `starSwap n j` to $K_j$. -/
@[simp] theorem perm_mulEquiv_groupM_starSwap (n : ℕ) (j : Fin n) :
    perm_mulEquiv_groupM n (starSwap n j) =
      ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ :=
  permToGroupM_starSwap n j

/-- `groupM_mulEquiv_perm n` sends each generator $K_j$ to `starSwap n j` (`(0, j + 1)`). -/
@[simp] theorem groupM_mulEquiv_perm_involutionKUnit (n : ℕ) (j : Fin n) :
    groupM_mulEquiv_perm n ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ =
      starSwap n j :=
  (perm_mulEquiv_groupM n).symm_apply_eq.mpr (perm_mulEquiv_groupM_starSwap n j).symm

/-- `genGroupK_mulEquiv_perm n` sends each generator $K_j$ to `starSwap n j`. -/
@[simp] theorem genGroupK_mulEquiv_perm_involutionKUnit (n : ℕ) (j : Fin n) :
    genGroupK_mulEquiv_perm n ⟨involutionKUnit n j, Subgroup.subset_closure ⟨j, rfl⟩⟩ =
      starSwap n j :=
  groupM_mulEquiv_perm_involutionKUnit n j

/-- Explicit evaluation of `groupM_mulEquiv_perm n` on `matMZeroUnit n σ`. -/
theorem groupM_mulEquiv_perm_matMZeroUnit (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    groupM_mulEquiv_perm n ⟨matMZeroUnit n σ, Or.inl ⟨σ, rfl⟩⟩ = liftPerm₀ σ⁻¹ :=
  (perm_mulEquiv_groupM n).symm_apply_eq.mpr (by
    change ⟨matMZeroUnit n σ, Or.inl ⟨σ, rfl⟩⟩ = permToGroupM n (liftPerm₀ σ⁻¹)
    rw [permToGroupM_liftPerm₀, inv_inv])

/-- Explicit evaluation of `groupM_mulEquiv_perm n` on `matMUnit n σ h 0`. -/
theorem groupM_mulEquiv_perm_matMUnit_zero (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    groupM_mulEquiv_perm n ⟨matMUnit n σ h 0, matMUnit_mem_groupM n σ h 0⟩ = liftPerm₀ σ⁻¹ := by
  have heq : (⟨matMUnit n σ h 0, matMUnit_mem_groupM n σ h 0⟩ : groupM n) =
      ⟨matMZeroUnit n σ, Or.inl ⟨σ, rfl⟩⟩ := Subtype.ext (matMUnit_zero_eq_matMZeroUnit n σ h)
  rw [heq, groupM_mulEquiv_perm_matMZeroUnit]

/-- Explicit evaluation of `groupM_mulEquiv_perm n` on `matMUnit n σ h 1`. -/
theorem groupM_mulEquiv_perm_matMUnit_one (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    groupM_mulEquiv_perm n ⟨matMUnit n σ h 1, Or.inr ⟨σ, h, rfl⟩⟩ =
      starSwap n h * liftPerm₀ σ⁻¹ :=
  (perm_mulEquiv_groupM n).symm_apply_eq.mpr (by
    change ⟨matMUnit n σ h 1, Or.inr ⟨σ, h, rfl⟩⟩ =
      permToGroupM n (starSwap n h * liftPerm₀ σ⁻¹)
    rw [map_mul, permToGroupM_starSwap, permToGroupM_liftPerm₀, inv_inv]
    refine Subtype.ext ?_
    change matMUnit n σ h 1 = involutionKUnit n h * matMZeroUnit n σ
    rw [involutionKUnit_eq_matMUnit, ← matMUnit_zero_eq_matMZeroUnit n σ h,
      matMUnit_one_mul_zero, mul_one])

/-- Uniqueness of `groupM_mulEquiv_perm n` (`eqIsomorphismCD`): any homomorphism
`groupM n →* Equiv.Perm (Fin (n + 1))` mapping each $K_j$ to `starSwap n j` agrees with
`groupM_mulEquiv_perm n`. -/
theorem groupM_mulEquiv_perm_unique {n : ℕ} (ψ : groupM n →* Equiv.Perm (Fin (n + 1)))
    (hψ : ∀ j : Fin n,
      ψ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ = starSwap n j) :
    ψ = groupM_mulEquiv_perm n := by
  have hcomp :
      (ψ.comp (permToGroupM n)).comp (presentedStarPresentationEquiv n).toMonoidHom =
        (presentedStarPresentationEquiv n).toMonoidHom := by
    refine PresentedGroup.ext fun j ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedStarPresentationEquiv_of,
      permToGroupM_starSwap, hψ]
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨σ, rfl⟩ := permToGroupM_surjective n x
  have hσ := congrArg (fun f : PresentedGroup (starPresentationRelators n) →*
      Equiv.Perm (Fin (n + 1)) ↦ f ((presentedStarPresentationEquiv n).symm σ)) hcomp
  have hleft : ψ (permToGroupM n σ) = σ := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using hσ
  have hright : groupM_mulEquiv_perm n (permToGroupM n σ) = σ :=
    (perm_mulEquiv_groupM n).symm_apply_apply σ
  exact hleft.trans hright.symm

/-- Under `groupM_mulEquiv_perm n`, the subgroup $\mathcal{M}_0(n)$ corresponds precisely to the
stabilizer of `0` in $S_{n+1}$. -/
theorem groupM_mulEquiv_perm_apply_zero_eq_zero_iff (n : ℕ) (A : groupM n) :
    groupM_mulEquiv_perm n A 0 = 0 ↔
      (A : Matrix.GeneralLinearGroup (Fin n) ℤ) ∈ groupM0 n := by
  rcases A with ⟨g, (⟨σ, rfl⟩ | ⟨σ, h, rfl⟩)⟩
  · rw [groupM_mulEquiv_perm_matMZeroUnit, liftPerm₀_zero]
    exact ⟨fun _ ↦ ⟨σ, rfl⟩, fun _ ↦ rfl⟩
  · rw [groupM_mulEquiv_perm_matMUnit_one]
    have h0 : (starSwap n h * liftPerm₀ σ⁻¹) 0 = h.succ := by
      simp [Equiv.Perm.mul_apply, starSwap_def]
    rw [h0]
    refine ⟨fun hc ↦ absurd hc (Fin.succ_ne_zero h), fun hg ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hg
    have hmat : matM n σ h 1 = matM n τ h 0 := by
      have hval := congrArg Units.val hτ
      simpa [matM_zero_eq_matMZero] using hval
    exact False.elim (matM_zero_ne_one hmat.symm)

/-! ### Orders of $K_n \cdots K_1$ and $K_1 \cdots K_n$ (`SectionProofPropositionPodDI`) -/

private def groupMToMat (n : ℕ) : groupM n →* Matrix (Fin n) (Fin n) ℤ where
  toFun a := (a.1 : Matrix (Fin n) (Fin n) ℤ)
  map_one' := rfl
  map_mul' := by intros; rfl

private lemma groupMToMat_injective (n : ℕ) : Function.Injective (groupMToMat n) := by
  intro a b hab
  exact Subtype.ext (Units.ext hab)

/-- The descending product $K_n K_{n-1} \cdots K_1$ as an element of $\mathcal{M}(n)$. -/
def prodAllDownUnit (n : ℕ) : groupM n :=
  ((List.finRange n).reverse.map
    fun j ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩).prod

/-- Defining equation for `prodAllDownUnit`. -/
theorem prodAllDownUnit_def (n : ℕ) :
    prodAllDownUnit n = ((List.finRange n).reverse.map
      fun j ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩).prod :=
  rfl

/-- The ascending product $K_1 K_2 \cdots K_n$ as an element of $\mathcal{M}(n)$. -/
def prodAllUpUnit (n : ℕ) : groupM n :=
  ((List.finRange n).map
    fun j ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩).prod

/-- Defining equation for `prodAllUpUnit`. -/
theorem prodAllUpUnit_def (n : ℕ) :
    prodAllUpUnit n = ((List.finRange n).map
      fun j ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩).prod :=
  rfl

/-- The underlying matrix of `prodAllDownUnit n` equals `prodAllDown n`. -/
theorem prodAllDownUnit_val_mat (n : ℕ) :
    ((prodAllDownUnit n : Matrix.GeneralLinearGroup (Fin n) ℤ) :
      Matrix (Fin n) (Fin n) ℤ) = prodAllDown n := by
  change groupMToMat n (prodAllDownUnit n) = prodAllDown n
  rw [prodAllDownUnit_def, map_list_prod, List.map_map, prodAllDown_def]
  rfl

/-- The underlying matrix of `prodAllUpUnit n` equals `prodAllUp n`. -/
theorem prodAllUpUnit_val_mat (n : ℕ) :
    ((prodAllUpUnit n : Matrix.GeneralLinearGroup (Fin n) ℤ) :
      Matrix (Fin n) (Fin n) ℤ) = prodAllUp n := by
  change groupMToMat n (prodAllUpUnit n) = prodAllUp n
  rw [prodAllUpUnit_def, map_list_prod, List.map_map, prodAllUp_def]
  rfl

private lemma list_prod_inv_of_inv {G : Type*} [Group G] {α : Type*} (f : α → G)
    (hf : ∀ x, (f x)⁻¹ = f x) (l : List α) :
    (l.map f).prod⁻¹ = (l.reverse.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, _root_.mul_inv_rev, ih, hf a, List.reverse_cons,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

/-- `(prodAllUpUnit n)⁻¹ = prodAllDownUnit n`. -/
theorem prodAllUpUnit_inv (n : ℕ) : (prodAllUpUnit n)⁻¹ = prodAllDownUnit n :=
  list_prod_inv_of_inv
    (fun j : Fin n ↦ (⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ : groupM n))
    (fun j ↦ Subtype.ext (involutionKUnit_inv n j)) (List.finRange n)

/-- `(prodAllDownUnit n)⁻¹ = prodAllUpUnit n`. -/
theorem prodAllDownUnit_inv (n : ℕ) : (prodAllDownUnit n)⁻¹ = prodAllUpUnit n := by
  rw [← prodAllUpUnit_inv, inv_inv]

private lemma finRange_reverse_succ (s : ℕ) :
    (List.finRange (s + 1)).reverse =
      Fin.last s :: (List.finRange s).reverse.map Fin.castSucc := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rcases i with _ | i
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]; omega

private lemma downPrefix_starSwap_apply (n s : ℕ) (hs : s ≤ n) (x : Fin (n + 1)) :
    (((List.finRange s).reverse.map
      fun j : Fin s ↦ starSwap n ⟨j.1, by omega⟩).prod x : ℕ) =
      if (x : ℕ) < s then (x : ℕ) + 1 else if (x : ℕ) = s then 0 else (x : ℕ) := by
  induction s with
  | zero =>
    simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Equiv.Perm.coe_one, id_eq, Nat.not_lt_zero, ↓reduceIte]
    by_cases hx : (x : ℕ) = 0
    · simp [hx]
    · simp [hx]
  | succ s ih =>
    have hs' : s ≤ n := by omega
    rw [finRange_reverse_succ, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      List.map_map]
    have hcong : ((List.finRange s).reverse.map
        ((fun j : Fin (s + 1) ↦ starSwap n ⟨j.1, by omega⟩) ∘ Fin.castSucc)) =
        ((List.finRange s).reverse.map fun j : Fin s ↦ starSwap n ⟨j.1, by omega⟩) :=
      List.map_congr_left fun j _ ↦ rfl
    rw [hcong]
    set π := ((List.finRange s).reverse.map
      fun j : Fin s ↦ starSwap n ⟨j.1, by omega⟩).prod
    have ihx := ih hs'
    simp only [Fin.val_last]
    have hsw : starSwap n ⟨s, by omega⟩ = Equiv.swap (0 : Fin (n + 1)) ⟨s + 1, by omega⟩ :=
      starSwap_def n ⟨s, by omega⟩
    rw [hsw]
    by_cases hlt : (x : ℕ) < s
    · have hπ : (π x : ℕ) = (x : ℕ) + 1 := by simpa [π, hlt] using ihx
      have hne0 : (π x : Fin (n + 1)) ≠ 0 :=
        Fin.ne_of_val_ne (by rw [hπ, Fin.val_zero]; exact Nat.succ_ne_zero _)
      have hneS : (π x : Fin (n + 1)) ≠ ⟨s + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by rw [hπ]; dsimp; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hneS, hπ]
      have hlt' : (x : ℕ) < s + 1 := by omega
      simp [hlt']
    · by_cases heq : (x : ℕ) = s
      · have hπval : (π x : ℕ) = 0 := by simpa [π, hlt, heq] using ihx
        have hπ0 : π x = 0 := Fin.ext hπval
        rw [hπ0, Equiv.swap_apply_left]
        simp [heq]
      · have hgt : s < (x : ℕ) := by omega
        have hπval : (π x : ℕ) = (x : ℕ) := by simpa [π, hlt, heq] using ihx
        have hπx : π x = x := Fin.ext hπval
        rw [hπx]
        by_cases heq1 : (x : ℕ) = s + 1
        · have hxS : x = ⟨s + 1, by omega⟩ := Fin.ext heq1
          rw [hxS, Equiv.swap_apply_right]
          simp
        · have hne0 : x ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
          have hneS : x ≠ ⟨s + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hneS]
          have hnlt : ¬ (x : ℕ) < s + 1 := by omega
          simp [hnlt, heq1]

/-- Under `groupM_mulEquiv_perm n`, the descending product $K_n \cdots K_1$ maps to
`finRotate (n + 1)`. -/
theorem groupM_mulEquiv_perm_prodAllDownUnit (n : ℕ) :
    groupM_mulEquiv_perm n (prodAllDownUnit n) = finRotate (n + 1) := by
  rw [prodAllDownUnit_def, map_list_prod, List.map_map]
  have hmap : ((List.finRange n).reverse.map
      (⇑(groupM_mulEquiv_perm n) ∘
        fun j : Fin n ↦ ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩)) =
      ((List.finRange n).reverse.map fun j : Fin n ↦ starSwap n ⟨j.1, j.2⟩) :=
    List.map_congr_left fun j _ ↦ groupM_mulEquiv_perm_involutionKUnit n j
  rw [hmap]
  ext x
  rw [downPrefix_starSwap_apply n n le_rfl x, coe_finRotate]
  by_cases hlast : x = Fin.last n
  · subst hlast; simp
  · have hlt : (x : ℕ) < n := Fin.val_lt_last hlast
    simp [hlt, hlast]

/-- Under `groupM_mulEquiv_perm n`, the ascending product $K_1 \cdots K_n$ maps to
`(finRotate (n + 1))⁻¹`. -/
theorem groupM_mulEquiv_perm_prodAllUpUnit (n : ℕ) :
    groupM_mulEquiv_perm n (prodAllUpUnit n) = (finRotate (n + 1))⁻¹ := by
  rw [← prodAllDownUnit_inv, map_inv, groupM_mulEquiv_perm_prodAllDownUnit]

/-- The order of `finRotate (n + 1)` is `n + 1`. -/
theorem orderOf_finRotate_succ (n : ℕ) : orderOf (finRotate (n + 1)) = n + 1 := by
  cases n with
  | zero => rw [show (0 + 1 : ℕ) = 1 from rfl, finRotate_one, ← Equiv.Perm.one_def, orderOf_one]
  | succ m =>
    rw [(isCycle_finRotate (n := m)).orderOf, support_finRotate,
      Finset.card_univ, Fintype.card_fin]

/-- Iterating `finRotate (n + 1)` shifts every residue by `m` (`SectionProofPropositionPodDI`). -/
theorem finRotate_pow_apply (n m : ℕ) (i : Fin (n + 1)) :
    ((finRotate (n + 1)) ^ m) i = i + Fin.ofNat (n + 1) m := by
  induction m with
  | zero => simp [Fin.ofNat]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
    congr 1
    ext
    simp only [Fin.add_def, Fin.ofNat]
    exact (Nat.add_mod m 1 (n + 1)).symm

/-- The descending product `prodAllDownUnit n` has order `n + 1` in $\mathcal{M}(n)$. -/
theorem orderOf_prodAllDownUnit (n : ℕ) : orderOf (prodAllDownUnit n) = n + 1 := by
  rw [← (groupM_mulEquiv_perm n).orderOf_eq, groupM_mulEquiv_perm_prodAllDownUnit,
    orderOf_finRotate_succ]

/-- The ascending product `prodAllUpUnit n` has order `n + 1` in $\mathcal{M}(n)$. -/
theorem orderOf_prodAllUpUnit (n : ℕ) : orderOf (prodAllUpUnit n) = n + 1 := by
  rw [← (groupM_mulEquiv_perm n).orderOf_eq, groupM_mulEquiv_perm_prodAllUpUnit,
    orderOf_inv, orderOf_finRotate_succ]

/-- $(K_n K_{n-1} \cdots K_1)^{n+1} = I$ (`eqProdAllDI`). -/
theorem prodAllDown_pow_succ (n : ℕ) : prodAllDown n ^ (n + 1) = 1 := by
  have hunit : prodAllDownUnit n ^ (n + 1) = 1 := by
    rw [← orderOf_prodAllDownUnit n, pow_orderOf_eq_one]
  have hmat := congrArg (groupMToMat n) hunit
  rw [map_pow, map_one] at hmat
  simpa [groupMToMat, prodAllDownUnit_val_mat] using hmat

/-- $(K_1 K_2 \cdots K_n)^{n+1} = I$ (`eqProdAllDI`). -/
theorem prodAllUp_pow_succ (n : ℕ) : prodAllUp n ^ (n + 1) = 1 := by
  have hunit : prodAllUpUnit n ^ (n + 1) = 1 := by
    rw [← orderOf_prodAllUpUnit n, pow_orderOf_eq_one]
  have hmat := congrArg (groupMToMat n) hunit
  rw [map_pow, map_one] at hmat
  simpa [groupMToMat, prodAllUpUnit_val_mat] using hmat

/-- $(K_n K_{n-1} \cdots K_1)^N = I \iff (n + 1) \mid N$. -/
theorem prodAllDown_pow_eq_one_iff (n N : ℕ) : prodAllDown n ^ N = 1 ↔ n + 1 ∣ N := by
  have hmat : prodAllDown n ^ N = 1 ↔ prodAllDownUnit n ^ N = 1 := by
    refine ⟨fun h ↦ groupMToMat_injective n ?_, fun h ↦ ?_⟩
    · rw [map_pow, map_one]
      simpa [groupMToMat, prodAllDownUnit_val_mat] using h
    · have h' := congrArg (groupMToMat n) h
      rw [map_pow, map_one] at h'
      simpa [groupMToMat, prodAllDownUnit_val_mat] using h'
  rw [hmat, ← orderOf_dvd_iff_pow_eq_one, orderOf_prodAllDownUnit]

/-- $(K_1 K_2 \cdots K_n)^N = I \iff (n + 1) \mid N$. -/
theorem prodAllUp_pow_eq_one_iff (n N : ℕ) : prodAllUp n ^ N = 1 ↔ n + 1 ∣ N := by
  have hmat : prodAllUp n ^ N = 1 ↔ prodAllUpUnit n ^ N = 1 := by
    refine ⟨fun h ↦ groupMToMat_injective n ?_, fun h ↦ ?_⟩
    · rw [map_pow, map_one]
      simpa [groupMToMat, prodAllUpUnit_val_mat] using h
    · have h' := congrArg (groupMToMat n) h
      rw [map_pow, map_one] at h'
      simpa [groupMToMat, prodAllUpUnit_val_mat] using h'
  rw [hmat, ← orderOf_dvd_iff_pow_eq_one, orderOf_prodAllUpUnit]

/-- Minimality of $n + 1$ as a positive exponent annihilating $K_n \cdots K_1$
(`PropositionPodDI`). -/
theorem prodAllDown_order_minimal {n N : ℕ} (hN : 1 ≤ N) (h : prodAllDown n ^ N = 1) :
    n + 1 ≤ N :=
  Nat.le_of_dvd hN ((prodAllDown_pow_eq_one_iff n N).mp h)

/-- Minimality of $n + 1$ as a positive exponent annihilating $K_1 \cdots K_n$
(`PropositionPodDI`). -/
theorem prodAllUp_order_minimal {n N : ℕ} (hN : 1 ≤ N) (h : prodAllUp n ^ N = 1) :
    n + 1 ≤ N :=
  Nat.le_of_dvd hN ((prodAllUp_pow_eq_one_iff n N).mp h)

/-- Combined `eqProdAllDI` statement of `PropositionPodDI`: both full products annihilate at
exponent $n + 1$, and $n + 1$ is the smallest $N \ge 1$ for which both equal $I$. -/
theorem eqProdAllDI (n : ℕ) :
    prodAllDown n ^ (n + 1) = 1 ∧ prodAllUp n ^ (n + 1) = 1 ∧
      ∀ N : ℕ, 1 ≤ N → prodAllDown n ^ N = 1 → prodAllUp n ^ N = 1 → n + 1 ≤ N := by
  refine ⟨prodAllDown_pow_succ n, prodAllUp_pow_succ n, ?_⟩
  intro N hN hd hu
  exact prodAllDown_order_minimal hN hd

end Papers.arxiv_2509_17838
