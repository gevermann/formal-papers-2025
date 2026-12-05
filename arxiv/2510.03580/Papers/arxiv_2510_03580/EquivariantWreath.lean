module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Papers.arxiv_2510_03580.WreathAlphabet

/-!
# Equivariant Wreath Permutations and Monomial Group Isomorphisms

Subgroup `EquivariantWreathPerm m n` of $\xi_m$-equivariant permutations of `WreathElem m n`,
base-value parameterization `ofBaseFn`, root-exponent sum `epsilonSum`, congruence subgroups
`imprimitiveWreathSubgroup`, and canonical `MulEquiv` bridges to `imprimitiveGroupG1`,
`imprimitiveGroupG`, `Equiv.Perm (Fin n)`, and `SignedPerm n`, under standard Lean axioms.

## Main declarations

- `EquivariantWreathPerm`, `equivariant_smul_eq`, `wreathPerm_eq_of_eqOn_base`,
  `EquivariantWreathPerm.ofBaseFn`, `imprimitiveGroupG1MulEquiv`.
- `epsilonSum`, `dvd_epsilonSum_iff_mem_imprimitiveGroupG`, `imprimitiveWreathSubgroup`,
  `imprimitiveGroupGMulEquiv`.
- `permMulEquivEquivariantWreathPermOne`, `signedPermMulEquivEquivariantWreathPermTwo`.

## Source correspondence

Corresponds to Sections 2 and 3 of `Arxiv.tex`
(`arXiv:2510.03580`, lines 171–180, 912–925).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section EquivariantWreathPermutations

/-- Closure of `wreathFinset m n` under multiplication by `primRootUnits m`. -/
theorem mem_wreathFinset_primRoot_mul {m n : ℕ} {z : ℂ} (hz : z ∈ wreathFinset m n) :
    (primRootUnits m : ℂ) * z ∈ wreathFinset m n := by
  rcases mem_wreathFinset_iff.mp hz with ⟨a, x, rfl⟩
  have hm : NeZero m := ⟨Nat.ne_of_gt a.pos⟩
  let z' : WreathElem m n := WreathElem.primRootOfUnity m • WreathElem.mk a x
  have hval : (z' : ℂ) = (primRootUnits m : ℂ) * wreathBaseElem m n a x := by
    rw [WreathElem.val_smul, WreathElem.val_mk, WreathElem.val_primRootOfUnity, val_primRootUnits]
  rw [← hval]; exact z'.2

/-- The subgroup of `Equiv.Perm (WreathElem m n)` consisting of permutations equivariant under
multiplication by $\xi_m = e^{2\pi i / m}$. -/
def EquivariantWreathPerm (m n : ℕ) : Subgroup (Equiv.Perm (WreathElem m n)) where
  carrier := {w | ∀ z z' : WreathElem m n,
    (z' : ℂ) = (primRootUnits m : ℂ) * (z : ℂ) →
    (w z' : ℂ) = (primRootUnits m : ℂ) * (w z : ℂ)}
  one_mem' _ _ h := h
  mul_mem' {w₁ w₂} hw₁ hw₂ z z' h := hw₁ (w₂ z) (w₂ z') (hw₂ z z' h)
  inv_mem' {w} hw z z' h := by
    let u : WreathElem m n := ⟨(primRootUnits m : ℂ) * (w⁻¹ z : ℂ),
      mem_wreathFinset_primRoot_mul (w⁻¹ z).2⟩
    have hwu : (w u : ℂ) = (z' : ℂ) := by
      rw [hw (w⁻¹ z) u rfl]
      change (primRootUnits m : ℂ) * ((w * w⁻¹) z : ℂ) = (z' : ℂ)
      rw [mul_inv_cancel, Equiv.Perm.one_apply, h]
    have hu : u = w⁻¹ z' := w.eq_symm_apply.mpr (WreathElem.ext hwu)
    rw [← hu]

@[simp, grind =] theorem mem_equivariantWreathPerm_iff {m n : ℕ}
    {w : Equiv.Perm (WreathElem m n)} :
    w ∈ EquivariantWreathPerm m n ↔
      ∀ z z' : WreathElem m n, (z' : ℂ) = (primRootUnits m : ℂ) * (z : ℂ) →
        (w z' : ℂ) = (primRootUnits m : ℂ) * (w z : ℂ) := Iff.rfl

/-- Classical decidability of membership in `EquivariantWreathPerm m n`. -/
noncomputable instance instDecidablePredMemEquivariantWreathPerm (m n : ℕ) :
    DecidablePred (· ∈ EquivariantWreathPerm m n) := fun _ ↦ Classical.propDecidable _

/-- Fintype structure on `EquivariantWreathPerm m n`. -/
noncomputable instance instFintypeEquivariantWreathPerm (m n : ℕ) :
    Fintype (EquivariantWreathPerm m n) := Subtype.fintype _

/-- Every `w : EquivariantWreathPerm m n` commutes with the action of `rootsOfUnity m ℂ`. -/
theorem equivariant_smul_eq {m n : ℕ} [NeZero m] (w : EquivariantWreathPerm m n)
    (c : rootsOfUnity m ℂ) (z : WreathElem m n) : w.1 (c • z) = c • w.1 z := by
  have hstep : ∀ k : ℕ, ∀ u : WreathElem m n,
      w.1 ((WreathElem.primRootOfUnity m ^ k) • u) =
        (WreathElem.primRootOfUnity m ^ k) • w.1 u := by
    intro k; induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ, mul_smul, ih (WreathElem.primRootOfUnity m • u)]
      have h1 : w.1 (WreathElem.primRootOfUnity m • u) = WreathElem.primRootOfUnity m • w.1 u :=
        WreathElem.ext (w.2 u (WreathElem.primRootOfUnity m • u)
          (by rw [WreathElem.val_smul, WreathElem.val_primRootOfUnity, val_primRootUnits]))
      rw [h1, ← mul_smul]
  have hc : c = WreathElem.primRootOfUnity m ^ (WreathElem.rootExp c).val := Subtype.ext <| by
    rw [SubmonoidClass.coe_pow]; exact (WreathElem.primRootUnits_pow_rootExp c).symm
  rw [hc]; exact hstep (WreathElem.rootExp c).val z

private lemma wrelem_eq_pow_smul_base {m n : ℕ} [NeZero m] (z : WreathElem m n) :
    z = (WreathElem.primRootOfUnity m ^ z.expOf.val) •
      WreathElem.baseElem (NeZero.pos m) z.coordOf := by
  apply WreathElem.ext
  rw [WreathElem.val_smul, WreathElem.val_baseElem, SubmonoidClass.coe_pow,
    Units.val_pow_eq_pow_val, WreathElem.val_primRootOfUnity, ← val_primRootUnits,
    ← wreathBaseElem_def, WreathElem.wreathBaseElem_expOf_coordOf]

/-- Two equivariant wreath permutations agreeing on all base elements `[n]` are equal. -/
theorem wreathPerm_eq_of_eqOn_base {m n : ℕ} (hm : 0 < m) {w₁ w₂ : EquivariantWreathPerm m n}
    (h : ∀ j : Fin n, w₁.1 (WreathElem.baseElem hm j) = w₂.1 (WreathElem.baseElem hm j)) :
    w₁ = w₂ := by
  have hnz : NeZero m := ⟨hm.ne'⟩
  refine Subtype.ext (Equiv.Perm.ext fun z ↦ ?_)
  have hz : z = (WreathElem.primRootOfUnity m ^ z.expOf.val) •
      WreathElem.baseElem hm z.coordOf := wrelem_eq_pow_smul_base z
  calc w₁.1 z
      = w₁.1 ((WreathElem.primRootOfUnity m ^ z.expOf.val) •
          WreathElem.baseElem hm z.coordOf) := congrArg w₁.1 hz
    _ = (WreathElem.primRootOfUnity m ^ z.expOf.val) •
          w₁.1 (WreathElem.baseElem hm z.coordOf) := equivariant_smul_eq w₁ _ _
    _ = (WreathElem.primRootOfUnity m ^ z.expOf.val) •
          w₂.1 (WreathElem.baseElem hm z.coordOf) := congrArg _ (h z.coordOf)
    _ = w₂.1 ((WreathElem.primRootOfUnity m ^ z.expOf.val) •
          WreathElem.baseElem hm z.coordOf) := (equivariant_smul_eq w₂ _ _).symm
    _ = w₂.1 z := congrArg w₂.1 hz.symm

private lemma equivariant_coordOf_eq {m n : ℕ} [NeZero m] (w : EquivariantWreathPerm m n)
    (z : WreathElem m n) :
    (w.1 z).coordOf = (w.1 (WreathElem.baseElem (NeZero.pos m) z.coordOf)).coordOf := by
  nth_rw 1 [wrelem_eq_pow_smul_base z]
  rw [equivariant_smul_eq, WreathElem.coordOf_smul]

/-- Underlying coordinate permutation `Equiv.Perm (Fin n)` of `w : EquivariantWreathPerm m n`. -/
noncomputable def EquivariantWreathPerm.coordPermHom (m n : ℕ) [NeZero m] :
    EquivariantWreathPerm m n →* Equiv.Perm (Fin n) where
  toFun w :=
    { toFun := fun j ↦ (w.1 (WreathElem.baseElem (NeZero.pos m) j)).coordOf
      invFun := fun j ↦ (w⁻¹.1 (WreathElem.baseElem (NeZero.pos m) j)).coordOf
      left_inv := fun j ↦ by
        dsimp only; rw [← equivariant_coordOf_eq w⁻¹]
        have hww : w⁻¹.1 (w.1 (WreathElem.baseElem (NeZero.pos m) j)) =
            WreathElem.baseElem (NeZero.pos m) j := by
          change (w⁻¹ * w).1 (WreathElem.baseElem (NeZero.pos m) j) = _
          rw [inv_mul_cancel]; rfl
        rw [hww, WreathElem.coordOf_baseElem]
      right_inv := fun j ↦ by
        dsimp only; rw [← equivariant_coordOf_eq w]
        have hww : w.1 (w⁻¹.1 (WreathElem.baseElem (NeZero.pos m) j)) =
            WreathElem.baseElem (NeZero.pos m) j := by
          change (w * w⁻¹).1 (WreathElem.baseElem (NeZero.pos m) j) = _
          rw [mul_inv_cancel]; rfl
        rw [hww, WreathElem.coordOf_baseElem] }
  map_one' := Equiv.Perm.ext fun j ↦ by
    change ((1 : Equiv.Perm (WreathElem m n)) (WreathElem.baseElem (NeZero.pos m) j)).coordOf = j
    rw [Equiv.Perm.one_apply, WreathElem.coordOf_baseElem]
  map_mul' w₁ w₂ := Equiv.Perm.ext fun j ↦ by
    change ((w₁ * w₂).1 (WreathElem.baseElem (NeZero.pos m) j)).coordOf =
      (w₁.1 (WreathElem.baseElem (NeZero.pos m)
        (w₂.1 (WreathElem.baseElem (NeZero.pos m) j)).coordOf)).coordOf
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, equivariant_coordOf_eq w₁]

private lemma pow_expOf_smul {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) (a : Fin m) (x : Fin n) :
    (primRootUnits m : ℂ) ^ (c • WreathElem.mk a x).expOf.val =
      ((c : ℂˣ) : ℂ) * (primRootUnits m : ℂ) ^ a.val := by
  have hne : ((x.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x.val
  apply mul_right_cancel₀ hne
  have hs := congrArg Subtype.val (WreathElem.mk_expOf_coordOf (NeZero.pos m)
    (c • WreathElem.mk a x))
  rw [WreathElem.coordOf_smul, WreathElem.coordOf_mk (NeZero.pos m), WreathElem.val_mk,
    wreathBaseElem_def, WreathElem.val_smul, WreathElem.val_mk, wreathBaseElem_def] at hs
  rw [hs, mul_assoc]

private lemma inv_cancel_smul_mk {m n : ℕ} [NeZero m] (c : rootsOfUnity m ℂ) (z : WreathElem m n)
    (y : Fin n) :
    ((c⁻¹ : rootsOfUnity m ℂ) : ℂˣ).val *
      ((primRootUnits m : ℂ) ^ (c • WreathElem.mk z.expOf y).expOf.val *
        ((z.coordOf.val : ℂ) + 1)) = (z : ℂ) := by
  rw [pow_expOf_smul, ← mul_assoc, ← mul_assoc, Subgroup.coe_inv, Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (Units.ne_zero _), one_mul, ← wreathBaseElem_def,
    WreathElem.wreathBaseElem_expOf_coordOf]

/-- Map from `(Fin n → rootsOfUnity m ℂ) ⋊ Equiv.Perm (Fin n)` to `EquivariantWreathPerm m n`. -/
noncomputable def semidirectToEquivariantWreath (m n : ℕ) [NeZero m]
    (x : (Fin n → rootsOfUnity m ℂ) ⋊[monomialWreathMulAut m] Equiv.Perm (Fin n)) :
    EquivariantWreathPerm m n :=
  ⟨{ toFun := fun z ↦ x.left (x.right z.coordOf) • WreathElem.mk z.expOf (x.right z.coordOf)
     invFun := fun z ↦ (x.left z.coordOf)⁻¹ • WreathElem.mk z.expOf (x.right⁻¹ z.coordOf)
     left_inv := fun z ↦ by
       apply WreathElem.ext
       have hz_coord : (x.left (x.right z.coordOf) •
           WreathElem.mk z.expOf (x.right z.coordOf)).coordOf = x.right z.coordOf := by
         rw [WreathElem.coordOf_smul, WreathElem.coordOf_mk (NeZero.pos m)]
       rw [WreathElem.val_smul, hz_coord, WreathElem.val_mk, wreathBaseElem_def,
         Equiv.Perm.inv_def, x.right.symm_apply_apply]
       exact inv_cancel_smul_mk (x.left (x.right z.coordOf)) z (x.right z.coordOf)
     right_inv := fun z ↦ by
       apply WreathElem.ext
       have hz_coord : ((x.left z.coordOf)⁻¹ •
           WreathElem.mk z.expOf (x.right⁻¹ z.coordOf)).coordOf = x.right⁻¹ z.coordOf := by
         rw [WreathElem.coordOf_smul, WreathElem.coordOf_mk (NeZero.pos m)]
       have hr : x.right (x.right⁻¹ z.coordOf) = z.coordOf := by
         rw [Equiv.Perm.inv_def, x.right.apply_symm_apply]
       have hres := inv_cancel_smul_mk (x.left z.coordOf)⁻¹ z (x.right⁻¹ z.coordOf)
       rw [inv_inv] at hres
       rw [WreathElem.val_smul, hz_coord, hr, WreathElem.val_mk, wreathBaseElem_def]
       exact hres },
   fun z z' hz' ↦ by
     have hcoord : z'.coordOf = z.coordOf := by
       have hnorm : ‖(z' : ℂ)‖ = ‖(z : ℂ)‖ := by
         rw [hz', norm_mul, norm_primRootUnits_coe m (NeZero.ne m), one_mul]
       rw [WreathElem.norm_val_eq, WreathElem.norm_val_eq] at hnorm
       exact Fin.ext (by exact_mod_cast add_right_cancel hnorm)
     have hpow : (primRootUnits m : ℂ) ^ z'.expOf.val =
         (primRootUnits m : ℂ) * (primRootUnits m : ℂ) ^ z.expOf.val := by
       have hne : ((z.coordOf.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero z.coordOf.val
       apply mul_right_cancel₀ hne
       rw [mul_assoc, ← wreathBaseElem_def, ← hcoord, WreathElem.wreathBaseElem_expOf_coordOf,
         hz', hcoord, ← wreathBaseElem_def, WreathElem.wreathBaseElem_expOf_coordOf]
     simp only [Equiv.coe_fn_mk, WreathElem.val_smul, hcoord, WreathElem.val_mk,
       wreathBaseElem_def, hpow]; ring⟩

/-- Action of `semidirectToEquivariantWreath m n x` on base elements `WreathElem.baseElem _ j`. -/
@[simp] theorem semidirectToEquivariantWreath_apply_base (m n : ℕ) [NeZero m]
    (x : (Fin n → rootsOfUnity m ℂ) ⋊[monomialWreathMulAut m] Equiv.Perm (Fin n)) (j : Fin n) :
    (semidirectToEquivariantWreath m n x).1 (WreathElem.baseElem (NeZero.pos m) j) =
      x.left (x.right j) • WreathElem.baseElem (NeZero.pos m) (x.right j) := by
  dsimp only [semidirectToEquivariantWreath, Equiv.coe_fn_mk]
  rw [WreathElem.coordOf_baseElem, WreathElem.expOf_baseElem, WreathElem.baseElem_def]

/-- Group isomorphism from `(Fin n → rootsOfUnity m ℂ) ⋊ Equiv.Perm (Fin n)` onto
`EquivariantWreathPerm m n`. -/
noncomputable def semidirectMulEquivEquivariantWreathPerm (m n : ℕ) [NeZero m] :
    ((Fin n → rootsOfUnity m ℂ) ⋊[monomialWreathMulAut m] Equiv.Perm (Fin n)) ≃*
      EquivariantWreathPerm m n :=
  MulEquiv.ofBijective
    ({ toFun := semidirectToEquivariantWreath m n
       map_one' := wreathPerm_eq_of_eqOn_base (NeZero.pos m) fun j ↦ by
         rw [semidirectToEquivariantWreath_apply_base]; simp
       map_mul' := fun x₁ x₂ ↦ wreathPerm_eq_of_eqOn_base (NeZero.pos m) fun j ↦ by
         rw [semidirectToEquivariantWreath_apply_base, Subgroup.coe_mul, Equiv.Perm.mul_apply,
           semidirectToEquivariantWreath_apply_base, equivariant_smul_eq,
           semidirectToEquivariantWreath_apply_base, ← mul_smul]
         simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Equiv.Perm.mul_apply,
           Pi.mul_apply, monomialWreathMulAut_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
         rw [mul_comm (x₁.left _)] } :
      ((Fin n → rootsOfUnity m ℂ) ⋊[monomialWreathMulAut m] Equiv.Perm (Fin n)) →*
        EquivariantWreathPerm m n)
    ⟨fun x₁ x₂ h ↦ by
      have hcoord : x₁.right = x₂.right := Equiv.Perm.ext fun j ↦ by
        have hj := congrArg (fun w : EquivariantWreathPerm m n ↦
          (w.1 (WreathElem.baseElem (NeZero.pos m) j)).coordOf) h
        simpa only [MonoidHom.coe_mk, OneHom.coe_mk, semidirectToEquivariantWreath_apply_base,
          WreathElem.coordOf_smul, WreathElem.coordOf_baseElem] using hj
      have hleft : x₁.left = x₂.left := funext fun i ↦ by
        let j := x₁.right⁻¹ i
        have hj := congrArg (fun w : EquivariantWreathPerm m n ↦
          (w.1 (WreathElem.baseElem (NeZero.pos m) j) : ℂ)) h
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, semidirectToEquivariantWreath_apply_base,
          WreathElem.val_smul, WreathElem.val_baseElem, hcoord] at hj
        have hne : (((x₂.right j).val : ℂ) + 1) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero (x₂.right j).val
        have hcoe : (x₁.left (x₂.right j) : ℂˣ).val = (x₂.left (x₂.right j) : ℂˣ).val :=
          mul_right_cancel₀ hne hj
        have hri : x₂.right j = i := by simp [j, ← hcoord]
        rw [hri] at hcoe
        exact Subtype.ext (Units.ext hcoe)
      cases x₁; cases x₂; simp only at hleft hcoord; subst hleft hcoord; rfl,
     fun w ↦ by
       let σ : Equiv.Perm (Fin n) := EquivariantWreathPerm.coordPermHom m n w
       let u : Fin n → rootsOfUnity m ℂ := fun i ↦
         WreathElem.primRootOfUnity m ^ (w.1 (WreathElem.baseElem (NeZero.pos m) (σ⁻¹ i))).expOf.val
       refine ⟨⟨u, σ⟩, wreathPerm_eq_of_eqOn_base (NeZero.pos m) fun j ↦ ?_⟩
       rw [MonoidHom.coe_mk, OneHom.coe_mk, semidirectToEquivariantWreath_apply_base]
       simp only [u, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
       exact (wrelem_eq_pow_smul_base _).symm⟩

/-- Group isomorphism $G(m, 1, n) \simeq^* \mathrm{EquivariantWreathPerm}(m, n)$
when `[NeZero m]`. -/
noncomputable def imprimitiveGroupG1MulEquiv (m n : ℕ) [NeZero m] :
    imprimitiveGroupG1 ℂ (Fin n) m ≃* EquivariantWreathPerm m n :=
  (monomialSemidirectMulEquiv (R := ℂ) (ι := Fin n) m).symm.trans
    (semidirectMulEquivEquivariantWreathPerm m n)

@[simp] theorem imprimitiveGroupG1MulEquiv_monomialLinearEquiv (m n : ℕ) [NeZero m]
    (u : Fin n → rootsOfUnity m ℂ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (imprimitiveGroupG1MulEquiv m n
      ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ,
        mem_imprimitiveGroupG1_iff.mpr ⟨u, σ, rfl⟩⟩).1 (WreathElem.baseElem (NeZero.pos m) j) =
      u (σ j) • WreathElem.baseElem (NeZero.pos m) (σ j) := by
  rw [imprimitiveGroupG1MulEquiv, MulEquiv.trans_apply,
    monomialSemidirectMulEquiv_symm_monomialLinearEquiv]
  exact semidirectToEquivariantWreath_apply_base m n ⟨u, σ⟩ j

/-- The root-exponent sum $\varepsilon_w = \sum_{j \in \mathrm{Fin}\, n} e_j$ of
$w \in \mathrm{EquivariantWreathPerm}(m, n)$ where $w(j + 1) = \xi_m^{e_j}(x_j + 1)$. -/
noncomputable def epsilonSum {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) : ℕ :=
  ∑ j : Fin n, ((w.1 (WreathElem.baseElem hm j)).expOf).val

theorem epsilonSum_def {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) :
    epsilonSum hm w = ∑ j : Fin n, ((w.1 (WreathElem.baseElem hm j)).expOf).val := rfl

@[simp] theorem epsilonSum_one {m n : ℕ} (hm : 0 < m) :
    epsilonSum hm (1 : EquivariantWreathPerm m n) = 0 := by
  simp [epsilonSum_def, WreathElem.expOf_baseElem]

/-- Construct an `EquivariantWreathPerm m n` from its values `f : Fin n → WreathElem m n`
on `[n]`, provided `coordOf ∘ f` is injective. -/
noncomputable def EquivariantWreathPerm.ofBaseFn {m n : ℕ} (hm : 0 < m)
    (f : Fin n → WreathElem m n) (hf : Function.Injective fun j ↦ (f j).coordOf) :
    EquivariantWreathPerm m n :=
  let _ : NeZero m := ⟨hm.ne'⟩
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j ↦ (f j).coordOf) (Finite.injective_iff_bijective.mp hf)
  let u : Fin n → rootsOfUnity m ℂ := fun i ↦
    WreathElem.primRootOfUnity m ^ (f (σ.symm i)).expOf.val
  semidirectToEquivariantWreath m n ⟨u, σ⟩

@[simp] theorem ofBaseFn_apply_baseElem {m n : ℕ} (hm : 0 < m)
    (f : Fin n → WreathElem m n) (hf : Function.Injective fun j ↦ (f j).coordOf) (j : Fin n) :
    (EquivariantWreathPerm.ofBaseFn hm f hf).1 (WreathElem.baseElem hm j) = f j := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun k ↦ (f k).coordOf) (Finite.injective_iff_bijective.mp hf)
  let u : Fin n → rootsOfUnity m ℂ := fun i ↦
    WreathElem.primRootOfUnity m ^ (f (σ.symm i)).expOf.val
  change (semidirectToEquivariantWreath m n ⟨u, σ⟩).1 (WreathElem.baseElem hm j) = f j
  rw [semidirectToEquivariantWreath_apply_base]
  change (WreathElem.primRootOfUnity m ^ (f (σ.symm (σ j))).expOf.val) •
      WreathElem.baseElem hm (σ j) = f j
  rw [σ.symm_apply_apply j, WreathElem.baseElem_def, WreathElem.smul_mk,
    WreathElem.rootExp_mk_pow, show (f j).expOf + ⟨0, hm⟩ = (f j).expOf by ext; simp]
  exact WreathElem.mk_expOf_coordOf hm (f j)

@[simp] theorem ofBaseFn_apply_mk {m n : ℕ} (hm : 0 < m)
    (f : Fin n → WreathElem m n) (hf : Function.Injective fun j ↦ (f j).coordOf)
    (a : Fin m) (j : Fin n) :
    (EquivariantWreathPerm.ofBaseFn hm f hf).1 (WreathElem.mk a j) =
      WreathElem.mk (a + (f j).expOf) (f j).coordOf := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have ha : WreathElem.mk a j =
      (WreathElem.primRootOfUnity m ^ a.val) • WreathElem.baseElem hm j := by
    rw [WreathElem.baseElem_def, WreathElem.smul_mk, WreathElem.rootExp_mk_pow,
      show a + ⟨0, hm⟩ = a by ext; simp]
  rw [ha, equivariant_smul_eq, ofBaseFn_apply_baseElem]
  nth_rw 1 [← WreathElem.mk_expOf_coordOf hm (f j)]
  rw [WreathElem.smul_mk, WreathElem.rootExp_mk_pow]

@[simp] theorem epsilonSum_ofBaseFn {m n : ℕ} (hm : 0 < m)
    (f : Fin n → WreathElem m n) (hf : Function.Injective fun j ↦ (f j).coordOf) :
    epsilonSum hm (EquivariantWreathPerm.ofBaseFn hm f hf) = ∑ j : Fin n, (f j).expOf.val := by
  simp [epsilonSum_def]

private lemma prod_roots_eq_primRootUnits_pow_epsilonSum {m n : ℕ} [NeZero m]
    (u : Fin n → rootsOfUnity m ℂ) (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, (u i : ℂˣ) =
      primRootUnits m ^
        epsilonSum (NeZero.pos m) (imprimitiveGroupG1MulEquiv m n
          ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ,
            mem_imprimitiveGroupG1_iff.mpr ⟨u, σ, rfl⟩⟩) := by
  rw [epsilonSum_def, ← Finset.prod_pow_eq_pow_sum, ← Equiv.prod_comp σ fun i ↦ (u i : ℂˣ)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [imprimitiveGroupG1MulEquiv_monomialLinearEquiv]
  apply Units.ext
  have hw := pow_expOf_smul (u (σ j)) ⟨0, NeZero.pos m⟩ (σ j)
  simpa [WreathElem.baseElem_def, Units.val_pow_eq_pow_val] using hw.symm

/-- Divisibility characterization of $G(m, p, n) \le G(m, 1, n)$ via `epsilonSum`:
$p \mid \varepsilon_w \iff g \in \mathrm{imprimitiveGroupG}(\mathbb{C}, \mathrm{Fin}\, n, m / p, p)$
whenever `[NeZero m]` and `p ∣ m`. -/
theorem dvd_epsilonSum_iff_mem_imprimitiveGroupG {m p n : ℕ} [NeZero m] (hp : p ∣ m)
    (g : imprimitiveGroupG1 ℂ (Fin n) m) :
    p ∣ epsilonSum (NeZero.pos m) (imprimitiveGroupG1MulEquiv m n g) ↔
      (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) ∈ imprimitiveGroupG ℂ (Fin n) (m / p) p := by
  have hmp : (m / p) * p = m := Nat.div_mul_cancel hp
  have hd_pos : 0 < m / p := Nat.pos_of_mul_pos_right (hmp.symm ▸ NeZero.pos m)
  rcases g with ⟨g, hg⟩
  rcases mem_imprimitiveGroupG1_iff.mp hg with ⟨u, σ, rfl⟩
  have hpow_prod :
      (∏ i : Fin n, (u i : ℂˣ)) ^ (m / p) =
        primRootUnits m ^ ((m / p) * epsilonSum (NeZero.pos m) (imprimitiveGroupG1MulEquiv m n
          ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ, hg⟩)) := by
    rw [prod_roots_eq_primRootUnits_pow_epsilonSum u σ, ← pow_mul, mul_comm _ (m / p)]
  have hmem :
      monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ ∈ imprimitiveGroupG ℂ (Fin n) (m / p) p ↔
        (∏ i : Fin n, (u i : ℂˣ)) ^ (m / p) = 1 := by
    rw [mem_imprimitiveGroupG_iff]
    refine ⟨?_, fun hpow ↦ ⟨fun i ↦ ⟨(u i : ℂˣ), by rw [hmp]; exact (u i).2⟩, σ, hpow, rfl⟩⟩
    rintro ⟨u', σ', hu', heq⟩
    have hu_eq := congr_arg Prod.fst (monomialLinearEquiv_injective (R := ℂ) (ι := Fin n)
      (a₁ := (fun i ↦ (u' i : ℂˣ), σ')) (a₂ := (fun i ↦ (u i : ℂˣ), σ)) heq)
    rwa [← Finset.prod_congr rfl fun i _ ↦ congr_fun hu_eq i]
  rw [hmem, hpow_prod, (isPrimitiveRoot_primRootUnits (NeZero.ne m)).pow_eq_one_iff_dvd]
  have hdiv : p ∣ epsilonSum (NeZero.pos m) (imprimitiveGroupG1MulEquiv m n
      ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ, hg⟩) ↔
    (m / p) * p ∣ (m / p) * epsilonSum (NeZero.pos m) (imprimitiveGroupG1MulEquiv m n
      ⟨monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ, hg⟩) :=
    (Nat.mul_dvd_mul_iff_left hd_pos).symm
  rw [hmp] at hdiv
  exact hdiv

/-- Subgroup of `EquivariantWreathPerm (d * p) n` cut out by `p ∣ epsilonSum`, corresponding to
the complex reflection group $G(dp, p, n)$. -/
noncomputable def imprimitiveWreathSubgroup (d p n : ℕ) [NeZero (d * p)] :
    Subgroup (EquivariantWreathPerm (d * p) n) :=
  let χ : EquivariantWreathPerm (d * p) n →* ℂˣ :=
    (powMonoidHom d).comp ((imprimitiveDiagDetChar (R := ℂ) (ι := Fin n) (d * p)).comp
      (imprimitiveGroupG1MulEquiv (d * p) n).symm.toMonoidHom)
  χ.ker

@[simp, grind =] theorem mem_imprimitiveWreathSubgroup_iff {d p n : ℕ} [NeZero (d * p)]
    {w : EquivariantWreathPerm (d * p) n} :
    w ∈ imprimitiveWreathSubgroup d p n ↔ p ∣ epsilonSum (NeZero.pos (d * p)) w := by
  have hm : 0 < d * p := NeZero.pos (d * p)
  have hdiv : (d * p) / p = d := Nat.mul_div_cancel d (Nat.pos_of_mul_pos_left hm)
  have hequiv := dvd_epsilonSum_iff_mem_imprimitiveGroupG (dvd_mul_left p d)
    ((imprimitiveGroupG1MulEquiv (d * p) n).symm w)
  rw [MulEquiv.apply_symm_apply, hdiv] at hequiv
  rw [hequiv]
  have hmem := SetLike.ext_iff.mp
    (imprimitiveGroupG_eq_ker_pow_imprimitiveDiagDetChar (R := ℂ) (ι := Fin n) d p)
    ((imprimitiveGroupG1MulEquiv (d * p) n).symm w)
  simpa [imprimitiveWreathSubgroup, Subgroup.mem_subgroupOf, MonoidHom.mem_ker] using hmem.symm

/-- Group isomorphism $G(dp, p, n) \simeq^* \{w \in \mathrm{EquivariantWreathPerm}(dp, n) \mid
p \mid \varepsilon_w\}$ when `[NeZero (d * p)]`. -/
noncomputable def imprimitiveGroupGMulEquiv (d p n : ℕ) [NeZero (d * p)] :
    imprimitiveGroupG ℂ (Fin n) d p ≃* imprimitiveWreathSubgroup d p n where
  toFun g :=
    ⟨imprimitiveGroupG1MulEquiv (d * p) n ⟨g.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g.2⟩,
      mem_imprimitiveWreathSubgroup_iff.mpr <| by
        have hdiv : (d * p) / p = d :=
          Nat.mul_div_cancel d (Nat.pos_of_mul_pos_left (NeZero.pos (d * p)))
        exact (dvd_epsilonSum_iff_mem_imprimitiveGroupG (dvd_mul_left p d)
          ⟨g.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g.2⟩).mpr (by rw [hdiv]; exact g.2)⟩
  invFun w :=
    ⟨((imprimitiveGroupG1MulEquiv (d * p) n).symm w.1).1, by
      have hdiv : (d * p) / p = d :=
        Nat.mul_div_cancel d (Nat.pos_of_mul_pos_left (NeZero.pos (d * p)))
      have heq := (dvd_epsilonSum_iff_mem_imprimitiveGroupG (dvd_mul_left p d)
        ((imprimitiveGroupG1MulEquiv (d * p) n).symm w.1)).mp
        (by simpa only [MulEquiv.apply_symm_apply] using mem_imprimitiveWreathSubgroup_iff.mp w.2)
      rwa [hdiv] at heq⟩
  left_inv g := Subtype.ext (congrArg (fun x : imprimitiveGroupG1 ℂ (Fin n) (d * p) ↦ x.1)
    ((imprimitiveGroupG1MulEquiv (d * p) n).symm_apply_apply
      ⟨g.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g.2⟩))
  right_inv w := Subtype.ext ((imprimitiveGroupG1MulEquiv (d * p) n).apply_symm_apply w.1)
  map_mul' g₁ g₂ := Subtype.ext ((imprimitiveGroupG1MulEquiv (d * p) n).map_mul
    ⟨g₁.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g₁.2⟩
    ⟨g₂.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g₂.2⟩)

@[simp, grind =] theorem coe_imprimitiveGroupGMulEquiv_apply (d p n : ℕ) [NeZero (d * p)]
    (g : imprimitiveGroupG ℂ (Fin n) d p) :
    (imprimitiveGroupGMulEquiv d p n g : EquivariantWreathPerm (d * p) n) =
      imprimitiveGroupG1MulEquiv (d * p) n ⟨g.1, imprimitiveGroupG_le_imprimitiveGroupG1 d p g.2⟩ :=
  rfl

private lemma imprimitiveGroupG1MulEquiv_permLinearEquiv (n : ℕ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) :
    (imprimitiveGroupG1MulEquiv 1 n
      ⟨permLinearEquiv (R := ℂ) τ, mem_imprimitiveGroupG1_iff.mpr ⟨1, τ, by ext; simp⟩⟩).1
        (WreathElem.baseElem Nat.one_pos j) =
      WreathElem.baseElem Nat.one_pos (τ j) := by
  have h : (⟨permLinearEquiv (R := ℂ) τ,
      mem_imprimitiveGroupG1_iff.mpr ⟨1, τ, by ext; simp⟩⟩ : imprimitiveGroupG1 ℂ (Fin n) 1) =
    ⟨monomialLinearEquiv (fun i ↦ ((1 : Fin n → rootsOfUnity 1 ℂ) i : ℂˣ)) τ,
      mem_imprimitiveGroupG1_iff.mpr ⟨1, τ, rfl⟩⟩ := Subtype.ext (by ext; simp)
  rw [h, imprimitiveGroupG1MulEquiv_monomialLinearEquiv, Pi.one_apply, one_smul]

/-- Unconjugated isomorphism `Equiv.Perm (Fin n) ≃* EquivariantWreathPerm 1 n`. -/
noncomputable def permToEquivariantWreathOne (n : ℕ) :
    Equiv.Perm (Fin n) ≃* EquivariantWreathPerm 1 n where
  toFun τ := (imprimitiveGroupG1MulEquiv 1 n)
    ⟨permLinearEquiv (R := ℂ) τ, mem_imprimitiveGroupG1_iff.mpr ⟨1, τ, by ext; simp⟩⟩
  invFun w := EquivariantWreathPerm.coordPermHom 1 n w
  left_inv τ := Equiv.Perm.ext fun j ↦ by
    change ((imprimitiveGroupG1MulEquiv 1 n ⟨permLinearEquiv (R := ℂ) τ, _⟩).1
      (WreathElem.baseElem Nat.one_pos j)).coordOf = τ j
    rw [imprimitiveGroupG1MulEquiv_permLinearEquiv, WreathElem.coordOf_baseElem]
  right_inv w := wreathPerm_eq_of_eqOn_base Nat.one_pos fun j ↦ by
    change (imprimitiveGroupG1MulEquiv 1 n ⟨permLinearEquiv (R := ℂ)
      (EquivariantWreathPerm.coordPermHom 1 n w), _⟩).1 (WreathElem.baseElem Nat.one_pos j) =
      w.1 (WreathElem.baseElem Nat.one_pos j)
    rw [imprimitiveGroupG1MulEquiv_permLinearEquiv]
    change WreathElem.baseElem Nat.one_pos (w.1 (WreathElem.baseElem Nat.one_pos j)).coordOf =
      w.1 (WreathElem.baseElem Nat.one_pos j)
    have hexp : (w.1 (WreathElem.baseElem Nat.one_pos j)).expOf = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by omega)
    rw [WreathElem.baseElem_def, ← hexp, WreathElem.mk_expOf_coordOf Nat.one_pos]
  map_mul' τ₁ τ₂ := by
    have h := (imprimitiveGroupG1MulEquiv 1 n).map_mul
      ⟨permLinearEquiv (R := ℂ) τ₁, mem_imprimitiveGroupG1_iff.mpr ⟨1, τ₁, by ext; simp⟩⟩
      ⟨permLinearEquiv (R := ℂ) τ₂, mem_imprimitiveGroupG1_iff.mpr ⟨1, τ₂, by ext; simp⟩⟩
    simpa [map_mul] using h

/-- Reversal-conjugated isomorphism $S_n \simeq^* \mathrm{EquivariantWreathPerm}(1, n)$, mapping
$\sigma$ to the wreath permutation sending $\varphi(i) \mapsto \varphi(\sigma(i))$ under the
order isomorphism $\varphi(y) = \mathrm{baseElem}(y^{\mathrm{rev}})$. -/
noncomputable def permMulEquivEquivariantWreathPermOne (n : ℕ) :
    Equiv.Perm (Fin n) ≃* EquivariantWreathPerm 1 n :=
  (MulAut.conj (Fin.revPerm (n := n))).trans (permToEquivariantWreathOne n)

@[simp, grind =] theorem permMulEquivEquivariantWreathPermOne_apply_baseElem (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permMulEquivEquivariantWreathPermOne n σ).1 (WreathElem.baseElem Nat.one_pos j) =
      WreathElem.baseElem Nat.one_pos (σ j.rev).rev := by
  rw [permMulEquivEquivariantWreathPermOne, MulEquiv.trans_apply]
  change (imprimitiveGroupG1MulEquiv 1 n ⟨permLinearEquiv (R := ℂ)
    ((MulAut.conj Fin.revPerm) σ), _⟩).1 (WreathElem.baseElem Nat.one_pos j) = _
  rw [imprimitiveGroupG1MulEquiv_permLinearEquiv]
  simp [MulAut.conj_apply, Fin.revPerm_apply]

/-- Indicator encoding `Bool` as `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFinTwo (b : Bool) : Fin 2 := if b then 1 else 0

private lemma boolToFinTwo_xor (a b : Bool) :
    boolToFinTwo (xor a b) = boolToFinTwo a + boolToFinTwo b := by cases a <;> cases b <;> rfl

private lemma primRootUnits_two_eq_neg_one : (primRootUnits 2 : ℂˣ) = -1 := by
  apply Units.ext; rw [val_primRootUnits]
  exact (sq_eq_one_iff.mp (isPrimitiveRoot_primRootComplex (by decide)).pow_eq_one).resolve_left
    ((isPrimitiveRoot_primRootComplex (by decide)).ne_one (by decide))

private lemma neg_one_pow_succ_finTwo (u : Fin 2) :
    (-1 : ℂ) ^ (u + 1).val = -((-1 : ℂ) ^ u.val) := by fin_cases u <;> norm_num

private lemma finTwo_add_cancel (e : Fin 2) (b : Bool) :
    (e + boolToFinTwo b) + boolToFinTwo b = e := by cases b <;> fin_cases e <;> rfl

/-- Embed `SignedPerm n` into `EquivariantWreathPerm 2 n`. -/
noncomputable def signedPermToWreath (n : ℕ) (a : SignedPerm n) : EquivariantWreathPerm 2 n :=
  ⟨{ toFun := fun z ↦ WreathElem.mk (z.expOf + boolToFinTwo (a.sign z.coordOf)) (a.perm z.coordOf)
     invFun := fun z ↦
       WreathElem.mk (z.expOf + boolToFinTwo (a⁻¹.sign z.coordOf)) (a⁻¹.perm z.coordOf)
     left_inv := fun z ↦ by
       simp only [SignedPerm.inv_perm, SignedPerm.inv_sign, Equiv.Perm.inv_def,
         a.perm.symm_apply_apply, WreathElem.expOf_mk (by decide : 0 < 2),
         WreathElem.coordOf_mk (by decide : 0 < 2), finTwo_add_cancel]
       exact WreathElem.mk_expOf_coordOf (by decide : 0 < 2) z
     right_inv := fun z ↦ by
       simp only [SignedPerm.inv_perm, SignedPerm.inv_sign, Equiv.Perm.inv_def,
         a.perm.apply_symm_apply, WreathElem.expOf_mk (by decide : 0 < 2),
         WreathElem.coordOf_mk (by decide : 0 < 2), finTwo_add_cancel]
       exact WreathElem.mk_expOf_coordOf (by decide : 0 < 2) z },
   fun z z' hz' ↦ by
     have hcoord : z'.coordOf = z.coordOf := by
       have hnorm : ‖(z' : ℂ)‖ = ‖(z : ℂ)‖ := by
         rw [hz', norm_mul, norm_primRootUnits_coe 2 (by decide), one_mul]
       rw [WreathElem.norm_val_eq, WreathElem.norm_val_eq] at hnorm
       exact Fin.ext (by exact_mod_cast add_right_cancel hnorm)
     have h2 : (primRootUnits 2 : ℂ) = -1 := congrArg Units.val primRootUnits_two_eq_neg_one
     have hpow : (-1 : ℂ) ^ z'.expOf.val = (-1 : ℂ) ^ (z.expOf.val + 1) := by
       have hne : ((z.coordOf.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero z.coordOf.val
       apply mul_right_cancel₀ hne
       have hz_val : (-1 : ℂ) ^ z.expOf.val * ((z.coordOf.val : ℂ) + 1) = (z : ℂ) := by
         have h := WreathElem.wreathBaseElem_expOf_coordOf z
         rw [wreathBaseElem_def, h2] at h; exact h
       have hz'_val : (-1 : ℂ) ^ z'.expOf.val * ((z.coordOf.val : ℂ) + 1) = (z' : ℂ) := by
         have h := WreathElem.wreathBaseElem_expOf_coordOf z'
         rw [wreathBaseElem_def, h2, hcoord] at h; exact h
       rw [hz'_val, hz', h2, ← hz_val, pow_succ']; ring
     have hc : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u ↦ by fin_cases u <;> simp
     have hexp : z'.expOf = z.expOf + 1 := by
       rcases hc z.expOf with h0 | h1 <;> rcases hc z'.expOf with h0' | h1'
       · rw [h0, h0'] at hpow; norm_num at hpow
       · rw [h0, h1']; rfl
       · rw [h1, h0']; rfl
       · rw [h1, h1'] at hpow; norm_num at hpow
     have hs : (z.expOf + 1 + boolToFinTwo (a.sign z.coordOf)).val =
         (z.expOf + boolToFinTwo (a.sign z.coordOf) + 1).val := by
       cases a.sign z.coordOf <;> rcases hc z.expOf with h0 | h0 <;> simp [h0, boolToFinTwo]
     simp only [Equiv.coe_fn_mk, hcoord, hexp, WreathElem.val_mk, wreathBaseElem_def, h2, hs]
     rw [neg_one_pow_succ_finTwo]; ring⟩

/-- Group isomorphism $B_n \simeq^* \mathrm{EquivariantWreathPerm}(2, n)$ identifying signed
permutations with equivariant wreath permutations of `WreathElem 2 n`. -/
noncomputable def signedPermMulEquivEquivariantWreathPermTwo (n : ℕ) :
    SignedPerm n ≃* EquivariantWreathPerm 2 n :=
  MulEquiv.ofBijective
    ({ toFun := signedPermToWreath n
       map_one' := wreathPerm_eq_of_eqOn_base (by decide : 0 < 2) fun j ↦ by
         simp [signedPermToWreath, boolToFinTwo, WreathElem.baseElem_def]
       map_mul' := fun a b ↦ wreathPerm_eq_of_eqOn_base (by decide : 0 < 2) fun j ↦ by
         simp only [signedPermToWreath, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.coe_fn_mk,
           SignedPerm.mul_perm, SignedPerm.mul_sign, boolToFinTwo_xor,
           WreathElem.coordOf_baseElem, WreathElem.expOf_baseElem,
           WreathElem.coordOf_mk (by decide : 0 < 2), WreathElem.expOf_mk (by decide : 0 < 2)]
         congr 1; cases a.sign (b.perm j) <;> cases b.sign j <;> rfl } :
      SignedPerm n →* EquivariantWreathPerm 2 n)
    ⟨fun a b h ↦ SignedPerm.ext
      (Equiv.Perm.ext fun j ↦ by
        have hj := congrArg (fun w : EquivariantWreathPerm 2 n ↦
          (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).coordOf) h
        simpa [signedPermToWreath, WreathElem.coordOf_mk (by decide : 0 < 2)] using hj)
      (funext fun j ↦ by
        have hj := congrArg (fun w : EquivariantWreathPerm 2 n ↦
          (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf) h
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, signedPermToWreath, Equiv.coe_fn_mk,
          WreathElem.expOf_baseElem, WreathElem.coordOf_baseElem,
          WreathElem.expOf_mk (by decide : 0 < 2)] at hj
        cases ha : a.sign j <;> cases hb : b.sign j <;> simp [ha, hb, boolToFinTwo] at hj ⊢),
     fun w ↦ by
       let a : SignedPerm n := ⟨EquivariantWreathPerm.coordPermHom 2 n w,
         fun j ↦ decide ((w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf = 1)⟩
       refine ⟨a, wreathPerm_eq_of_eqOn_base (by decide : 0 < 2) fun j ↦ ?_⟩
       dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, signedPermToWreath, Equiv.coe_fn_mk, a]
       rw [WreathElem.expOf_baseElem, WreathElem.coordOf_baseElem]
       have hexp : ⟨0, by decide⟩ + boolToFinTwo (decide
           ((w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf = 1)) =
           (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf := by
         have hc : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u ↦ by fin_cases u <;> simp
         rcases hc (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf with h0 | h0 <;>
           simp [h0, boolToFinTwo]
       rw [hexp]
       change WreathElem.mk (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).expOf
           (w.1 (WreathElem.baseElem (by decide : 0 < 2) j)).coordOf =
         w.1 (WreathElem.baseElem (by decide : 0 < 2) j)
       exact WreathElem.mk_expOf_coordOf (by decide : 0 < 2) _⟩

@[simp, grind =] theorem signedPermMulEquivEquivariantWreathPermTwo_apply_baseElem (n : ℕ)
    (a : SignedPerm n) (j : Fin n) :
    (signedPermMulEquivEquivariantWreathPermTwo n a).1
        (WreathElem.baseElem (by decide : 0 < 2) j) =
      WreathElem.mk (if a.sign j then 1 else 0) (a.perm j) := by
  change (signedPermToWreath n a).1 (WreathElem.baseElem (by decide : 0 < 2) j) = _
  simp [signedPermToWreath, boolToFinTwo]

end EquivariantWreathPermutations

end Papers.arxiv_2510_03580
