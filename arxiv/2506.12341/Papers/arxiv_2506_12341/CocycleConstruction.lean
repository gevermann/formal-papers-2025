module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.FreeAddMagmaCocycle

import Mathlib.Tactic.Abel

/-!
# Multiplicative Free-Magma Cocycle Construction

Second stage of the recursive cocycle construction on a left brace $H$ with finite abelian
multiplicative group $(H, \times)$ via the free multiplicative magma
$\mathcal{M}_Y = \mathrm{FreeMagma}(\mathrm{Fin}\,s)$: canonical multiplicative projections
$\pi_Y : \mathcal{M}_Y \to H$ and $\pi_Y : \mathcal{S}_Y \to H$, recursive map
$f : \mathcal{M}_Y \times H \to I$, $\alpha$-quasi-linearity in the second variable,
associativity `[2.21]`, and factorization through
$\mathcal{S}_Y = \mathrm{FreeSemigroup}(\mathrm{Fin}\,s)$.

## Main declarations

- `piY`, `piYSemigroup`, `piYSemigroup_toFreeSemigroup`: canonical multiplicative magma and
  semigroup projections into $H$.
- `fMagma`, `fMagmaF`, `fMagma_mul`, `fMagma_zero_mul`, `isAlphaQuasiLinear_fMagma`,
  `fMagma_mul_assoc`: recursive multiplicative cocycle map $f : \mathcal{M}_Y \times H \to I$,
  $\Yleft = 0$ simplification, $\alpha$-quasi-linearity, and associativity `[2.21]`.
- `fSemigroup`, `fSemigroup_zero_right`, `fSemigroup_of`, `fSemigroup_toFreeSemigroup`,
  `fSemigroup_mul`, `isAlphaQuasiLinear_fSemigroup`: factorization through
  $\mathrm{FreeSemigroup}(\mathrm{Fin}\,s)$.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 2.2.2 (`Construction of cocycles`, lines 909–1067):
  - Definition & Remark: `piY`, `fMagma`,
    `fMagmaF`, `fMagma_mul`.
  - Proposition: `isAlphaQuasiLinear_fMagma`,
    `isAlphaQuasiLinear_fSemigroup`.
  - Proposition (`\label{asociativo}`, `[2.21]`) & Corollary:
    `fMagma_mul_assoc`, `piYSemigroup`, `fSemigroup`, `fSemigroup_toFreeSemigroup`,
    `fSemigroup_mul`.
- Section 2.2.3, Remark (`\label{T2, T3 y S cuando Ylef=0}`, lines 1213–1217): `fMagma_zero_mul`.

## Formalization Notes

None.
-/

public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section Helpers

private lemma sigma_zero_left {A : Type*} [LeftBrace A] (b : A) : sigma (0 : A) b = b := by
  rw [LeftBrace.sigma_apply, ← LeftBrace.one_eq_zero, inv_one, LeftBrace.lambda_one_apply]

private lemma sigma_zero_right {A : Type*} [LeftBrace A] (a : A) : sigma a (0 : A) = 0 := by
  rw [LeftBrace.sigma_apply, map_zero]

private lemma sigma_mul {A : Type*} [LeftBrace A] (a b c : A) :
    sigma (a * b) c = sigma b (sigma a c) := by
  rw [LeftBrace.sigma_apply, LeftBrace.sigma_apply, LeftBrace.sigma_apply, mul_inv_rev,
    LeftBrace.lambda_mul_apply]


private lemma add_sigma_symm {A : Type*} [LeftBrace A] (h l : A) :
    h + (sigma h).symm l = h * l := by
  rw [LeftBrace.sigma_symm_apply, ← LeftBrace.mul_eq_add_lambda]

private lemma sigma_sigma_symm_mul {A : Type*} [LeftBrace A] (h l m : A) :
    sigma h ((sigma (h * l)).symm m) = (sigma l).symm m :=
  (sigma l).injective (by rw [← sigma_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

private lemma sigma_symm_mul_add {A : Type*} [LeftBrace A] (h l m : A) :
    (sigma h).symm l + (sigma (h * l)).symm m = (sigma h).symm (l * m) := by
  apply add_left_cancel (a := h)
  rw [← add_assoc, add_sigma_symm, add_sigma_symm, mul_assoc, add_sigma_symm]

private lemma sigma_symm_zero {A : Type*} [LeftBrace A] (h : A) : (sigma h).symm 0 = 0 :=
  (sigma h).injective (by rw [Equiv.apply_symm_apply, sigma_zero_right])

private lemma stdSymmCocycleOn_zero_left {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (0, x) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).1

private lemma stdSymmCocycleOn_zero_right {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x : H) : (stdSymmCocycleOn eAdd hd γ).1.1 (x, 0) = 0 :=
  ((AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).1 x).2

private lemma stdSymmCocycleOn_comm {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x y : H) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (x, y) = (stdSymmCocycleOn eAdd hd γ).1.1 (y, x) :=
  (AddGroup.mem_pointedSymmTwoCochains_iff.mp (stdSymmCocycleOn eAdd hd γ).1.2).2 x y

private lemma stdSymmCocycleOn_cocycle {H I : Type*} [AddCommMonoid H] [AddCommGroup I]
    {n : ℕ} {d : Fin n → ℕ} (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (x y z : H) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (x, y) + (stdSymmCocycleOn eAdd hd γ).1.1 (x + y, z) =
      (stdSymmCocycleOn eAdd hd γ).1.1 (y, z) + (stdSymmCocycleOn eAdd hd γ).1.1 (x, y + z) := by
  have h := (AddGroup.mem_harrisonTwoCocycles_iff.mp (stdSymmCocycleOn eAdd hd γ).2) x y z
  exact sub_eq_zero.mp (by rw [← neg_zero, ← h]; abel)


private def toListY {α : Type*} : FreeMagma α → List α
  | .of x => [x]
  | .mul x y => toListY x ++ toListY y


private lemma toFreeSemigroup_toList {α : Type*} (w : FreeMagma α) :
    (FreeMagma.toFreeSemigroup w).head :: (FreeMagma.toFreeSemigroup w).tail = toListY w := by
  induction w with
  | ih1 _ => rfl
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change (FreeMagma.toFreeSemigroup w₁ * FreeMagma.toFreeSemigroup w₂).head ::
      (FreeMagma.toFreeSemigroup w₁ * FreeMagma.toFreeSemigroup w₂).tail =
      toListY w₁ ++ toListY w₂
    rw [FreeSemigroup.head_mul, FreeSemigroup.tail_mul, ← List.cons_append, ih₁, ih₂]

end Helpers

section MagmaProjections

/-- Canonical multiplicative magma homomorphism $\pi_Y : \mathrm{FreeMagma}(\mathrm{Fin}\,s) \to H$
sending generator $j$ to $a_j = \mathrm{mulBasis}\;e_{\mathrm{mul}}\;j$. -/
def piY {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) : FreeMagma (Fin s) →ₙ* H :=
  FreeMagma.lift (mulBasis eMul)

/-- Definitional equality for `piY`. -/
theorem piY_def {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) :
    piY eMul = FreeMagma.lift (mulBasis eMul) := by rfl

@[simp, grind =]
theorem piY_of {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (j : Fin s) :
    piY eMul (FreeMagma.of j) = mulBasis eMul j := by rfl

/-- Canonical multiplicative semigroup homomorphism $\pi_Y :
\mathrm{FreeSemigroup}(\mathrm{Fin}\,s) \to H$ sending generator $j$ to $a_j$. -/
def piYSemigroup {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) : FreeSemigroup (Fin s) →ₙ* H :=
  FreeSemigroup.lift (mulBasis eMul)

/-- Definitional equality for `piYSemigroup`. -/
theorem piYSemigroup_def {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) :
    piYSemigroup eMul = FreeSemigroup.lift (mulBasis eMul) := by rfl

@[simp, grind =]
theorem piYSemigroup_of {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (j : Fin s) :
    piYSemigroup eMul (FreeSemigroup.of j) = mulBasis eMul j := by rfl

@[simp, grind =]
theorem piYSemigroup_toFreeSemigroup {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (w : FreeMagma (Fin s)) :
    piYSemigroup eMul (FreeMagma.toFreeSemigroup w) = piY eMul w := by
  induction w with
  | ih1 _ => rfl
  | ih2 _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂, map_mul]


private lemma toListY_map_prod_eq_piY {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (w : FreeMagma (Fin s)) :
    ((toListY w).map (mulBasis eMul)).prod = piY eMul w := by
  induction w with
  | ih1 j => exact mul_one (mulBasis eMul j)
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change ((toListY w₁ ++ toListY w₂).map (mulBasis eMul)).prod = piY eMul (w₁ * w₂)
    rw [List.map_append, List.prod_append, ih₁, ih₂, map_mul]

private lemma piYSemigroup_eq_map_prod {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (w : FreeSemigroup (Fin s)) :
    piYSemigroup eMul w = ((w.head :: w.tail).map (mulBasis eMul)).prod := by
  rcases w with ⟨hd_w, tl_w⟩
  induction tl_w generalizing hd_w with
  | nil =>
    change piYSemigroup eMul (FreeSemigroup.of hd_w) = mulBasis eMul hd_w * 1
    rw [piYSemigroup_of, mul_one]
  | cons x xs ih =>
    have hm : (⟨hd_w, x :: xs⟩ : FreeSemigroup (Fin s)) = FreeSemigroup.of hd_w * ⟨x, xs⟩ := rfl
    rw [hm, map_mul, piYSemigroup_of, ih x]; rfl

end MagmaProjections

section FreeMagmaDefs

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}


/-- Recursive map $f : \mathrm{FreeMagma}(\mathrm{Fin}\,s) \to H \to I$ constructed from
`f1Induced` along multiplicative trees. -/
def fMagma (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) : FreeMagma (Fin s) → H → I
  | .of j, m => f1Induced eAdd hd eMul γ f11 j m
  | .mul w₁ w₂, m =>
    let h := piY eMul w₁
    let l := piY eMul w₂
    fMagma bd yl eAdd hd eMul γ f11 w₂ (sigma h m) +
      bd l (fMagma bd yl eAdd hd eMul γ f11 w₁ m) +
      yl (bd l (fMagma bd yl eAdd hd eMul γ f11 w₁ ((sigma h).symm l))) (sigma (h * l) m) -
      yl (bd (h * l) ((stdSymmCocycleOn eAdd hd γ).1.1 (h, (sigma h).symm l))) (sigma (h * l) m)

/-- Definitional equality for `fMagma` on generators. -/
theorem fMagma_def (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 (FreeMagma.of j) m = f1Induced eAdd hd eMul γ f11 j m := by rfl

@[simp, grind =]
theorem fMagma_of (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 (FreeMagma.of j) m = f1Induced eAdd hd eMul γ f11 j m := by rfl

/-- Binary step map $F : \mathcal{M}_Y \to \mathcal{M}_Y \to H \to I$ accompanying `fMagma`. -/
def fMagmaF (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w₁ w₂ : FreeMagma (Fin s)) (m : H) : I :=
  fMagma bd yl eAdd hd eMul γ f11 (w₁ * w₂) m

/-- Definitional equality for `fMagmaF`. -/
theorem fMagmaF_def (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w₁ w₂ : FreeMagma (Fin s)) :
    fMagmaF bd yl eAdd hd eMul γ f11 w₁ w₂ =
      fun m ↦ fMagma bd yl eAdd hd eMul γ f11 (w₁ * w₂) m := by rfl

@[simp, grind =]
theorem fMagmaF_apply (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w₁ w₂ : FreeMagma (Fin s)) (m : H) :
    fMagmaF bd yl eAdd hd eMul γ f11 w₁ w₂ m =
      fMagma bd yl eAdd hd eMul γ f11 w₂ (sigma (piY eMul w₁) m) +
        bd (piY eMul w₂) (fMagma bd yl eAdd hd eMul γ f11 w₁ m) +
        yl (bd (piY eMul w₂)
            (fMagma bd yl eAdd hd eMul γ f11 w₁ ((sigma (piY eMul w₁)).symm (piY eMul w₂))))
          (sigma (piY eMul w₁ * piY eMul w₂) m) -
        yl (bd (piY eMul w₁ * piY eMul w₂)
            ((stdSymmCocycleOn eAdd hd γ).1.1
              (piY eMul w₁, (sigma (piY eMul w₁)).symm (piY eMul w₂))))
          (sigma (piY eMul w₁ * piY eMul w₂) m) := by rfl

/-- Multiplicative recursion identity for `fMagma`. -/
@[simp, grind =]
theorem fMagma_mul (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w₁ w₂ : FreeMagma (Fin s)) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 (w₁ * w₂) m =
      fMagma bd yl eAdd hd eMul γ f11 w₂ (sigma (piY eMul w₁) m) +
        bd (piY eMul w₂) (fMagma bd yl eAdd hd eMul γ f11 w₁ m) +
        yl (bd (piY eMul w₂)
            (fMagma bd yl eAdd hd eMul γ f11 w₁ ((sigma (piY eMul w₁)).symm (piY eMul w₂))))
          (sigma (piY eMul w₁ * piY eMul w₂) m) -
        yl (bd (piY eMul w₁ * piY eMul w₂)
            ((stdSymmCocycleOn eAdd hd γ).1.1
              (piY eMul w₁, (sigma (piY eMul w₁)).symm (piY eMul w₂))))
          (sigma (piY eMul w₁ * piY eMul w₂) m) := by rfl

/-- Remark `\label{T2, T3 y S cuando Ylef=0}` (recursive step for $f$): when $\Yleft = 0$, the
multiplicative recursion for `fMagma` simplifies to
$f(w_1 \times w_2, m) = f(w_2, w_1 \cdot m) + w_2 \blackdiamond f(w_1, m)$. -/
theorem fMagma_zero_mul (bd : H → I → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w₁ w₂ : FreeMagma (Fin s)) (m : H) :
    fMagma bd 0 eAdd hd eMul γ f11 (w₁ * w₂) m =
      fMagma bd 0 eAdd hd eMul γ f11 w₂ (sigma (piY eMul w₁) m) +
        bd (piY eMul w₂) (fMagma bd 0 eAdd hd eMul γ f11 w₁ m) := by
  rw [fMagma_mul, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, sub_zero]

private def mulCocycleStep (bd : H → I → I) (yl : I → H → I) (α : H × H → I)
    (h l : H) (gh gl : H → I) (x : H) : I :=
  gl (sigma h x) + bd l (gh x) +
    yl (bd l (gh ((sigma h).symm l))) (sigma (h * l) x) -
    yl (bd (h * l) (α (h, (sigma h).symm l))) (sigma (h * l) x)

private def fList (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) : List (Fin s) → H → I
  | [], _ => 0
  | j :: l, m =>
    mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1
      (mulBasis eMul j) ((l.map (mulBasis eMul)).prod)
      (f1Induced eAdd hd eMul γ f11 j) (fList bd yl eAdd hd eMul γ f11 l) m

/-- Induced map $f : \mathrm{FreeSemigroup}(\mathrm{Fin}\,s) \to H \to I$ factoring `fMagma`
through $\mathcal{S}_Y = \mathrm{FreeSemigroup}(\mathrm{Fin}\,s)$. -/
def fSemigroup (bd : H → I → I) (yl : I → H → I) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w : FreeSemigroup (Fin s)) (m : H) : I :=
  fList bd yl eAdd hd eMul γ f11 (w.head :: w.tail) m

end FreeMagmaDefs

section ActionTheorems

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable (hAct : LeftBrace.IsExtensionAction H I bd yl)
variable {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}
include hAct


private def IsQuasiLinearAt (α : H × H → I) (h : H) (g : H → I) : Prop :=
  ∀ l m : H, g (l + m) = g l + g m + α (sigma h l, sigma h m) - bd h (α (l, m))

private lemma isQuasiLinearAt_zero_zero (α : H × H → I) :
    IsQuasiLinearAt (bd := bd) α 0 (fun _ ↦ 0) := fun l m ↦ by
  rw [sigma_zero_left, sigma_zero_left, hAct.bd_zero_left, zero_add, zero_add, sub_self]


private lemma mulCocycleStep_quasiLinearAt {α : H × H → I} {h l : H} {gh gl : H → I}
    (hgh : IsQuasiLinearAt (bd := bd) α h gh) (hgl : IsQuasiLinearAt (bd := bd) α l gl) :
    IsQuasiLinearAt (bd := bd) α (h * l) (mulCocycleStep bd yl α h l gh gl) := fun m₁ m₂ ↦ by
  dsimp only [mulCocycleStep]
  rw [LeftBrace.sigma_add_right h m₁ m₂, LeftBrace.sigma_add_right (h * l) m₁ m₂,
    hgl (sigma h m₁) (sigma h m₂), hgh m₁ m₂, ← sigma_mul h l m₁, ← sigma_mul h l m₂,
    hAct.bd_sub, hAct.bd_add, hAct.bd_add, ← hAct.bd_mul h l,
    hAct.yl_add_right, hAct.yl_add_right]
  abel

private lemma mulCocycleStep_assoc (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) {h l m : H} {gh gl gm : H → I}
    (hgh : IsQuasiLinearAt (bd := bd) (stdSymmCocycleOn eAdd hd γ).1.1 h gh) (x : H) :
    mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1 (h * l) m
        (mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1 h l gh gl) gm x =
      mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1 h (l * m) gh
        (mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1 l m gl gm) x := by
  let α := (stdSymmCocycleOn eAdd hd γ).1.1
  let u := h * l; let v := l * m; let t := h * l * m
  let hls := (sigma h).symm l; let ums := (sigma u).symm m
  let lms := (sigma l).symm m; let hvs := (sigma h).symm v
  have ht_eq : h * v = t := (mul_assoc h l m).symm
  have hsig_ux : sigma l (sigma h x) = sigma u x := (sigma_mul h l x).symm
  have hsig_tx : sigma m (sigma u x) = sigma t x := (sigma_mul u m x).symm
  have hsig_vx : sigma v (sigma h x) = sigma t x := by rw [← sigma_mul, ht_eq]
  have h1 : sigma h hls = l := Equiv.apply_symm_apply _ _
  have h2 : sigma u ums = m := Equiv.apply_symm_apply _ _
  have h3 : sigma h ums = lms := sigma_sigma_symm_mul h l m
  have h4 : hls + ums = hvs := sigma_symm_mul_add h l m
  have h5 : h + hls = u := add_sigma_symm h l
  dsimp only [mulCocycleStep]
  change gm (sigma u x) +
      bd m (gl (sigma h x) + bd l (gh x) + yl (bd l (gh hls)) (sigma u x) -
        yl (bd u (α (h, hls))) (sigma u x)) +
      yl (bd m (gl (sigma h ums) + bd l (gh ums) + yl (bd l (gh hls)) (sigma u ums) -
        yl (bd u (α (h, hls))) (sigma u ums))) (sigma t x) -
      yl (bd t (α (u, ums))) (sigma t x) =
    (gm (sigma l (sigma h x)) + bd m (gl (sigma h x)) +
        yl (bd m (gl lms)) (sigma v (sigma h x)) -
        yl (bd v (α (l, lms))) (sigma v (sigma h x))) +
      bd v (gh x) + yl (bd v (gh hvs)) (sigma (h * v) x) -
      yl (bd (h * v) (α (h, hvs))) (sigma (h * v) x)
  rw [hsig_ux, hsig_vx, ht_eq, h2, h3]
  have hgh_hv : gh hvs = gh hls + gh ums + α (l, lms) - bd h (α (hls, ums)) := by
    rw [← h4, hgh hls ums, h1, h3]
  have hbd_hv : bd v (gh hvs) =
      bd m (bd l (gh hls)) + bd m (bd l (gh ums)) + bd v (α (l, lms)) -
        bd t (α (hls, ums)) := by
    rw [hgh_hv, hAct.bd_sub, hAct.bd_add, hAct.bd_add, ← hAct.bd_mul l m, ← hAct.bd_mul l m,
      ← hAct.bd_mul h v, ht_eq]
  have hyl_hv : yl (bd v (gh hvs)) (sigma t x) =
      yl (bd m (bd l (gh hls))) (sigma t x) + yl (bd m (bd l (gh ums))) (sigma t x) +
        yl (bd v (α (l, lms))) (sigma t x) - yl (bd t (α (hls, ums))) (sigma t x) := by
    rw [hbd_hv, hAct.yl_sub_left, hAct.yl_add_left, hAct.yl_add_left]
  have hcompat_f : yl (bd m (bd l (gh hls))) (sigma t x) =
      bd m (yl (bd l (gh hls)) (sigma u x)) +
        yl (bd m (yl (bd l (gh hls)) m)) (sigma t x) := by
    simpa only [hsig_tx] using hAct.yl_bd_sigma m (sigma u x) (bd l (gh hls))
  have hcompat_α : yl (bd t (α (h, hls))) (sigma t x) =
      bd m (yl (bd u (α (h, hls))) (sigma u x)) +
        yl (bd m (yl (bd u (α (h, hls))) m)) (sigma t x) := by
    have hmu : bd m (bd u (α (h, hls))) = bd t (α (h, hls)) := (hAct.bd_mul u m _).symm
    rw [← hmu]
    simpa only [hsig_tx] using hAct.yl_bd_sigma m (sigma u x) (bd u (α (h, hls)))
  have hcoc_α : yl (bd t (α (h, hls))) (sigma t x) + yl (bd t (α (u, ums))) (sigma t x) =
      yl (bd t (α (hls, ums))) (sigma t x) + yl (bd t (α (h, hvs))) (sigma t x) := by
    have hc := stdSymmCocycleOn_cocycle eAdd hd γ h hls ums
    rw [h5, h4] at hc
    simpa only [hAct.bd_add, hAct.yl_add_left, α] using
      congrArg (fun z ↦ yl (bd t z) (sigma t x)) hc
  have hα_eq : bd m (yl (bd u (α (h, hls))) (sigma u x)) +
        yl (bd m (yl (bd u (α (h, hls))) m)) (sigma t x) + yl (bd t (α (u, ums))) (sigma t x) =
      yl (bd t (α (hls, ums))) (sigma t x) + yl (bd t (α (h, hvs))) (sigma t x) := by
    rw [← hcompat_α, hcoc_α]
  rw [hyl_hv, hcompat_f, hAct.bd_sub, hAct.bd_add, hAct.bd_add, hAct.bd_sub, hAct.bd_add,
    hAct.bd_add, hAct.yl_sub_left, hAct.yl_add_left, hAct.yl_add_left, ← hAct.bd_mul l m (gh x),
    show l * m = v from rfl]
  exact sub_eq_zero.mp (by rw [← neg_zero, ← sub_eq_zero.mpr hα_eq]; abel)

private lemma fList_zero_right (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) :
    ∀ l : List (Fin s), fList bd yl eAdd hd eMul γ f11 l 0 = 0
  | [] => rfl
  | j :: l => by
    dsimp only [fList, mulCocycleStep]
    rw [sigma_zero_right, sigma_zero_right, fList_zero_right eAdd hd eMul γ f11 l,
      f1Induced_zero, hAct.bd_zero_right, hAct.yl_zero_right, hAct.yl_zero_right]
    abel

private lemma fList_singleton (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (m : H) :
    fList bd yl eAdd hd eMul γ f11 [j] m = f1Induced eAdd hd eMul γ f11 j m := by
  dsimp only [fList, mulCocycleStep]
  rw [List.map_nil, List.prod_nil, LeftBrace.one_eq_zero, sigma_symm_zero, f1Induced_zero,
    stdSymmCocycleOn_zero_right, hAct.bd_zero_left, hAct.bd_zero_right, hAct.bd_zero_right,
    hAct.yl_zero_left]
  abel

/-- Right-zero normalization of `fSemigroup`. -/
theorem fSemigroup_zero_right (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (w : FreeSemigroup (Fin s)) :
    fSemigroup bd yl eAdd hd eMul γ f11 w 0 = 0 :=
  fList_zero_right hAct eAdd hd eMul γ f11 _

/-- Evaluation of `fSemigroup` on a single generator `FreeSemigroup.of j`. -/
theorem fSemigroup_of (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (γ : Fin n → I) (f11 : Fin s → Fin n → I) (j : Fin s) (m : H) :
    fSemigroup bd yl eAdd hd eMul γ f11 (FreeSemigroup.of j) m =
      f1Induced eAdd hd eMul γ f11 j m :=
  fList_singleton hAct eAdd hd eMul γ f11 j m

section UnderPeriodCond

variable (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
variable (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
variable {γ : Fin n → I} {f11 : Fin s → Fin n → I}
variable (hT1 : ∀ (j : Fin s) (i : Fin n),
  d i • f11 j i + ∑ k ∈ Finset.Ico 1 (d i),
    (stdSymmCocycleOn eAdd hd γ).1.1
      (sigma (mulBasis eMul j) (addBasis eAdd i),
        k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
    bd (mulBasis eMul j) (γ i) = 0)
include hT1


/-- Proposition `\label{quasi linear invariate por times}`: under `[2.19]`, `fMagma` is
$\alpha$-quasi-linear in the second variable at every word
$w \in \mathrm{FreeMagma}(\mathrm{Fin}\,s)$. -/
theorem isAlphaQuasiLinear_fMagma (w : FreeMagma (Fin s)) (l m : H) :
    fMagma bd yl eAdd hd eMul γ f11 w (l + m) =
      fMagma bd yl eAdd hd eMul γ f11 w l + fMagma bd yl eAdd hd eMul γ f11 w m +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (piY eMul w) l, sigma (piY eMul w) m) -
        bd (piY eMul w) ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m)) := by
  revert l m
  change IsQuasiLinearAt (bd := bd) (stdSymmCocycleOn eAdd hd γ).1.1 (piY eMul w)
    (fMagma bd yl eAdd hd eMul γ f11 w)
  induction w with
  | ih1 j => exact isAlphaQuasiLinear_f1Induced hAct eAdd hd eMul hT1 j
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [map_mul]; exact mulCocycleStep_quasiLinearAt hAct ih₁ ih₂

/-- Proposition `\label{asociativo}` (`[2.21]`): under `[2.19]`, `fMagma` is associative in its
first variable (`f((w₁ * w₂) * w₃, m) = f(w₁ * (w₂ * w₃), m)`). -/
theorem fMagma_mul_assoc (w₁ w₂ w₃ : FreeMagma (Fin s)) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 (w₁ * w₂ * w₃) m =
      fMagma bd yl eAdd hd eMul γ f11 (w₁ * (w₂ * w₃)) m :=
  mulCocycleStep_assoc hAct eAdd hd γ (isAlphaQuasiLinear_fMagma hAct eAdd hd eMul hT1 w₁) m

private lemma fList_quasiLinearAt :
    ∀ l : List (Fin s),
      IsQuasiLinearAt (bd := bd) (stdSymmCocycleOn eAdd hd γ).1.1 ((l.map (mulBasis eMul)).prod)
        (fList bd yl eAdd hd eMul γ f11 l)
  | [] => by
    rw [List.map_nil, List.prod_nil, LeftBrace.one_eq_zero]
    exact isQuasiLinearAt_zero_zero hAct _
  | j :: l => by
    rw [List.map_cons, List.prod_cons]
    exact mulCocycleStep_quasiLinearAt hAct
      (isAlphaQuasiLinear_f1Induced hAct eAdd hd eMul hT1 j)
      (fList_quasiLinearAt l)

private lemma fList_append (l₁ l₂ : List (Fin s)) (m : H) :
    fList bd yl eAdd hd eMul γ f11 (l₁ ++ l₂) m =
      mulCocycleStep bd yl (stdSymmCocycleOn eAdd hd γ).1.1
        ((l₁.map (mulBasis eMul)).prod) ((l₂.map (mulBasis eMul)).prod)
        (fList bd yl eAdd hd eMul γ f11 l₁) (fList bd yl eAdd hd eMul γ f11 l₂) m := by
  induction l₁ generalizing m with
  | nil =>
    dsimp only [List.nil_append, fList, mulCocycleStep]
    rw [List.map_nil, List.prod_nil, one_mul, LeftBrace.one_eq_zero, sigma_zero_left,
      stdSymmCocycleOn_zero_left, hAct.bd_zero_right, hAct.yl_zero_left]
    abel
  | cons j l₁ ih =>
    simp only [List.cons_append, List.map_cons, List.prod_cons, fList]
    rw [funext ih, List.map_append, List.prod_append,
      ← mulCocycleStep_assoc hAct eAdd hd γ
        (isAlphaQuasiLinear_f1Induced hAct eAdd hd eMul hT1 j)]

private lemma fMagma_eq_fList_toListY (w : FreeMagma (Fin s)) (m : H) :
    fMagma bd yl eAdd hd eMul γ f11 w m = fList bd yl eAdd hd eMul γ f11 (toListY w) m := by
  induction w generalizing m with
  | ih1 j => exact (fList_singleton hAct eAdd hd eMul γ f11 j m).symm
  | ih2 w₁ w₂ ih₁ ih₂ =>
    change fMagma bd yl eAdd hd eMul γ f11 (w₁ * w₂) m =
      fList bd yl eAdd hd eMul γ f11 (toListY w₁ ++ toListY w₂) m
    rw [fMagma_mul, fList_append hAct eAdd hd eMul hT1,
      toListY_map_prod_eq_piY, toListY_map_prod_eq_piY, ← funext ih₁, ← funext ih₂]
    rfl

/-- Corollary `\label{coro asociativo}`: under `[2.19]`, `fSemigroup` factors `fMagma` through
`FreeMagma.toFreeSemigroup`. -/
theorem fSemigroup_toFreeSemigroup (w : FreeMagma (Fin s)) (m : H) :
    fSemigroup bd yl eAdd hd eMul γ f11 (FreeMagma.toFreeSemigroup w) m =
      fMagma bd yl eAdd hd eMul γ f11 w m := by
  rw [fSemigroup, toFreeSemigroup_toList, fMagma_eq_fList_toListY hAct eAdd hd eMul hT1]

/-- Multiplicative step identity for `fSemigroup` under `[2.19]`. -/
theorem fSemigroup_mul (w₁ w₂ : FreeSemigroup (Fin s)) (m : H) :
    fSemigroup bd yl eAdd hd eMul γ f11 (w₁ * w₂) m =
      fSemigroup bd yl eAdd hd eMul γ f11 w₂ (sigma (piYSemigroup eMul w₁) m) +
        bd (piYSemigroup eMul w₂) (fSemigroup bd yl eAdd hd eMul γ f11 w₁ m) +
        yl (bd (piYSemigroup eMul w₂)
            (fSemigroup bd yl eAdd hd eMul γ f11 w₁
              ((sigma (piYSemigroup eMul w₁)).symm (piYSemigroup eMul w₂))))
          (sigma (piYSemigroup eMul w₁ * piYSemigroup eMul w₂) m) -
        yl (bd (piYSemigroup eMul w₁ * piYSemigroup eMul w₂)
            ((stdSymmCocycleOn eAdd hd γ).1.1
              (piYSemigroup eMul w₁,
                (sigma (piYSemigroup eMul w₁)).symm (piYSemigroup eMul w₂))))
          (sigma (piYSemigroup eMul w₁ * piYSemigroup eMul w₂) m) := by
  have h1 : (w₁ * w₂).head :: (w₁ * w₂).tail =
      (w₁.head :: w₁.tail) ++ (w₂.head :: w₂.tail) := by
    rw [FreeSemigroup.head_mul, FreeSemigroup.tail_mul, List.cons_append]
  rw [fSemigroup, h1, fList_append hAct eAdd hd eMul hT1,
    ← piYSemigroup_eq_map_prod, ← piYSemigroup_eq_map_prod]; rfl

/-- Under `[2.19]`, `fSemigroup` is $\alpha$-quasi-linear in its second variable. -/
theorem isAlphaQuasiLinear_fSemigroup (w : FreeSemigroup (Fin s)) (l m : H) :
    fSemigroup bd yl eAdd hd eMul γ f11 w (l + m) =
      fSemigroup bd yl eAdd hd eMul γ f11 w l + fSemigroup bd yl eAdd hd eMul γ f11 w m +
        (stdSymmCocycleOn eAdd hd γ).1.1
          (sigma (piYSemigroup eMul w) l, sigma (piYSemigroup eMul w) m) -
        bd (piYSemigroup eMul w) ((stdSymmCocycleOn eAdd hd γ).1.1 (l, m)) := by
  have hql := fList_quasiLinearAt hAct eAdd hd eMul hT1 (w.head :: w.tail) l m
  rwa [← piYSemigroup_eq_map_prod] at hql

end UnderPeriodCond

end ActionTheorems

end Papers.arxiv_2506_12341
