module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_08968.MultiplicativeDerivatives
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# $2^d$-ary Inner Products, Splitting Corollaries, and Positive-Definiteness

Formalization of the middle part of Section 3 ("$2^d$-ary Inner Products and $U^{d,l}$ Norms for
Finite Abelian Groups") of Martin Niepel's *Parseval-type identities for Gowers uniformity norms
in finite abelian groups* (`arXiv:2508.08968v1`): primal and dual $2^d$-ary inner products of
degree $l$, coordinate-wise sesquilinearity, $S_A$ relabeling invariance, low-order and
parallelepiped specializations (Example 3.3, bridged to `AddCommGroup.gowersBoxInner`), Corollary
`\ref{cor:Fsplit}` (i)–(v), the degree-`0` base-case normalization note, and Remark 3.6 under
standard Lean axioms.

## Main declarations

* `cubeInnerProd`, `dualCubeInnerProd`, `dualCubeInnerProd_eq_card_mul_cubeInnerProd`,
  `cubeInnerProd_add_update`, `cubeInnerProd_smul_update`, `cubeInnerProd_perm`,
  `dualCubeInnerProd_perm`: primal and dual $2^d$-ary inner products of degree $l$, coordinate
  sesquilinearity, and $S_A$ permutation invariance.
* `degZeroEquiv`, `parallelepipedEquiv`, `cubeInnerProd_fin_one_zero`,
  `dualCubeInnerProd_fin_one_zero`, `cubeInnerProd_empty_neg_one`, `cubeInnerProd_empty_zero`,
  `cubeInnerProd_fin_one`, `cubeInnerProd_fin_one_eq_gowersBoxInner`,
  `multDeriv_fin_one_eq_iterated`: Example 3.3 specializations and canonical Gowers box bridge.
* `cubeInnerProd_split_expect`, `cubeInnerProd_swap`, `cubeInnerProd_split_cornerDefect`,
  `cubeInnerProd_diag_im_zero`, `cubeInnerProd_diag_re_nonneg`, `cubeInnerProd_diag_eq_zero_iff`,
  `cor_Fsplit_base_normalization_counterexample`, `cubeInnerProd_one_eq_expect_firstOrderDeriv`:
  Corollary 3.5 identities, positive-definiteness, base-case normalization note, and Remark 3.6.

## Source correspondence

* `main.tex` (`\label{sec:norms}`, Section 3):
  * Definition `\ref{def:in_prod}`, eqs. `\eqref{in_prod_G}`, `\eqref{in_prod_hatG}`, and lines
    310–311: `cubeInnerProd`, `dualCubeInnerProd`, `cubeInnerProd_add_update`,
    `cubeInnerProd_smul_update`, `cubeInnerProd_perm`, `dualCubeInnerProd_perm`.
  * Example 3.3: `cubeInnerProd_fin_one_zero`, `dualCubeInnerProd_fin_one_zero`,
    `cubeInnerProd_empty_neg_one`, `cubeInnerProd_empty_zero`, `dualCubeInnerProd_empty_neg_one`,
    `dualCubeInnerProd_empty_zero`, `cubeInnerProd_empty_neg_one_eq_dualCubeInnerProd_empty_zero`,
    `cubeInnerProd_empty_zero_eq_dualCubeInnerProd_empty_neg_one`, `cubeInnerProd_fin_one`,
    `cubeInnerProd_fin_one_eq_gowersBoxInner`, `multDeriv_fin_one_eq_iterated`.
  * Corollary `\ref{cor:Fsplit}` and Remark 3.6: `cubeInnerProd_split_expect`,
    `cubeInnerProd_swap`, `cubeInnerProd_split_cornerDefect`, `cubeInnerProd_pair_self_im_zero`,
    `cubeInnerProd_pair_self_re_nonneg`, `cubeInnerProd_diag_im_zero`,
    `cubeInnerProd_diag_re_nonneg`, `cubeInnerProd_diag_zero_eq_expect_norm_pow`,
    `cubeInnerProd_diag_re_pos_of_ne_zero`, `cubeInnerProd_diag_eq_zero_iff`,
    `cubeInnerProd_one_eq_expect_firstOrderDeriv`.

## Formalization Notes

* In `main.tex` line 453 (proof of Corollary `\ref{cor:Fsplit}(v)` in `arXiv:2508.08968v1`),
  the degree-`0` base identity writes $\langle F \rangle_{A', 0} = \sum_{x \in G} |f(x)|^{2^k}$
  instead of the expectation average $\mathbb{E}_{x \in G} |f(x)|^{2^k}$ required by eq.
  `\eqref{in_prod_G}` when $|G| > 1$ (see `cor_Fsplit_base_normalization_counterexample`). The
  claimed positive-definiteness conclusion holds with the exact expectation formula
  `cubeInnerProd_diag_zero_eq_expect_norm_pow`.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### $2^d$-ary Inner Products and Example 3.3 -/

section InnerProducts

/-- Primal $2^d$-ary inner product of degree $l$ on $G$ (eq. `\eqref{in_prod_G}`):
$\langle F \rangle_{A,l} = \mathbb{E}_{p \in \mathcal{P}^{A,l}(G)} \overline{\Delta}^A_{p}(F)$. -/
noncomputable def cubeInnerProd {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (F : (A → Bool) → G → ℂ) : ℂ :=
  subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p F)

/-- Definitional unfolding of `cubeInnerProd`. -/
theorem cubeInnerProd_def {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd l F = subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p F) := by rfl

/-- Evaluation formula for `cubeInnerProd`. -/
@[simp, grind =] theorem cubeInnerProd_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd l F = subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p F) := by rfl

/-- Dual $2^d$-ary inner product of degree $l$ on $\widehat{G}$ (eq. `\eqref{in_prod_hatG}`):
$\langle \widehat{F} \rangle_{A,l} =
\sum_{P \in \mathcal{P}^{A,l}(\widehat{G})} \overline{\Delta}^A_{P}(\widehat{F})$. -/
noncomputable def dualCubeInnerProd {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) : ℂ :=
  subgroupSum (higherDegreeCube A l (AddChar G ℂ)) (fun P ↦ multDeriv P Fhat)

/-- Definitional unfolding of `dualCubeInnerProd`. -/
theorem dualCubeInnerProd_def {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l Fhat =
      subgroupSum (higherDegreeCube A l (AddChar G ℂ)) (fun P ↦ multDeriv P Fhat) := by rfl

/-- Evaluation formula for `dualCubeInnerProd`. -/
@[simp, grind =] theorem dualCubeInnerProd_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l Fhat =
      subgroupSum (higherDegreeCube A l (AddChar G ℂ)) (fun P ↦ multDeriv P Fhat) := by rfl

/-- Relation between `dualCubeInnerProd` and `cubeInnerProd` on `AddChar G ℂ`. -/
theorem dualCubeInnerProd_eq_card_mul_cubeInnerProd {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l Fhat =
      (Nat.card (higherDegreeCube A l (AddChar G ℂ)) : ℂ) * cubeInnerProd l Fhat := by
  classical
  let _ : Fintype (higherDegreeCube A l (AddChar G ℂ)) := Fintype.ofFinite _
  rw [dualCubeInnerProd_apply, cubeInnerProd_apply, subgroupExpect_eq_inv_card_mul_subgroupSum]
  have hpos : 0 < Nat.card (higherDegreeCube A l (AddChar G ℂ)) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]

/-- Invariance of `cubeInnerProd` under coordinate relabeling `e : A ≃ A'`. -/
theorem cubeInnerProd_perm {A A' G : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [AddCommGroup G] [Finite G]
    (e : A ≃ A') (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A') l (fun ω' ↦ F (ω' ∘ e)) = cubeInnerProd (A := A) l F := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  let _ : Fintype (higherDegreeCube A' l G) := Fintype.ofFinite _
  let eqv : higherDegreeCube A l G ≃ higherDegreeCube A' l G :=
    { toFun := fun p ↦
        ⟨permCubeEquiv e p.1, (permCubeEquiv_mem_higherDegreeCube_iff e l p.1).mpr p.2⟩
      invFun := fun q ↦
        ⟨(permCubeEquiv e).symm q.1,
          (permCubeEquiv_mem_higherDegreeCube_iff e.symm l q.1).mpr q.2⟩
      left_inv := fun p ↦ Subtype.ext ((permCubeEquiv e).symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext ((permCubeEquiv e).apply_symm_apply q.1) }
  rw [cubeInnerProd_apply, cubeInnerProd_apply, subgroupExpect_eq_fintype_expect,
    subgroupExpect_eq_fintype_expect]
  refine (Fintype.expect_equiv eqv _ _ fun p ↦ ?_).symm
  exact (multDeriv_perm e p.1 F).symm

/-- Invariance of `dualCubeInnerProd` under coordinate relabeling `e : A ≃ A'`. -/
theorem dualCubeInnerProd_perm {A A' G : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [AddCommGroup G] [Finite G]
    (e : A ≃ A') (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A') l (fun ω' ↦ Fhat (ω' ∘ e)) =
      dualCubeInnerProd (A := A) l Fhat := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    cubeInnerProd_perm e l Fhat,
    Nat.card_congr (higherDegreeCubeCongr e l (G := AddChar G ℂ)).symm.toEquiv]

section InnerProductAPI

variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]

/-- Translating a `subgroupExpect` by an element of the subgroup leaves it invariant. -/
theorem subgroupExpect_add_mem {α : Type*} [AddCommGroup α] [Finite α]
    (H : AddSubgroup α) {q : α} (hq : q ∈ H) (φ : α → ℂ) :
    subgroupExpect H (fun p ↦ φ (p + q)) = subgroupExpect H φ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [subgroupExpect_eq_fintype_expect, subgroupExpect_eq_fintype_expect]
  exact Fintype.expect_equiv (Equiv.addRight (⟨q, hq⟩ : H)) _ _ (fun _ ↦ rfl)

/-- Shifting `F` by a degree-$l$ cube leaves `cubeInnerProd l F` invariant. -/
theorem cubeInnerProd_shiftCube (l : ℤ) {q : (A → Bool) → G}
    (hq : q ∈ higherDegreeCube A l G) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd l (shiftCube q F) = cubeInnerProd l F := by
  have heq : (fun p : (A → Bool) → G ↦ multDeriv p (shiftCube q F)) =
      fun p ↦ multDeriv (p + q) F := funext fun p ↦ (multDeriv_add_shift p q F).symm
  rw [cubeInnerProd_apply, cubeInnerProd_apply, heq]
  exact subgroupExpect_add_mem (higherDegreeCube A l G) hq (fun p ↦ multDeriv p F)

/-- Congruence for `cubeInnerProd`. -/
theorem cubeInnerProd_congr (l : ℤ) {F₁ F₂ : (A → Bool) → G → ℂ} (h : F₁ = F₂) :
    cubeInnerProd l F₁ = cubeInnerProd l F₂ := by subst h; rfl

/-- `cubeInnerProd` of the all-`1` function cube equals `1`. -/
theorem cubeInnerProd_const_one (l : ℤ) :
    cubeInnerProd (A := A) (G := G) l (fun _ _ ↦ (1 : ℂ)) = 1 := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  simp_rw [multDeriv_const_one]
  exact Fintype.expect_const (1 : ℂ)

/-- `cubeInnerProd` of the zero function cube equals `0`. -/
theorem cubeInnerProd_zero_fn (l : ℤ) :
    cubeInnerProd (A := A) (G := G) l (0 : (A → Bool) → G → ℂ) = 0 := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  simp_rw [multDeriv_zero_fn]; simp

/-- Single-coordinate additivity of `cubeInnerProd`. -/
theorem cubeInnerProd_add_update (l : ℤ) (F : (A → Bool) → G → ℂ) (ω₀ : A → Bool)
    (f₀ f₁ : G → ℂ) :
    cubeInnerProd l (Function.update F ω₀ (f₀ + f₁)) =
      cubeInnerProd l (Function.update F ω₀ f₀) + cubeInnerProd l (Function.update F ω₀ f₁) := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  simp only [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, multDeriv_add_update,
    Finset.expect_add_distrib]

/-- Single-coordinate sesquilinear scalar homogeneity of `cubeInnerProd`: linear on even-weight
vertices and conjugate-linear on odd-weight vertices. -/
theorem cubeInnerProd_smul_update (l : ℤ) (F : (A → Bool) → G → ℂ) (ω₀ : A → Bool) (c : ℂ) :
    cubeInnerProd l (Function.update F ω₀ (c • F ω₀)) =
      signConj (weightOdd ω₀) c * cubeInnerProd l F := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  simp only [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, multDeriv_smul_cube,
    ← Finset.mul_expect]

/-- Single-coordinate additivity of `dualCubeInnerProd`. -/
theorem dualCubeInnerProd_add_update (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ)
    (ω₀ : A → Bool) (g₀ g₁ : AddChar G ℂ → ℂ) :
    dualCubeInnerProd l (Function.update Fhat ω₀ (g₀ + g₁)) =
      dualCubeInnerProd l (Function.update Fhat ω₀ g₀) +
        dualCubeInnerProd l (Function.update Fhat ω₀ g₁) := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    dualCubeInnerProd_eq_card_mul_cubeInnerProd, cubeInnerProd_add_update, mul_add]

/-- Single-coordinate sesquilinear scalar homogeneity of `dualCubeInnerProd`. -/
theorem dualCubeInnerProd_smul_update (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ)
    (ω₀ : A → Bool) (c : ℂ) :
    dualCubeInnerProd l (Function.update Fhat ω₀ (c • Fhat ω₀)) =
      signConj (weightOdd ω₀) c * dualCubeInnerProd l Fhat := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    cubeInnerProd_smul_update]; ring

/-- Conjugation equivariance of `cubeInnerProd`. -/
theorem cubeInnerProd_conj (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd l (fun ω x ↦ starRingEnd ℂ (F ω x)) = starRingEnd ℂ (cubeInnerProd l F) := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, cubeInnerProd_apply, subgroupExpect_eq_fintype_expect,
    subgroupExpect_eq_fintype_expect]
  simp_rw [multDeriv_conj, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

/-- Diagonal scalar homogeneity of `cubeInnerProd` for nonempty `A`. -/
theorem cubeInnerProd_smul_diag [Nonempty A] (l : ℤ) (c : ℂ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd l (fun ω ↦ c • F ω) =
      ((‖c‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) * cubeInnerProd l F := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, cubeInnerProd_apply, subgroupExpect_eq_fintype_expect,
    subgroupExpect_eq_fintype_expect]
  simp_rw [multDeriv_smul_diag, ← Finset.mul_expect]

/-- Multilinear expansion of `cubeInnerProd l (F₀ + F₁)`. -/
theorem cubeInnerProd_add_cubes (l : ℤ) (F₀ F₁ : (A → Bool) → G → ℂ) :
    cubeInnerProd l (F₀ + F₁) =
      ∑ ε : (A → Bool) → Bool, cubeInnerProd l (fun ω ↦ if ε ω then F₁ ω else F₀ ω) := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  simp only [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, multDeriv_add_cubes,
    Finset.expect_sum_comm]

/-- Conjugation equivariance of `dualCubeInnerProd`. -/
theorem dualCubeInnerProd_conj (l : ℤ) (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l (fun ω χ ↦ starRingEnd ℂ (Fhat ω χ)) =
      starRingEnd ℂ (dualCubeInnerProd l Fhat) := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    cubeInnerProd_conj, map_mul, map_natCast]

/-- Diagonal scalar homogeneity of `dualCubeInnerProd` for nonempty `A`. -/
theorem dualCubeInnerProd_smul_diag [Nonempty A] (l : ℤ) (c : ℂ)
    (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l (fun ω ↦ c • Fhat ω) =
      ((‖c‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) * dualCubeInnerProd l Fhat := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    cubeInnerProd_smul_diag]; ring

/-- Multilinear expansion of `dualCubeInnerProd l (Fhat₀ + Fhat₁)`. -/
theorem dualCubeInnerProd_add_cubes (l : ℤ) (Fhat₀ Fhat₁ : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd l (Fhat₀ + Fhat₁) =
      ∑ ε : (A → Bool) → Bool, dualCubeInnerProd l (fun ω ↦ if ε ω then Fhat₁ ω else Fhat₀ ω) := by
  simp_rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, cubeInnerProd_add_cubes, Finset.mul_sum]

end InnerProductAPI

section Example33

/-- Canonical additive isomorphism $G \simeq_+ \mathcal{P}^{A, 0}(G)$ sending $x$ to the constant
cube $(x)_{\omega \in \{0,1\}^A}$. -/
def degZeroEquiv (A G : Type*) [Fintype A] [DecidableEq A] [AddCommGroup G] :
    G ≃+ higherDegreeCube A 0 G where
  toFun x := ⟨fun _ ↦ x, (mem_higherDegreeCube_zero_iff _).mpr ⟨x, rfl⟩⟩
  invFun p := p.1 (fun _ ↦ false)
  left_inv _ := rfl
  right_inv p := Subtype.ext (funext fun ω ↦ by
    obtain ⟨x, hx⟩ := (mem_higherDegreeCube_zero_iff p.1).mp p.2; dsimp only; rw [hx])
  map_add' _ _ := rfl

/-- Evaluation of `degZeroEquiv`. -/
@[simp, grind =] theorem degZeroEquiv_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] (x : G) (ω : A → Bool) :
    (degZeroEquiv A G x : (A → Bool) → G) ω = x := by rfl

/-- Inverse evaluation of `degZeroEquiv`. -/
@[simp, grind =] theorem degZeroEquiv_symm_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] (p : higherDegreeCube A 0 G) :
    (degZeroEquiv A G).symm p = p.1 (fun _ ↦ false) := by rfl

/-- **Example 3.3** (`(d, l) = (1, 0)`): `cubeInnerProd` is the standard Hermitian inner product
on `ℂ^G`. -/
theorem cubeInnerProd_fin_one_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (F : (Fin 1 → Bool) → G → ℂ) :
    cubeInnerProd (A := Fin 1) 0 F =
      𝔼 x : G, F (fun _ ↦ false) x * starRingEnd ℂ (F (fun _ ↦ true) x) := by
  classical
  let _ : Fintype (higherDegreeCube (Fin 1) 0 G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  refine Fintype.expect_equiv (degZeroEquiv (Fin 1) G).symm.toEquiv _ _ fun p ↦ ?_
  have h1 : p.1 (fun _ ↦ true) = p.1 (fun _ ↦ false) :=
    ((higherDegreeCube_fin_one_zero_iff p.1).mp p.2).symm
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun ω ↦ ω 0, invFun := fun b _ ↦ b
      left_inv := fun ω ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
  have hprod := Fintype.prod_equiv e.symm
    (fun b : Bool ↦ signConj (weightOdd (e.symm b)) (F (e.symm b) (p.1 (e.symm b))))
    (fun ω ↦ signConj (weightOdd ω) (F ω (p.1 ω))) (fun _ ↦ rfl)
  rw [multDeriv_apply, ← hprod, Fintype.prod_bool, mul_comm]
  have hwF : weightOdd (e.symm false) = false := by rw [weightOdd_def]; simp [e]
  have hwT : weightOdd (e.symm true) = true := by rw [weightOdd_def]; simp [e]
  have heF : e.symm false = fun _ ↦ false := rfl
  have heT : e.symm true = fun _ ↦ true := rfl
  rw [hwF, hwT, heF, heT, h1, signConj_false, signConj_true]; simp

/-- **Example 3.3** (`(d, l) = (1, 0)` dual): `dualCubeInnerProd` is the standard Hermitian inner
product on `ℂ^{Ĝ}`. -/
theorem dualCubeInnerProd_fin_one_zero {G : Type*} [AddCommGroup G] [Finite G]
    (Fhat : (Fin 1 → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := Fin 1) 0 Fhat =
      ∑ χ : AddChar G ℂ, Fhat (fun _ ↦ false) χ * starRingEnd ℂ (Fhat (fun _ ↦ true) χ) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, cubeInnerProd_fin_one_zero,
    Nat.card_congr (degZeroEquiv (Fin 1) (AddChar G ℂ)).symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Example 3.3** (`(d, l) = (0, -1)`): unary evaluation at `0 : G`. -/
theorem cubeInnerProd_empty_neg_one {A G : Type*} [Fintype A] [DecidableEq A] [IsEmpty A]
    [AddCommGroup G] [Finite G] (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A) (-1) F = F (fun _ ↦ false) 0 := by
  classical
  let _ : Fintype (higherDegreeCube A (-1) G) := Fintype.ofFinite _
  have hsub : Subsingleton (higherDegreeCube A (-1) G) := by
    rw [higherDegreeCube_neg_one]; infer_instance
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, Fintype.expect_eq_sum_div_card,
    Fintype.sum_eq_single (0 : higherDegreeCube A (-1) G)
      (fun x h ↦ absurd (Subsingleton.elim x 0) h),
    Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩,
    Nat.cast_one, div_one, multDeriv_of_isEmpty]; rfl

/-- **Example 3.3** (`(d, l) = (0, 0)`): expectation over `G`. -/
theorem cubeInnerProd_empty_zero {A G : Type*} [Fintype A] [DecidableEq A] [IsEmpty A]
    [AddCommGroup G] [Fintype G] (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A) 0 F = 𝔼 x : G, F (fun _ ↦ false) x := by
  classical
  let _ : Fintype (higherDegreeCube A 0 G) := Fintype.ofFinite _
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  refine (Fintype.expect_equiv (degZeroEquiv A G).toEquiv _ _ fun x ↦ ?_).symm
  rw [multDeriv_of_isEmpty]; rfl

/-- **Example 3.3** (`(d, l) = (0, -1)` dual): evaluation at the trivial character `0`. -/
theorem dualCubeInnerProd_empty_neg_one {A G : Type*} [Fintype A] [DecidableEq A] [IsEmpty A]
    [AddCommGroup G] [Finite G] (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) (-1) Fhat = Fhat (fun _ ↦ false) 0 := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, cubeInnerProd_empty_neg_one]
  have hsub : Subsingleton (higherDegreeCube A (-1) (AddChar G ℂ)) := by
    rw [higherDegreeCube_neg_one]; infer_instance
  rw [Nat.card_unique, Nat.cast_one, one_mul]

/-- **Example 3.3** (`(d, l) = (0, 0)` dual): sum over `AddChar G ℂ`. -/
theorem dualCubeInnerProd_empty_zero {A G : Type*} [Fintype A] [DecidableEq A] [IsEmpty A]
    [AddCommGroup G] [Finite G] (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) 0 Fhat = ∑ χ : AddChar G ℂ, Fhat (fun _ ↦ false) χ := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, cubeInnerProd_empty_zero,
    Nat.card_congr (degZeroEquiv A (AddChar G ℂ)).symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Example 3.3** Fourier identity $\langle f \rangle_{\emptyset, -1} = f(0) =
\sum_{\chi \in \widehat{G}} \widehat{f}(\chi) = \langle \widehat{f} \rangle_{\emptyset, 0}$. -/
theorem cubeInnerProd_empty_neg_one_eq_dualCubeInnerProd_empty_zero {A G : Type*}
    [Fintype A] [DecidableEq A] [IsEmpty A] [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    cubeInnerProd (A := A) (-1) (fun _ ↦ f) =
      dualCubeInnerProd (A := A) 0 (fun _ ↦ fourierCoeff f) := by
  rw [cubeInnerProd_empty_neg_one, dualCubeInnerProd_empty_zero, sum_fourierCoeff_eq_apply_zero]

/-- **Example 3.3** Fourier identity $\langle f \rangle_{\emptyset, 0} = \mathbb{E}_{x \in G} f(x) =
\widehat{f}(0) = \langle \widehat{f} \rangle_{\emptyset, -1}$. -/
theorem cubeInnerProd_empty_zero_eq_dualCubeInnerProd_empty_neg_one {A G : Type*}
    [Fintype A] [DecidableEq A] [IsEmpty A] [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    cubeInnerProd (A := A) 0 (fun _ ↦ f) =
      dualCubeInnerProd (A := A) (-1) (fun _ ↦ fourierCoeff f) := by
  rw [cubeInnerProd_empty_zero, dualCubeInnerProd_empty_neg_one, fourierCoeff_zero_char]

/-- Canonical additive isomorphism $G \times G^A \simeq_+ \mathcal{P}^{A,1}(G)$ sending $(x, h)$
to the parallelepiped $\omega \mapsto x + \sum_{a \in A} \omega_a h_a$. -/
noncomputable def parallelepipedEquiv (A G : Type*) [Fintype A] [DecidableEq A] [AddCommGroup G] :
    G × (A → G) ≃+ higherDegreeCube A 1 G :=
  let φ : G × (A → G) →+ higherDegreeCube A 1 G :=
    { toFun := fun p ↦ ⟨fun ω ↦ p.1 + ∑ a : A, if ω a then p.2 a else 0,
        (mem_higherDegreeCube_one_iff_sum _).mpr ⟨p.1, p.2, fun _ ↦ rfl⟩⟩
      map_zero' := Subtype.ext (funext fun ω ↦ by simp)
      map_add' := fun p q ↦ Subtype.ext (funext fun ω ↦ by
        simp only [AddSubgroup.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        rw [add_add_add_comm, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by cases ω a <;> simp)) }
  AddEquiv.ofBijective φ
    ⟨fun p q hpq ↦ by
      have hfun : ∀ ω : A → Bool, p.1 + ∑ a : A, (if ω a then p.2 a else 0) =
          q.1 + ∑ a : A, (if ω a then q.2 a else 0) :=
        fun ω ↦ congrFun (congrArg Subtype.val hpq) ω
      have hx : p.1 = q.1 := by simpa using hfun (fun _ ↦ false)
      exact Prod.ext hx (funext fun i ↦ by
        have hi := hfun (fun a ↦ decide (a = i)); simpa [hx] using hi),
    fun p ↦ by
      obtain ⟨x, h, hp⟩ := (mem_higherDegreeCube_one_iff_sum p.1).mp p.2
      exact ⟨(x, h), Subtype.ext (funext fun ω ↦ (hp ω).symm)⟩⟩

/-- Evaluation of `parallelepipedEquiv`. -/
@[simp, grind =] theorem parallelepipedEquiv_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] (p : G × (A → G)) (ω : A → Bool) :
    (parallelepipedEquiv A G p : (A → Bool) → G) ω =
      p.1 + ∑ a : A, if ω a then p.2 a else 0 := by rfl

/-- **Example 3.3** (`(d, l) = (A, 1)`): `cubeInnerProd 1 F` as parallelepiped expectation. -/
theorem cubeInnerProd_one_eq_expect {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A) 1 F =
      𝔼 x : G, 𝔼 h : A → G, multDeriv (fun ω ↦ x + ∑ a : A, if ω a then h a else 0) F := by
  classical
  let _ : Fintype (higherDegreeCube A 1 G) := Fintype.ofFinite _
  have heq : 𝔼 p : higherDegreeCube A 1 G, multDeriv p.1 F =
      𝔼 q : G × (A → G), multDeriv (fun ω ↦ q.1 + ∑ a : A, if ω a then q.2 a else 0) F :=
    (Fintype.expect_equiv (parallelepipedEquiv A G).toEquiv
      (fun q : G × (A → G) ↦ multDeriv (fun ω ↦ q.1 + ∑ a : A, if ω a then q.2 a else 0) F)
      (fun p ↦ multDeriv p.1 F)
      fun q ↦ multDeriv_congr fun ω ↦ by simp).symm
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, heq,
    ← Finset.univ_product_univ, Finset.expect_product]

/-- **Example 3.3** (`(d, l) = (d, 1)`): `cubeInnerProd` on `Fin d` as the Gowers $U^d$ inner
product. -/
theorem cubeInnerProd_fin_one {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ)
    (F : (Fin d → Bool) → G → ℂ) :
    cubeInnerProd (A := Fin d) 1 F =
      𝔼 x : G, 𝔼 h : Fin d → G, multDeriv (fun ω ↦ x + ∑ i : Fin d, if ω i then h i else 0) F :=
  cubeInnerProd_one_eq_expect F

/-- Bridge between `fourierCoeff` and `AddChar.charFourierCoeff` in
`PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm`. -/
theorem fourierCoeff_eq_charFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = AddChar.charFourierCoeff f χ := by
  rw [fourierCoeff_apply, AddChar.charFourierCoeff_apply]

private lemma signConj_weightOdd_eq_parityConj {d : ℕ} (ω : Fin d → Bool) (z : ℂ) :
    signConj (weightOdd ω) z = AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) z := by
  have hw : cubeWeight ω = AddCommGroup.cubeWeight ω := by
    rw [cubeWeight_def, AddCommGroup.cubeWeight_def]
  rw [weightOdd_def, hw, AddCommGroup.parityConj_def]
  by_cases he : Even (AddCommGroup.cubeWeight ω)
  · obtain ⟨k, hk⟩ := he
    have hb : Nat.bodd (AddCommGroup.cubeWeight ω) = false := by
      rw [hk, ← two_mul, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]
    have he' : Even (AddCommGroup.cubeWeight ω) := ⟨k, hk⟩
    rw [hb, signConj_false]; simp [he']
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
    have hb : Nat.bodd (AddCommGroup.cubeWeight ω) = true := by
      rw [hk, Nat.bodd_add, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]; rfl
    rw [hb, signConj_true]; simp [he]

/-- **Example 3.3** canonical bridge: for `(d, l) = (d, 1)`, `cubeInnerProd` coincides identically
with the upstream Gowers box inner product `AddCommGroup.gowersBoxInner`. -/
theorem cubeInnerProd_fin_one_eq_gowersBoxInner {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    (F : (Fin d → Bool) → G → ℂ) :
    cubeInnerProd (A := Fin d) 1 F = AddCommGroup.gowersBoxInner F := by
  rw [cubeInnerProd_fin_one, AddCommGroup.gowersBoxInner_def]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h _ ↦ ?_
  rw [multDeriv_apply]
  refine Finset.prod_congr rfl fun ω _ ↦ ?_
  rw [signConj_weightOdd_eq_parityConj, AddCommGroup.cubeShift_def]

/-- First-order discrete derivative contracting the last coordinate of a `(d + 1)`-cube. -/
def sliceFirstOrderDeriv {G : Type*} [Add G] {d : ℕ} (h : G)
    (F : (Fin (d + 1) → Bool) → G → ℂ) : (Fin d → Bool) → G → ℂ :=
  fun ω' ↦ firstOrderDeriv h (F (Fin.snoc ω' false)) (F (Fin.snoc ω' true))

/-- Definitional unfolding of `sliceFirstOrderDeriv`. -/
theorem sliceFirstOrderDeriv_def {G : Type*} [Add G] {d : ℕ} (h : G)
    (F : (Fin (d + 1) → Bool) → G → ℂ) :
    sliceFirstOrderDeriv h F =
      fun ω' ↦ firstOrderDeriv h (F (Fin.snoc ω' false)) (F (Fin.snoc ω' true)) := by rfl

/-- Pointwise evaluation of `sliceFirstOrderDeriv`. -/
@[simp, grind =] theorem sliceFirstOrderDeriv_apply {G : Type*} [Add G] {d : ℕ} (h : G)
    (F : (Fin (d + 1) → Bool) → G → ℂ) (ω' : Fin d → Bool) (x : G) :
    sliceFirstOrderDeriv h F ω' x =
      firstOrderDeriv h (F (Fin.snoc ω' false)) (F (Fin.snoc ω' true)) x := by rfl

/-- $d$-fold composition $\overline{\Delta}^{\{1\}}_{h_1} \cdots \overline{\Delta}^{\{d\}}_{h_d}$
of first-order discrete derivatives. -/
def iteratedFirstOrderDeriv {G : Type*} [Add G] :
    ∀ (d : ℕ), (Fin d → G) → ((Fin d → Bool) → G → ℂ) → G → ℂ
  | 0, _, F => F (fun _ ↦ false)
  | d + 1, h, F =>
      iteratedFirstOrderDeriv d (Fin.init h) (sliceFirstOrderDeriv (h (Fin.last d)) F)

private lemma cubeWeight_fin_snoc {d : ℕ} (ω' : Fin d → Bool) (b : Bool) :
    cubeWeight (Fin.snoc ω' b) = cubeWeight ω' + if b then 1 else 0 := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum, Fin.sum_univ_castSucc, Fin.snoc_last]
  exact congrArg (· + if b then 1 else 0)
    (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc])

/-- **Example 3.3** (`main.tex` line 331): `multDeriv` at a parallelepiped
$x + \sum_i \omega_i h_i$ equals the $d$-fold iterated first-order multiplicative derivative
evaluated at $x$. -/
theorem multDeriv_fin_one_eq_iterated {G : Type*} [AddCommGroup G] :
    ∀ (d : ℕ) (x : G) (h : Fin d → G) (F : (Fin d → Bool) → G → ℂ),
      multDeriv (fun ω ↦ x + ∑ i : Fin d, if ω i then h i else 0) F =
        iteratedFirstOrderDeriv d h F x
  | 0, _, _, _ => by rw [multDeriv_of_isEmpty]; simp [iteratedFirstOrderDeriv]
  | d + 1, x, h, F => by
      have ih := multDeriv_fin_one_eq_iterated d x (Fin.init h)
        (sliceFirstOrderDeriv (h (Fin.last d)) F)
      change _ = iteratedFirstOrderDeriv d (Fin.init h) (sliceFirstOrderDeriv (h (Fin.last d)) F) x
      rw [← ih, multDeriv_apply, multDeriv_apply]
      let e : (Fin d → Bool) × Bool ≃ (Fin (d + 1) → Bool) :=
        { toFun := fun q ↦ Fin.snoc q.1 q.2, invFun := fun ω ↦ (Fin.init ω, ω (Fin.last d))
          left_inv := fun q ↦ by dsimp only; simp, right_inv := fun ω ↦ Fin.snoc_init_self ω }
      have hprod := Fintype.prod_equiv e
        (fun q ↦ signConj (weightOdd (e q))
          (F (e q) (x + ∑ i : Fin (d + 1), if e q i then h i else 0)))
        (fun ω ↦ signConj (weightOdd ω) (F ω (x + ∑ i : Fin (d + 1), if ω i then h i else 0)))
        (fun _ ↦ rfl)
      rw [← hprod, Fintype.prod_prod_type]
      simp_rw [Fintype.prod_bool]
      rw [Finset.prod_mul_distrib, mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω' _ ↦ ?_
      have heF : e (ω', false) = Fin.snoc ω' false := rfl
      have heT : e (ω', true) = Fin.snoc ω' true := rfl
      have hwF : weightOdd (e (ω', false)) = weightOdd ω' := by
        rw [heF, weightOdd_def, weightOdd_def, cubeWeight_fin_snoc]; rfl
      have hwT : weightOdd (e (ω', true)) = !(weightOdd ω') := by
        rw [heT, weightOdd_def, weightOdd_def, cubeWeight_fin_snoc]; simp [Nat.bodd_succ]
      have hsF : x + ∑ i : Fin (d + 1), (if e (ω', false) i then h i else 0) =
          x + ∑ i : Fin d, if ω' i then Fin.init h i else 0 := by
        rw [heF, Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact congrArg (x + ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [Fin.snoc_castSucc, Fin.init_def])
      have hsT : x + ∑ i : Fin (d + 1), (if e (ω', true) i then h i else 0) =
          (x + ∑ i : Fin d, if ω' i then Fin.init h i else 0) + h (Fin.last d) := by
        rw [heT, Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [↓reduceIte]
        have hsum : (∑ i : Fin d, if Fin.snoc (α := fun _ ↦ Bool) ω' true i.castSucc = true then
              h i.castSucc else 0) = ∑ i : Fin d, if ω' i = true then Fin.init h i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc, Fin.init_def]
        rw [hsum]; abel
      rw [hwF, hwT, hsF, hsT, heF, heT, signConj_not, ← signConj_mul,
        sliceFirstOrderDeriv_apply, firstOrderDeriv_apply]

end Example33

end InnerProducts

/-! ### Corollary 3.5, Positive-Definiteness, and Remark 3.6 -/

section InnerProductProperties

section Cor35

variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]

/-- **Corollary 3.5 (i)** (`cor:Fsplit`): splitting the inner product along coordinate `i`
via averaging over `(l - 1)`-cubes `p'` and first-order discrete derivatives. -/
theorem cubeInnerProd_split_expect (i : A) (l : ℤ)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    cubeInnerProd l (pairFnCube i F₀ F₁) =
      subgroupExpect (higherDegreeCube {a : A // a ≠ i} (l - 1) G) fun p' ↦
        cubeInnerProd l (fun ω' ↦ firstOrderDeriv (p' ω') (F₀ ω') (F₁ ω')) := by
  classical
  let H := higherDegreeCube A l G
  let H₀ := higherDegreeCube {a : A // a ≠ i} l G
  let H' := higherDegreeCube {a : A // a ≠ i} (l - 1) G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let _ : Fintype H' := Fintype.ofFinite H'
  let e : H₀ × H' ≃ H :=
    { toFun := fun q ↦ (higherDegreeCubeDecompEquiv i l).symm
        (⟨q.1.1 + q.2.1, add_mem q.1.2 (higherDegreeCube_mono (by omega) q.2.2)⟩, -q.2)
      invFun := fun p ↦ let d := higherDegreeCubeDecompEquiv i l p
        (⟨d.1.1 + d.2.1, add_mem d.1.2 (higherDegreeCube_mono (by omega) d.2.2)⟩, -d.2)
      left_inv := fun q ↦ by
        ext ω'
        · simp only [AddEquiv.apply_symm_apply, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
            add_neg_cancel_right]
        · simp
      right_inv := fun p ↦ by
        apply (higherDegreeCubeDecompEquiv i l).injective
        rw [(higherDegreeCubeDecompEquiv i l).apply_symm_apply]
        ext ω'
        · simp only [AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, add_neg_cancel_right]
        · simp }
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  have h1 : 𝔼 p : H, multDeriv p.1 (pairFnCube i F₀ F₁) =
      𝔼 q : H₀ × H', multDeriv q.1.1 (fun ω' ↦ firstOrderDeriv (q.2.1 ω') (F₀ ω') (F₁ ω')) := by
    refine (Fintype.expect_equiv e _ _ fun q ↦ ?_).symm
    rw [multDeriv_split_face i]
    have hfalse : faceRestrict i false (e q).1 = q.1.1 := by
      ext ω'
      change ((higherDegreeCubeDecompEquiv i l).symm
        (⟨q.1.1 + q.2.1, add_mem q.1.2 (higherDegreeCube_mono (by omega) q.2.2)⟩,
          -q.2)).1 (faceIncl i false ω') = q.1.1 ω'
      rw [higherDegreeCubeDecompEquiv_symm_apply]; simp
    have htrue : faceRestrict i true (e q).1 = q.1.1 + q.2.1 := by
      ext ω'
      change ((higherDegreeCubeDecompEquiv i l).symm
        (⟨q.1.1 + q.2.1, add_mem q.1.2 (higherDegreeCube_mono (by omega) q.2.2)⟩,
          -q.2)).1 (faceIncl i true ω') = (q.1.1 + q.2.1) ω'
      rw [higherDegreeCubeDecompEquiv_symm_apply]; simp
    have hbd : ∀ ω', -boundaryCoord i (e q).1 ω' = q.2.1 ω' := fun ω' ↦ by
      rw [boundaryCoord_apply]
      have hf := congrFun hfalse ω'; have ht := congrFun htrue ω'
      simp only [faceRestrict_apply, Pi.add_apply] at hf ht; rw [hf, ht]; abel
    rw [hfalse]; exact multDeriv_congr fun ω' ↦ by rw [hbd ω']
  rw [h1, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm,
    subgroupExpect_eq_fintype_expect]
  exact Finset.expect_congr rfl fun p' _ ↦ by
    rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]

/-- **Corollary 3.5 (ii)** (`cor:Fsplit`): Hermitian conjugate symmetry under swapping
`(F₀, F₁)`. -/
theorem cubeInnerProd_swap (i : A) (l : ℤ) (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    cubeInnerProd l (pairFnCube i F₁ F₀) =
      starRingEnd ℂ (cubeInnerProd l (pairFnCube i F₀ F₁)) := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  have hinv : ∀ p : (A → Bool) → G, swapCoordEquiv i (swapCoordEquiv i p) = p := fun p ↦ by
    ext ω; cases hω : ω i
    · have hrec : ω = faceIncl i false (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_lhs => rw [hrec, swapCoordEquiv_faceIncl_false, swapCoordEquiv_faceIncl_true]
      rw [← hrec]
    · have hrec : ω = faceIncl i true (projCompl i ω) :=
        hω ▸ (faceIncl_projCoord_projCompl i ω).symm
      conv_lhs => rw [hrec, swapCoordEquiv_faceIncl_true, swapCoordEquiv_faceIncl_false]
      rw [← hrec]
  let e : higherDegreeCube A l G ≃ higherDegreeCube A l G :=
    { toFun := fun p ↦
        ⟨swapCoordEquiv i p.1, (swapCoordEquiv_mem_higherDegreeCube_iff i l p.1).mpr p.2⟩
      invFun := fun p ↦
        ⟨swapCoordEquiv i p.1, (swapCoordEquiv_mem_higherDegreeCube_iff i l p.1).mpr p.2⟩
      left_inv := fun p ↦ Subtype.ext (hinv p.1), right_inv := fun p ↦ Subtype.ext (hinv p.1) }
  rw [cubeInnerProd_apply, cubeInnerProd_apply, subgroupExpect_eq_fintype_expect,
    subgroupExpect_eq_fintype_expect, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  exact congrArg (· / _) (Fintype.sum_equiv e _ _ fun p ↦ multDeriv_swap_pair i p.1 F₀ F₁)

/-- **Corollary 3.5 (iii)** (`cor:Fsplit`): splitting `cubeInnerProd` via the corner-defect
subgroup $\mathcal{D}_{l-1}\mathcal{P}^{A \setminus \{i\}, l}(G)$. -/
theorem cubeInnerProd_split_cornerDefect (i : A) (l : ℤ)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    cubeInnerProd l (pairFnCube i F₀ F₁) =
      subgroupExpect (cornerDefect {a : A // a ≠ i} (l - 1) l G) fun r ↦
        cubeInnerProd (l - 1) (shiftCube r F₀) *
          starRingEnd ℂ (cubeInnerProd (l - 1) (shiftCube r F₁)) := by
  classical
  let H := higherDegreeCube A l G
  let H₀ := higherDegreeCube {a : A // a ≠ i} (l - 1) G
  let D := cornerDefect {a : A // a ≠ i} (l - 1) l G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let _ : Fintype D := Fintype.ofFinite D
  let eReord : H ≃ D × (H₀ × H₀) := (higherDegreeCubeTripleEquiv i l).toEquiv.trans
    ⟨fun t ↦ (t.2.2, (t.1, t.2.1)), fun u ↦ (u.2.1, u.2.2, u.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have h1 : 𝔼 p : H, multDeriv p.1 (pairFnCube i F₀ F₁) =
      𝔼 u : D × (H₀ × H₀), multDeriv u.2.1.1 (shiftCube u.1.1 F₀) *
        starRingEnd ℂ (multDeriv u.2.2.1 (shiftCube u.1.1 F₁)) :=
    Fintype.expect_equiv eReord _ _ fun p ↦ multDeriv_split_triple i l p F₀ F₁
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, subgroupExpect_eq_fintype_expect,
    h1, ← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]
  dsimp only
  rw [← Fintype.expect_mul_expect, cubeInnerProd_apply, cubeInnerProd_apply,
    subgroupExpect_eq_fintype_expect, subgroupExpect_eq_fintype_expect,
    Fintype.expect_eq_sum_div_card (f := fun r₁ : H₀ ↦
      starRingEnd ℂ (multDeriv r₁.1 (shiftCube r.1 F₁))),
    Fintype.expect_eq_sum_div_card (f := fun r₁ : H₀ ↦ multDeriv r₁.1 (shiftCube r.1 F₁)),
    map_div₀, map_sum, map_natCast]

/-- Real non-negative formula for `cubeInnerProd l (pairFnCube i F' F')`. -/
theorem cubeInnerProd_pair_self_eq_expect_norm_sq (i : A) (l : ℤ)
    (F' : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    ∃ (E : ℝ), 0 ≤ E ∧ cubeInnerProd l (pairFnCube i F' F') = (E : ℂ) := by
  classical
  let D := cornerDefect {a : A // a ≠ i} (l - 1) l G
  let _ : Fintype D := Fintype.ofFinite D
  refine ⟨𝔼 r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F')‖ ^ 2,
    Finset.expect_nonneg fun r _ ↦ sq_nonneg _, ?_⟩
  rw [cubeInnerProd_split_cornerDefect i l F' F', subgroupExpect_eq_fintype_expect,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]
  exact congrArg (· / _) (Finset.sum_congr rfl fun r _ ↦ by
    rw [Complex.mul_conj', Complex.ofReal_pow])

/-- **Corollary 3.5 (iv)** (`cor:Fsplit`): imaginary part of `⟨(F', F')⟩_{A, l}` is `0`. -/
theorem cubeInnerProd_pair_self_im_zero (i : A) (l : ℤ)
    (F' : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    (cubeInnerProd l (pairFnCube i F' F')).im = 0 := by
  obtain ⟨E, _, hE⟩ := cubeInnerProd_pair_self_eq_expect_norm_sq i l F'
  rw [hE, Complex.ofReal_im]

/-- **Corollary 3.5 (iv)** (`cor:Fsplit`): real part of `⟨(F', F')⟩_{A, l}` is non-negative. -/
theorem cubeInnerProd_pair_self_re_nonneg (i : A) (l : ℤ)
    (F' : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    0 ≤ (cubeInnerProd l (pairFnCube i F' F')).re := by
  obtain ⟨E, hEnn, hE⟩ := cubeInnerProd_pair_self_eq_expect_norm_sq i l F'
  rw [hE, Complex.ofReal_re]; exact hEnn

/-- Imaginary part of a diagonal inner product vanishes for nonempty `A`. -/
theorem cubeInnerProd_diag_im_zero [Nonempty A] (l : ℤ) (f : G → ℂ) :
    (cubeInnerProd (A := A) l (fun _ ↦ f)).im = 0 := by
  obtain ⟨i⟩ := ‹Nonempty A›
  rw [← pairFnCube_const i f]
  exact cubeInnerProd_pair_self_im_zero i l _

/-- Real part of a diagonal inner product is non-negative for nonempty `A`. -/
theorem cubeInnerProd_diag_re_nonneg [Nonempty A] (l : ℤ) (f : G → ℂ) :
    0 ≤ (cubeInnerProd (A := A) l (fun _ ↦ f)).re := by
  obtain ⟨i⟩ := ‹Nonempty A›
  rw [← pairFnCube_const i f]
  exact cubeInnerProd_pair_self_re_nonneg i l _

/-- Dual diagonal inner product has zero imaginary part for nonempty `A`. -/
theorem dualCubeInnerProd_diag_im_zero [Nonempty A] (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).im = 0 := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, add_zero,
    cubeInnerProd_diag_im_zero (A := A) (G := AddChar G ℂ) l fhat, mul_zero]

/-- Dual diagonal inner product has non-negative real part for nonempty `A`. -/
theorem dualCubeInnerProd_diag_re_nonneg [Nonempty A] (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    0 ≤ (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re := by
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  exact mul_nonneg (Nat.cast_nonneg _)
    (cubeInnerProd_diag_re_nonneg (A := A) (G := AddChar G ℂ) l fhat)

end Cor35

/-- Exact degree-`0` formula for diagonal cubes (`nonempty A`):
$\langle (f)_\omega \rangle_{A, 0} = \mathbb{E}_{x \in G} |f(x)|^{2^{|A|}}$. -/
theorem cubeInnerProd_diag_zero_eq_expect_norm_pow {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    cubeInnerProd (A := A) 0 (fun _ ↦ f) =
      ((𝔼 x : G, ‖f x‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) := by
  classical
  let _ : Fintype (higherDegreeCube A 0 G) := Fintype.ofFinite _
  let e := degZeroEquiv A G
  have h1 : 𝔼 p : higherDegreeCube A 0 G, multDeriv p.1 (fun _ ↦ f) =
      𝔼 x : G, ((‖f x‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) := by
    refine Fintype.expect_equiv e.symm.toEquiv _ _ fun p ↦ ?_
    obtain ⟨x, hx⟩ := (mem_higherDegreeCube_zero_iff p.1).mp p.2
    have hfx : multDeriv p.1 (fun _ ↦ f) =
        multDeriv p.1 (fun ω ↦ (f (e.symm p)) • (fun _ : G ↦ (1 : ℂ))) :=
      multDeriv_congr fun ω ↦ by simp [e, hx]
    rw [hfx, multDeriv_smul_diag, multDeriv_const_one, mul_one]; rfl
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, h1, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

private theorem cubeInnerProd_diag_re_pos_aux {G : Type*} [AddCommGroup G] [Finite G] :
    ∀ (n : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (f : G → ℂ),
      (n : ℤ) < Fintype.card A → f ≠ 0 → 0 < (cubeInnerProd (A := A) (n : ℤ) (fun _ ↦ f)).re
  | 0, A, _, _, _, f, _, hf => by
      let _ : Fintype G := Fintype.ofFinite G
      rw [Int.ofNat_zero, cubeInnerProd_diag_zero_eq_expect_norm_pow, Complex.ofReal_re,
        Fintype.expect_eq_sum_div_card]
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
      exact div_pos (Finset.sum_pos' (fun x _ ↦ pow_nonneg (norm_nonneg _) _)
        ⟨x₀, Finset.mem_univ x₀, pow_pos (norm_pos_iff.mpr hx₀) _⟩)
        (Nat.cast_pos.mpr Fintype.card_pos)
  | n + 1, A, _, _, _, f, hlt, hf => by
      classical
      obtain ⟨i⟩ := ‹Nonempty A›
      have hcard_lt : (n : ℤ) < Fintype.card {a : A // a ≠ i} := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i); rw [Fintype.card_option] at h; omega
      have hne_sub : Nonempty {a : A // a ≠ i} := by rw [← Fintype.card_pos_iff]; omega
      let D := cornerDefect {a : A // a ≠ i} (((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ) G
      let _ : Fintype D := Fintype.ofFinite D
      have hsplit := cubeInnerProd_split_cornerDefect (A := A) (G := G) i ((n + 1 : ℕ) : ℤ)
        (fun _ ↦ f) (fun _ ↦ f)
      rw [pairFnCube_const] at hsplit
      rw [hsplit, subgroupExpect_eq_fintype_expect, Fintype.expect_eq_sum_div_card,
        div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
      refine mul_pos (Finset.sum_pos' (fun r _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩)
        (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      · rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
      · have hn : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rw [hn, ZeroMemClass.coe_zero, shiftCube_zero, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
        have hih := cubeInnerProd_diag_re_pos_aux n {a : A // a ≠ i} f hcard_lt hf
        have hne : cubeInnerProd (A := {a : A // a ≠ i}) (n : ℤ) (fun _ ↦ f) ≠ 0 := fun hz ↦ by
          rw [hz, Complex.zero_re] at hih; exact lt_irrefl 0 hih
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Corollary 3.5 (v)** (`cor:Fsplit`): positivity of the real part of the diagonal inner
product for $0 \le l < |A|$ and $f \ne 0$. -/
theorem cubeInnerProd_diag_re_pos_of_ne_zero {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    {f : G → ℂ} (hf : f ≠ 0) : 0 < (cubeInnerProd (A := A) l (fun _ ↦ f)).re := by
  lift l to ℕ using hl₀; exact cubeInnerProd_diag_re_pos_aux l A f hl hf

/-- **Corollary 3.5 (v)** (`cor:Fsplit`): positive-definiteness of the diagonal inner product
$\langle (f)_\omega \rangle_{A, l}$ for $0 \le l < |A|$. -/
theorem cubeInnerProd_diag_eq_zero_iff {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) (f : G → ℂ) :
    cubeInnerProd (A := A) l (fun _ ↦ f) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact cubeInnerProd_zero_fn (A := A) (G := G) l⟩
  by_contra hf
  have hpos := cubeInnerProd_diag_re_pos_of_ne_zero (A := A) (G := G) hl₀ hl hf
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Positive-definiteness of `dualCubeInnerProd` for $0 \le l < |A|$ and $\widehat{f} \ne 0$. -/
theorem dualCubeInnerProd_diag_re_pos_of_ne_zero {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    {fhat : AddChar G ℂ → ℂ} (hf : fhat ≠ 0) :
    0 < (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re := by
  classical
  let _ : Fintype (higherDegreeCube A l (AddChar G ℂ)) := Fintype.ofFinite _
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  have hcard : (0 : ℝ) < Nat.card (higherDegreeCube A l (AddChar G ℂ)) := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos hcard
    (cubeInnerProd_diag_re_pos_of_ne_zero (A := A) (G := AddChar G ℂ) hl₀ hl hf)

/-- Positive-definiteness equivalence for `dualCubeInnerProd` when $0 \le l < |A|$. -/
theorem dualCubeInnerProd_diag_eq_zero_iff {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (fhat : AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) l (fun _ ↦ fhat) = 0 ↔ fhat = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h
    rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd,
      show (fun _ : A → Bool ↦ (0 : AddChar G ℂ → ℂ)) = 0 from rfl,
      cubeInnerProd_zero_fn, mul_zero]⟩
  by_contra hf
  have hpos := dualCubeInnerProd_diag_re_pos_of_ne_zero (A := A) (G := G) hl₀ hl hf
  rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Exact degree-`0` formula for dual diagonal cubes (`nonempty A`):
$\langle (\widehat{f})_\omega \rangle_{A, 0} =
\sum_{\chi \in \widehat{G}} |\widehat{f}(\chi)|^{2^{|A|}}$. -/
theorem dualCubeInnerProd_diag_zero_eq_sum_norm_pow {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (fhat : AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) 0 (fun _ ↦ fhat) =
      ((∑ χ : AddChar G ℂ, ‖fhat χ‖ ^ (2 ^ Fintype.card A) : ℝ) : ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd,
    cubeInnerProd_diag_zero_eq_expect_norm_pow (A := A) (G := AddChar G ℂ) fhat,
    Nat.card_congr (degZeroEquiv A (AddChar G ℂ)).symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Source erratum witness (`main.tex` line 453 in `arXiv:2508.08968v1`): the proof of
Corollary `\ref{cor:Fsplit}(v)` writes $\sum_{x \in G} |f(x)|^{2^k}$ instead of the expectation
$\mathbb{E}_{x \in G} |f(x)|^{2^k}$ required by eq. `\eqref{in_prod_G}` when $|G| > 1$. On
$G = \mathbb{Z}/2\mathbb{Z}$, $A = \mathrm{Fin}\,1$, and $f \equiv 1$, the inner product is `1`
whereas the unnormalized sum is `2`. -/
theorem cor_Fsplit_base_normalization_counterexample :
    cubeInnerProd (A := Fin 1) 0 (fun _ ↦ (1 : ZMod 2 → ℂ)) ≠
      ((∑ x : ZMod 2, ‖(1 : ZMod 2 → ℂ) x‖ ^ (2 ^ Fintype.card (Fin 1)) : ℝ) : ℂ) := by
  rw [cubeInnerProd_diag_zero_eq_expect_norm_pow]; norm_num

/-- **Remark 3.6**: recursive identity for degree-`1` diagonal inner products,
$\langle (f)_\omega \rangle_{A, 1} = \mathbb{E}_{h \in G}
\langle (\overline{\Delta}^{\{i\}}_h(f, f))_{\omega'} \rangle_{A \setminus \{i\}, 1}$. -/
theorem cubeInnerProd_one_eq_expect_firstOrderDeriv {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (i : A) (f : G → ℂ) :
    cubeInnerProd (A := A) 1 (fun _ ↦ f) =
      𝔼 h : G, cubeInnerProd (A := {a : A // a ≠ i}) 1 (fun _ ↦ firstOrderDeriv h f f) := by
  classical
  let H' := higherDegreeCube {a : A // a ≠ i} 0 G
  let _ : Fintype H' := Fintype.ofFinite H'
  let e := degZeroEquiv {a : A // a ≠ i} G
  have hsplit := cubeInnerProd_split_expect (A := A) (G := G) i 1 (fun _ ↦ f) (fun _ ↦ f)
  rw [pairFnCube_const] at hsplit
  rw [hsplit, show (1 - 1 : ℤ) = 0 from rfl, subgroupExpect_eq_fintype_expect]
  refine Fintype.expect_equiv e.symm.toEquiv _ _ fun p' ↦ ?_
  obtain ⟨h, hh⟩ := (mem_higherDegreeCube_zero_iff p'.1).mp p'.2
  congr 1; ext ω' x
  have hp' : p'.1 ω' = e.symm p' := by simp [e, hh]
  rw [hp']; rfl

end InnerProductProperties

end Papers.arxiv_2508_08968
