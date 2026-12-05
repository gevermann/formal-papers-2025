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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_08968.InnerProducts
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Generalized $U^{A,l}$ Uniformity Norms, Cauchy–Schwarz–Gowers, and Minkowski

Formalization of the second half of Section 3 ("$2^d$-ary Inner Products and $U^{d,l}$ Norms for
Finite Abelian Groups") of Martin Niepel's *Parseval-type identities for Gowers uniformity norms
in finite abelian groups* (`arXiv:2508.08968v1`): primal and dual uniformity norms $U^{A,l}$
(Definition 3.7, bridged for $l = 1$ to `AddCommGroup.gowersNorm`), Remark 3.6 norm recursion,
Proposition `\ref{CSG}` (Cauchy–Schwarz–Gowers inequality), Proposition 3.9 (Minkowski / triangle
inequality and bundled `Seminorm` and `NormedSpace` structures), Proposition 3.10 (monotonicity
under face restriction), and Remark 3.11 (evaluation on additive characters and cube-invariant
unit-modulus functions) under standard Lean axioms.

## Main declarations

* `uNorm`, `dualUNorm`, `uNorm_congr_equiv`, `dualUNorm_congr_equiv`,
  `uNorm_fin_one_eq_gowersNorm`, `uNorm_one_pow_eq_expect_uNorm_firstOrderDeriv`:
  primal and dual $U^{A,l}$ uniformity norms, coordinate-relabeling invariance, canonical Gowers
  norm bridge, and Remark 3.6 norm recursion.
* `norm_cubeInnerProd_le_prod_uNorm`, `norm_dualCubeInnerProd_le_prod_dualUNorm`:
  Proposition `\ref{CSG}` (Cauchy–Schwarz–Gowers inequality) on $G$ and $\widehat{G}$.
* `uNorm_add_le`, `dualUNorm_add_le`, `uNormSeminorm`, `dualUNormSeminorm`,
  `GowersUniformitySpace`, `DualGowersUniformitySpace`, `gowersNormedAddCommGroup`,
  `dualGowersNormedAddCommGroup`: Proposition 3.9 Minkowski inequality, bundled seminorms, and
  normed spaces for $0 \le l < |A|$.
* `uNorm_face_le`, `uNorm_eq_one_of_multDeriv_eq_one`, `uNorm_char_eq_one`,
  `gowersUniformitySpace_zmod3_nonvacuous`: Proposition 3.10 monotonicity, Remark 3.11 phase
  evaluation, and concrete non-vacuity verification on $\mathbb{Z}/3\mathbb{Z}$.

## Source correspondence

* `main.tex` (`\label{sec:norms}`, Section 3):
  * Remark 3.6 (norm form): `uNorm_one_pow_eq_expect_uNorm_firstOrderDeriv`.
  * Definition 3.7: `uNorm`, `dualUNorm`, `uNorm_fin_one_eq_gowersNorm`.
  * Proposition `\ref{CSG}` (Proposition 3.8): `norm_cubeInnerProd_le_prod_uNorm`,
    `norm_dualCubeInnerProd_le_prod_dualUNorm`.
  * Proposition 3.9 (Minkowski inequality): `uNorm_add_le`, `dualUNorm_add_le`, `uNormSeminorm`,
    `dualUNormSeminorm`, `GowersUniformitySpace`, `DualGowersUniformitySpace`.
  * Proposition 3.10: `uNorm_face_le`.
  * Remark 3.11: `uNorm_eq_one_of_multDeriv_eq_one`, `uNorm_char_eq_one`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Uniformity Norms $U^{A,l}$, Cauchy–Schwarz–Gowers, Minkowski, and Monotonicity -/

section UniformityNorms

private lemma two_zpow_neg_eq_inv (d : ℕ) :
    ((2 : ℝ) ^ (-(d : ℤ))) = (((2 ^ d : ℕ) : ℝ)⁻¹) := by
  rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- Primal uniformity norm of order $A$ and degree $l$ on $G$ (Definition 3.7):
$\|f\|_{U^{A,l}} = \langle (f)_\omega \rangle_{A,l}^{1/2^{|A|}}$. -/
noncomputable def uNorm {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (f : G → ℂ) : ℝ :=
  (cubeInnerProd (A := A) l (fun _ ↦ f)).re ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ)))

/-- Definitional unfolding of `uNorm`. -/
theorem uNorm_def {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (f : G → ℂ) :
    uNorm (A := A) l f =
      (cubeInnerProd (A := A) l (fun _ ↦ f)).re ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ))) := by rfl

/-- Evaluation formula for `uNorm`. -/
@[simp, grind =] theorem uNorm_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (f : G → ℂ) :
    uNorm (A := A) l f =
      (cubeInnerProd (A := A) l (fun _ ↦ f)).re ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ))) := by rfl

/-- Dual uniformity norm of order $A$ and degree $l$ on $\widehat{G}$ (Definition 3.7):
$\|\widehat{f}\|_{U^{A,l}} = \langle (\widehat{f})_\omega \rangle_{A,l}^{1/2^{|A|}}$. -/
noncomputable def dualUNorm {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (fhat : AddChar G ℂ → ℂ) : ℝ :=
  (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ)))

/-- Definitional unfolding of `dualUNorm`. -/
theorem dualUNorm_def {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l fhat =
      (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re ^
        ((2 : ℝ) ^ (-(Fintype.card A : ℤ))) := by rfl

/-- Evaluation formula for `dualUNorm`. -/
@[simp, grind =] theorem dualUNorm_apply {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l fhat =
      (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re ^
        ((2 : ℝ) ^ (-(Fintype.card A : ℤ))) := by rfl

/-- Invariance of `uNorm` under coordinate relabeling `e : A ≃ A'`. -/
theorem uNorm_congr_equiv {A A' G : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [AddCommGroup G] [Finite G] (e : A ≃ A') (l : ℤ) (f : G → ℂ) :
    uNorm (A := A') l f = uNorm (A := A) l f := by
  have hinner := cubeInnerProd_perm (G := G) e l (fun _ ↦ f)
  rw [uNorm_apply, uNorm_apply, Fintype.card_congr e.symm, ← hinner]

/-- Invariance of `dualUNorm` under coordinate relabeling `e : A ≃ A'`. -/
theorem dualUNorm_congr_equiv {A A' G : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [AddCommGroup G] [Finite G]
    (e : A ≃ A') (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A') (G := G) l fhat = dualUNorm (A := A) (G := G) l fhat := by
  have hinner := dualCubeInnerProd_perm (G := G) e l (fun _ ↦ fhat)
  rw [dualUNorm_apply, dualUNorm_apply, Fintype.card_congr e.symm, ← hinner]

/-- Canonical bridge: for `(A, l) = (Fin d, 1)`, `uNorm` coincides identically with the upstream
Gowers uniformity norm `AddCommGroup.gowersNorm d`. -/
theorem uNorm_fin_one_eq_gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ)
    (f : G → ℂ) :
    uNorm (A := Fin d) 1 f = AddCommGroup.gowersNorm d f := by
  rw [uNorm_apply, AddCommGroup.gowersNorm_def, AddCommGroup.gowersBoxDiag_def,
    cubeInnerProd_fin_one_eq_gowersBoxInner, Fintype.card_fin, two_zpow_neg_eq_inv,
    one_div, Nat.cast_pow, Nat.cast_ofNat]

section UNormGeneralAPI

variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]

/-- `uNorm` of the zero function is `0`. -/
theorem uNorm_zero (l : ℤ) : uNorm (A := A) (G := G) l 0 = 0 := by
  rw [uNorm_apply, show (fun _ : A → Bool ↦ (0 : G → ℂ)) = 0 from rfl,
    cubeInnerProd_zero_fn, Complex.zero_re, two_zpow_neg_eq_inv]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))))

/-- `uNorm` of the constant function `1` is `1`. -/
theorem uNorm_const_one (l : ℤ) : uNorm (A := A) (G := G) l 1 = 1 := by
  rw [uNorm_apply, show (fun _ : A → Bool ↦ (1 : G → ℂ)) = fun _ _ ↦ (1 : ℂ) from rfl,
    cubeInnerProd_const_one, Complex.one_re, Real.one_rpow]

/-- Complex conjugation preserves `uNorm`. -/
theorem uNorm_conj (l : ℤ) (f : G → ℂ) :
    uNorm (A := A) l (fun x ↦ starRingEnd ℂ (f x)) = uNorm (A := A) l f := by
  rw [uNorm_apply, cubeInnerProd_conj, Complex.conj_re, uNorm_apply]

/-- **Remark 3.11**: if $\overline{\Delta}^A_p((f)_\omega) = 1$ on every cube
$p \in \mathcal{P}^{A, l}(G)$, then $\|f\|_{U^{A, l}} = 1$. -/
theorem uNorm_eq_one_of_multDeriv_eq_one {l : ℤ} {f : G → ℂ}
    (h : ∀ p ∈ higherDegreeCube A l G, multDeriv p (fun _ ↦ f) = 1) :
    uNorm (A := A) l f = 1 := by
  have hc : cubeInnerProd (A := A) l (fun _ ↦ f) = 1 := by
    have hcongr : subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (fun _ ↦ f)) =
        subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (fun _ _ ↦ (1 : ℂ))) :=
      subgroupExpect_congr (higherDegreeCube A l G) fun p hp ↦ by
        rw [h p hp, multDeriv_const_one]
    rw [cubeInnerProd_apply, hcongr, ← cubeInnerProd_apply, cubeInnerProd_const_one]
  rw [uNorm_apply, hc, Complex.one_re, Real.one_rpow]

end UNormGeneralAPI

section UNormAPI

variable {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [AddCommGroup G] [Finite G]

/-- Non-negativity of `uNorm`. -/
theorem uNorm_nonneg (l : ℤ) (f : G → ℂ) : 0 ≤ uNorm (A := A) l f :=
  Real.rpow_nonneg (cubeInnerProd_diag_re_nonneg l f) _

/-- $2^{|A|}$-th power of `uNorm` recovers the real part of the diagonal inner product. -/
theorem uNorm_pow_card (l : ℤ) (f : G → ℂ) :
    uNorm (A := A) l f ^ (2 ^ Fintype.card A) = (cubeInnerProd (A := A) l (fun _ ↦ f)).re := by
  rw [uNorm_apply, two_zpow_neg_eq_inv]
  exact Real.rpow_inv_natCast_pow (cubeInnerProd_diag_re_nonneg l f) (pow_ne_zero _ (by norm_num))

/-- Complex coercion of `uNorm l f ^ (2 ^ |A|)` equals `cubeInnerProd l (fun _ ↦ f)`. -/
theorem ofReal_uNorm_pow_card (l : ℤ) (f : G → ℂ) :
    ((uNorm (A := A) l f ^ (2 ^ Fintype.card A) : ℝ) : ℂ) =
      cubeInnerProd (A := A) l (fun _ ↦ f) :=
  Complex.ext (by rw [Complex.ofReal_re, uNorm_pow_card])
    (by rw [Complex.ofReal_im, cubeInnerProd_diag_im_zero])

/-- Norm of the diagonal inner product equals `uNorm l f ^ (2 ^ |A|)`. -/
theorem norm_cubeInnerProd_diag (l : ℤ) (f : G → ℂ) :
    ‖cubeInnerProd (A := A) l (fun _ ↦ f)‖ = uNorm (A := A) l f ^ (2 ^ Fintype.card A) := by
  rw [← ofReal_uNorm_pow_card l f, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (uNorm_nonneg l f) _)]

/-- Scalar homogeneity of `uNorm`: `uNorm l (c • f) = ‖c‖ * uNorm l f`. -/
theorem uNorm_smul (l : ℤ) (c : ℂ) (f : G → ℂ) :
    uNorm (A := A) l (c • f) = ‖c‖ * uNorm (A := A) l f := by
  rw [uNorm_apply, show (fun _ : A → Bool ↦ c • f) = fun ω ↦ c • f from rfl,
    cubeInnerProd_smul_diag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, two_zpow_neg_eq_inv,
    Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (cubeInnerProd_diag_re_nonneg l f),
    Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (by norm_num)),
    uNorm_apply, two_zpow_neg_eq_inv]

/-- Positive-definiteness of `uNorm` for $0 \le l < |A|$. -/
theorem uNorm_eq_zero_iff {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) (f : G → ℂ) :
    uNorm (A := A) l f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact uNorm_zero l⟩
  have hp : uNorm (A := A) l f ^ (2 ^ Fintype.card A) = 0 := by
    rw [h, zero_pow (pow_ne_zero _ (by norm_num))]
  have hc : cubeInnerProd (A := A) l (fun _ ↦ f) = 0 := by
    rw [← ofReal_uNorm_pow_card l f, hp, Complex.ofReal_zero]
  exact (cubeInnerProd_diag_eq_zero_iff hl₀ hl f).mp hc

/-- Non-negativity of `dualUNorm`. -/
theorem dualUNorm_nonneg (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    0 ≤ dualUNorm (A := A) (G := G) l fhat :=
  Real.rpow_nonneg (dualCubeInnerProd_diag_re_nonneg l fhat) _

/-- $2^{|A|}$-th power of `dualUNorm` recovers the real part of `dualCubeInnerProd`. -/
theorem dualUNorm_pow_card (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l fhat ^ (2 ^ Fintype.card A) =
      (dualCubeInnerProd (A := A) l (fun _ ↦ fhat)).re := by
  rw [dualUNorm_apply, two_zpow_neg_eq_inv]
  exact Real.rpow_inv_natCast_pow (dualCubeInnerProd_diag_re_nonneg l fhat)
    (pow_ne_zero _ (by norm_num))

/-- Complex coercion of `dualUNorm l fhat ^ (2 ^ |A|)` equals `dualCubeInnerProd`. -/
theorem ofReal_dualUNorm_pow_card (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    ((dualUNorm (A := A) (G := G) l fhat ^ (2 ^ Fintype.card A) : ℝ) : ℂ) =
      dualCubeInnerProd (A := A) l (fun _ ↦ fhat) :=
  Complex.ext (by rw [Complex.ofReal_re, dualUNorm_pow_card])
    (by rw [Complex.ofReal_im, dualCubeInnerProd_diag_im_zero])

/-- Relation between `dualUNorm` on `G` and `uNorm` on `AddChar G ℂ`. -/
theorem dualUNorm_eq_rpow_card_mul_uNorm (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l fhat =
      (Nat.card (higherDegreeCube A l (AddChar G ℂ)) : ℝ) ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ))) *
        uNorm (A := A) (G := AddChar G ℂ) l fhat := by
  rw [dualUNorm_apply, dualCubeInnerProd_eq_card_mul_cubeInnerProd, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Real.mul_rpow (Nat.cast_nonneg _) (cubeInnerProd_diag_re_nonneg _ _), uNorm_apply]

/-- `dualUNorm` of `0` is `0`. -/
theorem dualUNorm_zero (l : ℤ) : dualUNorm (A := A) (G := G) l 0 = 0 := by
  rw [dualUNorm_eq_rpow_card_mul_uNorm, uNorm_zero, mul_zero]

/-- Scalar homogeneity of `dualUNorm`. -/
theorem dualUNorm_smul (l : ℤ) (c : ℂ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l (c • fhat) = ‖c‖ * dualUNorm (A := A) (G := G) l fhat := by
  rw [dualUNorm_eq_rpow_card_mul_uNorm, uNorm_smul, dualUNorm_eq_rpow_card_mul_uNorm]; ring

/-- Complex conjugation preserves `dualUNorm`. -/
theorem dualUNorm_conj (l : ℤ) (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l (fun χ ↦ starRingEnd ℂ (fhat χ)) =
      dualUNorm (A := A) (G := G) l fhat := by
  rw [dualUNorm_eq_rpow_card_mul_uNorm, uNorm_conj, dualUNorm_eq_rpow_card_mul_uNorm]

/-- Positive-definiteness of `dualUNorm` for $0 \le l < |A|$. -/
theorem dualUNorm_eq_zero_iff {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l fhat = 0 ↔ fhat = 0 := by
  rw [dualUNorm_eq_rpow_card_mul_uNorm, mul_eq_zero, uNorm_eq_zero_iff hl₀ hl]
  refine ⟨fun h ↦ h.resolve_left ?_, fun h ↦ Or.inr h⟩
  classical
  let _ : Fintype (higherDegreeCube A l (AddChar G ℂ)) := Fintype.ofFinite _
  have hpos : (0 : ℝ) < Nat.card (higherDegreeCube A l (AddChar G ℂ)) := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
  exact (Real.rpow_pos_of_pos hpos _).ne'

end UNormAPI

/-- **Remark 3.11** (additive character case): every additive character $\chi : G \to \mathbb{C}$
has unit $U^{A, l}$ norm whenever $l < |A|$. -/
theorem uNorm_char_eq_one {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]
    {l : ℤ} (hl : l < Fintype.card A) (χ : AddChar G ℂ) :
    uNorm (A := A) l (⇑χ) = 1 := by
  refine uNorm_eq_one_of_multDeriv_eq_one fun p hp ↦ ?_
  have hp' : p ∈ higherDegreeCube A ((Fintype.card A : ℤ) - 1) G :=
    higherDegreeCube_mono (by omega) hp
  have hker : boundarySub (Finset.univ : Finset A) p = 0 :=
    (mem_higherDegreeCube_iff_forall_lt p).mp hp' Finset.univ (by simp)
  have hsum : ∑ ω : A → Bool, (-1 : ℤ) ^ cubeWeight ω • p ω = 0 := by
    have h0 := congrFun hker (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1)))
    rw [boundarySub_apply, Pi.zero_apply] at h0
    let e : (↥(Finset.univ : Finset A) → Bool) ≃ (A → Bool) :=
      { toFun := fun τ a ↦ τ ⟨a, Finset.mem_univ a⟩, invFun := fun ω a ↦ ω a.1
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have heq := Fintype.sum_equiv e
      (fun τ ↦ (-1 : ℤ) ^ cubeWeight τ •
        p (faceSubIncl Finset.univ τ (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1)))))
      (fun ω ↦ (-1 : ℤ) ^ cubeWeight ω • p ω) fun τ ↦ by
        have hw : cubeWeight (e τ) = cubeWeight τ := cubeWeight_comp_equiv
          { toFun := fun a : A ↦ ⟨a, Finset.mem_univ a⟩, invFun := Subtype.val
            left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } τ
        have hf : faceSubIncl Finset.univ τ
            (fun a ↦ False.elim (a.2 (Finset.mem_univ a.1))) = e τ := by
          ext a; simp [e]
        rw [← hw, hf]
    exact heq.symm.trans h0
  rw [multDeriv_apply]
  have hterm : ∀ ω : A → Bool,
      signConj (weightOdd ω) (χ (p ω)) = χ ((-1 : ℤ) ^ cubeWeight ω • p ω) := fun ω ↦ by
    rw [weightOdd_def]
    by_cases he : Even (cubeWeight ω)
    · obtain ⟨k, hk⟩ := he
      have hb : Nat.bodd (cubeWeight ω) = false := by
        rw [hk, ← two_mul, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]
      have hp1 : (-1 : ℤ) ^ cubeWeight ω = 1 := Even.neg_one_pow ⟨k, hk⟩
      rw [hb, hp1, one_zsmul, signConj_false]
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      have hb : Nat.bodd (cubeWeight ω) = true := by
        rw [hk, Nat.bodd_add, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]; rfl
      have hp1 : (-1 : ℤ) ^ cubeWeight ω = -1 := Odd.neg_one_pow ⟨k, hk⟩
      rw [hb, hp1, neg_one_zsmul, signConj_true, AddChar.map_neg_eq_inv,
        AddChar.inv_apply_eq_conj]
  simp_rw [hterm]
  have hprod_sum : ∀ (S : Finset (A → Bool)),
      ∏ ω ∈ S, χ ((-1 : ℤ) ^ cubeWeight ω • p ω) =
        χ (∑ ω ∈ S, (-1 : ℤ) ^ cubeWeight ω • p ω) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert ω S hω ih => rw [Finset.prod_insert hω, Finset.sum_insert hω, ih,
        AddChar.map_add_eq_mul]
  rw [hprod_sum Finset.univ, hsum, AddChar.map_zero_eq_one]

/-- **Remark 3.6** (norm-power form): for $i \in A$ with $A \setminus \{i\}$ nonempty,
$\|f\|_{U^{A, 1}}^{2^{|A|}} = \mathbb{E}_{h \in G}
\|\overline{\Delta}^{\{i\}}_h(f, f)\|_{U^{A \setminus \{i\}, 1}}^{2^{|A|-1}}$. -/
theorem uNorm_one_pow_eq_expect_uNorm_firstOrderDeriv {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (i : A) [Nonempty {a : A // a ≠ i}] (f : G → ℂ) :
    uNorm (A := A) 1 f ^ (2 ^ Fintype.card A) =
      𝔼 h : G, uNorm (A := {a : A // a ≠ i}) 1 (firstOrderDeriv h f f) ^
        (2 ^ Fintype.card {a : A // a ≠ i}) := by
  let _ : Nonempty A := ⟨i⟩
  have hrec := congrArg Complex.re (cubeInnerProd_one_eq_expect_firstOrderDeriv (A := A) i f)
  rw [← uNorm_pow_card 1 f] at hrec
  rw [hrec, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
  exact congrArg (· * _) (Finset.sum_congr rfl fun h _ ↦
    (uNorm_pow_card (A := {a : A // a ≠ i}) 1 (firstOrderDeriv h f f)).symm)

section Inequalities

variable {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]

private lemma norm_cubeInnerProd_pair_sq_le (i : A) (l : ℤ)
    (F₀ F₁ : ({a : A // a ≠ i} → Bool) → G → ℂ) :
    ‖cubeInnerProd l (pairFnCube i F₀ F₁)‖ ^ 2 ≤
      (cubeInnerProd l (pairFnCube i F₀ F₀)).re * (cubeInnerProd l (pairFnCube i F₁ F₁)).re := by
  classical
  let D := cornerDefect {a : A // a ≠ i} (l - 1) l G
  let _ : Fintype D := Fintype.ofFinite D
  have hnorm : ‖cubeInnerProd l (pairFnCube i F₀ F₁)‖ ≤
      𝔼 r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F₀)‖ *
        ‖cubeInnerProd (l - 1) (shiftCube r.1 F₁)‖ := by
    rw [cubeInnerProd_split_cornerDefect i l F₀ F₁, subgroupExpect_eq_fintype_expect,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ‖∑ r : D, cubeInnerProd (l - 1) (shiftCube r.1 F₀) *
            starRingEnd ℂ (cubeInnerProd (l - 1) (shiftCube r.1 F₁))‖
        ≤ ∑ r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F₀) *
            starRingEnd ℂ (cubeInnerProd (l - 1) (shiftCube r.1 F₁))‖ := norm_sum_le _ _
      _ = ∑ r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F₀)‖ *
            ‖cubeInnerProd (l - 1) (shiftCube r.1 F₁)‖ :=
          Finset.sum_congr rfl fun r _ ↦ by rw [norm_mul, Complex.norm_conj]
  have hsq : ‖cubeInnerProd l (pairFnCube i F₀ F₁)‖ ^ 2 ≤
      (𝔼 r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F₀)‖ ^ 2) *
        (𝔼 r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F₁)‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : D ↦ ‖cubeInnerProd (l - 1) (shiftCube r.1 F₀)‖)
        (fun r : D ↦ ‖cubeInnerProd (l - 1) (shiftCube r.1 F₁)‖))
  have hself : ∀ (F' : ({a : A // a ≠ i} → Bool) → G → ℂ),
      (𝔼 r : D, ‖cubeInnerProd (l - 1) (shiftCube r.1 F')‖ ^ 2) =
        (cubeInnerProd l (pairFnCube i F' F')).re := fun F' ↦ by
    rw [cubeInnerProd_split_cornerDefect i l F' F', subgroupExpect_eq_fintype_expect,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
      div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hself F₀, hself F₁] at hsq

private lemma norm_cubeInnerProd_update_sq_le (i : A) (l : ℤ) (F : (A → Bool) → G → ℂ) :
    ‖cubeInnerProd l F‖ ^ 2 ≤
      ‖cubeInnerProd l (fun ω ↦ F (Function.update ω i false))‖ *
        ‖cubeInnerProd l (fun ω ↦ F (Function.update ω i true))‖ := by
  have hpair : ∀ b : Bool,
      pairFnCube i (faceFnCube i b F) (faceFnCube i b F) =
        fun ω ↦ F (Function.update ω i b) := fun b ↦ by
    ext ω x
    have hrec : Function.update ω i b = faceIncl i b (projCompl i ω) := by
      ext a; by_cases ha : a = i <;> simp [ha]
    cases hω : ω i <;> simp [pairFnCube_apply, faceFnCube_apply, hω, hrec]
  have h1 := norm_cubeInnerProd_pair_sq_le (G := G) i l (faceFnCube i false F) (faceFnCube i true F)
  have hnn : 0 ≤ (cubeInnerProd l (fun ω ↦ F (Function.update ω i true))).re := by
    rw [← hpair true]; exact cubeInnerProd_pair_self_re_nonneg i l _
  rw [pairFnCube_faceFnCube, hpair false, hpair true] at h1
  exact h1.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) hnn (norm_nonneg _))

private lemma norm_cubeInnerProd_pow_le_prod_finset (l : ℤ) :
    ∀ (s : Finset A) (F : (A → Bool) → G → ℂ),
      ‖cubeInnerProd l F‖ ^ (2 ^ s.card) ≤
        ∏ τ : s → Bool,
          ‖cubeInnerProd l (fun ω ↦ F (fun a ↦ if ha : a ∈ s then τ ⟨a, ha⟩ else ω a))‖
  | s, F => by
      induction s using Finset.induction generalizing F with
      | empty =>
          let _ : Unique (({a : A // a ∈ (∅ : Finset A)}) → Bool) :=
            ⟨⟨fun a ↦ absurd a.2 (Finset.notMem_empty _)⟩,
              fun _ ↦ funext fun a ↦ absurd a.2 (Finset.notMem_empty _)⟩
          rw [Finset.card_empty, pow_zero, pow_one, Fintype.prod_unique]
          exact le_of_eq (congrArg norm (cubeInnerProd_congr l (funext fun ω ↦ by simp)))
      | @insert i s hi ih =>
          have hstep := pow_le_pow_left₀ (sq_nonneg _)
            (norm_cubeInnerProd_update_sq_le i l F) (2 ^ s.card)
          rw [← pow_mul, ← pow_succ', ← Finset.card_insert_of_notMem hi, mul_pow] at hstep
          have hih := hstep.trans (mul_le_mul (ih _) (ih _) (pow_nonneg (norm_nonneg _) _)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          let e : (↥(insert i s) → Bool) ≃ Bool × (s → Bool) :=
            { toFun := fun τ ↦ (τ ⟨i, mem_insert_self i s⟩,
                fun a ↦ τ ⟨a.1, mem_insert_of_mem a.2⟩)
              invFun := fun q a ↦ if h : a.1 = i then q.1 else
                q.2 ⟨a.1, (mem_insert.mp a.2).resolve_left h⟩
              left_inv := fun τ ↦ funext fun ⟨a, ha⟩ ↦ by dsimp only; split_ifs with h <;> simp [h]
              right_inv := fun ⟨b, τ⟩ ↦ Prod.ext (by simp) (funext fun ⟨a, ha⟩ ↦ by
                have hne : a ≠ i := fun heq ↦ hi (heq ▸ ha)
                simp [hne]) }
          have hprod :
              (∏ τ : s → Bool, ‖cubeInnerProd l (fun ω ↦
                  F (Function.update (fun a ↦ if ha : a ∈ s then τ ⟨a, ha⟩ else ω a) i false))‖) *
                (∏ τ : s → Bool, ‖cubeInnerProd l (fun ω ↦
                  F (Function.update (fun a ↦ if ha : a ∈ s then τ ⟨a, ha⟩ else ω a) i true))‖) =
                ∏ τ : ↥(insert i s) → Bool,
                  ‖cubeInnerProd l (fun ω ↦
                    F (fun a ↦ if ha : a ∈ insert i s then τ ⟨a, ha⟩ else ω a))‖ := by
            rw [← Fintype.prod_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.prod_prod_type,
              Fintype.prod_bool, mul_comm]
            congr 1 <;> refine Finset.prod_congr rfl fun τ _ ↦ congrArg (‖cubeInnerProd l ·‖) (by
              ext ω x; congr 2; ext a
              by_cases ha : a = i
              · subst ha; simp [e]
              · by_cases has : a ∈ s <;> simp [e, ha, has])
          exact hih.trans_eq hprod

/-- **Proposition 3.8 (`CSG`)**: Cauchy–Schwarz–Gowers inequality on `G`:
$|\langle F \rangle_{A, l}| \le \prod_{\omega \in \{0,1\}^A} \|f_\omega\|_{U^{A, l}}$. -/
theorem norm_cubeInnerProd_le_prod_uNorm [Nonempty A] (l : ℤ) (F : (A → Bool) → G → ℂ) :
    ‖cubeInnerProd l F‖ ≤ ∏ ω : A → Bool, uNorm (A := A) l (F ω) := by
  have h := norm_cubeInnerProd_pow_le_prod_finset (A := A) (G := G) l Finset.univ F
  rw [Finset.card_univ] at h
  let e : (↥(Finset.univ : Finset A) → Bool) ≃ (A → Bool) :=
    { toFun := fun τ a ↦ τ ⟨a, mem_univ a⟩, invFun := fun ω a ↦ ω a.1
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hprod :
      (∏ τ : ↥(Finset.univ : Finset A) → Bool,
          ‖cubeInnerProd l (fun ω ↦ F (fun a ↦ if ha : a ∈ Finset.univ then τ ⟨a, ha⟩ else ω a))‖) =
        (∏ ω : A → Bool, uNorm (A := A) l (F ω)) ^ (2 ^ Fintype.card A) := by
    have heq := Fintype.prod_equiv e
      (fun τ ↦
        ‖cubeInnerProd l (fun ω ↦ F (fun a ↦ if ha : a ∈ Finset.univ then τ ⟨a, ha⟩ else ω a))‖)
      (fun ω ↦ ‖cubeInnerProd (A := A) l (fun _ ↦ F ω)‖)
      (fun τ ↦ by simp only [mem_univ, ↓reduceDIte]; rfl)
    rw [heq, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun ω _ ↦ norm_cubeInnerProd_diag (A := A) l (F ω)
  rw [hprod] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ uNorm_nonneg (A := A) l _)
    (pow_ne_zero _ (by norm_num))).mp h

/-- Dual Cauchy–Schwarz–Gowers inequality on $\widehat{G}$:
$|\langle \widehat{F} \rangle_{A, l}| \le
\prod_{\omega \in \{0,1\}^A} \|\widehat{f}_\omega\|_{U^{A, l}}$. -/
theorem norm_dualCubeInnerProd_le_prod_dualUNorm [Nonempty A] (l : ℤ)
    (Fhat : (A → Bool) → AddChar G ℂ → ℂ) :
    ‖dualCubeInnerProd l Fhat‖ ≤ ∏ ω : A → Bool, dualUNorm (A := A) (G := G) l (Fhat ω) := by
  classical
  let C : ℝ := Nat.card (higherDegreeCube A l (AddChar G ℂ))
  have hCnn : 0 ≤ C := Nat.cast_nonneg _
  have hcsg := norm_cubeInnerProd_le_prod_uNorm (A := A) (G := AddChar G ℂ) l Fhat
  have hmul : ‖dualCubeInnerProd l Fhat‖ ≤ C * ∏ ω : A → Bool, uNorm (A := A) l (Fhat ω) := by
    rw [dualCubeInnerProd_eq_card_mul_cubeInnerProd, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hcsg hCnn
  have hconst : (∏ _ω : A → Bool, C ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ)))) = C := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      two_zpow_neg_eq_inv]
    exact Real.rpow_inv_natCast_pow hCnn (pow_ne_zero _ (by norm_num))
  calc ‖dualCubeInnerProd l Fhat‖
      ≤ C * ∏ ω : A → Bool, uNorm (A := A) l (Fhat ω) := hmul
    _ = (∏ _ω : A → Bool, C ^ ((2 : ℝ) ^ (-(Fintype.card A : ℤ)))) *
          ∏ ω : A → Bool, uNorm (A := A) l (Fhat ω) := by rw [hconst]
    _ = ∏ ω : A → Bool, dualUNorm (A := A) (G := G) l (Fhat ω) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun ω _ ↦ (dualUNorm_eq_rpow_card_mul_uNorm l (Fhat ω)).symm

/-- **Proposition 3.9** (Minkowski / triangle inequality for $U^{A,l}$):
$\|f_0 + f_1\|_{U^{A,l}} \le \|f_0\|_{U^{A,l}} + \|f_1\|_{U^{A,l}}$. -/
theorem uNorm_add_le [Nonempty A] (l : ℤ) (f₀ f₁ : G → ℂ) :
    uNorm (A := A) l (f₀ + f₁) ≤ uNorm (A := A) l f₀ + uNorm (A := A) l f₁ := by
  have hle : uNorm (A := A) l (f₀ + f₁) ^ (2 ^ Fintype.card A) ≤
      (uNorm (A := A) l f₀ + uNorm (A := A) l f₁) ^ (2 ^ Fintype.card A) := by
    calc uNorm (A := A) l (f₀ + f₁) ^ (2 ^ Fintype.card A)
        = ‖cubeInnerProd (A := A) l (fun _ ↦ f₀ + f₁)‖ := (norm_cubeInnerProd_diag l _).symm
      _ = ‖∑ ε : (A → Bool) → Bool,
            cubeInnerProd (A := A) l (fun ω ↦ if ε ω then f₁ else f₀)‖ := by
          rw [show (fun _ : A → Bool ↦ f₀ + f₁) = (fun _ ↦ f₀) + (fun _ ↦ f₁) from rfl,
            cubeInnerProd_add_cubes]
      _ ≤ ∑ ε : (A → Bool) → Bool,
            ‖cubeInnerProd (A := A) l (fun ω ↦ if ε ω then f₁ else f₀)‖ := norm_sum_le _ _
      _ ≤ ∑ ε : (A → Bool) → Bool,
            ∏ ω : A → Bool, uNorm (A := A) l (if ε ω then f₁ else f₀) :=
          Finset.sum_le_sum fun ε _ ↦ norm_cubeInnerProd_le_prod_uNorm (A := A) l _
      _ = ∏ _ω : A → Bool, ∑ b : Bool, uNorm (A := A) l (if b then f₁ else f₀) := by
          rw [Finset.prod_univ_sum]
          exact Fintype.sum_equiv (Equiv.refl ((A → Bool) → Bool)) _ _ fun _ ↦ rfl
      _ = ∏ _ω : A → Bool, (uNorm (A := A) l f₀ + uNorm (A := A) l f₁) := by
          refine Finset.prod_congr rfl fun _ _ ↦ ?_
          rw [Fintype.sum_bool, add_comm]; simp
      _ = (uNorm (A := A) l f₀ + uNorm (A := A) l f₁) ^ (2 ^ Fintype.card A) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  exact (pow_le_pow_iff_left₀ (uNorm_nonneg l _)
    (add_nonneg (uNorm_nonneg l _) (uNorm_nonneg l _))
    (pow_ne_zero _ (by norm_num))).mp hle

/-- Dual Minkowski / triangle inequality for $U^{A,l}(\widehat{G})$. -/
theorem dualUNorm_add_le [Nonempty A] (l : ℤ) (fhat₀ fhat₁ : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) l (fhat₀ + fhat₁) ≤
      dualUNorm (A := A) (G := G) l fhat₀ + dualUNorm (A := A) (G := G) l fhat₁ := by
  rw [dualUNorm_eq_rpow_card_mul_uNorm, dualUNorm_eq_rpow_card_mul_uNorm,
    dualUNorm_eq_rpow_card_mul_uNorm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (uNorm_add_le (A := A) (G := AddChar G ℂ) l fhat₀ fhat₁)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Inequalities

/-- **Proposition 3.9** (`Seminorm` bundling): the $U^{A, l}$ seminorm on `G → ℂ`. -/
noncomputable def uNormSeminorm (A G : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] (l : ℤ) : Seminorm ℂ (G → ℂ) :=
  Seminorm.of (uNorm (A := A) l) (uNorm_add_le l) (uNorm_smul l)

/-- **Proposition 3.9** (dual `Seminorm` bundling): the $U^{A, l}$ seminorm on
`AddChar G ℂ → ℂ`. -/
noncomputable def dualUNormSeminorm (A G : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] (l : ℤ) : Seminorm ℂ (AddChar G ℂ → ℂ) :=
  Seminorm.of (dualUNorm (A := A) (G := G) l) (dualUNorm_add_le l) (dualUNorm_smul l)

/-- Type synonym for `G → ℂ` equipped with the $U^{A, l}$ uniformity norm. -/
@[expose] def GowersUniformitySpace (_A G : Type*) (_l : ℤ) : Type _ := G → ℂ

/-- Type synonym for `AddChar G ℂ → ℂ` equipped with the dual $U^{A, l}$ uniformity norm. -/
@[expose] def DualGowersUniformitySpace (_A G : Type*) [AddCommGroup G] (_l : ℤ) : Type _ :=
  AddChar G ℂ → ℂ

/-- Additive group structure on `GowersUniformitySpace A G l`. -/
instance instAddCommGroupGowersUniformitySpace (A G : Type*) (l : ℤ) :
    AddCommGroup (GowersUniformitySpace A G l) :=
  inferInstanceAs (AddCommGroup (G → ℂ))

/-- Complex vector space structure on `GowersUniformitySpace A G l`. -/
instance instModuleGowersUniformitySpace (A G : Type*) (l : ℤ) :
    Module ℂ (GowersUniformitySpace A G l) :=
  inferInstanceAs (Module ℂ (G → ℂ))

/-- Uniformity norm instance on `GowersUniformitySpace A G l`. -/
noncomputable instance instNormGowersUniformitySpace (A G : Type*) [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Finite G] (l : ℤ) : Norm (GowersUniformitySpace A G l) :=
  ⟨fun f ↦ uNorm (A := A) l f⟩

/-- Underlying function equivalence for `GowersUniformitySpace A G l`. -/
@[expose] def GowersUniformitySpace.equiv (A G : Type*) (l : ℤ) :
    GowersUniformitySpace A G l ≃ₗ[ℂ] (G → ℂ) :=
  LinearEquiv.refl ℂ (G → ℂ)

/-- Norm of an element in `GowersUniformitySpace` equals `uNorm`. -/
@[simp] theorem GowersUniformitySpace.norm_eq_uNorm {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) (f : GowersUniformitySpace A G l) :
    ‖f‖ = uNorm (A := A) l (GowersUniformitySpace.equiv A G l f) := by rfl

/-- Additive group structure on `DualGowersUniformitySpace A G l`. -/
instance instAddCommGroupDualGowersUniformitySpace (A G : Type*) [AddCommGroup G] (l : ℤ) :
    AddCommGroup (DualGowersUniformitySpace A G l) :=
  inferInstanceAs (AddCommGroup (AddChar G ℂ → ℂ))

/-- Complex vector space structure on `DualGowersUniformitySpace A G l`. -/
instance instModuleDualGowersUniformitySpace (A G : Type*) [AddCommGroup G] (l : ℤ) :
    Module ℂ (DualGowersUniformitySpace A G l) :=
  inferInstanceAs (Module ℂ (AddChar G ℂ → ℂ))

/-- Dual uniformity norm instance on `DualGowersUniformitySpace A G l`. -/
noncomputable instance instNormDualGowersUniformitySpace (A G : Type*) [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Finite G] (l : ℤ) :
    Norm (DualGowersUniformitySpace A G l) :=
  ⟨fun fhat ↦ dualUNorm (A := A) (G := G) l fhat⟩

/-- Underlying function equivalence for `DualGowersUniformitySpace A G l`. -/
@[expose] def DualGowersUniformitySpace.equiv (A G : Type*) [AddCommGroup G] (l : ℤ) :
    DualGowersUniformitySpace A G l ≃ₗ[ℂ] (AddChar G ℂ → ℂ) :=
  LinearEquiv.refl ℂ (AddChar G ℂ → ℂ)

/-- Norm of an element in `DualGowersUniformitySpace` equals `dualUNorm`. -/
@[simp] theorem DualGowersUniformitySpace.norm_eq_dualUNorm {A G : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Finite G] (l : ℤ) (fhat : DualGowersUniformitySpace A G l) :
    ‖fhat‖ = dualUNorm (A := A) (G := G) l (DualGowersUniformitySpace.equiv A G l fhat) := by rfl

/-- `NormedSpace.Core` for `GowersUniformitySpace A G l` when $0 \le l < |A|$. -/
theorem gowersNormedCore {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    NormedSpace.Core ℂ (GowersUniformitySpace A G l) where
  norm_nonneg f := uNorm_nonneg l f
  norm_smul c f := uNorm_smul l c f
  norm_triangle f₀ f₁ := uNorm_add_le l f₀ f₁
  norm_eq_zero_iff f := uNorm_eq_zero_iff hl₀ hl f

/-- `NormedAddCommGroup` on `GowersUniformitySpace A G l` when $0 \le l < |A|$. -/
@[expose, instance_reducible] noncomputable def gowersNormedAddCommGroup {A G : Type*} [Fintype A]
    [DecidableEq A] [Nonempty A] [AddCommGroup G] [Finite G] {l : ℤ}
    (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    NormedAddCommGroup (GowersUniformitySpace A G l) :=
  NormedAddCommGroup.ofCore (gowersNormedCore hl₀ hl)

/-- `NormedAddCommGroup` instance on `GowersUniformitySpace A G l` when $0 \le l < |A|$. -/
noncomputable instance instNormedAddCommGroupGowers {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (l : ℤ) [h : Fact (0 ≤ l ∧ l < Fintype.card A)] :
    NormedAddCommGroup (GowersUniformitySpace A G l) :=
  gowersNormedAddCommGroup h.out.1 h.out.2

/-- `NormedSpace` instance on `GowersUniformitySpace A G l` when $0 \le l < |A|$. -/
noncomputable instance instNormedSpaceGowers {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (l : ℤ) [h : Fact (0 ≤ l ∧ l < Fintype.card A)] :
    NormedSpace ℂ (GowersUniformitySpace A G l) :=
  NormedSpace.ofCore (gowersNormedCore h.out.1 h.out.2)

/-- `NormedSpace.Core` for `DualGowersUniformitySpace A G l` when $0 \le l < |A|$. -/
theorem dualGowersNormedCore {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    NormedSpace.Core ℂ (DualGowersUniformitySpace A G l) where
  norm_nonneg fhat := dualUNorm_nonneg l fhat
  norm_smul c fhat := dualUNorm_smul l c fhat
  norm_triangle fhat₀ fhat₁ := dualUNorm_add_le l fhat₀ fhat₁
  norm_eq_zero_iff fhat := dualUNorm_eq_zero_iff hl₀ hl fhat

/-- `NormedAddCommGroup` on `DualGowersUniformitySpace A G l` when $0 \le l < |A|$. -/
@[expose, instance_reducible] noncomputable def dualGowersNormedAddCommGroup {A G : Type*}
    [Fintype A] [DecidableEq A] [Nonempty A] [AddCommGroup G] [Finite G] {l : ℤ}
    (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    NormedAddCommGroup (DualGowersUniformitySpace A G l) :=
  NormedAddCommGroup.ofCore (dualGowersNormedCore hl₀ hl)

/-- `NormedAddCommGroup` instance on `DualGowersUniformitySpace A G l` when $0 \le l < |A|$. -/
noncomputable instance instNormedAddCommGroupDualGowers {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (l : ℤ) [h : Fact (0 ≤ l ∧ l < Fintype.card A)] :
    NormedAddCommGroup (DualGowersUniformitySpace A G l) :=
  dualGowersNormedAddCommGroup h.out.1 h.out.2

/-- `NormedSpace` instance on `DualGowersUniformitySpace A G l` when $0 \le l < |A|$. -/
noncomputable instance instNormedSpaceDualGowers {A G : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [AddCommGroup G] [Finite G] (l : ℤ) [h : Fact (0 ≤ l ∧ l < Fintype.card A)] :
    NormedSpace ℂ (DualGowersUniformitySpace A G l) :=
  NormedSpace.ofCore (dualGowersNormedCore h.out.1 h.out.2)

/-- Non-vacuity witness on a finite abelian group ($G = \mathbb{Z}/3\mathbb{Z}$,
$A = \mathrm{Fin}\,2$, $l = 1$): `GowersUniformitySpace` and `DualGowersUniformitySpace` are
non-degenerate normed spaces, and the indicator of $0 \in \mathbb{Z}/3\mathbb{Z}$ has strictly
positive $U^{\mathrm{Fin}\,2, 1}$ norm. -/
theorem gowersUniformitySpace_zmod3_nonvacuous :
    let _ : Fact ((0 : ℤ) ≤ 1 ∧ (1 : ℤ) < Fintype.card (Fin 2)) := ⟨by decide⟩
    let _ := instNormedSpaceGowers (A := Fin 2) (G := ZMod 3) 1
    let _ := instNormedSpaceDualGowers (A := Fin 2) (G := ZMod 3) 1
    0 < ‖(GowersUniformitySpace.equiv (Fin 2) (ZMod 3) 1).symm
      (fun x : ZMod 3 ↦ if x = 0 then (1 : ℂ) else 0)‖ := by
  let _ : Fact ((0 : ℤ) ≤ 1 ∧ (1 : ℤ) < Fintype.card (Fin 2)) := ⟨by decide⟩
  let f : ZMod 3 → ℂ := fun x ↦ if x = 0 then (1 : ℂ) else 0
  have hf : f ≠ 0 := fun h ↦ by have := congrFun h 0; simp [f] at this
  have hpos : 0 < uNorm (A := Fin 2) 1 f := by
    by_contra hle
    have hz : uNorm (A := Fin 2) 1 f = 0 := le_antisymm (not_lt.mp hle) (uNorm_nonneg 1 f)
    exact hf ((uNorm_eq_zero_iff (A := Fin 2) (G := ZMod 3) (by decide) (by decide) f).mp hz)
  simpa using hpos

/-- **Proposition 3.10**: monotonicity of uniformity norms across face restriction:
$\|f\|_{U^{A \setminus \{i\}, l}} \le \|f\|_{U^{A, l}}$. -/
theorem uNorm_face_le {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G] [Finite G]
    (i : A) [Nonempty {a : A // a ≠ i}] (l : ℤ) (f : G → ℂ) :
    uNorm (A := {a : A // a ≠ i}) l f ≤ uNorm (A := A) l f := by
  classical
  let _ : Nonempty A := ⟨i⟩
  let H' := higherDegreeCube {a : A // a ≠ i} (l - 1) G
  let _ : Fintype H' := Fintype.ofFinite H'
  have hsplit := cubeInnerProd_split_expect (A := A) (G := G) i l (fun _ ↦ f) (fun _ ↦ 1)
  have hconst : subgroupExpect H' (fun p' ↦ cubeInnerProd (A := {a : A // a ≠ i}) l
      (fun ω' ↦ firstOrderDeriv (p' ω') f 1)) =
      cubeInnerProd (A := {a : A // a ≠ i}) l (fun _ ↦ f) := by
    rw [subgroupExpect_eq_fintype_expect]
    simp_rw [firstOrderDeriv_one_right]
    exact Fintype.expect_const _
  rw [hconst] at hsplit
  have hcsg := norm_cubeInnerProd_le_prod_uNorm (A := A) (G := G) l
    (pairFnCube i (fun _ ↦ f) (fun _ ↦ 1))
  rw [hsplit, norm_cubeInnerProd_diag] at hcsg
  have hprod : (∏ ω : A → Bool, uNorm (A := A) l (pairFnCube i (fun _ ↦ f) (fun _ ↦ 1) ω)) =
      uNorm (A := A) l f ^ (2 ^ Fintype.card {a : A // a ≠ i}) := by
    have he := Fintype.prod_equiv (cubeSplitEquiv i).symm
      (fun q : ({a : A // a ≠ i} → Bool) × Bool ↦
        uNorm (A := A) l (pairFnCube i (fun _ ↦ f) (fun _ ↦ 1) ((cubeSplitEquiv i).symm q)))
      (fun ω ↦ uNorm (A := A) l (pairFnCube i (fun _ ↦ f) (fun _ ↦ 1) ω)) (fun _ ↦ rfl)
    rw [← he, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, cubeSplitEquiv_symm_apply, pairFnCube_apply, faceIncl_self,
      Bool.false_eq_true, ↓reduceIte, uNorm_const_one, one_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [hprod] at hcsg
  exact (pow_le_pow_iff_left₀ (uNorm_nonneg _ _) (uNorm_nonneg _ _)
    (pow_ne_zero _ (by norm_num))).mp hcsg

end UniformityNorms

end Papers.arxiv_2508_08968
