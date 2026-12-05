module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Bajo, Saïd Benayadi, Hassan Oubba,
   "Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras",
   arXiv:2503.13059, https://arxiv.org/abs/2503.13059v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ignacio Bajo, Saïd Benayadi, Hassan Oubba,
"Non-existence of symmetric biderivations on finite-dimensional perfect Lie algebras",
arXiv:2503.13059 (v1), https://arxiv.org/abs/2503.13059v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_13059/README.md.
-/

public import PaperLib.Algebra.Lie.Biderivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.BaseChange.Perfect

/-!
# Equivalence Between Module-Valued Symmetric Biderivations and $A_{BD}$-Structures

Let `R` be a commutative ring, `P` a Lie `R`-algebra, and `M` a Lie `P`-module. Given a
module-valued Lie biderivation `φ : LieBiderivation R P M`, we construct the smallest `P`-submodule
`φ.biderivSpan : LieSubmodule R P M` containing the image `{φ x y | x, y : P}`, equip it with the
abelian Lie bracket via `AbelianLie φ.biderivSpan`, and form the semidirect sum Lie `R`-algebra
`φ.biderivSemiDirect = AbelianLie φ.biderivSpan ⋊⁅φ.biderivSpanDeriv⁆ P` together with the lifted
`R`-bilinear multiplication `φ.biderivSemiDirectProd` defined by `(v, x) ∘ (v', x') = (φ x x', 0)`.

We prove:
1. When `P` is perfect (`LieAlgebra.derivedSeries R P 1 = ⊤`), `P` acts surjectively on
   `φ.biderivSpan` (`⁅⊤, φ.biderivSpan⁆ = φ.biderivSpan`), and therefore `φ.biderivSemiDirect` is
   again a perfect Lie `R`-algebra (`derivedSeries_biderivSemiDirect_one_eq_top`).
2. The lifted product `φ.biderivSemiDirectProd` is an $A_{BD}$-structure on `φ.biderivSemiDirect`
   if and only if `φ` is symmetric (`isABDStructure_biderivSemiDirectProd_iff`), and is nonzero if
   and only if `φ` is nonzero (`biderivSemiDirectProd_ne_zero_iff`).
3. Over any field `K`, finite-dimensionality passes from `P` and `M` to `biderivSpan φ` and
   `biderivSemiDirect φ`, yielding the exact equivalence between the existence of a nonzero
   symmetric module-valued Lie biderivation on a finite-dimensional perfect Lie `K`-algebra and the
   existence of a nonzero $A_{BD}$-structure on a finite-dimensional perfect Lie `K`-algebra
   (`exists_ne_zero_isSymm_iff_exists_ne_zero_isABDStructure`), together with its
   universe-polymorphic contrapositive vanishing transfer
   (`eq_zero_of_forall_isABDStructure_eq_zero`).
4. Scalar extension along `AlgebraicClosure K` carries any $A_{BD}$-structure `φ` on `L` to an
   $A_{BD}$-structure on `AlgebraicClosure K ⊗[K] L` (`isABDStructure_algebraicClosure`), evaluates
   on pure tensors as `(ζ₁ * ζ₂) ⊗ₜ φ x₁ x₂` (`baseChange_algebraicClosure_tmul`), is faithful
   (`baseChange_algebraicClosure_ne_zero`), and preserves both perfection
   (`derivedSeries_algebraicClosure_one_eq_top`) and finite-dimensionality
   (`finiteDimensional_algebraicClosure`).

## Main declarations

* `biderivSpan`, `apply_mem_biderivSpan`, `biderivSpan_eq_bot_iff`,
  `top_lie_biderivSpan_eq_self`.
* `biderivSpanDeriv`, `biderivSemiDirect`, `biderivSemiDirectProd`.
* `instFiniteDimensionalBiderivSpan`, `instFiniteDimensionalBiderivSemiDirect`.
* `derivedSeries_biderivSemiDirect_one_eq_top`, `isABDStructure_biderivSemiDirectProd`,
  `isABDStructure_biderivSemiDirectProd_iff`, `biderivSemiDirectProd_eq_zero_iff`,
  `biderivSemiDirectProd_ne_zero_iff`.
* `exists_ne_zero_isSymm_iff_exists_ne_zero_isABDStructure`,
  `eq_zero_of_forall_isABDStructure_eq_zero`.
* `baseChange_algebraicClosure_tmul`, `baseChange_algebraicClosure_eq_zero_iff`,
  `baseChange_algebraicClosure_ne_zero`, `finiteDimensional_algebraicClosure`,
  `isABDStructure_algebraicClosure`, `derivedSeries_algebraicClosure_one_eq_top`,
  `eq_zero_of_forall_algebraicClosure_eq_zero`.

## Source correspondence

* `arXiv:2503.13059v1`, Section 2:
  - Definitions 2.1 and 2.2 — `LieBiderivation`, `LieBiderivation.IsSymm`,
    `LieBiderivation.IsABDStructure`, `LieBiderivation.isABDStructure_iff_isSymm` (imported from
    `PaperLib.Algebra.Lie.Biderivation.Basic`).
  - `\label{Equi}` (Theorem 2.1 and its semidirect construction) —
    `biderivSpan`, `top_lie_biderivSpan_eq_self`, `biderivSpanDeriv`, `biderivSemiDirect`,
    `biderivSemiDirectProd`, `derivedSeries_biderivSemiDirect_one_eq_top`,
    `isABDStructure_biderivSemiDirectProd`, `biderivSemiDirectProd_ne_zero_iff`,
    `exists_ne_zero_isSymm_iff_exists_ne_zero_isABDStructure`,
    `eq_zero_of_forall_isABDStructure_eq_zero`.
* `arXiv:2503.13059v1`, Section 3:
  - `\label{complexif}` (Lemma 3.1) — `baseChange_algebraicClosure_tmul`,
    `baseChange_algebraicClosure_ne_zero`, `finiteDimensional_algebraicClosure`,
    `isABDStructure_algebraicClosure`, `derivedSeries_algebraicClosure_one_eq_top`,
    `eq_zero_of_forall_algebraicClosure_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13059

open _root_.LieBiderivation
open scoped TensorProduct

universe u v w

/-! ### 1. Constructive semidirect lift of a module-valued Lie biderivation -/

section SemiDirectLift

variable {R : Type u} {P : Type v} {M : Type w} [CommRing R] [LieRing P] [LieAlgebra R P]
  [AddCommGroup M] [Module R M] [LieRingModule P M] [LieModule R P M]

/-- The `P`-submodule of `M` generated by all biderivation values `{φ x y | x, y : P}`. -/
def biderivSpan (φ : LieBiderivation R P M) : LieSubmodule R P M :=
  LieSubmodule.lieSpan R P {m : M | ∃ x y : P, φ x y = m}

theorem biderivSpan_def (φ : LieBiderivation R P M) :
    biderivSpan φ = LieSubmodule.lieSpan R P {m : M | ∃ x y : P, φ x y = m} := rfl

/-- Every value `φ x y` belongs to `biderivSpan φ`. -/
@[simp]
theorem apply_mem_biderivSpan (φ : LieBiderivation R P M) (x y : P) :
    φ x y ∈ biderivSpan φ :=
  LieSubmodule.subset_lieSpan ⟨x, y, rfl⟩

/-- `biderivSpan φ` is trivial if and only if `φ = 0`. -/
@[simp]
theorem biderivSpan_eq_bot_iff {φ : LieBiderivation R P M} :
    biderivSpan φ = ⊥ ↔ φ = 0 := by
  rw [biderivSpan_def, LieSubmodule.lieSpan_eq_bot_iff]
  refine ⟨fun h ↦ LieBiderivation.ext fun x y ↦ h (φ x y) ⟨x, y, rfl⟩, ?_⟩
  rintro rfl _ ⟨x, y, rfl⟩
  simp

@[simp]
theorem biderivSpan_zero : biderivSpan (0 : LieBiderivation R P M) = ⊥ :=
  biderivSpan_eq_bot_iff.mpr rfl

/-- If `P` is a perfect Lie `R`-algebra (`LieAlgebra.derivedSeries R P 1 = ⊤`), then the action of
`P` on `biderivSpan φ` satisfies `⁅⊤, biderivSpan φ⁆ = biderivSpan φ`. -/
theorem top_lie_biderivSpan_eq_self {φ : LieBiderivation R P M}
    (hP : LieAlgebra.derivedSeries R P 1 = ⊤) :
    ⁅(⊤ : LieIdeal R P), biderivSpan φ⁆ = biderivSpan φ := by
  refine le_antisymm (LieSubmodule.lie_le_right (biderivSpan φ) ⊤) ?_
  rw [biderivSpan_def, LieSubmodule.lieSpan_le]
  rintro _ ⟨x, y, rfl⟩
  induction TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top hP y using
      Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, v, rfl⟩ := hz
    rw [φ.apply_lie_right x u v]
    exact sub_mem
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (apply_mem_biderivSpan φ x v))
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v) (apply_mem_biderivSpan φ x u))
  | zero => simp
  | add z₁ z₂ _ _ hz₁ hz₂ =>
    rw [map_add]
    exact add_mem hz₁ hz₂
  | smul r z _ hz =>
    rw [map_smul]
    exact SMulMemClass.smul_mem r hz

private lemma mem_span_lie_biderivSpan {φ : LieBiderivation R P M}
    (hP : LieAlgebra.derivedSeries R P 1 = ⊤) (w : biderivSpan φ) :
    w ∈ Submodule.span R {⁅x, n⁆ | (x : P) (n : biderivSpan φ)} := by
  have hw : (w : M) ∈ (⁅(⊤ : LieIdeal R P), biderivSpan φ⁆).toSubmodule := by
    rw [top_lie_biderivSpan_eq_self hP]
    exact w.2
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hw
  have himg : {⁅(x : P), (n : M)⁆ | (x : (⊤ : LieIdeal R P)) (n : biderivSpan φ)} =
      ((biderivSpan φ).incl : biderivSpan φ →ₗ[R] M) ''
        {⁅x, n⁆ | (x : P) (n : biderivSpan φ)} := by
    ext m
    constructor
    · rintro ⟨x, n, rfl⟩
      exact ⟨⁅(x : P), n⁆, ⟨(x : P), n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, n, rfl⟩, rfl⟩
      exact ⟨⟨x, LieSubmodule.mem_top x⟩, n, rfl⟩
  rw [himg, ← Submodule.map_span] at hw
  rcases Submodule.mem_map.mp hw with ⟨w', hw', hval⟩
  exact Subtype.ext hval ▸ hw'

/-- Canonical Lie algebra homomorphism `P →ₗ⁅R⁆ LieDerivation R (AbelianLie (biderivSpan φ))
(AbelianLie (biderivSpan φ))` twisting the abelian Lie algebra `AbelianLie (biderivSpan φ)` by
the `P`-module action `(biderivSpanDeriv φ x) v = ofAbelian ⁅x, ofAbelian.symm v⁆`. -/
def biderivSpanDeriv (φ : LieBiderivation R P M) :
    P →ₗ⁅R⁆ LieDerivation R (AbelianLie (biderivSpan φ)) (AbelianLie (biderivSpan φ)) where
  toFun x :=
    { toLinearMap :=
        { toFun := fun v ↦ AbelianLie.ofAbelian ⁅x, AbelianLie.ofAbelian.symm v⁆
          map_add' := fun u v ↦
            lie_add x (AbelianLie.ofAbelian.symm u) (AbelianLie.ofAbelian.symm v)
          map_smul' := fun r v ↦
            lie_smul r x (AbelianLie.ofAbelian.symm v) }
      leibniz' := fun _ _ ↦ by
        simp only [AbelianLie.lie_eq_zero, map_zero, sub_self] }
  map_add' x y := by
    ext v
    exact add_lie x y (AbelianLie.ofAbelian.symm v)
  map_smul' r x := by
    ext v
    exact smul_lie r x (AbelianLie.ofAbelian.symm v)
  map_lie' {x y} := by
    ext v
    rw [LieDerivation.commutator_apply]
    change AbelianLie.ofAbelian ⁅⁅x, y⁆, AbelianLie.ofAbelian.symm v⁆ =
      AbelianLie.ofAbelian
        (⁅x, ⁅y, AbelianLie.ofAbelian.symm v⁆⁆ - ⁅y, ⁅x, AbelianLie.ofAbelian.symm v⁆⁆)
    congr 1
    rw [leibniz_lie]
    abel

@[simp, grind =]
theorem biderivSpanDeriv_apply (φ : LieBiderivation R P M) (x : P)
    (v : AbelianLie (biderivSpan φ)) :
    biderivSpanDeriv φ x v = AbelianLie.ofAbelian ⁅x, AbelianLie.ofAbelian.symm v⁆ := rfl

/-- Unwrapping `(biderivSpanDeriv φ x) v` via `AbelianLie.ofAbelian.symm` computes the `P`-module
action `⁅x, AbelianLie.ofAbelian.symm v⁆`. -/
@[grind =]
theorem symm_biderivSpanDeriv_apply (φ : LieBiderivation R P M) (x : P)
    (v : AbelianLie (biderivSpan φ)) :
    AbelianLie.ofAbelian.symm (biderivSpanDeriv φ x v) = ⁅x, AbelianLie.ofAbelian.symm v⁆ := rfl

/-- The semidirect sum Lie `R`-algebra `AbelianLie (biderivSpan φ) ⋊⁅biderivSpanDeriv φ⁆ P` with
underlying `R`-module `(AbelianLie (biderivSpan φ)) × P` and bracket
`⁅(v, x), (v', x')⁆ = (⁅x, v'⁆ - ⁅x', v⁆, ⁅x, x'⁆)`. -/
abbrev biderivSemiDirect (φ : LieBiderivation R P M) : Type (max v w) :=
  AbelianLie (biderivSpan φ) ⋊⁅biderivSpanDeriv φ⁆ P

/-- The lifted `R`-bilinear product on `biderivSemiDirect φ` sending `(v, x)` and `(v', x')` to
`inl (ofAbelian ⟨φ x x', apply_mem_biderivSpan φ x x'⟩)`. -/
def biderivSemiDirectProd (φ : LieBiderivation R P M) :
    biderivSemiDirect φ →ₗ[R] biderivSemiDirect φ →ₗ[R] biderivSemiDirect φ :=
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦
      LieAlgebra.SemiDirectSum.inl (biderivSpanDeriv φ)
        (AbelianLie.ofAbelian ⟨φ z₁.right z₂.right, apply_mem_biderivSpan φ z₁.right z₂.right⟩))
    (fun z₁ z₂ z₃ ↦ by
      ext
      · exact congrArg AbelianLie.ofAbelian
          (Subtype.ext (φ.map_add_left z₁.right z₂.right z₃.right))
      · exact (add_zero 0).symm)
    (fun r z₁ z₂ ↦ by
      ext
      · exact congrArg AbelianLie.ofAbelian (Subtype.ext (φ.map_smul_left r z₁.right z₂.right))
      · exact (smul_zero r).symm)
    (fun z₁ z₂ z₃ ↦ by
      ext
      · exact congrArg AbelianLie.ofAbelian (Subtype.ext (map_add (φ z₁.right) z₂.right z₃.right))
      · exact (add_zero 0).symm)
    (fun r z₁ z₂ ↦ by
      ext
      · exact congrArg AbelianLie.ofAbelian (Subtype.ext (map_smul (φ z₁.right) r z₂.right))
      · exact (smul_zero r).symm)

theorem biderivSemiDirectProd_def (φ : LieBiderivation R P M) (z₁ z₂ : biderivSemiDirect φ) :
    biderivSemiDirectProd φ z₁ z₂ =
      LieAlgebra.SemiDirectSum.inl (biderivSpanDeriv φ)
        (AbelianLie.ofAbelian ⟨φ z₁.right z₂.right, apply_mem_biderivSpan φ z₁.right z₂.right⟩) :=
  rfl

@[simp, grind =]
theorem biderivSemiDirectProd_left (φ : LieBiderivation R P M) (z₁ z₂ : biderivSemiDirect φ) :
    (biderivSemiDirectProd φ z₁ z₂).left =
      AbelianLie.ofAbelian ⟨φ z₁.right z₂.right, apply_mem_biderivSpan φ z₁.right z₂.right⟩ :=
  rfl

@[simp, grind =]
theorem biderivSemiDirectProd_right (φ : LieBiderivation R P M) (z₁ z₂ : biderivSemiDirect φ) :
    (biderivSemiDirectProd φ z₁ z₂).right = 0 :=
  rfl

/-- If `P` is a perfect Lie `R`-algebra, then the semidirect sum `biderivSemiDirect φ` is also
perfect (`LieAlgebra.derivedSeries R (biderivSemiDirect φ) 1 = ⊤`). -/
theorem derivedSeries_biderivSemiDirect_one_eq_top {φ : LieBiderivation R P M}
    (hP : LieAlgebra.derivedSeries R P 1 = ⊤) :
    LieAlgebra.derivedSeries R (biderivSemiDirect φ) 1 = ⊤ := by
  refine TauCeti.LieAlgebra.derivedSeries_one_eq_top_of_le_span_lie fun z _ ↦ ?_
  set S : Submodule R (biderivSemiDirect φ) :=
    Submodule.span R {⁅u, v⁆ | (u : biderivSemiDirect φ) (v : biderivSemiDirect φ)}
  let ι : biderivSpan φ →ₗ[R] biderivSemiDirect φ :=
    (LieAlgebra.SemiDirectSum.inl (biderivSpanDeriv φ)).toLinearMap ∘ₗ
      { toFun := AbelianLie.ofAbelian
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hz : z = ι (AbelianLie.ofAbelian.symm z.left) +
      LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) z.right := by
    ext
    · change z.left = z.left + 0
      exact (add_zero z.left).symm
    · exact (zero_add z.right).symm
  rw [hz]
  refine add_mem ?_ ?_
  · refine Submodule.span_induction
      (p := fun w _ ↦ ι w ∈ S)
      (fun _ hw ↦ ?_)
      (by rw [map_zero]; exact zero_mem S)
      (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by rw [map_add]; exact add_mem hw₁ hw₂)
      (fun r w _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem S r hw)
      (mem_span_lie_biderivSpan hP (AbelianLie.ofAbelian.symm z.left))
    obtain ⟨x, n, rfl⟩ := hw
    have hbr : ι ⁅x, n⁆ =
        ⁅LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) x, ι n⁆ := by
      ext
      · change AbelianLie.ofAbelian ⁅x, n⁆ =
          ⁅(0 : AbelianLie (biderivSpan φ)), AbelianLie.ofAbelian n⁆ +
            biderivSpanDeriv φ x (AbelianLie.ofAbelian n) -
            biderivSpanDeriv φ 0 0
        simp
      · exact (lie_zero x).symm
    rw [hbr]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  · refine Submodule.span_induction
      (p := fun x _ ↦ LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) x ∈ S)
      (fun _ hx ↦ ?_)
      (by rw [map_zero]; exact zero_mem S)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact add_mem hx₁ hx₂)
      (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem S r hx)
      (TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top hP z.right)
    obtain ⟨y₁, y₂, rfl⟩ := hx
    rw [LieHom.map_lie]
    exact Submodule.subset_span ⟨_, _, rfl⟩

private lemma biderivSemiDirectProd_apply_lie (φ : LieBiderivation R P M)
    (z₁ z₂ z₃ : biderivSemiDirect φ) :
    biderivSemiDirectProd φ z₁ ⁅z₂, z₃⁆ =
      ⁅biderivSemiDirectProd φ z₁ z₂, z₃⁆ + ⁅z₂, biderivSemiDirectProd φ z₁ z₃⁆ := by
  ext
  · let u₁ : biderivSpan φ :=
      ⟨φ z₁.right z₂.right, apply_mem_biderivSpan φ z₁.right z₂.right⟩
    let u₂ : biderivSpan φ :=
      ⟨φ z₁.right z₃.right, apply_mem_biderivSpan φ z₁.right z₃.right⟩
    have h1 : ⁅biderivSemiDirectProd φ z₁ z₂, z₃⁆.left =
        AbelianLie.ofAbelian (-⁅z₃.right, u₁⁆) := by
      change ⁅AbelianLie.ofAbelian u₁, z₃.left⁆ + biderivSpanDeriv φ 0 z₃.left -
          biderivSpanDeriv φ z₃.right (AbelianLie.ofAbelian u₁) =
        AbelianLie.ofAbelian (-⁅z₃.right, u₁⁆)
      simp only [AbelianLie.lie_eq_zero, map_zero, LieDerivation.zero_apply, add_zero, zero_sub,
        biderivSpanDeriv_apply, Equiv.symm_apply_apply]
      rfl
    have h2 : ⁅z₂, biderivSemiDirectProd φ z₁ z₃⁆.left =
        AbelianLie.ofAbelian ⁅z₂.right, u₂⁆ := by
      change ⁅z₂.left, AbelianLie.ofAbelian u₂⁆ +
          biderivSpanDeriv φ z₂.right (AbelianLie.ofAbelian u₂) -
          biderivSpanDeriv φ 0 z₂.left =
        AbelianLie.ofAbelian ⁅z₂.right, u₂⁆
      simp only [AbelianLie.lie_eq_zero, zero_add, map_zero, LieDerivation.zero_apply, sub_zero,
        biderivSpanDeriv_apply, Equiv.symm_apply_apply]
    rw [LieAlgebra.SemiDirectSum.add_eq_mk, h1, h2, biderivSemiDirectProd_left]
    change AbelianLie.ofAbelian ⟨φ z₁.right ⁅z₂.right, z₃.right⁆, _⟩ =
      AbelianLie.ofAbelian (-⁅z₃.right, u₁⁆ + ⁅z₂.right, u₂⁆)
    refine congrArg AbelianLie.ofAbelian (Subtype.ext ?_)
    change φ z₁.right ⁅z₂.right, z₃.right⁆ =
      -⁅z₃.right, φ z₁.right z₂.right⁆ + ⁅z₂.right, φ z₁.right z₃.right⁆
    rw [φ.apply_lie_right]
    abel
  · simp

/-- If `φ : LieBiderivation R P M` is symmetric, then `biderivSemiDirectProd φ` is an
$A_{BD}$-structure on `biderivSemiDirect φ`. -/
theorem isABDStructure_biderivSemiDirectProd {φ : LieBiderivation R P M}
    (hφ : φ.IsSymm) :
    IsABDStructure (biderivSemiDirectProd φ) := by
  refine ⟨fun z₁ z₂ ↦ ?_, biderivSemiDirectProd_apply_lie φ⟩
  ext
  · simp only [biderivSemiDirectProd_left]
    exact congrArg AbelianLie.ofAbelian (Subtype.ext (hφ z₁.right z₂.right))
  · simp

/-- `biderivSemiDirectProd φ` is an $A_{BD}$-structure on `biderivSemiDirect φ` if and only if `φ`
is symmetric. -/
theorem isABDStructure_biderivSemiDirectProd_iff {φ : LieBiderivation R P M} :
    IsABDStructure (biderivSemiDirectProd φ) ↔ φ.IsSymm := by
  refine ⟨fun h x y ↦ ?_, isABDStructure_biderivSemiDirectProd⟩
  have hxy := congrArg
    (fun z : biderivSemiDirect φ ↦ ((AbelianLie.ofAbelian.symm z.left : biderivSpan φ) : M))
    (h.symm (LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) x)
      (LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) y))
  simpa using hxy

/-- `biderivSemiDirectProd φ` vanishes if and only if `φ = 0`. -/
@[simp]
theorem biderivSemiDirectProd_eq_zero_iff {φ : LieBiderivation R P M} :
    biderivSemiDirectProd φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ LieBiderivation.ext fun x y ↦ ?_, ?_⟩
  · have hxy := congrArg
      (fun z : biderivSemiDirect φ ↦ ((AbelianLie.ofAbelian.symm z.left : biderivSpan φ) : M))
      (congr($h (LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) x)
        (LieAlgebra.SemiDirectSum.inr (biderivSpanDeriv φ) y)))
    simpa [show ((AbelianLie.ofAbelian.symm (0 : AbelianLie (biderivSpan φ)) :
      biderivSpan φ) : M) = 0 from rfl] using hxy
  · rintro rfl
    refine LinearMap.ext₂ fun z₁ z₂ ↦ ?_
    ext
    · exact congrArg AbelianLie.ofAbelian (Subtype.ext (by simp))
    · simp

/-- `biderivSemiDirectProd φ` is nonzero if and only if `φ` is nonzero. -/
theorem biderivSemiDirectProd_ne_zero_iff {φ : LieBiderivation R P M} :
    biderivSemiDirectProd φ ≠ 0 ↔ φ ≠ 0 :=
  not_congr biderivSemiDirectProd_eq_zero_iff

end SemiDirectLift

/-! ### 2. Finite-dimensionality and equivalence with $A_{BD}$-structures -/

section Equivalence

section FiniteDimensionalInstances

variable {K : Type u} {P : Type v} {M : Type w} [Field K] [LieRing P] [LieAlgebra K P]
  [AddCommGroup M] [Module K M] [LieRingModule P M] [LieModule K P M]

/-- When `M` is finite-dimensional over a field `K`, the `P`-submodule `biderivSpan φ` is
finite-dimensional over `K`. -/
instance instFiniteDimensionalBiderivSpan [FiniteDimensional K M] (φ : LieBiderivation K P M) :
    FiniteDimensional K (biderivSpan φ) :=
  FiniteDimensional.of_injective (biderivSpan φ).incl.toLinearMap Subtype.val_injective

/-- When both `P` and `M` are finite-dimensional over a field `K`, the semidirect sum Lie algebra
`biderivSemiDirect φ` is finite-dimensional over `K`. -/
instance instFiniteDimensionalBiderivSemiDirect [FiniteDimensional K P] [FiniteDimensional K M]
    (φ : LieBiderivation K P M) :
    FiniteDimensional K (biderivSemiDirect φ) := by
  let e : biderivSpan φ ≃ₗ[K] AbelianLie (biderivSpan φ) :=
    { toEquiv := AbelianLie.ofAbelian
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin : Module.Finite K (AbelianLie (biderivSpan φ)) := Module.Finite.equiv e
  infer_instance

end FiniteDimensionalInstances

/-- Over any field `K`, there exists a finite-dimensional perfect Lie `K`-algebra `P`, a
finite-dimensional `P`-module `M`, and a nonzero symmetric `φ : LieBiderivation K P M` if and only
if there exists a finite-dimensional perfect Lie `K`-algebra `L` admitting a nonzero
$A_{BD}$-structure `ψ : L →ₗ[K] L →ₗ[K] L`. -/
theorem exists_ne_zero_isSymm_iff_exists_ne_zero_isABDStructure (K : Type u) [Field K] :
    (∃ (P : Type v) (_ : LieRing P) (_ : LieAlgebra K P) (_ : FiniteDimensional K P)
        (M : Type v) (_ : AddCommGroup M) (_ : Module K M)
        (_ : LieRingModule P M) (_ : LieModule K P M) (_ : FiniteDimensional K M)
        (φ : LieBiderivation K P M),
        LieAlgebra.derivedSeries K P 1 = ⊤ ∧ φ.IsSymm ∧ φ ≠ 0) ↔
      (∃ (L : Type v) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
        (ψ : L →ₗ[K] L →ₗ[K] L),
        LieAlgebra.derivedSeries K L 1 = ⊤ ∧ IsABDStructure ψ ∧ ψ ≠ 0) := by
  constructor
  · rintro ⟨P, _, _, _, M, _, _, _, _, _, φ, hP, hSymm, hNe⟩
    exact ⟨biderivSemiDirect φ, inferInstance, inferInstance, inferInstance,
      biderivSemiDirectProd φ, derivedSeries_biderivSemiDirect_one_eq_top hP,
      isABDStructure_biderivSemiDirectProd hSymm,
      biderivSemiDirectProd_ne_zero_iff.mpr hNe⟩
  · rintro ⟨L, _, _, _, ψ, hL, hABD, hNe⟩
    refine ⟨L, inferInstance, inferInstance, inferInstance,
      L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hABD.toLieBiderivation, hL, hABD.isSymm_toLieBiderivation, ?_⟩
    intro h0
    apply hNe
    rw [← hABD.coe_toLieBiderivation, h0, coe_zero]

/-- Contrapositive vanishing transfer: if every finite-dimensional perfect Lie `K`-algebra in
`Type (max v w)` admits only the zero $A_{BD}$-structure, then for every finite-dimensional perfect
Lie `K`-algebra `P : Type v` and every finite-dimensional `P`-module `M : Type w`, every symmetric
`φ : LieBiderivation K P M` vanishes. -/
theorem eq_zero_of_forall_isABDStructure_eq_zero
    {K : Type u} {P : Type v} {M : Type w} [Field K]
    [LieRing P] [LieAlgebra K P] [FiniteDimensional K P]
    [AddCommGroup M] [Module K M] [LieRingModule P M] [LieModule K P M] [FiniteDimensional K M]
    {φ : LieBiderivation K P M} (hφ : φ.IsSymm)
    (hP : LieAlgebra.derivedSeries K P 1 = ⊤)
    (hABD : ∀ (L : Type (max v w)) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
      (ψ : L →ₗ[K] L →ₗ[K] L),
      LieAlgebra.derivedSeries K L 1 = ⊤ → IsABDStructure ψ → ψ = 0) :
    φ = 0 :=
  biderivSemiDirectProd_eq_zero_iff.mp <|
    hABD (biderivSemiDirect φ) (biderivSemiDirectProd φ)
      (derivedSeries_biderivSemiDirect_one_eq_top hP)
      (isABDStructure_biderivSemiDirectProd hφ)

end Equivalence

/-! ### 3. Scalar extension of $A_{BD}$-structures to the algebraic closure -/

section AlgebraicClosureModule

variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L] [Module K L]

/-- Evaluation of `LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ` on pure tensors
`ζ₁ ⊗ₜ[K] x₁` and `ζ₂ ⊗ₜ[K] x₂`. -/
theorem baseChange_algebraicClosure_tmul (φ : L →ₗ[K] L →ₗ[K] L)
    (ζ₁ ζ₂ : AlgebraicClosure K) (x₁ x₂ : L) :
    LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ (ζ₁ ⊗ₜ[K] x₁) (ζ₂ ⊗ₜ[K] x₂) =
      (ζ₁ * ζ₂) ⊗ₜ[K] φ x₁ x₂ :=
  rfl

/-- Scalar extension of a `K`-bilinear product on `L` to `AlgebraicClosure K` vanishes if and only
if the original bilinear product vanishes. -/
@[simp]
theorem baseChange_algebraicClosure_eq_zero_iff {φ : L →ₗ[K] L →ₗ[K] L} :
    LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ = 0 ↔ φ = 0 := by
  refine ⟨fun h0 ↦ LinearMap.ext₂ fun x y ↦ ?_, ?_⟩
  · have hker : LinearMap.ker (Algebra.linearMap K (AlgebraicClosure K)) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K (AlgebraicClosure K)))
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap K (AlgebraicClosure K)) hker
    have h1 : f 1 = 1 := by
      simpa using LinearMap.congr_fun hf (1 : K)
    have hxy := congr($h0 ((1 : AlgebraicClosure K) ⊗ₜ[K] x) ((1 : AlgebraicClosure K) ⊗ₜ[K] y))
    simp only [LinearMap.BilinMap.baseChange_tmul, one_mul, LinearMap.zero_apply] at hxy
    have hret := congrArg ((TensorProduct.lid K L).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id)
      hxy
    simpa [h1] using hret
  · rintro rfl
    refine LinearMap.ext₂ fun u v ↦ ?_
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | tmul b y => simp
      | add _ _ hv₁ hv₂ => simp [hv₁, hv₂]
    | add _ _ hu₁ hu₂ => simp [hu₁, hu₂]

/-- Scalar extension of a nonzero `K`-bilinear product on `L` to `AlgebraicClosure K` remains
nonzero. -/
theorem baseChange_algebraicClosure_ne_zero {φ : L →ₗ[K] L →ₗ[K] L} (hφ : φ ≠ 0) :
    LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ ≠ 0 :=
  baseChange_algebraicClosure_eq_zero_iff.not.mpr hφ

/-- Scalar extension of a finite-dimensional `K`-vector space `L` to `AlgebraicClosure K` is
finite-dimensional over `AlgebraicClosure K`. -/
theorem finiteDimensional_algebraicClosure [FiniteDimensional K L] :
    FiniteDimensional (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L) :=
  inferInstance

end AlgebraicClosureModule

section AlgebraicClosureLie

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- Extending scalars from a field `K` to `AlgebraicClosure K` carries an $A_{BD}$-structure `φ` on
`L` to an $A_{BD}$-structure on `AlgebraicClosure K ⊗[K] L`. -/
theorem isABDStructure_algebraicClosure {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) :
    IsABDStructure (LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ) :=
  hφ.baseChange (A := AlgebraicClosure K)

/-- Scalar extension to `AlgebraicClosure K` preserves perfection of Lie algebras. -/
theorem derivedSeries_algebraicClosure_one_eq_top (hL : LieAlgebra.derivedSeries K L 1 = ⊤) :
    LieAlgebra.derivedSeries (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] L) 1 = ⊤ := by
  rw [LieAlgebra.derivedSeries_baseChange, hL, LieSubmodule.baseChange_top]

/-- Reduction of $A_{BD}$-vanishing from an arbitrary field `K` to `AlgebraicClosure K`: if every
finite-dimensional perfect Lie algebra over `AlgebraicClosure K` in `Type (max u v)` admits only the
zero $A_{BD}$-structure, then every $A_{BD}$-structure on a finite-dimensional perfect Lie
`K`-algebra `L : Type v` vanishes. -/
theorem eq_zero_of_forall_algebraicClosure_eq_zero
    [FiniteDimensional K L] {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ)
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤)
    (hClos : ∀ (L' : Type (max u v)) [LieRing L'] [LieAlgebra (AlgebraicClosure K) L']
      [FiniteDimensional (AlgebraicClosure K) L']
      (ψ : L' →ₗ[AlgebraicClosure K] L' →ₗ[AlgebraicClosure K] L'),
      LieAlgebra.derivedSeries (AlgebraicClosure K) L' 1 = ⊤ → IsABDStructure ψ → ψ = 0) :
    φ = 0 := by
  by_contra hne
  exact baseChange_algebraicClosure_ne_zero hne <|
    hClos (AlgebraicClosure K ⊗[K] L)
      (LinearMap.BilinMap.baseChange (AlgebraicClosure K) φ)
      (derivedSeries_algebraicClosure_one_eq_top hL)
      (isABDStructure_algebraicClosure hφ)

end AlgebraicClosureLie

end Papers.arxiv_2503_13059
