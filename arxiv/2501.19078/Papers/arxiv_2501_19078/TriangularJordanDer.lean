module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.QuasiJordanDer
public import Papers.arxiv_2501_19078.SemiprimeJordanDer
public import PaperLib.RingTheory.Noncommutative.TriangularRing.JordanDerivation
import Mathlib.Tactic.NoncommRing

/-!
# Jordan and Quasi Jordan Derivations of Triangular and Nest Algebras

Formalization of Section 4 (the Zhang–Yu theorem, Corollary 4.5 `\label{Prop_TriQ}`, upper
triangular matrix algebras `T_n(A)`, and nest algebras `T(N)`) of Dominik Benkovič and
Mateja Grašič, *Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_19078.jordanDerSubmodule_triangularAlgebra_eq_derSubmodule`: Zhang–Yu
  theorem (`[ZY]`), `JDer(Tri(A, M, B)) = Der(Tri(A, M, B))` for a faithful `(A, B)`-bimodule
  `M` over a field `F` with `char(F) ≠ 2`.
- `quasiJordanDer_triangularAlgebra_eq_cent_sup_der`: Corollary 4.5, `QJDer(Tri(A, M, B)) =
  Cent(Tri(A, M, B)) ⊔ Der(Tri(A, M, B))`.
- `Papers.arxiv_2501_19078.jordanDerSubmodule_eq_derSubmodule_of_peirceTriangular`: Peirce-corner
  reduction showing `JDer(R) = Der(R)` whenever `R` has a triangular Peirce decomposition
  `(1 - e) * R * e = 0` satisfying `(Lie0_2)`.
- `Papers.arxiv_2501_19078.jordanDerSubmodule_upperTriangularSubalgebra_eq_derSubmodule` and
  `Papers.arxiv_2501_19078.quasiJordanDer_upperTriangularSubalgebra_eq_cent_sup_der`:
  applications to upper triangular matrix algebras `T_n(A)` (`n ≥ 2`).
- `Papers.arxiv_2501_19078.jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_nontrivial_nest`,
  `Papers.arxiv_2501_19078.quasiJordanDer_nestAlgebra_eq_cent_sup_der_of_nontrivial_nest`,
  `Papers.arxiv_2501_19078.jordanDerSubmodule_nestAlgebra_eq_derSubmodule`,
  `Papers.arxiv_2501_19078.quasiJordanDer_nestAlgebra_eq_cent_sup_der`,
  `Papers.arxiv_2501_19078.quasiJordanDer_nestAlgebra_fin2Chain_witness`, and
  `Papers.arxiv_2501_19078.quasiJordanDer_nestAlgebra_fin3Pair_witness`:
  applications to nest algebras `T(N)` (both `T(N) ≠ B(H)` and general `T(N)`) plus concrete
  Hilbert-space witnesses.

## Source correspondence

- `main.tex` lines 686–693 (Section 4, Corollary 4.5
  `\label{Prop_TriQ}`, upper triangular matrix algebras `T_n(A)`, and nest algebras `T(N)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Zhang–Yu Theorem and Corollary 4.5 -/

section TriangularAlgebras

private lemma isTwoTorsionFree_of_module {F X : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup X] [Module F X] : PaperLib.IsTwoTorsionFree X :=
  ⟨fun {x} hx ↦ by
    have hx' : (2 : F) • x = 0 := by rw [two_smul, ← two_nsmul]; exact hx
    have h' := congrArg ((2 : F)⁻¹ • ·) hx'
    simpa only [smul_smul, inv_mul_cancel₀ hchar, one_smul, smul_zero] using h'⟩

/-- Zhang–Yu theorem (2006): for a faithful `(A, B)`-bimodule `M` over a field `F` with `2 ≠ 0`,
every Jordan derivation of `FormalTriangular A B M` is an associative derivation
(`JDer(Tri(A, M, B)) = Der(Tri(A, M, B))`). -/
theorem jordanDerSubmodule_triangularAlgebra_eq_derSubmodule
    {F A B M : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A] [Ring B] [AddCommGroup M]
    [Algebra F A] [Algebra F B] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M]
    [FaithfulSMul A M] [FaithfulSMul Bᵐᵒᵖ M] :
    jordanDerSubmodule F (FormalTriangular A B M) =
      derSubmodule F (FormalTriangular A B M) := by
  refine le_antisymm (fun d hd ↦ ?_) derSubmodule_le_jordanDerSubmodule
  let : PaperLib.IsTwoTorsionFree A := isTwoTorsionFree_of_module hchar
  let : PaperLib.IsTwoTorsionFree B := isTwoTorsionFree_of_module hchar
  let : PaperLib.IsTwoTorsionFree M := isTwoTorsionFree_of_module hchar
  have hjd : PaperLib.AddMonoidHom.IsJordanDerivation d.toAddMonoidHom :=
    jordanDer_map_mul_self hchar hd
  exact mem_derSubmodule.mpr
    (PaperLib.FormalTriangular.isDerivation_of_isJordanDerivation hjd)

/-- For a faithful `(A, B)`-bimodule `M` over a field `F` with `2 ≠ 0`,
`QJDer(Tri(A, M, B)) = Cent(Tri(A, M, B)) ⊔ Der(Tri(A, M, B))`. -/
theorem quasiJordanDer_triangularAlgebra_eq_cent_sup_der
    {F A B M : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A] [Ring B] [AddCommGroup M]
    [Algebra F A] [Algebra F B] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [SMulCommClass A Bᵐᵒᵖ M] [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M]
    [FaithfulSMul A M] [FaithfulSMul Bᵐᵒᵖ M] :
    quasiJordanDerSubmodule F (FormalTriangular A B M) =
      centSubmodule F (FormalTriangular A B M) ⊔
        derSubmodule F (FormalTriangular A B M) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · have : Subsingleton A :=
      ⟨fun _ _ ↦ eq_of_smul_eq_smul (α := M) fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton B :=
      ⟨fun _ _ ↦ MulOpposite.op_injective
        (eq_of_smul_eq_smul (α := M) fun _ ↦ Subsingleton.elim _ _)⟩
    have : Subsingleton (FormalTriangular A B M) :=
      ⟨fun _ _ ↦ by ext <;> exact Subsingleton.elim _ _⟩
    refine le_antisymm (fun _ _ ↦ Submodule.mem_sup_right
      (mem_derSubmodule.mpr fun _ _ ↦ Subsingleton.elim _ _)) (sup_le
        ((centSubmodule_le_jordanCentSubmodule.trans le_sup_left).trans
          sup_jordanCent_jordanDer_le_quasiJordanDer)
        ((derSubmodule_le_jordanDerSubmodule.trans le_sup_right).trans
          sup_jordanCent_jordanDer_le_quasiJordanDer))
  · have hp := satisfiesPeirceAnnCond_iff.mp
      (satisfiesPeirceAnnCond_idemLeft (A := A) (B := B) (M := M))
    rw [quasiJordanDer_eq_cent_sup_jordanDer_of_peirceAnnCond hchar hp.1 hp.2.2.2.1 hp.2.2.2.2,
      jordanDerSubmodule_triangularAlgebra_eq_derSubmodule hchar]

end TriangularAlgebras

/-! ### 2. Peirce-Triangular Reduction and Applications to `T_n(A)` and `T(N)` -/

section PeirceTriangularApplications

private def peirceCornerSubmodule {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (p q : R) : Submodule F R where
  carrier := {x : R | p * x * q = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [mul_add, add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [mul_smul_comm, smul_mul_assoc, hx]

private abbrev PeirceCornerLL {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R] (e : R) :=
  peirceCornerSubmodule (F := F) e e

private abbrev PeirceCornerRR {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R] (e : R) :=
  peirceCornerSubmodule (F := F) (1 - e) (1 - e)

private abbrev PeirceCornerLR {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R] (e : R) :=
  peirceCornerSubmodule (F := F) e (1 - e)

private lemma peirce_left_idem_mul {R : Type*} [Semigroup R] {p q x : R} (hp : p * p = p)
    (hx : p * x * q = x) : p * x = x := by
  calc p * x = p * (p * x * q) := by rw [hx]
    _ = (p * p) * x * q := by simp only [mul_assoc]
    _ = x := by rw [hp, hx]

private lemma peirce_mul_right_idem {R : Type*} [Semigroup R] {p q x : R} (hq : q * q = q)
    (hx : p * x * q = x) : x * q = x := by
  calc x * q = (p * x * q) * q := by rw [hx]
    _ = p * x * (q * q) := by simp only [mul_assoc]
    _ = x := by rw [hq, hx]

private lemma peirceCornerLL_left_mul {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (x : PeirceCornerLL (F := F) e) : e * x.1 = x.1 :=
  peirce_left_idem_mul he.eq x.2

private lemma peirceCornerLL_mul_right {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (x : PeirceCornerLL (F := F) e) : x.1 * e = x.1 :=
  peirce_mul_right_idem he.eq x.2

private lemma peirceCornerRR_left_mul {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (x : PeirceCornerRR (F := F) e) :
    (1 - e) * x.1 = x.1 :=
  peirce_left_idem_mul (by simp only [mul_sub, sub_mul, mul_one, one_mul, he.eq]; abel) x.2

private lemma peirceCornerRR_mul_right {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (x : PeirceCornerRR (F := F) e) :
    x.1 * (1 - e) = x.1 :=
  peirce_mul_right_idem (by simp only [mul_sub, sub_mul, mul_one, one_mul, he.eq]; abel) x.2

private lemma peirceCornerLR_left_mul {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (m : PeirceCornerLR (F := F) e) : e * m.1 = m.1 :=
  peirce_left_idem_mul he.eq m.2

private lemma peirceCornerLR_mul_right {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (m : PeirceCornerLR (F := F) e) :
    m.1 * (1 - e) = m.1 :=
  peirce_mul_right_idem (by simp only [mul_sub, sub_mul, mul_one, one_mul, he.eq]; abel) m.2

private def peirceCornerLR_mk {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {e : R} (he : IsIdempotentElem e) (y : R) : PeirceCornerLR (F := F) e :=
  ⟨e * y * (1 - e), by
    have he' : (1 - e) * (1 - e) = 1 - e := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, he.eq]; abel
    calc e * (e * y * (1 - e)) * (1 - e) = (e * e) * y * ((1 - e) * (1 - e)) := by noncomm_ring
      _ = e * y * (1 - e) := by rw [he.eq, he']⟩

private lemma jordanDerSubmodule_eq_derSubmodule_of_algEquiv {F R S : Type*} [CommSemiring F]
    [Ring R] [Ring S] [Algebra F R] [Algebra F S] (e : R ≃ₐ[F] S)
    (hS : jordanDerSubmodule F S = derSubmodule F S) :
    jordanDerSubmodule F R = derSubmodule F R := by
  refine le_antisymm (fun d hd ↦ ?_) derSubmodule_le_jordanDerSubmodule
  let dS : S →ₗ[F] S := (e.toLinearMap.comp d).comp e.symm.toLinearMap
  have hdS : dS ∈ jordanDerSubmodule F S := by
    refine mem_jordanDerSubmodule.mpr fun x y ↦ ?_
    simp only [dS, LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply]
    have hxy : x ∘ⱼ y = e (e.symm x ∘ⱼ e.symm y) := by
      simp [jordanMul_def, map_add, map_mul]
    rw [hxy, AlgEquiv.symm_apply_apply, mem_jordanDerSubmodule.mp hd]
    simp only [jordanMul_def, map_add, map_mul, AlgEquiv.apply_symm_apply]
  rw [hS, mem_derSubmodule] at hdS
  refine mem_derSubmodule.mpr fun x y ↦ ?_
  have h1 := congrArg e.symm (hdS (e x) (e y))
  simp only [dS, LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
    ← map_mul, AlgEquiv.symm_apply_apply, map_add] at h1
  exact h1

/-- If a unital `F`-algebra `R` over a field `F` with `2 ≠ 0` possesses a Peirce-triangular
nontrivial idempotent `e` satisfying the Peirce annihilation conditions and `(1 - e) * R * e = 0`,
then `R` is isomorphic to `FormalTriangular (e R e) ((1 - e) R (1 - e)) (e R (1 - e))` and
`JDer(R) = Der(R)`. -/
theorem jordanDerSubmodule_eq_derSubmodule_of_peirceTriangular
    {F R : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring R] [Algebra F R]
    {e : R} (he : SatisfiesPeirceAnnCond e) (hbotLeft : ∀ x : R, (1 - e) * x * e = 0) :
    jordanDerSubmodule F R = derSubmodule F R := by
  obtain ⟨heidem, _, _, hannL, hannR⟩ := satisfiesPeirceAnnCond_iff.mp he
  have he'idem : (1 - e) * (1 - e) = 1 - e := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, heidem.eq]; abel
  let : Ring (PeirceCornerLL (F := F) e) :=
    { one := ⟨e, by calc e * e * e = (e * e) * e := rfl
                        _ = e := by rw [heidem.eq, heidem.eq]⟩
      mul := fun x y ↦ ⟨x.1 * y.1, by
        calc e * (x.1 * y.1) * e = (e * x.1) * (y.1 * e) := by noncomm_ring
          _ = x.1 * y.1 := by rw [peirceCornerLL_left_mul heidem, peirceCornerLL_mul_right heidem]⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      one_mul := fun x ↦ Subtype.ext (peirceCornerLL_left_mul heidem x)
      mul_one := fun x ↦ Subtype.ext (peirceCornerLL_mul_right heidem x)
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1)
      zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
      mul_zero := fun x ↦ Subtype.ext (mul_zero x.1) }
  let : Algebra F (PeirceCornerLL (F := F) e) :=
    { algebraMap :=
        { toFun := fun c ↦ ⟨c • e, by
            change e * (c • e) * e = c • e
            rw [mul_smul_comm, smul_mul_assoc, heidem.eq, heidem.eq]⟩
          map_one' := Subtype.ext (one_smul F e)
          map_mul' := fun c₁ c₂ ↦ Subtype.ext (by
            change (c₁ * c₂) • e = (c₁ • e) * (c₂ • e)
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, heidem.eq])
          map_zero' := Subtype.ext (zero_smul F e)
          map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ e) }
      commutes' := fun c x ↦ Subtype.ext (by
        change (c • e) * x.1 = x.1 * (c • e)
        rw [smul_mul_assoc, mul_smul_comm, peirceCornerLL_left_mul heidem,
          peirceCornerLL_mul_right heidem])
      smul_def' := fun c x ↦ Subtype.ext (by
        change c • x.1 = (c • e) * x.1
        rw [smul_mul_assoc, peirceCornerLL_left_mul heidem]) }
  let : Ring (PeirceCornerRR (F := F) e) :=
    { one := ⟨1 - e, by calc (1 - e) * (1 - e) * (1 - e) = ((1 - e) * (1 - e)) * (1 - e) := rfl
                            _ = 1 - e := by rw [he'idem, he'idem]⟩
      mul := fun x y ↦ ⟨x.1 * y.1, by
        calc (1 - e) * (x.1 * y.1) * (1 - e) = ((1 - e) * x.1) * (y.1 * (1 - e)) := by noncomm_ring
          _ = x.1 * y.1 := by rw [peirceCornerRR_left_mul heidem, peirceCornerRR_mul_right heidem]⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      one_mul := fun x ↦ Subtype.ext (peirceCornerRR_left_mul heidem x)
      mul_one := fun x ↦ Subtype.ext (peirceCornerRR_mul_right heidem x)
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.1 y.1 z.1)
      zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
      mul_zero := fun x ↦ Subtype.ext (mul_zero x.1) }
  let : Algebra F (PeirceCornerRR (F := F) e) :=
    { algebraMap :=
        { toFun := fun c ↦ ⟨c • (1 - e), by
            change (1 - e) * (c • (1 - e)) * (1 - e) = c • (1 - e)
            rw [mul_smul_comm, smul_mul_assoc, he'idem, he'idem]⟩
          map_one' := Subtype.ext (one_smul F (1 - e))
          map_mul' := fun c₁ c₂ ↦ Subtype.ext (by
            change (c₁ * c₂) • (1 - e) = (c₁ • (1 - e)) * (c₂ • (1 - e))
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, he'idem])
          map_zero' := Subtype.ext (zero_smul F (1 - e))
          map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ (1 - e)) }
      commutes' := fun c x ↦ Subtype.ext (by
        change (c • (1 - e)) * x.1 = x.1 * (c • (1 - e))
        rw [smul_mul_assoc, mul_smul_comm, peirceCornerRR_left_mul heidem,
          peirceCornerRR_mul_right heidem])
      smul_def' := fun c x ↦ Subtype.ext (by
        change c • x.1 = (c • (1 - e)) * x.1
        rw [smul_mul_assoc, peirceCornerRR_left_mul heidem]) }
  let : Module (PeirceCornerLL (F := F) e) (PeirceCornerLR (F := F) e) :=
    { smul := fun a m ↦ ⟨a.1 * m.1, by
        calc e * (a.1 * m.1) * (1 - e) = (e * a.1) * (m.1 * (1 - e)) := by noncomm_ring
          _ = a.1 * m.1 := by rw [peirceCornerLL_left_mul heidem, peirceCornerLR_mul_right heidem]⟩
      one_smul := fun m ↦ Subtype.ext (peirceCornerLR_left_mul heidem m)
      mul_smul := fun a₁ a₂ m ↦ Subtype.ext (mul_assoc a₁.1 a₂.1 m.1)
      smul_zero := fun a ↦ Subtype.ext (mul_zero a.1)
      smul_add := fun a m₁ m₂ ↦ Subtype.ext (left_distrib a.1 m₁.1 m₂.1)
      add_smul := fun a₁ a₂ m ↦ Subtype.ext (right_distrib a₁.1 a₂.1 m.1)
      zero_smul := fun m ↦ Subtype.ext (zero_mul m.1) }
  let : Module (PeirceCornerRR (F := F) e)ᵐᵒᵖ (PeirceCornerLR (F := F) e) :=
    { smul := fun b m ↦ ⟨m.1 * b.unop.1, by
        calc e * (m.1 * b.unop.1) * (1 - e) = (e * m.1) * (b.unop.1 * (1 - e)) := by noncomm_ring
          _ = m.1 * b.unop.1 := by
            rw [peirceCornerLR_left_mul heidem, peirceCornerRR_mul_right heidem]⟩
      one_smul := fun m ↦ Subtype.ext (peirceCornerLR_mul_right heidem m)
      mul_smul := fun b₁ b₂ m ↦ Subtype.ext (mul_assoc m.1 b₂.unop.1 b₁.unop.1).symm
      smul_zero := fun b ↦ Subtype.ext (zero_mul b.unop.1)
      smul_add := fun b m₁ m₂ ↦ Subtype.ext (right_distrib m₁.1 m₂.1 b.unop.1)
      add_smul := fun b₁ b₂ m ↦ Subtype.ext (left_distrib m.1 b₁.unop.1 b₂.unop.1)
      zero_smul := fun m ↦ Subtype.ext (mul_zero m.1) }
  have : SMulCommClass (PeirceCornerLL (F := F) e) (PeirceCornerRR (F := F) e)ᵐᵒᵖ
      (PeirceCornerLR (F := F) e) :=
    ⟨fun a b m ↦ Subtype.ext (mul_assoc a.1 m.1 b.unop.1).symm⟩
  have : IsScalarTower F (PeirceCornerLL (F := F) e) (PeirceCornerLR (F := F) e) :=
    ⟨fun c a m ↦ Subtype.ext (smul_mul_assoc c a.1 m.1)⟩
  have : IsScalarTower F (PeirceCornerRR (F := F) e)ᵐᵒᵖ (PeirceCornerLR (F := F) e) :=
    ⟨fun c b m ↦ Subtype.ext (mul_smul_comm c m.1 b.unop.1)⟩
  have : FaithfulSMul (PeirceCornerLL (F := F) e) (PeirceCornerLR (F := F) e) := by
    refine ⟨fun {a₁ a₂} h ↦ Subtype.ext ?_⟩
    have hdiff : e * (a₁.1 - a₂.1) * e = 0 := by
      refine hannL (a₁.1 - a₂.1) (fun y ↦ ?_) (fun y ↦ by rw [hbotLeft y, zero_mul])
      have hm := congrArg Subtype.val (h (peirceCornerLR_mk heidem y))
      change a₁.1 * (e * y * (1 - e)) = a₂.1 * (e * y * (1 - e)) at hm
      have hsub : (a₁.1 - a₂.1) * (e * y * (1 - e)) = 0 := by
        rw [sub_mul]; exact sub_eq_zero.mpr hm
      rwa [← a₁.2, ← a₂.2, ← sub_mul, ← mul_sub] at hsub
    rw [← a₁.2, ← a₂.2, ← sub_eq_zero, ← sub_mul, ← mul_sub]
    exact hdiff
  have : FaithfulSMul (PeirceCornerRR (F := F) e)ᵐᵒᵖ (PeirceCornerLR (F := F) e) := by
    refine ⟨fun {b₁ b₂} h ↦ MulOpposite.unop_injective (Subtype.ext ?_)⟩
    have hdiff : (1 - e) * (b₁.unop.1 - b₂.unop.1) * (1 - e) = 0 := by
      refine hannR (b₁.unop.1 - b₂.unop.1) (fun y ↦ ?_) (fun y ↦ by rw [hbotLeft y, mul_zero])
      have hm := congrArg Subtype.val (h (peirceCornerLR_mk heidem y))
      change (e * y * (1 - e)) * b₁.unop.1 = (e * y * (1 - e)) * b₂.unop.1 at hm
      calc (e * y * (1 - e)) * ((1 - e) * (b₁.unop.1 - b₂.unop.1) * (1 - e))
          = (e * y * (1 - e)) * ((1 - e) * b₁.unop.1 * (1 - e) -
              (1 - e) * b₂.unop.1 * (1 - e)) := by noncomm_ring
        _ = (e * y * (1 - e)) * (b₁.unop.1 - b₂.unop.1) := by rw [b₁.unop.2, b₂.unop.2]
        _ = (e * y * (1 - e)) * b₁.unop.1 - (e * y * (1 - e)) * b₂.unop.1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hm
    have hsub0 : b₁.unop.1 - b₂.unop.1 = 0 := by
      calc b₁.unop.1 - b₂.unop.1 = (1 - e) * b₁.unop.1 * (1 - e) -
            (1 - e) * b₂.unop.1 * (1 - e) := by rw [b₁.unop.2, b₂.unop.2]
        _ = (1 - e) * (b₁.unop.1 - b₂.unop.1) * (1 - e) := by noncomm_ring
        _ = 0 := hdiff
    exact sub_eq_zero.mp hsub0
  let φ : R ≃ₐ[F]
      FormalTriangular (PeirceCornerLL (F := F) e) (PeirceCornerRR (F := F) e)
        (PeirceCornerLR (F := F) e) :=
    { toFun := fun x ↦
        ⟨⟨e * x * e, by
            calc e * (e * x * e) * e = (e * e) * x * (e * e) := by noncomm_ring
              _ = e * x * e := by rw [heidem.eq]⟩,
         ⟨e * x * (1 - e), by
            calc e * (e * x * (1 - e)) * (1 - e) = (e * e) * x * ((1 - e) * (1 - e)) := by
                  noncomm_ring
              _ = e * x * (1 - e) := by rw [heidem.eq, he'idem]⟩,
         ⟨(1 - e) * x * (1 - e), by
            calc (1 - e) * ((1 - e) * x * (1 - e)) * (1 - e) =
                  ((1 - e) * (1 - e)) * x * ((1 - e) * (1 - e)) := by noncomm_ring
              _ = (1 - e) * x * (1 - e) := by rw [he'idem]⟩⟩
      invFun := fun t ↦ t.fst.1 + t.offDiag.1 + t.snd.1
      left_inv := fun x ↦ by
        calc e * x * e + e * x * (1 - e) + (1 - e) * x * (1 - e)
            = (e + (1 - e)) * x * (e + (1 - e)) - (1 - e) * x * e := by noncomm_ring
          _ = x := by simp [hbotLeft x]
      right_inv := fun t ↦ by
        have h10 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, heidem.eq, sub_self]
        have h01 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, heidem.eq, sub_self]
        have hm_e : e * t.offDiag.1 * e = 0 := by
          rw [← peirceCornerLR_mul_right heidem t.offDiag, mul_assoc, mul_assoc, h10, mul_zero,
            mul_zero]
        have hs_e : e * t.snd.1 * e = 0 := by
          rw [← peirceCornerRR_left_mul heidem t.snd, ← mul_assoc e (1 - e), h01, zero_mul,
            zero_mul]
        have hf_e' : e * t.fst.1 * (1 - e) = 0 := by
          rw [← peirceCornerLL_mul_right heidem t.fst, mul_assoc, mul_assoc, h01, mul_zero,
            mul_zero]
        have hs_e' : e * t.snd.1 * (1 - e) = 0 := by
          rw [← peirceCornerRR_left_mul heidem t.snd, ← mul_assoc e (1 - e), h01, zero_mul,
            zero_mul]
        have hf_r : (1 - e) * t.fst.1 * (1 - e) = 0 := by
          rw [← peirceCornerLL_left_mul heidem t.fst, ← mul_assoc (1 - e) e, h10, zero_mul,
            zero_mul]
        have hm_r : (1 - e) * t.offDiag.1 * (1 - e) = 0 := by
          rw [← peirceCornerLR_left_mul heidem t.offDiag, ← mul_assoc (1 - e) e, h10, zero_mul,
            zero_mul]
        ext
        · change e * (t.fst.1 + t.offDiag.1 + t.snd.1) * e = t.fst.1
          calc e * (t.fst.1 + t.offDiag.1 + t.snd.1) * e
              = e * t.fst.1 * e + e * t.offDiag.1 * e + e * t.snd.1 * e := by noncomm_ring
            _ = t.fst.1 := by rw [t.fst.2, hm_e, hs_e, add_zero, add_zero]
        · change e * (t.fst.1 + t.offDiag.1 + t.snd.1) * (1 - e) = t.offDiag.1
          calc e * (t.fst.1 + t.offDiag.1 + t.snd.1) * (1 - e)
              = e * t.fst.1 * (1 - e) + e * t.offDiag.1 * (1 - e) +
                  e * t.snd.1 * (1 - e) := by noncomm_ring
            _ = t.offDiag.1 := by rw [hf_e', t.offDiag.2, hs_e', zero_add, add_zero]
        · change (1 - e) * (t.fst.1 + t.offDiag.1 + t.snd.1) * (1 - e) = t.snd.1
          calc (1 - e) * (t.fst.1 + t.offDiag.1 + t.snd.1) * (1 - e)
              = (1 - e) * t.fst.1 * (1 - e) + (1 - e) * t.offDiag.1 * (1 - e) +
                  (1 - e) * t.snd.1 * (1 - e) := by noncomm_ring
            _ = t.snd.1 := by rw [hf_r, hm_r, t.snd.2, zero_add, zero_add]
      map_mul' := fun x y ↦ by
        have hmul_ee (u v w : R) : (u * e) * (e * v * w) = u * e * v * w := by
          calc (u * e) * (e * v * w) = u * (e * e) * v * w := by noncomm_ring
            _ = u * e * v * w := by rw [heidem.eq]
        have hmul_rr (u v w : R) : (u * (1 - e)) * ((1 - e) * v * w) = u * (1 - e) * v * w := by
          calc (u * (1 - e)) * ((1 - e) * v * w) = u * ((1 - e) * (1 - e)) * v * w := by
                noncomm_ring
            _ = u * (1 - e) * v * w := by rw [he'idem]
        ext
        · change e * (x * y) * e = (e * x * e) * (e * y * e)
          calc e * (x * y) * e
              = e * (x * (e + (1 - e)) * y) * e := by simp
            _ = e * x * e * y * e + e * x * (1 - e) * y * e := by noncomm_ring
            _ = (e * x * e) * (e * y * e) + (e * x * (1 - e)) * ((1 - e) * y * e) := by
                rw [hmul_ee (e * x) y e, hmul_rr (e * x) y e]
            _ = (e * x * e) * (e * y * e) := by rw [hbotLeft y, mul_zero, add_zero]
        · change e * (x * y) * (1 - e) =
            (e * x * e) * (e * y * (1 - e)) + (e * x * (1 - e)) * ((1 - e) * y * (1 - e))
          calc e * (x * y) * (1 - e)
              = e * (x * (e + (1 - e)) * y) * (1 - e) := by simp
            _ = e * x * e * y * (1 - e) + e * x * (1 - e) * y * (1 - e) := by noncomm_ring
            _ = (e * x * e) * (e * y * (1 - e)) +
                  (e * x * (1 - e)) * ((1 - e) * y * (1 - e)) := by
                rw [hmul_ee (e * x) y (1 - e), hmul_rr (e * x) y (1 - e)]
        · change (1 - e) * (x * y) * (1 - e) = ((1 - e) * x * (1 - e)) * ((1 - e) * y * (1 - e))
          calc (1 - e) * (x * y) * (1 - e)
              = (1 - e) * (x * (e + (1 - e)) * y) * (1 - e) := by simp
            _ = (1 - e) * x * e * y * (1 - e) + (1 - e) * x * (1 - e) * y * (1 - e) := by
                noncomm_ring
            _ = ((1 - e) * x * e) * (e * y * (1 - e)) +
                  ((1 - e) * x * (1 - e)) * ((1 - e) * y * (1 - e)) := by
                rw [hmul_ee ((1 - e) * x) y (1 - e), hmul_rr ((1 - e) * x) y (1 - e)]
            _ = ((1 - e) * x * (1 - e)) * ((1 - e) * y * (1 - e)) := by
                rw [hbotLeft x, zero_mul, zero_add]
      map_add' := fun x y ↦ by ext <;> simp [mul_add, add_mul]
      commutes' := fun c ↦ by
        have h01 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, heidem.eq, sub_self]
        ext
        · change e * (algebraMap F R c) * e = (c • e)
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, heidem.eq]
        · change e * (algebraMap F R c) * (1 - e) = 0
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, h01,
            smul_zero]
        · change (1 - e) * (algebraMap F R c) * (1 - e) = c • (1 - e)
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, he'idem] }
  exact jordanDerSubmodule_eq_derSubmodule_of_algEquiv φ
    (jordanDerSubmodule_triangularAlgebra_eq_derSubmodule hchar)

private lemma quasiJordanDer_eq_cent_sup_der_of_peirceAnnCond_and_eq {F R : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring R] [Algebra F R] {e : R} (he : SatisfiesPeirceAnnCond e)
    (hjder : jordanDerSubmodule F R = derSubmodule F R) :
    quasiJordanDerSubmodule F R = centSubmodule F R ⊔ derSubmodule F R := by
  have hp := satisfiesPeirceAnnCond_iff.mp he
  rw [quasiJordanDer_eq_cent_sup_jordanDer_of_peirceAnnCond hchar hp.1 hp.2.2.2.1 hp.2.2.2.2,
    hjder]

/-- For `n ≥ 2` and any unital `F`-algebra `A` over a field `F` with `2 ≠ 0`, every Jordan
derivation of the upper triangular matrix algebra `T_n(A)` is an associative derivation
(`JDer(T_n(A)) = Der(T_n(A))`). -/
theorem jordanDerSubmodule_upperTriangularSubalgebra_eq_derSubmodule
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) :
    jordanDerSubmodule F (upperTriangularSubalgebra F A n) =
      derSubmodule F (upperTriangularSubalgebra F A n) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (upperTriangularSubalgebra F A n) :=
      ⟨fun _ _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)⟩
    exact le_antisymm (fun d _ ↦ mem_derSubmodule.mpr fun _ _ ↦ Subsingleton.elim _ _)
      derSubmodule_le_jordanDerSubmodule
  · let i₀ : Fin n := ⟨0, by omega⟩
    refine jordanDerSubmodule_eq_derSubmodule_of_peirceTriangular hchar
      (satisfiesPeirceAnnCond_upperTriangular hn) fun x ↦ ?_
    ext r c
    change ((1 - Matrix.single i₀ i₀ (1 : A)) * (x : Matrix (Fin n) (Fin n) A) *
      Matrix.single i₀ i₀ (1 : A)) r c = 0
    simp only [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
    by_cases hc : c = i₀
    · subst hc
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, and_self]
        by_cases hr : r = i₀
        · subst hr; simp
        · have hxri₀ : (x : Matrix (Fin n) (Fin n) A) r i₀ = 0 :=
            mem_upperTriangularSubalgebra_iff.mp x.2 (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr))
          rw [Finset.sum_eq_single r]
          · simp [hxri₀]
          · intro k _ _; simp [Ne.symm hr]
          · intro hr'; exact absurd (Finset.mem_univ r) hr'
      · intro k _ hki; simp [hki.symm]
      · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
    · simp [Ne.symm hc]

/-- For `n ≥ 2` and any unital `F`-algebra `A` over a field `F` with `2 ≠ 0`,
`QJDer(T_n(A)) = Cent(T_n(A)) ⊔ Der(T_n(A))`. -/
theorem quasiJordanDer_upperTriangularSubalgebra_eq_cent_sup_der
    {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) :
    quasiJordanDerSubmodule F (upperTriangularSubalgebra F A n) =
      centSubmodule F (upperTriangularSubalgebra F A n) ⊔
        derSubmodule F (upperTriangularSubalgebra F A n) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (upperTriangularSubalgebra F A n) :=
      ⟨fun _ _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)⟩
    refine le_antisymm (fun _ _ ↦ Submodule.mem_sup_right
      (mem_derSubmodule.mpr fun _ _ ↦ Subsingleton.elim _ _)) (sup_le
        ((centSubmodule_le_jordanCentSubmodule.trans le_sup_left).trans
          sup_jordanCent_jordanDer_le_quasiJordanDer)
        ((derSubmodule_le_jordanDerSubmodule.trans le_sup_right).trans
          sup_jordanCent_jordanDer_le_quasiJordanDer))
  · exact quasiJordanDer_eq_cent_sup_der_of_peirceAnnCond_and_eq hchar
      (satisfiesPeirceAnnCond_upperTriangular hn)
      (jordanDerSubmodule_upperTriangularSubalgebra_eq_derSubmodule hchar hn)

/-- If `N` is a nest on a complex Hilbert space `H` containing a nontrivial subspace `P ∈ N`
(`P ≠ ⊥`, `P ≠ ⊤`), then every Jordan derivation of `T(N)` is an associative derivation
(`JDer(T(N)) = Der(T(N))`). -/
theorem jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_nontrivial_nest
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N)
    {P : ClosedSubmodule ℂ H} (hPN : P ∈ N) (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤) :
    jordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      derSubmodule ℂ (NestAlgebra.nestAlgebra N) := by
  refine jordanDerSubmodule_eq_derSubmodule_of_peirceTriangular two_ne_zero
    (satisfiesPeirceAnnCond_nestAlgebra_proj hN hPN hPbot hPtop) fun T ↦ ?_
  ext u
  have hfix : P.proj ((T : H →L[ℂ] H) (P.proj u)) = (T : H →L[ℂ] H) (P.proj u) :=
    (ClosedSubmodule.proj_apply_eq_self_iff P).mpr
      (T.2 P hPN (P.proj u) (ClosedSubmodule.proj_apply_mem P u))
  change (1 - P.proj) ((T : H →L[ℂ] H) (P.proj u)) = 0
  simp only [sub_apply, one_apply_eq_self, hfix, sub_self]

/-- If `N` is a nest on a complex Hilbert space `H` containing a nontrivial subspace `P ∈ N`
(`P ≠ ⊥`, `P ≠ ⊤`), then `QJDer(T(N)) = Cent(T(N)) ⊔ Der(T(N))`. -/
theorem quasiJordanDer_nestAlgebra_eq_cent_sup_der_of_nontrivial_nest
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N)
    {P : ClosedSubmodule ℂ H} (hPN : P ∈ N) (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤) :
    quasiJordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      centSubmodule ℂ (NestAlgebra.nestAlgebra N) ⊔
        derSubmodule ℂ (NestAlgebra.nestAlgebra N) :=
  quasiJordanDer_eq_cent_sup_der_of_peirceAnnCond_and_eq two_ne_zero
    (satisfiesPeirceAnnCond_nestAlgebra_proj hN hPN hPbot hPtop)
    (jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_nontrivial_nest hN hPN hPbot hPtop)

private lemma exists_nontrivial_mem_of_nestAlgebra_ne_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : Set (ClosedSubmodule ℂ H)} (hne : NestAlgebra.nestAlgebra N ≠ ⊤) :
    ∃ P ∈ N, P ≠ ⊥ ∧ P ≠ ⊤ := by
  have hnot : ∃ T : H →L[ℂ] H, T ∉ NestAlgebra.nestAlgebra N := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun T _ ↦ hall T)
  obtain ⟨T, hT⟩ := hnot
  rw [NestAlgebra.mem_nestAlgebra_iff] at hT
  push Not at hT
  obtain ⟨P, hPN, x, hxP, hxTP⟩ := hT
  refine ⟨P, hPN, ?_, ?_⟩
  · rintro rfl
    rw [ClosedSubmodule.mem_bot] at hxP
    subst hxP
    exact hxTP (by simp)
  · rintro rfl
    exact hxTP Submodule.mem_top

/-- Whenever a nest `N` on a complex Hilbert space `H` has proper nest algebra `T(N) ≠ B(H)`,
`JDer(T(N)) = Der(T(N))`. -/
theorem jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_ne_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N)
    (hne : NestAlgebra.nestAlgebra N ≠ ⊤) :
    jordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      derSubmodule ℂ (NestAlgebra.nestAlgebra N) := by
  obtain ⟨P, hPN, hPbot, hPtop⟩ := exists_nontrivial_mem_of_nestAlgebra_ne_top hne
  exact jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_nontrivial_nest hN hPN hPbot hPtop

/-- Whenever a nest `N` on a complex Hilbert space `H` has proper nest algebra `T(N) ≠ B(H)`,
`QJDer(T(N)) = Cent(T(N)) ⊔ Der(T(N))`. -/
theorem quasiJordanDer_nestAlgebra_eq_cent_sup_der_of_ne_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N)
    (hne : NestAlgebra.nestAlgebra N ≠ ⊤) :
    quasiJordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      centSubmodule ℂ (NestAlgebra.nestAlgebra N) ⊔
        derSubmodule ℂ (NestAlgebra.nestAlgebra N) := by
  obtain ⟨P, hPN, hPbot, hPtop⟩ := exists_nontrivial_mem_of_nestAlgebra_ne_top hne
  exact quasiJordanDer_nestAlgebra_eq_cent_sup_der_of_nontrivial_nest hN hPN hPbot hPtop

/-- For any nest `N` on a nontrivial complex Hilbert space `H` (covering both `T(N) ≠ B(H)` and
`T(N) = B(H)`), `JDer(T(N)) = Der(T(N))`. -/
theorem jordanDerSubmodule_nestAlgebra_eq_derSubmodule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N) :
    jordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      derSubmodule ℂ (NestAlgebra.nestAlgebra N) := by
  by_cases htop : NestAlgebra.nestAlgebra N = ⊤
  · have hsub : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆
        (NestAlgebra.nestAlgebra N : Set (H →L[ℂ] H)) := by
      rw [htop]
      intro T _
      trivial
    have : IsPrimeRing (NestAlgebra.nestAlgebra N) :=
      (NestAlgebra.nestAlgebra N).isPrimeRing_of_finiteRankTwoSidedIdeal_le hsub
    exact jordanDerSubmodule_eq_derSubmodule_of_isSemiprimeRing two_ne_zero
  · exact jordanDerSubmodule_nestAlgebra_eq_derSubmodule_of_ne_top hN htop

/-- For any nest `N` on a nontrivial complex Hilbert space `H` (covering both `T(N) ≠ B(H)` and
`T(N) = B(H)`), `QJDer(T(N)) = Cent(T(N)) ⊔ Der(T(N))`. -/
theorem quasiJordanDer_nestAlgebra_eq_cent_sup_der
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {N : Set (ClosedSubmodule ℂ H)} (hN : SubspaceLattice.IsNest N) :
    quasiJordanDerSubmodule ℂ (NestAlgebra.nestAlgebra N) =
      centSubmodule ℂ (NestAlgebra.nestAlgebra N) ⊔
        derSubmodule ℂ (NestAlgebra.nestAlgebra N) := by
  by_cases htop : NestAlgebra.nestAlgebra N = ⊤
  · have hsub : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆
        (NestAlgebra.nestAlgebra N : Set (H →L[ℂ] H)) := by
      rw [htop]
      intro T _
      trivial
    have : IsPrimeRing (NestAlgebra.nestAlgebra N) :=
      (NestAlgebra.nestAlgebra N).isPrimeRing_of_finiteRankTwoSidedIdeal_le hsub
    exact quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing two_ne_zero
  · exact quasiJordanDer_nestAlgebra_eq_cent_sup_der_of_ne_top hN htop

/-- Concrete intended-domain witness on `EuclideanSpace ℂ (Fin 2)` for the proper nontrivial
nest `{⊥, SubspaceLattice.fin2Axis0 ℂ, ⊤}` (`SubspaceLattice.isNest_fin2Chain ℂ`). -/
theorem quasiJordanDer_nestAlgebra_fin2Chain_witness :
    quasiJordanDerSubmodule ℂ
        (NestAlgebra.nestAlgebra
          ({⊥, SubspaceLattice.fin2Axis0 ℂ, ⊤} :
            Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))))) =
      centSubmodule ℂ
          (NestAlgebra.nestAlgebra
            ({⊥, SubspaceLattice.fin2Axis0 ℂ, ⊤} :
              Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))))) ⊔
        derSubmodule ℂ
          (NestAlgebra.nestAlgebra
            ({⊥, SubspaceLattice.fin2Axis0 ℂ, ⊤} :
              Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))))) :=
  quasiJordanDer_nestAlgebra_eq_cent_sup_der (SubspaceLattice.isNest_fin2Chain ℂ)

/-- Concrete intended-domain witness on `EuclideanSpace ℂ (Fin 3)` for the inline nest
`{⊥, ⊤}`, confirming typeclass synthesis of `centSubmodule ⊔ derSubmodule`. -/
theorem quasiJordanDer_nestAlgebra_fin3Pair_witness :
    quasiJordanDerSubmodule ℂ
        (NestAlgebra.nestAlgebra
          ({⊥, ⊤} : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 3))))) =
      centSubmodule ℂ
          (NestAlgebra.nestAlgebra
            ({⊥, ⊤} : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 3))))) ⊔
        derSubmodule ℂ
          (NestAlgebra.nestAlgebra
            ({⊥, ⊤} : Set (ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 3))))) :=
  quasiJordanDer_nestAlgebra_eq_cent_sup_der SubspaceLattice.isNest_pair_bot_top

end PeirceTriangularApplications

end Papers.arxiv_2501_19078
