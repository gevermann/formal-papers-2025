module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20735.GNYBEDuality
public import Papers.arxiv_2505_20735.SemidirectEmbedding
public import Papers.arxiv_2505_20735.TensorENYBE

/-!
# Extended $\mathcal{O}$-Operators, Generalized $\mathcal{O}$-Operators, and GNYBES

Formalization of Section 4 (Lemma 4.3 through Corollary 4.9) of Jianfeng Yu and Yanyong Hong,
*Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras*,
`arXiv:2505.20735v1` (`Extended_O-operator-5-26-new.tex`,
lines 2714–3026):

1. **Lemma 4.3**: explicit coadjoint formulas for `coboundaryDualMul`
   (`coboundaryDualMul_eq_neg_add`, `coboundaryDualMul_eq_of_isInvariantTensor_symmPart`,
   `coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isInvariantTensor_symmPart`).
2. **Corollary 4.4**: negation invariance of `IsLeftNovikovMul`
   (`isLeftNovikovMul_neg_iff`) and characterization of GNYBES solutions via the induced
   coadjoint-bimodule product
   (`isGNYBESolution_iff_isLeftNovikovMul_bimoduleExtendedMulAlg_of_isSkewSymm`,
   `isGNYBESolution_iff_isLeftNovikovMul_bimoduleExtendedMulAlg_of_isInvariantTensor_symmPart`).
3. **Proposition 4.5 & Corollary 4.6**: extended $\mathcal{O}$-operators
   associated to `(A^*, L_{A,\star}^*, -R_A^*)` and ENYBE solutions with invariant symmetric part
   yield GNYBES solutions (`isLeftNovikovMul_coboundaryDualAlg_of_isBimoduleExtendedOOperator`,
   `isGNYBESolution_of_isBimoduleExtendedOOperator`, `isGNYBESolution_of_isENYBESolution`).
4. **Proposition 4.7**: defect characterization of left Novikov structures on
   `BimoduleExtendedMulAlg lA rA α` (`isLeftNovikovMul_bimoduleExtendedMulAlg_iff_defect`).
5. **Theorem 4.8 & generalized $\mathcal{O}$-operators**: definition of
   `IsGeneralizedOOperator` (Eqs. (`Goper con3`)–(`Goper con6`)) and complete characterization of
   when `semidirectLiftSkewTensor lA rA α` solves GNYBES in `DualBimoduleSemidirect lA rA`
   (`isGNYBESolution_semidirectLiftSkewTensor_iff`).
6. **Corollary 4.9 (sharp repair, counterexample, and non-vacuity witness)**: `GoperCorConds`,
   exact decomposition of `C_κ` and `C_μ`, repaired Corollary 4.9(i) and (i)(a) under the sharp
   additional hypothesis `IsAInvariant lA rA μ β` (automatic whenever `κ ≠ 0 ∨ μ = 0`), faithful
   Corollary 4.9(i)(b), (ii), and (iii), the `ℚ`-counterexample
   `counterexample_cor_goper_kappa_zero_mu_nonzero` showing that `IsAInvariant lA rA μ β` cannot be
   dropped when `κ = 0` and `μ ≠ 0`, and a non-zero GNYBES solution witness on `BaiMeng2D ℚ`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Lemma 4.3: Coadjoint formulas for `coboundaryDualMul` -/

section Lemma43

section GeneralRing

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **Lemma 4.3 (Part 1)**: over any commutative ring `R`, the coboundary
dual product `a' ∘_Δ b'` equals `-(L_{A,⋆}^*(r̂ a') b' + R_A^*(r̂^t b') a')`. -/
theorem coboundaryDualMul_eq_neg_add (r : A ⊗[R] A) (a' b' : Module.Dual R A) :
    coboundaryDualMul r a' b' =
      -(dualRep (mulSymm R) (tensorToHom r a') b' +
        dualRep (mulRight R) (tensorToHomTranspose r b') a') :=
  coboundaryDualMul_eq r a' b'

/-- For a skew-symmetric $2$-tensor `r`, `coboundaryDualMul r` is the negation of
`bimoduleExtendedMul` for `(L_{A,⋆}^*, -R_A^*)` and `tensorToHom r`. -/
theorem coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isSkewSymm {r : A ⊗[R] A}
    (hskew : IsSkewSymmTensor r) (a' b' : Module.Dual R A) :
    coboundaryDualMul r a' b' =
      -bimoduleExtendedMul (dualRep (mulSymm R)) (-dualRep (mulRight R))
        (tensorToHom r) a' b' := by
  rw [coboundaryDualMul_eq_of_isSkewSymmTensor hskew, bimoduleExtendedMul_def]
  simp only [LinearMap.neg_apply, sub_eq_add_neg]

end GeneralRing

section FieldSymmPart

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- **Lemma 4.3 (Part 2, Eq. `sym:duct on A^*`, bimodule-product form)**: when `2 ≠ 0` in `K` and
`tensorSymmPart r` is invariant, `coboundaryDualMul r a' b'` equals
`-bimoduleExtendedMul (dualRep (mulSymm K)) (-dualRep (mulRight K)) (rSkewHom r) a' b'`. -/
theorem coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isInvariantTensor_symmPart
    (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r))
    (a' b' : Module.Dual K A) :
    coboundaryDualMul r a' b' =
      -bimoduleExtendedMul (dualRep (mulSymm K)) (-dualRep (mulRight K))
        (rSkewHom r) a' b' := by
  rw [coboundaryDualMul_eq, ← rDualStar_eq_add, rDualStar_eq_bimoduleExtendedMul h2 hinv]

/-- **Lemma 4.3 (Part 2, Eq. `sym:duct on A^*`)**: when `2 ≠ 0` in `K` and `tensorSymmPart r` is
invariant, `a' ∘_Δ b' = -(L_{A,⋆}^*(r̂_- a') b' - R_A^*(r̂_- b') a')`. -/
theorem coboundaryDualMul_eq_of_isInvariantTensor_symmPart (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) (a' b' : Module.Dual K A) :
    coboundaryDualMul r a' b' =
      -(dualRep (mulSymm K) (rSkewHom r a') b' - dualRep (mulRight K) (rSkewHom r b') a') := by
  rw [coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isInvariantTensor_symmPart h2 hinv,
    bimoduleExtendedMul_def]
  simp only [LinearMap.neg_apply, sub_eq_add_neg]

end FieldSymmPart

end Lemma43

/-! ### 2. Corollary 4.4: Negation invariance & GNYBES equivalence -/

section Corollary44

section NegationInvariance

/-- An additive equivalence `e : A ≃+ B` that negates multiplication (`e (x * y) = -(e x * e y)`)
preserves and reflects `IsLeftNovikovMul`. -/
theorem isLeftNovikovMul_iff_of_addEquiv_neg_mul {A B : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] (e : A ≃+ B) (hmul : ∀ x y : A, e (x * y) = -(e x * e y)) :
    IsLeftNovikovMul A ↔ IsLeftNovikovMul B := by
  have hmulL : ∀ x y z : A, e ((x * y) * z) = (e x * e y) * e z := fun x y z ↦ by
    rw [hmul, hmul, neg_mul, neg_neg]
  have hmulR : ∀ x y z : A, e (x * (y * z)) = e x * (e y * e z) := fun x y z ↦ by
    rw [hmul, hmul, mul_neg, neg_neg]
  have hassoc : ∀ x y z : A, e (associator x y z) = associator (e x) (e y) (e z) := fun x y z ↦ by
    rw [associator_apply, associator_apply, map_sub, hmulL, hmulR]
  rw [isLeftNovikovMul_iff, isLeftNovikovMul_iff]
  refine ⟨fun ⟨ha, hr⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun ⟨ha, hr⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
  · simpa [hassoc] using congrArg e (ha (e.symm x) (e.symm y) (e.symm z))
  · simpa [hmulL] using congrArg e (hr (e.symm x) (e.symm y) (e.symm z))
  · exact e.injective (by rw [hassoc, hassoc, ha])
  · exact e.injective (by rw [hmulL, hmulL, hr])

/-- Negating a bilinear product preserves and reflects `IsLeftNovikovMul` on `BilinCarrier`. -/
theorem isLeftNovikovMul_neg_iff {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (μ : W →ₗ[R] W →ₗ[R] W) :
    IsLeftNovikovMul (BilinCarrier (-μ)) ↔ IsLeftNovikovMul (BilinCarrier μ) :=
  isLeftNovikovMul_iff_of_addEquiv_neg_mul
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun x ↦ ⟨x.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ BilinCarrier.ext rfl

/-- If `coboundaryDualMul r` equals `-bimoduleExtendedMul (dualRep (mulSymm R))
(-dualRep (mulRight R)) α`, then `CoboundaryDualAlg r` is left Novikov iff
`BimoduleExtendedMulAlg (dualRep (mulSymm R)) (-dualRep (mulRight R)) α` is. -/
theorem isLeftNovikovMul_coboundaryDualAlg_iff_bimoduleExtendedMulAlg {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {r : A ⊗[R] A} {α : Module.Dual R A →ₗ[R] A}
    (h : ∀ a' b' : Module.Dual R A,
      coboundaryDualMul r a' b' =
        -bimoduleExtendedMul (dualRep (mulSymm R)) (-dualRep (mulRight R)) α a' b') :
    IsLeftNovikovMul (CoboundaryDualAlg r) ↔
      IsLeftNovikovMul
        (BimoduleExtendedMulAlg (dualRep (mulSymm R)) (-dualRep (mulRight R)) α) :=
  isLeftNovikovMul_iff_of_addEquiv_neg_mul
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun x ↦ ⟨x.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
    fun x y ↦ BilinCarrier.ext (h x.val y.val)

end NegationInvariance

section FieldEquivalences

variable {K A : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]

/-- **Corollary 4.4**: for a skew-symmetric $2$-tensor
`r : A ⊗[K] A` over any field `K`, `r` solves the GNYBES in `A` if and only if
`BimoduleExtendedMulAlg (dualRep (mulSymm K)) (-dualRep (mulRight K)) (tensorToHom r)` is a
left Novikov algebra. -/
theorem isGNYBESolution_iff_isLeftNovikovMul_bimoduleExtendedMulAlg_of_isSkewSymm
    {r : A ⊗[K] A} (hskew : IsSkewSymmTensor r) :
    IsGNYBESolution r ↔
      IsLeftNovikovMul
        (BimoduleExtendedMulAlg (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (tensorToHom r)) :=
  (isGNYBESolution_iff_isLeftNovikovMul_coboundaryDualAlg r).trans
    (isLeftNovikovMul_coboundaryDualAlg_iff_bimoduleExtendedMulAlg
      (coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isSkewSymm hskew))

/-- Invariant-symmetric-part generalization of Corollary 4.4: when `2 ≠ 0` in `K` and
`tensorSymmPart r` is invariant, `r` solves the GNYBES in `A` if and only if
`BimoduleExtendedMulAlg (dualRep (mulSymm K)) (-dualRep (mulRight K)) (rSkewHom r)` is a left
Novikov algebra. -/
theorem isGNYBESolution_iff_isLeftNovikovMul_bimoduleExtendedMulAlg_of_isInvariantTensor_symmPart
    (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) :
    IsGNYBESolution r ↔
      IsLeftNovikovMul
        (BimoduleExtendedMulAlg (dualRep (mulSymm K)) (-dualRep (mulRight K)) (rSkewHom r)) :=
  (isGNYBESolution_iff_isLeftNovikovMul_coboundaryDualAlg r).trans
    (isLeftNovikovMul_coboundaryDualAlg_iff_bimoduleExtendedMulAlg
      (coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isInvariantTensor_symmPart h2 hinv))

end FieldEquivalences

end Corollary44

/-! ### 3. Proposition 4.5 & Corollary 4.6 -/

section Prop45AndCor46

variable {K A : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]

/-- **Proposition 4.5 (Part 1)**: when `2 ≠ 0` in `K`, `tensorSymmPart r` is
invariant, and `rSkewHom r` is a weight-$0$ extended $\mathcal{O}$-operator with extension
`rSymmHom r` of mass `(κ, 0)` associated to `(A^*, L_{A,\star}^*, -R_A^*)`, the coboundary dual
algebra `CoboundaryDualAlg r` (whose product is given by Eq. `sym:duct on A^*`) is a left Novikov
algebra. -/
theorem isLeftNovikovMul_coboundaryDualAlg_of_isBimoduleExtendedOOperator (h2 : (2 : K) ≠ 0)
    {r : A ⊗[K] A} (hinv : IsInvariantTensor (tensorSymmPart r)) {κ : K}
    (hα : IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A)))
      (-dualRep (mulRight K (A := A))) κ (rSymmHom r) (rSkewHom r)) :
    IsLeftNovikovMul (CoboundaryDualAlg r) :=
  (isLeftNovikovMul_coboundaryDualAlg_iff_bimoduleExtendedMulAlg
    (coboundaryDualMul_eq_neg_bimoduleExtendedMul_of_isInvariantTensor_symmPart h2 hinv)).mpr
    hα.isLeftNovikovMul_bimoduleExtendedMulAlg

/-- **Proposition 4.5 (Part 2)**: under the assumptions of Proposition 4.5,
`r` is a solution of the GNYBES in `A`. -/
theorem isGNYBESolution_of_isBimoduleExtendedOOperator (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) {κ : K}
    (hα : IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A)))
      (-dualRep (mulRight K (A := A))) κ (rSymmHom r) (rSkewHom r)) :
    IsGNYBESolution r :=
  (isGNYBESolution_iff_isLeftNovikovMul_coboundaryDualAlg r).mpr
    (isLeftNovikovMul_coboundaryDualAlg_of_isBimoduleExtendedOOperator h2 hinv hα)

/-- **Corollary 4.6**: when `2 ≠ 0` in `K` and `tensorSymmPart r` is invariant, every solution `r`
of the ENYBE of mass `ε` in `A` is also a solution of the GNYBES in `A`. -/
theorem isGNYBESolution_of_isENYBESolution (h2 : (2 : K) ≠ 0) {r : A ⊗[K] A}
    (hinv : IsInvariantTensor (tensorSymmPart r)) {ε : K} (hr : IsENYBESolution ε r) :
    IsGNYBESolution r := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hε : ((4 * ε - 1) + 1) / 4 = ε := by
    rw [sub_add_cancel, mul_div_cancel_left₀ ε h4]
  have hα : IsBimoduleExtendedOOperator (dualRep (mulSymm K (A := A)))
      (-dualRep (mulRight K (A := A))) (4 * ε - 1) (rSymmHom r) (rSkewHom r) :=
    (isENYBESolution_iff_isBimoduleExtendedOOperator h2 hinv (4 * ε - 1)).mp (hε.symm ▸ hr)
  exact isGNYBESolution_of_isBimoduleExtendedOOperator h2 hinv hα

end Prop45AndCor46

/-! ### 4. Proposition 4.7: Defect form of pure-bimodule Novikov criteria -/

section Proposition47

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- **Proposition 4.7**: for an `A`-bimodule `(V, lA, rA)` and a linear map
`α : V →ₗ[R] A`, the induced binary product `bimoduleExtendedMul lA rA α` makes `V` a left Novikov
algebra if and only if Eqs. (`*vcon1`) and (`*vcon2`) hold for the weight-$0$ defect
`B_α = bimoduleOOpDefect lA rA α`. -/
theorem isLeftNovikovMul_bimoduleExtendedMulAlg_iff_defect {lA rA : A →ₗ[R] Module.End R V}
    [IsBimodule lA rA] (α : V →ₗ[R] A) :
    IsLeftNovikovMul (BimoduleExtendedMulAlg lA rA α) ↔
      (∀ u v w : V,
        lA (bimoduleOOpDefect lA rA α u v) w = lA (bimoduleOOpDefect lA rA α u w) v) ∧
        (∀ u v w : V,
          lA (bimoduleOOpDefect lA rA α u v) w - lA (bimoduleOOpDefect lA rA α v u) w =
            rA (bimoduleOOpDefect lA rA α v w) u - rA (bimoduleOOpDefect lA rA α u w) v) := by
  have hneg : ∀ u v : V,
      α (bimoduleExtendedMul lA rA α u v) - α u * α v = -bimoduleOOpDefect lA rA α u v :=
    fun u v ↦ by rw [bimoduleOOpDefect_eq_sub_bimoduleExtendedMul, neg_sub]
  rw [isLeftNovikovMul_bimoduleExtendedMulAlg_iff]
  refine and_congr (forall₃_congr fun u v w ↦ ?_) (forall₃_congr fun u v w ↦ ?_)
  · simp only [hneg, map_neg, LinearMap.neg_apply, neg_inj]
  · simp only [hneg, map_neg, LinearMap.neg_apply]; constructor <;> intro h <;> grind

end Proposition47

/-! ### 5. Theorem 4.8 & Generalized $\mathcal{O}$-Operators -/

section Theorem48

section GeneralizedOOperatorDef

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- **Generalized $\mathcal{O}$-operator** on `(A, *)` associated to an `A`-bimodule `(V, lA, rA)`
(Section 4, Eqs. (`Goper con3`)–(`Goper con6`)): a linear map `α : V →ₗ[R] A` whose weight-$0$
$\mathcal{O}$-operator defect `B = bimoduleOOpDefect lA rA α` satisfies the four compatibility
equations with `(lA, rA)` and `symmMul`. -/
def IsGeneralizedOOperator (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) : Prop :=
  let B := bimoduleOOpDefect lA rA α
  (∀ x : A, ∀ u w : V, symmMul x (B u w) = B (lA x w) u + B u (lA x w)) ∧
    (∀ x : A, ∀ v w : V, B (lA x w) v = B (lA x v) w) ∧
    (∀ x : A, ∀ u w : V, B (lA x w) u + B u (lA x w) = x * B u w + B (rA x u) w) ∧
    (∀ x : A, ∀ u v : V, B (rA x u) v + B v (rA x u) = B (rA x v) u + B u (rA x v))

/-- Definitional unfolding of `IsGeneralizedOOperator`. -/
theorem isGeneralizedOOperator_def (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :
    IsGeneralizedOOperator lA rA α =
      ((∀ x : A, ∀ u w : V,
          symmMul x (bimoduleOOpDefect lA rA α u w) =
            bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w)) ∧
        (∀ x : A, ∀ v w : V,
          bimoduleOOpDefect lA rA α (lA x w) v = bimoduleOOpDefect lA rA α (lA x v) w) ∧
        (∀ x : A, ∀ u w : V,
          bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w) =
            x * bimoduleOOpDefect lA rA α u w + bimoduleOOpDefect lA rA α (rA x u) w) ∧
        (∀ x : A, ∀ u v : V,
          bimoduleOOpDefect lA rA α (rA x u) v + bimoduleOOpDefect lA rA α v (rA x u) =
            bimoduleOOpDefect lA rA α (rA x v) u + bimoduleOOpDefect lA rA α u (rA x v))) := rfl

/-- Equivalence unfolding `IsGeneralizedOOperator` into Eqs. (`Goper con3`)–(`Goper con6`). -/
@[simp, grind =] theorem isGeneralizedOOperator_iff {lA rA : A →ₗ[R] Module.End R V}
    {α : V →ₗ[R] A} :
    IsGeneralizedOOperator lA rA α ↔
      (∀ x : A, ∀ u w : V,
          symmMul x (bimoduleOOpDefect lA rA α u w) =
            bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w)) ∧
        (∀ x : A, ∀ v w : V,
          bimoduleOOpDefect lA rA α (lA x w) v = bimoduleOOpDefect lA rA α (lA x v) w) ∧
        (∀ x : A, ∀ u w : V,
          bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w) =
            x * bimoduleOOpDefect lA rA α u w + bimoduleOOpDefect lA rA α (rA x u) w) ∧
        (∀ x : A, ∀ u v : V,
          bimoduleOOpDefect lA rA α (rA x u) v + bimoduleOOpDefect lA rA α v (rA x u) =
            bimoduleOOpDefect lA rA α (rA x v) u + bimoduleOOpDefect lA rA α u (rA x v)) :=
  Iff.rfl

/-- Every pure-bimodule $\mathcal{O}$-operator is a generalized $\mathcal{O}$-operator. -/
theorem IsBimoduleOOperator.isGeneralizedOOperator {lA rA : A →ₗ[R] Module.End R V}
    {α : V →ₗ[R] A} (hα : IsBimoduleOOperator lA rA α) :
    IsGeneralizedOOperator lA rA α := by
  have h0 := (isBimoduleOOperator_iff_bimoduleOOpDefect_eq_zero lA rA α).mp hα
  simp [isGeneralizedOOperator_iff, h0]

/-- The zero linear map is a generalized $\mathcal{O}$-operator. -/
theorem isGeneralizedOOperator_zero (lA rA : A →ₗ[R] Module.End R V) :
    IsGeneralizedOOperator lA rA (0 : V →ₗ[R] A) :=
  IsBimoduleOOperator.isGeneralizedOOperator (isBimoduleOOperator_zero lA rA)

private lemma bimoduleOOpDefect_add_left (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A)
    (u₁ u₂ v : V) :
    bimoduleOOpDefect lA rA α (u₁ + u₂) v =
      bimoduleOOpDefect lA rA α u₁ v + bimoduleOOpDefect lA rA α u₂ v := by
  simp only [bimoduleOOpDefect_def, map_add, LinearMap.add_apply, add_mul]
  abel

private lemma bimoduleOOpDefect_add_right (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A)
    (u v₁ v₂ : V) :
    bimoduleOOpDefect lA rA α u (v₁ + v₂) =
      bimoduleOOpDefect lA rA α u v₁ + bimoduleOOpDefect lA rA α u v₂ := by
  simp only [bimoduleOOpDefect_def, map_add, LinearMap.add_apply, mul_add]
  abel

end GeneralizedOOperatorDef

section SemidirectDefectEvaluations

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]
  [Module.Finite R V] [Module.Free R V]

omit [SMulCommClass R A A] [IsScalarTower R A A] in
private lemma semidirectDual_eq_iff {lA rA : A →ₗ[R] Module.End R V}
    (p q : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    p = q ↔
      (∀ x : A, p (BimoduleSemidirect.inl x) = q (BimoduleSemidirect.inl x)) ∧
        (semidirectDualEquiv p).2 = (semidirectDualEquiv q).2 := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ ↦ rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  apply semidirectDualEquiv.injective
  exact Prod.ext (LinearMap.ext h1) h2

private lemma dualRep_mulSymm_defect_semidirectDualMk_inl (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' c' : Module.Dual R A) (u v w : V) (x : A) :
    dualRep (mulSymm R)
        (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
          (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v))
        (semidirectDualMk c' w) (BimoduleSemidirect.inl x) =
      -c' (symmMul x (bimoduleOOpDefect lA rA α u v)) -
        b' (bimoduleOOpDefect lA rA α u (lA x w) + bimoduleOOpDefect lA rA α (lA x w) u) +
        a' (bimoduleOOpDefect lA rA α (lA x w) v) := by
  let d := bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
    (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)
  have hd : d = ⟨d.algPart, d.modPart⟩ := rfl
  change dualRep (mulSymm R) d (semidirectDualMk c' w) (BimoduleSemidirect.inl x) = _
  rw [hd, dualRep_mulSymm_semidirectDualMk]
  simp only [semidirectDualMk_eval, BimoduleSemidirect.inl_algPart, BimoduleSemidirect.inl_modPart,
    LinearMap.zero_apply, add_zero, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, dualRep_apply, mulSymm_apply_eq_symmMul]
  rw [show d.algPart = bimoduleOOpDefect lA rA α u v from
      bimoduleOOpDefect_semidirectLiftSkewOp_algPart lA rA α a' b' u v,
    show d.modPart (lA x w) =
        -b' (bimoduleOOpDefect lA rA α u (lA x w) + bimoduleOOpDefect lA rA α (lA x w) u) +
          a' (bimoduleOOpDefect lA rA α (lA x w) v) from
      bimoduleOOpDefect_semidirectLiftSkewOp_modPart lA rA α a' b' u v (lA x w),
    symmMul_comm (bimoduleOOpDefect lA rA α u v) x]
  abel

private lemma semidirectDualEquiv_snd_dualRep_mulSymm_defect (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' c' : Module.Dual R A) (u v w : V) :
    (semidirectDualEquiv
      (dualRep (mulSymm R)
        (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
          (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v))
        (semidirectDualMk c' w))).2 =
      lA (bimoduleOOpDefect lA rA α u v) w := by
  let d := bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
    (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)
  have hd : d = ⟨d.algPart, d.modPart⟩ := rfl
  change (semidirectDualEquiv (dualRep (mulSymm R) d (semidirectDualMk c' w))).2 = _
  rw [hd, dualRep_mulSymm_semidirectDualMk, semidirectDualEquiv_semidirectDualMk]
  exact congrArg (fun a ↦ lA a w)
    (bimoduleOOpDefect_semidirectLiftSkewOp_algPart lA rA α a' b' u v)

private lemma neg_dualRep_mulRight_defect_semidirectDualMk_inl (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' c' : Module.Dual R A) (u v w : V) (x : A) :
    (-dualRep (mulRight R))
        (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
          (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v))
        (semidirectDualMk c' w) (BimoduleSemidirect.inl x) =
      c' (x * bimoduleOOpDefect lA rA α u v) +
        b' (bimoduleOOpDefect lA rA α u (lA x w) + bimoduleOOpDefect lA rA α (lA x w) u +
            bimoduleOOpDefect lA rA α u (rA x w) + bimoduleOOpDefect lA rA α (rA x w) u) -
        a' (bimoduleOOpDefect lA rA α (lA x w) v + bimoduleOOpDefect lA rA α (rA x w) v) := by
  let d := bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
    (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)
  have hd : d = ⟨d.algPart, d.modPart⟩ := rfl
  change (-dualRep (mulRight R)) d (semidirectDualMk c' w) (BimoduleSemidirect.inl x) = _
  rw [hd, neg_dualRep_mulRight_semidirectDualMk]
  simp only [semidirectDualMk_eval, BimoduleSemidirect.inl_algPart, BimoduleSemidirect.inl_modPart,
    LinearMap.zero_apply, add_zero, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.add_apply, dualRep_apply, LinearMap.mul_apply', neg_neg]
  rw [show d.algPart = bimoduleOOpDefect lA rA α u v from
      bimoduleOOpDefect_semidirectLiftSkewOp_algPart lA rA α a' b' u v,
    show d.modPart (lA x w + rA x w) =
        -b' (bimoduleOOpDefect lA rA α u (lA x w + rA x w) +
            bimoduleOOpDefect lA rA α (lA x w + rA x w) u) +
          a' (bimoduleOOpDefect lA rA α (lA x w + rA x w) v) from
      bimoduleOOpDefect_semidirectLiftSkewOp_modPart lA rA α a' b' u v (lA x w + rA x w),
    bimoduleOOpDefect_add_right, bimoduleOOpDefect_add_left, bimoduleOOpDefect_add_left]
  simp only [map_add]
  abel

private lemma semidirectDualEquiv_snd_neg_dualRep_mulRight_defect (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' c' : Module.Dual R A) (u v w : V) :
    (semidirectDualEquiv
      ((-dualRep (mulRight R))
        (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
          (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v))
        (semidirectDualMk c' w))).2 =
      rA (bimoduleOOpDefect lA rA α u v) w := by
  let d := bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
    (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)
  have hd : d = ⟨d.algPart, d.modPart⟩ := rfl
  change (semidirectDualEquiv ((-dualRep (mulRight R)) d (semidirectDualMk c' w))).2 = _
  rw [hd, neg_dualRep_mulRight_semidirectDualMk, semidirectDualEquiv_semidirectDualMk]
  exact congrArg (fun a ↦ rA a w)
    (bimoduleOOpDefect_semidirectLiftSkewOp_algPart lA rA α a' b' u v)

end SemidirectDefectEvaluations

private lemma eq_of_forall_dual_apply_eq {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {x y : A} (h : ∀ a' : Module.Dual K A, a' x = a' y) : x = y := by
  rw [← sub_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff K (V := A) _).mp fun a' ↦ by
    rw [map_sub, h a', sub_self]

section MainTheorem48

variable {K A V : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

private lemma isGNYBESolution_semidirectLiftSkewTensor_mp {lA rA : A →ₗ[K] Module.End K V}
    (α : V →ₗ[K] A)
    (h1 : ∀ p q s : Module.Dual K (DualBimoduleSemidirect lA rA),
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p q) s =
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p s) q)
    (h2 : ∀ p q s : Module.Dual K (DualBimoduleSemidirect lA rA),
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p q) s -
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) q p) s =
      (-dualRep (mulRight K))
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) q s) p -
      (-dualRep (mulRight K))
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p s) q) :
    (∀ u v w : V,
      lA (bimoduleOOpDefect lA rA α u v) w = lA (bimoduleOOpDefect lA rA α u w) v) ∧
      (∀ u v w : V,
        lA (bimoduleOOpDefect lA rA α u v) w - lA (bimoduleOOpDefect lA rA α v u) w =
          rA (bimoduleOOpDefect lA rA α v w) u - rA (bimoduleOOpDefect lA rA α u w) v) ∧
      IsGeneralizedOOperator lA rA α := by
  have hv1 : ∀ u v w : V,
      lA (bimoduleOOpDefect lA rA α u v) w = lA (bimoduleOOpDefect lA rA α u w) v := by
    intro u v w
    have hs := (semidirectDual_eq_iff _ _).mp
      (h1 (semidirectDualMk 0 u) (semidirectDualMk 0 v) (semidirectDualMk 0 w))
    simpa only [semidirectDualEquiv_snd_dualRep_mulSymm_defect] using hs.2
  have hcon3 : ∀ x : A, ∀ u w : V,
      symmMul x (bimoduleOOpDefect lA rA α u w) =
        bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w) := by
    intro x u w
    refine eq_of_forall_dual_apply_eq (K := K) fun b' ↦ ?_
    have hx := ((semidirectDual_eq_iff _ _).mp
      (h1 (semidirectDualMk 0 u) (semidirectDualMk b' 0) (semidirectDualMk 0 w))).1 x
    rw [dualRep_mulSymm_defect_semidirectDualMk_inl,
      dualRep_mulSymm_defect_semidirectDualMk_inl] at hx
    simp only [LinearMap.zero_apply, neg_zero, zero_sub, sub_zero, add_zero, neg_inj] at hx
    rw [hx.symm, add_comm]
  have hcon4 : ∀ x : A, ∀ v w : V,
      bimoduleOOpDefect lA rA α (lA x w) v = bimoduleOOpDefect lA rA α (lA x v) w := by
    intro x v w
    refine eq_of_forall_dual_apply_eq (K := K) fun a' ↦ ?_
    have hx := ((semidirectDual_eq_iff _ _).mp
      (h1 (semidirectDualMk a' 0) (semidirectDualMk 0 v) (semidirectDualMk 0 w))).1 x
    rw [dualRep_mulSymm_defect_semidirectDualMk_inl,
      dualRep_mulSymm_defect_semidirectDualMk_inl] at hx
    simpa only [LinearMap.zero_apply, neg_zero, sub_zero, zero_add] using hx
  have hv2 : ∀ u v w : V,
      lA (bimoduleOOpDefect lA rA α u v) w - lA (bimoduleOOpDefect lA rA α v u) w =
        rA (bimoduleOOpDefect lA rA α v w) u - rA (bimoduleOOpDefect lA rA α u w) v := by
    intro u v w
    have hs := (semidirectDual_eq_iff _ _).mp
      (h2 (semidirectDualMk 0 u) (semidirectDualMk 0 v) (semidirectDualMk 0 w))
    have hs2 := hs.2
    simp only [map_sub, Prod.snd_sub, semidirectDualEquiv_snd_dualRep_mulSymm_defect,
      semidirectDualEquiv_snd_neg_dualRep_mulRight_defect] at hs2
    exact hs2
  have hcon5 : ∀ x : A, ∀ u w : V,
      bimoduleOOpDefect lA rA α (lA x w) u + bimoduleOOpDefect lA rA α u (lA x w) =
        x * bimoduleOOpDefect lA rA α u w + bimoduleOOpDefect lA rA α (rA x u) w := by
    intro x u w
    refine eq_of_forall_dual_apply_eq (K := K) fun a' ↦ ?_
    have hx := ((semidirectDual_eq_iff _ _).mp
      (h2 (semidirectDualMk a' 0) (semidirectDualMk 0 u) (semidirectDualMk 0 w))).1 x
    simp only [LinearMap.sub_apply, dualRep_mulSymm_defect_semidirectDualMk_inl,
      neg_dualRep_mulRight_defect_semidirectDualMk_inl, LinearMap.zero_apply, neg_zero,
      zero_sub, sub_zero, zero_add, add_zero, sub_neg_eq_add] at hx
    rw [hcon4 x u w, map_add, map_add] at hx ⊢
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr hx
    rw [← h0]
    abel
  have hcon6 : ∀ x : A, ∀ u v : V,
      bimoduleOOpDefect lA rA α (rA x u) v + bimoduleOOpDefect lA rA α v (rA x u) =
        bimoduleOOpDefect lA rA α (rA x v) u + bimoduleOOpDefect lA rA α u (rA x v) := by
    intro x u v
    refine eq_of_forall_dual_apply_eq (K := K) fun c' ↦ ?_
    have hx := ((semidirectDual_eq_iff _ _).mp
      (h2 (semidirectDualMk 0 u) (semidirectDualMk 0 v) (semidirectDualMk c' 0))).1 x
    simp only [LinearMap.sub_apply, dualRep_mulSymm_defect_semidirectDualMk_inl,
      neg_dualRep_mulRight_defect_semidirectDualMk_inl, LinearMap.zero_apply, sub_zero,
      add_zero, zero_add] at hx
    rw [hcon3 x u v, hcon3 x v u] at hx
    simp only [map_add] at hx ⊢
    apply sub_eq_zero.mp
    have h0 := sub_eq_zero.mpr hx.symm
    rw [← h0]
    abel
  exact ⟨hv1, hv2, hcon3, hcon4, hcon5, hcon6⟩

private lemma isGNYBESolution_semidirectLiftSkewTensor_mpr {lA rA : A →ₗ[K] Module.End K V}
    (α : V →ₗ[K] A)
    (hv1 : ∀ u v w : V,
      lA (bimoduleOOpDefect lA rA α u v) w = lA (bimoduleOOpDefect lA rA α u w) v)
    (hv2 : ∀ u v w : V,
      lA (bimoduleOOpDefect lA rA α u v) w - lA (bimoduleOOpDefect lA rA α v u) w =
        rA (bimoduleOOpDefect lA rA α v w) u - rA (bimoduleOOpDefect lA rA α u w) v)
    (hgen : IsGeneralizedOOperator lA rA α) :
    (∀ p q s : Module.Dual K (DualBimoduleSemidirect lA rA),
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p q) s =
      dualRep (mulSymm K)
        (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
          (semidirectLiftSkewOp lA rA α) p s) q) ∧
      (∀ p q s : Module.Dual K (DualBimoduleSemidirect lA rA),
        dualRep (mulSymm K)
          (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
            (semidirectLiftSkewOp lA rA α) p q) s -
        dualRep (mulSymm K)
          (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
            (semidirectLiftSkewOp lA rA α) q p) s =
        (-dualRep (mulRight K))
          (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
            (semidirectLiftSkewOp lA rA α) q s) p -
        (-dualRep (mulRight K))
          (bimoduleOOpDefect (dualRep (mulSymm K)) (-dualRep (mulRight K))
            (semidirectLiftSkewOp lA rA α) p s) q) := by
  obtain ⟨hcon3, hcon4, hcon5, hcon6⟩ := hgen
  have hmk : ∀ p : Module.Dual K (DualBimoduleSemidirect lA rA),
      ∃ a' u, p = semidirectDualMk a' u := fun p ↦
    ⟨(semidirectDualEquiv p).1, (semidirectDualEquiv p).2, (semidirectDual_eq_mk p).symm⟩
  refine ⟨fun p q s ↦ ?_, fun p q s ↦ ?_⟩
  · obtain ⟨a', u, rfl⟩ := hmk p
    obtain ⟨b', v, rfl⟩ := hmk q
    obtain ⟨c', w, rfl⟩ := hmk s
    refine (semidirectDual_eq_iff _ _).mpr ⟨fun x ↦ ?_, ?_⟩
    · rw [dualRep_mulSymm_defect_semidirectDualMk_inl,
        dualRep_mulSymm_defect_semidirectDualMk_inl,
        hcon3 x u v, hcon3 x u w, hcon4 x v w]
      simp only [map_add]
      abel
    · simp only [semidirectDualEquiv_snd_dualRep_mulSymm_defect]
      exact hv1 u v w
  · obtain ⟨a', u, rfl⟩ := hmk p
    obtain ⟨b', v, rfl⟩ := hmk q
    obtain ⟨c', w, rfl⟩ := hmk s
    refine (semidirectDual_eq_iff _ _).mpr ⟨fun x ↦ ?_, ?_⟩
    · simp only [LinearMap.sub_apply, dualRep_mulSymm_defect_semidirectDualMk_inl,
        neg_dualRep_mulRight_defect_semidirectDualMk_inl]
      have h3uv := congrArg c' (hcon3 x u v)
      have h3vu := congrArg c' (hcon3 x v u)
      have h4vw := congrArg a' (hcon4 x v w)
      have h4uw := congrArg b' (hcon4 x u w)
      have h5vw := congrArg a' (hcon5 x v w)
      have h5uw := congrArg b' (hcon5 x u w)
      have h6uv := congrArg c' (hcon6 x u v)
      simp only [map_add] at h3uv h3vu h5vw h5uw h6uv ⊢
      rw [h3uv, h3vu, ← h4vw, ← h4uw]
      let B := bimoduleOOpDefect lA rA α
      have hd5vw : a' (B (lA x w) v) + a' (B v (lA x w)) -
          (a' (x * B v w) + a' (B (rA x v) w)) = 0 := sub_eq_zero.mpr h5vw
      have hd5uw : b' (B (lA x w) u) + b' (B u (lA x w)) -
          (b' (x * B u w) + b' (B (rA x u) w)) = 0 := sub_eq_zero.mpr h5uw
      have hd6uv : c' (B (rA x u) v) + c' (B v (rA x u)) -
          (c' (B (rA x v) u) + c' (B u (rA x v))) = 0 := sub_eq_zero.mpr h6uv
      apply sub_eq_zero.mp
      calc
        _ = (a' (B (lA x w) v) + a' (B v (lA x w)) - (a' (x * B v w) + a' (B (rA x v) w))) -
            (b' (B (lA x w) u) + b' (B u (lA x w)) - (b' (x * B u w) + b' (B (rA x u) w))) -
            (c' (B (rA x u) v) + c' (B v (rA x u)) - (c' (B (rA x v) u) + c' (B u (rA x v)))) := by
          abel
        _ = 0 := by rw [hd5vw, hd5uw, hd6uv]; abel
    · simp only [map_sub, Prod.snd_sub, semidirectDualEquiv_snd_dualRep_mulSymm_defect,
        semidirectDualEquiv_snd_neg_dualRep_mulRight_defect]
      exact hv2 u v w

/-- **Theorem 4.8**: over any field `K` and finite-dimensional `A`-bimodule
`(V, lA, rA)` of a left Novikov `K`-algebra `A`, the skew-symmetric lifted $2$-tensor
`semidirectLiftSkewTensor lA rA α` is a solution of the GNYBES in `DualBimoduleSemidirect lA rA`
if and only if `α` satisfies Eqs. (`*vcon1`), (`*vcon2`), and `IsGeneralizedOOperator lA rA α`
(Eqs. (`Goper con3`)–(`Goper con6`)). -/
theorem isGNYBESolution_semidirectLiftSkewTensor_iff {lA rA : A →ₗ[K] Module.End K V}
    [IsBimodule lA rA] (α : V →ₗ[K] A) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) ↔
      (∀ u v w : V,
        lA (bimoduleOOpDefect lA rA α u v) w = lA (bimoduleOOpDefect lA rA α u w) v) ∧
        (∀ u v w : V,
          lA (bimoduleOOpDefect lA rA α u v) w - lA (bimoduleOOpDefect lA rA α v u) w =
            rA (bimoduleOOpDefect lA rA α v w) u - rA (bimoduleOOpDefect lA rA α u w) v) ∧
        IsGeneralizedOOperator lA rA α := by
  rw [isGNYBESolution_iff_isLeftNovikovMul_bimoduleExtendedMulAlg_of_isSkewSymm
      (isSkewSymmTensor_semidirectLiftSkewTensor lA rA α),
    tensorToHom_semidirectLiftSkewTensor,
    isLeftNovikovMul_bimoduleExtendedMulAlg_iff_defect]
  exact ⟨fun ⟨h1, h2⟩ ↦ isGNYBESolution_semidirectLiftSkewTensor_mp α h1 h2,
    fun ⟨hv1, hv2, hgen⟩ ↦ isGNYBESolution_semidirectLiftSkewTensor_mpr α hv1 hv2 hgen⟩

end MainTheorem48

end Theorem48

/-! ### 6. Corollary 4.9: Extended $\mathcal{O}$-Operators, Repair, Counterexample & Witness -/

section Corollary49

section GoperCorCondsDef

variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- The six weight-`lam` compatibility conditions Eqs. (`Goper cor-a1`)–(`Goper cor-a6`) in
Corollary 4.9(i). -/
def GoperCorConds (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) : Prop :=
  (∀ u v w : M, lam • lA (α (u * v)) w = lam • lA (α (u * w)) v) ∧
    (∀ u v w : M,
      lam • lA (α (u * v)) w - lam • lA (α (v * u)) w =
        lam • rA (α (v * w)) u - lam • rA (α (u * w)) v) ∧
    (∀ x : A, ∀ u w : M,
      lam • symmMul x (α (u * w)) = lam • α (lA x w * u) + lam • α (u * lA x w)) ∧
    (∀ x : A, ∀ v w : M, lam • α (lA x w * v) = lam • α (lA x v * w)) ∧
    (∀ x : A, ∀ v w : M,
      lam • α (lA x w * v) + lam • α (v * lA x w) =
        lam • (x * α (v * w)) + lam • α (rA x v * w)) ∧
    (∀ x : A, ∀ u v : M,
      lam • α (rA x u * v) + lam • α (v * rA x u) =
        lam • α (rA x v * u) + lam • α (u * rA x v))

/-- Definitional unfolding of `GoperCorConds`. -/
theorem goperCorConds_def (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) :
    GoperCorConds lA rA lam α =
      ((∀ u v w : M, lam • lA (α (u * v)) w = lam • lA (α (u * w)) v) ∧
        (∀ u v w : M,
          lam • lA (α (u * v)) w - lam • lA (α (v * u)) w =
            lam • rA (α (v * w)) u - lam • rA (α (u * w)) v) ∧
        (∀ x : A, ∀ u w : M,
          lam • symmMul x (α (u * w)) = lam • α (lA x w * u) + lam • α (u * lA x w)) ∧
        (∀ x : A, ∀ v w : M, lam • α (lA x w * v) = lam • α (lA x v * w)) ∧
        (∀ x : A, ∀ v w : M,
          lam • α (lA x w * v) + lam • α (v * lA x w) =
            lam • (x * α (v * w)) + lam • α (rA x v * w)) ∧
        (∀ x : A, ∀ u v : M,
          lam • α (rA x u * v) + lam • α (v * rA x u) =
            lam • α (rA x v * u) + lam • α (u * rA x v))) := rfl

/-- Equivalence unfolding `GoperCorConds` into Eqs. (`Goper cor-a1`)–(`Goper cor-a6`). -/
@[simp, grind =] theorem goperCorConds_iff {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} :
    GoperCorConds lA rA lam α ↔
      (∀ u v w : M, lam • lA (α (u * v)) w = lam • lA (α (u * w)) v) ∧
        (∀ u v w : M,
          lam • lA (α (u * v)) w - lam • lA (α (v * u)) w =
            lam • rA (α (v * w)) u - lam • rA (α (u * w)) v) ∧
        (∀ x : A, ∀ u w : M,
          lam • symmMul x (α (u * w)) = lam • α (lA x w * u) + lam • α (u * lA x w)) ∧
        (∀ x : A, ∀ v w : M, lam • α (lA x w * v) = lam • α (lA x v * w)) ∧
        (∀ x : A, ∀ v w : M,
          lam • α (lA x w * v) + lam • α (v * lA x w) =
            lam • (x * α (v * w)) + lam • α (rA x v * w)) ∧
        (∀ x : A, ∀ u v : M,
          lam • α (rA x u * v) + lam • α (v * rA x u) =
            lam • α (rA x v * u) + lam • α (u * rA x v)) := Iff.rfl

/-- At weight `lam = 0`, `GoperCorConds` holds unconditionally for every linear map `α`. -/
theorem goperCorConds_zero_weight (lA rA : A →ₗ[R] Module.End R M) (α : M →ₗ[R] A) :
    GoperCorConds lA rA (0 : R) α := by
  simp [goperCorConds_iff]

end GoperCorCondsDef

section SixCondsDecomposition

variable {R A V M : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
  [AddCommGroup V] [Module R V] [NonUnitalNonAssocRing M] [Module R M]

private def SixGoperConds (lA rA : A →ₗ[R] Module.End R V) (B : V → V → A) : Prop :=
  (∀ u v w : V, lA (B u v) w = lA (B u w) v) ∧
    (∀ u v w : V, lA (B u v) w - lA (B v u) w = rA (B v w) u - rA (B u w) v) ∧
    (∀ x : A, ∀ u w : V, symmMul x (B u w) = B (lA x w) u + B u (lA x w)) ∧
    (∀ x : A, ∀ v w : V, B (lA x w) v = B (lA x v) w) ∧
    (∀ x : A, ∀ u w : V, B (lA x w) u + B u (lA x w) = x * B u w + B (rA x u) w) ∧
    (∀ x : A, ∀ u v : V, B (rA x u) v + B v (rA x u) = B (rA x v) u + B u (rA x v))

private lemma sixGoperConds_add_iff_of_right {lA rA : A →ₗ[R] Module.End R V} {B₁ B₂ : V → V → A}
    (h₂ : SixGoperConds lA rA B₂) :
    SixGoperConds lA rA (fun u v ↦ B₁ u v + B₂ u v) ↔ SixGoperConds lA rA B₁ := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h₂
  refine and_congr (forall₃_congr fun u v w ↦ ?_) (and_congr (forall₃_congr fun u v w ↦ ?_)
    (and_congr (forall₃_congr fun x u w ↦ ?_) (and_congr (forall₃_congr fun x v w ↦ ?_)
      (and_congr (forall₃_congr fun x u w ↦ ?_) (forall₃_congr fun x u v ↦ ?_)))))
  · simp only [map_add, LinearMap.add_apply, c1 u v w, add_left_inj]
  · have h := c2 u v w
    simp only [map_add, LinearMap.add_apply]
    constructor <;> intro heq <;> grind
  · have h := c3 x u w; rw [symmMul_add_right]; constructor <;> intro heq <;> grind
  · have h := c4 x v w; constructor <;> intro heq <;> grind
  · have h := c5 x u w; rw [mul_add]; constructor <;> intro heq <;> grind
  · have h := c6 x u v; constructor <;> intro heq <;> grind

/-- The quadratic extension term `C_κ(u, v) = κ • (β u * β v)` satisfies all six GNYBES defect
conditions (`*vcon1`), (`*vcon2`), and (`Goper con3`)–(`Goper con6`) whenever `β` is balanced and
`A`-invariant of mass `κ`. -/
theorem sixGoperConds_kappa {lA rA : A →ₗ[R] Module.End R V} [IsBimodule lA rA] {κ : R}
    {β : V →ₗ[R] A} (hbal : IsBalanced lA rA β) (hinv : IsAInvariant lA rA κ β) :
    let C : V → V → A := fun u v ↦ κ • (β u * β v)
    (∀ u v w : V, lA (C u v) w = lA (C u w) v) ∧
      (∀ u v w : V, lA (C u v) w - lA (C v u) w = rA (C v w) u - rA (C u w) v) ∧
      (∀ x : A, ∀ u w : V, symmMul x (C u w) = C (lA x w) u + C u (lA x w)) ∧
      (∀ x : A, ∀ v w : V, C (lA x w) v = C (lA x v) w) ∧
      (∀ x : A, ∀ u w : V, C (lA x w) u + C u (lA x w) = x * C u w + C (rA x u) w) ∧
      (∀ x : A, ∀ u v : V, C (rA x u) v + C v (rA x u) = C (rA x v) u + C u (rA x v)) := by
  dsimp only
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_, fun x u w ↦ ?_, fun x v w ↦ ?_,
    fun x u w ↦ ?_, fun x u v ↦ ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, lA_mul_balanced_right_comm hbal u v w]
  · simp only [map_smul, LinearMap.smul_apply]
    exact smul_lA_comm_balanced_aInvariant hbal hinv u v w
  · calc
      symmMul x (κ • (β u * β w))
        = κ • symmMul (β u) (x * β w) := by rw [symmMul_smul, symmMul_comm, symmMul_mul_left]
      _ = β u * (κ • (x * β w)) + (κ • (x * β w)) * β u := by
          rw [symmMul_def, smul_add, mul_smul_comm, smul_mul_assoc]
      _ = β u * (κ • β (lA x w)) + (κ • β (lA x w)) * β u := by rw [hinv.1 x w]
      _ = κ • (β (lA x w) * β u) + κ • (β u * β (lA x w)) := by
          rw [← mul_smul_comm κ (β u) (β (lA x w)), smul_mul_assoc κ (β (lA x w)) (β u), add_comm]
  · calc
      κ • (β (lA x w) * β v)
        = (κ • β (lA x w)) * β v := (smul_mul_assoc κ _ _).symm
      _ = (κ • (x * β w)) * β v := by rw [← hinv.1 x w]
      _ = κ • ((x * β v) * β w) := by rw [smul_mul_assoc, mul_right_comm x (β w) (β v)]
      _ = (κ • (x * β v)) * β w := (smul_mul_assoc κ _ _).symm
      _ = κ • (β (lA x v) * β w) := by rw [hinv.1 x v, smul_mul_assoc]
  · have hnov : (x * β w) * β u + β u * (x * β w) = x * (β u * β w) + (β u * x) * β w := by
      have ha := LeftPreLieRing.assoc_symm x (β u) (β w)
      have hr := mul_right_comm x (β w) (β u)
      simp only [associator_apply] at ha
      grind
    calc
      κ • (β (lA x w) * β u) + κ • (β u * β (lA x w))
        = (κ • β (lA x w)) * β u + β u * (κ • β (lA x w)) := by
          rw [smul_mul_assoc, mul_smul_comm]
      _ = (κ • (x * β w)) * β u + β u * (κ • (x * β w)) := by rw [← hinv.1 x w]
      _ = κ • ((x * β w) * β u + β u * (x * β w)) := by
          rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
      _ = κ • (x * (β u * β w) + (β u * x) * β w) := by rw [hnov]
      _ = x * (κ • (β u * β w)) + (κ • (β u * x)) * β w := by
          rw [smul_add, mul_smul_comm, smul_mul_assoc]
      _ = x * (κ • (β u * β w)) + κ • (β (rA x u) * β w) := by
          rw [hinv.2 x u, smul_mul_assoc]
  · calc
      κ • (β (rA x u) * β v) + κ • (β v * β (rA x u))
        = (κ • β (rA x u)) * β v + β v * (κ • β (rA x u)) := by
          rw [smul_mul_assoc, mul_smul_comm]
      _ = (κ • (β u * x)) * β v + β v * (κ • (β u * x)) := by rw [← hinv.2 x u]
      _ = κ • symmMul (β u * x) (β v) := by
          rw [smul_mul_assoc, mul_smul_comm, ← smul_add, symmMul_def]
      _ = κ • symmMul (β v * x) (β u) := by rw [symmMul_mul_left, symmMul_comm]
      _ = (κ • (β v * x)) * β u + β u * (κ • (β v * x)) := by
          rw [symmMul_def, smul_add, smul_mul_assoc, mul_smul_comm]
      _ = κ • (β (rA x v) * β u) + κ • (β u * β (rA x v)) := by
          rw [hinv.2 x v, smul_mul_assoc, mul_smul_comm]

/-- For an `A`-bimodule Novikov algebra `(M, *, lA, rA)` with balanced, mass-`μ` equivalent `β`,
the linear extension term `C_μ(u, v) = μ • β (u * v)` automatically satisfies four of the six
GNYBES defect equations: (`*vcon1`), (`*vcon2`), (`Goper con4`), and (`Goper con6`). -/
theorem fourGoperConds_mu_auto {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA]
    {μ : R} {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β) (heq : IsEquivalentMass lA rA μ β) :
    let C : M → M → A := fun u v ↦ μ • β (u * v)
    (∀ u v w : M, lA (C u v) w = lA (C u w) v) ∧
      (∀ u v w : M, lA (C u v) w - lA (C v u) w = rA (C v w) u - rA (C u w) v) ∧
      (∀ x : A, ∀ v w : M, C (lA x w) v = C (lA x v) w) ∧
      (∀ x : A, ∀ u v : M, C (rA x u) v + C v (rA x u) = C (rA x v) u + C u (rA x v)) := by
  dsimp only
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_, fun x v w ↦ ?_, fun x u v ↦ ?_⟩
  · simp only [map_smul, LinearMap.smul_apply]
    exact smul_lA_equiv_right_comm heq u v w
  · simp only [map_smul, LinearMap.smul_apply]
    exact smul_lA_comm_balanced_equiv hbal heq u v w
  · rw [h.lA_mul_right_comm x w v]
  · have hr := h.rA_mul_symm x u v
    rw [h.rA_mul_assoc x u v, h.rA_mul_assoc x v u] at hr
    have hsum : rA x u * v + v * rA x u = rA x v * u + u * rA x v := by grind
    rw [← smul_add, ← map_add, hsum, map_add, smul_add]

/-- Under the sharp additional hypothesis `IsAInvariant lA rA μ β`, the linear extension term
`C_μ(u, v) = μ • β (u * v)` satisfies all six GNYBES defect conditions (`*vcon1`), (`*vcon2`), and
(`Goper con3`)–(`Goper con6`). -/
theorem sixGoperConds_mu {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA] {μ : R}
    {β : M →ₗ[R] A} (hbal : IsBalanced lA rA β) (heq : IsEquivalentMass lA rA μ β)
    (hinv : IsAInvariant lA rA μ β) :
    let C : M → M → A := fun u v ↦ μ • β (u * v)
    (∀ u v w : M, lA (C u v) w = lA (C u w) v) ∧
      (∀ u v w : M, lA (C u v) w - lA (C v u) w = rA (C v w) u - rA (C u w) v) ∧
      (∀ x : A, ∀ u w : M, symmMul x (C u w) = C (lA x w) u + C u (lA x w)) ∧
      (∀ x : A, ∀ v w : M, C (lA x w) v = C (lA x v) w) ∧
      (∀ x : A, ∀ u w : M, C (lA x w) u + C u (lA x w) = x * C u w + C (rA x u) w) ∧
      (∀ x : A, ∀ u v : M, C (rA x u) v + C v (rA x u) = C (rA x v) u + C u (rA x v)) := by
  dsimp only
  obtain ⟨h1, h2, h4, h6⟩ := fourGoperConds_mu_auto hbal heq
  have hmid : ∀ x : A, ∀ u w : M, lA x (u * w) + rA x (u * w) = lA x w * u + u * lA x w := by
    intro x u w
    have hc := h.lA_mul_compat x u w
    rw [h.lA_mul_right_comm x u w, ← h.rA_mul_assoc x u w] at hc
    grind
  refine ⟨h1, h2, fun x u w ↦ ?_, h4, fun x u w ↦ ?_, h6⟩
  · rw [symmMul_smul, symmMul_def, smul_add, hinv.1 x (u * w), hinv.2 x (u * w),
      ← smul_add, ← map_add, hmid x u w, map_add, smul_add]
  · rw [← smul_add, ← map_add, ← hmid x u w, map_add, smul_add, ← hinv.1 x (u * w),
      mul_smul_comm, h.rA_mul_assoc x u w]

private lemma sixGoperConds_lam_iff_goperCorConds (lA rA : A →ₗ[R] Module.End R M) (lam : R)
    (α : M →ₗ[R] A) :
    SixGoperConds lA rA (fun u v ↦ lam • α (u * v)) ↔ GoperCorConds lA rA lam α := by
  simp only [SixGoperConds, GoperCorConds, map_smul, LinearMap.smul_apply, symmMul_smul,
    mul_smul_comm]

end SixCondsDecomposition

section Cor49Theorems

variable {K A V M : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]
  [AddCommGroup V] [Module K V] [NonUnitalNonAssocRing M] [Module K M]

/-- **Corollary 4.9(i) (repaired with sharp hypothesis `IsAInvariant lA rA μ β`)**: for a
finite-dimensional `A`-bimodule Novikov algebra `(M, *, lA, rA)` and an extended
$\mathcal{O}$-operator `α` of weight `lam` with extension `β` of mass `(κ, μ)` whose extension `β`
is also `A`-invariant of mass `μ` (automatic whenever `κ ≠ 0` or `μ = 0`), the lifted skew-symmetric
$2$-tensor `semidirectLiftSkewTensor lA rA α` solves the GNYBES in `DualBimoduleSemidirect lA rA`
if and only if `GoperCorConds lA rA lam α` (Eqs. (`Goper cor-a1`)–(`Goper cor-a6`)) holds. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff [Module.Finite K M]
    {lA rA : A →ₗ[K] Module.End K M} [IsBimoduleAlgebra lA rA] {lam κ μ : K} {β α : M →ₗ[K] A}
    (hα : IsExtendedOOperator lA rA lam κ μ β α) (hinvμ : IsAInvariant lA rA μ β) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) ↔ GoperCorConds lA rA lam α := by
  obtain ⟨hbal, hinvκ, heqμ, hop⟩ := hα
  have hdef : bimoduleOOpDefect lA rA α =
      fun u v ↦ lam • α (u * v) + (κ • (β u * β v) + μ • β (u * v)) := by
    funext u v
    have h := hop u v
    simp only [bimoduleOOpDefect_def, map_add, map_smul] at h ⊢
    grind
  have h6 : SixGoperConds lA rA (bimoduleOOpDefect lA rA α) ↔
      IsGNYBESolution (semidirectLiftSkewTensor lA rA α) := by
    rw [isGNYBESolution_semidirectLiftSkewTensor_iff, isGeneralizedOOperator_iff, SixGoperConds]
  rw [← h6, hdef]
  have hκμ : SixGoperConds lA rA (fun u v ↦ κ • (β u * β v) + μ • β (u * v)) :=
    (sixGoperConds_add_iff_of_right (sixGoperConds_mu hbal heqμ hinvμ)).mpr
      (sixGoperConds_kappa hbal hinvκ)
  rw [sixGoperConds_add_iff_of_right hκμ, sixGoperConds_lam_iff_goperCorConds]

/-- **Corollary 4.9(i) (automatic case `κ ≠ 0 ∨ μ = 0`)**: when `κ ≠ 0` or `μ = 0`,
`IsAInvariant lA rA μ β` follows automatically from `IsExtendedOOperator lA rA lam κ μ β α`, so
Corollary 4.9(i) holds without any extra assumption. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff_of_ne_zero_or_eq_zero
    [Module.Finite K M] {lA rA : A →ₗ[K] Module.End K M} [IsBimoduleAlgebra lA rA] {lam κ μ : K}
    {β α : M →ₗ[K] A} (hα : IsExtendedOOperator lA rA lam κ μ β α) (hκμ : κ ≠ 0 ∨ μ = 0) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) ↔ GoperCorConds lA rA lam α := by
  have hinvμ : IsAInvariant lA rA μ β := by
    rcases hκμ with hκ | rfl
    · exact isAInvariant_of_isBimoduleHom (hα.2.1.isBimoduleHom_of_ne_zero hκ) μ
    · exact isAInvariant_zero_mass lA rA β
  exact isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff hα hinvμ

/-- **Corollary 4.9(i)(a) (repaired)**: if `α` is an extended $\mathcal{O}$-operator of weight `0`
with extension `β` of mass `(κ, μ)` and `IsAInvariant lA rA μ β`, then
`semidirectLiftSkewTensor lA rA α` is a solution of the GNYBES in `DualBimoduleSemidirect lA rA`. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_zero_weight
    [Module.Finite K M] {lA rA : A →ₗ[K] Module.End K M} [IsBimoduleAlgebra lA rA] {κ μ : K}
    {β α : M →ₗ[K] A} (hα : IsExtendedOOperator lA rA (0 : K) κ μ β α)
    (hinvμ : IsAInvariant lA rA μ β) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) :=
  (isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff hα hinvμ).mpr
    (goperCorConds_zero_weight lA rA α)

/-- **Corollary 4.9(i)(b)**: for any weighted $\mathcal{O}$-operator `α` of weight `lam` (the case
`β = 0` or `(κ, μ) = (0, 0)`), `semidirectLiftSkewTensor lA rA α` solves the GNYBES in
`DualBimoduleSemidirect lA rA` if and only if `GoperCorConds lA rA lam α` holds. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isOOperator_iff [Module.Finite K M]
    {lA rA : A →ₗ[K] Module.End K M} [IsBimoduleAlgebra lA rA] {lam : K} {α : M →ₗ[K] A}
    (hα : IsOOperator lA rA lam α) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) ↔ GoperCorConds lA rA lam α :=
  isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_iff
    ((isExtendedOOperator_zero_iff_isOOperator lA rA lam (0 : K) (0 : K) α).mpr hα)
    (isAInvariant_zero lA rA (0 : K))

/-- **Corollary 4.9(ii)**: for a finite-dimensional pure `A`-bimodule `(V, lA, rA)` (no `[Mul V]`)
and a pure-bimodule extended $\mathcal{O}$-operator `α` with extension `β` of mass `κ`,
`semidirectLiftSkewTensor lA rA α` is a solution of the GNYBES in `DualBimoduleSemidirect lA rA`. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isBimoduleExtendedOOperator [Module.Finite K V]
    {lA rA : A →ₗ[K] Module.End K V} [IsBimodule lA rA] {κ : K} {β α : V →ₗ[K] A}
    (hα : IsBimoduleExtendedOOperator lA rA κ β α) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) := by
  obtain ⟨hbal, hinvκ, hop⟩ := hα
  have hdef : bimoduleOOpDefect lA rA α = fun u v ↦ κ • (β u * β v) := by
    funext u v
    exact hop u v
  rw [isGNYBESolution_semidirectLiftSkewTensor_iff, isGeneralizedOOperator_iff, hdef]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sixGoperConds_kappa hbal hinvκ
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Corollary 4.9(ii) (trivial-multiplication `A`-bimodule Novikov algebra form)**: when `M` has
trivial multiplication, every extended $\mathcal{O}$-operator of any weight `lam` and mass `(κ, μ)`
yields a GNYBES solution `semidirectLiftSkewTensor lA rA α`. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isTrivial [Module.Finite K M]
    {lA rA : A →ₗ[K] Module.End K M} [IsBimodule lA rA] {lam κ μ : K} {β α : M →ₗ[K] A}
    (htriv : IsTrivial M) (hα : IsExtendedOOperator lA rA lam κ μ β α) :
    IsGNYBESolution (semidirectLiftSkewTensor lA rA α) :=
  isGNYBESolution_semidirectLiftSkewTensor_of_isBimoduleExtendedOOperator
    ((isExtendedOOperator_iff_isBimoduleExtendedOOperator_of_isTrivial
      lA rA lam κ μ β α htriv).mp hα)

/-- **Corollary 4.9(iii)**: on a finite-dimensional left Novikov `K`-algebra `A`, every linear
endomorphism `α : Module.End K A` satisfying `IsExtendedSelfOp 0 κhat α` (i.e., an extended
$\mathcal{O}$-operator of weight `0` with extension `β = id` of mass `(κ, μ)` with `κ + μ = κhat`
associated to `(A, L_A, R_A)`) produces a skew-symmetric solution
`semidirectLiftSkewTensor (mulLeft K) (mulRight K) α` of the GNYBES in
`DualBimoduleSemidirect (mulLeft K) (mulRight K)`. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedSelfOp [Module.Finite K A]
    {κhat : K} {α : Module.End K A} (hα : IsExtendedSelfOp (0 : K) κhat α) :
    IsGNYBESolution (semidirectLiftSkewTensor (mulLeft K (A := A)) (mulRight K (A := A)) α) := by
  have hext : IsExtendedOOperator (mulLeft K (A := A)) (mulRight K (A := A))
      (0 : K) κhat (0 : K) LinearMap.id α := by
    rw [isExtendedOOperator_id_iff_isExtendedSelfOp, add_zero]
    exact hα
  exact isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedOOperator_zero_weight hext
    (isAInvariant_id (0 : K))

end Cor49Theorems

section CounterexampleAndWitness

/-- **Counterexample to unguarded Corollary 4.9(i) and (i)(a) when `κ = 0` and `μ ≠ 0`**: on the
genuine one-dimensional left Novikov `ℚ`-algebras `A = ℚ` and `M = ℚ` with zero bimodule actions
`lA = 0`, `rA = 0`, and operators `α = β = id`, `lam = 0`, `κ = 0`, `μ = 1`, all hypotheses of
Corollary 4.9(i) and (i)(a) hold (including `IsBimoduleAlgebra`, `IsExtendedOOperator`, and
`GoperCorConds`), yet `β` fails `IsAInvariant lA rA 1 β` and
`semidirectLiftSkewTensor lA rA α` is NOT a solution of the GNYBES. -/
theorem counterexample_cor_goper_kappa_zero_mu_nonzero :
    let lA : ℚ →ₗ[ℚ] Module.End ℚ ℚ := 0
    let rA : ℚ →ₗ[ℚ] Module.End ℚ ℚ := 0
    let α : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    let β : ℚ →ₗ[ℚ] ℚ := LinearMap.id
    IsLeftNovikovMul ℚ ∧
      IsBimoduleAlgebra lA rA ∧
      IsExtendedOOperator lA rA (0 : ℚ) (0 : ℚ) (1 : ℚ) β α ∧
      GoperCorConds lA rA (0 : ℚ) α ∧
      ¬ IsAInvariant lA rA (1 : ℚ) β ∧
      ¬ IsGNYBESolution (semidirectLiftSkewTensor lA rA α) := by
  let _ : LeftNovikovRing ℚ := CommRing.instLeftNovikovRing
  let _ : LeftNovikovAlgebra ℚ ℚ := Algebra.instLeftNovikovAlgebra
  let lA : ℚ →ₗ[ℚ] Module.End ℚ ℚ := 0
  let rA : ℚ →ₗ[ℚ] Module.End ℚ ℚ := 0
  let α : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  let β : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  have hba : IsBimoduleAlgebra lA rA :=
    { toIsBimodule := isBimodule_zero
      assoc_symm_M := fun x y z ↦ by simp [associator_apply]; ring
      mul_right_comm_M := fun x y z ↦ _root_.mul_right_comm x y z
      lA_mul_compat := fun _ _ _ ↦ by simp [lA, rA]
      rA_mul_symm := fun _ _ _ ↦ by simp [rA]
      lA_mul_right_comm := fun _ _ _ ↦ by simp [lA]
      rA_mul_assoc := fun _ _ _ ↦ by simp [rA] }
  refine ⟨IsLeftNovikovMul.of_leftNovikovRing, hba, ?_, goperCorConds_zero_weight lA rA α, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ rfl, isAInvariant_zero_mass lA rA β,
      ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩, fun u v ↦ by simp⟩
  · intro hinv
    have h11 := hinv.1 (1 : ℚ) (1 : ℚ)
    simp at h11
  · intro hgnybe
    have hgen := ((isGNYBESolution_semidirectLiftSkewTensor_iff α).mp hgnybe).2.2
    have hcon3 := (isGeneralizedOOperator_iff.mp hgen).1 (1 : ℚ) (1 : ℚ) (1 : ℚ)
    simp only [bimoduleOOpDefect_def, symmMul_def, α, LinearMap.zero_apply,
      LinearMap.id_coe, id_eq, add_zero, map_zero, sub_zero, mul_one] at hcon3
    norm_num at hcon3

/-- **Non-vacuity witness for Theorem 4.8 and Corollary 4.9(iii)**: lifting the non-scalar Baxter
operator `baiMengBaxter ℚ` on the two-dimensional left Novikov algebra `BaiMeng2D ℚ` yields a
non-zero skew-symmetric solution of the GNYBES in the four-dimensional coadjoint semidirect product
`DualBimoduleSemidirect (mulLeft ℚ) (mulRight ℚ)`. -/
theorem isGNYBESolution_semidirectLiftSkewTensor_baiMengBaxter :
    let _ : Module.Finite ℚ (BaiMeng2D ℚ) :=
      Module.Finite.of_surjective
        (BilinCarrier.ofVal : (ℚ × ℚ) →ₗ[ℚ] BaiMeng2D ℚ) fun x ↦ ⟨x.val, rfl⟩
    let r := semidirectLiftSkewTensor (mulLeft ℚ (A := BaiMeng2D ℚ))
      (mulRight ℚ (A := BaiMeng2D ℚ)) (baiMengBaxter ℚ)
    IsSkewSymmTensor r ∧ IsGNYBESolution r ∧ r ≠ 0 := by
  let _ : Module.Finite ℚ (BaiMeng2D ℚ) :=
    Module.Finite.of_surjective
      (BilinCarrier.ofVal : (ℚ × ℚ) →ₗ[ℚ] BaiMeng2D ℚ) fun x ↦ ⟨x.val, rfl⟩
  let r := semidirectLiftSkewTensor (mulLeft ℚ (A := BaiMeng2D ℚ))
    (mulRight ℚ (A := BaiMeng2D ℚ)) (baiMengBaxter ℚ)
  refine ⟨isSkewSymmTensor_semidirectLiftSkewTensor _ _ _,
    isGNYBESolution_semidirectLiftSkewTensor_of_isExtendedSelfOp (isBaxterOperator_baiMengBaxter ℚ),
    fun hr0 ↦ ?_⟩
  have h1 := congrArg
    (fun t ↦ (tensorToHom t (semidirectDualOfMod (baiMengE₁ ℚ))).algPart.val.1) hr0
  rw [tensorToHom_semidirectLiftSkewTensor, semidirectLiftSkewOp_semidirectDualOfMod,
    map_zero, LinearMap.zero_apply] at h1
  change (1 : ℚ) = 0 at h1
  exact one_ne_zero h1

end CounterexampleAndWitness

end Corollary49

end Papers.arxiv_2505_20735
