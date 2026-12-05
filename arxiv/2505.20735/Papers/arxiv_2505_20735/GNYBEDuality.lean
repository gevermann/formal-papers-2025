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

public import PaperLib.Algebra.NonAssociative.Novikov.YangBaxter

/-!
# Coboundary GNYBES Duality and Skew-Symmetric NYBE Reduction

Complete proof of Hong–Bai–Guo (2023) Lemma 3.21, cited in Remark 4.2 (`\label{def-gnybe}`,
lines 2746–2763) of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov
Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`:

1. **Iterated coboundary maps and triple dual pairings** (`iterCoboundaryLeft`,
   `iterCoboundaryRight`, `tripleDualEval_iterCoboundaryLeft`,
   `tripleDualEval_iterCoboundaryRight`): pairing `(Δ_r ⊗ id) ∘ Δ_r` and `(id ⊗ Δ_r) ∘ Δ_r`
   against `a' ⊗ b' ⊗ c'` recovers the iterated coboundary dual products
   `(a' ∘_Δ b') ∘_Δ c'` and `a' ∘_Δ (b' ∘_Δ c')`.
2. **Core $3$-tensor identities** (`iterCoboundary_alt12_eq_neg_gnybeTensor1`,
   `iterCoboundary_alt23_eq_neg_gnybeTensor2`): over any commutative ring `R` and any left Novikov
   `R`-algebra `A`, antisymmetrizing the coassociator in legs `(1, 2)` yields `-gnybeTensor1 r a`,
   and antisymmetrizing `(Δ_r ⊗ id) (Δ_r a)` in legs `(2, 3)` yields `-gnybeTensor2 r a`.
3. **Dual pairing consequences and Hong–Bai–Guo Lemma 3.21**
   (`coboundaryDualMul_assoc_symm_apply`, `coboundaryDualMul_right_comm_sub_apply`,
   `isLeftNovikovMul_coboundaryDualAlg_of_isGNYBESolution`,
   `isGNYBESolution_iff_isLeftNovikovMul_coboundaryDualAlg`): over any commutative ring `R`, every
   solution `r` of GNYBES equips `CoboundaryDualAlg r` with a left Novikov multiplication, and
   over any field `K` (without finite-dimensionality assumptions) the converse holds as well.
4. **Skew-symmetric reduction from NYBE to GNYBES** (`gnybeTensor1_eq_of_isSkewSymmTensor`,
   `gnybeTensor2_eq_of_isSkewSymmTensor`, `isGNYBESolution_of_isSkewSymm_isNYBESolution`,
   `coboundaryDualMul_eq_of_isSkewSymmTensor`,
   `neg_tensorToHom_coboundaryDualMul_of_isNYBESolution`): for skew-symmetric `r`, both GNYBES
   tensors factor linearly through `nybeTensor r`, so every skew-symmetric NYBE solution solves
   GNYBES.

## Source correspondence

- `Extended_O-operator-5-26-new.tex`, Section 4, Remark 4.2
  (`\label{def-gnybe}`, lines 2746–2763), citing Hong–Bai–Guo (2023) Lemma 3.21.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Iterated coboundary maps and triple dual pairings -/

section IteratedCoboundary

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Left-iterated coboundary `R`-linear map `(Δ_r ⊗ id) ∘ Δ_r : A →ₗ[R] A ⊗[R] (A ⊗[R] A)`
(reassociated into the right-nested triple tensor product). -/
def iterCoboundaryLeft (r : A ⊗[R] A) : A →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map (novikovCoboundary r) LinearMap.id) ∘ₗ novikovCoboundary r

/-- Definitional unfolding of `iterCoboundaryLeft`. -/
theorem iterCoboundaryLeft_def (r : A ⊗[R] A) (a : A) :
    iterCoboundaryLeft r a =
      (TensorProduct.assoc R A A A).toLinearMap
        (TensorProduct.map (novikovCoboundary r) LinearMap.id (novikovCoboundary r a)) := rfl

/-- Right-iterated coboundary `R`-linear map `(id ⊗ Δ_r) ∘ Δ_r : A →ₗ[R] A ⊗[R] (A ⊗[R] A)`. -/
def iterCoboundaryRight (r : A ⊗[R] A) : A →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.map LinearMap.id (novikovCoboundary r) ∘ₗ novikovCoboundary r

/-- Definitional unfolding of `iterCoboundaryRight`. -/
theorem iterCoboundaryRight_def (r : A ⊗[R] A) (a : A) :
    iterCoboundaryRight r a =
      TensorProduct.map LinearMap.id (novikovCoboundary r) (novikovCoboundary r a) := rfl

omit [SMulCommClass R A A] [IsScalarTower R A A] in
private lemma tripleDualEval_assoc_tmul (a' b' c' : Module.Dual R A) (u : A ⊗[R] A) (y : A) :
    tripleDualEval a' b' c' ((TensorProduct.assoc R A A A).toLinearMap (u ⊗ₜ[R] y)) =
      pairDualEval a' b' u * c' y := by
  induction u using TensorProduct.inductionOn with
  | tmul p q =>
    simp [mul_assoc]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂, map_add, add_mul]

omit [SMulCommClass R A A] [IsScalarTower R A A] in
private lemma tripleDualEval_tmul_right (a' b' c' : Module.Dual R A) (x : A) (u : A ⊗[R] A) :
    tripleDualEval a' b' c' (x ⊗ₜ[R] u) = a' x * pairDualEval b' c' u := by
  induction u using TensorProduct.inductionOn with
  | tmul p q =>
    simp
  | add u₁ u₂ hu₁ hu₂ =>
    simp [TensorProduct.tmul_add, map_add, hu₁, hu₂, mul_add]

private lemma tripleDualEval_assoc_map_left (a' b' c' : Module.Dual R A) (r t : A ⊗[R] A) :
    tripleDualEval a' b' c'
        ((TensorProduct.assoc R A A A).toLinearMap
          (TensorProduct.map (novikovCoboundary r) LinearMap.id t)) =
      pairDualEval (coboundaryDualMul r a' b') c' t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, tripleDualEval_assoc_tmul,
      pairDualEval_tmul, coboundaryDualMul_apply]
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, map_add, map_add, ht₁, ht₂, map_add]

private lemma tripleDualEval_map_right (a' b' c' : Module.Dual R A) (r t : A ⊗[R] A) :
    tripleDualEval a' b' c' (TensorProduct.map LinearMap.id (novikovCoboundary r) t) =
      pairDualEval a' (coboundaryDualMul r b' c') t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    simp [tripleDualEval_tmul_right]
  | add t₁ t₂ ht₁ ht₂ =>
    simp [map_add, ht₁, ht₂]

/-- Triple dual pairing of `iterCoboundaryLeft r a` evaluates the left-associated dual product
`(a' ∘_Δ b') ∘_Δ c'` at `a`. -/
theorem tripleDualEval_iterCoboundaryLeft (a' b' c' : Module.Dual R A) (r : A ⊗[R] A) (a : A) :
    tripleDualEval a' b' c' (iterCoboundaryLeft r a) =
      coboundaryDualMul r (coboundaryDualMul r a' b') c' a := by
  rw [iterCoboundaryLeft_def, tripleDualEval_assoc_map_left, coboundaryDualMul_apply]

/-- Triple dual pairing of `iterCoboundaryRight r a` evaluates the right-associated dual product
`a' ∘_Δ (b' ∘_Δ c')` at `a`. -/
theorem tripleDualEval_iterCoboundaryRight (a' b' c' : Module.Dual R A) (r : A ⊗[R] A) (a : A) :
    tripleDualEval a' b' c' (iterCoboundaryRight r a) =
      coboundaryDualMul r a' (coboundaryDualMul r b' c') a := by
  rw [iterCoboundaryRight_def, tripleDualEval_map_right, coboundaryDualMul_apply]

end IteratedCoboundary

/-! ### 2. Core $3$-tensor identities for `G₁` and `G₂` -/

section TensorIdentities

section MinimalTensorHelpers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma tensor_bilin_eq_of_tmul {M : Type*} [AddCommMonoid M]
    (f g : (A ⊗[R] A) → (A ⊗[R] A) → M)
    (hf₁ : ∀ r₁ r₂ s, f (r₁ + r₂) s = f r₁ s + f r₂ s)
    (hf₂ : ∀ r s₁ s₂, f r (s₁ + s₂) = f r s₁ + f r s₂)
    (hg₁ : ∀ r₁ r₂ s, g (r₁ + r₂) s = g r₁ s + g r₂ s)
    (hg₂ : ∀ r s₁ s₂, g r (s₁ + s₂) = g r s₁ + g r s₂)
    (htmul : ∀ x y u v : A, f (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) = g (x ⊗ₜ[R] y) (u ⊗ₜ[R] v))
    (r s : A ⊗[R] A) : f r s = g r s := by
  induction r using TensorProduct.inductionOn with
  | tmul x y =>
    induction s using TensorProduct.inductionOn with
    | tmul u v => exact htmul x y u v
    | add s₁ s₂ h₁ h₂ => rw [hf₂, hg₂, h₁, h₂]
  | add r₁ r₂ h₁ h₂ => rw [hf₁, hg₁, h₁, h₂]

private def cobLeft (f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)) (r₁ r₂ : A ⊗[R] A) (a : A) :
    A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).toLinearMap (TensorProduct.map (g r₂) LinearMap.id (f r₁ a))

private def cobRight (f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)) (r₁ r₂ : A ⊗[R] A) (a : A) :
    A ⊗[R] (A ⊗[R] A) :=
  TensorProduct.map LinearMap.id (g r₂) (f r₁ a)

private lemma cobLeft_add_left {f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)}
    (hf : ∀ s₁ s₂, f (s₁ + s₂) = f s₁ + f s₂) (r₁ r₂ s : A ⊗[R] A) (a : A) :
    cobLeft f g (r₁ + r₂) s a = cobLeft f g r₁ s a + cobLeft f g r₂ s a := by
  simp only [cobLeft, hf, LinearMap.add_apply, map_add]

private lemma cobLeft_add_right {f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)}
    (hg : ∀ s₁ s₂, g (s₁ + s₂) = g s₁ + g s₂) (r s₁ s₂ : A ⊗[R] A) (a : A) :
    cobLeft f g r (s₁ + s₂) a = cobLeft f g r s₁ a + cobLeft f g r s₂ a := by
  simp only [cobLeft, hg, TensorProduct.map_add_left, LinearMap.add_apply, map_add]

private lemma cobRight_add_left {f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)}
    (hf : ∀ s₁ s₂, f (s₁ + s₂) = f s₁ + f s₂) (r₁ r₂ s : A ⊗[R] A) (a : A) :
    cobRight f g (r₁ + r₂) s a = cobRight f g r₁ s a + cobRight f g r₂ s a := by
  simp only [cobRight, hf, LinearMap.add_apply, map_add]

private lemma cobRight_add_right {f g : (A ⊗[R] A) → A →ₗ[R] (A ⊗[R] A)}
    (hg : ∀ s₁ s₂, g (s₁ + s₂) = g s₁ + g s₂) (r s₁ s₂ : A ⊗[R] A) (a : A) :
    cobRight f g r (s₁ + s₂) a = cobRight f g r s₁ a + cobRight f g r s₂ a := by
  simp only [cobRight, hg, TensorProduct.map_add_right, LinearMap.add_apply]

end MinimalTensorHelpers

section Decomposition

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

private def cobL (r : A ⊗[R] A) : A →ₗ[R] (A ⊗[R] A) where
  toFun a := TensorProduct.map (mulLeft R a) LinearMap.id r
  map_add' a b := by simp only [map_add, TensorProduct.map_add_left, LinearMap.add_apply]
  map_smul' c a := by simp only [map_smul, TensorProduct.map_smul_left, LinearMap.smul_apply,
    RingHom.id_apply]

private def cobR (r : A ⊗[R] A) : A →ₗ[R] (A ⊗[R] A) where
  toFun a := TensorProduct.map LinearMap.id (mulSymm R a) r
  map_add' a b := by simp only [map_add, TensorProduct.map_add_right, LinearMap.add_apply]
  map_smul' c a := by simp only [map_smul, TensorProduct.map_smul_right, LinearMap.smul_apply,
    RingHom.id_apply]

private lemma cobL_add (r₁ r₂ : A ⊗[R] A) : cobL (r₁ + r₂) = cobL r₁ + cobL r₂ := by
  ext a
  change TensorProduct.map (mulLeft R a) LinearMap.id (r₁ + r₂) =
    TensorProduct.map (mulLeft R a) LinearMap.id r₁ +
      TensorProduct.map (mulLeft R a) LinearMap.id r₂
  exact map_add _ r₁ r₂

private lemma cobR_add (r₁ r₂ : A ⊗[R] A) : cobR (r₁ + r₂) = cobR r₁ + cobR r₂ := by
  ext a
  change TensorProduct.map LinearMap.id (mulSymm R a) (r₁ + r₂) =
    TensorProduct.map LinearMap.id (mulSymm R a) r₁ +
      TensorProduct.map LinearMap.id (mulSymm R a) r₂
  exact map_add _ r₁ r₂

private lemma novikovCoboundary_eq_add (r : A ⊗[R] A) :
    novikovCoboundary r = cobL r + cobR r := by
  ext a
  rw [novikovCoboundary_def, LinearMap.add_apply]
  rfl

private def actLeg1 (a : A) : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.map (mulLeft R a) LinearMap.id

private def actLeg2 (a : A) : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.map LinearMap.id (TensorProduct.map (mulLeft R a) LinearMap.id)

private def actLeg3Symm (a : A) : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))

private lemma actLeg2_tmul (a x y z : A) :
    actLeg2 (R := R) a (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] ((a * y) ⊗ₜ[R] z) := rfl

private lemma actLeg3Symm_tmul (a x y z : A) :
    actLeg3Symm (R := R) a (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] (y ⊗ₜ[R] symmMul a z) := rfl

private lemma tensorSwap12_actLeg3Symm (a : A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tensorSwap12 R A (actLeg3Symm (R := R) a Ω) =
      actLeg3Symm (R := R) a (tensorSwap12 R A Ω) := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma tensorSwap12_actLeg1 (a : A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tensorSwap12 R A (actLeg1 (R := R) a Ω) = actLeg2 (R := R) a (tensorSwap12 R A Ω) := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma tensorSwap12_actLeg2 (a : A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tensorSwap12 R A (actLeg2 (R := R) a Ω) = actLeg1 (R := R) a (tensorSwap12 R A Ω) := by
  have h := congrArg (tensorSwap12 R A) (tensorSwap12_actLeg1 (R := R) a (tensorSwap12 R A Ω))
  simpa only [tensorSwap12_tensorSwap12] using h.symm

private lemma actLeg1_sub_actLeg2_add_swap12 (a : A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    actLeg1 (R := R) a (tensorSwap12 R A Ω + Ω) -
        actLeg2 (R := R) a (tensorSwap12 R A Ω + Ω) =
      (actLeg1 (R := R) a Ω - tensorSwap12 R A (actLeg1 (R := R) a Ω)) -
        (actLeg2 (R := R) a Ω - tensorSwap12 R A (actLeg2 (R := R) a Ω)) := by
  rw [map_add, map_add, ← tensorSwap12_actLeg2, ← tensorSwap12_actLeg1]
  abel

private lemma cobLeft_LL_tmul (x y u v a : A) :
    cobLeft cobL cobL (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = ((a * x) * u) ⊗ₜ[R] (v ⊗ₜ[R] y) := rfl

private lemma cobLeft_LR_tmul (x y u v a : A) :
    cobLeft cobL cobR (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = u ⊗ₜ[R] (symmMul (a * x) v ⊗ₜ[R] y) := rfl

private lemma cobLeft_RR_tmul (x y u v a : A) :
    cobLeft cobR cobR (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = u ⊗ₜ[R] (symmMul x v ⊗ₜ[R] symmMul a y) := rfl

private lemma cobRight_LR_tmul (x y u v a : A) :
    cobRight cobL cobR (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = (a * x) ⊗ₜ[R] (u ⊗ₜ[R] symmMul y v) := rfl

private lemma cobRight_RL_tmul (x y u v a : A) :
    cobRight cobR cobL (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = x ⊗ₜ[R] ((symmMul a y * u) ⊗ₜ[R] v) := rfl

private lemma cobRight_RR_tmul (x y u v a : A) :
    cobRight cobR cobR (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) a = x ⊗ₜ[R] (u ⊗ₜ[R] symmMul (symmMul a y) v) := rfl

private lemma iterCoboundaryLeft_eq_sum (r : A ⊗[R] A) (a : A) :
    iterCoboundaryLeft r a =
      cobLeft cobL cobL r r a + cobLeft cobL cobR r r a +
        cobLeft cobR cobL r r a + cobLeft cobR cobR r r a := by
  rw [iterCoboundaryLeft_def, novikovCoboundary_eq_add r]
  simp only [LinearMap.add_apply, TensorProduct.map_add_left, map_add, cobLeft]
  abel

private lemma iterCoboundaryRight_eq_sum (r : A ⊗[R] A) (a : A) :
    iterCoboundaryRight r a =
      cobRight cobL cobL r r a + cobRight cobL cobR r r a +
        cobRight cobR cobL r r a + cobRight cobR cobR r r a := by
  rw [iterCoboundaryRight_def, novikovCoboundary_eq_add r]
  simp only [LinearMap.add_apply, TensorProduct.map_add_right, map_add, cobRight]
  abel

private lemma cobLeft_RL_eq (r₁ r₂ : A ⊗[R] A) (a : A) :
    cobLeft cobR cobL r₁ r₂ a = actLeg3Symm (R := R) a (legMul1312 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ cobLeft cobR cobL s t a)
    (fun s t ↦ actLeg3Symm (R := R) a (legMul1312 s t))
    (fun _ _ _ ↦ cobLeft_add_left cobR_add _ _ _ a)
    (fun _ _ _ ↦ cobLeft_add_right cobL_add _ _ _ a)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

private lemma cobLeft_RR_swap_eq (r₁ r₂ : A ⊗[R] A) (a : A) :
    cobLeft cobR cobR r₂ r₁ a = actLeg3Symm (R := R) a (legSymm1223 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ cobLeft cobR cobR t s a)
    (fun s t ↦ actLeg3Symm (R := R) a (legSymm1223 s t))
    (fun _ _ _ ↦ cobLeft_add_right cobR_add _ _ _ a)
    (fun _ _ _ ↦ cobLeft_add_left cobR_add _ _ _ a)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun x y u v ↦ by
      simp only [cobLeft_RR_tmul, legSymm1223_tmul, actLeg3Symm_tmul, symmMul_comm u y])
    r₁ r₂

private lemma cobRight_LL_eq (r₁ r₂ : A ⊗[R] A) (a : A) :
    cobRight cobL cobL r₁ r₂ a = actLeg1 (R := R) a (legMul1223 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ cobRight cobL cobL s t a)
    (fun s t ↦ actLeg1 (R := R) a (legMul1223 s t))
    (fun _ _ _ ↦ cobRight_add_left cobL_add _ _ _ a)
    (fun _ _ _ ↦ cobRight_add_right cobL_add _ _ _ a)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

private lemma cobRight_LR_eq (r₁ r₂ : A ⊗[R] A) (a : A) :
    cobRight cobL cobR r₁ r₂ a = actLeg1 (R := R) a (legSymm1323 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ cobRight cobL cobR s t a)
    (fun s t ↦ actLeg1 (R := R) a (legSymm1323 s t))
    (fun _ _ _ ↦ cobRight_add_left cobL_add _ _ _ a)
    (fun _ _ _ ↦ cobRight_add_right cobR_add _ _ _ a)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

private lemma tensorSwap12_cobRight_LR_swap (r₁ r₂ : A ⊗[R] A) (a : A) :
    tensorSwap12 R A (cobRight cobL cobR r₂ r₁ a) = actLeg2 (R := R) a (legSymm1323 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ tensorSwap12 R A (cobRight cobL cobR t s a))
    (fun s t ↦ actLeg2 (R := R) a (legSymm1323 s t))
    (fun _ _ _ ↦ by rw [cobRight_add_right cobR_add, map_add])
    (fun _ _ _ ↦ by rw [cobRight_add_left cobL_add, map_add])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun x y u v ↦ by
      simp only [cobRight_LR_tmul, tensorSwap12_tmul, legSymm1323_tmul, actLeg2_tmul,
        symmMul_comm v y])
    r₁ r₂

private lemma legMul1213_swap_eq (r₁ r₂ : A ⊗[R] A) :
    legMul1213 (tensorSwap R A A r₁) r₂ = tensorSwap12 R A (legMul1223 r₁ r₂) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ legMul1213 (tensorSwap R A A s) t)
    (fun s t ↦ tensorSwap12 R A (legMul1223 s t))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

end Decomposition

section NovikovIdentities

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

private lemma tensorSwap23_cobLeft_LL (r₁ r₂ : A ⊗[R] A) (a : A) :
    tensorSwap23 R A (cobLeft cobL cobL r₁ r₂ a) = cobLeft cobL cobL r₂ r₁ a :=
  tensor_bilin_eq_of_tmul (fun s t ↦ tensorSwap23 R A (cobLeft cobL cobL s t a))
    (fun s t ↦ cobLeft cobL cobL t s a)
    (fun _ _ _ ↦ by rw [cobLeft_add_left cobL_add, map_add])
    (fun _ _ _ ↦ by rw [cobLeft_add_right cobL_add, map_add])
    (fun _ _ _ ↦ cobLeft_add_right cobL_add _ _ _ a)
    (fun _ _ _ ↦ cobLeft_add_left cobL_add _ _ _ a)
    (fun x y u v ↦ by simp only [cobLeft_LL_tmul, tensorSwap23_tmul, mul_right_comm a x u])
    r₁ r₂

private lemma tensorSwap23_cobLeft_LR_swap (r₁ r₂ : A ⊗[R] A) (a : A) :
    tensorSwap23 R A (cobLeft cobL cobR r₂ r₁ a) =
      actLeg3Symm (R := R) a (legMul1323 r₁ (tensorSwap R A A r₂)) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ tensorSwap23 R A (cobLeft cobL cobR t s a))
    (fun s t ↦ actLeg3Symm (R := R) a (legMul1323 s (tensorSwap R A A t)))
    (fun _ _ _ ↦ by rw [cobLeft_add_right cobR_add, map_add])
    (fun _ _ _ ↦ by rw [cobLeft_add_left cobL_add, map_add])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun x y u v ↦ by
      simp only [cobLeft_LR_tmul, tensorSwap23_tmul, tensorSwap_tmul, legMul1323_tmul,
        actLeg3Symm_tmul, symmMul_mul_left a u y])
    r₁ r₂

private lemma neg_cobRight_RR_sub_swap12 (r₁ r₂ : A ⊗[R] A) (a : A) :
    -(cobRight cobR cobR r₁ r₂ a - tensorSwap12 R A (cobRight cobR cobR r₂ r₁ a)) =
      actLeg3Symm (R := R) a (legMul1323 r₁ r₂ - legMul2313 r₂ r₁) :=
  tensor_bilin_eq_of_tmul
    (fun s t ↦ -(cobRight cobR cobR s t a - tensorSwap12 R A (cobRight cobR cobR t s a)))
    (fun s t ↦ actLeg3Symm (R := R) a (legMul1323 s t - legMul2313 t s))
    (fun _ _ _ ↦ by rw [cobRight_add_left cobR_add, cobRight_add_right cobR_add, map_add]; abel)
    (fun _ _ _ ↦ by rw [cobRight_add_right cobR_add, cobRight_add_left cobR_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, map_sub]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, map_sub]; abel)
    (fun x y u v ↦ by
      simp only [cobRight_RR_tmul, tensorSwap12_tmul, map_sub, legMul1323_tmul, legMul2313_tmul,
        actLeg3Symm_tmul]
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, symmMul_right_comm_sub a y v,
        TensorProduct.tmul_neg, TensorProduct.tmul_neg, neg_neg,
        ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub]
      congr 2
      simp only [symmMul_def, mul_sub, sub_mul]
      abel)
    r₁ r₂

private lemma cobLeft_LR_swap_sub_cobRight_RL (r₁ r₂ : A ⊗[R] A) (a : A) :
    cobLeft cobL cobR r₂ r₁ a - cobRight cobR cobL r₁ r₂ a =
      actLeg2 (R := R) a (legMul1223 r₁ r₂) -
        legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) r₁) r₂ :=
  tensor_bilin_eq_of_tmul (fun s t ↦ cobLeft cobL cobR t s a - cobRight cobR cobL s t a)
    (fun s t ↦ actLeg2 (R := R) a (legMul1223 s t) -
      legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) s) t)
    (fun _ _ _ ↦ by rw [cobLeft_add_right cobR_add, cobRight_add_left cobR_add]; abel)
    (fun _ _ _ ↦ by rw [cobLeft_add_left cobL_add, cobRight_add_right cobL_add]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun x y u v ↦ by
      simp only [cobLeft_LR_tmul, cobRight_RL_tmul, legMul1223_tmul, actLeg2_tmul,
        TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearMap.mul_apply',
        ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub, symmMul_mul_sub a u y])
    r₁ r₂

private lemma alt12_cobLeft_LL_sub_legMul1223 (r₁ r₂ : A ⊗[R] A) (a : A) :
    (cobLeft cobL cobL r₂ r₁ a - legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) r₁) r₂) -
        tensorSwap12 R A (cobLeft cobL cobL r₂ r₁ a -
          legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) r₁) r₂) =
      -(legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) (r₁ + tensorSwap R A A r₁)) r₂ -
        legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id r₂)
          (r₁ + tensorSwap R A A r₁)) :=
  tensor_bilin_eq_of_tmul
    (fun s t ↦
      (cobLeft cobL cobL t s a - legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) s) t) -
        tensorSwap12 R A (cobLeft cobL cobL t s a -
          legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) s) t))
    (fun s t ↦
      -(legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) (s + tensorSwap R A A s)) t -
        legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id t) (s + tensorSwap R A A s)))
    (fun _ _ _ ↦ by
      rw [cobLeft_add_right cobL_add]
      simp only [map_add, map_sub, LinearMap.add_apply]
      abel)
    (fun _ _ _ ↦ by
      rw [cobLeft_add_left cobL_add]
      simp only [map_add, map_sub]
      abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun x y u v ↦ by
      simp only [cobLeft_LL_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        LinearMap.mul_apply', legMul1223_tmul, map_sub, tensorSwap12_tmul, tensorSwap_tmul,
        map_add, LinearMap.add_apply, legMul1312_tmul, mul_right_comm a u x,
        mul_right_comm a y u]
      abel)
    r₁ r₂

/-- **Second $3$-tensor coboundary identity**: over any commutative ring `R` and left Novikov
`R`-algebra `A`, antisymmetrizing `iterCoboundaryLeft r a` in tensor legs `(2, 3)` equals
`-gnybeTensor2 r a`. -/
theorem iterCoboundary_alt23_eq_neg_gnybeTensor2 (r : A ⊗[R] A) (a : A) :
    iterCoboundaryLeft r a - tensorSwap23 R A (iterCoboundaryLeft r a) = -gnybeTensor2 r a := by
  let d11 := cobLeft cobL cobL r r a
  let d12 := cobLeft cobL cobR r r a
  let d13 := cobLeft cobR cobL r r a
  let d14 := cobLeft cobR cobR r r a
  have h11 : d11 - tensorSwap23 R A d11 = 0 := by rw [tensorSwap23_cobLeft_LL r r a, sub_self]
  have h12 : d12 - tensorSwap23 R A d12 =
      -(actLeg3Symm (R := R) a (legMul1323 r (tensorSwap R A A r)) -
        tensorSwap23 R A (actLeg3Symm (R := R) a (legMul1323 r (tensorSwap R A A r)))) := by
    rw [← tensorSwap23_cobLeft_LR_swap r r a, tensorSwap23_tensorSwap23]
    abel
  have h13 : d13 = actLeg3Symm (R := R) a (legMul1312 r r) := cobLeft_RL_eq r r a
  have h14 : d14 = actLeg3Symm (R := R) a (legSymm1223 r r) := cobLeft_RR_swap_eq r r a
  rw [iterCoboundaryLeft_eq_sum, gnybeTensor2_def]
  change (d11 + d12 + d13 + d14) - tensorSwap23 R A (d11 + d12 + d13 + d14) =
    -(actLeg3Symm (R := R) a
        (legMul1323 r (tensorSwap R A A r) - legSymm1223 r r - legMul1312 r r) -
      tensorSwap23 R A (actLeg3Symm (R := R) a
        (legMul1323 r (tensorSwap R A A r) - legSymm1223 r r - legMul1312 r r)))
  simp only [map_add, map_sub]
  calc
    d11 + d12 + d13 + d14 -
        (tensorSwap23 R A d11 + tensorSwap23 R A d12 +
          tensorSwap23 R A d13 + tensorSwap23 R A d14)
      = (d11 - tensorSwap23 R A d11) + (d12 - tensorSwap23 R A d12) +
          (d13 - tensorSwap23 R A d13) + (d14 - tensorSwap23 R A d14) := by abel
    _ = _ := by rw [h11, h12, h13, h14]; abel

/-- **First $3$-tensor coboundary identity**: over any commutative ring `R` and left Novikov
`R`-algebra `A`, antisymmetrizing the coassociator `iterCoboundaryLeft r a -
iterCoboundaryRight r a` in tensor legs `(1, 2)` equals `-gnybeTensor1 r a`. -/
theorem iterCoboundary_alt12_eq_neg_gnybeTensor1 (r : A ⊗[R] A) (a : A) :
    (iterCoboundaryLeft r a - iterCoboundaryRight r a) -
        tensorSwap12 R A (iterCoboundaryLeft r a - iterCoboundaryRight r a) =
      -gnybeTensor1 r a := by
  let d11 := cobLeft cobL cobL r r a
  let d12 := cobLeft cobL cobR r r a
  let d13 := cobLeft cobR cobL r r a
  let d14 := cobLeft cobR cobR r r a
  let d21 := cobRight cobL cobL r r a
  let d22 := cobRight cobL cobR r r a
  let d23 := cobRight cobR cobL r r a
  let d24 := cobRight cobR cobR r r a
  let err := legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) r) r
  have hpart4 :
      ((d13 + d14) - tensorSwap12 R A (d13 + d14)) - (d24 - tensorSwap12 R A d24) =
        -actLeg3Symm (R := R) a (legMul2313 r r - legMul1323 r r -
          ((legMul1312 r r + legSymm1223 r r) -
            tensorSwap12 R A (legMul1312 r r + legSymm1223 r r))) := by
    have h24 := neg_cobRight_RR_sub_swap12 r r a
    dsimp only [d13, d14, d24]
    rw [cobLeft_RL_eq r r a, cobLeft_RR_swap_eq r r a, ← map_add, tensorSwap12_actLeg3Symm,
      ← map_sub, sub_eq_add_neg, h24]
    simp only [map_sub, map_add]
    abel
  have hpart1_symm :
      -(d22 - tensorSwap12 R A d22) =
        -(actLeg1 (R := R) a (legSymm1323 r r) - actLeg2 (R := R) a (legSymm1323 r r)) := by
    dsimp only [d22]
    rw [tensorSwap12_cobRight_LR_swap r r a, cobRight_LR_eq r r a]
  have hpart1_mul :
      -(d21 - tensorSwap12 R A d21) +
          (actLeg2 (R := R) a (legMul1223 r r) -
            tensorSwap12 R A (actLeg2 (R := R) a (legMul1223 r r))) =
        -(actLeg1 (R := R) a (legMul1213 (tensorSwap R A A r) r + legMul1223 r r) -
          actLeg2 (R := R) a (legMul1213 (tensorSwap R A A r) r + legMul1223 r r)) := by
    dsimp only [d21]
    rw [cobRight_LL_eq r r a, legMul1213_swap_eq r r, actLeg1_sub_actLeg2_add_swap12]
    abel
  have hpart23 :
      (d11 - err) - tensorSwap12 R A (d11 - err) =
        -(legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) (r + tensorSwap R A A r)) r -
          legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id r) (r + tensorSwap R A A r)) :=
    alt12_cobLeft_LL_sub_legMul1223 r r a
  have hdecomp :
      (d11 + d12 + d13 + d14) - (d21 + d22 + d23 + d24) =
        (d11 - err) + (actLeg2 (R := R) a (legMul1223 r r) - d21) - d22 + (d13 + d14) - d24 := by
    have hsplit : (d11 + d12 + d13 + d14) - (d21 + d22 + d23 + d24) =
        d11 + (d12 - d23) - d21 - d22 + (d13 + d14) - d24 := by abel
    rw [hsplit, cobLeft_LR_swap_sub_cobRight_RL r r a]
    abel
  rw [iterCoboundaryLeft_eq_sum, iterCoboundaryRight_eq_sum, gnybeTensor1_def]
  change ((d11 + d12 + d13 + d14) - (d21 + d22 + d23 + d24)) -
      tensorSwap12 R A ((d11 + d12 + d13 + d14) - (d21 + d22 + d23 + d24)) =
    -((actLeg1 (R := R) a (legMul1213 (tensorSwap R A A r) r + legMul1223 r r + legSymm1323 r r) -
        actLeg2 (R := R) a
          (legMul1213 (tensorSwap R A A r) r + legMul1223 r r + legSymm1323 r r)) +
      (legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) (r + tensorSwap R A A r)) r -
        legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id r) (r + tensorSwap R A A r)) +
      actLeg3Symm (R := R) a (legMul2313 r r - legMul1323 r r -
        ((legMul1312 r r + legSymm1223 r r) -
          tensorSwap12 R A (legMul1312 r r + legSymm1223 r r))))
  rw [hdecomp]
  calc
    (d11 - err) + (actLeg2 a (legMul1223 r r) - d21) - d22 + (d13 + d14) - d24 -
        tensorSwap12 R A ((d11 - err) + (actLeg2 a (legMul1223 r r) - d21) - d22 +
          (d13 + d14) - d24)
      = ((d11 - err) - tensorSwap12 R A (d11 - err)) +
          (-(d21 - tensorSwap12 R A d21) +
            (actLeg2 a (legMul1223 r r) - tensorSwap12 R A (actLeg2 a (legMul1223 r r)))) +
          -(d22 - tensorSwap12 R A d22) +
          (((d13 + d14) - tensorSwap12 R A (d13 + d14)) - (d24 - tensorSwap12 R A d24)) := by
        simp only [map_sub, map_add]; abel
    _ = _ := by
      rw [hpart23, hpart1_mul, hpart1_symm, hpart4]
      simp only [map_add, map_sub]
      abel

end NovikovIdentities

end TensorIdentities

/-! ### 3. Dual pairing identities and Hong–Bai–Guo Lemma 3.21 -/

section DualPairingAndEquivalence

section CommRingDirection

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- Pairing identity relating the left-symmetry defect of `coboundaryDualMul r` to
`gnybeTensor1 r a`. -/
theorem coboundaryDualMul_assoc_symm_apply (a' b' c' : Module.Dual R A) (r : A ⊗[R] A) (a : A) :
    ((coboundaryDualMul r (coboundaryDualMul r a' b') c' -
        coboundaryDualMul r a' (coboundaryDualMul r b' c')) -
      (coboundaryDualMul r (coboundaryDualMul r b' a') c' -
        coboundaryDualMul r b' (coboundaryDualMul r a' c'))) a =
      -tripleDualEval a' b' c' (gnybeTensor1 r a) := by
  have h := congrArg (tripleDualEval a' b' c') (iterCoboundary_alt12_eq_neg_gnybeTensor1 r a)
  rw [map_neg, map_sub, tripleDualEval_tensorSwap12, map_sub, map_sub,
    tripleDualEval_iterCoboundaryLeft, tripleDualEval_iterCoboundaryRight,
    tripleDualEval_iterCoboundaryLeft, tripleDualEval_iterCoboundaryRight] at h
  simpa only [LinearMap.sub_apply] using h

/-- Pairing identity relating the right-commutativity defect of `coboundaryDualMul r` to
`gnybeTensor2 r a`. -/
theorem coboundaryDualMul_right_comm_sub_apply (a' b' c' : Module.Dual R A) (r : A ⊗[R] A)
    (a : A) :
    (coboundaryDualMul r (coboundaryDualMul r a' b') c' -
        coboundaryDualMul r (coboundaryDualMul r a' c') b') a =
      -tripleDualEval a' b' c' (gnybeTensor2 r a) := by
  have h := congrArg (tripleDualEval a' b' c') (iterCoboundary_alt23_eq_neg_gnybeTensor2 r a)
  rw [map_neg, map_sub, tripleDualEval_tensorSwap23,
    tripleDualEval_iterCoboundaryLeft, tripleDualEval_iterCoboundaryLeft] at h
  simpa only [LinearMap.sub_apply] using h

/-- **Hong–Bai–Guo Lemma 3.21 (forward direction over any commutative ring `R`)**: if
`r : A ⊗[R] A` solves GNYBES in a left Novikov `R`-algebra `A`, then `CoboundaryDualAlg r`
satisfies `IsLeftNovikovMul`. -/
theorem isLeftNovikovMul_coboundaryDualAlg_of_isGNYBESolution {r : A ⊗[R] A}
    (hr : IsGNYBESolution r) :
    IsLeftNovikovMul (CoboundaryDualAlg r) := by
  rw [isLeftNovikovMul_iff]
  rw [isGNYBESolution_iff] at hr
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · apply sub_eq_zero.mp
    ext a
    simp only [CoboundaryDualAlg.sub_val, associator_apply, CoboundaryDualAlg.mul_val,
      CoboundaryDualAlg.zero_val, LinearMap.zero_apply]
    rw [coboundaryDualMul_assoc_symm_apply, hr.1 a, map_zero, neg_zero]
  · apply sub_eq_zero.mp
    ext a
    simp only [CoboundaryDualAlg.sub_val, CoboundaryDualAlg.mul_val,
      CoboundaryDualAlg.zero_val, LinearMap.zero_apply]
    rw [coboundaryDualMul_right_comm_sub_apply, hr.2 a, map_zero, neg_zero]

end CommRingDirection

section FieldEquivalence

variable {K A : Type*} [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]

/-- **Hong–Bai–Guo Lemma 3.21 (Remark 4.2 of Yu–Hong)**: over any field `K` (without
finite-dimensionality assumptions), `r : A ⊗[K] A` is a solution of the GNYBES in a left Novikov
`K`-algebra `A` if and only if `CoboundaryDualAlg r` is a left Novikov algebra. -/
theorem isGNYBESolution_iff_isLeftNovikovMul_coboundaryDualAlg (r : A ⊗[K] A) :
    IsGNYBESolution r ↔ IsLeftNovikovMul (CoboundaryDualAlg r) := by
  refine ⟨isLeftNovikovMul_coboundaryDualAlg_of_isGNYBESolution, fun h ↦ ?_⟩
  rw [isGNYBESolution_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · refine eq_zero_of_forall_tripleDualEval_eq_zero fun a' b' c' ↦ ?_
    have hassoc :
        (associator (⟨a'⟩ : CoboundaryDualAlg r) ⟨b'⟩ ⟨c'⟩ -
          associator (⟨b'⟩ : CoboundaryDualAlg r) ⟨a'⟩ ⟨c'⟩).val a = 0 := by
      rw [h.assoc_symm ⟨a'⟩ ⟨b'⟩ ⟨c'⟩, sub_self, CoboundaryDualAlg.zero_val, LinearMap.zero_apply]
    simp only [CoboundaryDualAlg.sub_val, associator_apply, CoboundaryDualAlg.mul_val] at hassoc
    rw [coboundaryDualMul_assoc_symm_apply, neg_eq_zero] at hassoc
    exact hassoc
  · refine eq_zero_of_forall_tripleDualEval_eq_zero fun a' b' c' ↦ ?_
    have hcomm :
        (((⟨a'⟩ : CoboundaryDualAlg r) * ⟨b'⟩) * ⟨c'⟩ -
          ((⟨a'⟩ : CoboundaryDualAlg r) * ⟨c'⟩) * ⟨b'⟩).val a = 0 := by
      rw [h.mul_right_comm ⟨a'⟩ ⟨b'⟩ ⟨c'⟩, sub_self, CoboundaryDualAlg.zero_val,
        LinearMap.zero_apply]
    simp only [CoboundaryDualAlg.sub_val, CoboundaryDualAlg.mul_val] at hcomm
    rw [coboundaryDualMul_right_comm_sub_apply, neg_eq_zero] at hcomm
    exact hcomm

end FieldEquivalence

end DualPairingAndEquivalence

/-! ### 4. Skew-symmetric reduction from NYBE to GNYBES -/

section SkewSymmReduction

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

private lemma legMul1223_eq_tensorSwap23_legMul1323 (r₁ r₂ : A ⊗[R] A) :
    legMul1223 r₁ r₂ = tensorSwap23 R A (legMul1323 r₁ (tensorSwap R A A r₂)) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ legMul1223 s t)
    (fun s t ↦ tensorSwap23 R A (legMul1323 s (tensorSwap R A A t)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

private lemma legSymm1323_eq_tensorSwap23_legSymm1223 (r₁ r₂ : A ⊗[R] A) :
    legSymm1323 r₁ r₂ = tensorSwap23 R A (legSymm1223 r₁ (tensorSwap R A A r₂)) :=
  tensor_bilin_eq_of_tmul (fun s t ↦ legSymm1323 s t)
    (fun s t ↦ tensorSwap23 R A (legSymm1223 s (tensorSwap R A A t)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl) r₁ r₂

/-- Explicit reduction of `gnybeTensor1 r a` in terms of `nybeTensor r` for a skew-symmetric
$2$-tensor `r`. -/
theorem gnybeTensor1_eq_of_isSkewSymmTensor {r : A ⊗[R] A} (hskew : IsSkewSymmTensor r) (a : A) :
    gnybeTensor1 r a =
      -(TensorProduct.map (mulLeft R a) LinearMap.id (tensorSwap23 R A (nybeTensor r)) -
          TensorProduct.map LinearMap.id (TensorProduct.map (mulLeft R a) LinearMap.id)
            (tensorSwap23 R A (nybeTensor r))) -
        TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
          (nybeTensor r - tensorSwap12 R A (nybeTensor r)) := by
  have htau : tensorSwap R A A r = -r := isSkewSymmTensor_iff.mp hskew
  have hsum : r + tensorSwap R A A r = 0 := isSkewSymmTensor_iff_add_swap_eq_zero.mp hskew
  have h1213 : legMul1213 (tensorSwap R A A r) r = -tensorSwap23 R A (legMul1312 r r) := by
    rw [htau, map_neg, LinearMap.neg_apply, legMul1312_eq_tensorSwap23_legMul1213,
      tensorSwap23_tensorSwap23]
  have h1223 : legMul1223 r r = -tensorSwap23 R A (legMul1323 r r) := by
    rw [legMul1223_eq_tensorSwap23_legMul1323, htau, map_neg, map_neg]
  have h1323 : legSymm1323 r r = -tensorSwap23 R A (legSymm1223 r r) := by
    rw [legSymm1323_eq_tensorSwap23_legSymm1223, htau, map_neg, map_neg]
  have hinner12 :
      legMul1213 (tensorSwap R A A r) r + legMul1223 r r + legSymm1323 r r =
        -tensorSwap23 R A (nybeTensor r) := by
    rw [h1213, h1223, h1323, nybeTensor_def]
    simp only [map_add]
    abel
  have hinner3 :
      legMul2313 r r - legMul1323 r r -
          ((legMul1312 r r + legSymm1223 r r) -
            tensorSwap12 R A (legMul1312 r r + legSymm1223 r r)) =
        -(nybeTensor r - tensorSwap12 R A (nybeTensor r)) := by
    rw [legMul2313_eq_tensorSwap12_legMul1323, nybeTensor_def]
    simp only [map_add]
    abel
  rw [gnybeTensor1_def, hinner12, hsum, hinner3]
  simp only [map_zero, map_neg, LinearMap.zero_apply, sub_zero, add_zero]
  abel

/-- Explicit reduction of `gnybeTensor2 r a` in terms of `nybeTensor r` for a skew-symmetric
$2$-tensor `r`. -/
theorem gnybeTensor2_eq_of_isSkewSymmTensor {r : A ⊗[R] A} (hskew : IsSkewSymmTensor r) (a : A) :
    gnybeTensor2 r a =
      -(TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
          (nybeTensor r) -
        tensorSwap23 R A
          (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
            (nybeTensor r))) := by
  have htau : tensorSwap R A A r = -r := isSkewSymmTensor_iff.mp hskew
  have hinner :
      legMul1323 r (tensorSwap R A A r) - legSymm1223 r r - legMul1312 r r = -nybeTensor r := by
    rw [htau, map_neg, nybeTensor_def]
    abel
  rw [gnybeTensor2_def]
  dsimp only
  rw [hinner, map_neg, map_neg]
  abel

/-- Every skew-symmetric solution of NYBE is a solution of GNYBES over any commutative ring `R`. -/
theorem isGNYBESolution_of_isSkewSymm_isNYBESolution {r : A ⊗[R] A}
    (hskew : IsSkewSymmTensor r) (hnybe : IsNYBESolution r) :
    IsGNYBESolution r := by
  rw [isGNYBESolution_iff]
  rw [isNYBESolution_iff] at hnybe
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [gnybeTensor1_eq_of_isSkewSymmTensor hskew a, hnybe]
    simp
  · rw [gnybeTensor2_eq_of_isSkewSymmTensor hskew a, hnybe]
    simp

/-- For a skew-symmetric $2$-tensor `r`, the coboundary dual product simplifies to
`-(L_{A,⋆}^*(r̂ a') b' - R_A^*(r̂ b') a')`. -/
theorem coboundaryDualMul_eq_of_isSkewSymmTensor {r : A ⊗[R] A} (hskew : IsSkewSymmTensor r)
    (a' b' : Module.Dual R A) :
    coboundaryDualMul r a' b' =
      -(dualRep (mulSymm R) (tensorToHom r a') b' -
        dualRep (mulRight R) (tensorToHom r b') a') := by
  have ht : tensorToHomTranspose r = -tensorToHom r := by
    rw [tensorToHomTranspose_def, isSkewSymmTensor_iff.mp hskew, map_neg]
  rw [coboundaryDualMul_eq, ht, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, sub_eq_add_neg]

/-- For any solution `r` of NYBE, `-tensorToHom r` is multiplicatively compatible with
`coboundaryDualMul r`. -/
theorem neg_tensorToHom_coboundaryDualMul_of_isNYBESolution {r : A ⊗[R] A}
    (hnybe : IsNYBESolution r) (a' b' : Module.Dual R A) :
    (-tensorToHom r) (coboundaryDualMul r a' b') = (-tensorToHom r a') * (-tensorToHom r b') := by
  rw [LinearMap.neg_apply, coboundaryDualMul_eq, map_neg, neg_neg,
    ← hnybe.tensorToHom_mul_eq a' b', neg_mul_neg]

end SkewSymmReduction

end Papers.arxiv_2505_20735
