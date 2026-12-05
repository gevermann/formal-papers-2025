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
public import Papers.arxiv_2505_20735.ExtendedOOperator

/-!
# Semidirect Embeddings, Dual Decomposition, and Extended $\mathcal{O}$-Operators on $A \ltimes V^*$

Formalization of Section 3.3 (setup, Eq. (`injective`), Eq. (`aa+-bb`), Lemma 3.15, and
Theorem 3.16) of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov
Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`
(`Extended_O-operator-5-26-new.tex`, lines 2382–2634):

1. **Dual decomposition of $\mathcal{A} = A \ltimes_{l_{A, \star}^*, -r_A^*} V^*$**:
   `semidirectDualOfAlg`, `semidirectDualOfMod`, `semidirectDualMk`, and the finite-free
   linear equivalence `semidirectDualEquiv : Module.Dual R 𝒜 ≃ₗ[R] Module.Dual R A × V`.
2. **Canonical embedding Eq. (`injective`) and lifts Eq. (`aa+-bb`)**:
   `semidirectLiftOp`, `semidirectLiftOpTranspose`, `semidirectLiftSymmOp` ($\mathcal{Q}_+$),
   `semidirectLiftSkewOp` ($\mathcal{P}_-$), `semidirectLiftTensor` ($\check{\mathcal{P}}$),
   `semidirectLiftSymmTensor` ($\check{\mathcal{P}}_+$), and `semidirectLiftSkewTensor`
   ($\check{\mathcal{P}}_-$), together with commutativity of Eq. (`injective`)
   (`tensorToHom_semidirectLiftTensor`) and symmetry/skew-symmetry.
3. **Explicit coadjoint action formulas on $\mathcal{A}^*$**:
   exact action formulas for $L_{\mathcal{A}, \star}^*$ and $-R_{\mathcal{A}}^*$ on
   `semidirectDualOfAlg`, `semidirectDualOfMod`, and `semidirectDualMk`.
4. **Lemma 3.15**:
   `isBalancedBimoduleHom_semidirectLiftSymmOp_iff`, `isBimoduleHom_semidirectLiftSymmOp_iff`,
   `isBalanced_semidirectLiftSymmOp_iff`, and `isInvariantTensor_semidirectLiftSymmTensor_iff`.
5. **Defect decomposition & Theorem 3.16**:
   `bimoduleOOpDefect` ($B_\alpha(u, v)$), exact decomposition
   `bimoduleOOpDefect_semidirectLiftSkewOp`, and the extended $\mathcal{O}$-operator equivalence
   `isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra
open scoped TensorProduct

/-! ### 1. Dual decomposition of `DualBimoduleSemidirect lA rA` -/

section DualDecomposition

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] {lA rA : A →ₗ[R] Module.End R V}

private lemma inl_eq_mk (x : A) :
    (BimoduleSemidirect.inl x : DualBimoduleSemidirect lA rA) = ⟨x, 0⟩ := rfl
private lemma inr_eq_mk (f : Module.Dual R V) :
    (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA) = ⟨0, f⟩ := rfl

/-- Canonical `R`-linear embedding `A^* →ₗ[R] (A ⋉ V^*)^*` sending `a'` to `(x, f) ↦ a' x`. -/
def semidirectDualOfAlg :
    Module.Dual R A →ₗ[R] Module.Dual R (DualBimoduleSemidirect lA rA) where
  toFun a' := a'.comp BimoduleSemidirect.fst
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional unfolding of `semidirectDualOfAlg`. -/
theorem semidirectDualOfAlg_def (a' : Module.Dual R A) :
    semidirectDualOfAlg (lA := lA) (rA := rA) a' = a'.comp BimoduleSemidirect.fst := rfl
/-- Evaluation of `semidirectDualOfAlg a'` at `z : DualBimoduleSemidirect lA rA`. -/
@[simp, grind =] theorem semidirectDualOfAlg_apply (a' : Module.Dual R A)
    (z : DualBimoduleSemidirect lA rA) :
    semidirectDualOfAlg (lA := lA) (rA := rA) a' z = a' z.algPart := rfl
/-- Restricting `semidirectDualOfAlg a'` along `BimoduleSemidirect.inl` recovers `a'`. -/
@[simp] theorem semidirectDualOfAlg_comp_inl (a' : Module.Dual R A) :
    (semidirectDualOfAlg (lA := lA) (rA := rA) a').comp BimoduleSemidirect.inl = a' := by
  ext x; rfl
/-- Restricting `semidirectDualOfAlg a'` along `BimoduleSemidirect.inr` vanishes. -/
@[simp] theorem semidirectDualOfAlg_comp_inr (a' : Module.Dual R A) :
    (semidirectDualOfAlg (lA := lA) (rA := rA) a').comp BimoduleSemidirect.inr = 0 := by
  ext f; simp
/-- The embedding `semidirectDualOfAlg` is injective. -/
theorem semidirectDualOfAlg_injective :
    Function.Injective (semidirectDualOfAlg (lA := lA) (rA := rA)) := fun _ _ h ↦ by
  simpa using congrArg (·.comp BimoduleSemidirect.inl) h

/-- Canonical `R`-linear embedding `V →ₗ[R] (A ⋉ V^*)^*` sending `v` to `(x, f) ↦ f v`. -/
def semidirectDualOfMod :
    V →ₗ[R] Module.Dual R (DualBimoduleSemidirect lA rA) where
  toFun v := (Module.Dual.eval R V v).comp BimoduleSemidirect.snd
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp

/-- Definitional unfolding of `semidirectDualOfMod`. -/
theorem semidirectDualOfMod_def (v : V) :
    semidirectDualOfMod (lA := lA) (rA := rA) v =
      (Module.Dual.eval R V v).comp BimoduleSemidirect.snd := rfl
/-- Evaluation of `semidirectDualOfMod v` at `z : DualBimoduleSemidirect lA rA`. -/
@[simp, grind =] theorem semidirectDualOfMod_apply (v : V) (z : DualBimoduleSemidirect lA rA) :
    semidirectDualOfMod (lA := lA) (rA := rA) v z = z.modPart v := rfl
/-- Restricting `semidirectDualOfMod v` along `BimoduleSemidirect.inl` vanishes. -/
@[simp] theorem semidirectDualOfMod_comp_inl (v : V) :
    (semidirectDualOfMod (lA := lA) (rA := rA) v).comp BimoduleSemidirect.inl = 0 := by
  ext x; simp
/-- Restricting `semidirectDualOfMod v` along `BimoduleSemidirect.inr` gives `Dual.eval`. -/
@[simp] theorem semidirectDualOfMod_comp_inr (v : V) :
    (semidirectDualOfMod (lA := lA) (rA := rA) v).comp BimoduleSemidirect.inr =
      Module.Dual.eval R V v := by
  ext f; rfl

/-- Direct-sum constructor `(a', v) ↦ semidirectDualOfAlg a' + semidirectDualOfMod v` in
`Module.Dual R (DualBimoduleSemidirect lA rA)` over any commutative ring `R`. -/
def semidirectDualMk (a' : Module.Dual R A) (v : V) :
    Module.Dual R (DualBimoduleSemidirect lA rA) :=
  semidirectDualOfAlg a' + semidirectDualOfMod v

/-- Definitional unfolding of `semidirectDualMk`. -/
theorem semidirectDualMk_def (a' : Module.Dual R A) (v : V) :
    semidirectDualMk (lA := lA) (rA := rA) a' v =
      semidirectDualOfAlg a' + semidirectDualOfMod v := rfl
/-- Evaluation of `semidirectDualMk a' v` at an arbitrary element `z`. -/
@[simp, grind =] theorem semidirectDualMk_eval (a' : Module.Dual R A) (v : V)
    (z : DualBimoduleSemidirect lA rA) :
    semidirectDualMk (lA := lA) (rA := rA) a' v z = a' z.algPart + z.modPart v := rfl
/-- Pointwise evaluation `semidirectDualMk a' v ⟨x, f⟩ = a' x + f v`. -/
theorem semidirectDualMk_apply (a' : Module.Dual R A) (v : V) (x : A) (f : Module.Dual R V) :
    semidirectDualMk (lA := lA) (rA := rA) a' v ⟨x, f⟩ = a' x + f v := rfl
/-- Setting the `A^*`-component to `0` recovers `semidirectDualOfMod`. -/
@[simp] theorem semidirectDualMk_zero_left (v : V) :
    semidirectDualMk (lA := lA) (rA := rA) 0 v = semidirectDualOfMod v := by
  simp [semidirectDualMk_def]
/-- Setting the `V`-component to `0` recovers `semidirectDualOfAlg`. -/
@[simp] theorem semidirectDualMk_zero_right (a' : Module.Dual R A) :
    semidirectDualMk (lA := lA) (rA := rA) a' 0 = semidirectDualOfAlg a' := by
  simp [semidirectDualMk_def]
/-- Componentwise addition for `semidirectDualMk`. -/
theorem semidirectDualMk_add (a' b' : Module.Dual R A) (u v : V) :
    semidirectDualMk (lA := lA) (rA := rA) a' u + semidirectDualMk b' v =
      semidirectDualMk (a' + b') (u + v) := by
  ext z; simp; abel
/-- Componentwise subtraction for `semidirectDualMk`. -/
theorem semidirectDualMk_sub (a' b' : Module.Dual R A) (u v : V) :
    semidirectDualMk (lA := lA) (rA := rA) a' u - semidirectDualMk b' v =
      semidirectDualMk (a' - b') (u - v) := by
  ext z; simp; abel
/-- Componentwise negation for `semidirectDualMk`. -/
theorem semidirectDualMk_neg (a' : Module.Dual R A) (u : V) :
    -semidirectDualMk (lA := lA) (rA := rA) a' u = semidirectDualMk (-a') (-u) := by
  ext z; simp; abel
/-- Componentwise scalar multiplication for `semidirectDualMk`. -/
theorem semidirectDualMk_smul (c : R) (a' : Module.Dual R A) (u : V) :
    c • semidirectDualMk (lA := lA) (rA := rA) a' u = semidirectDualMk (c • a') (c • u) := by
  ext z; simp [mul_add]
/-- Restricting `semidirectDualMk a' v` along `BimoduleSemidirect.inl` recovers `a'`. -/
@[simp] theorem semidirectDualMk_comp_inl (a' : Module.Dual R A) (v : V) :
    (semidirectDualMk (lA := lA) (rA := rA) a' v).comp BimoduleSemidirect.inl = a' := by
  ext x; simp
/-- Restricting `semidirectDualMk a' v` along `BimoduleSemidirect.inr` gives `Dual.eval`. -/
@[simp] theorem semidirectDualMk_comp_inr (a' : Module.Dual R A) (v : V) :
    (semidirectDualMk (lA := lA) (rA := rA) a' v).comp BimoduleSemidirect.inr =
      Module.Dual.eval R V v := by
  ext f; simp

section DualEquiv

variable [Module.Finite R V] [Module.Free R V]

/-- Canonical `R`-linear decomposition
`Module.Dual R (DualBimoduleSemidirect lA rA) ≃ₗ[R] Module.Dual R A × V` for finite free `V`. -/
noncomputable def semidirectDualEquiv :
    Module.Dual R (DualBimoduleSemidirect lA rA) ≃ₗ[R] Module.Dual R A × V where
  toFun p :=
    (p.comp BimoduleSemidirect.inl,
      (Module.evalEquiv R V).symm (p.comp BimoduleSemidirect.inr))
  invFun q := semidirectDualMk q.1 q.2
  map_add' p q := by
    refine Prod.ext (by ext x; rfl) ?_
    dsimp only [Prod.snd_add]; rw [← map_add]; congr 1
  map_smul' c p := by
    refine Prod.ext (by ext x; rfl) ?_
    dsimp only [RingHom.id_apply, Prod.smul_snd]; rw [← map_smul]; congr 1
  left_inv p := by
    ext z
    have hfst := congrArg (fun f ↦ f z.modPart)
      ((Module.evalEquiv R V).apply_symm_apply (p.comp BimoduleSemidirect.inr))
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply] at hfst
    calc
      semidirectDualMk (p.comp BimoduleSemidirect.inl)
          ((Module.evalEquiv R V).symm (p.comp BimoduleSemidirect.inr)) z
        = p (BimoduleSemidirect.inl z.algPart) + p (BimoduleSemidirect.inr z.modPart) := by
          simp [hfst]
      _ = p (BimoduleSemidirect.inl z.algPart + BimoduleSemidirect.inr z.modPart) :=
          (map_add p _ _).symm
      _ = p z := by rw [BimoduleSemidirect.inl_fst_add_inr_snd]
  right_inv q := by
    refine Prod.ext (semidirectDualMk_comp_inl q.1 q.2) ?_
    dsimp only; rw [semidirectDualMk_comp_inr]
    exact (Module.evalEquiv R V).symm_apply_apply q.2

/-- First component of `semidirectDualEquiv p` is restriction along `BimoduleSemidirect.inl`. -/
@[simp, grind =] theorem semidirectDualEquiv_apply_fst
    (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    (semidirectDualEquiv p).1 = p.comp BimoduleSemidirect.inl := rfl
/-- Second component of `semidirectDualEquiv p` is `(Module.evalEquiv R V).symm (p ∘ inr)`. -/
@[simp, grind =] theorem semidirectDualEquiv_apply_snd
    (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    (semidirectDualEquiv p).2 = (Module.evalEquiv R V).symm (p.comp BimoduleSemidirect.inr) := rfl
/-- Inverse of `semidirectDualEquiv` evaluates to `semidirectDualMk`. -/
@[simp, grind =] theorem semidirectDualEquiv_symm_apply (q : Module.Dual R A × V) :
    (semidirectDualEquiv (lA := lA) (rA := rA)).symm q = semidirectDualMk q.1 q.2 := rfl
/-- Applying `semidirectDualEquiv` to `semidirectDualMk a' v` recovers `(a', v)`. -/
@[simp, grind =] theorem semidirectDualEquiv_semidirectDualMk (a' : Module.Dual R A) (v : V) :
    semidirectDualEquiv (semidirectDualMk (lA := lA) (rA := rA) a' v) = (a', v) :=
  (semidirectDualEquiv (lA := lA) (rA := rA)).apply_symm_apply (a', v)
/-- Applying `semidirectDualEquiv` to `semidirectDualOfAlg a'` yields `(a', 0)`. -/
@[simp] theorem semidirectDualEquiv_semidirectDualOfAlg (a' : Module.Dual R A) :
    semidirectDualEquiv (semidirectDualOfAlg (lA := lA) (rA := rA) a') = (a', 0) := by
  rw [← semidirectDualMk_zero_right, semidirectDualEquiv_semidirectDualMk]
/-- Applying `semidirectDualEquiv` to `semidirectDualOfMod v` yields `(0, v)`. -/
@[simp] theorem semidirectDualEquiv_semidirectDualOfMod (v : V) :
    semidirectDualEquiv (semidirectDualOfMod (lA := lA) (rA := rA) v) = (0, v) := by
  rw [← semidirectDualMk_zero_left, semidirectDualEquiv_semidirectDualMk]
/-- Every functional `p : Module.Dual R (DualBimoduleSemidirect lA rA)` decomposes via
`semidirectDualMk`. -/
theorem semidirectDual_eq_mk (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    semidirectDualMk (semidirectDualEquiv p).1 (semidirectDualEquiv p).2 = p :=
  semidirectDualEquiv.symm_apply_apply p
/-- For finite free `V`, the embedding `semidirectDualOfMod` is injective. -/
theorem semidirectDualOfMod_injective :
    Function.Injective (semidirectDualOfMod (lA := lA) (rA := rA)) := fun _ _ h ↦ by
  simpa using congrArg (fun p ↦ (semidirectDualEquiv p).2) h

end DualEquiv

end DualDecomposition

/-! ### 2. Canonical embedding Eq. (`injective`) and lifts Eq. (`aa+-bb`) -/

section SemidirectLifts

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Transposed operator lift `γ ↦ 𝒫^*` sending `(a', u) ↦ (0, γ^*(a'))`, defined as an
`R`-linear map without finite-dimensionality assumptions. -/
def semidirectLiftOpTranspose (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R]
      (Module.Dual R (DualBimoduleSemidirect lA rA) →ₗ[R] DualBimoduleSemidirect lA rA) where
  toFun γ :=
    { toFun := fun p ↦ BimoduleSemidirect.inr (γ.dualMap (p.comp BimoduleSemidirect.inl))
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← map_smul]; congr 1 }
  map_add' _ _ := by ext p v <;> simp
  map_smul' _ _ := by ext p v <;> simp

/-- Definitional unfolding of `semidirectLiftOpTranspose`. -/
theorem semidirectLiftOpTranspose_def (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    semidirectLiftOpTranspose lA rA γ p =
      BimoduleSemidirect.inr (γ.dualMap (p.comp BimoduleSemidirect.inl)) := rfl
/-- Evaluation of `semidirectLiftOpTranspose` on `semidirectDualMk a' u`. -/
@[simp, grind =] theorem semidirectLiftOpTranspose_semidirectDualMk
    (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) (a' : Module.Dual R A) (u : V) :
    semidirectLiftOpTranspose lA rA γ (semidirectDualMk a' u) =
      BimoduleSemidirect.inr (γ.dualMap a') := by
  simp [semidirectLiftOpTranspose_def]
/-- Evaluation of `semidirectLiftOpTranspose` on `semidirectDualOfAlg a'`. -/
@[simp] theorem semidirectLiftOpTranspose_semidirectDualOfAlg (lA rA : A →ₗ[R] Module.End R V)
    (γ : V →ₗ[R] A) (a' : Module.Dual R A) :
    semidirectLiftOpTranspose lA rA γ (semidirectDualOfAlg a') =
      BimoduleSemidirect.inr (γ.dualMap a') := by
  simp [semidirectLiftOpTranspose_def]
/-- Evaluation of `semidirectLiftOpTranspose` on `semidirectDualOfMod u`. -/
@[simp] theorem semidirectLiftOpTranspose_semidirectDualOfMod (lA rA : A →ₗ[R] Module.End R V)
    (γ : V →ₗ[R] A) (u : V) :
    semidirectLiftOpTranspose lA rA γ (semidirectDualOfMod u) = 0 := by
  simp [semidirectLiftOpTranspose_def]

private lemma tensorToHom_map_inr_inl_semidirectDualMk {lA rA : A →ₗ[R] Module.End R V}
    (t : Module.Dual R V ⊗[R] A) (a' : Module.Dual R A) (v : V) :
    tensorToHom
      (TensorProduct.map
        (BimoduleSemidirect.inr : Module.Dual R V →ₗ[R] DualBimoduleSemidirect lA rA)
        (BimoduleSemidirect.inl : A →ₗ[R] DualBimoduleSemidirect lA rA) t)
      (semidirectDualMk a' v) =
      BimoduleSemidirect.inl (tensorToHom t (Module.Dual.eval R V v)) := by
  induction t using TensorProduct.inductionOn with
  | tmul f a => simp
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma tensorToHomTranspose_map_inr_inl {lA rA : A →ₗ[R] Module.End R V}
    (t : Module.Dual R V ⊗[R] A) (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    tensorToHomTranspose
      (TensorProduct.map
        (BimoduleSemidirect.inr : Module.Dual R V →ₗ[R] DualBimoduleSemidirect lA rA)
        (BimoduleSemidirect.inl : A →ₗ[R] DualBimoduleSemidirect lA rA) t) p =
      BimoduleSemidirect.inr ((p.comp BimoduleSemidirect.inl).comp (dualTensorHom R V A t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul f a => ext w <;> simp [mul_comm]
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, tensorToHomTranspose_add, LinearMap.add_apply, h₁, h₂, ← map_add]
    ext w <;> simp

section OperatorLifts

variable [Module.Finite R V] [Module.Free R V]

/-- Operator lift `γ ↦ 𝒫 = γ^𝒜 = ι_A ∘ γ ∘ p_V` from Eq. (`injective`). -/
noncomputable def semidirectLiftOp (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R]
      (Module.Dual R (DualBimoduleSemidirect lA rA) →ₗ[R] DualBimoduleSemidirect lA rA) where
  toFun γ :=
    (BimoduleSemidirect.inl.comp γ).comp
      ((LinearMap.snd R (Module.Dual R A) V).comp semidirectDualEquiv.toLinearMap)
  map_add' _ _ := by ext p <;> simp
  map_smul' _ _ := by ext p <;> simp

/-- Definitional unfolding of `semidirectLiftOp`. -/
theorem semidirectLiftOp_def (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) :
    semidirectLiftOp lA rA γ =
      (BimoduleSemidirect.inl.comp γ).comp
        ((LinearMap.snd R (Module.Dual R A) V).comp semidirectDualEquiv.toLinearMap) := rfl
/-- Evaluation of `semidirectLiftOp` at an arbitrary functional `p`. -/
@[simp, grind =] theorem semidirectLiftOp_apply (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (p : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    semidirectLiftOp lA rA γ p = BimoduleSemidirect.inl (γ (semidirectDualEquiv p).2) := rfl
/-- Evaluation of `semidirectLiftOp` on `semidirectDualMk a' u`. -/
theorem semidirectLiftOp_semidirectDualMk (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (a' : Module.Dual R A) (u : V) :
    semidirectLiftOp lA rA γ (semidirectDualMk a' u) = BimoduleSemidirect.inl (γ u) := by simp
/-- Evaluation of `semidirectLiftOp` on `semidirectDualOfAlg a'`. -/
theorem semidirectLiftOp_semidirectDualOfAlg (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (a' : Module.Dual R A) :
    semidirectLiftOp lA rA γ (semidirectDualOfAlg a') = 0 := by simp
/-- Evaluation of `semidirectLiftOp` on `semidirectDualOfMod u`. -/
theorem semidirectLiftOp_semidirectDualOfMod (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (u : V) :
    semidirectLiftOp lA rA γ (semidirectDualOfMod u) = BimoduleSemidirect.inl (γ u) := by simp
/-- Transpose duality pairing between `semidirectLiftOpTranspose` and `semidirectLiftOp`. -/
theorem semidirectLiftOp_dual_pairing (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A)
    (p q : Module.Dual R (DualBimoduleSemidirect lA rA)) :
    q (semidirectLiftOpTranspose lA rA γ p) = p (semidirectLiftOp lA rA γ q) := by
  obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p
  obtain ⟨⟨b', v⟩, rfl⟩ := semidirectDualEquiv.symm.surjective q
  simp

/-- Symmetrized lifted operator `β ↦ 𝒬_+ = 𝒬 + 𝒬^*` sending `(a', u) ↦ (β u, β^*(a'))`. -/
noncomputable def semidirectLiftSymmOp (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R]
      (Module.Dual R (DualBimoduleSemidirect lA rA) →ₗ[R] DualBimoduleSemidirect lA rA) :=
  semidirectLiftOp lA rA + semidirectLiftOpTranspose lA rA

/-- Definitional unfolding of `semidirectLiftSymmOp`. -/
theorem semidirectLiftSymmOp_def (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    semidirectLiftSymmOp lA rA β =
      semidirectLiftOp lA rA β + semidirectLiftOpTranspose lA rA β := rfl
/-- Evaluation of `semidirectLiftSymmOp` on `semidirectDualMk a' u`. -/
@[simp, grind =] theorem semidirectLiftSymmOp_semidirectDualMk (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) (a' : Module.Dual R A) (u : V) :
    semidirectLiftSymmOp lA rA β (semidirectDualMk a' u) = ⟨β u, β.dualMap a'⟩ := by
  ext <;> simp [semidirectLiftSymmOp_def]
/-- Evaluation of `semidirectLiftSymmOp` on `semidirectDualOfAlg a'`. -/
@[simp] theorem semidirectLiftSymmOp_semidirectDualOfAlg (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) (a' : Module.Dual R A) :
    semidirectLiftSymmOp lA rA β (semidirectDualOfAlg a') =
      BimoduleSemidirect.inr (β.dualMap a') := by
  simp [semidirectLiftSymmOp_def]
/-- Evaluation of `semidirectLiftSymmOp` on `semidirectDualOfMod u`. -/
@[simp] theorem semidirectLiftSymmOp_semidirectDualOfMod (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) (u : V) :
    semidirectLiftSymmOp lA rA β (semidirectDualOfMod u) = BimoduleSemidirect.inl (β u) := by
  simp [semidirectLiftSymmOp_def]

/-- Skew-symmetrized lifted operator `α ↦ 𝒫_- = 𝒫 - 𝒫^*` sending `(a', u) ↦ (α u, -α^*(a'))`. -/
noncomputable def semidirectLiftSkewOp (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R]
      (Module.Dual R (DualBimoduleSemidirect lA rA) →ₗ[R] DualBimoduleSemidirect lA rA) :=
  semidirectLiftOp lA rA - semidirectLiftOpTranspose lA rA

/-- Definitional unfolding of `semidirectLiftSkewOp`. -/
theorem semidirectLiftSkewOp_def (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :
    semidirectLiftSkewOp lA rA α =
      semidirectLiftOp lA rA α - semidirectLiftOpTranspose lA rA α := rfl
/-- Evaluation of `semidirectLiftSkewOp` on `semidirectDualMk a' u`. -/
@[simp, grind =] theorem semidirectLiftSkewOp_semidirectDualMk (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' : Module.Dual R A) (u : V) :
    semidirectLiftSkewOp lA rA α (semidirectDualMk a' u) = ⟨α u, -α.dualMap a'⟩ := by
  ext <;> simp [semidirectLiftSkewOp_def]
/-- Evaluation of `semidirectLiftSkewOp` on `semidirectDualOfAlg a'`. -/
@[simp] theorem semidirectLiftSkewOp_semidirectDualOfAlg (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' : Module.Dual R A) :
    semidirectLiftSkewOp lA rA α (semidirectDualOfAlg a') =
      -BimoduleSemidirect.inr (α.dualMap a') := by
  simp [semidirectLiftSkewOp_def]
/-- Evaluation of `semidirectLiftSkewOp` on `semidirectDualOfMod u`. -/
@[simp] theorem semidirectLiftSkewOp_semidirectDualOfMod (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (u : V) :
    semidirectLiftSkewOp lA rA α (semidirectDualOfMod u) = BimoduleSemidirect.inl (α u) := by
  simp [semidirectLiftSkewOp_def]

end OperatorLifts

section TensorLifts

variable [Module.Finite R V] [Module.Projective R V]

/-- Canonical $2$-tensor embedding `γ ↦ 𝒫̌ = γ̌ ∈ 𝒜 ⊗ 𝒜` from Eq. (`injective`), sending
`homToDualTensor R V A γ : V^* ⊗ A` via `BimoduleSemidirect.inr ⊗ BimoduleSemidirect.inl`. -/
noncomputable def semidirectLiftTensor (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R] (DualBimoduleSemidirect lA rA ⊗[R] DualBimoduleSemidirect lA rA) :=
  (TensorProduct.map BimoduleSemidirect.inr BimoduleSemidirect.inl).comp
    (homToDualTensor R V A).toLinearMap

/-- Definitional unfolding of `semidirectLiftTensor`. -/
theorem semidirectLiftTensor_def (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) :
    semidirectLiftTensor lA rA γ =
      TensorProduct.map BimoduleSemidirect.inr BimoduleSemidirect.inl
        (homToDualTensor R V A γ) := rfl
/-- Evaluating `tensorToHom (semidirectLiftTensor lA rA γ)` at `semidirectDualMk a' v` yields
`BimoduleSemidirect.inl (γ v)`. -/
@[simp] theorem tensorToHom_semidirectLiftTensor_semidirectDualMk (lA rA : A →ₗ[R] Module.End R V)
    (γ : V →ₗ[R] A) (a' : Module.Dual R A) (v : V) :
    tensorToHom (semidirectLiftTensor lA rA γ) (semidirectDualMk a' v) =
      BimoduleSemidirect.inl (γ v) := by
  rw [semidirectLiftTensor_def, tensorToHom_map_inr_inl_semidirectDualMk,
    tensorToHom_homToDualTensor_eval]
/-- The transposed contraction `tensorToHomTranspose (semidirectLiftTensor lA rA γ)` coincides with
`semidirectLiftOpTranspose lA rA γ`. -/
@[simp] theorem tensorToHomTranspose_semidirectLiftTensor (lA rA : A →ₗ[R] Module.End R V)
    (γ : V →ₗ[R] A) :
    tensorToHomTranspose (semidirectLiftTensor lA rA γ) = semidirectLiftOpTranspose lA rA γ := by
  ext p <;>
    (rw [semidirectLiftTensor_def, tensorToHomTranspose_map_inr_inl, homToDualTensor_def,
      dualTensorHom_dualTensorHomEquiv_symm]; rfl)
/-- Evaluating `tensorToHomTranspose (semidirectLiftTensor lA rA γ)` at `semidirectDualMk a' v`
yields `BimoduleSemidirect.inr (γ.dualMap a')`. -/
theorem tensorToHomTranspose_semidirectLiftTensor_semidirectDualMk (lA rA : A →ₗ[R] Module.End R V)
    (γ : V →ₗ[R] A) (a' : Module.Dual R A) (v : V) :
    tensorToHomTranspose (semidirectLiftTensor lA rA γ) (semidirectDualMk a' v) =
      BimoduleSemidirect.inr (γ.dualMap a') := by
  rw [tensorToHomTranspose_semidirectLiftTensor, semidirectLiftOpTranspose_semidirectDualMk]
/-- Injectivity of the canonical tensor embedding `γ ↦ semidirectLiftTensor lA rA γ`
(Eq. (`injective`)). -/
theorem semidirectLiftTensor_injective (lA rA : A →ₗ[R] Module.End R V) :
    Function.Injective (semidirectLiftTensor lA rA) := fun γ₁ γ₂ h ↦ by
  ext v
  have hv := congrArg (fun t ↦ (tensorToHom t (semidirectDualMk (lA := lA) (rA := rA) 0 v)).algPart)
    h
  rw [tensorToHom_semidirectLiftTensor_semidirectDualMk,
    tensorToHom_semidirectLiftTensor_semidirectDualMk] at hv
  exact hv

/-- Symmetrized $2$-tensor lift `γ ↦ 𝒫̌_+ = 𝒫̌ + τ(𝒫̌) ∈ 𝒜 ⊗ 𝒜` from Eq. (`aa+-bb`). -/
noncomputable def semidirectLiftSymmTensor (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R] (DualBimoduleSemidirect lA rA ⊗[R] DualBimoduleSemidirect lA rA) :=
  (LinearMap.id + tensorSwap R _ _).comp (semidirectLiftTensor lA rA)

/-- Definitional unfolding of `semidirectLiftSymmTensor`. -/
theorem semidirectLiftSymmTensor_def (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) :
    semidirectLiftSymmTensor lA rA γ =
      semidirectLiftTensor lA rA γ + tensorSwap R _ _ (semidirectLiftTensor lA rA γ) := rfl
/-- Every `semidirectLiftSymmTensor lA rA β` is a symmetric $2$-tensor. -/
theorem isSymmTensor_semidirectLiftSymmTensor (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    IsSymmTensor (semidirectLiftSymmTensor lA rA β) :=
  isSymmTensor_add_swap _

/-- Skew-symmetrized $2$-tensor lift `γ ↦ 𝒫̌_- = 𝒫̌ - τ(𝒫̌) ∈ 𝒜 ⊗ 𝒜` from Eq. (`aa+-bb`). -/
noncomputable def semidirectLiftSkewTensor (lA rA : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R] (DualBimoduleSemidirect lA rA ⊗[R] DualBimoduleSemidirect lA rA) :=
  (LinearMap.id - tensorSwap R _ _).comp (semidirectLiftTensor lA rA)

/-- Definitional unfolding of `semidirectLiftSkewTensor`. -/
theorem semidirectLiftSkewTensor_def (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) :
    semidirectLiftSkewTensor lA rA γ =
      semidirectLiftTensor lA rA γ - tensorSwap R _ _ (semidirectLiftTensor lA rA γ) := rfl
/-- Every `semidirectLiftSkewTensor lA rA α` is a skew-symmetric $2$-tensor. -/
theorem isSkewSymmTensor_semidirectLiftSkewTensor (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :
    IsSkewSymmTensor (semidirectLiftSkewTensor lA rA α) :=
  isSkewSymmTensor_sub_swap _

end TensorLifts

section DiagramCommutativity

variable [Module.Finite R V] [Module.Free R V]

/-- **Commutativity of diagram Eq. (`injective`)**: contracting `semidirectLiftTensor lA rA γ`
recovers the lifted operator `semidirectLiftOp lA rA γ`. -/
@[simp] theorem tensorToHom_semidirectLiftTensor (lA rA : A →ₗ[R] Module.End R V) (γ : V →ₗ[R] A) :
    tensorToHom (semidirectLiftTensor lA rA γ) = semidirectLiftOp lA rA γ := by
  ext p <;> (obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p; simp)
/-- Inverse-arrow form of diagram Eq. (`injective`) when `DualBimoduleSemidirect lA rA` is
finite free: `(tensorEquivDualHom R 𝒜 𝒜).symm (semidirectLiftOp lA rA γ)` equals
`semidirectLiftTensor lA rA γ`. -/
theorem tensorEquivDualHom_symm_semidirectLiftOp (lA rA : A →ₗ[R] Module.End R V)
    [Module.Finite R (DualBimoduleSemidirect lA rA)] [Module.Free R (DualBimoduleSemidirect lA rA)]
    (γ : V →ₗ[R] A) :
    (tensorEquivDualHom R (DualBimoduleSemidirect lA rA) (DualBimoduleSemidirect lA rA)).symm
      (semidirectLiftOp lA rA γ) = semidirectLiftTensor lA rA γ := by
  apply (tensorEquivDualHom R (DualBimoduleSemidirect lA rA)
    (DualBimoduleSemidirect lA rA)).injective
  simp
/-- Contracting `semidirectLiftSymmTensor lA rA β` yields `semidirectLiftSymmOp lA rA β`. -/
@[simp] theorem tensorToHom_semidirectLiftSymmTensor (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) :
    tensorToHom (semidirectLiftSymmTensor lA rA β) = semidirectLiftSymmOp lA rA β := by
  rw [semidirectLiftSymmTensor_def, map_add, tensorToHom_semidirectLiftTensor,
    ← tensorToHomTranspose_def, tensorToHomTranspose_semidirectLiftTensor,
    semidirectLiftSymmOp_def]
/-- Contracting `semidirectLiftSkewTensor lA rA α` yields `semidirectLiftSkewOp lA rA α`. -/
@[simp] theorem tensorToHom_semidirectLiftSkewTensor (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) :
    tensorToHom (semidirectLiftSkewTensor lA rA α) = semidirectLiftSkewOp lA rA α := by
  rw [semidirectLiftSkewTensor_def, map_sub, tensorToHom_semidirectLiftTensor,
    ← tensorToHomTranspose_def, tensorToHomTranspose_semidirectLiftTensor,
    semidirectLiftSkewOp_def]
/-- Transposed contraction of `semidirectLiftSymmTensor lA rA β` equals
`semidirectLiftSymmOp lA rA β`. -/
@[simp] theorem tensorToHomTranspose_semidirectLiftSymmTensor (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) :
    tensorToHomTranspose (semidirectLiftSymmTensor lA rA β) = semidirectLiftSymmOp lA rA β := by
  rw [tensorToHomTranspose_def, isSymmTensor_iff.mp (isSymmTensor_semidirectLiftSymmTensor lA rA β),
    tensorToHom_semidirectLiftSymmTensor]
/-- Transposed contraction of `semidirectLiftSkewTensor lA rA α` equals
`-semidirectLiftSkewOp lA rA α`. -/
@[simp] theorem tensorToHomTranspose_semidirectLiftSkewTensor (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) :
    tensorToHomTranspose (semidirectLiftSkewTensor lA rA α) = -semidirectLiftSkewOp lA rA α := by
  rw [tensorToHomTranspose_def, isSkewSymmTensor_semidirectLiftSkewTensor lA rA α, map_neg,
    tensorToHom_semidirectLiftSkewTensor]

end DiagramCommutativity

end SemidirectLifts

/-! ### 3. Explicit coadjoint action formulas on `𝒜^*` -/

section CoadjointFormulas

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]
  {lA rA : A →ₗ[R] Module.End R V}

/-- The `A`-part of the symmetrized product in `DualBimoduleSemidirect lA rA`. -/
theorem mulSymm_dualBimoduleSemidirect_algPart (x y : A) (f g : Module.Dual R V) :
    (mulSymm R (⟨x, f⟩ : DualBimoduleSemidirect lA rA) ⟨y, g⟩).algPart = mulSymm R x y := rfl
/-- The `V^*`-part of the symmetrized product in `DualBimoduleSemidirect lA rA`, simplifying
`(l_{A,⋆}^* - r_A^*)` to `l_A^*`. -/
theorem mulSymm_dualBimoduleSemidirect_modPart (x y : A) (f g : Module.Dual R V) (w : V) :
    (mulSymm R (⟨x, f⟩ : DualBimoduleSemidirect lA rA) ⟨y, g⟩).modPart w =
      -g (lA x w) - f (lA y w) := by
  simp only [mulSymm_apply, BimoduleSemidirect.add_modPart, BimoduleSemidirect.mul_modPart,
    LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply, map_add, neg_neg]
  abel

/-- Master formula for `L_{𝒜,⋆}^*` on `semidirectDualMk a' v`. -/
theorem dualRep_mulSymm_semidirectDualMk (x : A) (f : Module.Dual R V)
    (a' : Module.Dual R A) (v : V) :
    dualRep (mulSymm R) (⟨x, f⟩ : DualBimoduleSemidirect lA rA) (semidirectDualMk a' v) =
      semidirectDualMk (dualRep (mulSymm R) x a' + f.comp (lA.flip v)) (lA x v) := by
  ext ⟨y, g⟩
  simp only [dualRep_apply, semidirectDualMk_eval, mulSymm_dualBimoduleSemidirect_algPart,
    mulSymm_dualBimoduleSemidirect_modPart, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply]
  abel

/-- Master formula for `-R_𝒜^*` on `semidirectDualMk a' v`. -/
theorem neg_dualRep_mulRight_semidirectDualMk (x : A) (f : Module.Dual R V)
    (a' : Module.Dual R A) (v : V) :
    (-dualRep (mulRight R)) (⟨x, f⟩ : DualBimoduleSemidirect lA rA) (semidirectDualMk a' v) =
      semidirectDualMk ((-dualRep (mulRight R)) x a' - f.comp ((lA + rA).flip v)) (rA x v) := by
  ext ⟨y, g⟩
  simp only [LinearMap.neg_apply, dualRep_apply, neg_neg, semidirectDualMk_eval,
    LinearMap.flip_apply, LinearMap.mul_apply', BimoduleSemidirect.mul_algPart,
    BimoduleSemidirect.mul_modPart, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add]
  abel

/-- Left coadjoint action of `x ∈ A` on `v ∈ V ⊆ 𝒜^*` recovers `lA x v`. -/
@[simp] theorem dualRep_mulSymm_inl_semidirectDualOfMod (x : A) (v : V) :
    dualRep (mulSymm R) (BimoduleSemidirect.inl x : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) = semidirectDualOfMod (lA x v) := by
  simpa [inl_eq_mk] using dualRep_mulSymm_semidirectDualMk (lA := lA) (rA := rA) x 0 0 v
/-- Right coadjoint action of `x ∈ A` on `v ∈ V ⊆ 𝒜^*` recovers `rA x v`. -/
theorem neg_dualRep_mulRight_inl_semidirectDualOfMod (x : A) (v : V) :
    (-dualRep (mulRight R)) (BimoduleSemidirect.inl x : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) = semidirectDualOfMod (rA x v) := by
  simpa [inl_eq_mk] using neg_dualRep_mulRight_semidirectDualMk (lA := lA) (rA := rA) x 0 0 v
/-- Left coadjoint action of `x ∈ A` on `a' ∈ A^* ⊆ 𝒜^*` recovers `L_{A,⋆}^*(x) a'`. -/
@[simp] theorem dualRep_mulSymm_inl_semidirectDualOfAlg (x : A) (a' : Module.Dual R A) :
    dualRep (mulSymm R) (BimoduleSemidirect.inl x : DualBimoduleSemidirect lA rA)
      (semidirectDualOfAlg a') = semidirectDualOfAlg (dualRep (mulSymm R) x a') := by
  simpa [inl_eq_mk] using dualRep_mulSymm_semidirectDualMk (lA := lA) (rA := rA) x 0 a' 0
/-- Right coadjoint action of `x ∈ A` on `a' ∈ A^* ⊆ 𝒜^*` recovers `-R_A^*(x) a'`. -/
theorem neg_dualRep_mulRight_inl_semidirectDualOfAlg (x : A) (a' : Module.Dual R A) :
    (-dualRep (mulRight R)) (BimoduleSemidirect.inl x : DualBimoduleSemidirect lA rA)
      (semidirectDualOfAlg a') = semidirectDualOfAlg ((-dualRep (mulRight R)) x a') := by
  simpa [inl_eq_mk] using neg_dualRep_mulRight_semidirectDualMk (lA := lA) (rA := rA) x 0 a' 0
/-- Left coadjoint action of `f ∈ V^*` on `a' ∈ A^* ⊆ 𝒜^*` vanishes. -/
@[simp] theorem dualRep_mulSymm_inr_semidirectDualOfAlg (f : Module.Dual R V)
    (a' : Module.Dual R A) :
    dualRep (mulSymm R) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfAlg a') = 0 := by
  simpa [inr_eq_mk] using dualRep_mulSymm_semidirectDualMk (lA := lA) (rA := rA) 0 f a' 0
/-- Right coadjoint action of `f ∈ V^*` on `a' ∈ A^* ⊆ 𝒜^*` vanishes. -/
theorem neg_dualRep_mulRight_inr_semidirectDualOfAlg (f : Module.Dual R V)
    (a' : Module.Dual R A) :
    (-dualRep (mulRight R)) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfAlg a') = 0 := by
  simpa [inr_eq_mk] using neg_dualRep_mulRight_semidirectDualMk (lA := lA) (rA := rA) 0 f a' 0
/-- Left coadjoint action of `f ∈ V^*` on `v ∈ V ⊆ 𝒜^*` lands in `A^* ⊆ 𝒜^*`. -/
theorem dualRep_mulSymm_inr_semidirectDualOfMod (f : Module.Dual R V) (v : V) :
    dualRep (mulSymm R) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) = semidirectDualOfAlg (f.comp (lA.flip v)) := by
  simpa [inr_eq_mk] using dualRep_mulSymm_semidirectDualMk (lA := lA) (rA := rA) 0 f 0 v
/-- Pointwise evaluation of `L_{𝒜,⋆}^*(inr f)(v)` at `⟨y, g⟩`. -/
theorem dualRep_mulSymm_inr_semidirectDualOfMod_apply (f : Module.Dual R V) (v : V)
    (y : A) (g : Module.Dual R V) :
    dualRep (mulSymm R) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) ⟨y, g⟩ = f (lA y v) := by
  rw [dualRep_mulSymm_inr_semidirectDualOfMod]; rfl
/-- Right coadjoint action of `f ∈ V^*` on `v ∈ V ⊆ 𝒜^*` lands in `A^* ⊆ 𝒜^*`. -/
theorem neg_dualRep_mulRight_inr_semidirectDualOfMod (f : Module.Dual R V) (v : V) :
    (-dualRep (mulRight R)) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) = semidirectDualOfAlg (-f.comp ((lA + rA).flip v)) := by
  simpa [inr_eq_mk, sub_eq_add_neg] using
    neg_dualRep_mulRight_semidirectDualMk (lA := lA) (rA := rA) 0 f 0 v
/-- Pointwise evaluation of `-R_𝒜^*(inr f)(v)` at `⟨y, g⟩`. -/
theorem neg_dualRep_mulRight_inr_semidirectDualOfMod_apply (f : Module.Dual R V) (v : V)
    (y : A) (g : Module.Dual R V) :
    (-dualRep (mulRight R)) (BimoduleSemidirect.inr f : DualBimoduleSemidirect lA rA)
      (semidirectDualOfMod v) ⟨y, g⟩ = -f (lA y v + rA y v) := by
  rw [neg_dualRep_mulRight_inr_semidirectDualOfMod]; rfl

end CoadjointFormulas

/-! ### 4. Lemma 3.15: Balanced Bimodule Homomorphism Equivalence -/

section Lemma315

section CommRingCase

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]
  [Module.Finite R V] [Module.Free R V]

/-- Forward balance implication in Lemma 3.15: if `β` is a balanced `A`-bimodule homomorphism,
then `semidirectLiftSymmOp lA rA β` is balanced on `𝒜^*`. -/
theorem IsBalancedBimoduleHom.semidirectLiftSymmOp_isBalanced {lA rA : A →ₗ[R] Module.End R V}
    {β : V →ₗ[R] A} (hβ : IsBalancedBimoduleHom lA rA β) :
    IsBalanced (dualRep (mulSymm R)) (-dualRep (mulRight R)) (semidirectLiftSymmOp lA rA β) := by
  intro p q
  obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p
  obtain ⟨⟨b', v⟩, rfl⟩ := semidirectDualEquiv.symm.surjective q
  rw [semidirectDualEquiv_symm_apply, semidirectDualEquiv_symm_apply,
    semidirectLiftSymmOp_semidirectDualMk, semidirectLiftSymmOp_semidirectDualMk,
    dualRep_mulSymm_semidirectDualMk, neg_dualRep_mulRight_semidirectDualMk]
  ext ⟨x, g⟩
  simp only [semidirectDualMk_eval, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, dualRep_apply, mulSymm_apply, LinearMap.comp_apply,
    LinearMap.dualMap_apply, LinearMap.flip_apply, LinearMap.mul_apply', neg_neg]
  have h1 : β (lA x v) = x * β v := hβ.2.map_lA x v
  have h2 : β (lA x u) = x * β u := hβ.2.map_lA x u
  have h3 : β (rA x u) = β u * x := hβ.2.map_rA x u
  have h4 : lA (β u) v = rA (β v) u := hβ.1 u v
  rw [map_add β, h1, h2, h3, h4, map_add, map_add]
  abel

/-- Forward equivariance implication in Lemma 3.15: if `β` is a balanced `A`-bimodule
homomorphism, then `semidirectLiftSymmOp lA rA β` is an `𝒜`-bimodule homomorphism. -/
theorem IsBalancedBimoduleHom.semidirectLiftSymmOp_isBimoduleHom {lA rA : A →ₗ[R] Module.End R V}
    {β : V →ₗ[R] A} (hβ : IsBalancedBimoduleHom lA rA β) :
    IsBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R)) (mulLeft R) (mulRight R)
      (semidirectLiftSymmOp lA rA β) := by
  refine ⟨fun ⟨x, f⟩ p ↦ ?_, fun ⟨x, f⟩ p ↦ ?_⟩
  · obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p
    rw [semidirectDualEquiv_symm_apply, dualRep_mulSymm_semidirectDualMk,
      semidirectLiftSymmOp_semidirectDualMk, semidirectLiftSymmOp_semidirectDualMk]
    ext w
    · exact hβ.2.map_lA x u
    · simp only [LinearMap.mul_apply', BimoduleSemidirect.mul_modPart, LinearMap.dualMap_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply,
        mulSymm_apply, LinearMap.flip_apply, neg_neg, map_add]
      rw [hβ.2.map_lA x w, hβ.2.map_rA x w, hβ.1 w u]
      simp only [LinearMap.mul_apply', LinearMap.flip_apply]
  · obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p
    rw [semidirectDualEquiv_symm_apply, neg_dualRep_mulRight_semidirectDualMk,
      semidirectLiftSymmOp_semidirectDualMk, semidirectLiftSymmOp_semidirectDualMk]
    ext w
    · exact hβ.2.map_rA x u
    · simp only [LinearMap.flip_apply, LinearMap.mul_apply', BimoduleSemidirect.mul_modPart,
        LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.neg_apply, dualRep_apply, neg_neg, map_add]
      rw [hβ.2.map_rA x w, hβ.1 w u, ← hβ.1 u w]
      simp only [LinearMap.flip_apply, LinearMap.mul_apply']
      abel

/-- `semidirectLiftSymmOp lA rA β` is an `𝒜`-bimodule homomorphism if and only if `β` is a
balanced `A`-bimodule homomorphism. -/
theorem isBimoduleHom_semidirectLiftSymmOp_iff (lA rA : A →ₗ[R] Module.End R V) (β : V →ₗ[R] A) :
    IsBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R)) (mulLeft R) (mulRight R)
      (semidirectLiftSymmOp lA rA β) ↔ IsBalancedBimoduleHom lA rA β := by
  refine ⟨fun hQ ↦ ⟨fun u v ↦ ?_, ⟨fun x u ↦ ?_, fun x u ↦ ?_⟩⟩,
    fun hβ ↦ hβ.semidirectLiftSymmOp_isBimoduleHom⟩
  · apply (Module.evalEquiv R V).injective
    ext f
    have h1 := congrArg (fun z : DualBimoduleSemidirect lA rA ↦ z.modPart u)
      (hQ.map_lA (BimoduleSemidirect.inr f) (semidirectDualOfMod v))
    rw [dualRep_mulSymm_inr_semidirectDualOfMod, semidirectLiftSymmOp_semidirectDualOfAlg,
      semidirectLiftSymmOp_semidirectDualOfMod] at h1
    simpa [LinearMap.mul_apply'] using h1
  · have h1 := congrArg BimoduleSemidirect.algPart
      (hQ.map_lA (BimoduleSemidirect.inl x) (semidirectDualOfMod u))
    simpa [LinearMap.mul_apply'] using h1
  · have h1 := congrArg BimoduleSemidirect.algPart
      (hQ.map_rA (BimoduleSemidirect.inl x) (semidirectDualOfMod u))
    rw [neg_dualRep_mulRight_inl_semidirectDualOfMod] at h1
    simpa [LinearMap.flip_apply, LinearMap.mul_apply'] using h1

/-- **Lemma 3.15**: `semidirectLiftSymmOp lA rA β` is a balanced
`𝒜`-bimodule homomorphism from `(𝒜^*, L_{𝒜,⋆}^*, -R_𝒜^*)` to `(𝒜, L_𝒜, R_𝒜)` if and only if
`β` is a balanced `A`-bimodule homomorphism from `(V, lA, rA)` to `(A, L_A, R_A)`. -/
theorem isBalancedBimoduleHom_semidirectLiftSymmOp_iff (lA rA : A →ₗ[R] Module.End R V)
    (β : V →ₗ[R] A) :
    IsBalancedBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R))
      (semidirectLiftSymmOp lA rA β) ↔ IsBalancedBimoduleHom lA rA β :=
  ⟨fun hQ ↦ (isBimoduleHom_semidirectLiftSymmOp_iff lA rA β).mp hQ.2,
   fun hβ ↦ ⟨hβ.semidirectLiftSymmOp_isBalanced, hβ.semidirectLiftSymmOp_isBimoduleHom⟩⟩

end CommRingCase

section FieldCase

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Over a field `K`, balance of `semidirectLiftSymmOp lA rA β` alone is already equivalent to
`β` being a balanced `A`-bimodule homomorphism (the intermediate equivalence in Lemma 3.15). -/
theorem isBalanced_semidirectLiftSymmOp_iff (lA rA : A →ₗ[K] Module.End K V) (β : V →ₗ[K] A) :
    IsBalanced (dualRep (mulSymm K)) (-dualRep (mulRight K)) (semidirectLiftSymmOp lA rA β) ↔
      IsBalancedBimoduleHom lA rA β := by
  refine ⟨fun hbal ↦ ?_, fun hβ ↦ hβ.semidirectLiftSymmOp_isBalanced⟩
  have hL : ∀ x u, β (lA x u) = x * β u := fun x u ↦ by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K (V := A) _).mp fun a' ↦ ?_
    have h1 := congrArg (fun p : Module.Dual K (DualBimoduleSemidirect lA rA) ↦
      p (BimoduleSemidirect.inl x)) (hbal (semidirectDualOfAlg a') (semidirectDualOfMod u))
    rw [semidirectLiftSymmOp_semidirectDualOfAlg, semidirectLiftSymmOp_semidirectDualOfMod,
      dualRep_mulSymm_inr_semidirectDualOfMod, neg_dualRep_mulRight_inl_semidirectDualOfAlg] at h1
    simp only [semidirectDualOfAlg_apply, BimoduleSemidirect.inl_algPart, LinearMap.comp_apply,
      LinearMap.dualMap_apply, LinearMap.flip_apply, LinearMap.neg_apply, dualRep_apply,
      LinearMap.mul_apply', neg_neg] at h1
    rw [map_sub, h1, sub_self]
  refine ⟨fun u v ↦ ?_, ⟨fun x u ↦ hL x u, fun x u ↦ ?_⟩⟩
  · have h1 := hbal (semidirectDualOfMod u) (semidirectDualOfMod v)
    rw [semidirectLiftSymmOp_semidirectDualOfMod, semidirectLiftSymmOp_semidirectDualOfMod,
      dualRep_mulSymm_inl_semidirectDualOfMod, neg_dualRep_mulRight_inl_semidirectDualOfMod] at h1
    exact semidirectDualOfMod_injective h1
  · rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K (V := A) _).mp fun b' ↦ ?_
    have h1 := congrArg (fun p : Module.Dual K (DualBimoduleSemidirect lA rA) ↦
      p (BimoduleSemidirect.inl x)) (hbal (semidirectDualOfMod u) (semidirectDualOfAlg b'))
    rw [semidirectLiftSymmOp_semidirectDualOfMod, semidirectLiftSymmOp_semidirectDualOfAlg,
      dualRep_mulSymm_inl_semidirectDualOfAlg, neg_dualRep_mulRight_inr_semidirectDualOfMod] at h1
    simp only [semidirectDualOfAlg_apply, BimoduleSemidirect.inl_algPart, dualRep_apply,
      mulSymm_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
      LinearMap.flip_apply, LinearMap.add_apply, map_add, hL x u] at h1
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', map_sub]
    grind

/-- **Tensor form of Lemma 3.15**: over a field `K` with finite-dimensional `V`, the symmetrized
lift `semidirectLiftSymmTensor lA rA β` is an invariant $2$-tensor in `𝒜 ⊗ 𝒜` if and only if
`β` is a balanced `A`-bimodule homomorphism. -/
theorem isInvariantTensor_semidirectLiftSymmTensor_iff (lA rA : A →ₗ[K] Module.End K V)
    (β : V →ₗ[K] A) :
    IsInvariantTensor (semidirectLiftSymmTensor lA rA β) ↔ IsBalancedBimoduleHom lA rA β := by
  rw [isInvariantTensor_iff_isBimoduleHom (isSymmTensor_semidirectLiftSymmTensor lA rA β),
    tensorToHom_semidirectLiftSymmTensor, isBimoduleHom_semidirectLiftSymmOp_iff]

end FieldCase

end Lemma315

/-! ### 5. Defect decomposition & Theorem 3.16 -/

section DefectAndTheorem316

section DefectDef

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- The weight-$0$ $\mathcal{O}$-operator defect
`B_α(u, v) = α u * α v - α (lA (α u) v + rA (α v) u)`. -/
def bimoduleOOpDefect (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) (u v : V) : A :=
  α u * α v - α (lA (α u) v + rA (α v) u)

/-- Definitional unfolding of `bimoduleOOpDefect`. -/
theorem bimoduleOOpDefect_def (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) (u v : V) :
    bimoduleOOpDefect lA rA α u v = α u * α v - α (lA (α u) v + rA (α v) u) := rfl
/-- Relation between `bimoduleOOpDefect` and `bimoduleExtendedMul`. -/
theorem bimoduleOOpDefect_eq_sub_bimoduleExtendedMul (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (u v : V) :
    bimoduleOOpDefect lA rA α u v = α u * α v - α (bimoduleExtendedMul lA rA α u v) := rfl
/-- `α` is a pure-bimodule $\mathcal{O}$-operator iff `bimoduleOOpDefect lA rA α` vanishes. -/
theorem isBimoduleOOperator_iff_bimoduleOOpDefect_eq_zero (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) :
    IsBimoduleOOperator lA rA α ↔ ∀ u v : V, bimoduleOOpDefect lA rA α u v = 0 := by
  simp [isBimoduleOOperator_iff, bimoduleOOpDefect_def, sub_eq_zero]
/-- Characterization of `IsBimoduleExtendedOOperator` via `bimoduleOOpDefect`. -/
theorem isBimoduleExtendedOOperator_iff_bimoduleOOpDefect (lA rA : A →ₗ[R] Module.End R V)
    (κ : R) (β α : V →ₗ[R] A) :
    IsBimoduleExtendedOOperator lA rA κ β α ↔
      IsBalanced lA rA β ∧ IsAInvariant lA rA κ β ∧
        ∀ u v : V, bimoduleOOpDefect lA rA α u v = κ • (β u * β v) := Iff.rfl

end DefectDef

section DefectDecompositionAndThm316

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]
  [Module.Finite R V] [Module.Free R V]

/-- `A`-component of the $\mathcal{O}$-operator defect of `semidirectLiftSkewOp lA rA α` on
`semidirectDualMk a' u` and `semidirectDualMk b' v`. -/
theorem bimoduleOOpDefect_semidirectLiftSkewOp_algPart (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' : Module.Dual R A) (u v : V) :
    (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
        (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)).algPart =
      bimoduleOOpDefect lA rA α u v := by
  rw [bimoduleOOpDefect_def, bimoduleOOpDefect_def, semidirectLiftSkewOp_semidirectDualMk,
    semidirectLiftSkewOp_semidirectDualMk, dualRep_mulSymm_semidirectDualMk,
    neg_dualRep_mulRight_semidirectDualMk, semidirectDualMk_add,
    semidirectLiftSkewOp_semidirectDualMk]
  rfl

/-- `V^*`-component of the $\mathcal{O}$-operator defect of `semidirectLiftSkewOp lA rA α` on
`semidirectDualMk a' u` and `semidirectDualMk b' v`. -/
theorem bimoduleOOpDefect_semidirectLiftSkewOp_modPart (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) (a' b' : Module.Dual R A) (u v w : V) :
    (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R))
        (semidirectLiftSkewOp lA rA α) (semidirectDualMk a' u) (semidirectDualMk b' v)).modPart w =
      -b' (bimoduleOOpDefect lA rA α u w + bimoduleOOpDefect lA rA α w u) +
        a' (bimoduleOOpDefect lA rA α w v) := by
  rw [bimoduleOOpDefect_def, semidirectLiftSkewOp_semidirectDualMk,
    semidirectLiftSkewOp_semidirectDualMk, dualRep_mulSymm_semidirectDualMk,
    neg_dualRep_mulRight_semidirectDualMk, semidirectDualMk_add,
    semidirectLiftSkewOp_semidirectDualMk]
  simp only [BimoduleSemidirect.sub_modPart, BimoduleSemidirect.mul_modPart,
    LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.dualMap_apply, LinearMap.flip_apply, LinearMap.mul_apply', dualRep_apply,
    mulSymm_apply, neg_neg, map_add, map_sub, bimoduleOOpDefect_def]
  abel

/-- **Exact defect decomposition for `semidirectLiftSkewOp`** (core calculation of Theorem 3.16
and Section 4.1): expresses both `A`- and `V^*`-components of `B_{𝒫_-}(p, q)` directly in terms
of `B_α`. -/
theorem bimoduleOOpDefect_semidirectLiftSkewOp (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A)
    (a' b' : Module.Dual R A) (u v : V) :
    let P := semidirectLiftSkewOp lA rA α
    let p := semidirectDualMk (lA := lA) (rA := rA) a' u
    let q := semidirectDualMk (lA := lA) (rA := rA) b' v
    (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R)) P p q).algPart =
        bimoduleOOpDefect lA rA α u v ∧
      ∀ w : V,
        (bimoduleOOpDefect (dualRep (mulSymm R)) (-dualRep (mulRight R)) P p q).modPart w =
          -b' (bimoduleOOpDefect lA rA α u w + bimoduleOOpDefect lA rA α w u) +
            a' (bimoduleOOpDefect lA rA α w v) :=
  ⟨bimoduleOOpDefect_semidirectLiftSkewOp_algPart lA rA α a' b' u v,
   fun w ↦ bimoduleOOpDefect_semidirectLiftSkewOp_modPart lA rA α a' b' u v w⟩

/-- **Theorem 3.16**: assuming `𝒬_+ = semidirectLiftSymmOp lA rA β` is a
balanced `𝒜`-bimodule homomorphism, `α` is an extended $\mathcal{O}$-operator of weight `0` with
extension `β` of mass `(κ, 0)` on `(A, *)` associated to `(V, lA, rA)` if and only if `𝒫_- =
semidirectLiftSkewOp lA rA α` is an extended $\mathcal{O}$-operator of weight `0` with extension
`𝒬_+` of mass `(κ, 0)` on `𝒜` associated to `(𝒜^*, L_{𝒜,⋆}^*, -R_𝒜^*)`. -/
theorem isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff (lA rA : A →ₗ[R] Module.End R V)
    (κ : R) (β α : V →ₗ[R] A)
    (hQ : IsBalancedBimoduleHom (dualRep (mulSymm R)) (-dualRep (mulRight R))
      (semidirectLiftSymmOp lA rA β)) :
    IsBimoduleExtendedOOperator lA rA κ β α ↔
      IsBimoduleExtendedOOperator (dualRep (mulSymm R)) (-dualRep (mulRight R)) κ
        (semidirectLiftSymmOp lA rA β) (semidirectLiftSkewOp lA rA α) := by
  have hβ : IsBalancedBimoduleHom lA rA β :=
    (isBalancedBimoduleHom_semidirectLiftSymmOp_iff lA rA β).mp hQ
  rw [isBimoduleExtendedOOperator_iff_bimoduleOOpDefect,
    isBimoduleExtendedOOperator_iff_bimoduleOOpDefect]
  refine ⟨fun ⟨_, _, hα⟩ ↦ ⟨hQ.1, hQ.isAInvariant κ, fun p q ↦ ?_⟩,
    fun ⟨_, _, hP⟩ ↦ ⟨hβ.1, hβ.isAInvariant κ, fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨a', u⟩, rfl⟩ := semidirectDualEquiv.symm.surjective p
    obtain ⟨⟨b', v⟩, rfl⟩ := semidirectDualEquiv.symm.surjective q
    rw [semidirectDualEquiv_symm_apply, semidirectDualEquiv_symm_apply]
    ext w
    · rw [bimoduleOOpDefect_semidirectLiftSkewOp_algPart, hα u v]; simp
    · rw [bimoduleOOpDefect_semidirectLiftSkewOp_modPart, hα u w, hα w u, hα w v]
      simp only [semidirectLiftSymmOp_semidirectDualMk, BimoduleSemidirect.smul_modPart,
        BimoduleSemidirect.mul_modPart, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.neg_apply, dualRep_apply, LinearMap.dualMap_apply, neg_neg, map_add,
        map_smul, smul_eq_mul]
      rw [hβ.2.map_lA (β u) w, hβ.2.map_rA (β u) w, hβ.2.map_rA (β v) w]
      simp only [LinearMap.mul_apply', LinearMap.flip_apply]
      ring
  · have h0 := congrArg BimoduleSemidirect.algPart
      (hP (semidirectDualOfMod u) (semidirectDualOfMod v))
    rw [← semidirectDualMk_zero_left u, ← semidirectDualMk_zero_left v,
      bimoduleOOpDefect_semidirectLiftSkewOp_algPart] at h0
    simpa using h0

/-- Variant of Theorem 3.16 taking `IsBalancedBimoduleHom lA rA β` directly as the hypothesis. -/
theorem isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff_of_isBalancedBimoduleHom
    (lA rA : A →ₗ[R] Module.End R V) (κ : R) (β α : V →ₗ[R] A)
    (hβ : IsBalancedBimoduleHom lA rA β) :
    IsBimoduleExtendedOOperator lA rA κ β α ↔
      IsBimoduleExtendedOOperator (dualRep (mulSymm R)) (-dualRep (mulRight R)) κ
        (semidirectLiftSymmOp lA rA β) (semidirectLiftSkewOp lA rA α) :=
  isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff lA rA κ β α
    ((isBalancedBimoduleHom_semidirectLiftSymmOp_iff lA rA β).mpr hβ)

/-- Zero-extension (`β = 0`) specialization of Theorem 3.16: `α` is a pure-bimodule
$\mathcal{O}$-operator iff `semidirectLiftSkewOp lA rA α` is a pure-bimodule
$\mathcal{O}$-operator on `DualBimoduleSemidirect lA rA`. -/
theorem isBimoduleOOperator_semidirectLiftSkewOp_iff (lA rA : A →ₗ[R] Module.End R V)
    (α : V →ₗ[R] A) :
    IsBimoduleOOperator lA rA α ↔
      IsBimoduleOOperator (dualRep (mulSymm R)) (-dualRep (mulRight R))
        (semidirectLiftSkewOp lA rA α) := by
  have h0 : IsBalancedBimoduleHom lA rA (0 : V →ₗ[R] A) :=
    ⟨isBalanced_zero lA rA, isBimoduleHom_zero _ _ _ _⟩
  have h := isBimoduleExtendedOOperator_semidirectLiftSkewOp_iff_of_isBalancedBimoduleHom
    lA rA (0 : R) 0 α h0
  rw [map_zero, isBimoduleExtendedOOperator_zero_iff_isBimoduleOOperator,
    isBimoduleExtendedOOperator_zero_iff_isBimoduleOOperator] at h
  exact h

end DefectDecompositionAndThm316

end DefectAndTheorem316

end Papers.arxiv_2505_20735
