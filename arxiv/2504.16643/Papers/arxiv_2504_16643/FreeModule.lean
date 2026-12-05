module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2504_16643.Basic

/-!
# Free Multiple Rota–Baxter Modules and Restricted Free Modules

This module constructs free left $\Omega$-operated $R$-modules, free left multiple Rota–Baxter
$(R, P_\Omega)$-modules, quotient presentations of arbitrary and finitely generated left multiple
Rota–Baxter modules, module constants, and restricted free left multiple Rota–Baxter modules under
standard Lean axioms over a commutative unital base ring $k$ and arbitrary (not necessarily
commutative) unital associative $k$-algebras $R$.

## Main declarations

- `IsFreeLeftOperatedModule`, `FreeOperatedLayer`, `FreeOperatedModule`,
  `freeOperatedStageSubmodule`, `freeOperatedOp`, `freeOperatedIncl`, `freeOperatedLift`,
  `freeOperatedLiftEquiv`, `isFreeLeftOperatedModule_freeOperatedModule`: universe-polymorphic
  universal property and iterated tensor-product direct-sum construction of the free left
  $\Omega$-operated $R$-module $M_R(X) = \bigoplus_{d \ge 0} L_d(X)$ with stage filtration
  $M_n(X)$ satisfying $M_1(X) \simeq_R R \otimes_k kX$ and $\bigsqcup_n M_n(X) = \top$.
- `spanLeftMRBSubmodule`, `IsFreeLeftMRBModule`, `freeLeftMRBRelSet`, `freeLeftMRBRelSubmodule`,
  `FreeLeftMRBModule`, `freeLeftMRBOp`, `freeLeftMRBIncl`, `isLeftMRBModule_freeLeftMRBModule`,
  `freeLeftMRBLift`, `freeLeftMRBLiftEquiv`, `isFreeLeftMRBModule_freeLeftMRBModule`:
  operator-invariant submodule generation, universal property and uniqueness up to isomorphism of
  free left $(R, P_\Omega)$-modules, and construction of $M_R(X) / I_X$.
- `freeLeftMRBCounit`, `freeLeftMRBCounit_surjective`, `freeLeftMRBCounitQuotientEquiv`,
  `IsFGLeftMRBModule`, `IsFGLeftMRBModule.exists_quotient_freeLeftMRBModule_equiv`: quotient
  presentations of arbitrary and finitely generated left $(R, P_\Omega)$-modules.
- `moduleConstants`, `moduleConstantsSubmodule`, `IsRestrictedFreeLeftMRBModule`,
  `restrictedFreeMRBOp`, `restrictedFreeMRBIncl`,
  `IsMultipleRotaBaxterAlgebra.isLeftMRBModule_restrictedFree`, `restrictedFreeMRBLift`,
  `IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule`, `singletonRestrictedFreeEquiv`,
  `IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule_self`, `freeToRestrictedMRBHom`:
  module constants $MC(M)$, restricted free left $(R, P_\Omega)$-modules on $X \to_0 R$, and the
  singleton isomorphism
  $(R, P_\Omega) \simeq (\widetilde{F}(\{*\}), \widetilde{\mathfrak{p}}_\Omega)$.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Sections 2.2 & 2.3):
  - Definition 2.9(a, b, c): `IsFreeLeftOperatedModule`, `isFreeLeftOperatedModule_iff`,
    `IsFreeLeftOperatedModule.leftMRBEquiv`.
  - Proposition 2.10: `FreeOperatedLayer`, `FreeOperatedModule`, `freeOperatedStageSubmodule`,
    `freeOperatedStageSubmodule_mono`, `freeOperatedStageOneEquiv`,
    `iSup_freeOperatedStageSubmodule`, `iSup_succ_freeOperatedStageSubmodule`.
  - Proposition 2.11(a, b) (`\label{B_1}`): `freeOperatedOp`, `freeOperatedIncl`,
    `freeOperatedLift`, `freeOperated_hom_ext`, `freeOperatedLiftEquiv`,
    `isFreeLeftOperatedModule_freeOperatedModule`.
  - Definition 2.12 (`\label{2.10}`): `IsFreeLeftMRBModule`, `isFreeLeftMRBModule_iff`,
    `IsFreeLeftMRBModule.leftMRBEquiv`.
  - Proposition 2.13(a, b) (`\label{BB}`): `freeLeftMRBCounit`, `freeLeftMRBCounit_surjective`,
    `freeLeftMRBCounitQuotientEquiv`, `IsFGLeftMRBModule`, `isFGLeftMRBModule_of_moduleFinite`,
    `isFGLeftMRBModule_freeLeftMRBModule`,
    `IsFGLeftMRBModule.exists_quotient_freeLeftMRBModule_equiv`.
  - Theorem 2.14 (`\label{C}`): `freeLeftMRBRelSet`, `freeLeftMRBRelSubmodule`,
    `FreeLeftMRBModule`, `freeLeftMRBOp`, `freeLeftMRBIncl`,
    `isLeftMRBModule_freeLeftMRBModule`, `freeLeftMRBLift`, `freeLeftMRBLiftEquiv`,
    `isFreeLeftMRBModule_freeLeftMRBModule`.
  - Definition 2.15: `moduleConstants`, `moduleConstantsSubmodule`,
    `IsRestrictedFreeLeftMRBModule`.
  - Theorem 2.16(a, b) (`\label{2.16}`): `restrictedFreeMRBOp`, `restrictedFreeMRBIncl`,
    `IsMultipleRotaBaxterAlgebra.isLeftMRBModule_restrictedFree`,
    `mem_moduleConstants_restrictedFreeMRBIncl`, `restrictedFreeMRBLift`,
    `restrictedFreeMRBLiftEquiv`, `IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule`.
  - Corollary 2.17: `singletonRestrictedFreeEquiv`,
    `IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule_self`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2504_16643

/-! ### Free left $\Omega$-operated modules: universal property -/

section FreeLeftOperatedUniversal

universe w u₁ u₂ u₃ u₄ u₅

variable (k : Type u₁) (R : Type u₃) [CommRing k] [Ring R] [Algebra k R]
  {Ω : Type u₂} {X : Type u₄}

/-- A left $\Omega$-operated $R$-module $(M, m_{\mathrm{op}})$ over a $k$-algebra $R$ equipped with
a generator map $j : X \to M$ is free on $X$ (with respect to test modules in `Type w`) if for
every left $\Omega$-operated $R$-module $(N, n_{\mathrm{op}})$ in `Type w` and every map
$f : X \to N$, there exists a unique homomorphism $\varphi : M \to N$ of left $\Omega$-operated
$R$-modules such that $\varphi(j(x)) = f(x)$ for all $x \in X$. -/
def IsFreeLeftOperatedModule {M : Type u₅} [AddCommGroup M] [Module k M] [Module R M]
    (mOp : Ω → M →ₗ[k] M) (j : X → M) : Prop :=
  ∀ {N : Type w} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    (nOp : Ω → N →ₗ[k] N) (f : X → N),
    ∃! φ : LeftMRBHom R mOp nOp, ∀ x : X, φ (j x) = f x

lemma isFreeLeftOperatedModule_def {M : Type u₅} [AddCommGroup M] [Module k M] [Module R M]
    (mOp : Ω → M →ₗ[k] M) (j : X → M) :
    IsFreeLeftOperatedModule.{w} k R mOp j =
      (∀ {N : Type w} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
        (nOp : Ω → N →ₗ[k] N) (f : X → N),
        ∃! φ : LeftMRBHom R mOp nOp, ∀ x : X, φ (j x) = f x) := rfl

@[simp, grind =]
lemma isFreeLeftOperatedModule_iff {M : Type u₅} [AddCommGroup M] [Module k M] [Module R M]
    (mOp : Ω → M →ₗ[k] M) (j : X → M) :
    IsFreeLeftOperatedModule.{w} k R mOp j ↔
      ∀ {N : Type w} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
        (nOp : Ω → N →ₗ[k] N) (f : X → N),
        ∃! φ : LeftMRBHom R mOp nOp, ∀ x : X, φ (j x) = f x := Iff.rfl

variable {k R} in
/-- Canonical isomorphism between any two free left $\Omega$-operated $R$-modules on $X$ in the
same universe. -/
noncomputable def IsFreeLeftOperatedModule.leftMRBEquiv {M₁ M₂ : Type w}
    [AddCommGroup M₁] [Module k M₁] [Module R M₁] [IsScalarTower k R M₁]
    [AddCommGroup M₂] [Module k M₂] [Module R M₂] [IsScalarTower k R M₂]
    {mOp₁ : Ω → M₁ →ₗ[k] M₁} {j₁ : X → M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂} {j₂ : X → M₂}
    (h₁ : IsFreeLeftOperatedModule.{w} k R mOp₁ j₁)
    (h₂ : IsFreeLeftOperatedModule.{w} k R mOp₂ j₂) :
    LeftMRBEquiv R mOp₁ mOp₂ :=
  let φ₁₂ := (h₁ mOp₂ j₂).choose
  let φ₂₁ := (h₂ mOp₁ j₁).choose
  { toFun := φ₁₂
    invFun := φ₂₁
    map_add' := by intro x y; exact map_add φ₁₂ x y
    map_smul' := by intro r x; exact map_smul φ₁₂ r x
    left_inv := by
      have hcomp : φ₂₁.comp φ₁₂ = LeftMRBHom.id R mOp₁ :=
        (h₁ mOp₁ j₁).unique
          (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₁ mOp₂ j₂).choose_spec.1 x,
            (h₂ mOp₁ j₁).choose_spec.1 x]) (fun _ ↦ rfl)
      intro m; exact DFunLike.congr_fun hcomp m
    right_inv := by
      have hcomp : φ₁₂.comp φ₂₁ = LeftMRBHom.id R mOp₂ :=
        (h₂ mOp₂ j₂).unique
          (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₂ mOp₁ j₁).choose_spec.1 x,
            (h₁ mOp₂ j₂).choose_spec.1 x]) (fun _ ↦ rfl)
      intro m; exact DFunLike.congr_fun hcomp m
    map_op' := by intro ω m; exact φ₁₂.map_op ω m }

variable {k R} in
theorem IsFreeLeftOperatedModule.leftMRBEquiv_incl {M₁ M₂ : Type w}
    [AddCommGroup M₁] [Module k M₁] [Module R M₁] [IsScalarTower k R M₁]
    [AddCommGroup M₂] [Module k M₂] [Module R M₂] [IsScalarTower k R M₂]
    {mOp₁ : Ω → M₁ →ₗ[k] M₁} {j₁ : X → M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂} {j₂ : X → M₂}
    (h₁ : IsFreeLeftOperatedModule.{w} k R mOp₁ j₁)
    (h₂ : IsFreeLeftOperatedModule.{w} k R mOp₂ j₂) (x : X) :
    h₁.leftMRBEquiv h₂ (j₁ x) = j₂ x :=
  (h₁ mOp₂ j₂).choose_spec.1 x

end FreeLeftOperatedUniversal

/-! ### Explicit tensor-tower construction of $M_R(X)$ -/

section FreeOperatedConstruction

universe w u₁ u₂ u₃ u₄

variable (k : Type u₁) (Ω : Type u₂) (R : Type u₃) (X : Type u₄)
  [CommRing k] [Ring R] [Algebra k R]

/-- Auxiliary bundled tail $k$-module for homogeneous layers of $M_R(X)$. -/
@[reducible]
noncomputable def freeOperatedTailBundle :
    ℕ → Σ' (T : Type (max (max u₄ u₁) (max u₂ u₃))) (inst : AddCommMonoid T), @Module k T _ inst
  | 0 => ⟨ULift.{max u₂ u₃} (X →₀ k), inferInstance, inferInstance⟩
  | d + 1 =>
    let prev := freeOperatedTailBundle d
    let _ : AddCommMonoid prev.1 := prev.2.1
    let _ : Module k prev.1 := prev.2.2
    ⟨(Ω →₀ k) ⊗[k] (R ⊗[k] prev.1), inferInstance, inferInstance⟩

/-- Right tensor tail $k$-module factor of `FreeOperatedLayer`. -/
@[reducible]
def FreeOperatedTail (d : ℕ) : Type (max (max u₄ u₁) (max u₂ u₃)) :=
  (freeOperatedTailBundle k Ω R X d).1

/-- Additive commutative monoid structure on `FreeOperatedTail k Ω R X d`. -/
@[reducible]
noncomputable instance instAddCommMonoidFreeOperatedTail (d : ℕ) :
    AddCommMonoid (FreeOperatedTail k Ω R X d) :=
  (freeOperatedTailBundle k Ω R X d).2.1

/-- $k$-module structure on `FreeOperatedTail k Ω R X d`. -/
@[reducible]
noncomputable instance instModuleKFreeOperatedTail (d : ℕ) :
    Module k (FreeOperatedTail k Ω R X d) :=
  (freeOperatedTailBundle k Ω R X d).2.2

/-- Depth-$d$ homogeneous tensor layer of the free left $\Omega$-operated $R$-module $M_R(X)$:
layer $0$ is $R \otimes_k \mathrm{ULift}(X \to_0 k) \simeq_R R \otimes_k kX$, and layer $d + 1$ is
definitionally $R \otimes_k ((\Omega \to_0 k) \otimes_k L_d(X))$ with left $R$-action via
`TensorProduct.leftModule`. -/
@[reducible]
def FreeOperatedLayer (d : ℕ) : Type (max u₃ (max (max u₄ u₁) (max u₂ u₃))) :=
  R ⊗[k] FreeOperatedTail k Ω R X d

/-- Canonical $R$-linear equivalence identifying `FreeOperatedLayer k Ω R X 0` with
$R \otimes_k (X \to_0 k)$. -/
noncomputable def freeOperatedLayerZeroEquiv :
    FreeOperatedLayer k Ω R X 0 ≃ₗ[R] R ⊗[k] (X →₀ k) :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) ULift.moduleEquiv

/-- Definitional $R$-linear equivalence identifying `FreeOperatedLayer k Ω R X (d + 1)` with
$R \otimes_k ((\Omega \to_0 k) \otimes_k \mathrm{FreeOperatedLayer}\ k\ \Omega\ R\ X\ d)$. -/
noncomputable def freeOperatedLayerSuccEquiv (d : ℕ) :
    FreeOperatedLayer k Ω R X (d + 1) ≃ₗ[R]
      R ⊗[k] ((Ω →₀ k) ⊗[k] FreeOperatedLayer k Ω R X d) :=
  LinearEquiv.refl R _

/-- The free left $\Omega$-operated $R$-module $M_R(X) = \bigoplus_{d \in \mathbb{N}} L_d(X)$ on a
type $X$, carrying its induced `AddCommGroup`, `Module k`, `Module R`, and `IsScalarTower k R`
instances. -/
abbrev FreeOperatedModule : Type (max u₃ (max (max u₄ u₁) (max u₂ u₃))) :=
  ⨁ d : ℕ, FreeOperatedLayer k Ω R X d

/-- Finite-stage $R$-submodule $M_n(X) \subseteq M_R(X)$ spanned by homogeneous layers of depth
$d < n$. -/
noncomputable def freeOperatedStageSubmodule (n : ℕ) :
    Submodule R (FreeOperatedModule k Ω R X) :=
  ⨆ d ∈ Finset.range n, LinearMap.range (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) d)

@[simp, grind =]
lemma freeOperatedStageSubmodule_zero : freeOperatedStageSubmodule k Ω R X 0 = ⊥ := by
  simp [freeOperatedStageSubmodule]

/-- Monotonicity of the finite-stage filtration $m \le n \implies M_m(X) \subseteq M_n(X)$. -/
theorem freeOperatedStageSubmodule_mono : Monotone (freeOperatedStageSubmodule k Ω R X) :=
  fun _ _ hmn ↦ biSup_mono (Finset.range_mono hmn)

lemma lof_mem_freeOperatedStageSubmodule {d n : ℕ} (hd : d < n)
    (z : FreeOperatedLayer k Ω R X d) :
    DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) d z ∈ freeOperatedStageSubmodule k Ω R X n :=
  le_biSup (fun i ↦ LinearMap.range (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) i))
    (Finset.mem_range.mpr hd) (LinearMap.mem_range_self _ z)

/-- Canonical $R$-linear isomorphism $M_1(X) \simeq_R R \otimes_k (X \to_0 k)$ identifying the
initial stage submodule with $R \otimes_k kX$. -/
noncomputable def freeOperatedStageOneEquiv :
    freeOperatedStageSubmodule k Ω R X 1 ≃ₗ[R] R ⊗[k] (X →₀ k) where
  toLinearMap :=
    (freeOperatedLayerZeroEquiv k Ω R X).toLinearMap.comp
      ((DirectSum.component R ℕ (FreeOperatedLayer k Ω R X) 0).comp
        (freeOperatedStageSubmodule k Ω R X 1).subtype)
  invFun t :=
    ⟨DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0
        ((freeOperatedLayerZeroEquiv k Ω R X).symm t),
      lof_mem_freeOperatedStageSubmodule k Ω R X Nat.zero_lt_one _⟩
  left_inv x := by
    rcases x with ⟨m, hm⟩
    have hm' : m ∈ LinearMap.range (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0) := by
      rwa [freeOperatedStageSubmodule, Finset.range_one, Finset.iSup_singleton] at hm
    rcases hm' with ⟨z, rfl⟩
    apply Subtype.ext
    change DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0
        ((freeOperatedLayerZeroEquiv k Ω R X).symm
          (freeOperatedLayerZeroEquiv k Ω R X
            (DirectSum.component R ℕ (FreeOperatedLayer k Ω R X) 0
              (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0 z)))) = _
    rw [DirectSum.component.lof_self, LinearEquiv.symm_apply_apply]
  right_inv t := by
    change freeOperatedLayerZeroEquiv k Ω R X
      (DirectSum.component R ℕ (FreeOperatedLayer k Ω R X) 0
        (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0
          ((freeOperatedLayerZeroEquiv k Ω R X).symm t))) = t
    rw [DirectSum.component.lof_self, LinearEquiv.apply_symm_apply]

/-- The increasing stage submodules exhaust $M_R(X)$: $\bigsqcup_{n \ge 0} M_n(X) = \top$. -/
theorem iSup_freeOperatedStageSubmodule : ⨆ n : ℕ, freeOperatedStageSubmodule k Ω R X n = ⊤ := by
  rw [eq_top_iff]; rintro m -
  induction m using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of d z =>
    exact Submodule.mem_iSup_of_mem (d + 1)
      (lof_mem_freeOperatedStageSubmodule k Ω R X (Nat.lt_succ_self d) z)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- Positive-index exhaustion $\bigsqcup_{n \ge 1} M_n(X) = \top$ ($M_R(X) = \bigcup_{n=1}^\infty
M_n(X)$). -/
theorem iSup_succ_freeOperatedStageSubmodule :
    (⨆ n : ℕ, freeOperatedStageSubmodule k Ω R X (n + 1)) = ⊤ := by
  rw [eq_top_iff]; rintro m -
  induction m using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of d z =>
    exact Submodule.mem_iSup_of_mem d
      (lof_mem_freeOperatedStageSubmodule k Ω R X (Nat.lt_succ_self d) z)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- $k$-linear operator family $\mathfrak{m}'_\omega : M_R(X) \to_k M_R(X)$ shifting homogeneous
layer $d$ into layer $d + 1$ via $z \mapsto 1_R \otimes_k (e_\omega \otimes_k z)$. -/
noncomputable def freeOperatedOp (ω : Ω) :
    FreeOperatedModule k Ω R X →ₗ[k] FreeOperatedModule k Ω R X :=
  DirectSum.toModule k ℕ (FreeOperatedModule k Ω R X) fun d ↦
    (DirectSum.lof k ℕ (FreeOperatedLayer k Ω R X) (d + 1)).comp
      ((TensorProduct.mk k R ((Ω →₀ k) ⊗[k] FreeOperatedLayer k Ω R X d) 1).comp
        (TensorProduct.mk k (Ω →₀ k) (FreeOperatedLayer k Ω R X d) (Finsupp.single ω 1)))

@[simp, grind =]
lemma freeOperatedOp_of (ω : Ω) (d : ℕ) (z : FreeOperatedLayer k Ω R X d) :
    freeOperatedOp k Ω R X ω (DirectSum.of (FreeOperatedLayer k Ω R X) d z) =
      DirectSum.of (FreeOperatedLayer k Ω R X) (d + 1)
        ((1 : R) ⊗ₜ[k] (Finsupp.single ω (1 : k) ⊗ₜ[k] z)) := by
  change DirectSum.toModule k ℕ (FreeOperatedModule k Ω R X) _
      (DirectSum.lof k ℕ (FreeOperatedLayer k Ω R X) d z) = _
  rw [DirectSum.toModule_lof]; rfl

/-- Canonical generator embedding $j_X : X \to M_R(X)$ sending $x \mapsto 1_R \otimes_k e_x$ in
homogeneous layer $0$. -/
noncomputable def freeOperatedIncl (x : X) : FreeOperatedModule k Ω R X :=
  DirectSum.of (FreeOperatedLayer k Ω R X) 0
    ((1 : R) ⊗ₜ[k] ULift.up (Finsupp.single x (1 : k)))

lemma freeOperatedIncl_def (x : X) :
    freeOperatedIncl k Ω R X x =
      DirectSum.of (FreeOperatedLayer k Ω R X) 0
        ((1 : R) ⊗ₜ[k] ULift.up (Finsupp.single x (1 : k))) := rfl

lemma smul_freeOperatedIncl (r : R) (x : X) :
    r • freeOperatedIncl k Ω R X x =
      DirectSum.of (FreeOperatedLayer k Ω R X) 0
        (r ⊗ₜ[k] ULift.up (Finsupp.single x (1 : k))) := by
  rw [freeOperatedIncl_def, ← DirectSum.of_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma smul_freeOperatedOp_of (r : R) (ω : Ω) (d : ℕ) (z : FreeOperatedLayer k Ω R X d) :
    r • freeOperatedOp k Ω R X ω (DirectSum.of (FreeOperatedLayer k Ω R X) d z) =
      DirectSum.of (FreeOperatedLayer k Ω R X) (d + 1)
        (r ⊗ₜ[k] (Finsupp.single ω (1 : k) ⊗ₜ[k] z)) := by
  rw [freeOperatedOp_of, ← DirectSum.of_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {k Ω R X} in
/-- Structural induction principle on `FreeOperatedModule k Ω R X` in terms of $0$, generator
inclusions $j_X(x)$, left $R$-scalar multiplication, operators $\mathfrak{m}'_\omega$, and
addition. -/
theorem freeOperatedModule_induction_on {motive : FreeOperatedModule k Ω R X → Prop}
    (zero : motive 0) (incl : ∀ x : X, motive (freeOperatedIncl k Ω R X x))
    (smul : ∀ (r : R) {m}, motive m → motive (r • m))
    (op : ∀ (ω : Ω) {m}, motive m → motive (freeOperatedOp k Ω R X ω m))
    (add : ∀ {m₁ m₂}, motive m₁ → motive m₂ → motive (m₁ + m₂))
    (m : FreeOperatedModule k Ω R X) : motive m := by
  have hlayer : ∀ (d : ℕ) (z : FreeOperatedLayer k Ω R X d),
      motive (DirectSum.of (FreeOperatedLayer k Ω R X) d z) := by
    intro d
    induction d with
    | zero =>
      intro t
      refine TensorProduct.inductionOn t ?_ ?_
      · rintro r ⟨s⟩
        induction s using Finsupp.induction_linear with
        | zero =>
          change motive (DirectSum.of (FreeOperatedLayer k Ω R X) 0 (r ⊗ₜ[k] 0))
          rw [TensorProduct.tmul_zero, map_zero]; exact zero
        | add s₁ s₂ hs₁ hs₂ =>
          change motive (DirectSum.of (FreeOperatedLayer k Ω R X) 0
            (r ⊗ₜ[k] (ULift.up s₁ + ULift.up s₂)))
          rw [TensorProduct.tmul_add, map_add]; exact add hs₁ hs₂
        | single x c =>
          have hsc : (ULift.up (Finsupp.single x c) : FreeOperatedTail k Ω R X 0) =
              c • ULift.up (Finsupp.single x (1 : k)) := by
            apply ULift.ext; simp [Finsupp.smul_single]
          rw [hsc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← smul_freeOperatedIncl]
          exact smul (c • r) (incl x)
      · intro _ _ ht₁ ht₂; rw [map_add]; exact add ht₁ ht₂
    | succ d ih =>
      intro t
      refine TensorProduct.inductionOn t ?_ ?_
      · intro r u
        refine TensorProduct.inductionOn u ?_ ?_
        · intro w z
          induction w using Finsupp.induction_linear with
          | zero => rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]; exact zero
          | add _ _ hw₁ hw₂ =>
            rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]; exact add hw₁ hw₂
          | single ω c =>
            have hwc : Finsupp.single ω c = c • Finsupp.single ω (1 : k) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hwc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              ← smul_freeOperatedOp_of]
            exact smul (c • r) (op ω (ih z))
        · intro _ _ hu₁ hu₂; rw [TensorProduct.tmul_add, map_add]; exact add hu₁ hu₂
      · intro _ _ ht₁ ht₂; rw [map_add]; exact add ht₁ ht₂
  induction m using DirectSum.induction_on with
  | zero => exact zero
  | of d z => exact hlayer d z
  | add _ _ hx hy => exact add hx hy

end FreeOperatedConstruction

section FreeOperatedLiftHelpers

/-- Left scalar action of $r \in R$ viewed as a $k$-linear endomorphism via the scalar tower. -/
def smulTowerLinearMap {k R N : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] (r : R) : N →ₗ[k] N where
  toFun n := r • n
  map_add' x y := by exact smul_add r x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul R c, ← mul_smul, ← Algebra.commutes, mul_smul,
      IsScalarTower.algebraMap_smul]

/-- Heterobasic $R$-linear lift $R \otimes_k Q \to_R N$ induced by a $k$-linear map
$g : Q \to_k N$. -/
def liftAlgebraTensorLeft {k R Q N : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommMonoid Q] [Module k Q]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    (g : Q →ₗ[k] N) : R ⊗[k] Q →ₗ[R] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦ (smulTowerLinearMap r).comp g
      map_add' := by
        intro r₁ r₂; ext q; simp only [LinearMap.comp_apply, LinearMap.add_apply]
        exact add_smul r₁ r₂ (g q)
      map_smul' := by
        intro r₁ r₂; ext q
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        exact mul_smul r₁ r₂ (g q) }

@[simp, grind =]
lemma liftAlgebraTensorLeft_tmul {k R Q N : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommMonoid Q] [Module k Q]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    (g : Q →ₗ[k] N) (r : R) (q : Q) :
    liftAlgebraTensorLeft g (r ⊗ₜ[k] q) = r • g q := rfl

end FreeOperatedLiftHelpers

section FreeOperatedLiftAPI

universe w u₁ u₂ u₃ u₄

variable (k : Type u₁) (Ω : Type u₂) (R : Type u₃) (X : Type u₄)
  [CommRing k] [Ring R] [Algebra k R]
  {N : Type w} [AddCommGroup N] [Module k N] [Module R N]

variable {k Ω R X} in
/-- Two left $\Omega$-operated $R$-module homomorphisms out of $M_R(X)$ are equal if they agree on
every generator $j_X(x)$. -/
theorem freeOperated_hom_ext {nOp : Ω → N →ₗ[k] N}
    {φ₁ φ₂ : LeftMRBHom R (freeOperatedOp k Ω R X) nOp}
    (h : ∀ x : X, φ₁ (freeOperatedIncl k Ω R X x) = φ₂ (freeOperatedIncl k Ω R X x)) :
    φ₁ = φ₂ := by
  ext m
  induction m using freeOperatedModule_induction_on with
  | zero => simp
  | incl x => exact h x
  | smul r hm => rw [map_smul, map_smul, hm]
  | op ω hm => rw [φ₁.map_op, φ₂.map_op, hm]
  | add hm₁ hm₂ => rw [map_add, map_add, hm₁, hm₂]

variable [IsScalarTower k R N]

/-- Recursive $R$-linear lift on each homogeneous layer `FreeOperatedLayer k Ω R X d`. -/
noncomputable def freeOperatedLayerLift (nOp : Ω → N →ₗ[k] N) (f : X → N) :
    ∀ d : ℕ, FreeOperatedLayer k Ω R X d →ₗ[R] N
  | 0 =>
    liftAlgebraTensorLeft (R := R)
      ((Finsupp.linearCombination k f).comp (ULift.moduleEquiv (R := k)).toLinearMap)
  | d + 1 =>
    let ih := freeOperatedLayerLift nOp f d
    liftAlgebraTensorLeft (R := R)
      (TensorProduct.lift (Finsupp.linearCombination k fun ω ↦ (nOp ω).comp (ih.restrictScalars k)))

/-- Universal lift $\overline{f} : M_R(X) \to N$ extending any map $f : X \to N$ into a left
$\Omega$-operated $R$-module $(N, n_{\mathrm{op}})$ as a bundled `LeftMRBHom`. -/
noncomputable def freeOperatedLift (nOp : Ω → N →ₗ[k] N) (f : X → N) :
    LeftMRBHom R (freeOperatedOp k Ω R X) nOp where
  toLinearMap := DirectSum.toModule R ℕ N (freeOperatedLayerLift k Ω R X nOp f)
  map_op' := by
    intro ω m
    let Φ : FreeOperatedModule k Ω R X →ₗ[R] N :=
      DirectSum.toModule R ℕ N (freeOperatedLayerLift k Ω R X nOp f)
    have hlin : (Φ.restrictScalars k).comp (freeOperatedOp k Ω R X ω) =
        (nOp ω).comp (Φ.restrictScalars k) := by
      apply DirectSum.linearMap_ext
      intro d; apply LinearMap.ext; intro z
      change Φ (freeOperatedOp k Ω R X ω (DirectSum.of (FreeOperatedLayer k Ω R X) d z)) =
        nOp ω (Φ (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) d z))
      rw [freeOperatedOp_of]
      change Φ (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) (d + 1)
          ((1 : R) ⊗ₜ[k] (Finsupp.single ω (1 : k) ⊗ₜ[k] z))) =
        nOp ω (Φ (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) d z))
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      change liftAlgebraTensorLeft _ ((1 : R) ⊗ₜ[k] (Finsupp.single ω (1 : k) ⊗ₜ[k] z)) =
        nOp ω (freeOperatedLayerLift k Ω R X nOp f d z)
      rw [liftAlgebraTensorLeft_tmul, one_smul, TensorProduct.lift.tmul,
        Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply]
    exact DFunLike.congr_fun hlin m

@[simp, grind =]
lemma freeOperatedLift_incl (nOp : Ω → N →ₗ[k] N) (f : X → N) (x : X) :
    freeOperatedLift k Ω R X nOp f (freeOperatedIncl k Ω R X x) = f x := by
  change DirectSum.toModule R ℕ N (freeOperatedLayerLift k Ω R X nOp f)
      (DirectSum.lof R ℕ (FreeOperatedLayer k Ω R X) 0
        ((1 : R) ⊗ₜ[k] ULift.up (Finsupp.single x (1 : k)))) = f x
  rw [DirectSum.toModule_lof]
  change liftAlgebraTensorLeft _ ((1 : R) ⊗ₜ[k] ULift.up (Finsupp.single x (1 : k))) = f x
  rw [liftAlgebraTensorLeft_tmul, one_smul, LinearMap.comp_apply]
  change Finsupp.linearCombination k f (Finsupp.single x (1 : k)) = f x
  rw [Finsupp.linearCombination_single, one_smul]

@[simp, grind =]
theorem freeOperatedLift_comp_incl (nOp : Ω → N →ₗ[k] N) (f : X → N) :
    freeOperatedLift k Ω R X nOp f ∘ freeOperatedIncl k Ω R X = f :=
  funext (freeOperatedLift_incl k Ω R X nOp f)

variable {k Ω R X} in
theorem freeOperatedLift_eq_self {nOp : Ω → N →ₗ[k] N}
    (φ : LeftMRBHom R (freeOperatedOp k Ω R X) nOp) :
    freeOperatedLift k Ω R X nOp (fun x ↦ φ (freeOperatedIncl k Ω R X x)) = φ :=
  freeOperated_hom_ext fun x ↦ freeOperatedLift_incl k Ω R X nOp _ x

/-- Universal bijection $\mathrm{Hom}_{(R, \Omega)}(M_R(X), N) \simeq (X \to N)$. -/
noncomputable def freeOperatedLiftEquiv (nOp : Ω → N →ₗ[k] N) :
    LeftMRBHom R (freeOperatedOp k Ω R X) nOp ≃ (X → N) where
  toFun φ x := φ (freeOperatedIncl k Ω R X x)
  invFun f := freeOperatedLift k Ω R X nOp f
  left_inv φ := by exact freeOperatedLift_eq_self φ
  right_inv f := by exact freeOperatedLift_comp_incl k Ω R X nOp f

@[simp, grind =]
lemma freeOperatedLiftEquiv_apply (nOp : Ω → N →ₗ[k] N)
    (φ : LeftMRBHom R (freeOperatedOp k Ω R X) nOp) (x : X) :
    freeOperatedLiftEquiv k Ω R X nOp φ x = φ (freeOperatedIncl k Ω R X x) := rfl

@[simp, grind =]
lemma freeOperatedLiftEquiv_symm_apply (nOp : Ω → N →ₗ[k] N) (f : X → N) :
    (freeOperatedLiftEquiv k Ω R X nOp).symm f = freeOperatedLift k Ω R X nOp f := rfl

/-- $(M_R(X), \mathfrak{m}'_\Omega)$ equipped with $j_X$ satisfies the universal property of the
free left $\Omega$-operated $R$-module on $X$. -/
theorem isFreeLeftOperatedModule_freeOperatedModule :
    IsFreeLeftOperatedModule.{w} k R (freeOperatedOp k Ω R X) (freeOperatedIncl k Ω R X) := by
  intro M _ _ _ _ mOp f
  refine ⟨freeOperatedLift k Ω R X mOp f, freeOperatedLift_incl k Ω R X mOp f, ?_⟩
  intro ψ hψ
  exact freeOperated_hom_ext fun x ↦ (hψ x).trans (freeOperatedLift_incl k Ω R X mOp f x).symm

end FreeOperatedLiftAPI

/-! ### Operator-invariant submodule generation and free left $(R, P_\Omega)$-modules -/

section SpanLeftMRBSubmodule

variable (R : Type*) {k Ω M : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module R M]

/-- The smallest left $\Omega$-operated $R$-submodule of $M$ containing a subset $s \subseteq M$. -/
def spanLeftMRBSubmodule (mOp : Ω → M →ₗ[k] M) (s : Set M) : Submodule R M :=
  sInf {J : Submodule R M | s ⊆ J ∧ IsLeftMRBSubmodule mOp J}

lemma spanLeftMRBSubmodule_def (mOp : Ω → M →ₗ[k] M) (s : Set M) :
    spanLeftMRBSubmodule R mOp s = sInf {J : Submodule R M | s ⊆ J ∧ IsLeftMRBSubmodule mOp J} :=
  rfl

/-- Every element of $s$ belongs to `spanLeftMRBSubmodule R mOp s`. -/
theorem subset_spanLeftMRBSubmodule (mOp : Ω → M →ₗ[k] M) (s : Set M) :
    s ⊆ spanLeftMRBSubmodule R mOp s :=
  fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hJ ↦ hJ.1 hx

/-- `spanLeftMRBSubmodule R mOp s` is invariant under the operator family `mOp`. -/
theorem isLeftMRBSubmodule_spanLeftMRBSubmodule (mOp : Ω → M →ₗ[k] M) (s : Set M) :
    IsLeftMRBSubmodule mOp (spanLeftMRBSubmodule R mOp s) := by
  rw [isLeftMRBSubmodule_iff]
  intro ω x hx
  exact Submodule.mem_sInf.mpr fun J hJ ↦ hJ.2 ω x (Submodule.mem_sInf.mp hx J hJ)

variable {R} in
/-- Minimality of `spanLeftMRBSubmodule R mOp s` among operator-invariant $R$-submodules containing
$s$. -/
theorem spanLeftMRBSubmodule_le {mOp : Ω → M →ₗ[k] M} {s : Set M} {J : Submodule R M}
    (hs : s ⊆ J) (hJ : IsLeftMRBSubmodule mOp J) :
    spanLeftMRBSubmodule R mOp s ≤ J :=
  sInf_le ⟨hs, hJ⟩

/-- Monotonicity of `spanLeftMRBSubmodule R mOp` with respect to set inclusion. -/
theorem spanLeftMRBSubmodule_mono (mOp : Ω → M →ₗ[k] M) {s t : Set M} (hst : s ⊆ t) :
    spanLeftMRBSubmodule R mOp s ≤ spanLeftMRBSubmodule R mOp t :=
  spanLeftMRBSubmodule_le (hst.trans (subset_spanLeftMRBSubmodule R mOp t))
    (isLeftMRBSubmodule_spanLeftMRBSubmodule R mOp t)

/-- The ordinary $R$-submodule span is contained in `spanLeftMRBSubmodule R mOp s`. -/
theorem span_le_spanLeftMRBSubmodule (mOp : Ω → M →ₗ[k] M) (s : Set M) :
    Submodule.span R s ≤ spanLeftMRBSubmodule R mOp s :=
  Submodule.span_le.mpr (subset_spanLeftMRBSubmodule R mOp s)

variable {R} in
@[grind =]
theorem spanLeftMRBSubmodule_eq_of_isLeftMRBSubmodule {mOp : Ω → M →ₗ[k] M} (J : Submodule R M)
    (hJ : IsLeftMRBSubmodule mOp J) :
    spanLeftMRBSubmodule R mOp (J : Set M) = J :=
  le_antisymm (spanLeftMRBSubmodule_le Set.Subset.rfl hJ) (subset_spanLeftMRBSubmodule R mOp J)

end SpanLeftMRBSubmodule

section FreeLeftMRBUniversal

universe w u₁ u₂ u₃ u₄ u₅

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {X : Type u₄} [CommRing k] [Ring R] [Algebra k R]

/-- A left $(R, P_\Omega)$-module $(F, p_{\mathrm{op}})$ equipped with a generator map $j : X \to F$
is free on $X$ (with respect to test modules in `Type w`) if it satisfies the left
$(R, P_\Omega)$-module identity and for every left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ in
`Type w` and every map $\varphi : X \to M$, there exists a unique homomorphism $\psi : F \to M$ of
left $(R, P_\Omega)$-modules such that $\psi(j(x)) = \varphi(x)$ for all $x \in X$. -/
def IsFreeLeftMRBModule {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) : Prop :=
  IsLeftMRBModule wt P pOp ∧
    ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
      ∀ φ : X → M, ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x

lemma isFreeLeftMRBModule_def {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) :
    IsFreeLeftMRBModule.{w} wt P pOp j =
      (IsLeftMRBModule wt P pOp ∧
        ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
          ∀ φ : X → M, ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x) := rfl

@[simp, grind =]
lemma isFreeLeftMRBModule_iff {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) :
    IsFreeLeftMRBModule.{w} wt P pOp j ↔
      IsLeftMRBModule wt P pOp ∧
        ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
          ∀ φ : X → M, ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x := Iff.rfl

theorem IsFreeLeftMRBModule.isLeftMRBModule {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {pOp : Ω → F →ₗ[k] F} {j : X → F}
    (hF : IsFreeLeftMRBModule.{w} wt P pOp j) : IsLeftMRBModule wt P pOp :=
  hF.1

/-- Canonical isomorphism between any two free left $(R, P_\Omega)$-modules on $X$ in the same
universe. -/
noncomputable def IsFreeLeftMRBModule.leftMRBEquiv {F₁ F₂ : Type w}
    [AddCommGroup F₁] [Module k F₁] [Module R F₁] [IsScalarTower k R F₁]
    [AddCommGroup F₂] [Module k F₂] [Module R F₂] [IsScalarTower k R F₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {pOp₁ : Ω → F₁ →ₗ[k] F₁} {j₁ : X → F₁} {pOp₂ : Ω → F₂ →ₗ[k] F₂} {j₂ : X → F₂}
    (h₁ : IsFreeLeftMRBModule.{w} wt P pOp₁ j₁) (h₂ : IsFreeLeftMRBModule.{w} wt P pOp₂ j₂) :
    LeftMRBEquiv R pOp₁ pOp₂ :=
  let ψ₁₂ := (h₁.2 pOp₂ h₂.1 j₂).choose
  let ψ₂₁ := (h₂.2 pOp₁ h₁.1 j₁).choose
  { toFun := ψ₁₂
    invFun := ψ₂₁
    map_add' := by intro x y; exact map_add ψ₁₂ x y
    map_smul' := by intro r x; exact map_smul ψ₁₂ r x
    left_inv := by
      have hcomp : ψ₂₁.comp ψ₁₂ = LeftMRBHom.id R pOp₁ :=
        (h₁.2 pOp₁ h₁.1 j₁).unique
          (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₁.2 pOp₂ h₂.1 j₂).choose_spec.1 x,
            (h₂.2 pOp₁ h₁.1 j₁).choose_spec.1 x]) (fun _ ↦ rfl)
      intro m; exact DFunLike.congr_fun hcomp m
    right_inv := by
      have hcomp : ψ₁₂.comp ψ₂₁ = LeftMRBHom.id R pOp₂ :=
        (h₂.2 pOp₂ h₂.1 j₂).unique
          (fun x ↦ by rw [LeftMRBHom.comp_apply, (h₂.2 pOp₁ h₁.1 j₁).choose_spec.1 x,
            (h₁.2 pOp₂ h₂.1 j₂).choose_spec.1 x]) (fun _ ↦ rfl)
      intro m; exact DFunLike.congr_fun hcomp m
    map_op' := by intro ω m; exact ψ₁₂.map_op ω m }

theorem IsFreeLeftMRBModule.leftMRBEquiv_incl {F₁ F₂ : Type w}
    [AddCommGroup F₁] [Module k F₁] [Module R F₁] [IsScalarTower k R F₁]
    [AddCommGroup F₂] [Module k F₂] [Module R F₂] [IsScalarTower k R F₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {pOp₁ : Ω → F₁ →ₗ[k] F₁} {j₁ : X → F₁} {pOp₂ : Ω → F₂ →ₗ[k] F₂} {j₂ : X → F₂}
    (h₁ : IsFreeLeftMRBModule.{w} wt P pOp₁ j₁) (h₂ : IsFreeLeftMRBModule.{w} wt P pOp₂ j₂)
    (x : X) : h₁.leftMRBEquiv h₂ (j₁ x) = j₂ x :=
  (h₁.2 pOp₂ h₂.1 j₂).choose_spec.1 x

end FreeLeftMRBUniversal

/-! ### Construction of the free left $(R, P_\Omega)$-module $M_R(X) / I_X$ -/

section FreeLeftMRBConstruction

universe w u₁ u₂ u₃ u₄

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- Generating relation set of left multiple Rota–Baxter relations inside $M_R(X)$:
$P_\alpha(r) \mathfrak{m}'_\beta(a) - \mathfrak{m}'_\alpha(r \mathfrak{m}'_\beta(a))
- \mathfrak{m}'_\beta(P_\alpha(r) a) - \mathrm{wt}_\beta \mathfrak{m}'_\alpha(r a)
- \mathrm{wt}_\alpha \mathfrak{m}'_\beta(r a)$. -/
def freeLeftMRBRelSet (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    Set (FreeOperatedModule k Ω R X) :=
  {u | ∃ (α β : Ω) (r : R) (a : FreeOperatedModule k Ω R X),
    u = P α r • freeOperatedOp k Ω R X β a -
      freeOperatedOp k Ω R X α (r • freeOperatedOp k Ω R X β a) -
      freeOperatedOp k Ω R X β (P α r • a) -
      wt β • freeOperatedOp k Ω R X α (r • a) -
      wt α • freeOperatedOp k Ω R X β (r • a)}

/-- Operator-invariant $R$-submodule $I_X \subseteq M_R(X)$ generated by `freeLeftMRBRelSet`. -/
noncomputable def freeLeftMRBRelSubmodule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    Submodule R (FreeOperatedModule k Ω R X) :=
  spanLeftMRBSubmodule R (freeOperatedOp k Ω R X) (freeLeftMRBRelSet wt P X)

/-- `freeLeftMRBRelSubmodule` is invariant under `freeOperatedOp`. -/
theorem isLeftMRBSubmodule_freeLeftMRBRelSubmodule (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (X : Type u₄) :
    IsLeftMRBSubmodule (freeOperatedOp k Ω R X) (freeLeftMRBRelSubmodule wt P X) :=
  isLeftMRBSubmodule_spanLeftMRBSubmodule R (freeOperatedOp k Ω R X) (freeLeftMRBRelSet wt P X)

/-- The free left $(R, P_\Omega)$-module $M_R(X) / I_X$ on a type $X$, carrying its quotient
`AddCommGroup`, `Module k`, `Module R`, and `IsScalarTower k R` instances. -/
abbrev FreeLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    Type (max u₃ (max (max u₄ u₁) (max u₂ u₃))) :=
  FreeOperatedModule k Ω R X ⧸ freeLeftMRBRelSubmodule wt P X

/-- Induced $k$-linear operator family $\overline{\mathfrak{m}}'_\Omega$ on
$M_R(X) / I_X$ (`FreeLeftMRBModule wt P X`). -/
noncomputable def freeLeftMRBOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    Ω → FreeLeftMRBModule wt P X →ₗ[k] FreeLeftMRBModule wt P X :=
  quotientLeftOp (freeOperatedOp k Ω R X) (freeLeftMRBRelSubmodule wt P X)
    (isLeftMRBSubmodule_freeLeftMRBRelSubmodule wt P X)

/-- Canonical quotient morphism $\pi : M_R(X) \to M_R(X) / I_X$ as a bundled `LeftMRBHom`. -/
noncomputable def freeLeftMRBQuotientMk (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    LeftMRBHom R (freeOperatedOp k Ω R X) (freeLeftMRBOp wt P X) :=
  quotientMkLeftMRBHom (freeOperatedOp k Ω R X) (freeLeftMRBRelSubmodule wt P X)
    (isLeftMRBSubmodule_freeLeftMRBRelSubmodule wt P X)

@[simp, grind =]
lemma freeLeftMRBOp_mk (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) (ω : Ω)
    (a : FreeOperatedModule k Ω R X) :
    freeLeftMRBOp wt P X ω (freeLeftMRBQuotientMk wt P X a) =
      freeLeftMRBQuotientMk wt P X (freeOperatedOp k Ω R X ω a) := rfl

/-- Natural generator map $j = \pi \circ j_X : X \to M_R(X) / I_X$. -/
noncomputable def freeLeftMRBIncl (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) (x : X) :
    FreeLeftMRBModule wt P X :=
  freeLeftMRBQuotientMk wt P X (freeOperatedIncl k Ω R X x)

lemma freeLeftMRBIncl_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) (x : X) :
    freeLeftMRBIncl wt P X x = freeLeftMRBQuotientMk wt P X (freeOperatedIncl k Ω R X x) := rfl

/-- $(M_R(X) / I_X, \overline{\mathfrak{m}}'_\Omega)$ is a left $(R, P_\Omega)$-module of pair
weight $(\mathrm{wt}, \mathrm{wt})$. -/
theorem isLeftMRBModule_freeLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    IsLeftMRBModule wt P (freeLeftMRBOp wt P X) := by
  rw [isLeftMRBModule_iff]
  intro α β r q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (P α r • freeOperatedOp k Ω R X β a) =
      Submodule.Quotient.mk
        (freeOperatedOp k Ω R X α (r • freeOperatedOp k Ω R X β a) +
          freeOperatedOp k Ω R X β (P α r • a) +
          wt β • freeOperatedOp k Ω R X α (r • a) +
          wt α • freeOperatedOp k Ω R X β (r • a))
    rw [Submodule.Quotient.eq]
    have hmem : P α r • freeOperatedOp k Ω R X β a -
        freeOperatedOp k Ω R X α (r • freeOperatedOp k Ω R X β a) -
        freeOperatedOp k Ω R X β (P α r • a) -
        wt β • freeOperatedOp k Ω R X α (r • a) -
        wt α • freeOperatedOp k Ω R X β (r • a) ∈ freeLeftMRBRelSubmodule wt P X :=
      subset_spanLeftMRBSubmodule R _ _ ⟨α, β, r, a, rfl⟩
    convert hmem using 1; abel

/-- Structural induction principle on `FreeLeftMRBModule wt P X`. -/
theorem freeLeftMRBModule_induction_on {wt : Ω → k} {P : Ω → R →ₗ[k] R} {X : Type u₄}
    {motive : FreeLeftMRBModule wt P X → Prop}
    (zero : motive 0) (incl : ∀ x : X, motive (freeLeftMRBIncl wt P X x))
    (smul : ∀ (r : R) {q}, motive q → motive (r • q))
    (op : ∀ (ω : Ω) {q}, motive q → motive (freeLeftMRBOp wt P X ω q))
    (add : ∀ {q₁ q₂}, motive q₁ → motive q₂ → motive (q₁ + q₂))
    (q : FreeLeftMRBModule wt P X) : motive q := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change motive (freeLeftMRBQuotientMk wt P X a)
    induction a using freeOperatedModule_induction_on with
    | zero => rw [map_zero]; exact zero
    | incl x => exact incl x
    | smul r ha => rw [map_smul]; exact smul r ha
    | op ω ha => rw [← freeLeftMRBOp_mk]; exact op ω ha
    | add ha₁ ha₂ => rw [map_add]; exact add ha₁ ha₂

section FreeLeftMRBLiftAPI

variable {X : Type u₄} {wt : Ω → k} {P : Ω → R →ₗ[k] R}
  {M : Type w} [AddCommGroup M] [Module k M] [Module R M] {mOp : Ω → M →ₗ[k] M}

/-- Two bundled left $(R, P_\Omega)$-module homomorphisms out of `FreeLeftMRBModule wt P X` are
equal if they agree on `freeLeftMRBIncl wt P X`. -/
theorem freeLeftMRB_hom_ext {ψ₁ ψ₂ : LeftMRBHom R (freeLeftMRBOp wt P X) mOp}
    (h : ∀ x : X, ψ₁ (freeLeftMRBIncl wt P X x) = ψ₂ (freeLeftMRBIncl wt P X x)) :
    ψ₁ = ψ₂ := by
  ext q
  induction q using freeLeftMRBModule_induction_on with
  | zero => simp
  | incl x => exact h x
  | smul r hq => rw [map_smul, map_smul, hq]
  | op ω hq => rw [ψ₁.map_op, ψ₂.map_op, hq]
  | add hq₁ hq₂ => rw [map_add, map_add, hq₁, hq₂]

variable [IsScalarTower k R M]

/-- The relation submodule `freeLeftMRBRelSubmodule wt P X` is annihilated by the universal lift
into any left $(R, P_\Omega)$-module. -/
theorem freeLeftMRBRelSubmodule_le_ker_lift (hM : IsLeftMRBModule wt P mOp) (φ : X → M) :
    freeLeftMRBRelSubmodule wt P X ≤ (freeOperatedLift k Ω R X mOp φ).ker := by
  apply spanLeftMRBSubmodule_le _ (freeOperatedLift k Ω R X mOp φ).isLeftMRBSubmodule_ker
  rintro u ⟨α, β, r, a, rfl⟩
  let Φ := freeOperatedLift k Ω R X mOp φ
  change Φ (P α r • freeOperatedOp k Ω R X β a -
    freeOperatedOp k Ω R X α (r • freeOperatedOp k Ω R X β a) -
    freeOperatedOp k Ω R X β (P α r • a) -
    wt β • freeOperatedOp k Ω R X α (r • a) -
    wt α • freeOperatedOp k Ω R X β (r • a)) = 0
  simp only [map_sub, map_smul, Φ.map_smul_of_tower, Φ.map_op]
  rw [hM.smul_op α β r (Φ a)]; abel

/-- Universal lift $\widetilde{\varphi} : M_R(X) / I_X \to M$ extending any set map
$\varphi : X \to M$ into a left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$. -/
noncomputable def freeLeftMRBLift (hM : IsLeftMRBModule wt P mOp) (φ : X → M) :
    LeftMRBHom R (freeLeftMRBOp wt P X) mOp :=
  quotientLiftLeftMRBHom (freeLeftMRBRelSubmodule wt P X)
    (isLeftMRBSubmodule_freeLeftMRBRelSubmodule wt P X)
    (freeOperatedLift k Ω R X mOp φ) (freeLeftMRBRelSubmodule_le_ker_lift hM φ)

@[simp, grind =]
lemma freeLeftMRBLift_mk (hM : IsLeftMRBModule wt P mOp) (φ : X → M)
    (a : FreeOperatedModule k Ω R X) :
    freeLeftMRBLift hM φ (freeLeftMRBQuotientMk wt P X a) =
      freeOperatedLift k Ω R X mOp φ a := rfl

@[simp, grind =]
lemma freeLeftMRBLift_incl (hM : IsLeftMRBModule wt P mOp) (φ : X → M) (x : X) :
    freeLeftMRBLift hM φ (freeLeftMRBIncl wt P X x) = φ x :=
  freeOperatedLift_incl k Ω R X mOp φ x

@[simp, grind =]
theorem freeLeftMRBLift_comp_quotientMk (hM : IsLeftMRBModule wt P mOp) (φ : X → M) :
    (freeLeftMRBLift hM φ).comp (freeLeftMRBQuotientMk wt P X) =
      freeOperatedLift k Ω R X mOp φ :=
  LeftMRBHom.ext fun _ ↦ rfl

theorem freeLeftMRBLift_eq_self (hM : IsLeftMRBModule wt P mOp)
    (ψ : LeftMRBHom R (freeLeftMRBOp wt P X) mOp) :
    freeLeftMRBLift hM (fun x ↦ ψ (freeLeftMRBIncl wt P X x)) = ψ :=
  freeLeftMRB_hom_ext fun x ↦ freeLeftMRBLift_incl hM _ x

/-- Universal bijection $\mathrm{Hom}_{(R, P_\Omega)}(M_R(X) / I_X, M) \simeq (X \to M)$ for any
left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$. -/
noncomputable def freeLeftMRBLiftEquiv (hM : IsLeftMRBModule wt P mOp) :
    LeftMRBHom R (freeLeftMRBOp wt P X) mOp ≃ (X → M) where
  toFun ψ x := ψ (freeLeftMRBIncl wt P X x)
  invFun φ := freeLeftMRBLift hM φ
  left_inv ψ := by exact freeLeftMRBLift_eq_self hM ψ
  right_inv φ := by exact funext (freeLeftMRBLift_incl hM φ)

@[simp, grind =]
lemma freeLeftMRBLiftEquiv_apply (hM : IsLeftMRBModule wt P mOp)
    (ψ : LeftMRBHom R (freeLeftMRBOp wt P X) mOp) (x : X) :
    freeLeftMRBLiftEquiv hM ψ x = ψ (freeLeftMRBIncl wt P X x) := rfl

@[simp, grind =]
lemma freeLeftMRBLiftEquiv_symm_apply (hM : IsLeftMRBModule wt P mOp) (φ : X → M) :
    (freeLeftMRBLiftEquiv hM).symm φ = freeLeftMRBLift hM φ := rfl

end FreeLeftMRBLiftAPI

/-- $(M_R(X) / I_X, \overline{\mathfrak{m}}'_\Omega)$ equipped with $j = \pi \circ j_X$ is the free
left $(R, P_\Omega)$-module on $X$. -/
theorem isFreeLeftMRBModule_freeLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄) :
    IsFreeLeftMRBModule.{w} wt P (freeLeftMRBOp wt P X) (freeLeftMRBIncl wt P X) := by
  refine ⟨isLeftMRBModule_freeLeftMRBModule wt P X, ?_⟩
  intro M _ _ _ _ mOp hM φ
  refine ⟨freeLeftMRBLift hM φ, freeLeftMRBLift_incl hM φ, ?_⟩
  intro ψ hψ
  exact freeLeftMRB_hom_ext fun x ↦ (hψ x).trans (freeLeftMRBLift_incl hM φ x).symm

end FreeLeftMRBConstruction

/-! ### Quotient presentations and finitely generated left $(R, P_\Omega)$-modules -/

section QuotientPresentations

universe u₁ u₂ u₃ u₄

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M : Type u₄}
  [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}

/-- Canonical counit presentation morphism $M_R(M) / I_M \to M$ extending $\mathrm{id}_M$. -/
noncomputable def freeLeftMRBCounit (hM : IsLeftMRBModule wt P mOp) :
    LeftMRBHom R (freeLeftMRBOp wt P M) mOp :=
  freeLeftMRBLift hM id

@[simp, grind =]
lemma freeLeftMRBCounit_incl (hM : IsLeftMRBModule wt P mOp) (m : M) :
    freeLeftMRBCounit hM (freeLeftMRBIncl wt P M m) = m :=
  freeLeftMRBLift_incl hM id m

/-- The canonical counit homomorphism `freeLeftMRBCounit` is surjective. -/
theorem freeLeftMRBCounit_surjective (hM : IsLeftMRBModule wt P mOp) :
    Function.Surjective (freeLeftMRBCounit hM) :=
  fun m ↦ ⟨freeLeftMRBIncl wt P M m, freeLeftMRBCounit_incl hM m⟩

/-- Every left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ is isomorphic via a bundled
`LeftMRBEquiv` to the quotient of the free left $(R, P_\Omega)$-module on $M$ by the kernel of
`freeLeftMRBCounit`. -/
noncomputable def freeLeftMRBCounitQuotientEquiv (hM : IsLeftMRBModule wt P mOp) :
    LeftMRBEquiv R
      (quotientLeftOp (freeLeftMRBOp wt P M) (freeLeftMRBCounit hM).ker
        (freeLeftMRBCounit hM).isLeftMRBSubmodule_ker) mOp :=
  quotientKerLeftMRBEquivOfSurjective (freeLeftMRBCounit hM) (freeLeftMRBCounit_surjective hM)

@[simp, grind =]
lemma freeLeftMRBCounitQuotientEquiv_mk (hM : IsLeftMRBModule wt P mOp)
    (q : FreeLeftMRBModule wt P M) :
    freeLeftMRBCounitQuotientEquiv hM (Submodule.Quotient.mk q) = freeLeftMRBCounit hM q := rfl

/-- Existential formulation: every left $(R, P_\Omega)$-module is isomorphic to a quotient of a
free left $(R, P_\Omega)$-module by an operator-invariant submodule. -/
theorem IsLeftMRBModule.exists_quotient_freeLeftMRBModule_equiv (hM : IsLeftMRBModule wt P mOp) :
    ∃ (X : Type u₄) (K : Submodule R (FreeLeftMRBModule wt P X))
      (hK : IsLeftMRBSubmodule (freeLeftMRBOp wt P X) K),
      Nonempty (LeftMRBEquiv R (quotientLeftOp (freeLeftMRBOp wt P X) K hK) mOp) :=
  ⟨M, (freeLeftMRBCounit hM).ker, (freeLeftMRBCounit hM).isLeftMRBSubmodule_ker,
    ⟨freeLeftMRBCounitQuotientEquiv hM⟩⟩

end QuotientPresentations

section FinitelyGeneratedLeftMRB

universe u₁ u₂ u₃ u₄

/-- A left $\Omega$-operated $R$-module $(M, m_{\mathrm{op}})$ is finitely generated if there
exists a finite subset $s \subseteq M$ whose generated operator-invariant $R$-submodule equals
$\top$. -/
def IsFGLeftMRBModule (R : Type*) {k Ω M : Type*} [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] (mOp : Ω → M →ₗ[k] M) : Prop :=
  ∃ s : Finset M, spanLeftMRBSubmodule R mOp (s : Set M) = ⊤

lemma isFGLeftMRBModule_def (R : Type*) {k Ω M : Type*} [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] (mOp : Ω → M →ₗ[k] M) :
    IsFGLeftMRBModule R mOp = (∃ s : Finset M, spanLeftMRBSubmodule R mOp (s : Set M) = ⊤) := rfl

@[simp, grind =]
lemma isFGLeftMRBModule_iff (R : Type*) {k Ω M : Type*} [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] (mOp : Ω → M →ₗ[k] M) :
    IsFGLeftMRBModule R mOp ↔ ∃ s : Finset M, spanLeftMRBSubmodule R mOp (s : Set M) = ⊤ :=
  Iff.rfl

/-- Every finitely generated left $R$-module is a finitely generated left $\Omega$-operated
$R$-module for any operator family `mOp`. -/
theorem isFGLeftMRBModule_of_moduleFinite {k Ω R M : Type*} [CommRing k] [Ring R]
    [AddCommGroup M] [Module k M] [Module R M] (mOp : Ω → M →ₗ[k] M)
    (hfin : Module.Finite R M) : IsFGLeftMRBModule R mOp := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  exact ⟨s, top_unique (hs ▸ span_le_spanLeftMRBSubmodule R mOp (s : Set M))⟩

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {M : Type u₄}
  [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

/-- The free left $(R, P_\Omega)$-module on any finite type $X$ is finitely generated as a left
$(R, P_\Omega)$-module. -/
theorem isFGLeftMRBModule_freeLeftMRBModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (X : Type u₄)
    [Finite X] : IsFGLeftMRBModule R (freeLeftMRBOp wt P X) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨Finset.univ.image (freeLeftMRBIncl wt P X), ?_⟩
  rw [eq_top_iff]; rintro q -
  induction q using freeLeftMRBModule_induction_on with
  | zero => exact Submodule.zero_mem _
  | incl x =>
    exact subset_spanLeftMRBSubmodule R _ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  | smul r hq => exact Submodule.smul_mem _ r hq
  | op ω hq => exact isLeftMRBSubmodule_spanLeftMRBSubmodule R _ _ ω _ hq
  | add hq₁ hq₂ => exact Submodule.add_mem _ hq₁ hq₂

/-- Presentation homomorphism from the free left $(R, P_\Omega)$-module on a finite subset
$s \subseteq M$ to $(M, m_{\mathrm{op}})$. -/
noncomputable def freeLeftMRBGenHom {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) (s : Finset M) :
    LeftMRBHom R (freeLeftMRBOp wt P s) mOp :=
  freeLeftMRBLift hM (Subtype.val : s → M)

/-- When `s` generates `(M, mOp)` as a left $(R, P_\Omega)$-module, `freeLeftMRBGenHom hM s` is
surjective. -/
theorem freeLeftMRBGenHom_surjective {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsLeftMRBModule wt P mOp) {s : Finset M}
    (hs : spanLeftMRBSubmodule R mOp (s : Set M) = ⊤) :
    Function.Surjective (freeLeftMRBGenHom hM s) := by
  have htop : (freeLeftMRBGenHom hM s).range = ⊤ := by
    apply top_unique; rw [← hs]
    refine spanLeftMRBSubmodule_le ?_ (freeLeftMRBGenHom hM s).isLeftMRBSubmodule_range
    intro m hm
    exact ⟨freeLeftMRBIncl wt P s ⟨m, hm⟩, freeLeftMRBLift_incl hM Subtype.val ⟨m, hm⟩⟩
  intro m
  have hm : m ∈ (freeLeftMRBGenHom hM s).range := by rw [htop]; trivial
  exact hm

/-- Explicit isomorphism between a left $(R, P_\Omega)$-module generated by a `Finset` $s$ and a
quotient of the finitely generated free left $(R, P_\Omega)$-module `FreeLeftMRBModule wt P s`. -/
noncomputable def freeLeftMRBGenQuotientEquiv {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) {s : Finset M}
    (hs : spanLeftMRBSubmodule R mOp (s : Set M) = ⊤) :
    LeftMRBEquiv R
      (quotientLeftOp (freeLeftMRBOp wt P s) (freeLeftMRBGenHom hM s).ker
        (freeLeftMRBGenHom hM s).isLeftMRBSubmodule_ker) mOp :=
  quotientKerLeftMRBEquivOfSurjective (freeLeftMRBGenHom hM s) (freeLeftMRBGenHom_surjective hM hs)

/-- Every finitely generated left $(R, P_\Omega)$-module is isomorphic via a `LeftMRBEquiv` to a
quotient of the finitely generated free left $(R, P_\Omega)$-module on a finite type $X$. -/
theorem IsFGLeftMRBModule.exists_quotient_freeLeftMRBModule_equiv {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hM : IsLeftMRBModule wt P mOp) (hfg : IsFGLeftMRBModule R mOp) :
    ∃ (X : Type u₄) (_ : Fintype X) (K : Submodule R (FreeLeftMRBModule wt P X))
      (hK : IsLeftMRBSubmodule (freeLeftMRBOp wt P X) K),
      IsFGLeftMRBModule R (freeLeftMRBOp wt P X) ∧
        Nonempty (LeftMRBEquiv R (quotientLeftOp (freeLeftMRBOp wt P X) K hK) mOp) := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨s, inferInstance, (freeLeftMRBGenHom hM s).ker,
    (freeLeftMRBGenHom hM s).isLeftMRBSubmodule_ker,
    isFGLeftMRBModule_freeLeftMRBModule wt P s, ⟨freeLeftMRBGenQuotientEquiv hM hs⟩⟩

end FinitelyGeneratedLeftMRB

/-! ### Module constants and restricted free left $(R, P_\Omega)$-modules -/

section ModuleConstants

variable {k Ω R M N : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M]
  [AddCommGroup N] [Module k N] [Module R N]

/-- Set $MC(M) = \{m \in M \mid \forall \omega \in \Omega, \forall r \in R,\
m_{\mathrm{op},\omega}(r m) = P_\omega(r) m\}$ of module constants of $(M, m_{\mathrm{op}})$
relative to $P$. -/
def moduleConstants (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Set M :=
  {m : M | ∀ (ω : Ω) (r : R), mOp ω (r • m) = P ω r • m}

lemma moduleConstants_def (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    moduleConstants P mOp = {m : M | ∀ (ω : Ω) (r : R), mOp ω (r • m) = P ω r • m} := rfl

@[simp, grind =]
lemma mem_moduleConstants_iff {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} {m : M} :
    m ∈ moduleConstants P mOp ↔ ∀ (ω : Ω) (r : R), mOp ω (r • m) = P ω r • m := Iff.rfl

/-- The multiplicative identity $1_R \in R$ is always a module constant of $(R, P_\Omega)$ over
itself. -/
theorem one_mem_moduleConstants_self (P : Ω → R →ₗ[k] R) : (1 : R) ∈ moduleConstants P P := by
  intro ω r; simp [smul_eq_mul]

/-- Every bundled `LeftMRBHom` maps module constants to module constants. -/
theorem LeftMRBHom.map_mem_moduleConstants {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (f : LeftMRBHom R mOp nOp) {m : M} (hm : m ∈ moduleConstants P mOp) :
    f m ∈ moduleConstants P nOp := by
  rw [mem_moduleConstants_iff] at hm ⊢
  intro ω r; rw [← map_smul f r m, ← f.map_op ω (r • m), hm ω r, map_smul]

/-- Every bundled `LeftMRBEquiv` preserves and reflects membership in `moduleConstants`. -/
@[grind =]
theorem LeftMRBEquiv.mem_moduleConstants_iff {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (e : LeftMRBEquiv R mOp nOp) {m : M} :
    e m ∈ moduleConstants P nOp ↔ m ∈ moduleConstants P mOp :=
  ⟨fun hm ↦ by simpa using e.symm.toLeftMRBHom.map_mem_moduleConstants hm,
    e.toLeftMRBHom.map_mem_moduleConstants⟩

/-- $k$-submodule structure on the module constants $MC(M) \subseteq M$ when $M$ forms a scalar
tower over $k$ and $R$. -/
def moduleConstantsSubmodule [IsScalarTower k R M]
    (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Submodule k M where
  carrier := moduleConstants P mOp
  zero_mem' := by intro ω r; simp
  add_mem' := by intro a b ha hb ω r; rw [smul_add, map_add, ha ω r, hb ω r, smul_add]
  smul_mem' := by
    intro c a ha ω r
    have hcomm : ∀ (s : R) (x : M), c • (s • x) = s • (c • x) := fun s x ↦ by
      rw [← IsScalarTower.algebraMap_smul R c, ← mul_smul, Algebra.commutes, mul_smul,
        IsScalarTower.algebraMap_smul]
    rw [← hcomm r a, map_smul, ha ω r, hcomm (P ω r) a]

@[simp, grind =]
lemma coe_moduleConstantsSubmodule [IsScalarTower k R M]
    (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    (moduleConstantsSubmodule P mOp : Set M) = moduleConstants P mOp := rfl

@[simp, grind =]
lemma mem_moduleConstantsSubmodule_iff [IsScalarTower k R M]
    {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} {m : M} :
    m ∈ moduleConstantsSubmodule P mOp ↔ m ∈ moduleConstants P mOp := Iff.rfl

end ModuleConstants

section RestrictedFreeUniversal

universe w u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} {X : Type u₄} [CommRing k] [Ring R] [Algebra k R]

/-- A left $(R, P_\Omega)$-module $(F, p_{\mathrm{op}})$ equipped with a generator map $j : X \to F$
is the restricted free left $(R, P_\Omega)$-module on $X$ (with respect to test modules in
`Type w`) if for every left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ in `Type w` and every map
$\varphi : X \to M$ whose image lies in $MC(M)$, there exists a unique homomorphism
$\psi : F \to M$ of left $(R, P_\Omega)$-modules such that $\psi(j(x)) = \varphi(x)$ for all
$x \in X$. -/
def IsRestrictedFreeLeftMRBModule {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) : Prop :=
  IsLeftMRBModule wt P pOp ∧
    ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
      ∀ φ : X → M, Set.range φ ⊆ moduleConstants P mOp →
      ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x

lemma isRestrictedFreeLeftMRBModule_def {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) :
    IsRestrictedFreeLeftMRBModule.{w} wt P pOp j =
      (IsLeftMRBModule wt P pOp ∧
        ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
          ∀ φ : X → M, Set.range φ ⊆ moduleConstants P mOp →
          ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x) := rfl

@[simp, grind =]
lemma isRestrictedFreeLeftMRBModule_iff {F : Type u₅} [AddCommGroup F] [Module k F] [Module R F]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (pOp : Ω → F →ₗ[k] F) (j : X → F) :
    IsRestrictedFreeLeftMRBModule.{w} wt P pOp j ↔
      IsLeftMRBModule wt P pOp ∧
        ∀ {M : Type w} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
          (mOp : Ω → M →ₗ[k] M), IsLeftMRBModule wt P mOp →
          ∀ φ : X → M, Set.range φ ⊆ moduleConstants P mOp →
          ∃! ψ : LeftMRBHom R pOp mOp, ∀ x : X, ψ (j x) = φ x := Iff.rfl

theorem IsRestrictedFreeLeftMRBModule.isLeftMRBModule {F : Type u₅} [AddCommGroup F] [Module k F]
    [Module R F] {wt : Ω → k} {P : Ω → R →ₗ[k] R} {pOp : Ω → F →ₗ[k] F}
    {j : X → F} (hF : IsRestrictedFreeLeftMRBModule.{w} wt P pOp j) : IsLeftMRBModule wt P pOp :=
  hF.1

/-- Transport of `IsRestrictedFreeLeftMRBModule` forward along a `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isRestrictedFreeLeftMRBModule {F₁ : Type u₅} {F₂ : Type u₆}
    [AddCommGroup F₁] [Module k F₁] [Module R F₁] [IsScalarTower k R F₁]
    [AddCommGroup F₂] [Module k F₂] [Module R F₂] [IsScalarTower k R F₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {pOp₁ : Ω → F₁ →ₗ[k] F₁} {pOp₂ : Ω → F₂ →ₗ[k] F₂}
    {j₁ : X → F₁} (e : LeftMRBEquiv R pOp₁ pOp₂)
    (hF₁ : IsRestrictedFreeLeftMRBModule.{w} wt P pOp₁ j₁) :
    IsRestrictedFreeLeftMRBModule.{w} wt P pOp₂ (fun x ↦ e (j₁ x)) := by
  refine ⟨e.isLeftMRBModule hF₁.1, ?_⟩
  intro M _ _ _ _ mOp hM φ hφ
  obtain ⟨ψ₁, hψ₁, huniq₁⟩ := hF₁.2 mOp hM φ hφ
  refine ⟨ψ₁.comp e.symm.toLeftMRBHom, fun x ↦ by simp [hψ₁ x], fun ψ₂ hψ₂ ↦ ?_⟩
  have heq : ψ₂.comp e.toLeftMRBHom = ψ₁ := huniq₁ (ψ₂.comp e.toLeftMRBHom) hψ₂
  ext y; simpa using DFunLike.congr_fun heq (e.symm y)

end RestrictedFreeUniversal

section RestrictedFreeConstruction

universe w u₁ u₂ u₃ u₄

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- Coordinatewise $k$-linear operator family $\widetilde{\mathfrak{p}}_\omega(\sum r_x x) =
\sum P_\omega(r_x) x$ on the free left $R$-module $X \to_0 R$. -/
noncomputable def restrictedFreeMRBOp (P : Ω → R →ₗ[k] R) (X : Type u₄) (ω : Ω) :
    (X →₀ R) →ₗ[k] (X →₀ R) :=
  Finsupp.mapRange.linearMap (P ω)

lemma restrictedFreeMRBOp_def (P : Ω → R →ₗ[k] R) (X : Type u₄) (ω : Ω) :
    restrictedFreeMRBOp P X ω = Finsupp.mapRange.linearMap (P ω) := rfl

@[simp, grind =]
lemma restrictedFreeMRBOp_apply (P : Ω → R →ₗ[k] R) (X : Type u₄) (ω : Ω) (f : X →₀ R) (x : X) :
    restrictedFreeMRBOp P X ω f x = P ω (f x) := rfl

@[simp, grind =]
lemma restrictedFreeMRBOp_single (P : Ω → R →ₗ[k] R) (X : Type u₄) (ω : Ω) (x : X) (r : R) :
    restrictedFreeMRBOp P X ω (Finsupp.single x r) = Finsupp.single x (P ω r) :=
  Finsupp.mapRange_single (hf := map_zero (P ω))

/-- Basis inclusion $j_X : X \to (X \to_0 R)$ sending $x \mapsto 1_R \cdot x$. -/
noncomputable def restrictedFreeMRBIncl (R : Type u₃) (X : Type u₄) [Zero R] [One R] (x : X) :
    X →₀ R :=
  Finsupp.single x 1

lemma restrictedFreeMRBIncl_def (R : Type u₃) (X : Type u₄) [Zero R] [One R] (x : X) :
    restrictedFreeMRBIncl R X x = Finsupp.single x 1 := rfl

@[simp, grind =]
lemma smul_restrictedFreeMRBIncl {X : Type u₄} (r : R) (x : X) :
    r • restrictedFreeMRBIncl R X x = Finsupp.single x r := by
  rw [restrictedFreeMRBIncl_def, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- When $(R, P_\Omega)$ is a multiple Rota–Baxter algebra of pair weight
$(\mathrm{wt}, \mathrm{wt})$, the free left $R$-module $X \to_0 R$ equipped with
`restrictedFreeMRBOp P X` is a left $(R, P_\Omega)$-module. -/
theorem IsMultipleRotaBaxterAlgebra.isLeftMRBModule_restrictedFree {wt : Ω → k}
    {P : Ω → R →ₗ[k] R} (hP : IsMultipleRotaBaxterAlgebra wt P) (X : Type u₄) :
    IsLeftMRBModule wt P (restrictedFreeMRBOp P X) := by
  rw [isLeftMRBModule_iff]
  intro α β r f; ext x
  simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
    restrictedFreeMRBOp_apply, smul_eq_mul]
  exact hP.map_mul_map α β r (f x)

/-- Every generator `restrictedFreeMRBIncl R X x` belongs to the module constants of
`(X →₀ R, restrictedFreeMRBOp P X)`. -/
theorem mem_moduleConstants_restrictedFreeMRBIncl (P : Ω → R →ₗ[k] R) (X : Type u₄) (x : X) :
    restrictedFreeMRBIncl R X x ∈ moduleConstants P (restrictedFreeMRBOp P X) := by
  rw [mem_moduleConstants_iff]
  intro ω r; rw [smul_restrictedFreeMRBIncl, restrictedFreeMRBOp_single, smul_restrictedFreeMRBIncl]

section RestrictedFreeLiftAPI

variable {X : Type u₄} {P : Ω → R →ₗ[k] R}
  {M : Type w} [AddCommGroup M] [Module k M] [Module R M] {mOp : Ω → M →ₗ[k] M}

/-- Universal lift $\overline{\varphi} : (X \to_0 R) \to M$ extending a map $\varphi : X \to M$
with $\mathrm{range}(\varphi) \subseteq MC(M)$ as a bundled `LeftMRBHom`. -/
noncomputable def restrictedFreeMRBLift (φ : X → M) (hφ : Set.range φ ⊆ moduleConstants P mOp) :
    LeftMRBHom R (restrictedFreeMRBOp P X) mOp where
  toLinearMap := Finsupp.linearCombination R φ
  map_op' := by
    intro ω f
    change Finsupp.linearCombination R φ (restrictedFreeMRBOp P X ω f) =
      mOp ω (Finsupp.linearCombination R φ f)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hf₁ hf₂ => rw [map_add, map_add, map_add, map_add, hf₁, hf₂]
    | single x r =>
      rw [restrictedFreeMRBOp_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, (hφ ⟨x, rfl⟩ ω r).symm]

@[simp, grind =]
lemma restrictedFreeMRBLift_single (φ : X → M) (hφ : Set.range φ ⊆ moduleConstants P mOp)
    (x : X) (r : R) :
    restrictedFreeMRBLift φ hφ (Finsupp.single x r) = r • φ x :=
  Finsupp.linearCombination_single R r x

@[simp, grind =]
lemma restrictedFreeMRBLift_incl (φ : X → M) (hφ : Set.range φ ⊆ moduleConstants P mOp) (x : X) :
    restrictedFreeMRBLift φ hφ (restrictedFreeMRBIncl R X x) = φ x := by
  rw [restrictedFreeMRBIncl_def, restrictedFreeMRBLift_single, one_smul]

/-- Two bundled left $(R, P_\Omega)$-module homomorphisms out of `restrictedFreeMRBOp P X` are
equal if they agree on `restrictedFreeMRBIncl R X`. -/
theorem restrictedFreeMRB_hom_ext {ψ₁ ψ₂ : LeftMRBHom R (restrictedFreeMRBOp P X) mOp}
    (h : ∀ x : X, ψ₁ (restrictedFreeMRBIncl R X x) = ψ₂ (restrictedFreeMRBIncl R X x)) :
    ψ₁ = ψ₂ := by
  ext f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf₁ hf₂ => rw [map_add, map_add, hf₁, hf₂]
  | single x r => rw [← smul_restrictedFreeMRBIncl, map_smul, map_smul, h x]

variable (P X mOp) in
/-- Universal bijection between `LeftMRBHom R (restrictedFreeMRBOp P X) mOp` and maps
$\varphi : X \to M$ taking values in `moduleConstants P mOp`. -/
noncomputable def restrictedFreeMRBLiftEquiv :
    LeftMRBHom R (restrictedFreeMRBOp P X) mOp ≃
      {φ : X → M // Set.range φ ⊆ moduleConstants P mOp} where
  toFun ψ :=
    ⟨fun x ↦ ψ (restrictedFreeMRBIncl R X x), by
      rintro _ ⟨x, rfl⟩
      exact ψ.map_mem_moduleConstants (mem_moduleConstants_restrictedFreeMRBIncl P X x)⟩
  invFun φ := restrictedFreeMRBLift φ.1 φ.2
  left_inv _ := by exact restrictedFreeMRB_hom_ext fun x ↦ restrictedFreeMRBLift_incl _ _ x
  right_inv φ := by apply Subtype.ext; funext x; exact restrictedFreeMRBLift_incl φ.1 φ.2 x

end RestrictedFreeLiftAPI

/-- $(X \to_0 R, \widetilde{\mathfrak{p}}_\Omega)$ equipped with `restrictedFreeMRBIncl R X` is the
restricted free left $(R, P_\Omega)$-module on $X$. -/
theorem IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule {wt : Ω → k}
    {P : Ω → R →ₗ[k] R} (hP : IsMultipleRotaBaxterAlgebra wt P) (X : Type u₄) :
    IsRestrictedFreeLeftMRBModule.{w} wt P (restrictedFreeMRBOp P X)
      (restrictedFreeMRBIncl R X) := by
  refine ⟨hP.isLeftMRBModule_restrictedFree X, ?_⟩
  intro M _ _ _ _ mOp _ φ hφ
  refine ⟨restrictedFreeMRBLift φ hφ, restrictedFreeMRBLift_incl φ hφ, ?_⟩
  intro ψ hψ
  exact restrictedFreeMRB_hom_ext fun x ↦ (hψ x).trans (restrictedFreeMRBLift_incl φ hφ x).symm

/-- Explicit bundled isomorphism $(R, P_\Omega) \simeq (\widetilde{F}(X),
\widetilde{\mathfrak{p}}_\Omega)$ when $X$ is a singleton type (`[Unique X]`). -/
noncomputable def singletonRestrictedFreeEquiv (P : Ω → R →ₗ[k] R) (X : Type u₄) [Unique X] :
    LeftMRBEquiv R P (restrictedFreeMRBOp P X) where
  toFun r := Finsupp.single default r
  invFun g := g default
  map_add' r₁ r₂ := by exact Finsupp.single_add default r₁ r₂
  map_smul' r₁ r₂ := by exact (Finsupp.smul_single r₁ default r₂).symm
  left_inv _ := by exact Finsupp.single_eq_same
  right_inv g := by exact (Finsupp.unique_single g).symm
  map_op' ω r := by exact (restrictedFreeMRBOp_single P X ω default r).symm

@[simp, grind =]
lemma singletonRestrictedFreeEquiv_apply (P : Ω → R →ₗ[k] R) (X : Type u₄) [Unique X] (r : R) :
    singletonRestrictedFreeEquiv P X r = Finsupp.single default r := rfl

@[simp, grind =]
lemma singletonRestrictedFreeEquiv_symm_apply (P : Ω → R →ₗ[k] R) (X : Type u₄) [Unique X]
    (g : X →₀ R) : (singletonRestrictedFreeEquiv P X).symm g = g default := rfl

/-- Over any singleton type $X$, $(R, P_\Omega)$ itself is the restricted free left
$(R, P_\Omega)$-module on $X$ with constant generator map $x \mapsto 1_R$. -/
theorem IsMultipleRotaBaxterAlgebra.isRestrictedFreeLeftMRBModule_self {wt : Ω → k}
    {P : Ω → R →ₗ[k] R} {X : Type u₄} [Unique X] (hP : IsMultipleRotaBaxterAlgebra wt P) :
    IsRestrictedFreeLeftMRBModule.{w} wt P P (fun _ : X ↦ (1 : R)) := by
  have htrans := (singletonRestrictedFreeEquiv P X).symm.isRestrictedFreeLeftMRBModule
    (hP.isRestrictedFreeLeftMRBModule.{w} X)
  have hfun : (fun x : X ↦ (singletonRestrictedFreeEquiv P X).symm (restrictedFreeMRBIncl R X x)) =
      (fun _ : X ↦ (1 : R)) := by
    funext x
    rw [Unique.eq_default x, singletonRestrictedFreeEquiv_symm_apply, restrictedFreeMRBIncl_def,
      Finsupp.single_eq_same]
  rwa [hfun] at htrans

/-- Canonical comparison homomorphism from the free left $(R, P_\Omega)$-module
$M_R(X) / I_X$ onto the restricted free left $(R, P_\Omega)$-module $X \to_0 R$. -/
noncomputable def freeToRestrictedMRBHom {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (X : Type u₄) :
    LeftMRBHom R (freeLeftMRBOp wt P X) (restrictedFreeMRBOp P X) :=
  freeLeftMRBLift (hP.isLeftMRBModule_restrictedFree X) (restrictedFreeMRBIncl R X)

@[simp, grind =]
lemma freeToRestrictedMRBHom_incl {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (X : Type u₄) (x : X) :
    freeToRestrictedMRBHom hP X (freeLeftMRBIncl wt P X x) = restrictedFreeMRBIncl R X x :=
  freeLeftMRBLift_incl (hP.isLeftMRBModule_restrictedFree X) (restrictedFreeMRBIncl R X) x

/-- The comparison homomorphism `freeToRestrictedMRBHom hP X` is always surjective. -/
theorem freeToRestrictedMRBHom_surjective {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hP : IsMultipleRotaBaxterAlgebra wt P) (X : Type u₄) :
    Function.Surjective (freeToRestrictedMRBHom hP X) := by
  intro f
  have htop : (freeToRestrictedMRBHom hP X).range = ⊤ := by
    rw [eq_top_iff]; rintro g -
    induction g using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add _ _ hg₁ hg₂ => exact Submodule.add_mem _ hg₁ hg₂
    | single x r =>
      rw [← smul_restrictedFreeMRBIncl]
      exact Submodule.smul_mem _ r ⟨freeLeftMRBIncl wt P X x, freeToRestrictedMRBHom_incl hP X x⟩
  have hf : f ∈ (freeToRestrictedMRBHom hP X).range := by rw [htop]; trivial
  exact hf

end RestrictedFreeConstruction

end Papers.arxiv_2504_16643

end

public section

namespace Papers.arxiv_2504_16643

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section Benchmarks

/-- Universal freeness of `FreeLeftMRBModule` over the non-commutative two-operator benchmark
algebra $M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$ on two generators `Fin 2`. -/
theorem isFreeLeftMRBModule_benchmarkOp1_fin2 :
    IsFreeLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2))
      (freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2)) :=
  isFreeLeftMRBModule_freeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)

/-- Restricted universal freeness of `restrictedFreeMRBOp` over the non-commutative two-operator
benchmark algebra $M_2(\mathbb{Z}) \times M_2(\mathbb{Z})$ on two generators `Fin 2`. -/
theorem isRestrictedFreeLeftMRBModule_benchmarkOp1_fin2 :
    IsRestrictedFreeLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1
      (restrictedFreeMRBOp benchmarkOp1 (Fin 2))
      (restrictedFreeMRBIncl (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) (Fin 2)) :=
  isMultipleRotaBaxterAlgebra_benchmarkOp1.isRestrictedFreeLeftMRBModule (Fin 2)

/-- Singleton restricted freeness of `(M_2(ℤ) × M_2(ℤ), benchmarkOp1)` over itself. -/
theorem isRestrictedFreeLeftMRBModule_benchmarkOp1_unit :
    IsRestrictedFreeLeftMRBModule.{0} benchmarkWeight1 benchmarkOp1 benchmarkOp1
      (fun _ : Unit ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)) :=
  isMultipleRotaBaxterAlgebra_benchmarkOp1.isRestrictedFreeLeftMRBModule_self

/-- Finite generation of `FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)`. -/
theorem isFGLeftMRBModule_benchmarkOp1_fin2 :
    IsFGLeftMRBModule (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)
      (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2)) :=
  isFGLeftMRBModule_freeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)

/-- The two generators of `FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)` are distinct. -/
theorem freeLeftMRBIncl_benchmarkOp1_zero_ne_one :
    freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2) 0 ≠
      freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2) 1 := by
  intro h
  have himg := congr_arg
    (fun q ↦ freeToRestrictedMRBHom isMultipleRotaBaxterAlgebra_benchmarkOp1 (Fin 2) q 0) h
  simp only [freeToRestrictedMRBHom_incl, restrictedFreeMRBIncl_def] at himg
  have h00 := congr_arg
    (fun z : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ↦ z.1 0 0) himg
  simp at h00

/-- The two induced operators `false` and `true` on `restrictedFreeMRBOp benchmarkOp1 (Fin 2)` are
distinct. -/
theorem restrictedFreeMRBOp_benchmarkOp1_false_ne_true :
    restrictedFreeMRBOp benchmarkOp1 (Fin 2) false ≠
      restrictedFreeMRBOp benchmarkOp1 (Fin 2) true := by
  intro h
  let R₀ := Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  have h1 := congr_arg (fun f ↦ (f (restrictedFreeMRBIncl R₀ (Fin 2) 0) 0).1 0 0) h
  simp only [restrictedFreeMRBIncl_def, restrictedFreeMRBOp_single, Finsupp.single_eq_same,
    benchmarkOp1_false_apply, benchmarkOp1_true_apply, Matrix.smul_apply, Prod.fst_one,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  omega

/-- The two induced operators `false` and `true` on
`FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)` are distinct. -/
theorem freeLeftMRBOp_benchmarkOp1_false_ne_true :
    freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2) false ≠
      freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2) true := by
  intro h
  let π := freeToRestrictedMRBHom isMultipleRotaBaxterAlgebra_benchmarkOp1 (Fin 2)
  let g₀ := freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2) 0
  have h1 := congr_arg (fun f ↦ (π (f g₀) 0).1 0 0) h
  change (π (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2) false g₀) 0).1 0 0 =
    (π (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2) true g₀) 0).1 0 0 at h1
  rw [π.map_op, π.map_op] at h1
  simp only [π, g₀, freeToRestrictedMRBHom_incl, restrictedFreeMRBIncl_def,
    restrictedFreeMRBOp_single, Finsupp.single_eq_same, benchmarkOp1_false_apply,
    benchmarkOp1_true_apply, Matrix.smul_apply, Prod.fst_one, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h1
  omega

/-- Free generators in `FreeLeftMRBModule benchmarkWeight1 benchmarkOp1 (Fin 2)` are strictly not
module constants, distinguishing `FreeLeftMRBModule` from `restrictedFreeMRBOp`. -/
theorem freeLeftMRBIncl_benchmarkOp1_not_mem_moduleConstants (i : Fin 2) :
    freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2) i ∉
      moduleConstants benchmarkOp1 (freeLeftMRBOp benchmarkWeight1 benchmarkOp1 (Fin 2)) := by
  intro hmem
  let R₀ := Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  have hzero : IsLeftMRBModule benchmarkWeight1 benchmarkOp1 (0 : Bool → R₀ →ₗ[ℤ] R₀) := by
    rw [isLeftMRBModule_iff]; intro _ _ _ _; simp
  let ψ := freeLeftMRBLift hzero (fun _ : Fin 2 ↦ (1 : R₀))
  have h1 : ψ (freeLeftMRBIncl benchmarkWeight1 benchmarkOp1 (Fin 2) i) ∈
      moduleConstants benchmarkOp1 (0 : Bool → R₀ →ₗ[ℤ] R₀) :=
    ψ.map_mem_moduleConstants hmem
  rw [freeLeftMRBLift_incl, mem_moduleConstants_iff] at h1
  have h00 := congr_arg (fun z : R₀ ↦ z.1 0 0) (h1 false 1)
  simp only [Pi.zero_apply, LinearMap.zero_apply, Prod.fst_zero, Matrix.zero_apply,
    smul_eq_mul, mul_one, benchmarkOp1_false_apply, Matrix.smul_apply, Prod.fst_one,
    Matrix.one_apply_eq] at h00
  omega

end Benchmarks

end Papers.arxiv_2504_16643

end
