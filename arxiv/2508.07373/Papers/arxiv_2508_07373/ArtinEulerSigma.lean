module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.EquivariantGraph

/-!
# Artin Representations, Euler Characteristics, $\sigma_V$, and Induced Carriers

Formalizes §5.1–§5.2
of Gambheera and Vallières (`arXiv:2508.07373v1`) under standard Lean axioms over arbitrary
characteristic-zero fields $K$ (with algebraic closure assumed only when classifying general
irreducible modules via $\widehat{G}$): Artin representations and characters of finite abelian
groups, the covariant tensor functor $T_V(M) = V \otimes_{K[G]} M$, the Artin Euler characteristic
$\chi_V(Y)$, the determinant morphisms $\sigma_V : K[G]\llbracket u \rrbracket \to K\llbracket u
\rrbracket$ and $\sigma_V : K[G][u] \to K[u]$, and the induced representation carrier
$\mathrm{Ind}_H^G(V) = K[G] \otimes_{K[H]} V$.

Artin Ihara $L$-functions (§5.3) are formalized in
`Papers.arxiv_2508_07373.ArtinLFunction`, and Theorem 5.6,
Example 5.12, and §5.4 are placed in
`Papers.arxiv_2508_07373.ArtinFormalism`.

## Main declarations

- `artinRepAlgHom`, `artinCharLin`, `artinChar`, `CharRep`: $K$-algebra representation
  $\rho_V : K[G] \to \mathrm{End}_K(V)$, Artin character $\psi_V : K[G] \to K$, and canonical
  one-dimensional module $K_\psi$ attached to $\psi \in \widehat{G}$.
- `ArtinTensor`, `artinTensorMap`, `artinChain0`, `artinChain1`, `artinBoundaryMap`,
  `artinEulerChar`, `art_eul_char`, `art_eul_char_charRep`, `art_eul_char_charRep_free`,
  `art_eul_char_simple`: equivariant tensor functor $T_V(M) = V \otimes_{K[G]} M$, twisted
  cellular chain complex, Artin Euler characteristic $\chi_V(Y)$, and character evaluation
  formulas.
- `sigmaMap`, `sigmaPolyMap`, `sigmaMap_coe_poly`, `det_up_to_iso`, `sigma_irr_charRep`,
  `sigmaPolyMap_charRep`, `sigma_irr`, `mult_det`, `sigmaPolyMap_prod`: multiplicative determinant
  maps $\sigma_V$ on formal power series and polynomials, isomorphism invariance, irreducibility
  specialization, and direct-sum multiplicativity.
- `IndModule`, `indModuleProdEquiv`, `indModuleCharRepEquiv`: induced representation carrier
  $\mathrm{Ind}_H^G(V) = K[G] \otimes_{K[H]} V$, direct-sum additivity, and idempotent ideal
  isomorphism $\mathrm{Ind}_H^G(K_\psi) \simeq K[G] e_\psi$.

## Source correspondence

- §5.1, Definition 5.1 & Theorem 5.2: `ArtinTensor`, `artinEulerChar`, `art_eul_char`,
  `art_eul_char_charRep`, `art_eul_char_charRep_free`, `art_eul_char_simple`.
- §5.2, Remark, Propositions 5.3, 5.4, 5.5, & induced carrier: `sigmaMap`, `sigmaPolyMap`,
  `sigmaMap_coe_poly`, `det_up_to_iso`, `sigma_irr_charRep`, `sigmaPolyMap_charRep`, `sigma_irr`,
  `mult_det`, `sigmaPolyMap_prod`, `IndModule`, `indModuleProdEquiv`, `indModuleCharRepEquiv`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Polynomial TensorProduct
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ModulePowerSeries
noncomputable section
open Finset PowerSeries TensorProduct TauCeti TauCeti.SerreGraph

/-! ### §5.1 Artin Representations, Characters, and the Euler Characteristic -/

/-- Commutativity of `K`-scalar and `K[G]`-scalar actions on any `K[G]`-module forming a scalar
tower over `K`. -/
scoped instance instSMulCommClassFieldMonoidAlgebra {K G V : Type*} [CommSemiring K]
    [Monoid G] [AddCommMonoid V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] :
    SMulCommClass K (MonoidAlgebra K G) V where
  smul_comm c r v := by
    rw [← algebraMap_smul (MonoidAlgebra K G) c v, smul_smul, ← Algebra.commutes c r,
      ← smul_smul, algebraMap_smul]

section ArtinRepAndChar
variable (K G : Type*) [CommRing K] [CommGroup G]

/-- The `K`-algebra homomorphism `ρ_V : K[G] →ₐ[K] End_K(V)` associated to a `K[G]`-module `V`
compatible with its `K`-module structure. -/
def artinRepAlgHom (V : Type*) [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] :
    MonoidAlgebra K G →ₐ[K] Module.End K V :=
  Algebra.lsmul K K V

@[simp] theorem artinRepAlgHom_apply (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (r : MonoidAlgebra K G) (v : V) :
    artinRepAlgHom K G V r v = r • v := by
  unfold artinRepAlgHom; rfl

/-- The `K`-linear Artin character `ψ_V : K[G] →ₗ[K] K` given by `r ↦ tr_K(ρ_V(r))`. -/
def artinCharLin (V : Type*) [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] :
    MonoidAlgebra K G →ₗ[K] K :=
  (LinearMap.trace K V).comp (artinRepAlgHom K G V).toLinearMap

/-- Unfolding equation for `artinCharLin`. -/
theorem artinCharLin_def (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (r : MonoidAlgebra K G) :
    artinCharLin K G V r = LinearMap.trace K V (artinRepAlgHom K G V r) := by
  unfold artinCharLin; rfl

/-- Group-element character `ψ_V(σ) = tr_K(ρ_V(σ))` of a `K[G]`-module `V`. -/
def artinChar (V : Type*) [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] (σ : G) : K :=
  artinCharLin K G V (MonoidAlgebra.single σ 1)

/-- Unfolding equation for `artinChar`. -/
theorem artinChar_def (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] (σ : G) :
    artinChar K G V σ = artinCharLin K G V (MonoidAlgebra.single σ 1) := by
  unfold artinChar; rfl

@[simp] theorem artinCharLin_single (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] (σ : G) (c : K) :
    artinCharLin K G V (MonoidAlgebra.single σ c) = c * artinChar K G V σ := by
  have hsc : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ (1 : K) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsc, map_smul, smul_eq_mul, artinChar_def]

/-- Invariance of `artinCharLin` under `K[G]`-linear isomorphism. -/
theorem artinCharLin_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (MonoidAlgebra K G) V₂]
    [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinCharLin K G V₁ = artinCharLin K G V₂ := by
  apply LinearMap.ext; intro r
  let eK : V₁ ≃ₗ[K] V₂ := e.restrictScalars K
  have hconj : eK.conj (artinRepAlgHom K G V₁ r) = artinRepAlgHom K G V₂ r := by
    ext v
    change e (r • e.symm v) = r • v
    rw [e.map_smul, e.apply_symm_apply]
  rw [artinCharLin_def, artinCharLin_def, ← hconj, LinearMap.trace_conj']

/-- Additivity of `artinCharLin` on direct sums `V₁ × V₂` of free finite `K`-modules. -/
theorem artinCharLin_prod (V₁ V₂ : Type*) [AddCommGroup V₁] [Module K V₁]
    [Module.Finite K V₁] [Module.Free K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] [Module.Free K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (r : MonoidAlgebra K G) :
    artinCharLin K G (V₁ × V₂) r = artinCharLin K G V₁ r + artinCharLin K G V₂ r := by
  have hprod : artinRepAlgHom K G (V₁ × V₂) r =
      (artinRepAlgHom K G V₁ r).prodMap (artinRepAlgHom K G V₂ r) :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  rw [artinCharLin_def, artinCharLin_def, artinCharLin_def, hprod, LinearMap.trace_prodMap']

end ArtinRepAndChar

/-- One-dimensional `K[G]`-module `K_ψ` on underlying vector space `K` on which `G` acts via a
multiplicative character `ψ : DualChars K G`. -/
@[ext]
structure CharRep (K : Type*) {G : Type*} [Field K] [CommGroup G] (ψ : DualChars K G) where
  /-- Underlying scalar in `K`. -/
  val : K

section CharRepAPI
variable {K G : Type*} [Field K] [CommGroup G] (ψ : DualChars K G)

/-- Additive commutative group structure on `CharRep K ψ`. -/
scoped instance instAddCommGroupCharRep : AddCommGroup (CharRep K ψ) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := CharRep.ext (add_assoc _ _ _)
  zero_add _ := CharRep.ext (zero_add _)
  add_zero _ := CharRep.ext (add_zero _)
  nsmul_zero _ := CharRep.ext (zero_smul _ _)
  nsmul_succ _ _ := CharRep.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := CharRep.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := CharRep.ext (zero_smul _ _)
  zsmul_succ' _ _ := CharRep.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CharRep.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := CharRep.ext (neg_add_cancel _)
  add_comm _ _ := CharRep.ext (add_comm _ _)

@[simp] theorem CharRep.val_zero : (0 : CharRep K ψ).val = 0 := rfl
@[simp] theorem CharRep.val_add (x y : CharRep K ψ) : (x + y).val = x.val + y.val := rfl
@[simp] theorem CharRep.val_neg (x : CharRep K ψ) : (-x).val = -x.val := rfl
@[simp] theorem CharRep.val_sub (x y : CharRep K ψ) : (x - y).val = x.val - y.val := rfl

/-- Underlying `K`-vector space structure on `CharRep K ψ`. -/
scoped instance instModuleFieldCharRep : Module K (CharRep K ψ) where
  smul c x := ⟨c * x.val⟩
  one_smul _ := CharRep.ext (one_mul _)
  mul_smul _ _ _ := CharRep.ext (mul_assoc _ _ _)
  smul_zero _ := CharRep.ext (mul_zero _)
  smul_add _ _ _ := CharRep.ext (mul_add _ _ _)
  add_smul _ _ _ := CharRep.ext (add_mul _ _ _)
  zero_smul _ := CharRep.ext (zero_mul _)

@[simp] theorem CharRep.val_smul_field (c : K) (x : CharRep K ψ) : (c • x).val = c * x.val := rfl

/-- `K[G]`-module structure on `CharRep K ψ` acting via `charAlgHom ψ`. -/
scoped instance instModuleMonoidAlgebraCharRep : Module (MonoidAlgebra K G) (CharRep K ψ) where
  smul r x := ⟨charAlgHom ψ r * x.val⟩
  one_smul x := CharRep.ext (by change charAlgHom ψ 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul r₁ r₂ x := CharRep.ext (by
    change charAlgHom ψ (r₁ * r₂) * x.val = charAlgHom ψ r₁ * (charAlgHom ψ r₂ * x.val)
    rw [map_mul, mul_assoc])
  smul_zero _ := CharRep.ext (mul_zero _)
  smul_add _ _ _ := CharRep.ext (mul_add _ _ _)
  add_smul r₁ r₂ x := CharRep.ext (by
    change charAlgHom ψ (r₁ + r₂) * x.val = charAlgHom ψ r₁ * x.val + charAlgHom ψ r₂ * x.val
    rw [map_add, add_mul])
  zero_smul x := CharRep.ext (by change charAlgHom ψ 0 * x.val = 0; rw [map_zero, zero_mul])

@[simp] theorem CharRep.val_smul_monoidAlgebra (r : MonoidAlgebra K G) (x : CharRep K ψ) :
    (r • x).val = charAlgHom ψ r * x.val := rfl

/-- Scalar tower compatibility `IsScalarTower K (MonoidAlgebra K G) (CharRep K ψ)`. -/
scoped instance instIsScalarTowerCharRep : IsScalarTower K (MonoidAlgebra K G) (CharRep K ψ) where
  smul_assoc c r x := CharRep.ext (by
    change charAlgHom ψ (c • r) * x.val = c * (charAlgHom ψ r * x.val)
    rw [map_smul, smul_eq_mul, mul_assoc])

/-- Canonical `K`-linear equivalence `CharRep K ψ ≃ₗ[K] K`. -/
def CharRep.equivField : CharRep K ψ ≃ₗ[K] K where
  toFun := CharRep.val
  invFun := CharRep.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Singleton `K`-basis of `CharRep K ψ` given by `⟨1⟩`. -/
def CharRep.basis : Module.Basis Unit K (CharRep K ψ) :=
  (Module.Basis.singleton Unit K).map (CharRep.equivField ψ).symm

@[simp] theorem CharRep.basis_unit : CharRep.basis ψ () = ⟨1⟩ := by
  unfold CharRep.basis CharRep.equivField
  simp

/-- Finite-dimensionality of `CharRep K ψ` over `K`. -/
scoped instance instFiniteDimensionalCharRep : FiniteDimensional K (CharRep K ψ) :=
  Module.Finite.of_basis (CharRep.basis ψ)

@[simp] theorem finrank_charRep : Module.finrank K (CharRep K ψ) = 1 := by
  rw [Module.finrank_eq_card_basis (CharRep.basis ψ), Fintype.card_unit]

/-- `CharRep K ψ` is a simple `K[G]`-module. -/
scoped instance instIsSimpleModuleCharRep : IsSimpleModule (MonoidAlgebra K G) (CharRep K ψ) :=
  @IsSimpleModule.mk _ _ _ _ _
    { exists_pair_ne := ⟨⊥, ⊤, fun hbot ↦ by
        have h1 : (⟨1⟩ : CharRep K ψ) ∈ (⊥ : Submodule (MonoidAlgebra K G) (CharRep K ψ)) :=
          hbot.symm ▸ Submodule.mem_top
        rw [Submodule.mem_bot, CharRep.ext_iff] at h1
        exact one_ne_zero h1⟩
      eq_bot_or_eq_top := fun N ↦ by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
          obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
          have hy_val : y.val ≠ 0 := fun h ↦ hy0 (CharRep.ext h)
          have hx : x = algebraMap K (MonoidAlgebra K G) (x.val * y.val⁻¹) • y := by
            ext
            simp [mul_assoc, inv_mul_cancel₀ hy_val]
          rw [hx]
          exact N.smul_mem _ hyN }

/-- The Artin character of `CharRep K ψ` coincides with `charAlgHom ψ`. -/
@[simp] theorem artinCharLin_charRep :
    artinCharLin K G (CharRep K ψ) = (charAlgHom ψ).toLinearMap := by
  apply LinearMap.ext; intro r
  rw [artinCharLin_def, LinearMap.trace_eq_matrix_trace K (CharRep.basis ψ)]
  simp only [Matrix.trace, Matrix.diag, univ_unique, sum_singleton, LinearMap.toMatrix_apply,
    artinRepAlgHom_apply, AlgHom.toLinearMap_apply]
  change ((CharRep.basis ψ).repr (r • CharRep.basis ψ ())) () = charAlgHom ψ r
  have hsmul : r • CharRep.basis ψ () = charAlgHom ψ r • CharRep.basis ψ () := by
    ext; simp
  rw [hsmul, LinearEquiv.map_smul, (CharRep.basis ψ).repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same]

@[simp] theorem artinChar_charRep (σ : G) :
    artinChar K G (CharRep K ψ) σ = (ψ σ : K) := by
  rw [artinChar_def, artinCharLin_charRep]
  simp

/-- Multiplying `charIdem K ψ` by any `r ∈ K[G]` scales `charIdem K ψ` by `charAlgHom ψ r`. -/
theorem mul_charIdem_eq_charAlgHom_smul [Fintype G] (r : MonoidAlgebra K G) :
    r * charIdem K ψ = charAlgHom ψ r • charIdem K ψ := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => rw [add_mul, map_add, add_smul, h₁, h₂]
  | single g c =>
    have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [charAlgHom_single, hsc, smul_mul_assoc, single_mul_charIdem, smul_smul]

/-- Over an algebraically closed field of characteristic zero, every simple `K[G]`-module is
`K[G]`-linearly isomorphic to `CharRep K ψ` for a unique character `ψ : DualChars K G`. -/
theorem existsUnique_charRep_equiv_of_isSimpleModule [CharZero K] [IsAlgClosed K] [Finite G]
    (V : Type*) [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [IsSimpleModule (MonoidAlgebra K G) V] :
    ∃! ψ : DualChars K G, Nonempty (V ≃ₗ[MonoidAlgebra K G] CharRep K ψ) := by
  classical
  let _ := Fintype.ofFinite G
  have _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra K G) V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsum : (∑ ψ₀ : DualChars K G, charIdem K ψ₀ • v₀) = v₀ := by
    rw [← Finset.sum_smul, sum_charIdem K G, one_smul]
  obtain ⟨ψ₀, _, hw₀⟩ : ∃ ψ₀ ∈ (Finset.univ : Finset (DualChars K G)),
      charIdem K ψ₀ • v₀ ≠ 0 := by
    by_contra! hall
    exact hv₀ (hsum ▸ Finset.sum_eq_zero hall)
  set w₀ := charIdem K ψ₀ • v₀
  have hsmul_w₀ : ∀ r : MonoidAlgebra K G, r • w₀ = charAlgHom ψ₀ r • w₀ := fun r ↦ by
    change r • (charIdem K ψ₀ • v₀) = charAlgHom ψ₀ r • (charIdem K ψ₀ • v₀)
    rw [← mul_smul, mul_charIdem_eq_charAlgHom_smul, smul_assoc]
  let f : CharRep K ψ₀ →ₗ[MonoidAlgebra K G] V :=
    { toFun := fun x ↦ x.val • w₀
      map_add' := fun x y ↦ add_smul x.val y.val w₀
      map_smul' := fun r x ↦ by
        change (charAlgHom ψ₀ r * x.val) • w₀ = r • (x.val • w₀)
        rw [mul_comm, mul_smul, ← hsmul_w₀, ← algebraMap_smul (MonoidAlgebra K G) x.val,
          smul_smul, Algebra.commutes, ← smul_smul, algebraMap_smul] }
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have h0 : (x.val - y.val) • w₀ = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr hxy
    exact CharRep.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw₀))
  have hf_ne_bot : LinearMap.range f ≠ ⊥ := fun hbot ↦ by
    have hmem : w₀ ∈ LinearMap.range f := ⟨⟨1⟩, one_smul K w₀⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hw₀ hmem
  have hf_top : LinearMap.range f = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range f)).resolve_left hf_ne_bot
  let e₀ : V ≃ₗ[MonoidAlgebra K G] CharRep K ψ₀ :=
    (LinearEquiv.ofBijective f ⟨hf_inj, LinearMap.range_eq_top.mp hf_top⟩).symm
  refine ⟨ψ₀, ⟨e₀⟩, fun ψ₁ ⟨e₁⟩ ↦ ?_⟩
  ext g
  have hchar := artinCharLin_congr K G (e₀.symm.trans e₁)
  have hg := DFunLike.congr_fun hchar (MonoidAlgebra.single g 1)
  simpa using hg.symm

end CharRepAPI

section ArtinTensorAndEulerChar

/-- Covariant tensor functor carrier `T_V(M) = V ⊗_{K[G]} M` associated to a `K[G]`-module `V` and
a `K[G]`-module `M`. -/
abbrev ArtinTensor (K G V M : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] : Type _ :=
  V ⊗[MonoidAlgebra K G] M

/-- Functorial `K`-linear map `f_V = id_V ⊗ f : T_V(M) →ₗ[K] T_V(N)` induced by a `K[G]`-linear
morphism `f : M →ₗ[K[G]] N`. -/
def artinTensorMap (K G V : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    {M N : Type*} [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    [AddCommGroup N] [Module (MonoidAlgebra K G) N]
    (f : M →ₗ[MonoidAlgebra K G] N) :
    ArtinTensor K G V M →ₗ[K] ArtinTensor K G V N :=
  (LinearMap.lTensor V f).restrictScalars K

@[simp] theorem artinTensorMap_tmul {K G V M N : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M]
    [AddCommGroup N] [Module (MonoidAlgebra K G) N]
    (f : M →ₗ[MonoidAlgebra K G] N) (v : V) (m : M) :
    artinTensorMap K G V f (v ⊗ₜ[MonoidAlgebra K G] m) = v ⊗ₜ[MonoidAlgebra K G] f m := by
  unfold artinTensorMap; rfl

/-- `K`-linear equivalence `T_V(M) ≃ₗ[K] T_W(M)` induced by a `K[G]`-linear isomorphism
`V ≃ₗ[K[G]] W`. -/
def artinTensorCongrLeft {K G V₁ V₂ : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V₁] [Module K V₁] [Module (MonoidAlgebra K G) V₁]
    [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [Module (MonoidAlgebra K G) V₂]
    [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] :
    ArtinTensor K G V₁ M ≃ₗ[K] ArtinTensor K G V₂ M :=
  (TensorProduct.congr e (LinearEquiv.refl (MonoidAlgebra K G) M)).restrictScalars K

/-- `K`-linear equivalence `T_V(M₁) ≃ₗ[K] T_V(M₂)` induced by a `K[G]`-linear isomorphism
`M₁ ≃ₗ[K[G]] M₂`. -/
def artinTensorCongrRight (K G V : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (e : M₁ ≃ₗ[MonoidAlgebra K G] M₂) :
    ArtinTensor K G V M₁ ≃ₗ[K] ArtinTensor K G V M₂ :=
  (TensorProduct.congr (LinearEquiv.refl (MonoidAlgebra K G) V) e).restrictScalars K

@[simp] theorem artinTensorCongrRight_tmul {K G V M₁ M₂ : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (e : M₁ ≃ₗ[MonoidAlgebra K G] M₂) (v : V) (m : M₁) :
    artinTensorCongrRight K G V e (v ⊗ₜ[MonoidAlgebra K G] m) = v ⊗ₜ[MonoidAlgebra K G] e m := by
  unfold artinTensorCongrRight; rfl

@[simp] theorem artinTensorCongrRight_symm_tmul {K G V M₁ M₂ : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (e : M₁ ≃ₗ[MonoidAlgebra K G] M₂) (v : V) (m : M₂) :
    (artinTensorCongrRight K G V e).symm (v ⊗ₜ[MonoidAlgebra K G] m) =
      v ⊗ₜ[MonoidAlgebra K G] e.symm m := by
  unfold artinTensorCongrRight; rfl

/-- Direct-sum `K`-linear equivalence `T_V(M₁ × M₂) ≃ₗ[K] T_V(M₁) × T_V(M₂)`. -/
def artinTensorProdRight (K G V M₁ M₂ : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂] :
    ArtinTensor K G V (M₁ × M₂) ≃ₗ[K] (ArtinTensor K G V M₁ × ArtinTensor K G V M₂) where
  toFun z := (artinTensorMap K G V (LinearMap.fst (MonoidAlgebra K G) M₁ M₂) z,
    artinTensorMap K G V (LinearMap.snd (MonoidAlgebra K G) M₁ M₂) z)
  invFun p := artinTensorMap K G V (LinearMap.inl (MonoidAlgebra K G) M₁ M₂) p.1 +
    artinTensorMap K G V (LinearMap.inr (MonoidAlgebra K G) M₁ M₂) p.2
  left_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul v x =>
      rcases x with ⟨m₁, m₂⟩
      change v ⊗ₜ[MonoidAlgebra K G] (m₁, (0 : M₂)) + v ⊗ₜ[MonoidAlgebra K G] ((0 : M₁), m₂) = _
      rw [← TensorProduct.tmul_add]; simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      calc _ = (artinTensorMap K G V (LinearMap.inl _ M₁ M₂)
            (artinTensorMap K G V (LinearMap.fst _ M₁ M₂) x) +
          artinTensorMap K G V (LinearMap.inr _ M₁ M₂)
            (artinTensorMap K G V (LinearMap.snd _ M₁ M₂) x)) +
          (artinTensorMap K G V (LinearMap.inl _ M₁ M₂)
            (artinTensorMap K G V (LinearMap.fst _ M₁ M₂) y) +
          artinTensorMap K G V (LinearMap.inr _ M₁ M₂)
            (artinTensorMap K G V (LinearMap.snd _ M₁ M₂) y)) := by abel
        _ = x + y := by rw [hx, hy]
  right_inv := fun ⟨z₁, z₂⟩ ↦ by
    have h11 : ∀ w₁ : ArtinTensor K G V M₁, artinTensorMap K G V (LinearMap.fst _ M₁ M₂)
        (artinTensorMap K G V (LinearMap.inl _ M₁ M₂) w₁) = w₁ := fun w₁ ↦ by
      induction w₁ using TensorProduct.inductionOn <;> [rfl; simp_all [map_add]]
    have h12 : ∀ w₂ : ArtinTensor K G V M₂, artinTensorMap K G V (LinearMap.fst _ M₁ M₂)
        (artinTensorMap K G V (LinearMap.inr _ M₁ M₂) w₂) = 0 := fun w₂ ↦ by
      induction w₂ using TensorProduct.inductionOn <;> [simp; simp_all [map_add]]
    have h21 : ∀ w₁ : ArtinTensor K G V M₁, artinTensorMap K G V (LinearMap.snd _ M₁ M₂)
        (artinTensorMap K G V (LinearMap.inl _ M₁ M₂) w₁) = 0 := fun w₁ ↦ by
      induction w₁ using TensorProduct.inductionOn <;> [simp; simp_all [map_add]]
    have h22 : ∀ w₂ : ArtinTensor K G V M₂, artinTensorMap K G V (LinearMap.snd _ M₁ M₂)
        (artinTensorMap K G V (LinearMap.inr _ M₁ M₂) w₂) = w₂ := fun w₂ ↦ by
      induction w₂ using TensorProduct.inductionOn <;> [rfl; simp_all [map_add]]
    refine Prod.ext ?_ ?_ <;> simp [map_add, h11, h12, h21, h22]
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

@[simp] theorem artinTensorProdRight_tmul {K G V M₁ M₂ : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (v : V) (m₁ : M₁) (m₂ : M₂) :
    artinTensorProdRight K G V M₁ M₂ (v ⊗ₜ[MonoidAlgebra K G] (m₁, m₂)) =
      (v ⊗ₜ[MonoidAlgebra K G] m₁, v ⊗ₜ[MonoidAlgebra K G] m₂) := by
  unfold artinTensorProdRight; rfl

@[simp] theorem artinTensorProdRight_symm_apply {K G V M₁ M₂ : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (z₁ : ArtinTensor K G V M₁) (z₂ : ArtinTensor K G V M₂) :
    (artinTensorProdRight K G V M₁ M₂).symm (z₁, z₂) =
      artinTensorMap K G V (LinearMap.inl (MonoidAlgebra K G) M₁ M₂) z₁ +
        artinTensorMap K G V (LinearMap.inr (MonoidAlgebra K G) M₁ M₂) z₂ := by
  unfold artinTensorProdRight; rfl

/-- Canonical `K`-linear equivalence `V ⊗_{K[G]} (ι → K[G]) ≃ₗ[K] (ι → V)` over a finite index
type `ι`. -/
def artinTensorPiEquiv (K G V ι : Type*) [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [Fintype ι] [DecidableEq ι] :
    ArtinTensor K G V (ι → MonoidAlgebra K G) ≃ₗ[K] (ι → V) :=
  let bl : V →ₗ[MonoidAlgebra K G] (ι → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] (ι → V) :=
    { toFun := fun v ↦
        { toFun := fun f i ↦ f i • v
          map_add' := fun f₁ f₂ ↦ funext fun i ↦ add_smul (f₁ i) (f₂ i) v
          map_smul' := fun r f ↦ funext fun i ↦ mul_smul r (f i) v }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun f ↦ funext fun i ↦ smul_add (f i) v₁ v₂
      map_smul' := fun r v ↦ LinearMap.ext fun f ↦ funext fun i ↦ by
        change f i • (r • v) = r • (f i • v)
        rw [smul_smul, mul_comm, ← smul_smul] }
  { toFun := TensorProduct.lift bl
    invFun := fun g ↦ ∑ i : ι, g i ⊗ₜ[MonoidAlgebra K G]
      (Pi.single i 1 : ι → MonoidAlgebra K G)
    left_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v f =>
        simp only [TensorProduct.lift.tmul, bl, LinearMap.coe_mk, AddHom.coe_mk]
        have hsingle : ∀ i : ι,
            (f i • v) ⊗ₜ[MonoidAlgebra K G] (Pi.single i 1 : ι → MonoidAlgebra K G) =
              v ⊗ₜ[MonoidAlgebra K G] (Pi.single i (f i) : ι → MonoidAlgebra K G) := fun i ↦ by
          have hp : f i • (Pi.single i 1 : ι → MonoidAlgebra K G) =
              (Pi.single i (f i) : ι → MonoidAlgebra K G) := by
            ext j; by_cases hij : j = i <;> simp [hij]
          rw [TensorProduct.smul_tmul, hp]
        simp_rw [hsingle, ← TensorProduct.tmul_sum]
        congr 1; ext i; simp [Pi.single_apply]
      | add x y hx hy =>
        simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    right_inv := fun g ↦ funext fun i ↦ by
      simp [bl, map_sum, Pi.single_apply]
    map_add' := map_add _
    map_smul' := fun c z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v f =>
        ext i
        change f i • (c • v) = c • (f i • v)
        exact smul_comm (f i) c v
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

@[simp] theorem artinTensorPiEquiv_tmul {K G V ι : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [Fintype ι] [DecidableEq ι]
    (v : V) (f : ι → MonoidAlgebra K G) (i : ι) :
    artinTensorPiEquiv K G V ι (v ⊗ₜ[MonoidAlgebra K G] f) i = f i • v := by
  unfold artinTensorPiEquiv; rfl

@[simp] theorem artinTensorPiEquiv_symm_single {K G V ι : Type*} [CommRing K] [CommGroup G]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [Fintype ι] [DecidableEq ι]
    (i : ι) (v : V) :
    (artinTensorPiEquiv K G V ι).symm (Pi.single i v) =
      v ⊗ₜ[MonoidAlgebra K G] (Pi.single i 1 : ι → MonoidAlgebra K G) := by
  unfold artinTensorPiEquiv
  change (∑ j : ι, (Pi.single i v : ι → V) j ⊗ₜ[MonoidAlgebra K G]
    (Pi.single j 1 : ι → MonoidAlgebra K G)) = _
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

/-- Finite-dimensionality over `K` of `V ⊗_{K[G]} M` when `V` is finite-dimensional over `K` and
`M` is finitely generated over `K[G]`. -/
scoped instance instFiniteDimensionalArtinTensor {K G V M : Type*} [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] [Module.Finite (MonoidAlgebra K G) M] :
    FiniteDimensional K (ArtinTensor K G V M) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (MonoidAlgebra K G) M
  have hsurj : Function.Surjective (artinTensorMap K G V p) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v m =>
      obtain ⟨x, rfl⟩ := hp m
      exact ⟨v ⊗ₜ x, artinTensorMap_tmul p v x⟩
    | add x y hx hy =>
      obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy
      exact ⟨ax + ay, map_add _ ax ay⟩
  have _ : FiniteDimensional K (ArtinTensor K G V (Fin n → MonoidAlgebra K G)) :=
    Module.Finite.equiv (artinTensorPiEquiv K G V (Fin n)).symm
  exact Module.Finite.of_surjective (artinTensorMap K G V p) hsurj

private def piBasisProd {K V μ ν : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [Fintype μ] [Fintype ν] (b : Module.Basis ν K V) :
    Module.Basis (μ × ν) K (μ → V) := by
  classical
  exact Module.Basis.ofRepr
    { toFun := fun g ↦ Finsupp.equivFunOnFinite.symm fun p ↦ b.repr (g p.1) p.2
      invFun := fun c i ↦ ∑ k : ν, c (i, k) • b k
      left_inv := fun g ↦ funext fun i ↦ by
        change (∑ k : ν, b.repr (g i) k • b k) = g i
        exact b.sum_repr (g i)
      right_inv := fun c ↦ by
        ext ⟨i, k⟩
        simp [map_sum, Finsupp.single_apply]
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp }

@[simp] private lemma piBasisProd_apply {K V μ ν : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (b : Module.Basis ν K V) (p : μ × ν) :
    piBasisProd b p = Pi.single p.1 (b p.2) := by
  classical
  ext i
  change ∑ k : ν, (Finsupp.single p (1 : K)) (i, k) • b k = (Pi.single p.1 (b p.2) : μ → V) i
  rcases p with ⟨i₀, k₀⟩
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.single_eq_same, Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp
  · rw [Pi.single_eq_of_ne hi]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hi]

@[simp] private lemma piBasisProd_repr {K V μ ν : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [Fintype μ] [Fintype ν]
    (b : Module.Basis ν K V) (g : μ → V) (p : μ × ν) :
    (piBasisProd b).repr g p = b.repr (g p.1) p.2 := by
  unfold piBasisProd
  simp

/-- For any finitely generated `K[G]`-module `M` over a characteristic-zero field `K`,
`dim_K(V ⊗_{K[G]} M) = ψ_V(rank_{K[G]}(M))`. -/
theorem finrank_artinTensor_eq_artinCharLin_hsRank (K G V M : Type*) [Field K] [CharZero K]
    [CommGroup G] [Finite G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup M] [Module (MonoidAlgebra K G) M] [Module.Finite (MonoidAlgebra K G) M] :
    (Module.finrank K (ArtinTensor K G V M) : K) =
      artinCharLin K G V (hsRank (MonoidAlgebra K G) M) := by
  classical
  let R := MonoidAlgebra K G
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have _ : Module.Finite R (LinearMap.ker p) := LinearMap.finite_ker_of_comp_eq_id hs
  let N := LinearMap.ker p
  let e : (M × N) ≃ₗ[R] (Fin n → R) := LinearMap.splitProdKerEquiv p s hs
  let projMN : Module.End R (M × N) :=
    (LinearMap.id : Module.End R M).prodMap (0 : Module.End R N)
  let P : Module.End R (Fin n → R) := e.conj projMN
  have hhs : hsRank R M = LinearMap.trace R (Fin n → R) P :=
    projectiveTrace_eq_trace_of_equiv_prod e LinearMap.id
  let eTensor : (ArtinTensor K G V M × ArtinTensor K G V N) ≃ₗ[K] (Fin n → V) :=
    (artinTensorProdRight K G V M N).symm.trans
      ((artinTensorCongrRight K G V e).trans (artinTensorPiEquiv K G V (Fin n)))
  let Q : Module.End K (Fin n → V) :=
    (artinTensorPiEquiv K G V (Fin n)).conj (artinTensorMap K G V P)
  have hQ_conj : Q = eTensor.conj ((LinearMap.id : Module.End K (ArtinTensor K G V M)).prodMap
      (0 : Module.End K (ArtinTensor K G V N))) := by
    have hmap_e : artinTensorMap K G V P =
        (artinTensorCongrRight K G V e).conj (artinTensorMap K G V projMN) := by
      apply LinearMap.ext; intro z
      induction z using TensorProduct.inductionOn with
      | tmul v x => simp [P, LinearEquiv.conj_apply]
      | add x y hx hy => simp [map_add, hx, hy]
    have hmap_proj : (artinTensorProdRight K G V M N).conj (artinTensorMap K G V projMN) =
        (LinearMap.id : Module.End K (ArtinTensor K G V M)).prodMap
          (0 : Module.End K (ArtinTensor K G V N)) := by
      apply LinearMap.ext; rintro ⟨z₁, z₂⟩
      have h1 : ∀ w₁ : ArtinTensor K G V M,
          artinTensorProdRight K G V M N (artinTensorMap K G V projMN
            ((artinTensorProdRight K G V M N).symm (w₁, 0))) = (w₁, 0) := by
        intro w₁
        induction w₁ using TensorProduct.inductionOn with
        | tmul v m => simp [projMN]
        | add x y hx hy =>
          rw [show (x + y, (0 : ArtinTensor K G V N)) = (x, 0) + (y, 0) by simp,
            map_add, map_add, map_add, hx, hy]
      have h2 : ∀ w₂ : ArtinTensor K G V N,
          artinTensorProdRight K G V M N (artinTensorMap K G V projMN
            ((artinTensorProdRight K G V M N).symm (0, w₂))) = (0, 0) := by
        intro w₂
        induction w₂ using TensorProduct.inductionOn with
        | tmul v x => simp [projMN]
        | add x y hx hy =>
          rw [show ((0 : ArtinTensor K G V M), x + y) = (0, x) + (0, y) by simp,
            map_add, map_add, map_add, hx, hy]
          simp
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        show (z₁, z₂) = (z₁, 0) + (0, z₂) by simp, map_add, map_add, map_add,
        h1 z₁, h2 z₂]
      simp
    apply LinearMap.ext; intro g
    simp only [Q, eTensor, LinearEquiv.conj_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, hmap_e]
    simpa [LinearEquiv.conj_apply] using
      congrArg (fun f : Module.End K _ ↦
        artinTensorPiEquiv K G V (Fin n) (artinTensorCongrRight K G V e
          ((artinTensorProdRight K G V M N).symm (f
            (artinTensorProdRight K G V M N
              ((artinTensorCongrRight K G V e).symm
                ((artinTensorPiEquiv K G V (Fin n)).symm g))))))) hmap_proj
  have htrQ_lhs : LinearMap.trace K (Fin n → V) Q =
      (Module.finrank K (ArtinTensor K G V M) : K) := by
    rw [hQ_conj, LinearMap.trace_conj', LinearMap.trace_prodMap', LinearMap.trace_id,
      map_zero, add_zero]
  let bR := Pi.basisFun R (Fin n)
  let MP := LinearMap.toMatrix bR bR P
  have hhs_sum : hsRank R M = ∑ i : Fin n, MP i i := by
    rw [hhs, LinearMap.trace_eq_matrix_trace R bR]; rfl
  let bV := Module.finBasis K V
  let bFV := piBasisProd (μ := Fin n) bV
  have hQ_apply : ∀ (i : Fin n) (k : Fin (Module.finrank K V)) (j : Fin n),
      Q (Pi.single j (bV k)) i = MP j j • (if i = j then bV k else 0) +
        if i = j then 0 else (P (Pi.single j 1) i) • bV k := by
    intro i k j
    have hQ1 : Q (Pi.single j (bV k)) i = (P (Pi.single j 1) i) • bV k := by
      simp [Q, LinearEquiv.conj_apply]
    have hMP : P (Pi.single j 1) j = MP j j := by
      simp [MP, bR]
    rw [hQ1]
    by_cases hij : i = j
    · subst hij; simp [hMP]
    · simp [hij]
  have htrQ_rhs : LinearMap.trace K (Fin n → V) Q =
      ∑ i : Fin n, artinCharLin K G V (MP i i) := by
    rw [LinearMap.trace_eq_matrix_trace K bFV]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [artinCharLin_def, LinearMap.trace_eq_matrix_trace K bV]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [piBasisProd_apply, piBasisProd_repr]
    dsimp only
    have hdiag : Q (Pi.single i (bV k)) i = MP i i • bV k := by
      have h := hQ_apply i k i; simpa using h
    rw [hdiag]; rfl
  rw [← htrQ_lhs, htrQ_rhs, hhs_sum, map_sum]

/-- Twisted `0`-chain space `T_V(C₀(Y)) = V ⊗_{K[G]} C₀(Y)`. -/
abbrev artinChain0 (K G : Type*) [CommRing K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] (V : Type*) [AddCommGroup V]
    [Module (MonoidAlgebra K G) V] : Type _ :=
  ArtinTensor K G V (EquivChain0 K G Y)

/-- Twisted `1`-chain space `T_V(C₁(Y)) = V ⊗_{K[G]} C₁(Y)`. -/
abbrev artinChain1 (K G : Type*) [CommRing K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.E] (V : Type*) [AddCommGroup V]
    [Module (MonoidAlgebra K G) V] : Type _ :=
  ArtinTensor K G V (EquivChain1 K G Y)

/-- Twisted cellular boundary map `∂_V = id_V ⊗ ∂ : T_V(C₁(Y)) →ₗ[K] T_V(C₀(Y))`. -/
def artinBoundaryMap (K G : Type*) [CommRing K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinChain1 K G Y V →ₗ[K] artinChain0 K G Y V :=
  artinTensorMap K G V (equivBoundaryMap K G Y)

/-- Artin Euler characteristic `χ_V(Y) = dim_K(T_V(C₀(Y))) - dim_K(T_V(C₁(Y)))`. -/
def artinEulerChar (K G : Type*) [Field K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] : ℤ :=
  (Module.finrank K (artinChain0 K G Y V) : ℤ) -
    (Module.finrank K (artinChain1 K G Y V) : ℤ)

/-- Unfolding equation for `artinEulerChar`. -/
theorem artinEulerChar_def (K G : Type*) [Field K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E]
    (V : Type*) [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinEulerChar K G Y V =
      (Module.finrank K (artinChain0 K G Y V) : ℤ) -
        (Module.finrank K (artinChain1 K G Y V) : ℤ) := by
  unfold artinEulerChar; rfl

/-- Complex specialization `χ_V(Y)` of `artinEulerChar`. -/
abbrev artinEulerCharC (G : Type*) [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E]
    (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (MonoidAlgebra ℂ G) V] [IsScalarTower ℂ (MonoidAlgebra ℂ G) V] : ℤ :=
  artinEulerChar ℂ G Y V

/-- Homology Euler-Poincaré formula `χ_V(Y) = dim_K(coker ∂_V) - dim_K(ker ∂_V)`. -/
theorem artinEulerChar_eq_homology (K G : Type*) [Field K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    artinEulerChar K G Y V =
      (Module.finrank K (artinChain0 K G Y V ⧸ LinearMap.range (artinBoundaryMap K G Y V)) : ℤ) -
        (Module.finrank K (LinearMap.ker (artinBoundaryMap K G Y V)) : ℤ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (artinBoundaryMap K G Y V)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (artinBoundaryMap K G Y V))
  rw [artinEulerChar_def]
  omega

/-- Invariance of `artinEulerChar` under `K[G]`-linear isomorphism. -/
theorem artinEulerChar_congr {K G : Type*} [Field K] [CommGroup G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    artinEulerChar K G Y V₁ = artinEulerChar K G Y V₂ := by
  rw [artinEulerChar_def, artinEulerChar_def,
    (artinTensorCongrLeft e (EquivChain0 K G Y)).finrank_eq,
    (artinTensorCongrLeft e (EquivChain1 K G Y)).finrank_eq]

/-- Character evaluation of a subgroup idempotent: `ψ(e_H) = 1` if `H ≤ ker ψ` and `0`
otherwise. -/
theorem charAlgHom_subgroupIdem {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (ψ : DualChars K G) (H : Subgroup G) [Decidable (H ≤ ψ.ker)] :
    charAlgHom ψ (subgroupIdem K H) = if H ≤ ψ.ker then 1 else 0 := by
  classical
  have hH : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, map_smul, smul_eq_mul]
  change (Nat.card H : K)⁻¹ * ψ.charEval (TauCeti.subgroupCharSum (1 : G →* K) H) = _
  split_ifs with hle
  · rw [MonoidHom.charEval_subgroupCharSum_one_of_le_ker ψ H hle, inv_mul_cancel₀ hH]
  · rw [MonoidHom.charEval_subgroupCharSum_one_eq_zero ψ H hle, mul_zero]

/-- Number `r₁(ψ) = |{s ∈ O_X : G_s ⊈ ker ψ}|` of oriented quotient edges whose stabilizer is not
contained in `ker ψ`. -/
def ramifiedOrientationCount {K G : Type*} [Field K] [CommGroup G] {Y : SerreGraph}
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [ActsWithoutInversion G Y]
    (O : Set (quotientGraph G Y).E) (ψ : DualChars K G) : ℕ :=
  Nat.card {s : O // ¬ (orbitStabilizer G s.1 ≤ ψ.ker)}

/-- Artin Euler characteristic identity `χ_V(Y) = ψ_V(χ_{K[G]}(Y))` for any Artin representation
`V` of a finite abelian group `G` over a characteristic-zero field `K`. -/
theorem art_eul_char (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    (artinEulerChar K G Y V : K) = artinCharLin K G V (equivEulerChar K G Y) := by
  rw [artinEulerChar_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    finrank_artinTensor_eq_artinCharLin_hsRank, finrank_artinTensor_eq_artinCharLin_hsRank,
    ← map_sub, ← equivEulerChar_def]

/-- Explicit one-dimensional Artin Euler characteristic formula
`χ_ψ(Y) = χ(X) - r₀(ψ) + r₁(ψ)` for any orientation `O` of `X = Y_G`. -/
theorem art_eul_char_charRep (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Finite G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y]
    [Finite Y.V] [Finite Y.E]
    {O : Set (quotientGraph G Y).E} (hO : (quotientGraph G Y).IsOrientation O)
    (ψ : DualChars K G) :
    artinEulerChar K G Y (CharRep K ψ) =
      eulerChar (quotientGraph G Y) -
        (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : ℤ) +
        (ramifiedOrientationCount O ψ : ℤ) := by
  classical
  let _ := Fintype.ofFinite G
  let instFV : Fintype (MulAction.orbitRel.Quotient G Y.V) := Fintype.ofFinite _
  let _ : Fintype (quotientGraph G Y).V := instFV
  have _ : Finite (quotientGraph G Y).E := Quotient.finite (MulAction.orbitRel G Y.E)
  let _ := Fintype.ofFinite O
  apply Int.cast_injective (α := K)
  rw [art_eul_char, artinCharLin_charRep, exp_equi_euler_char K G Y hO]
  change charAlgHom ψ ((∑ v : MulAction.orbitRel.Quotient G Y.V,
      subgroupIdem K (orbitStabilizer G v)) -
      ∑ s : O, subgroupIdem K (orbitStabilizer G s.1)) = _
  rw [map_sub, map_sum, map_sum]
  simp_rw [charAlgHom_subgroupIdem]
  have hV : (∑ v : MulAction.orbitRel.Quotient G Y.V,
      (if orbitStabilizer G v ≤ ψ.ker then (1 : K) else 0)) =
      (Fintype.card (MulAction.orbitRel.Quotient G Y.V) : K) -
        (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : K) := by
    let pV : MulAction.orbitRel.Quotient G Y.V → Prop := fun v ↦ ¬ (orbitStabilizer G v ≤ ψ.ker)
    have hsdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset pV (Finset.univ : Finset (MulAction.orbitRel.Quotient G Y.V)))
    have hfilt : Finset.univ \ Finset.univ.filter pV =
        Finset.univ.filter (fun v : MulAction.orbitRel.Quotient G Y.V ↦
          orbitStabilizer G v ≤ ψ.ker) := by
      ext v; simp [pV]
    rw [hfilt] at hsdiff
    rw [Finset.sum_boole]
    have hram : ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ =
        (Finset.univ.filter pV).card := by
      rw [ramifiedOrbitCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hram]
    have hcast : ((Finset.univ.filter
        (fun v : MulAction.orbitRel.Quotient G Y.V ↦ orbitStabilizer G v ≤ ψ.ker)).card : K) +
        ((Finset.univ.filter pV).card : K) =
        (Fintype.card (MulAction.orbitRel.Quotient G Y.V) : K) := by
      exact_mod_cast hsdiff
    exact eq_sub_of_add_eq hcast
  have hE : (∑ s : O, (if orbitStabilizer G s.1 ≤ ψ.ker then (1 : K) else 0)) =
      (Nat.card (quotientGraph G Y).GeomEdge : K) - (ramifiedOrientationCount O ψ : K) := by
    let pE : O → Prop := fun s ↦ ¬ (orbitStabilizer G s.1 ≤ ψ.ker)
    have hsdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset pE (Finset.univ : Finset O))
    have hfilt : Finset.univ \ Finset.univ.filter pE =
        Finset.univ.filter (fun s : O ↦ orbitStabilizer G s.1 ≤ ψ.ker) := by
      ext s; simp [pE]
    rw [hfilt] at hsdiff
    rw [Finset.sum_boole]
    have hramE : ramifiedOrientationCount O ψ = (Finset.univ.filter pE).card := by
      unfold ramifiedOrientationCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hgeom : Nat.card (quotientGraph G Y).GeomEdge = Fintype.card O := by
      rw [← card_isOrientation_eq_card_geomEdge _ hO, Nat.card_eq_fintype_card]
    rw [hramE, hgeom]
    have hcast : ((Finset.univ.filter (fun s : O ↦ orbitStabilizer G s.1 ≤ ψ.ker)).card : K) +
        ((Finset.univ.filter pE).card : K) = (Fintype.card O : K) := by
      exact_mod_cast hsdiff
    exact eq_sub_of_add_eq hcast
  rw [hV, hE, eul_form (quotientGraph G Y)]
  change (Fintype.card (quotientGraph G Y).V : K) -
      (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : K) -
      ((Nat.card (quotientGraph G Y).GeomEdge : K) - (ramifiedOrientationCount O ψ : K)) = _
  push_cast
  ring

/-- Free-dart specialization `χ_ψ(Y) = χ(X) - r₀(ψ)` when `G` acts freely on directed edges of
`Y`. -/
theorem art_eul_char_charRep_free (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Finite G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] (ψ : DualChars K G) :
    artinEulerChar K G Y (CharRep K ψ) =
      eulerChar (quotientGraph G Y) -
        (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : ℤ) := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation (quotientGraph G Y)
  rw [art_eul_char_charRep K G Y hO ψ]
  have hr1 : ramifiedOrientationCount O ψ = 0 := by
    rw [ramifiedOrientationCount]
    have _ : IsEmpty {s : O // ¬ (orbitStabilizer G s.1 ≤ ψ.ker)} :=
      ⟨fun ⟨s, hs⟩ ↦ hs (by
        have hbot : orbitStabilizer G (s.1 : MulAction.orbitRel.Quotient G Y.E) = ⊥ :=
          orbitStabilizer_dart_eq_bot s.1
        rw [hbot]; exact bot_le)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  simp [hr1]

/-- Irreducible Artin Euler characteristic formula `χ_V(Y) = χ(X) - r₀(ψ) + r₁(ψ)` for any simple
`K[G]`-module `V` with character `ψ`. -/
theorem art_eul_char_simple (K G : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Finite G]
    (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y]
    [Finite Y.V] [Finite Y.E]
    {O : Set (quotientGraph G Y).E} (hO : (quotientGraph G Y).IsOrientation O)
    (V : Type*) [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] [IsSimpleModule (MonoidAlgebra K G) V]
    {ψ : DualChars K G} (hψ : artinCharLin K G V = (charAlgHom ψ).toLinearMap) :
    artinEulerChar K G Y V =
      eulerChar (quotientGraph G Y) -
        (ramifiedOrbitCount (K := K) (G := G) (T := Y.V) ψ : ℤ) +
        (ramifiedOrientationCount O ψ : ℤ) := by
  obtain ⟨ψ₀, ⟨e₀⟩, _⟩ := existsUnique_charRep_equiv_of_isSimpleModule (K := K) (G := G) V
  have hchar : (charAlgHom ψ).toLinearMap = (charAlgHom ψ₀).toLinearMap := by
    rw [← hψ, artinCharLin_congr K G e₀, artinCharLin_charRep]
  have hψ_eq : ψ = ψ₀ := by
    ext g
    simpa using DFunLike.congr_fun hchar (MonoidAlgebra.single g 1)
  subst hψ_eq
  rw [artinEulerChar_congr Y e₀, art_eul_char_charRep K G Y hO ψ]

end ArtinTensorAndEulerChar

/-! ### §5.2 The Function $\sigma_V$ and Induced Representations -/

section SigmaMap

/-- Finite generation of `ModulePowerSeries K V` over `K⟦X⟧` when `V` is finite-dimensional over
`K`. -/
scoped instance instModuleFiniteModulePowerSeriesField (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Module.Finite K⟦X⟧ (ModulePowerSeries K V) :=
  Module.Finite.of_basis (ModulePowerSeries.basis (Module.finBasis K V))

/-- Freeness of `ModulePowerSeries K V` over `K⟦X⟧` when `V` is finite-dimensional over `K`. -/
scoped instance instModuleFreeModulePowerSeriesField (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Module.Free K⟦X⟧ (ModulePowerSeries K V) :=
  Module.Free.of_basis (ModulePowerSeries.basis (Module.finBasis K V))

/-- Freeness of `ModulePoly K V` over `K[X]` when `V` is finite-dimensional over `K`. -/
scoped instance instModuleFreeModulePolyField (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Module.Free K[X] (ModulePoly K V) :=
  Module.Free.of_basis (ModulePoly.basis (Module.finBasis K V))

/-- Canonical `R⟦X⟧`-linear direct-sum equivalence
`(M⟦u⟧ × N⟦u⟧) ≃ₗ[R⟦u⟧] (M × N)⟦u⟧`. -/
def modulePowerSeriesProdEquiv (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (ModulePowerSeries R M × ModulePowerSeries R N) ≃ₗ[R⟦X⟧] ModulePowerSeries R (M × N) where
  toFun p := ModulePowerSeries.map (LinearMap.inl R M N) p.1 +
    ModulePowerSeries.map (LinearMap.inr R M N) p.2
  invFun z := (ModulePowerSeries.map (LinearMap.fst R M N) z,
    ModulePowerSeries.map (LinearMap.snd R M N) z)
  left_inv := fun ⟨_, _⟩ ↦ by refine Prod.ext ?_ ?_ <;> (ext k; simp)
  right_inv _ := by ext k <;> simp
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext k <;> simp
  map_smul' := fun _ ⟨_, _⟩ ↦ by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_add]

@[simp] theorem coeff_modulePowerSeriesProdEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : ModulePowerSeries R M × ModulePowerSeries R N) (k : ℕ) :
    (modulePowerSeriesProdEquiv R M N p).coeff k = (p.1.coeff k, p.2.coeff k) := by
  unfold modulePowerSeriesProdEquiv; simp

@[simp] theorem coeff_fst_modulePowerSeriesProdEquiv_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (z : ModulePowerSeries R (M × N)) (k : ℕ) :
    ((modulePowerSeriesProdEquiv R M N).symm z).1.coeff k = (z.coeff k).1 := by
  unfold modulePowerSeriesProdEquiv; simp

@[simp] theorem coeff_snd_modulePowerSeriesProdEquiv_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (z : ModulePowerSeries R (M × N)) (k : ℕ) :
    ((modulePowerSeriesProdEquiv R M N).symm z).2.coeff k = (z.coeff k).2 := by
  unfold modulePowerSeriesProdEquiv; simp

/-- Multiplicative determinant map `σ_V : K[G]⟦u⟧ →* K⟦u⟧` defined as
`det_{K⟦u⟧} ∘ ω_V ∘ ρ_V`. -/
def sigmaMap (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    PowerSeries (MonoidAlgebra K G) →* K⟦X⟧ :=
  LinearMap.projectiveDet.comp ((omegaPowerSeries K V).toAlgHom.toRingHom.toMonoidHom.comp
    (powerSeriesMapAlgHom (artinRepAlgHom K G V)).toRingHom.toMonoidHom)

/-- Unfolding equation for `sigmaMap`. -/
theorem sigmaMap_apply (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (F : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G V F =
      LinearMap.det (omegaPowerSeries K V (powerSeriesMapAlgHom (artinRepAlgHom K G V) F)) :=
  LinearMap.projectiveDet_eq_det _

/-- Polynomial multiplicative determinant map `σ_V : K[G][u] →* K[u]` defined as
`det_{K[u]} ∘ ω_V ∘ ρ_V`. -/
def sigmaPolyMap (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V] :
    Polynomial (MonoidAlgebra K G) →* K[X] :=
  LinearMap.det.comp ((omegaPoly K V).toAlgHom.toRingHom.toMonoidHom.comp
    (polyMapAlgHom (artinRepAlgHom K G V)).toRingHom.toMonoidHom)

/-- Unfolding equation for `sigmaPolyMap`. -/
theorem sigmaPolyMap_apply (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (P : Polynomial (MonoidAlgebra K G)) :
    sigmaPolyMap K G V P =
      LinearMap.det (omegaPoly K V (polyMapAlgHom (artinRepAlgHom K G V) P)) := by
  unfold sigmaPolyMap; rfl

private lemma coeff_repr_modulePowerSeriesBasis {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι]
    (b : Module.Basis ι R M) (x : ModulePowerSeries R M) (i : ι) (k : ℕ) :
    PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x i) = b.repr (x.coeff k) i := by
  classical
  have hz := congrArg (fun w : ModulePowerSeries R M ↦ (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
    (b.repr (w.coeff k))) ((ModulePowerSeries.basis b).sum_repr x).symm
  have hsum : (∑ j : ι, (ModulePowerSeries.basis b).repr x j • ModulePowerSeries.basis b j).coeff k
      = ∑ j : ι, PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x j) • b j := by
    rw [ModulePowerSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ModulePowerSeries.basis_apply, ModulePowerSeries.coeff_smul,
      Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
    · simp
    · have h2 : pq.2 ≠ 0 :=
        fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
      simp [h2]
  rw [hsum, map_sum, map_sum] at hz
  have hrhs : (∑ j : ι, (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
      (b.repr (PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x j) • b j))) =
      PowerSeries.coeff k ((ModulePowerSeries.basis b).repr x i) := by
    simp_rw [Finsupp.lapply_apply, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  simpa [Finsupp.lapply_apply] using hrhs.symm.trans hz.symm

private lemma coeff_toMatrix_omegaPowerSeries {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (F : PowerSeries (Module.End R M)) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k
      (LinearMap.toMatrix (ModulePowerSeries.basis b) (ModulePowerSeries.basis b)
        (omegaPowerSeries R M F) i j) =
      LinearMap.toMatrix b b (PowerSeries.coeff k F) i j := by
  rw [LinearMap.toMatrix_apply, coeff_repr_modulePowerSeriesBasis, ModulePowerSeries.basis_apply,
    coeff_omegaPowerSeries_apply, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
  · simp [LinearMap.toMatrix_apply]
  · have h2 : pq.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
    simp [h2]

private lemma coeff_repr_modulePolyBasis {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite ι]
    (b : Module.Basis ι R M) (x : ModulePoly R M) (i : ι) (k : ℕ) :
    ((ModulePoly.basis b).repr x i).coeff k = b.repr (x.coeff k) i := by
  classical
  cases nonempty_fintype ι
  have hz := congrArg (fun w : ModulePoly R M ↦ (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
    (b.repr (w.coeff k))) ((ModulePoly.basis b).sum_repr x).symm
  have hsum : (∑ j : ι, (ModulePoly.basis b).repr x j • ModulePoly.basis b j).coeff k =
      ∑ j : ι, ((ModulePoly.basis b).repr x j).coeff k • b j := by
    have hps := congrArg (fun w : ModulePowerSeries R M ↦ w.coeff k)
      (map_sum (ModulePoly.toPowerSeries (R := R) (M := M))
        (fun j : ι ↦ (ModulePoly.basis b).repr x j • ModulePoly.basis b j) Finset.univ)
    simp only [ModulePoly.coeff_toPowerSeries, ModulePowerSeries.coeff_sum] at hps
    rw [hps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ModulePoly.basis_apply, ← ModulePoly.coeff_toPowerSeries, map_smul]
    change (((ModulePoly.basis b).repr x j : R⟦X⟧) •
      ModulePoly.toPowerSeries (ModulePoly.ofModule R M (b j))).coeff k = _
    rw [ModulePowerSeries.coeff_smul, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
    · simp [PolynomialModule.lsingle_apply]
    · have h2 : pq.2 ≠ 0 :=
        fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
      simp [PolynomialModule.lsingle_apply, h2.symm]
  rw [hsum, map_sum, map_sum] at hz
  have hrhs : (∑ j : ι, (Finsupp.lapply i : (ι →₀ R) →ₗ[R] R)
      (b.repr (((ModulePoly.basis b).repr x j).coeff k • b j))) =
      ((ModulePoly.basis b).repr x i).coeff k := by
    simp_rw [Finsupp.lapply_apply, LinearEquiv.map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  simpa [Finsupp.lapply_apply] using hrhs.symm.trans hz.symm

private lemma coeff_toMatrix_omegaPoly {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (P : Polynomial (Module.End R M)) (i j : ι) (k : ℕ) :
    (LinearMap.toMatrix (ModulePoly.basis b) (ModulePoly.basis b)
      (omegaPoly R M P) i j).coeff k =
      LinearMap.toMatrix b b (P.coeff k) i j := by
  rw [LinearMap.toMatrix_apply, coeff_repr_modulePolyBasis, ModulePoly.basis_apply,
    coeff_omegaPoly_apply, Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_) (by simp)]
  · simp [PolynomialModule.lsingle_apply, LinearMap.toMatrix_apply]
  · have h2 : pq.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hpq; omega) h0)
    simp [PolynomialModule.lsingle_apply, h2.symm]

/-- Compatibility of `sigmaMap` and `sigmaPolyMap` under the inclusion
`K[G][u] ↪ K[G]⟦u⟧` (`σ_V(K[G][u]) ⊆ K[u]`). -/
@[simp] theorem sigmaMap_coe_poly (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (P : Polynomial (MonoidAlgebra K G)) :
    sigmaMap K G V (P : PowerSeries (MonoidAlgebra K G)) = (sigmaPolyMap K G V P : K⟦X⟧) := by
  classical
  let b := Module.finBasis K V
  rw [sigmaMap_apply, sigmaPolyMap_apply, ← LinearMap.det_toMatrix (ModulePowerSeries.basis b),
    ← LinearMap.det_toMatrix (ModulePoly.basis b)]
  change _ = algebraMap K[X] K⟦X⟧ _
  rw [RingHom.map_det (algebraMap K[X] K⟦X⟧)]
  congr 1
  ext i j k
  rw [coeff_toMatrix_omegaPowerSeries, RingHom.mapMatrix_apply, Matrix.map_apply]
  change _ = PowerSeries.coeff k
    ((LinearMap.toMatrix (ModulePoly.basis b) (ModulePoly.basis b)
      (omegaPoly K V (polyMapAlgHom (artinRepAlgHom K G V) P)) i j : K[X]) : K⟦X⟧)
  rw [Polynomial.coeff_coe, coeff_toMatrix_omegaPoly]
  simp

/-- Constant term of `σ_V(F)` equals `det_K(ρ_V(F(0)))`. -/
theorem constantCoeff_sigmaMap (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (F : PowerSeries (MonoidAlgebra K G)) :
    PowerSeries.constantCoeff (sigmaMap K G V F) =
      LinearMap.det (artinRepAlgHom K G V (PowerSeries.constantCoeff F)) := by
  classical
  let b := Module.finBasis K V
  rw [sigmaMap_apply, ← LinearMap.det_toMatrix (ModulePowerSeries.basis b),
    (PowerSeries.constantCoeff (R := K)).map_det, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_toMatrix_omegaPowerSeries]
  simp

/-- If `F ∈ 1 + u K[G]⟦u⟧`, then `σ_V(F) ∈ 1 + u K⟦u⟧`. -/
theorem constantCoeff_sigmaMap_of_eq_one {K G V : Type*} [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    {F : PowerSeries (MonoidAlgebra K G)} (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.constantCoeff (sigmaMap K G V F) = 1 := by
  rw [constantCoeff_sigmaMap, hF, map_one, map_one]

/-- Constant coefficient of `sigmaPolyMap K G V P` equals `det_K(ρ_V(P.coeff 0))`. -/
theorem coeff_zero_sigmaPolyMap (K G V : Type*) [Field K] [CommGroup G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (P : Polynomial (MonoidAlgebra K G)) :
    (sigmaPolyMap K G V P).coeff 0 = LinearMap.det (artinRepAlgHom K G V (P.coeff 0)) := by
  rw [← Polynomial.constantCoeff_coe, ← sigmaMap_coe_poly, constantCoeff_sigmaMap,
    Polynomial.constantCoeff_coe]

/-- Isomorphic Artin representations `V₁ ≃ₗ[K[G]] V₂` induce equal determinant maps
`σ_{V₁} = σ_{V₂}` on formal power series. -/
theorem det_up_to_iso {K G V₁ V₂ : Type*} [Field K] [CommGroup G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    sigmaMap K G V₁ = sigmaMap K G V₂ := by
  classical
  apply MonoidHom.ext; intro F
  let b₁ := Module.finBasis K V₁
  let b₂ := b₁.map (e.restrictScalars K)
  rw [sigmaMap_apply, sigmaMap_apply,
    ← LinearMap.det_toMatrix (ModulePowerSeries.basis b₁),
    ← LinearMap.det_toMatrix (ModulePowerSeries.basis b₂)]
  congr 1
  ext i j k
  rw [coeff_toMatrix_omegaPowerSeries, coeff_toMatrix_omegaPowerSeries]
  simp only [powerSeriesMapAlgHom_apply, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, LinearMap.toMatrix_apply, b₂, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_symm_apply]
  congr 2
  rw [artinRepAlgHom_apply, artinRepAlgHom_apply, ← e.map_smul, e.symm_apply_apply]

/-- Isomorphic Artin representations induce equal polynomial determinant maps
`sigmaPolyMap K G V₁ = sigmaPolyMap K G V₂`. -/
theorem sigmaPolyMap_congr {K G V₁ V₂ : Type*} [Field K] [CommGroup G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (e : V₁ ≃ₗ[MonoidAlgebra K G] V₂) :
    sigmaPolyMap K G V₁ = sigmaPolyMap K G V₂ := by
  apply MonoidHom.ext; intro P; ext k
  have hps := congrArg (fun f : PowerSeries (MonoidAlgebra K G) →* K⟦X⟧ ↦
    PowerSeries.coeff k (f (P : PowerSeries (MonoidAlgebra K G)))) (det_up_to_iso e)
  simpa [sigmaMap_coe_poly] using hps

/-- For the one-dimensional module `CharRep K ψ`, `σ_{K_ψ}` equals the coefficientwise
`K⟦u⟧`-algebra morphism induced by `ψ : K[G] →ₐ[K] K`. -/
@[simp] theorem sigma_irr_charRep {K G : Type*} [Field K] [CommGroup G]
    (ψ : DualChars K G) (F : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G (CharRep K ψ) F = PowerSeries.map (charAlgHom ψ).toRingHom F := by
  rw [sigmaMap_apply, ← LinearMap.det_toMatrix (ModulePowerSeries.basis (CharRep.basis ψ)),
    Matrix.det_unique]
  ext k; rw [coeff_toMatrix_omegaPowerSeries]
  simp only [powerSeriesMapAlgHom_apply, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, LinearMap.toMatrix_apply, artinRepAlgHom_apply]
  change ((CharRep.basis ψ).repr (PowerSeries.coeff k F • CharRep.basis ψ ())) () =
    charAlgHom ψ (PowerSeries.coeff k F)
  have hsmul : PowerSeries.coeff k F • CharRep.basis ψ () =
      charAlgHom ψ (PowerSeries.coeff k F) • CharRep.basis ψ () := by ext; simp
  rw [hsmul, LinearEquiv.map_smul, (CharRep.basis ψ).repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same]

/-- Polynomial specialization of `sigma_irr_charRep` on `K[G][u]`. -/
@[simp] theorem sigmaPolyMap_charRep {K G : Type*} [Field K] [CommGroup G]
    (ψ : DualChars K G) (P : Polynomial (MonoidAlgebra K G)) :
    sigmaPolyMap K G (CharRep K ψ) P = Polynomial.map (charAlgHom ψ).toRingHom P := by
  ext k
  have h := congrArg (PowerSeries.coeff k)
    (sigma_irr_charRep ψ (P : PowerSeries (MonoidAlgebra K G)))
  rw [sigmaMap_coe_poly, Polynomial.coeff_coe] at h; simpa using h

/-- Over an algebraically closed field of characteristic zero, if `V` is a simple `K[G]`-module
with character `ψ`, then `σ_V` coincides with the `K⟦u⟧`-algebra morphism `ψ : K[G]⟦u⟧ →ₐ[K⟦u⟧]
K⟦u⟧`. -/
theorem sigma_irr {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K] [CommGroup G] [Finite G]
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [IsSimpleModule (MonoidAlgebra K G) V]
    {ψ : DualChars K G} (hψ : artinCharLin K G V = (charAlgHom ψ).toLinearMap)
    (F : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G V F = powerSeriesMapAlgHom (charAlgHom ψ) F := by
  obtain ⟨ψ₀, ⟨e₀⟩, _⟩ := existsUnique_charRep_equiv_of_isSimpleModule (K := K) (G := G) V
  have hchar : (charAlgHom ψ).toLinearMap = (charAlgHom ψ₀).toLinearMap := by
    rw [← hψ, artinCharLin_congr K G e₀, artinCharLin_charRep]
  have hψ_eq : ψ = ψ₀ := by
    ext g; simpa using DFunLike.congr_fun hchar (MonoidAlgebra.single g 1)
  subst hψ_eq
  rw [DFunLike.congr_fun (det_up_to_iso e₀) F, sigma_irr_charRep, powerSeriesMapAlgHom_apply]

/-- Direct-sum multiplicativity `σ_{V₁ ⊕ V₂} = σ_{V₁} · σ_{V₂}` on formal power series. -/
theorem mult_det (K G V₁ V₂ : Type*) [Field K] [CommGroup G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (F : PowerSeries (MonoidAlgebra K G)) :
    sigmaMap K G (V₁ × V₂) F = sigmaMap K G V₁ F * sigmaMap K G V₂ F := by
  let eProd := modulePowerSeriesProdEquiv K V₁ V₂
  let f₁ := omegaPowerSeries K V₁ (powerSeriesMapAlgHom (artinRepAlgHom K G V₁) F)
  let f₂ := omegaPowerSeries K V₂ (powerSeriesMapAlgHom (artinRepAlgHom K G V₂) F)
  have hconj : omegaPowerSeries K (V₁ × V₂)
      (powerSeriesMapAlgHom (artinRepAlgHom K G (V₁ × V₂)) F) = eProd.conj (f₁.prodMap f₂) := by
    apply LinearMap.ext; intro z; apply ModulePowerSeries.ext; intro k
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      coeff_modulePowerSeriesProdEquiv, LinearMap.prodMap_apply,
      coeff_omegaPowerSeries_apply]
    refine Prod.ext ?_ ?_
    · simp only [f₁, eProd, Prod.fst_sum, coeff_omegaPowerSeries_apply,
        coeff_fst_modulePowerSeriesProdEquiv_symm, powerSeriesMapAlgHom_apply,
        PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, artinRepAlgHom_apply]
      rfl
    · simp only [f₂, eProd, Prod.snd_sum, coeff_omegaPowerSeries_apply,
        coeff_snd_modulePowerSeriesProdEquiv_symm, powerSeriesMapAlgHom_apply,
        PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, artinRepAlgHom_apply]
      rfl
  rw [sigmaMap_apply, sigmaMap_apply, sigmaMap_apply, hconj,
    ← LinearMap.projectiveDet_eq_det, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.projectiveDet_conj, LinearMap.projectiveDet_prodMap,
    LinearMap.projectiveDet_eq_det, LinearMap.projectiveDet_eq_det]

/-- Direct-sum multiplicativity of `sigmaPolyMap` on polynomials. -/
theorem sigmaPolyMap_prod (K G V₁ V₂ : Type*) [Field K] [CommGroup G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [Module (MonoidAlgebra K G) V₁] [IsScalarTower K (MonoidAlgebra K G) V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [Module (MonoidAlgebra K G) V₂] [IsScalarTower K (MonoidAlgebra K G) V₂]
    (P : Polynomial (MonoidAlgebra K G)) :
    sigmaPolyMap K G (V₁ × V₂) P = sigmaPolyMap K G V₁ P * sigmaPolyMap K G V₂ P := by
  ext k
  have h := congrArg (PowerSeries.coeff k)
    (mult_det K G V₁ V₂ (P : PowerSeries (MonoidAlgebra K G)))
  rw [sigmaMap_coe_poly, sigmaMap_coe_poly, sigmaMap_coe_poly, ← Polynomial.coe_mul,
    Polynomial.coeff_coe, Polynomial.coeff_coe] at h
  exact h

end SigmaMap

section IndModule

/-- Natural `K`-algebra inclusion `K[H] →ₐ[K] K[G]` induced by `H ≤ G`. -/
@[expose] def subgroupAlgHom (K : Type*) [CommSemiring K] {G : Type*} [Group G]
    (H : Subgroup G) : MonoidAlgebra K H →ₐ[K] MonoidAlgebra K G :=
  MonoidAlgebra.mapDomainAlgHom K K H.subtype

@[simp] theorem subgroupAlgHom_single (K : Type*) [CommSemiring K] {G : Type*} [Group G]
    (H : Subgroup G) (h : H) (c : K) :
    subgroupAlgHom K H (MonoidAlgebra.single h c) = MonoidAlgebra.single (h : G) c := by
  simp [subgroupAlgHom]

/-- `K[H]`-algebra structure on `K[G]` induced by `subgroupAlgHom K H`. -/
scoped instance instAlgebraSubgroupMonoidAlgebra {K G : Type*} [CommSemiring K] [CommGroup G]
    {H : Subgroup G} : Algebra (MonoidAlgebra K H) (MonoidAlgebra K G) :=
  (subgroupAlgHom K H).toRingHom.toAlgebra

/-- Scalar tower compatibility `K → K[H] → K[G]` for `instAlgebraSubgroupMonoidAlgebra`. -/
scoped instance instIsScalarTowerSubgroupMonoidAlgebra {K G : Type*} [CommSemiring K]
    [CommGroup G] {H : Subgroup G} :
    IsScalarTower K (MonoidAlgebra K H) (MonoidAlgebra K G) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K (MonoidAlgebra K G) c =
      subgroupAlgHom K H (algebraMap K (MonoidAlgebra K H) c)
    rw [AlgHom.commutes]

/-- Induced `K[G]`-module `Ind_H^G(V) = K[G] ⊗_{K[H]} V` associated to a subgroup `H ≤ G` and a
`K[H]`-module `V`. -/
abbrev IndModule (K : Type*) [CommRing K] (G : Type*) [CommGroup G] (H : Subgroup G)
    (V : Type*) [AddCommGroup V] [Module (MonoidAlgebra K H) V] : Type _ :=
  MonoidAlgebra K G ⊗[MonoidAlgebra K H] V

/-- Finite-dimensionality over `K` of `IndModule K G H V` when `G` is finite and `V` is
finite-dimensional over `K`. -/
scoped instance instFiniteDimensionalIndModule {K G : Type*} [Field K] [CommGroup G] [Finite G]
    (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (MonoidAlgebra K H) V] [IsScalarTower K (MonoidAlgebra K H) V] :
    FiniteDimensional K (IndModule K G H V) := by
  classical
  let _ := Fintype.ofFinite G
  let bV := Module.finBasis K V
  let spanMap : ((G × Fin (Module.finrank K V)) →₀ K) →ₗ[K] IndModule K G H V :=
    Finsupp.linearCombination K fun p ↦
      MonoidAlgebra.single p.1 (1 : K) ⊗ₜ[MonoidAlgebra K H] bV p.2
  have hsurj : Function.Surjective spanMap := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']; intro z
    induction z using TensorProduct.inductionOn with
    | tmul r v =>
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hr₁ hr₂
      | single g c =>
        have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hv : v = ∑ k : Fin (Module.finrank K V), bV.repr v k • bV k := (bV.sum_repr v).symm
        rw [hsc, hv, TensorProduct.tmul_sum]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        have hsmul_k : (c • MonoidAlgebra.single g (1 : K)) ⊗ₜ[MonoidAlgebra K H]
            (bV.repr v k • bV k) =
            (c * bV.repr v k) • (MonoidAlgebra.single g (1 : K) ⊗ₜ[MonoidAlgebra K H] bV k) := by
          rw [← algebraMap_smul (MonoidAlgebra K H) (bV.repr v k) (bV k),
            ← TensorProduct.smul_tmul, IsScalarTower.algebraMap_smul, smul_smul, mul_comm]; rfl
        rw [hsmul_k]
        exact Submodule.smul_mem _ _ ⟨Finsupp.single (g, k) 1, by simp [spanMap]⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  exact Module.Finite.of_surjective spanMap hsurj

/-- Direct-sum `K[G]`-linear equivalence
`Ind_H^G(V₁ × V₂) ≃ₗ[K[G]] Ind_H^G(V₁) × Ind_H^G(V₂)`. -/
def indModuleProdEquiv (K G : Type*) [CommRing K] [CommGroup G] (H : Subgroup G)
    (V₁ V₂ : Type*) [AddCommGroup V₁] [Module (MonoidAlgebra K H) V₁]
    [AddCommGroup V₂] [Module (MonoidAlgebra K H) V₂] :
    IndModule K G H (V₁ × V₂) ≃ₗ[MonoidAlgebra K G]
      (IndModule K G H V₁ × IndModule K G H V₂) :=
  let R := MonoidAlgebra K H
  let A := MonoidAlgebra K G
  LinearEquiv.ofLinearMap
    ((LinearMap.baseChange A (LinearMap.fst R V₁ V₂)).prod
      (LinearMap.baseChange A (LinearMap.snd R V₁ V₂)))
    ((LinearMap.baseChange A (LinearMap.inl R V₁ V₂)).coprod
      (LinearMap.baseChange A (LinearMap.inr R V₁ V₂)))
    (LinearMap.ext fun ⟨z₁, z₂⟩ ↦ Prod.ext
      (by simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp])
      (by simp [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]))
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r p =>
        rcases p with ⟨v₁, v₂⟩
        change r ⊗ₜ[R] (v₁, (0 : V₂)) + r ⊗ₜ[R] ((0 : V₁), v₂) = r ⊗ₜ[R] (v₁, v₂)
        rw [← TensorProduct.tmul_add]; simp
      | add x y hx hy => rw [map_add, hx, hy]; rfl)

/-- Canonical `K[G]`-linear isomorphism `Ind_H^G(CharRep K ψ) ≃ₗ[K[G]] K[G] e_ψ` for any
character `ψ : DualChars K H`. -/
def indModuleCharRepEquiv (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (H : Subgroup G) (ψ : DualChars K H) :
    let _ := Fintype.ofFinite H
    IndModule K G H (CharRep K ψ) ≃ₗ[MonoidAlgebra K G]
      (Ideal.span {subgroupAlgHom K H (charIdem K ψ)} : Ideal (MonoidAlgebra K G)) := by
  let _ := Fintype.ofFinite H
  let eψG : MonoidAlgebra K G := subgroupAlgHom K H (charIdem K ψ)
  have heψG_idem : eψG * eψG = eψG := by
    change subgroupAlgHom K H (charIdem K ψ) * subgroupAlgHom K H (charIdem K ψ) = _
    rw [← map_mul, (isIdempotentElem_charIdem K ψ).eq]
  let I : Ideal (MonoidAlgebra K G) := Ideal.span {eψG}
  let bl : MonoidAlgebra K G →ₗ[MonoidAlgebra K H] CharRep K ψ →ₗ[MonoidAlgebra K H] I :=
    { toFun := fun r ↦
        { toFun := fun x ↦
            ⟨(x.val • r) * eψG, Ideal.mem_span_singleton.mpr ⟨x.val • r, mul_comm _ _⟩⟩
          map_add' := fun x y ↦ Subtype.ext (by dsimp; rw [add_smul, add_mul])
          map_smul' := fun s x ↦ Subtype.ext (by
            change ((charAlgHom ψ s * x.val) • r) * eψG =
              subgroupAlgHom K H s * ((x.val • r) * eψG)
            have hs : subgroupAlgHom K H s * eψG = charAlgHom ψ s • eψG := by
              change subgroupAlgHom K H s * subgroupAlgHom K H (charIdem K ψ) = _
              rw [← map_mul, mul_charIdem_eq_charAlgHom_smul, map_smul]
            calc ((charAlgHom ψ s * x.val) • r) * eψG
              _ = x.val • ((charAlgHom ψ s • r) * eψG) := by
                  rw [mul_comm (charAlgHom ψ s), mul_smul, smul_mul_assoc]
              _ = x.val • (r * (charAlgHom ψ s • eψG)) := by
                  rw [smul_mul_assoc, mul_smul_comm]
              _ = x.val • (r * (subgroupAlgHom K H s * eψG)) := by rw [hs]
              _ = subgroupAlgHom K H s * ((x.val • r) * eψG) := by
                  rw [mul_left_comm, ← mul_smul_comm, ← smul_mul_assoc]) }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ Subtype.ext (by dsimp; rw [smul_add, add_mul])
      map_smul' := fun s r ↦ LinearMap.ext fun x ↦ Subtype.ext (by
        change (x.val • (subgroupAlgHom K H s * r)) * eψG =
          subgroupAlgHom K H s * ((x.val • r) * eψG)
        rw [← mul_smul_comm, mul_assoc]) }
  let fwd : IndModule K G H (CharRep K ψ) →ₗ[MonoidAlgebra K G] I :=
    { toFun := TensorProduct.lift bl
      map_add' := map_add _
      map_smul' := fun g z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul r x =>
          apply Subtype.ext
          change (x.val • (g * r)) * eψG = g * ((x.val • r) * eψG)
          rw [← mul_smul_comm, mul_assoc]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let inv : I →ₗ[MonoidAlgebra K G] IndModule K G H (CharRep K ψ) :=
    { toFun := fun y ↦ (y : MonoidAlgebra K G) ⊗ₜ[MonoidAlgebra K H] ⟨1⟩
      map_add' := fun y₁ y₂ ↦ TensorProduct.add_tmul _ _ _
      map_smul' := fun g y ↦ rfl }
  refine LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun y ↦ Subtype.ext ?_) (LinearMap.ext fun z ↦ ?_)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp y.2
    change (1 • (y : MonoidAlgebra K G)) * eψG = (y : MonoidAlgebra K G)
    rw [one_smul, hr, mul_right_comm, heψG_idem]
  · induction z using TensorProduct.inductionOn with
    | tmul r x =>
      change ((x.val • r) * eψG) ⊗ₜ[MonoidAlgebra K H] (⟨1⟩ : CharRep K ψ) =
        r ⊗ₜ[MonoidAlgebra K H] x
      calc ((x.val • r) * subgroupAlgHom K H (charIdem K ψ)) ⊗ₜ[MonoidAlgebra K H]
            (⟨1⟩ : CharRep K ψ)
        _ = (charIdem K ψ • (x.val • r)) ⊗ₜ[MonoidAlgebra K H] (⟨1⟩ : CharRep K ψ) := by
            congr 1; exact mul_comm _ _
        _ = (x.val • r) ⊗ₜ[MonoidAlgebra K H] (charIdem K ψ • (⟨1⟩ : CharRep K ψ)) :=
            TensorProduct.smul_tmul _ _ _
        _ = r ⊗ₜ[MonoidAlgebra K H] x := by
            have hc : charIdem K ψ • (⟨1⟩ : CharRep K ψ) = ⟨1⟩ := by classical ext; simp
            have hx : (x.val • r) ⊗ₜ[MonoidAlgebra K H] (⟨1⟩ : CharRep K ψ) =
                r ⊗ₜ[MonoidAlgebra K H] x := by
              calc (x.val • r) ⊗ₜ[MonoidAlgebra K H] (⟨1⟩ : CharRep K ψ)
                _ = (algebraMap K (MonoidAlgebra K H) x.val • r) ⊗ₜ[MonoidAlgebra K H] ⟨1⟩ := by
                    rw [IsScalarTower.algebraMap_smul]
                _ = r ⊗ₜ[MonoidAlgebra K H] (algebraMap K (MonoidAlgebra K H) x.val • ⟨1⟩) :=
                    TensorProduct.smul_tmul _ _ _
                _ = r ⊗ₜ[MonoidAlgebra K H] x := by
                    congr 1; ext; simp
            rw [hc, hx]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]

end IndModule

end
end Papers.arxiv_2508_07373
