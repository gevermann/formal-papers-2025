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

public import Papers.arxiv_2508_07373.ExpProjectiveDet
public import Papers.arxiv_2508_07373.GraphActionsVoltage

import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Equivariant Cellular Chains, Euler Characteristic, and the Equivariant Ihara Zeta Function

Formalizes §4.3–§4.4 of Gambheera and Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms on `TauCeti.SerreGraph`: the $K[G]$-module
cellular chain complex $0 \to C_1(Y) \to C_0(Y) \to 0$, the equivariant Euler characteristic
$\chi_{K[G]}(Y)$ and its explicit subgroup-idempotent formulas, the equivariant valency, adjacency,
and $\mathcal{Q}$ operators, the three-term operator polynomial $\Delta(u)$, the projective
determinant $\eta_Y(u)$, the Euler factor $\gamma_Y(u)$, and the equivariant Ihara zeta power
series $\theta_Y(u)$.

## Main declarations

- `EquivChain0`, `EquivDartSpace`, `equivReversalSubmodule`, `EquivChain1`, `equivBoundaryMap`:
  $K[G]$-module cellular chains and $G$-equivariant boundary morphism.
- `hsRank_permModule`, `equivEulerChar`, `exp_equi_euler_char`, `exp_equi_euler_char_free`:
  equivariant Euler characteristic and Theorem 4.2 subgroup-idempotent formulas.
- `equivValencyOp`, `equivAdjOp`, `equivQOp`, `equivDeltaPoly`, `equivEta`, `equivGamma`,
  `equivIharaZeta`: equivariant operators $\mathcal{D}, \mathcal{A}, \mathcal{Q}$, three-term
  operator polynomial $\Delta(u)$, projective determinant $\eta_Y(u)$, Euler factor $\gamma_Y(u)$,
  and equivariant Ihara zeta series $\theta_Y(u)$.

## Source correspondence

- §4.3, Definition 4.1 & Theorem 4.2:
  `equivEulerChar`, `equivEulerCharC`, `exp_equi_euler_char`, `exp_equi_euler_char_free`.
- §4.4, Equation `(4.4)` & Definition 4.3: `equivDeltaPoly`, `equivEta`, `equivGamma`,
  `equivIharaZeta`,
  `equivIharaZeta_inv_eq`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Polynomial
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ModulePowerSeries
noncomputable section
open Finset Polynomial PowerSeries TauCeti TauCeti.SerreGraph

/-! ### §4.3 Equivariant Cellular Chains and the Equivariant Euler Characteristic -/

section EquivChainCarriers
variable (K G : Type*) [CommRing K] [Group G] (Y : SerreGraph)

/-- Equivariant `0`-chain `K[G]`-module `C₀(Y) = K V_Y`. -/
abbrev EquivChain0 [MulAction G Y.V] : Type _ := PermModule K G Y.V

/-- Canonical `K`-linear identification between `EquivChain0 K G Y` and `Chain0 K Y`. -/
def equivChain0LinearEquiv [MulAction G Y.V] : EquivChain0 K G Y ≃ₗ[K] Chain0 K Y :=
  (permModuleBasis K G Y.V).repr

@[simp] theorem equivChain0LinearEquiv_permBasisVec [MulAction G Y.V] (w : Y.V) :
    equivChain0LinearEquiv K G Y (permBasisVec K G w) = Finsupp.single w 1 := by
  change (permModuleBasis K G Y.V).repr (permModuleBasis K G Y.V w) = Finsupp.single w 1
  exact (permModuleBasis K G Y.V).repr_self w

@[simp] theorem equivChain0LinearEquiv_symm_single [MulAction G Y.V] (w : Y.V) (c : K) :
    (equivChain0LinearEquiv K G Y).symm (Finsupp.single w c) = c • permBasisVec K G w := by
  apply (equivChain0LinearEquiv K G Y).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, equivChain0LinearEquiv_permBasisVec,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Equivariant dart `K[G]`-module `K 𝐄_Y`. -/
abbrev EquivDartSpace [MulAction G Y.E] : Type _ := PermModule K G Y.E

/-- Canonical `K`-linear identification between `EquivDartSpace K G Y` and `DartSpace K Y`. -/
def equivDartSpaceLinearEquiv [MulAction G Y.E] : EquivDartSpace K G Y ≃ₗ[K] DartSpace K Y :=
  (permModuleBasis K G Y.E).repr

@[simp] theorem equivDartSpaceLinearEquiv_permBasisVec [MulAction G Y.E] (e : Y.E) :
    equivDartSpaceLinearEquiv K G Y (permBasisVec K G e) = Finsupp.single e 1 := by
  change (permModuleBasis K G Y.E).repr (permModuleBasis K G Y.E e) = Finsupp.single e 1
  exact (permModuleBasis K G Y.E).repr_self e

/-- Reversal `K[G]`-submodule `W = span_{K[G]} {ε + ε̄ : ε ∈ 𝐄_Y}` of `EquivDartSpace K G Y`. -/
def equivReversalSubmodule [MulAction G Y.E] :
    Submodule (MonoidAlgebra K G) (EquivDartSpace K G Y) :=
  Submodule.span (MonoidAlgebra K G)
    (Set.range fun e : Y.E ↦ permBasisVec K G e + permBasisVec K G (Y.rev e))

/-- Equivariant `1`-chain `K[G]`-module `C₁(Y) = K 𝐄_Y / W`. -/
abbrev EquivChain1 [MulAction G Y.E] : Type _ :=
  EquivDartSpace K G Y ⧸ equivReversalSubmodule K G Y
end EquivChainCarriers

section EquivariantChains
variable (K G : Type*) [CommRing K] [Group G] (Y : SerreGraph)
  [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]

/-- Restriction of `equivReversalSubmodule K G Y` to `K`-scalars equals the `K`-span of
`{ε + ε̄}` because the generating set is `G`-invariant. -/
theorem restrictScalars_equivReversalSubmodule :
    (equivReversalSubmodule K G Y).restrictScalars K =
      Submodule.span K (Set.range fun e : Y.E ↦
        permBasisVec K G e + permBasisVec K G (Y.rev e)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span hx)
  intro x hx
  change x ∈ equivReversalSubmodule K G Y at hx
  rw [equivReversalSubmodule] at hx
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun r y _ hy ↦ ?_) hx
  · rintro _ ⟨e, rfl⟩
    exact Submodule.subset_span ⟨e, rfl⟩
  · induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => rw [add_smul]; exact add_mem h₁ h₂
    | single σ c =>
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [smul_add]; exact add_mem ha hb)
        (fun a z _ hz ↦ by
          rw [smul_comm]
          exact Submodule.smul_mem _ a hz) hy
      rintro _ ⟨e, rfl⟩
      rw [smul_add, single_smul_permBasisVec, single_smul_permBasisVec,
        ← serre_rev_smul, ← smul_add]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨σ • e, rfl⟩)

private lemma smul_comm_on_basis {M N : Type*} [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [SMulCommClass (MonoidAlgebra K G) K M]
    [AddCommGroup N] [Module K N] [Module (MonoidAlgebra K G) N]
    [IsScalarTower K (MonoidAlgebra K G) N] [SMulCommClass (MonoidAlgebra K G) K N]
    {ι : Type*} (b : Module.Basis ι K M) (f : M →ₗ[K] N)
    (h : ∀ (σ : G) (i : ι), f (MonoidAlgebra.single σ (1 : K) • b i) =
      MonoidAlgebra.single σ (1 : K) • f (b i)) (r : MonoidAlgebra K G) (x : M) :
    f (r • x) = r • f x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => simp [add_smul, h₁, h₂]
  | single σ c =>
    have hsc : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, smul_assoc, map_smul, smul_assoc]
    congr 1
    let actM : M →ₗ[K] M :=
      { toFun := (MonoidAlgebra.single σ (1 : K) • ·)
        map_add' := smul_add _
        map_smul' := fun a y ↦ smul_comm _ a y }
    let actN : N →ₗ[K] N :=
      { toFun := (MonoidAlgebra.single σ (1 : K) • ·)
        map_add' := smul_add _
        map_smul' := fun a y ↦ smul_comm _ a y }
    have hext : f.comp actM = actN.comp f := b.ext fun i ↦ h σ i
    exact DFunLike.congr_fun hext x

/-- `G`-equivariant unquotiented boundary map `∂ : K 𝐄_Y →ₗ[K[G]] C₀(Y)`. -/
def equivBoundaryDart : EquivDartSpace K G Y →ₗ[MonoidAlgebra K G] EquivChain0 K G Y := by
  let fK : EquivDartSpace K G Y →ₗ[K] EquivChain0 K G Y :=
    (equivChain0LinearEquiv K G Y).symm.toLinearMap.comp
      ((boundaryDart K Y).comp (equivDartSpaceLinearEquiv K G Y).toLinearMap)
  refine { toFun := fK, map_add' := fK.map_add, map_smul' := ?_ }
  refine smul_comm_on_basis K G (permModuleBasis K G Y.E) fK fun σ e ↦ ?_
  simp only [fK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, permModuleBasis_apply,
    single_smul_permBasisVec, one_smul, equivDartSpaceLinearEquiv_permBasisVec,
    boundaryDart_single, map_sub, equivChain0LinearEquiv_symm_single, smul_sub,
    serre_tgt_smul, serre_src_smul]

@[simp] theorem equivBoundaryDart_permBasisVec (e : Y.E) :
    equivBoundaryDart K G Y (permBasisVec K G e) =
      permBasisVec K G (Y.tgt e) - permBasisVec K G (Y.src e) := by
  change (equivChain0LinearEquiv K G Y).symm
    (boundaryDart K Y (equivDartSpaceLinearEquiv K G Y (permBasisVec K G e))) = _
  rw [equivDartSpaceLinearEquiv_permBasisVec, boundaryDart_single, map_sub,
    equivChain0LinearEquiv_symm_single, equivChain0LinearEquiv_symm_single, one_smul, one_smul]

theorem equivReversalSubmodule_le_ker_equivBoundaryDart :
    equivReversalSubmodule K G Y ≤ LinearMap.ker (equivBoundaryDart K G Y) := by
  rw [equivReversalSubmodule, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  simp [LinearMap.mem_ker, map_add, sub_add_sub_cancel]

/-- `G`-equivariant cellular boundary morphism `∂ : C₁(Y) →ₗ[K[G]] C₀(Y)`. -/
def equivBoundaryMap : EquivChain1 K G Y →ₗ[MonoidAlgebra K G] EquivChain0 K G Y :=
  Submodule.liftQ _ (equivBoundaryDart K G Y)
    (equivReversalSubmodule_le_ker_equivBoundaryDart K G Y)

@[simp] theorem equivBoundaryMap_mk (x : EquivDartSpace K G Y) :
    equivBoundaryMap K G Y (Submodule.Quotient.mk x) = equivBoundaryDart K G Y x :=
  Submodule.liftQ_apply _ _ _
end EquivariantChains

scoped instance instModuleFinitePermModule {K G T : Type*} [CommRing K] [Group G]
    [MulAction G T] [Finite T] : Module.Finite (MonoidAlgebra K G) (PermModule K G T) := by
  classical
  let _ := Fintype.ofFinite T
  let gen : Finset (PermModule K G T) := Finset.univ.image (permBasisVec K G : T → _)
  refine ⟨⟨gen, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [← (permModuleBasis K G T).sum_repr x]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have hmem : permBasisVec K G t ∈ Submodule.span (MonoidAlgebra K G) (gen : Set _) :=
    Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (permBasisVec K G : T → _) (Finset.mem_univ t)))
  rw [permModuleBasis_apply, ← algebraMap_smul (MonoidAlgebra K G)]
  exact Submodule.smul_mem _ _ hmem

scoped instance instModuleFiniteEquivChain1 {K G : Type*} [CommRing K] [Group G] {Y : SerreGraph}
    [MulAction G Y.E] [Finite Y.E] :
    Module.Finite (MonoidAlgebra K G) (EquivChain1 K G Y) :=
  Module.Finite.quotient (MonoidAlgebra K G) (equivReversalSubmodule K G Y)

private lemma hsRank_pi_finset {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Finite G]
    {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (MonoidAlgebra K G) (M i)] [∀ i, Module.Finite (MonoidAlgebra K G) (M i)]
    (s : Finset ι) :
    hsRank (MonoidAlgebra K G) ((i : s) → M i.1) =
      ∑ i ∈ s, hsRank (MonoidAlgebra K G) (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton ((i : (∅ : Finset ι)) → M i.1) := inferInstance
    rw [Finset.sum_empty, hsRank_def]
    have h0 : (LinearMap.id : Module.End (MonoidAlgebra K G) ((i : (∅ : Finset ι)) → M i.1)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero]
  | @insert a s ha ih =>
    let eIns : ((i : (insert a s : Finset ι)) → M i.1) ≃ₗ[MonoidAlgebra K G]
        (M a × ((i : s) → M i.1)) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦
          if h : i.1 = a then Eq.mp (congrArg M h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          dsimp only
          split_ifs with h
          · cases h; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦ by
          refine Prod.ext ?_ (funext fun ⟨i, hi⟩ ↦ ?_)
          · dsimp only; split_ifs with h
            · cases h; rfl
            · exact absurd rfl h
          · dsimp only; split_ifs with h
            · exact absurd (h ▸ hi) ha
            · rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [hsRank_congr eIns, hsRank_prod, ih, Finset.sum_insert ha]

private lemma hsRank_pi_monoidAlgebra {K G : Type*} [Field K] [CharZero K] [CommGroup G]
    [Finite G] {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (MonoidAlgebra K G) (M i)] [∀ i, Module.Finite (MonoidAlgebra K G) (M i)] :
    hsRank (MonoidAlgebra K G) ((i : ι) → M i) =
      ∑ i : ι, hsRank (MonoidAlgebra K G) (M i) := by
  classical
  let eUniv : ((i : ι) → M i) ≃ₗ[MonoidAlgebra K G]
      ((i : (Finset.univ : Finset ι)) → M i.1) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [hsRank_congr eUniv, hsRank_pi_finset M Finset.univ]

private lemma moduleFinite_span_singleton {R : Type*} [CommRing R] (r : R) :
    Module.Finite R (Ideal.span ({r} : Set R)) := by
  refine ⟨⟨{⟨r, Ideal.subset_span rfl⟩}, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have hsmul : (⟨r * c, hx⟩ : Ideal.span ({r} : Set R)) =
      c • ⟨r, Ideal.subset_span rfl⟩ := Subtype.ext (mul_comm _ _)
  rw [hsmul]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_coe.mpr (by simp)))

private lemma hsRank_span_idempotent_monoidAlgebra {K G : Type*} [Field K] [CharZero K]
    [CommGroup G] [Finite G] {idem : MonoidAlgebra K G} (he : IsIdempotentElem idem) :
    let _ : Module.Finite (MonoidAlgebra K G) (Ideal.span ({idem} : Set (MonoidAlgebra K G))) :=
      moduleFinite_span_singleton idem
    hsRank (MonoidAlgebra K G) (Ideal.span ({idem} : Set (MonoidAlgebra K G))) = idem := by
  let R := MonoidAlgebra K G
  let _ : Module.Finite R (Ideal.span ({idem} : Set R)) := moduleFinite_span_singleton idem
  let I : Ideal R := Ideal.span {idem}
  let J : Ideal R := Ideal.span {1 - idem}
  have he_sq : idem * idem = idem := he.eq
  have he1 : idem * (1 - idem) = 0 := by rw [mul_sub, mul_one, he_sq, sub_self]
  have he2 : (1 - idem) * idem = 0 := by rw [sub_mul, one_mul, he_sq, sub_self]
  have he3 : (1 - idem) * (1 - idem) = 1 - idem := by
    calc (1 - idem) * (1 - idem) = 1 - idem - idem + idem * idem := by ring
      _ = 1 - idem := by rw [he_sq]; ring
  let hEquiv : (I × J) ≃ₗ[R] R :=
    { toFun := fun p ↦ (p.1 : R) + (p.2 : R)
      invFun := fun r ↦ (⟨r * idem, Ideal.mem_span_singleton.mpr ⟨r, mul_comm r idem⟩⟩,
        ⟨r * (1 - idem), Ideal.mem_span_singleton.mpr ⟨r, mul_comm r (1 - idem)⟩⟩)
      left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        obtain ⟨rx, rfl⟩ := Ideal.mem_span_singleton.mp hx
        obtain ⟨ry, rfl⟩ := Ideal.mem_span_singleton.mp hy
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp
        · calc (idem * rx + (1 - idem) * ry) * idem
            _ = rx * (idem * idem) + ry * ((1 - idem) * idem) := by ring
            _ = idem * rx := by rw [he_sq, he2]; ring
        · calc (idem * rx + (1 - idem) * ry) * (1 - idem)
            _ = rx * (idem * (1 - idem)) + ry * ((1 - idem) * (1 - idem)) := by ring
            _ = (1 - idem) * ry := by rw [he1, he3]; ring
      right_inv := fun r ↦ by dsimp; ring
      map_add' := fun _ _ ↦ by dsimp; ring
      map_smul' := fun _ _ ↦ by dsimp; ring }
  dsimp only
  rw [hsRank_def, projectiveTrace_eq_trace_of_equiv_prod hEquiv]
  let b : Module.Basis Unit R R := Module.Basis.singleton Unit R
  rw [LinearMap.trace_eq_matrix_trace R b]
  simp only [Matrix.trace, Matrix.diag, univ_unique, sum_singleton, LinearMap.toMatrix_apply,
    LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  simp [hEquiv, b]

section EquivariantEulerChar
variable (K : Type*) [Field K] [CharZero K] (G : Type*) [CommGroup G] [Fintype G]

/-- Hattori–Stallings rank of a finite permutation `K[G]`-module `K[T]` equals
`∑_{s ∈ G \ T} e_{G_s}`. -/
theorem hsRank_permModule (T : Type*) [MulAction G T] [Finite T]
    [Fintype (MulAction.orbitRel.Quotient G T)] :
    hsRank (MonoidAlgebra K G) (PermModule K G T) =
      ∑ s : MulAction.orbitRel.Quotient G T, subgroupIdem K (orbitStabilizer G s) := by
  classical
  let S := MulAction.orbitRel.Quotient G T
  let R := MonoidAlgebra K G
  have heq_stab : ∀ s : S, MulAction.stabilizer G s.out = orbitStabilizer G s := fun s ↦ by
    conv_rhs => rw [← Quotient.out_eq s]
    rfl
  let I : S → Ideal R := fun s ↦ Ideal.span {subgroupIdem K (MulAction.stabilizer G s.out)}
  have _ : ∀ s : S, Module.Finite R (I s) := fun s ↦
    moduleFinite_span_singleton (subgroupIdem K (MulAction.stabilizer G s.out))
  let sOf (t : T) : S := Quotient.mk (MulAction.orbitRel G T) t
  have hex : ∀ t : T, ∃ g : G, g • (sOf t).out = t := fun t ↦
    MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq' (sOf t)).symm))
  let term (t : T) (s : S) : I s :=
    if _ : s = sOf t then
      ⟨MonoidAlgebra.single (Classical.choose (hex t)) (1 : K) *
        subgroupIdem K (MulAction.stabilizer G s.out),
        Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single (Classical.choose (hex t)) 1,
          mul_comm _ _⟩⟩
    else 0
  have hterm_eq (t : T) :
      term t (sOf t) =
        ⟨MonoidAlgebra.single (Classical.choose (hex t)) (1 : K) *
          subgroupIdem K (MulAction.stabilizer G (sOf t).out),
          Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single (Classical.choose (hex t)) 1,
            mul_comm _ _⟩⟩ := by
    dsimp only [term]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hterm_ne (t : T) {s : S} (hs : s ≠ sOf t) : term t s = 0 := by
    dsimp only [term]
    split_ifs with h
    · exact absurd h hs
    · rfl
  let fwdK : PermModule K G T →ₗ[K] ((s : S) → I s) :=
    (permModuleBasis K G T).constr K term
  let invR : ((s : S) → I s) →ₗ[R] PermModule K G T :=
    { toFun := fun φ ↦ ∑ s : S,
        ((orbitSubmoduleEquivIdem K G s.out).symm (φ s) : PermModule K G T)
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [Pi.add_apply, map_add, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        simp only [Pi.smul_apply, map_smul, Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum] }
  have hinv_single : ∀ (s : S) (r : R),
      ((orbitSubmoduleEquivIdem K G s.out).symm
        ⟨r * subgroupIdem K (MulAction.stabilizer G s.out),
          Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩⟩ : PermModule K G T) =
      r • permBasisVec K G s.out := by
    intro s r
    have h1 := (orbitSubmoduleEquivIdem K G s.out).symm_apply_apply
      ⟨r • permBasisVec K G s.out, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩
    have h2 : orbitSubmoduleEquivIdem K G s.out
        ⟨r • permBasisVec K G s.out, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ =
        ⟨r * subgroupIdem K (MulAction.stabilizer G s.out),
          Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩⟩ :=
      Subtype.ext (orbitSubmoduleEquivIdem_smul (K := K) s.out r)
    rw [← h2, h1]
  have hleft : ∀ x : PermModule K G T, invR (fwdK x) = x := by
    suffices (invR.restrictScalars K).comp fwdK = LinearMap.id from
      fun x ↦ DFunLike.congr_fun this x
    refine (permModuleBasis K G T).ext fun t ↦ ?_
    have hcb : fwdK (permModuleBasis K G T t) = term t :=
      (permModuleBasis K G T).constr_basis K term t
    change invR (fwdK (permModuleBasis K G T t)) = permBasisVec K G t
    rw [hcb]
    dsimp only [invR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (sOf t)]
    · rw [hterm_eq t, hinv_single, single_smul_permBasisVec, one_smul,
        Classical.choose_spec (hex t)]
    · intro s _ hs
      rw [hterm_ne t hs, map_zero, Submodule.coe_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hright : ∀ φ : (s : S) → I s, fwdK (invR φ) = φ := by
    intro φ; ext s : 1; apply Subtype.ext
    have hterm : ∀ (s' : S) (r : R),
        ((fwdK (r • permBasisVec K G s'.out) s : I s) : R) =
          if s = s' then r * subgroupIdem K (MulAction.stabilizer G s.out) else 0 := by
      intro s' r
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [add_smul, map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
        split_ifs <;> ring
      | single g c =>
        rw [single_smul_permBasisVec, map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower]
        have hcb : fwdK (permBasisVec K G (g • s'.out)) = term (g • s'.out) :=
          (permModuleBasis K G T).constr_basis K term (g • s'.out)
        rw [hcb]
        have hsOf : sOf (g • s'.out) = s' := by
          change Quotient.mk (MulAction.orbitRel G T) (g • s'.out) = s'
          conv_rhs => rw [← Quotient.out_eq s']
          exact Quotient.sound ⟨g, rfl⟩
        by_cases hss : s = s'
        · subst hss
          have hcoe : ((term (g • s.out) s : I s) : R) =
              MonoidAlgebra.single (Classical.choose (hex (g • s.out))) (1 : K) *
                subgroupIdem K (MulAction.stabilizer G s.out) := by
            dsimp only [term]
            split_ifs with h
            · rfl
            · exact absurd hsOf.symm h
          rw [hcoe, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          set g₁ := Classical.choose (hex (g • s.out))
          have hg₁ : g₁ • (sOf (g • s.out)).out = g • s.out :=
            Classical.choose_spec (hex (g • s.out))
          rw [hsOf] at hg₁
          have hmem : g⁻¹ * g₁ ∈ MulAction.stabilizer G s.out := by
            rw [MulAction.mem_stabilizer_iff, mul_smul, hg₁, inv_smul_smul]
          have hmul :
              MonoidAlgebra.single g₁ (1 : K) * subgroupIdem K (MulAction.stabilizer G s.out) =
                MonoidAlgebra.single g (1 : K) * subgroupIdem K (MulAction.stabilizer G s.out) := by
            have hg₁_eq : MonoidAlgebra.single g₁ (1 : K) =
                MonoidAlgebra.single g (1 : K) * MonoidAlgebra.single (g⁻¹ * g₁) (1 : K) := by
              rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel_left]
            rw [hg₁_eq, mul_assoc, single_mul_subgroupIdem _ hmem]
          change c • (MonoidAlgebra.single g₁ (1 : K) *
              subgroupIdem K (MulAction.stabilizer G s.out)) =
            MonoidAlgebra.single g c * subgroupIdem K (MulAction.stabilizer G s.out)
          rw [hmul, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        · have hne : s ≠ sOf (g • s'.out) := fun h ↦ hss (h.trans hsOf)
          rw [hterm_ne _ hne, Submodule.coe_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hss,
            smul_zero]
    change ((fwdK (∑ s' : S, _) s : I s) : R) = (φ s : R)
    rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
    have hsum : ∀ s' : S,
        ((fwdK (((orbitSubmoduleEquivIdem K G s'.out).symm (φ s') :
          orbitSubmodule K G s'.out) : PermModule K G T) s : I s) : R) =
        if s = s' then (φ s : R) else 0 := by
      intro s'
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (φ s').2
      have hφ : φ s' = ⟨r * subgroupIdem K (MulAction.stabilizer G s'.out),
          Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩⟩ :=
        Subtype.ext (hr.trans (mul_comm _ _))
      rw [hφ, hinv_single s' r, hterm s' r]
      split_ifs with hss
      · subst hss; exact (congrArg Subtype.val hφ).symm
      · rfl
    rw [Finset.sum_congr rfl fun s' _ ↦ hsum s', Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s) h]
  let eIdem : PermModule K G T ≃ₗ[R] ((s : S) → I s) :=
    LinearEquiv.ofBijective
      { toFun := fwdK, map_add' := fwdK.map_add, map_smul' := fun r x ↦ by
          have hr : ∀ y, fwdK (r • invR y) = r • y := fun y ↦ by rw [← map_smul invR, hright]
          simpa [hleft] using hr (fwdK x) }
      ⟨fun x y h ↦ by simpa [hleft] using congrArg invR h, fun φ ↦ ⟨invR φ, hright φ⟩⟩
  rw [hsRank_congr eIdem, hsRank_pi_monoidAlgebra]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hspan := hsRank_span_idempotent_monoidAlgebra
    (isIdempotentElem_subgroupIdem (H := MulAction.stabilizer G s.out) (K := K))
  dsimp only at hspan
  rw [hspan, heq_stab s]

/-- Definition 4.1: Equivariant Euler characteristic
`χ_{K[G]}(Y) = rank_{K[G]}(C₀(Y)) - rank_{K[G]}(C₁(Y))` of a finite Serre graph `Y` acted upon
by a finite abelian group `G`. -/
def equivEulerChar (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [Finite Y.V] [Finite Y.E] :
    MonoidAlgebra K G :=
  hsRank (MonoidAlgebra K G) (EquivChain0 K G Y) -
    hsRank (MonoidAlgebra K G) (EquivChain1 K G Y)

/-- Unfolding equation for `equivEulerChar`. -/
theorem equivEulerChar_def (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [Finite Y.V] [Finite Y.E] :
    equivEulerChar K G Y =
      hsRank (MonoidAlgebra K G) (EquivChain0 K G Y) -
        hsRank (MonoidAlgebra K G) (EquivChain1 K G Y) := by
  unfold equivEulerChar; rfl

/-- Complex specialization `χ_{ℂ[G]}(Y)` of `equivEulerChar`. -/
abbrev equivEulerCharC (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [Finite Y.V] [Finite Y.E] :
    MonoidAlgebra ℂ G :=
  equivEulerChar ℂ G Y

/-- Theorem 4.2: for any orientation `O_X` of `X = Y_G`,
`χ_{K[G]}(Y) = ∑_{v ∈ V_X} e_{G_v} - ∑_{s ∈ O_X} e_{G_s}`. -/
theorem exp_equi_euler_char (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [Finite Y.V] [Finite Y.E]
    [Fintype (quotientGraph G Y).V] {O : Set (quotientGraph G Y).E}
    (hO : (quotientGraph G Y).IsOrientation O) [Fintype O] :
    equivEulerChar K G Y =
      (∑ v : (quotientGraph G Y).V, subgroupIdem K (orbitStabilizer G v)) -
        ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) := by
  classical
  let _ := Fintype.ofFinite Y.E
  have _ : Finite (quotientGraph G Y).E := Quotient.finite (MulAction.orbitRel G Y.E)
  let _ := Fintype.ofFinite (quotientGraph G Y).E
  -- Preimage `O_Y = π_E⁻¹(O)` is a `G`-stable orientation of `Y`:
  let qE (e : Y.E) : (quotientGraph G Y).E := Quotient.mk (MulAction.orbitRel G Y.E) e
  let OY : Set Y.E := {e : Y.E | qE e ∈ O}
  have hOY : Y.IsOrientation OY := by
    rw [SerreGraph.isOrientation_iff]
    intro e
    exact ((quotientGraph G Y).isOrientation_iff O).mp hO (qE e)
  let _ : MulAction G OY :=
    { smul := fun σ x ↦ ⟨σ • x.1, by
        change qE (σ • x.1) ∈ O
        have hq : qE (σ • x.1) = qE x.1 := Quotient.sound ⟨σ, rfl⟩
        rw [hq]; exact x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun σ τ x ↦ Subtype.ext (mul_smul σ τ x.1) }
  have _ : Finite OY := Subtype.finite
  have hinv_subsingleton : ∀ (e₁ e₂ : Y.E) (h12 : MulAction.orbitRel G Y.E e₁ e₂)
      (he₁ : qE e₁ ∈ O) (he₂ : qE e₂ ∈ O),
      Quotient.mk (MulAction.orbitRel G OY) (⟨e₁, he₁⟩ : OY) =
        Quotient.mk (MulAction.orbitRel G OY) (⟨e₂, he₂⟩ : OY) := by
    rintro e₁ e₂ ⟨σ, hσ⟩ he₁ he₂
    change σ • e₂ = e₁ at hσ
    exact Quotient.sound ⟨σ, Subtype.ext hσ⟩
  let orbOYEquiv : MulAction.orbitRel.Quotient G OY ≃ O :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun x : OY ↦ (⟨qE x.1, x.2⟩ : O))
        fun x₁ x₂ ⟨σ, hσ⟩ ↦ Subtype.ext (Quotient.sound ⟨σ, congrArg Subtype.val hσ⟩)
      invFun := fun s ↦
        let qs : MulAction.orbitRel.Quotient G Y.E := s.1
        Quotient.mk (MulAction.orbitRel G OY)
          ⟨qs.out, by
            have hout : qE qs.out = s.1 := Quotient.out_eq' qs
            change qE qs.out ∈ O
            rw [hout]; exact s.2⟩
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h x =>
          apply hinv_subsingleton
          exact Quotient.exact (Quotient.out_eq' (Quotient.mk (MulAction.orbitRel G Y.E) x.1))
      right_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        exact Quotient.out_eq' (s : MulAction.orbitRel.Quotient G Y.E) }
  have hstabOY : ∀ q : MulAction.orbitRel.Quotient G OY,
      orbitStabilizer G q = orbitStabilizer G (orbOYEquiv q).1 := by
    intro q
    induction q using Quotient.inductionOn' with
    | h x =>
      rw [orbitStabilizer_mk]
      change MulAction.stabilizer G x =
        orbitStabilizer G (Quotient.mk (MulAction.orbitRel G Y.E) x.1)
      rw [orbitStabilizer_mk]
      ext σ
      simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      rfl
  let revInK : PermModule K G OY →ₗ[K] EquivDartSpace K G Y :=
    (permModuleBasis K G OY).constr K fun x ↦
      permBasisVec K G x.1 + permBasisVec K G (Y.rev x.1)
  have hrev_mem : ∀ z : PermModule K G OY, revInK z ∈ equivReversalSubmodule K G Y := by
    intro z
    rw [← (permModuleBasis K G OY).sum_repr z, map_sum]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [map_smul, permModuleBasis_apply]
    have hcb : revInK (permBasisVec K G x) =
        permBasisVec K G x.1 + permBasisVec K G (Y.rev x.1) :=
      (permModuleBasis K G OY).constr_basis K _ x
    rw [hcb, ← algebraMap_smul (MonoidAlgebra K G)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, rfl⟩)
  have hrev_smul : ∀ (r : MonoidAlgebra K G) (z : PermModule K G OY),
      revInK (r • z) = r • revInK z := by
    refine smul_comm_on_basis K G (permModuleBasis K G OY) revInK fun σ x ↦ ?_
    rw [permModuleBasis_apply, single_smul_permBasisVec, one_smul,
      ← permModuleBasis_apply (K := K) (G := G) (σ • x),
      ← permModuleBasis_apply (K := K) (G := G) x,
      (permModuleBasis K G OY).constr_basis K _ (σ • x),
      (permModuleBasis K G OY).constr_basis K _ x, smul_add,
      single_smul_permBasisVec, single_smul_permBasisVec, one_smul, one_smul]
    change permBasisVec K G (σ • x.1) + permBasisVec K G (Y.rev (σ • x.1)) =
      permBasisVec K G (σ • x.1) + permBasisVec K G (σ • Y.rev x.1)
    rw [serre_rev_smul]
  let revHom : PermModule K G OY →ₗ[MonoidAlgebra K G] equivReversalSubmodule K G Y :=
    { toFun := fun z ↦ ⟨revInK z, hrev_mem z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (revInK.map_add z₁ z₂)
      map_smul' := fun r z ↦ Subtype.ext (hrev_smul r z) }
  let projOY : EquivDartSpace K G Y →ₗ[K] PermModule K G OY :=
    (permModuleBasis K G Y.E).constr K fun e ↦
      if he : e ∈ OY then permBasisVec K G ⟨e, he⟩ else 0
  have hleft_proj : ∀ z : PermModule K G OY, projOY (revInK z) = z := by
    suffices projOY.comp revInK = LinearMap.id from fun z ↦ DFunLike.congr_fun this z
    refine (permModuleBasis K G OY).ext fun x ↦ ?_
    rw [LinearMap.comp_apply, (permModuleBasis K G OY).constr_basis K _ x, map_add,
      ← permModuleBasis_apply (K := K) (G := G) x.1,
      ← permModuleBasis_apply (K := K) (G := G) (Y.rev x.1),
      (permModuleBasis K G Y.E).constr_basis K _ x.1,
      (permModuleBasis K G Y.E).constr_basis K _ (Y.rev x.1)]
    have hx1 : x.1 ∈ OY := x.2
    have hx2 : Y.rev x.1 ∉ OY := IsOrientation.rev_notMem_of_mem Y hOY x.1 x.2
    simp [hx1, hx2]
  have hsurj_rev_val : ∀ y ∈ Submodule.span K (Set.range fun e : Y.E ↦
        permBasisVec K G e + permBasisVec K G (Y.rev e)),
      ∃ z : PermModule K G OY, revInK z = y := by
    intro y hy
    refine Submodule.span_induction ?_ ⟨0, map_zero revInK⟩
      (fun a b _ _ ⟨za, hza⟩ ⟨zb, hzb⟩ ↦ ⟨za + zb, by rw [map_add, hza, hzb]⟩)
      (fun c a _ ⟨za, hza⟩ ↦ ⟨c • za, by rw [map_smul, hza]⟩) hy
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ OY
    · refine ⟨permBasisVec K G ⟨e, he⟩, ?_⟩
      rw [← permModuleBasis_apply (K := K) (G := G) (⟨e, he⟩ : OY)]
      exact (permModuleBasis K G OY).constr_basis K _ ⟨e, he⟩
    · have hrev : Y.rev e ∈ OY := (IsOrientation.mem_rev_iff Y hOY e).mpr he
      refine ⟨permBasisVec K G ⟨Y.rev e, hrev⟩, ?_⟩
      rw [← permModuleBasis_apply (K := K) (G := G) (⟨Y.rev e, hrev⟩ : OY),
        (permModuleBasis K G OY).constr_basis K _ ⟨Y.rev e, hrev⟩, Y.rev_rev, add_comm]
  have hsurj_rev : Function.Surjective revHom := by
    rintro ⟨y, hy⟩
    have hyK : y ∈ (equivReversalSubmodule K G Y).restrictScalars K := hy
    rw [restrictScalars_equivReversalSubmodule] at hyK
    obtain ⟨z, hz⟩ := hsurj_rev_val y hyK
    exact ⟨z, Subtype.ext hz⟩
  let revEquiv : PermModule K G OY ≃ₗ[MonoidAlgebra K G] equivReversalSubmodule K G Y :=
    LinearEquiv.ofBijective revHom
      ⟨fun z₁ z₂ hz ↦ by
        have := congrArg (fun w : equivReversalSubmodule K G Y ↦ projOY w.1) hz
        simpa [revHom, hleft_proj] using this, hsurj_rev⟩
  have _ : Module.Finite (MonoidAlgebra K G) (equivReversalSubmodule K G Y) :=
    Module.Finite.equiv revEquiv
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) :=
    ‹Fintype (quotientGraph G Y).V›
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.E) :=
    Fintype.ofFinite (MulAction.orbitRel.Quotient G Y.E)
  have hC0 : hsRank (MonoidAlgebra K G) (EquivChain0 K G Y) =
      ∑ v : (quotientGraph G Y).V, subgroupIdem K (orbitStabilizer G v) :=
    hsRank_permModule K G Y.V
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G OY)
  have hW : hsRank (MonoidAlgebra K G) (equivReversalSubmodule K G Y) =
      ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) := by
    rw [← hsRank_congr revEquiv, hsRank_permModule K G OY]
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
      (Equiv.sum_comp orbOYEquiv fun s : O ↦ subgroupIdem K (orbitStabilizer G s.1))
    exact congrArg (subgroupIdem K) (hstabOY q)
  have hDart : hsRank (MonoidAlgebra K G) (EquivDartSpace K G Y) =
      2 • ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) := by
    rw [hsRank_permModule K G Y.E]
    let eOrient : O ⊕ O ≃ (quotientGraph G Y).E :=
      isOrientationDartEquiv (quotientGraph G Y) hO
    change (∑ q : (quotientGraph G Y).E, subgroupIdem K (orbitStabilizer G q)) = _
    rw [← Equiv.sum_comp eOrient (fun q : (quotientGraph G Y).E ↦
        subgroupIdem K (orbitStabilizer G q)),
      Fintype.sum_sum_type, two_smul]
    have hsum1 : (∑ s : O, subgroupIdem K (orbitStabilizer G (eOrient (Sum.inl s)))) =
        ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) :=
      Finset.sum_congr rfl fun s _ ↦
        congrArg (fun q ↦ subgroupIdem K (orbitStabilizer G q))
          (isOrientationDartEquiv_inl (quotientGraph G Y) hO s)
    have hsum2 : (∑ s : O, subgroupIdem K (orbitStabilizer G (eOrient (Sum.inr s)))) =
        ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [isOrientationDartEquiv_inr (quotientGraph G Y) hO s]
      rcases s with ⟨q, hq⟩
      induction q using Quotient.inductionOn' with
      | h e => exact congrArg (subgroupIdem K) (orbitStabilizer_quotient_rev e)
    rw [hsum1, hsum2]
  have hexact : hsRank (MonoidAlgebra K G) (EquivDartSpace K G Y) =
      hsRank (MonoidAlgebra K G) (equivReversalSubmodule K G Y) +
        hsRank (MonoidAlgebra K G) (EquivChain1 K G Y) :=
    hsRank_eq_add_of_exact (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hC1 : hsRank (MonoidAlgebra K G) (EquivChain1 K G Y) =
      ∑ s : O, subgroupIdem K (orbitStabilizer G s.1) := by
    rw [hDart, hW, two_smul] at hexact
    exact add_left_cancel hexact.symm
  rw [equivEulerChar_def, hC0, hC1]

/-- Free-dart specialization of Theorem 4.2: when `G` acts freely
on directed edges of `Y`, `χ_{K[G]}(Y) = ∑_{v ∈ V_X} e_{G_v} - |E_X|`. -/
theorem exp_equi_euler_char_free (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Finite Y.V] [Finite Y.E] [Fintype (quotientGraph G Y).V] :
    equivEulerChar K G Y =
      (∑ v : (quotientGraph G Y).V, subgroupIdem K (orbitStabilizer G v)) -
        (Nat.card (quotientGraph G Y).GeomEdge : MonoidAlgebra K G) := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation (quotientGraph G Y)
  have _ : Finite (quotientGraph G Y).E := Quotient.finite (MulAction.orbitRel G Y.E)
  let _ := Fintype.ofFinite O
  rw [exp_equi_euler_char K G Y hO]
  congr 1
  have hbot : subgroupIdem K (⊥ : Subgroup G) = 1 := by
    let unbot (q : G ⧸ (⊥ : Subgroup G)) : G :=
      Quotient.liftOn' q id fun a b h ↦ by
        have hm := QuotientGroup.leftRel_apply.mp h
        rw [Subgroup.mem_bot, inv_mul_eq_one] at hm
        exact hm
    let invBot : MonoidAlgebra K (G ⧸ (⊥ : Subgroup G)) →ₗ[K] MonoidAlgebra K G :=
      (Finsupp.linearCombination K fun q ↦ MonoidAlgebra.single (unbot q) (1 : K)).comp
        (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
    have hleft : ∀ x : MonoidAlgebra K G, invBot (quotProjAlgHom K (⊥ : Subgroup G) x) = x := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single g c =>
        rw [quotProjAlgHom_single]
        simp [invBot, unbot, QuotientGroup.mk'_apply, MonoidAlgebra.smul_single]
    calc subgroupIdem K (⊥ : Subgroup G)
      _ = invBot (quotProjAlgHom K (⊥ : Subgroup G) (subgroupIdem K (⊥ : Subgroup G))) :=
          (hleft _).symm
      _ = invBot (quotProjAlgHom K (⊥ : Subgroup G) 1) := by
          rw [quotProjAlgHom_subgroupIdem, map_one (quotProjAlgHom K (⊥ : Subgroup G))]
      _ = 1 := hleft 1
  have hterm : ∀ s : O, subgroupIdem K (orbitStabilizer G s.1) = 1 := fun s ↦ by
    have hs : orbitStabilizer G s.1 = ⊥ := orbitStabilizer_dart_eq_bot s.1
    rw [hs, hbot]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_univ,
    nsmul_one, ← Nat.card_eq_fintype_card, card_isOrientation_eq_card_geomEdge _ hO]
end EquivariantEulerChar

/-! ### §4.4 Equivariant Operators and the Equivariant Ihara Zeta Function -/

section ModulePolyProjective
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

scoped instance instModuleFiniteModulePoly [Module.Finite R M] :
    Module.Finite R[X] (ModulePoly R M) :=
  Module.Finite.equiv (polyTensorEquiv R M)

scoped instance instModuleProjectiveModulePoly [Module.Projective R M] :
    Module.Projective R[X] (ModulePoly R M) :=
  Module.Projective.of_equiv (polyTensorEquiv R M)
end ModulePolyProjective

/-- Canonical `R[X]`-linear direct-sum isomorphism `(M[u] × N[u]) ≃ₗ[R[u]] (M × N)[u]`. -/
def modulePolyProdEquiv (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    (ModulePoly R M × ModulePoly R N) ≃ₗ[R[X]] ModulePoly R (M × N) where
  toFun p := ModulePoly.map (LinearMap.inl R M N) p.1 + ModulePoly.map (LinearMap.inr R M N) p.2
  invFun z := (ModulePoly.map (LinearMap.fst R M N) z, ModulePoly.map (LinearMap.snd R M N) z)
  left_inv := fun ⟨p₁, p₂⟩ ↦ by
    refine Prod.ext ?_ ?_ <;> (ext k; simp)
  right_inv z := by
    ext k <;> simp
  map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
    ext k <;> simp
  map_smul' := fun q ⟨a₁, a₂⟩ ↦ by
    simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_add]

@[simp] theorem coeff_modulePolyProdEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : ModulePoly R M × ModulePoly R N) (k : ℕ) :
    (modulePolyProdEquiv R M N p).coeff k = (p.1.coeff k, p.2.coeff k) := by
  unfold modulePolyProdEquiv
  simp

@[simp] theorem coeff_fst_modulePolyProdEquiv_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (z : ModulePoly R (M × N)) (k : ℕ) :
    ((modulePolyProdEquiv R M N).symm z).1.coeff k = (z.coeff k).1 := by
  unfold modulePolyProdEquiv
  simp

@[simp] theorem coeff_snd_modulePolyProdEquiv_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (z : ModulePoly R (M × N)) (k : ℕ) :
    ((modulePolyProdEquiv R M N).symm z).2.coeff k = (z.coeff k).2 := by
  unfold modulePolyProdEquiv
  simp

section EquivariantOperators
variable (K G : Type*) [CommRing K] [Group G] (Y : SerreGraph)
  [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]

/-- Equivariant valency (degree) operator `𝓓 ∈ End_{K[G]}(C₀(Y))`. -/
def equivValencyOp : Module.End (MonoidAlgebra K G) (EquivChain0 K G Y) := by
  let fK : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
    (equivChain0LinearEquiv K G Y).symm.toLinearMap.comp
      ((valencyOp K Y).comp (equivChain0LinearEquiv K G Y).toLinearMap)
  refine { toFun := fK, map_add' := fK.map_add, map_smul' := ?_ }
  refine smul_comm_on_basis K G (permModuleBasis K G Y.V) fK fun σ w ↦ ?_
  simp only [fK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, permModuleBasis_apply,
    single_smul_permBasisVec, one_smul, equivChain0LinearEquiv_permBasisVec,
    valencyOp_single, map_smul, equivChain0LinearEquiv_symm_single, valency_smul, smul_comm]

@[simp] theorem equivValencyOp_permBasisVec (w : Y.V) :
    equivValencyOp K G Y (permBasisVec K G w) =
      (valency Y w : K) • permBasisVec K G w := by
  unfold equivValencyOp
  change (equivChain0LinearEquiv K G Y).symm
    (valencyOp K Y (equivChain0LinearEquiv K G Y (permBasisVec K G w))) = _
  rw [equivChain0LinearEquiv_permBasisVec, valencyOp_single, map_smul,
    equivChain0LinearEquiv_symm_single, one_smul]

/-- Equivariant adjacency operator `𝓐 ∈ End_{K[G]}(C₀(Y))`. -/
def equivAdjOp [Fintype Y.E] : Module.End (MonoidAlgebra K G) (EquivChain0 K G Y) := by
  classical
  let fK : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
    (equivChain0LinearEquiv K G Y).symm.toLinearMap.comp
      ((adjOp K Y).comp (equivChain0LinearEquiv K G Y).toLinearMap)
  refine { toFun := fK, map_add' := fK.map_add, map_smul' := ?_ }
  refine smul_comm_on_basis K G (permModuleBasis K G Y.V) fK fun σ w ↦ ?_
  simp only [fK, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, permModuleBasis_apply,
    single_smul_permBasisVec, one_smul, equivChain0LinearEquiv_permBasisVec,
    adjOp_single_outgoingDarts, map_sum, equivChain0LinearEquiv_symm_single, Finset.smul_sum]
  refine Finset.sum_bij (fun e _ ↦ σ⁻¹ • e) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_outgoingDarts] at he ⊢
    rw [serre_src_smul, he, inv_smul_smul]
  · intro e₁ _ e₂ _ h
    simpa using congrArg (σ • ·) h
  · intro e he
    refine ⟨σ • e, ?_, inv_smul_smul σ e⟩
    rw [mem_outgoingDarts] at he ⊢
    rw [serre_src_smul, he]
  · intro e _
    rw [serre_tgt_smul, smul_inv_smul]

@[simp] theorem equivAdjOp_permBasisVec [Fintype Y.E] [DecidableEq Y.V] (w : Y.V) :
    equivAdjOp K G Y (permBasisVec K G w) =
      ∑ e ∈ outgoingDarts Y w, permBasisVec K G (Y.tgt e) := by
  unfold equivAdjOp
  change (equivChain0LinearEquiv K G Y).symm
    (adjOp K Y (equivChain0LinearEquiv K G Y (permBasisVec K G w))) = _
  rw [equivChain0LinearEquiv_permBasisVec, adjOp_single_outgoingDarts, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [equivChain0LinearEquiv_symm_single, one_smul]

/-- Equivariant operator `𝓠 = 𝓓 - 𝓘 ∈ End_{K[G]}(C₀(Y))`. -/
def equivQOp : Module.End (MonoidAlgebra K G) (EquivChain0 K G Y) :=
  equivValencyOp K G Y - LinearMap.id

@[simp] theorem equivQOp_apply (D : EquivChain0 K G Y) :
    equivQOp K G Y D = equivValencyOp K G Y D - D := by
  unfold equivQOp; rfl

/-- Equation `(4.4)`: three-term equivariant operator polynomial
`Δ(u) = 𝓘 - 𝓐 u + 𝓠 u² ∈ End_{K[G]}(C₀(Y))[u]`. -/
def equivDeltaPoly [Fintype Y.E] :
    Polynomial (Module.End (MonoidAlgebra K G) (EquivChain0 K G Y)) :=
  1 - Polynomial.C (equivAdjOp K G Y) * Polynomial.X +
    Polynomial.C (equivQOp K G Y) * Polynomial.X ^ 2

/-- Unfolding equation for `equivDeltaPoly`. -/
theorem equivDeltaPoly_def [Fintype Y.E] :
    equivDeltaPoly K G Y =
      1 - Polynomial.C (equivAdjOp K G Y) * Polynomial.X +
        Polynomial.C (equivQOp K G Y) * Polynomial.X ^ 2 := by
  unfold equivDeltaPoly; rfl
end EquivariantOperators

section EquivariantIhara
variable (K : Type*) [Field K] [CharZero K] (G : Type*) [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]

/-- Projective determinant polynomial `η_Y(u) = det_{K[G][u]}(ω(Δ(u))) ∈ K[G][u]`. -/
def equivEta [Finite Y.V] [Fintype Y.E] : Polynomial (MonoidAlgebra K G) :=
  LinearMap.projectiveDet
    (omegaPoly (MonoidAlgebra K G) (EquivChain0 K G Y) (equivDeltaPoly K G Y))

/-- Unfolding equation for `equivEta`. -/
theorem equivEta_def [Finite Y.V] [Fintype Y.E] :
    equivEta K G Y =
      LinearMap.projectiveDet
        (omegaPoly (MonoidAlgebra K G) (EquivChain0 K G Y) (equivDeltaPoly K G Y)) := by
  unfold equivEta; rfl

/-- Constant term of `η_Y(u)` is `1` (`η_Y(u) ∈ 1 + u K[G][u]`). -/
@[simp] theorem coeff_zero_equivEta [Finite Y.V] [Fintype Y.E] :
    (equivEta K G Y).coeff 0 = 1 := by
  classical
  let R := MonoidAlgebra K G
  let M := EquivChain0 K G Y
  let N := PermSupplement K G Y.V
  let S := MulAction.orbitRel.Quotient G Y.V
  let _ := Fintype.ofFinite S
  let e0 : (M × N) ≃ₗ[R] (S → R) := permModuleProdSupplementEquiv K G Y.V
  let b0 : Module.Basis S R (M × N) := (Pi.basisFun R S).map e0.symm
  let bPoly : Module.Basis S R[X] (ModulePoly R (M × N)) := ModulePoly.basis b0
  have _ : Module.Finite R[X] (ModulePoly R (M × N)) := Module.Finite.of_basis bPoly
  have _ : Module.Free R[X] (ModulePoly R (M × N)) := Module.Free.of_basis bPoly
  let eProd := modulePolyProdEquiv R M N
  rw [Polynomial.coeff_zero_eq_eval_zero, equivEta_def,
    projectiveDet_eq_det_of_equiv_prod eProd,
    ← LinearMap.det_toMatrix bPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix
      (LinearMap.toMatrix bPoly bPoly
        (eProd.conj ((omegaPoly R M (equivDeltaPoly K G Y)).prodMap LinearMap.id))) = 1 := by
    apply Matrix.ext; intro s₁ s₂
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      LinearMap.toMatrix_apply, Matrix.one_apply, ← Polynomial.coeff_zero_eq_eval_zero]
    have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := rfl
    have hcoeff0 : (eProd.conj ((omegaPoly R M (equivDeltaPoly K G Y)).prodMap LinearMap.id)
        (bPoly s₂)).coeff 0 = b0 s₂ := by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        coeff_modulePolyProdEquiv, LinearMap.prodMap_apply, LinearMap.id_apply,
        coeff_omegaPoly_apply, hanti0, sum_singleton]
      have hdelta0 : (equivDeltaPoly K G Y).coeff 0 = 1 := by simp [equivDeltaPoly_def]
      have hb2 : (bPoly s₂).coeff 0 = b0 s₂ := by
        rw [ModulePoly.basis_apply]
        simp [PolynomialModule.lsingle_apply]
      rw [hdelta0, one_apply_eq_self, coeff_fst_modulePolyProdEquiv_symm,
        coeff_snd_modulePolyProdEquiv_symm, hb2, Prod.mk.eta]
    have hsmul0 (p : R[X]) (m : M × N) :
        (p • ModulePoly.ofModule R (M × N) m).coeff 0 = p.coeff 0 • m := by
      have h1 : (p • ModulePoly.ofModule R (M × N) m).coeff 0 =
          ((p : R⟦X⟧) • (ModulePoly.toPowerSeries (ModulePoly.ofModule R (M × N) m))).coeff 0 := by
        rw [← ModulePoly.coeff_toPowerSeries, map_smul]; rfl
      rw [h1, ModulePowerSeries.coeff_smul, hanti0, sum_singleton,
        Polynomial.coeff_coe, ModulePoly.coeff_toPowerSeries]
      simp [PolynomialModule.lsingle_apply]
    have hrepr0 : ∀ z : ModulePoly R (M × N),
        (bPoly.repr z s₁).coeff 0 = b0.repr (z.coeff 0) s₁ := by
      intro z
      have hz := congrArg (fun w : ModulePoly R (M × N) ↦
        (Finsupp.lapply s₁ : (S →₀ R) →ₗ[R] R) (b0.repr (w.coeff 0)))
        (bPoly.sum_repr z).symm
      have hsum_coeff : (∑ s : S, bPoly.repr z s • bPoly s).coeff 0 =
          ∑ s : S, (bPoly.repr z s).coeff 0 • b0 s := by
        have h2 := congrArg (fun w : ModulePowerSeries R (M × N) ↦ w.coeff 0)
          (map_sum (ModulePoly.toPowerSeries (R := R) (M := M × N))
            (fun s : S ↦ bPoly.repr z s • bPoly s) Finset.univ)
        simp only [ModulePoly.coeff_toPowerSeries, ModulePowerSeries.coeff_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [show bPoly s = ModulePoly.ofModule R (M × N) (b0 s) from ModulePoly.basis_apply b0 s,
          hsmul0]
      rw [hsum_coeff, map_sum, map_sum] at hz
      have hsum_eq : (∑ s : S, (Finsupp.lapply s₁ : (S →₀ R) →ₗ[R] R)
          (b0.repr ((bPoly.repr z s).coeff 0 • b0 s))) =
          (bPoly.repr z s₁).coeff 0 := by
        simp_rw [Finsupp.lapply_apply, map_smul, b0.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_apply]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s₁) h]
      simpa [Finsupp.lapply_apply] using hsum_eq.symm.trans hz.symm
    rw [hrepr0, hcoeff0, b0.repr_self, Finsupp.single_apply]
    by_cases hs : s₁ = s₂ <;> simp [hs, eq_comm]
  rw [hmat, Matrix.det_one]
end EquivariantIhara

section EquivariantGamma
variable (K : Type*) [Field K] [CharZero K] (G : Type*) [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [Finite Y.V] [Finite Y.E]

/-- Equivariant Euler factor `γ_Y(u) = (1 - u²)^{-χ_{K[G]}(Y)} ∈ 1 + u K[G]⟦u⟧`. -/
def equivGamma : PowerSeries (MonoidAlgebra K G) :=
  powerSeriesPow (1 - (PowerSeries.X : PowerSeries (MonoidAlgebra K G)) ^ 2)
    (-equivEulerChar K G Y)

/-- Unfolding equation for `equivGamma`. -/
theorem equivGamma_def :
    equivGamma K G Y =
      powerSeriesPow (1 - (PowerSeries.X : PowerSeries (MonoidAlgebra K G)) ^ 2)
        (-equivEulerChar K G Y) := by
  unfold equivGamma; rfl

@[simp] theorem constantCoeff_equivGamma :
    PowerSeries.constantCoeff (equivGamma K G Y) = 1 :=
  constantCoeff_powerSeriesPow _ _

/-- Complex specialization `γ_Y(u) ∈ ℂ[G]⟦u⟧`. -/
abbrev equivGammaC : PowerSeries (MonoidAlgebra ℂ G) :=
  equivGamma ℂ G Y
end EquivariantGamma

section EquivariantIharaZeta
variable (K : Type*) [Field K] [CharZero K] (G : Type*) [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]

/-- Constant term of `η_Y(u)` viewed in `K[G]⟦u⟧` is `1`. -/
theorem constantCoeff_coe_equivEta [Finite Y.V] [Fintype Y.E] :
    PowerSeries.constantCoeff
      ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) :
        PowerSeries (MonoidAlgebra K G)) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_equivEta]

/-- Unit in `(K[G]⟦u⟧)ˣ` representing `γ_Y(u) · η_Y(u) ∈ 1 + u K[G]⟦u⟧`. -/
def equivIharaInvUnit [Finite Y.V] [Fintype Y.E] :
    (PowerSeries (MonoidAlgebra K G))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_mul, constantCoeff_equivGamma, constantCoeff_coe_equivEta, mul_one]
    exact isUnit_one :
    IsUnit (PowerSeries.constantCoeff (equivGamma K G Y *
      ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) :
        PowerSeries (MonoidAlgebra K G)))))).unit

/-- Definition 4.3: equivariant Ihara zeta power series `θ_Y(u)` defined
by `θ_Y(u)⁻¹ = γ_Y(u) · η_Y(u) ∈ 1 + u K[G]⟦u⟧ ⊆ K[G]⟦u⟧ˣ`. -/
def equivIharaZeta [Finite Y.V] [Fintype Y.E] :
    PowerSeries (MonoidAlgebra K G) :=
  ((equivIharaInvUnit K G Y)⁻¹ : (PowerSeries (MonoidAlgebra K G))ˣ)

/-- Unit structure of `θ_Y(u)` in `(K[G]⟦u⟧)ˣ`. -/
def equivIharaZetaUnit [Finite Y.V] [Fintype Y.E] :
    (PowerSeries (MonoidAlgebra K G))ˣ :=
  (equivIharaInvUnit K G Y)⁻¹

@[simp] theorem val_equivIharaZetaUnit [Finite Y.V] [Fintype Y.E] :
    ((equivIharaZetaUnit K G Y : (PowerSeries (MonoidAlgebra K G))ˣ) :
      PowerSeries (MonoidAlgebra K G)) = equivIharaZeta K G Y := by
  unfold equivIharaZetaUnit equivIharaZeta; rfl

/-- Defining relation `θ_Y(u) * (γ_Y(u) * η_Y(u)) = 1` and `θ_Y(u)⁻¹ = γ_Y(u) * η_Y(u)`. -/
theorem equivIharaZeta_inv_eq [Finite Y.V] [Fintype Y.E] :
    ((equivIharaZetaUnit K G Y)⁻¹ : (PowerSeries (MonoidAlgebra K G))ˣ).val =
      equivGamma K G Y * ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) :
        PowerSeries (MonoidAlgebra K G)) ∧
    equivIharaZeta K G Y * (equivGamma K G Y *
      ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) :
        PowerSeries (MonoidAlgebra K G))) = 1 := by
  have hspec : (equivIharaInvUnit K G Y : PowerSeries (MonoidAlgebra K G)) =
      equivGamma K G Y * ((equivEta K G Y : Polynomial (MonoidAlgebra K G)) :
        PowerSeries (MonoidAlgebra K G)) := IsUnit.unit_spec _
  refine ⟨by rw [equivIharaZetaUnit, inv_inv, hspec], ?_⟩
  rw [← hspec]
  exact Units.inv_mul (equivIharaInvUnit K G Y)

@[simp] theorem constantCoeff_equivIharaZeta [Finite Y.V] [Fintype Y.E] :
    PowerSeries.constantCoeff (equivIharaZeta K G Y) = 1 := by
  have h := (equivIharaZeta_inv_eq K G Y).2
  have hc := congrArg (PowerSeries.constantCoeff (R := MonoidAlgebra K G)) h
  simpa [map_mul] using hc

/-- Complex specialization `η_Y(u) ∈ ℂ[G][u]`. -/
abbrev equivEtaC [Finite Y.V] [Fintype Y.E] : Polynomial (MonoidAlgebra ℂ G) :=
  equivEta ℂ G Y

/-- Complex specialization `θ_Y(u) ∈ ℂ[G]⟦u⟧`. -/
abbrev equivIharaZetaC [Finite Y.V] [Fintype Y.E] :
    PowerSeries (MonoidAlgebra ℂ G) :=
  equivIharaZeta ℂ G Y
end EquivariantIharaZeta

end
end Papers.arxiv_2508_07373
