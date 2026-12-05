module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.Structure

/-!
# Semilattice Decomposition and Semilattice-Indexed `I[2]` / `I[2]_ε` Constructions

Formalizes §§6.0–6.1 of `arXiv:2503.10816` (`McCarthy_algebras.tex`,
ll. 1815–1963):
- **Semilattice decomposition (`\label{t:Decomp}`, ll. 1818–1853)**: `SemilatticeDirectSystem`,
  `DecomposesIntoSDS`, `mkSemilatticeDirectSystem_factorHom`, `fiberTransitionHom`,
  `mkSemilatticeDirectSystem`, `decompTheorem`, `decompTheorem_fibers_boolean`.
- **Footnote 4 replica characterization (l. 1856)**: `fiberEqRel`,
  `exists_congruence_fiberEqRel_iff`, `subsingleton_skeleton_iff_mem_baCloseds`,
  `exists_congruence_fiberEqRel_iff_mem_baCloseds`, `subsingleton_of_surjective_mem_slCloseds`,
  `exists_semilattice_quotient_skeleton_iff`.
- **`I[2]` (`\label{t:Mc from SL}`, ll. 1867–1953)**: `TwoFiber`,
  `TwoFiber.act`, `TwoFiber.instIUband`, `TwoFiber.act_mul`, `TwoFiber.instMKAlgebra`,
  `TwoFiber.skeletonOrderIso`, `exists_mkAlgebra_skeleton_orderIso`, `TwoFiber.fiberEquivTwo`.
- **Prop. 6.5 (`I[2]_ε`, ll. 1955–1962) & witnesses**: `TwoFiberEps`, `TwoFiberEps.instIUband`,
  `TwoFiberEps.topCong`, `TwoFiberEps.quotHom`, `TwoFiberEps.instMKAlgebra`,
  `TwoFiberEps.equivQuotient`, `TwoFiberEps.skeletonOrderIso`,
  `subsingleton_fiber_top_twoFiberEps`, `fiberEquivTwo_coe_twoFiberEps`,
  `twoFiber_bool_nontrivial_skeleton`, `twoFiber_bool_not_mem_baCloseds`,
  `twoFiberEps_bool_nontrivial_skeleton`, `twoFiberEpsPUnitEquivM3`.

## Source notes

- **Nullary operations in SDS decomposition (`\label{t:Decomp}`, l. 1820)**: the source defines
  decomposition via `f^A ↾ B_i^n = f^{B_i}` for every `n`-ary operation `f ∈ τ` (including the
  nullary constants `0, 1`), which fails at `n = 0` for any McCarthy algebra with a nontrivial
  skeleton (`not_exists_unrestricted_sds_decomp_of_nontrivial_skeleton`,
  `not_exists_unrestricted_sds_decomp_m3`). `DecomposesIntoSDS.map_fun_pos` states the sharp
  repaired compatibility law for all positive arities (`0 < n`), established in `decompTheorem`.
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w w₁ w₂

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: Semilattice Direct Systems and Semilattice Decomposition -/

/-- A *semilattice direct system* of `L`-structures: a join-semilattice `Index`, fiber structures
`fiber : Index → Type*`, and transition homomorphisms `map hij : fiber i →[L] fiber j` (`i ≤ j`)
with `map (le_refl i) = id` and `map hjk ∘ map hij = map (hij.trans hjk)`. -/
structure SemilatticeDirectSystem (L : Language.{u, v}) :
    Type (max u v (w₁ + 1) (w₂ + 1)) where
  /-- Semilattice index type. -/
  Index : Type w₁
  /-- Join-semilattice structure on `Index`. -/
  [instSemilattice : SemilatticeSup Index]
  /-- Family of fiber carriers indexed by `Index`. -/
  fiber : Index → Type w₂
  /-- `L`-structure on each fiber `fiber i`. -/
  [instStructure : ∀ i, L.Structure (fiber i)]
  /-- Transition `L`-homomorphism `fiber i →[L] fiber j` for `i ≤ j`. -/
  map : ∀ {i j : Index}, i ≤ j → (fiber i →[L] fiber j)
  /-- Identity transition law `p_{ii} = id`. -/
  map_id : ∀ i, map (le_refl i) = Language.Hom.id L (fiber i)
  /-- Composition transition law `p_{jk} ∘ p_{ij} = p_{ik}`. -/
  map_comp : ∀ {i j k : Index} (hij : i ≤ j) (hjk : j ≤ k),
    (map hjk).comp (map hij) = map (hij.trans hjk)

instance instSemilatticeDirectSystemIndex {L : Language.{u, v}}
    (S : SemilatticeDirectSystem.{u, v, w₁, w₂} L) : SemilatticeSup S.Index :=
  S.instSemilattice

instance instSemilatticeDirectSystemFiber {L : Language.{u, v}}
    (S : SemilatticeDirectSystem.{u, v, w₁, w₂} L) (i : S.Index) : L.Structure (S.fiber i) :=
  S.instStructure i

@[simp] theorem SemilatticeDirectSystem.map_id_apply {L : Language.{u, v}}
    (S : SemilatticeDirectSystem.{u, v, w₁, w₂} L) (i : S.Index) (x : S.fiber i) :
    S.map (le_refl i) x = x := by rw [S.map_id i]; rfl

@[simp] theorem SemilatticeDirectSystem.map_comp_apply {L : Language.{u, v}}
    (S : SemilatticeDirectSystem.{u, v, w₁, w₂} L) {i j k : S.Index} (hij : i ≤ j) (hjk : j ≤ k)
    (x : S.fiber i) : S.map hjk (S.map hij x) = S.map (hij.trans hjk) x := by
  rw [← S.map_comp hij hjk]; rfl

/-- An `L`-structure `A` *decomposes* into a semilattice direct system `S` if `A` is in bijection
with `Σ i : S.Index, S.fiber i` and every positive-arity (`0 < n`) operation on each fiber
agrees with the restriction from `A`. -/
structure DecomposesIntoSDS {L : Language.{u, v}} (A : Type*) [L.Structure A]
    (S : SemilatticeDirectSystem.{u, v, w₁, w₂} L) where
  /-- Bijection identifying `A` with the disjoint union of the fibers `S.fiber i`. -/
  equiv : A ≃ Σ i : S.Index, S.fiber i
  /-- Positive-arity (`0 < n`) operations on each fiber restrict the operations of `A`. -/
  map_fun_pos : ∀ (i : S.Index) {n : ℕ}, 0 < n → ∀ (f : L.Functions n) (x : Fin n → S.fiber i),
    equiv.symm ⟨i, Structure.funMap f x⟩ = Structure.funMap f (fun k ↦ equiv.symm ⟨i, x k⟩)

section DecomposesIntoSDSLemmas

theorem DecomposesIntoSDS.iUnion_range_eq_univ {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {S : SemilatticeDirectSystem.{u, v, w₁, w₂} L} (d : DecomposesIntoSDS A S) :
    (⋃ i : S.Index, Set.range (fun x : S.fiber i ↦ d.equiv.symm ⟨i, x⟩)) = Set.univ := by
  ext a; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨(d.equiv a).1, (d.equiv a).2, by simp⟩

theorem DecomposesIntoSDS.pairwise_disjoint_range {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {S : SemilatticeDirectSystem.{u, v, w₁, w₂} L} (d : DecomposesIntoSDS A S) :
    Pairwise (Function.onFun Disjoint fun i : S.Index ↦
      Set.range (fun x : S.fiber i ↦ d.equiv.symm ⟨i, x⟩)) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]
  rintro a ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij (congrArg Sigma.fst (d.equiv.symm.injective hy)).symm

theorem DecomposesIntoSDS.map_compl {A : Type*} [IUband A] [iUbandLang.Structure A]
    [CompatibleIMonoidStructure A] {S : SemilatticeDirectSystem.{0, 0, w₁, w₂} iUbandLang}
    (d : DecomposesIntoSDS A S) (i : S.Index) [IUband (S.fiber i)]
    [CompatibleIMonoidStructure (S.fiber i)] (x : S.fiber i) :
    d.equiv.symm ⟨i, xᶜ⟩ = (d.equiv.symm ⟨i, x⟩)ᶜ := by
  simpa only [CompatibleIMonoidStructure.funMap_compl, Matrix.cons_val_zero] using
    d.map_fun_pos i Nat.zero_lt_one iUbandComplFunc ![x]

theorem DecomposesIntoSDS.map_add {A : Type*} [IUband A] [iUbandLang.Structure A]
    [CompatibleIMonoidStructure A] {S : SemilatticeDirectSystem.{0, 0, w₁, w₂} iUbandLang}
    (d : DecomposesIntoSDS A S) (i : S.Index) [IUband (S.fiber i)]
    [CompatibleIMonoidStructure (S.fiber i)] (x y : S.fiber i) :
    d.equiv.symm ⟨i, x + y⟩ = d.equiv.symm ⟨i, x⟩ + d.equiv.symm ⟨i, y⟩ := by
  simpa only [CompatibleIMonoidStructure.funMap_add, Matrix.cons_val_zero,
    Matrix.cons_val_one] using d.map_fun_pos i (by omega) iUbandAddFunc ![x, y]

theorem DecomposesIntoSDS.map_mul {A : Type*} [IUband A] [iUbandLang.Structure A]
    [CompatibleIMonoidStructure A] {S : SemilatticeDirectSystem.{0, 0, w₁, w₂} iUbandLang}
    (d : DecomposesIntoSDS A S) (i : S.Index) [IUband (S.fiber i)]
    [CompatibleIMonoidStructure (S.fiber i)] (x y : S.fiber i) :
    d.equiv.symm ⟨i, x * y⟩ = d.equiv.symm ⟨i, x⟩ * d.equiv.symm ⟨i, y⟩ := by
  simpa only [CompatibleIMonoidStructure.funMap_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] using d.map_fun_pos i (by omega) iUbandMulFunc ![x, y]

/-- Whenever `i ≠ ⊥` in `Skeleton A`, the fiber zero `(0 : Fiber i)` differs from `(0 : A)`. -/
theorem fiber_zero_ne_zero_of_ne_bot {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    (hi : i ≠ ⊥) : ((0 : Fiber i) : A) ≠ 0 := by
  rw [Fiber.coe_zero]; intro h; exact hi (Skeleton.ext h)

end DecomposesIntoSDSLemmas

section MKDecomp

private lemma add_mem_fiberSet_of_le {A : Type*} [IUband A] [MKAlgebra A] {i j : Skeleton A}
    (hij : i ≤ j) {x : A} (hx : x ∈ fiberSet i) : (j : A) + x ∈ fiberSet j := by
  rw [mem_fiberSet_iff]
  calc zeroAt ((j : A) + x)
      = ((zeroAt (upsetHom j x) : Upset j) : A) := (Upset.coe_zeroAt (upsetHom j x)).symm
    _ = ((upsetHom j (zeroAt x) : Upset j) : A) := by rw [IMonoid.map_zeroAt]
    _ = (j : A) + zeroAt x := coe_upsetHom_apply j (zeroAt x)
    _ = (j : A) + (i : A) := by rw [mem_fiberSet_iff.mp hx]
    _ = (j : A) := by rw [← Skeleton.coe_sup j i, sup_of_le_left hij]

/-- Canonical factoring `iUbandLang`-homomorphism `g : Upset i →[iUbandLang] Upset j` for `i ≤ j`
obtained from `kerI i ≤ kerI j` via `(kerI i).lift (upsetHom j)`. -/
noncomputable def mkSemilatticeDirectSystem_factorHom {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) : Upset i →[iUbandLang] Upset j :=
  ((kerI i).lift (upsetHom j) (by rw [ker_upsetHom]; exact kerI_mono hij)).comp
    (upsetEquivQuotient i).toHom

/-- Commutative diagram `g ∘ upsetHom i = upsetHom j` for `i ≤ j`. -/
theorem mkSemilatticeDirectSystem_factorHom_comp {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) :
    (mkSemilatticeDirectSystem_factorHom hij).comp (upsetHom i) = upsetHom j := by
  ext a; simp only [mkSemilatticeDirectSystem_factorHom, Hom.comp_apply, Equiv.coe_toHom,
    upsetEquivQuotient_upsetHom, Congruence.lift_toQuotient]

/-- Uniqueness of the factoring homomorphism `g : Upset i →[iUbandLang] Upset j`. -/
theorem mkSemilatticeDirectSystem_factorHom_unique {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) (g : Upset i →[iUbandLang] Upset j)
    (hg : g.comp (upsetHom i) = upsetHom j) : g = mkSemilatticeDirectSystem_factorHom hij := by
  refine DFunLike.ext g (mkSemilatticeDirectSystem_factorHom hij) fun x ↦ ?_
  obtain ⟨a, rfl⟩ := upsetHom_surjective i x
  exact (DFunLike.congr_fun hg a).trans
    (DFunLike.congr_fun (mkSemilatticeDirectSystem_factorHom_comp hij) a).symm

/-- Explicit action of `mkSemilatticeDirectSystem_factorHom hij` on `x : Upset i`. -/
theorem mkSemilatticeDirectSystem_factorHom_eq_upsetHom {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) (x : Upset i) :
    mkSemilatticeDirectSystem_factorHom hij x = upsetHom j (x : A) := by
  rw [← mkSemilatticeDirectSystem_factorHom_comp hij, Hom.comp_apply,
    show upsetHom i (x : A) = x from Upset.ext (addLE_iff.mp x.le_val)]

@[simp] theorem mkSemilatticeDirectSystem_factorHom_apply {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) (x : Upset i) :
    (mkSemilatticeDirectSystem_factorHom hij x : A) = (j : A) + (x : A) := by
  rw [mkSemilatticeDirectSystem_factorHom_eq_upsetHom, coe_upsetHom_apply]

/-- Transition homomorphism `p_{ij} : Fiber i →[iUbandLang] Fiber j` for `i ≤ j`, given by
restricting `upsetHom j` (`x ↦ (j : A) + x`) to `Fiber i`. -/
def fiberTransitionHom {A : Type*} [IUband A] [MKAlgebra A] {i j : Skeleton A} (hij : i ≤ j) :
    Fiber i →[iUbandLang] Fiber j :=
  IMonoid.mkHom (fun x ↦ ⟨(j : A) + (x : A), add_mem_fiberSet_of_le hij x.mem_fiberSet⟩)
    (fun x y ↦ Fiber.ext <| by
      simpa only [Fiber.coe_mul, Upset.coe_mul, coe_upsetHom_apply] using
        congrArg (fun u : Upset j ↦ (u : A)) (IMonoid.map_mul (upsetHom j) (x : A) (y : A)))
    (Fiber.ext <| by
      change (j : A) + oneAt (i : A) = oneAt (j : A)
      rw [oneAt_def, ← IMonoid.add_assoc, ← Skeleton.coe_sup j i, sup_of_le_left hij, oneAt_def])
    (fun x ↦ Fiber.ext <| by
      simpa only [Fiber.coe_compl, Upset.coe_compl, coe_upsetHom_apply] using
        congrArg (fun u : Upset j ↦ (u : A)) (IMonoid.map_compl (upsetHom j) (x : A)))

@[simp] theorem fiberTransitionHom_apply {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) (x : Fiber i) :
    ((fiberTransitionHom hij x : Fiber j) : A) = (j : A) + (x : A) := by rfl

/-- Compatibility of `fiberTransitionHom hij` with `mkSemilatticeDirectSystem_factorHom hij`. -/
theorem fiberTransitionHom_eq_factorHom {A : Type*} [IUband A] [MKAlgebra A]
    {i j : Skeleton A} (hij : i ≤ j) (x : Fiber i) :
    ((fiberTransitionHom hij x : Fiber j) : A) =
      (mkSemilatticeDirectSystem_factorHom hij ⟨(x : A), x.mem_fiberSet.1⟩ : A) := by
  rw [fiberTransitionHom_apply, mkSemilatticeDirectSystem_factorHom_apply]

theorem fiberTransitionHom_id {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    fiberTransitionHom (le_refl i) = Language.Hom.id iUbandLang (Fiber i) :=
  DFunLike.ext _ _ fun x ↦ Fiber.ext <| by
    rw [fiberTransitionHom_apply, Language.Hom.id_apply]; exact addLE_iff.mp x.mem_fiberSet.1

theorem fiberTransitionHom_comp {A : Type*} [IUband A] [MKAlgebra A] {i j k : Skeleton A}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (fiberTransitionHom hjk).comp (fiberTransitionHom hij) =
      fiberTransitionHom (hij.trans hjk) :=
  DFunLike.ext _ _ fun x ↦ Fiber.ext <| by
    change (k : A) + ((j : A) + (x : A)) = (k : A) + (x : A)
    rw [← IMonoid.add_assoc, ← Skeleton.coe_sup k j, sup_of_le_left hjk]

/-- Canonical semilattice direct system `(Skeleton A, Fiber, p_{ij})` of an `MKAlgebra A`. -/
@[expose] def mkSemilatticeDirectSystem (A : Type*) [IUband A] [MKAlgebra A] :
    SemilatticeDirectSystem iUbandLang where
  Index := Skeleton A; fiber := Fiber; map := fiberTransitionHom
  map_id := fiberTransitionHom_id; map_comp := fiberTransitionHom_comp

/-- **Semilattice Decomposition Theorem**: every `MKAlgebra A` decomposes into the semilattice
direct system `mkSemilatticeDirectSystem A` of its Boolean fibers. -/
def decompTheorem (A : Type*) [IUband A] [MKAlgebra A] :
    DecomposesIntoSDS A (mkSemilatticeDirectSystem A) where
  equiv := equivSigmaFiber A
  map_fun_pos := fun _ {_} hn f _ ↦ by
    cases f <;> first | exact absurd hn (Nat.lt_irrefl 0) | rfl

@[simp] theorem decompTheorem_equiv {A : Type*} [IUband A] [MKAlgebra A] :
    (decompTheorem A).equiv = equivSigmaFiber A := by rfl

/-- Every fiber of `mkSemilatticeDirectSystem A` is a Boolean algebra in `baCloseds`. -/
theorem decompTheorem_fibers_boolean (A : Type u) [IUband A] [MKAlgebra A]
    (i : (mkSemilatticeDirectSystem A).Index) :
    Bundled.of (c := iUbandLang.Structure) ((mkSemilatticeDirectSystem A).fiber i) ∈
      (baCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)) :=
  let j : Skeleton A := i
  ((MKAlgebra.booleanAlgebra_tfae (Fiber j)).out 6 2).mp
    (inferInstance : IsRightBoundedIUband (Fiber j))

/-- **Source note 12 counterexample (`McCarthy_algebras.tex:1820`)**: for any `MKAlgebra A` with a
nontrivial semilattice skeleton, no bijection `e : A ≃ Σ i, Fiber i` satisfies the unrestricted
`∀ n` decomposition condition `f^A ↾ B_i^n = f^{B_i}`, because evaluating at the nullary operation
`iUbandZeroFunc` (`n = 0`) forces `e.symm ⟨i, 0⟩ = 0` for all `i`, contradicting injectivity. -/
theorem not_exists_unrestricted_sds_decomp_of_nontrivial_skeleton (A : Type*) [IUband A]
    [MKAlgebra A] [Nontrivial (Skeleton A)] :
    ¬ ∃ e : A ≃ Σ i : (mkSemilatticeDirectSystem A).Index, (mkSemilatticeDirectSystem A).fiber i,
        ∀ (i : (mkSemilatticeDirectSystem A).Index) {n : ℕ}
          (f : iUbandLang.Functions n) (x : Fin n → (mkSemilatticeDirectSystem A).fiber i),
          e.symm ⟨i, Structure.funMap f x⟩ = Structure.funMap f (fun k ↦ e.symm ⟨i, x k⟩) := by
  rintro ⟨e, he⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Skeleton A)
  have hi := he i (n := 0) iUbandZeroFunc Fin.elim0
  have hj := he j (n := 0) iUbandZeroFunc Fin.elim0
  have hfun : (fun k : Fin 0 ↦ e.symm ⟨i, Fin.elim0 k⟩) =
      (fun k : Fin 0 ↦ e.symm ⟨j, Fin.elim0 k⟩) := funext fun k ↦ Fin.elim0 k
  have heq := hi.trans ((congrArg (Structure.funMap iUbandZeroFunc) hfun).trans hj.symm)
  exact hij (congrArg Sigma.fst (e.symm.injective heq))

/-- Concrete counterexample on `M3` to the unrestricted `∀ n` decomposition condition of
`McCarthy_algebras.tex:1820`. -/
theorem not_exists_unrestricted_sds_decomp_m3 :
    ¬ ∃ e : M3 ≃ Σ i : (mkSemilatticeDirectSystem M3).Index,
        (mkSemilatticeDirectSystem M3).fiber i,
        ∀ (i : (mkSemilatticeDirectSystem M3).Index) {n : ℕ}
          (f : iUbandLang.Functions n) (x : Fin n → (mkSemilatticeDirectSystem M3).fiber i),
          e.symm ⟨i, Structure.funMap f x⟩ = Structure.funMap f (fun k ↦ e.symm ⟨i, x k⟩) := by
  have : Nontrivial (Skeleton M3) :=
    ⟨⟨⊥, zeroAtSkeleton M3.eps, fun h ↦ by
      have hc : ((⊥ : Skeleton M3) : M3) = (zeroAtSkeleton M3.eps : M3) := congrArg Skeleton.val h
      change (0 : M3) = M3.eps at hc
      exact nomatch hc⟩⟩
  exact not_exists_unrestricted_sds_decomp_of_nontrivial_skeleton M3

end MKDecomp

/-! ### Section 2: Footnote 4 Semilattice-Replica Characterization -/

section ReplicaCharacterization

/-- Fiber equivalence relation `x ~ y ↔ zeroAtSkeleton x = zeroAtSkeleton y`. -/
@[expose] def fiberEqRel (A : Type*) [IUband A] (x y : A) : Prop :=
  zeroAtSkeleton x = zeroAtSkeleton y

theorem fiberEqRel_def (A : Type*) [IUband A] (x y : A) :
    fiberEqRel A x y = (zeroAtSkeleton x = zeroAtSkeleton y) := rfl

@[simp, grind =] theorem fiberEqRel_iff {A : Type*} [IUband A] {x y : A} :
    fiberEqRel A x y ↔ zeroAt x = zeroAt y := by
  rw [fiberEqRel_def, ← Skeleton.coe_inj, coe_zeroAtSkeleton, coe_zeroAtSkeleton]

theorem fiberEqRel_iff_exists_mem_fiberSet {A : Type*} [IUband A] [MKAlgebra A] {x y : A} :
    fiberEqRel A x y ↔ ∃ i : Skeleton A, x ∈ fiberSet i ∧ y ∈ fiberSet i := by
  simp only [fiberEqRel_def, mem_fiberSet_iff_zeroAtSkeleton]
  exact ⟨fun h ↦ ⟨zeroAtSkeleton x, rfl, h.symm⟩, fun ⟨_, hx, hy⟩ ↦ hx.trans hy.symm⟩

/-- In an `MKAlgebra A`, `fiberEqRel A` is a congruence iff `Skeleton A` is a `Subsingleton`. -/
theorem exists_congruence_fiberEqRel_iff (A : Type*) [IUband A] [MKAlgebra A] :
    (∃ c : iUbandLang.Congruence A, ∀ x y, c x y ↔ fiberEqRel A x y) ↔
      Subsingleton (Skeleton A) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun i j ↦ ?_⟩, fun _ ↦ ⟨⊤, fun x y ↦ ?_⟩⟩
  · have h10 : c 1 0 := (hc 1 0).mpr (by rw [fiberEqRel_iff, zeroAt_one, zeroAt_zero])
    have hfa : ∀ a : A, zeroAt a = 0 := fun a ↦ by
      have hca : c (1 + a) (0 + a) := c.fun_equiv iUbandAddFunc (x := ![1, a]) (y := ![0, a])
        fun k ↦ by fin_cases k <;> [exact h10; exact c.refl a]
      rw [one_add_of_isLeftBoundedIUband a, IMonoid.zero_add] at hca
      exact (fiberEqRel_iff.mp ((hc 1 a).mp hca)).symm.trans zeroAt_one
    exact Skeleton.ext ((Skeleton.zeroAt_coe i).symm.trans ((hfa i).trans
      ((hfa j).symm.trans (Skeleton.zeroAt_coe j))))
  · simp only [Congruence.top_rel, fiberEqRel_def,
      Subsingleton.elim (zeroAtSkeleton x) (zeroAtSkeleton y)]

/-- An `MKAlgebra A` has a trivial semilattice skeleton iff `A ∈ baCloseds`. -/
theorem subsingleton_skeleton_iff_mem_baCloseds (A : Type u) [IUband A] [MKAlgebra A] :
    Subsingleton (Skeleton A) ↔
      Bundled.of (c := iUbandLang.Structure) A ∈
        (baCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)) := by
  refine ⟨fun hsub ↦ ?_, fun hba ↦ ?_⟩
  · have hrb : IsRightBoundedIUband A := ⟨fun a ↦ by
      have hbot :=
        congrArg (fun k : Skeleton A ↦ (k : A)) (@Subsingleton.elim _ hsub (zeroAtSkeleton a) ⊥)
      simpa only [coe_zeroAtSkeleton, zeroAt_def, Skeleton.coe_bot] using hbot⟩
    exact ((MKAlgebra.booleanAlgebra_tfae A).out 6 2).mp hrb
  · have hrb : IsRightBoundedIUband A := ((MKAlgebra.booleanAlgebra_tfae A).out 2 6).mp hba
    exact ⟨fun i j ↦ Skeleton.ext <| by
      have hk (k : Skeleton A) : (k : A) = 0 := by
        rw [← Skeleton.zeroAt_coe k, zeroAt_def, @IsRightBoundedIUband.mul_zero A _ hrb]
      exact (hk i).trans (hk j).symm⟩

/-- `fiberEqRel A` is a congruence on an `MKAlgebra A` iff `A ∈ baCloseds`. -/
theorem exists_congruence_fiberEqRel_iff_mem_baCloseds (A : Type u) [IUband A] [MKAlgebra A] :
    (∃ c : iUbandLang.Congruence A, ∀ x y, c x y ↔ fiberEqRel A x y) ↔
      Bundled.of (c := iUbandLang.Structure) A ∈
        (baCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)) :=
  (exists_congruence_fiberEqRel_iff A).trans (subsingleton_skeleton_iff_mem_baCloseds A)

/-- Every surjective `iUbandLang`-homomorphism from an `MKAlgebra A` onto `S ∈ slCloseds` has a
`Subsingleton` target `S`. -/
theorem subsingleton_of_surjective_mem_slCloseds {A S : Type u} [IUband A] [MKAlgebra A]
    [strS : iUbandLang.Structure S] (hS : Bundled.of (c := iUbandLang.Structure) S ∈
      (slCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)))
    (φ : A →[iUbandLang] S) (hφ : Function.Surjective φ) : Subsingleton S := by
  have hSu : Bundled.of (c := iUbandLang.Structure) S ∈ iUbandVariety.{u} :=
    iUbandVarGen_le_iUbandCloseds C2 hS
  let instS : IUband S := IUband.ofStructure S hSu
  have hstr : @instStructureIMonoid S instS.toIMonoid = strS :=
    IUband.instStructure_ofStructure S hSu
  have hcomp : @CompatibleIMonoidStructure S instS.toIMonoid strS :=
    hstr ▸ @instCompatibleIMonoidStructure S instS.toIMonoid
  have hmk : @MKAlgebra S instS := @MKAlgebra.of_surjective A S _ _ instS _ _ strS hcomp φ hφ
  have h10 : (1 : S) = 0 := by
    have heq : (⟨0, oneTerm, zeroTerm⟩ : iUbandLang.FinEquation) ∈ iUbandLang.finEqTheory C2 :=
      satisfiesEquation_iff.mpr fun _ ↦ C2.zero_eq_one.symm
    have hsat := satisfiesEquation_iff.mp
      ((bundled_mem_iUbandVarGen_iff C2 S).mp hS _ heq) Fin.elim0
    simpa [oneTerm_def, zeroTerm_def, ← hstr] using hsat
  exact (@MKAlgebra.subsingleton_iff_one_eq_zero S instS hmk).mpr h10

/-- `Skeleton A` is realized as the image of a semilattice quotient of `A` iff `Skeleton A` is
trivial iff `A ∈ baCloseds`. -/
theorem exists_semilattice_quotient_skeleton_iff (A : Type u) [IUband A] [MKAlgebra A] :
    (∃ (S : Type u) (_ : iUbandLang.Structure S) (φ : A →[iUbandLang] S),
        Bundled.of (c := iUbandLang.Structure) S ∈
          (slCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)) ∧
          Function.Surjective φ ∧ Nonempty (S ≃ Skeleton A)) ↔
      Subsingleton (Skeleton A) := by
  refine ⟨fun ⟨S, _, φ, hS, hφ, ⟨e⟩⟩ ↦ ?_, fun _ ↦ ⟨PUnit.{u + 1}, inferInstance,
    ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl, fun r ↦ Empty.elim r⟩,
    slCloseds.2 ▸ punit_mem_classHSP _,
    fun _ ↦ ⟨0, rfl⟩, ⟨⟨fun _ ↦ ⊥, fun _ ↦ PUnit.unit, fun _ ↦ rfl,
      fun s ↦ Subsingleton.elim _ s⟩⟩⟩⟩
  let _ : Subsingleton S := subsingleton_of_surjective_mem_slCloseds hS φ hφ
  exact e.symm.injective.subsingleton

end ReplicaCharacterization

/-! ### Section 3: The `TwoFiber` Construction (`I[2]`, Proposition 6.3 & Corollary 6.4) -/

/-- Carrier `I[2] = I × Bool` of the 2-element-fiber McCarthy algebra over a `⊥`-semilattice `I`,
representing `0_i := ⟨i, false⟩` and `1_i := ⟨i, true⟩`. -/
@[ext] structure TwoFiber (I : Type*) : Type _ where
  /-- Index in the semilattice `I`. -/
  idx : I
  /-- Boolean fiber coordinate (`false` for `0_i`, `true` for `1_i`). -/
  bit : Bool
  deriving DecidableEq

namespace TwoFiber

instance instNonempty {I : Type*} [Nonempty I] : Nonempty (TwoFiber I) :=
  ⟨⟨Classical.arbitrary I, false⟩⟩
instance instNontrivial {I : Type*} [Nonempty I] : Nontrivial (TwoFiber I) :=
  ⟨⟨Classical.arbitrary I, false⟩, ⟨Classical.arbitrary I, true⟩,
    fun h ↦ Bool.false_ne_true (congrArg TwoFiber.bit h)⟩
instance instFintype {I : Type*} [Fintype I] : Fintype (TwoFiber I) :=
  Fintype.ofEquiv (I × Bool)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.idx, x.bit), fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instCompl {I : Type*} : Compl (TwoFiber I) := ⟨fun x ↦ ⟨x.idx, !x.bit⟩⟩

@[simp] theorem compl_mk {I : Type*} (i : I) (b : Bool) : (⟨i, b⟩ : TwoFiber I)ᶜ = ⟨i, !b⟩ :=
  by rfl
@[simp] theorem compl_idx {I : Type*} (x : TwoFiber I) : xᶜ.idx = x.idx := by rfl
@[simp] theorem compl_bit {I : Type*} (x : TwoFiber I) : xᶜ.bit = !x.bit := by rfl

/-- Semilattice action `x_i · j := i` (if `x = false`) or `i ⊔ j` (if `x = true`). -/
@[expose] def act {I : Type*} [SemilatticeSup I] (x : TwoFiber I) (j : I) : I :=
  if x.bit then x.idx ⊔ j else x.idx

theorem act_def {I : Type*} [SemilatticeSup I] (x : TwoFiber I) (j : I) :
    x.act j = if x.bit then x.idx ⊔ j else x.idx := rfl
@[simp] theorem act_mk_false {I : Type*} [SemilatticeSup I] (i j : I) :
    (⟨i, false⟩ : TwoFiber I).act j = i := rfl
@[simp] theorem act_mk_true {I : Type*} [SemilatticeSup I] (i j : I) :
    (⟨i, true⟩ : TwoFiber I).act j = i ⊔ j := rfl

section Operations
variable {I : Type*} [SemilatticeSup I] [OrderBot I]

instance instMonoid : Monoid (TwoFiber I) where
  one := ⟨⊥, true⟩
  mul x y := ⟨x.act y.idx, x.bit && y.bit⟩
  mul_assoc x y z := TwoFiber.ext
    (by rcases x with ⟨i, _ | _⟩ <;> rcases y with ⟨j, _ | _⟩ <;>
      simp [HMul.hMul, Mul.mul, sup_assoc])
    (Bool.and_assoc x.bit y.bit z.bit)
  one_mul x := TwoFiber.ext (bot_sup_eq x.idx) (Bool.true_and x.bit)
  mul_one x := TwoFiber.ext
    (by rcases x with ⟨i, _ | _⟩ <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one])
    (Bool.and_true x.bit)

instance instIUband : IUband (TwoFiber I) :=
  IUband.ofMulCompl (TwoFiber I) (fun x ↦ TwoFiber.ext rfl (Bool.not_not x.bit))
    (fun ⟨i, b⟩ ↦ TwoFiber.ext (by cases b <;> simp [HMul.hMul, Mul.mul]) (Bool.and_self b))

@[simp] theorem one_eq : (1 : TwoFiber I) = ⟨⊥, true⟩ := by rfl
@[simp] theorem zero_eq : (0 : TwoFiber I) = ⟨⊥, false⟩ := by rfl
@[simp] theorem mul_mk (i j : I) (a b : Bool) :
    (⟨i, a⟩ : TwoFiber I) * ⟨j, b⟩ = ⟨if a then i ⊔ j else i, a && b⟩ := by cases a <;> rfl
@[simp] theorem mul_idx (x y : TwoFiber I) : (x * y).idx = x.act y.idx := by rfl
@[simp] theorem mul_bit (x y : TwoFiber I) : (x * y).bit = (x.bit && y.bit) := by rfl
@[simp] theorem add_mk (i j : I) (a b : Bool) :
    (⟨i, a⟩ : TwoFiber I) + ⟨j, b⟩ = ⟨if a then i else i ⊔ j, a || b⟩ := by
  change ((⟨i, a⟩ : TwoFiber I)ᶜ * ⟨j, b⟩ᶜ)ᶜ = _; cases a <;> cases b <;> simp
@[simp] theorem add_idx (x y : TwoFiber I) :
    (x + y).idx = if x.bit then x.idx else x.idx ⊔ y.idx := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩; simp
@[simp] theorem add_bit (x y : TwoFiber I) : (x + y).bit = (x.bit || y.bit) := by
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩; simp
@[simp] theorem zeroAt_eq (x : TwoFiber I) : zeroAt x = ⟨x.idx, false⟩ := by
  rw [zeroAt_def]; rcases x with ⟨i, _ | _⟩ <;> simp
@[simp] theorem oneAt_eq (x : TwoFiber I) : oneAt x = ⟨x.idx, true⟩ := by
  rw [oneAt_def]; rcases x with ⟨i, _ | _⟩ <;> simp

/-- Action associativity law: `x.act (y.act k) = (x * y).act k`. -/
@[simp] theorem act_mul (x y : TwoFiber I) (k : I) : x.act (y.act k) = (x * y).act k := by
  rcases x with ⟨i, _ | _⟩ <;> rcases y with ⟨j, _ | _⟩ <;> simp [sup_assoc]

private lemma isLeftDivisible : IsLeftDivisible (TwoFiber I) :=
  ⟨fun ⟨i, a⟩ ⟨j, b⟩ ↦ by cases a <;> cases b <;> simp⟩
private lemma isRightOrthodistributive : IsRightOrthodistributive (TwoFiber I) :=
  ⟨fun ⟨i, a⟩ ⟨j, b⟩ ↦ by cases a <;> cases b <;> simp⟩
private lemma isLeftBounded : IsLeftBoundedIUband (TwoFiber I) :=
  ⟨fun _ ↦ by simp [TwoFiber.ext_iff]⟩
private lemma hasLocalUnitComm : HasLocalUnitComm (TwoFiber I) :=
  ⟨fun ⟨i, _⟩ ⟨j, _⟩ ↦ by simp [sup_comm]⟩

/-- `TwoFiber I` is an `MKAlgebra` for every `⊥`-semilattice `I`. -/
instance instMKAlgebra : MKAlgebra (TwoFiber I) :=
  let _ := isLeftDivisible (I := I); let _ := isRightOrthodistributive (I := I)
  let _ := isLeftBounded (I := I); let _ := hasLocalUnitComm (I := I)
  let _ : HasLeftDecomposition (TwoFiber I) :=
    isRightOrthodistributive_iff_hasLeftDecomposition_of_isLeftDivisible.mp inferInstance
  let _ : IsLeftDistributiveIUband (TwoFiber I) :=
    isLeftDistributiveIUband_of_localUnitComm_of_divis
  MKAlgebra.ofBasis

private lemma skeleton_bit_false (s : Skeleton (TwoFiber I)) : s.val.bit = false := by
  have h := congrArg TwoFiber.bit s.eq_zeroAt; rw [zeroAt_eq] at h; exact h.symm

end Operations

/-- Order isomorphism `Skeleton (TwoFiber I) ≃o I` showing `I` is the skeleton of `I[2]`. -/
def skeletonOrderIso (I : Type*) [SemilatticeSup I] [OrderBot I] :
    Skeleton (TwoFiber I) ≃o I where
  toFun s := s.val.idx
  invFun i := ⟨⟨i, false⟩, zeroAt_eq ⟨i, false⟩⟩
  left_inv s := Skeleton.ext (TwoFiber.ext rfl (skeleton_bit_false s).symm)
  right_inv _ := rfl
  map_rel_iff' {s₁ s₂} := by
    change s₁.val.idx ≤ s₂.val.idx ↔ AddLE s₁.val s₂.val
    rw [addLE_iff, TwoFiber.ext_iff, add_idx, add_bit, skeleton_bit_false s₁,
      skeleton_bit_false s₂]
    simp [sup_eq_right]

section FiberIso
variable {I : Type*} [SemilatticeSup I] [OrderBot I]

@[simp] theorem skeletonOrderIso_apply (s : Skeleton (TwoFiber I)) :
    skeletonOrderIso I s = s.val.idx := by rfl
@[simp] theorem skeletonOrderIso_symm_apply (i : I) :
    ((skeletonOrderIso I).symm i : TwoFiber I) = ⟨i, false⟩ := by rfl

/-- Each fiber of `TwoFiber I` over `i : I` is `iUbandLang`-isomorphic to `Two`. -/
def fiberEquivTwo (i : I) : Fiber ((skeletonOrderIso I).symm i) ≃[iUbandLang] Two :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ if x.val.bit then .one else .zero
      invFun := fun | .zero => ⟨⟨i, false⟩, mem_fiberSet_iff.mpr (by simp)⟩
                    | .one => ⟨⟨i, true⟩, mem_fiberSet_iff.mpr (by simp)⟩
      left_inv := fun x ↦ Fiber.ext <| by
        have hidx : x.val.idx = i := by
          have h := congrArg TwoFiber.idx (mem_fiberSet_iff.mp x.mem_fiberSet)
          rw [zeroAt_eq] at h; exact h
        cases hb : x.val.bit <;> simp [TwoFiber.ext_iff, hb, hidx]
      right_inv := fun b ↦ by cases b <;> rfl }
    (fun x y ↦ by cases hx : x.val.bit <;> cases hy : y.val.bit <;>
      simp [Equiv.coe_fn_mk, hx, hy, Two.zero_eq, Two.one_eq])
    rfl (fun x ↦ by cases hx : x.val.bit <;> simp [Equiv.coe_fn_mk, hx, Two.zero_eq, Two.one_eq])

@[simp] theorem fiberEquivTwo_apply (i : I) (x : Fiber ((skeletonOrderIso I).symm i)) :
    fiberEquivTwo i x = if x.val.bit then .one else .zero := by rfl
theorem fiberEquivTwo_symm_zero (i : I) : (fiberEquivTwo i).symm 0 = 0 := Fiber.ext (by simp)
theorem fiberEquivTwo_symm_one (i : I) : (fiberEquivTwo i).symm 1 = 1 := Fiber.ext (by simp)

end FiberIso

end TwoFiber

/-- Every `⊥`-semilattice `I` occurs as the semilattice skeleton of some `MKAlgebra`. -/
theorem exists_mkAlgebra_skeleton_orderIso (I : Type u) [SemilatticeSup I] [OrderBot I] :
    ∃ (A : Type u) (_ : IUband A) (_ : MKAlgebra A), Nonempty (Skeleton A ≃o I) :=
  ⟨TwoFiber I, inferInstance, inferInstance, ⟨TwoFiber.skeletonOrderIso I⟩⟩

/-! ### Section 4: Top-Collapsed Extension `TwoFiberEps` (`I[2]_ε`) and Non-Vacuity Witnesses -/

/-- Carrier `I[2]_ε` obtained from `(WithTop I)[2]` by collapsing the top fiber `B_⊤` into a
single fixed point `ε`. -/
inductive TwoFiberEps (I : Type*) : Type _
  /-- Element of the Boolean fiber `B_i` over `i : I`. -/
  | base (idx : I) (bit : Bool)
  /-- Collapsed top fixed-point element `ε`. -/
  | eps
  deriving DecidableEq

namespace TwoFiberEps

instance instInhabited {I : Type*} : Inhabited (TwoFiberEps I) := ⟨.eps⟩
instance instNontrivial {I : Type*} [Nonempty I] : Nontrivial (TwoFiberEps I) :=
  ⟨.base (Classical.arbitrary I) false, .eps, by simp⟩
instance instFintype {I : Type*} [Fintype I] : Fintype (TwoFiberEps I) :=
  Fintype.ofEquiv ((I × Bool) ⊕ Unit)
    ⟨fun | .inl (i, b) => .base i b | .inr () => .eps,
     fun | .base i b => .inl (i, b) | .eps => .inr (),
     by rintro (⟨i, b⟩ | ⟨⟩) <;> rfl, by rintro (⟨i, b⟩ | ⟨⟩) <;> rfl⟩
instance instCompl {I : Type*} : Compl (TwoFiberEps I) :=
  ⟨fun | .base i b => .base i (!b) | .eps => .eps⟩

@[simp] theorem compl_base {I : Type*} (i : I) (b : Bool) :
    (TwoFiberEps.base i b)ᶜ = .base i (!b) := by rfl
@[simp] theorem compl_eps {I : Type*} : (TwoFiberEps.eps : TwoFiberEps I)ᶜ = .eps := by rfl

private def toTwoFiberEps {I : Type*} (x : TwoFiber (WithTop I)) : TwoFiberEps I :=
  WithTop.recTopCoe .eps (fun i ↦ .base i x.bit) x.idx
@[simp] private lemma toTwoFiberEps_coe {I : Type*} (i : I) (b : Bool) :
    toTwoFiberEps (⟨(i : WithTop I), b⟩ : TwoFiber (WithTop I)) = .base i b := rfl
@[simp] private lemma toTwoFiberEps_top {I : Type*} (b : Bool) :
    toTwoFiberEps (⟨(⊤ : WithTop I), b⟩ : TwoFiber (WithTop I)) = .eps := rfl

section Operations
variable {I : Type*} [SemilatticeSup I] [OrderBot I]

instance instMonoid : Monoid (TwoFiberEps I) where
  one := .base ⊥ true
  mul
    | .base i false, _ => .base i false
    | .base i true, .base j b => .base (i ⊔ j) b
    | .base _ true, .eps => .eps
    | .eps, _ => .eps
  mul_assoc x y z := by
    rcases x with ⟨i, _ | _⟩ | ⟨⟩ <;> rcases y with ⟨j, _ | _⟩ | ⟨⟩ <;>
      rcases z with ⟨k, _ | _⟩ | ⟨⟩ <;> simp [HMul.hMul, Mul.mul, sup_assoc]
  one_mul x := by cases x with | base j b => simp [HMul.hMul, Mul.mul] | eps => rfl
  mul_one x := by cases x with | base i a => cases a <;> simp [HMul.hMul, Mul.mul] | eps => rfl

instance instIUband : IUband (TwoFiberEps I) :=
  IUband.ofMulCompl (TwoFiberEps I)
    (fun x ↦ by cases x with | base i b => simp | eps => simp)
    (fun x ↦ by cases x with | base i b => cases b <;> simp [HMul.hMul, Mul.mul] | eps => rfl)

@[simp] theorem one_eq : (1 : TwoFiberEps I) = .base ⊥ true := by rfl
@[simp] theorem zero_eq : (0 : TwoFiberEps I) = .base ⊥ false := by rfl
@[simp] theorem mul_base_false (i : I) (y : TwoFiberEps I) :
    TwoFiberEps.base i false * y = .base i false := by rfl
@[simp] theorem mul_base_true_base (i j : I) (b : Bool) :
    TwoFiberEps.base i true * TwoFiberEps.base j b = .base (i ⊔ j) b := by rfl
@[simp] theorem mul_base_true_eps (i : I) :
    TwoFiberEps.base i true * TwoFiberEps.eps = .eps := by rfl
@[simp] theorem mul_eps (y : TwoFiberEps I) : TwoFiberEps.eps * y = .eps := by rfl
@[simp] theorem add_base_false_base (i j : I) (b : Bool) :
    TwoFiberEps.base i false + TwoFiberEps.base j b = .base (i ⊔ j) b := by
  rw [IMonoid.add_eq_compl_mul_compl]; simp
@[simp] theorem add_base_false_eps (i : I) :
    TwoFiberEps.base i false + TwoFiberEps.eps = .eps := by rfl
@[simp] theorem add_base_true (i : I) (y : TwoFiberEps I) :
    TwoFiberEps.base i true + y = .base i true := by
  rw [IMonoid.add_eq_compl_mul_compl]; cases y <;> simp
@[simp] theorem add_eps (y : TwoFiberEps I) : TwoFiberEps.eps + y = .eps := by rfl
@[simp] theorem zeroAt_base (i : I) (b : Bool) :
    zeroAt (TwoFiberEps.base i b) = .base i false := by rw [zeroAt_def]; cases b <;> simp
@[simp] theorem zeroAt_eps : zeroAt (TwoFiberEps.eps : TwoFiberEps I) = .eps := by rfl
@[simp] theorem oneAt_base (i : I) (b : Bool) :
    oneAt (TwoFiberEps.base i b) = .base i true := by rw [oneAt_def]; cases b <;> simp
@[simp] theorem oneAt_eps : oneAt (TwoFiberEps.eps : TwoFiberEps I) = .eps := by rfl

end Operations

/-- The congruence `≡_⊤ = Δ ∪ (B_⊤ × B_⊤)` collapsing the top fiber of `TwoFiber (WithTop I)`. -/
def topCong (I : Type*) [SemilatticeSup I] [OrderBot I] :
    iUbandLang.Congruence (TwoFiber (WithTop I)) where
  toSetoid :=
    { r := fun x y ↦ x = y ∨ (x.idx = ⊤ ∧ y.idx = ⊤)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩
          trans := fun h₁ h₂ ↦ by
            rcases h₁ with rfl | ⟨hx, _⟩; · exact h₂
            · rcases h₂ with rfl | ⟨_, hz⟩ <;> exact Or.inr ⟨hx, by assumption⟩ } }
  fun_equiv' := fun {_} f {x y} h ↦ by
    have hc : ∀ {a b : TwoFiber (WithTop I)},
        (a = b ∨ a.idx = ⊤ ∧ b.idx = ⊤) → (aᶜ = bᶜ ∨ aᶜ.idx = ⊤ ∧ bᶜ.idx = ⊤) := by
      rintro a b (rfl | ⟨ha, hb⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨ha, hb⟩]
    have hm : ∀ {a₁ a₂ b₁ b₂ : TwoFiber (WithTop I)},
        (a₁ = a₂ ∨ a₁.idx = ⊤ ∧ a₂.idx = ⊤) → (b₁ = b₂ ∨ b₁.idx = ⊤ ∧ b₂.idx = ⊤) →
          (a₁ * b₁ = a₂ * b₂ ∨ (a₁ * b₁).idx = ⊤ ∧ (a₂ * b₂).idx = ⊤) := by
      rintro a₁ a₂ b₁ b₂ (rfl | ⟨ha₁, ha₂⟩) (rfl | ⟨hb₁, hb₂⟩)
      · exact Or.inl rfl
      · rcases a₁ with ⟨i₁, _ | _⟩
        · exact Or.inl (TwoFiber.ext (by simp) (by simp))
        · exact Or.inr ⟨by simp [hb₁], by simp [hb₂]⟩
      · exact Or.inr ⟨by cases a₁.bit <;> simp [TwoFiber.act_def, ha₁],
          by cases a₂.bit <;> simp [TwoFiber.act_def, ha₂]⟩
      · exact Or.inr ⟨by cases a₁.bit <;> simp [TwoFiber.act_def, ha₁],
          by cases a₂.bit <;> simp [TwoFiber.act_def, ha₂]⟩
    cases f
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hc (h 0)
    · simp only [CompatibleIMonoidStructure.funMap_add, IMonoid.add_eq_compl_mul_compl]
      exact hc (hm (hc (h 0)) (hc (h 1)))
    · exact hm (h 0) (h 1)

theorem topCong_def (I : Type*) [SemilatticeSup I] [OrderBot I]
    (x y : TwoFiber (WithTop I)) :
    topCong I x y = (x = y ∨ (x.idx = ⊤ ∧ y.idx = ⊤)) := by rfl

@[simp, grind =] theorem topCong_rel (I : Type*) [SemilatticeSup I] [OrderBot I]
    {x y : TwoFiber (WithTop I)} :
    topCong I x y ↔ x = y ∨ (x.idx = ⊤ ∧ y.idx = ⊤) := Iff.rfl

/-- Surjective homomorphism `TwoFiber (WithTop I) →[iUbandLang] TwoFiberEps I` collapsing `B_⊤`
onto `ε`. -/
def quotHom (I : Type*) [SemilatticeSup I] [OrderBot I] :
    TwoFiber (WithTop I) →[iUbandLang] TwoFiberEps I :=
  IMonoid.mkHom toTwoFiberEps
    (fun ⟨ix, bx⟩ ⟨iy, by_⟩ ↦ by
      cases ix <;> cases iy <;> cases bx <;> simp [toTwoFiberEps, ← WithTop.coe_sup])
    (by simp [TwoFiber.one_eq, ← WithTop.coe_bot])
    (fun ⟨ix, bx⟩ ↦ by cases ix <;> simp)

@[simp] theorem quotHom_apply_coe {I : Type*} [SemilatticeSup I] [OrderBot I] (i : I) (b : Bool) :
    quotHom I ⟨(i : WithTop I), b⟩ = .base i b := by rfl
@[simp] theorem quotHom_apply_top {I : Type*} [SemilatticeSup I] [OrderBot I] (b : Bool) :
    quotHom I ⟨(⊤ : WithTop I), b⟩ = .eps := by rfl

theorem quotHom_surjective (I : Type*) [SemilatticeSup I] [OrderBot I] :
    Function.Surjective (quotHom I) := fun y ↦ by
  cases y with
  | base i b => exact ⟨⟨(i : WithTop I), b⟩, quotHom_apply_coe i b⟩
  | eps => exact ⟨⟨⊤, false⟩, quotHom_apply_top false⟩

theorem ker_quotHom (I : Type*) [SemilatticeSup I] [OrderBot I] :
    Congruence.ker (quotHom I) = topCong I := by
  ext ⟨ix, bx⟩ ⟨iy, by_⟩
  rw [Congruence.ker_rel, topCong_rel]
  cases ix <;> cases iy <;>
    simp [WithTop.top_ne_coe, WithTop.coe_ne_top, WithTop.coe_inj, TwoFiber.ext_iff]

/-- `TwoFiberEps I` (`I[2]_ε`) is an `MKAlgebra` for every `⊥`-semilattice `I`. -/
instance instMKAlgebra {I : Type*} [SemilatticeSup I] [OrderBot I] : MKAlgebra (TwoFiberEps I) :=
  MKAlgebra.of_surjective (quotHom I) (quotHom_surjective I)

/-- Canonical `iUbandLang`-isomorphism `TwoFiberEps I ≃[iUbandLang] (topCong I).Quotient`. -/
noncomputable def equivQuotient (I : Type*) [SemilatticeSup I] [OrderBot I] :
    TwoFiberEps I ≃[iUbandLang] (topCong I).Quotient :=
  (Language.Equiv.ofBijective ((topCong I).lift (quotHom I) (ker_quotHom I).ge)
    ⟨(Congruence.injective_lift_iff _).mpr (ker_quotHom I).symm,
     (Congruence.surjective_lift_iff _).mpr (quotHom_surjective I)⟩).symm

@[simp] theorem equivQuotient_symm_toQuotient {I : Type*} [SemilatticeSup I] [OrderBot I]
    (x : TwoFiber (WithTop I)) :
    (equivQuotient I).symm ((topCong I).toQuotient x) = quotHom I x := by rfl
@[simp] theorem equivQuotient_quotHom {I : Type*} [SemilatticeSup I] [OrderBot I]
    (x : TwoFiber (WithTop I)) :
    equivQuotient I (quotHom I x) = (topCong I).toQuotient x :=
  (equivQuotient I).symm.injective (by simp)

/-- Order isomorphism `Skeleton (TwoFiberEps I) ≃o WithTop I`. -/
def skeletonOrderIso (I : Type*) [SemilatticeSup I] [OrderBot I] :
    Skeleton (TwoFiberEps I) ≃o WithTop I where
  toFun s := match s.val with | .base i _ => (i : WithTop I) | .eps => ⊤
  invFun := WithTop.recTopCoe ⟨.eps, zeroAt_eps (I := I)⟩
    (fun i ↦ ⟨.base i false, zeroAt_base i false⟩)
  left_inv s := Skeleton.ext <| by
    have h := s.eq_zeroAt
    rcases hs : s.val with ⟨i, b⟩ | ⟨⟩
    · have hb : b = false := by
        rw [hs, zeroAt_base] at h; exact (TwoFiberEps.base.inj h).2.symm
      subst hb; simp [hs]
    · simp [hs]
  right_inv x := by induction x <;> rfl
  map_rel_iff' {s₁ s₂} := by
    have hz₁ := s₁.eq_zeroAt; have hz₂ := s₂.eq_zeroAt
    rw [Skeleton.coe_le_coe, addLE_iff]
    rcases hs₁ : s₁.val with ⟨i, b₁⟩ | ⟨⟩
    · have hb₁ : b₁ = false := by
        rw [hs₁, zeroAt_base] at hz₁; exact (TwoFiberEps.base.inj hz₁).2.symm
      subst hb₁
      rcases hs₂ : s₂.val with ⟨j, b₂⟩ | ⟨⟩
      · have hb₂ : b₂ = false := by
          rw [hs₂, zeroAt_base] at hz₂; exact (TwoFiberEps.base.inj hz₂).2.symm
        subst hb₂; simp [Equiv.coe_fn_mk, hs₁, hs₂, WithTop.coe_le_coe, sup_eq_right]
      · simp [Equiv.coe_fn_mk, hs₁, hs₂]
    · rcases hs₂ : s₂.val with ⟨j, b₂⟩ | ⟨⟩ <;> simp [Equiv.coe_fn_mk, hs₁, hs₂]

@[simp] theorem skeletonOrderIso_symm_coe {I : Type*} [SemilatticeSup I] [OrderBot I] (i : I) :
    ((skeletonOrderIso I).symm (i : WithTop I) : TwoFiberEps I) = .base i false := by rfl
@[simp] theorem skeletonOrderIso_symm_top {I : Type*} [SemilatticeSup I] [OrderBot I] :
    ((skeletonOrderIso I).symm ⊤ : TwoFiberEps I) = .eps := by rfl

end TwoFiberEps

section Prop65

/-- The top fiber `B_⊤` of `TwoFiberEps I` is a singleton (`{ε}`). -/
theorem subsingleton_fiber_top_twoFiberEps (I : Type*) [SemilatticeSup I] [OrderBot I] :
    Subsingleton (Fiber ((TwoFiberEps.skeletonOrderIso I).symm ⊤)) := by
  refine ⟨fun x y ↦ Fiber.ext ?_⟩
  have he (z : Fiber ((TwoFiberEps.skeletonOrderIso I).symm ⊤)) : (z : TwoFiberEps I) = .eps := by
    have hz : zeroAt (z : TwoFiberEps I) = .eps := by
      simpa using mem_fiberSet_iff.mp z.mem_fiberSet
    rcases h : (z : TwoFiberEps I) with ⟨_, _⟩ | ⟨⟩ <;> [simp [h] at hz; rfl]
  exact (he x).trans (he y).symm

private lemma fiber_coe_base {I : Type*} [SemilatticeSup I] [OrderBot I] {i : I}
    (x : Fiber ((TwoFiberEps.skeletonOrderIso I).symm (i : WithTop I))) :
    ∃ b : Bool, (x : TwoFiberEps I) = .base i b := by
  have hx := mem_fiberSet_iff.mp x.mem_fiberSet
  rcases h : (x : TwoFiberEps I) with ⟨j, b⟩ | ⟨⟩
  · have hij : j = i := by simpa [h] using hx
    subst hij; exact ⟨b, rfl⟩
  · simp [h] at hx

/-- Each non-top fiber `B_i` (`i : I`) of `TwoFiberEps I` is `iUbandLang`-isomorphic to `Two`. -/
def fiberEquivTwo_coe_twoFiberEps {I : Type*} [SemilatticeSup I] [OrderBot I] (i : I) :
    Fiber ((TwoFiberEps.skeletonOrderIso I).symm (i : WithTop I)) ≃[iUbandLang] Two :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ match x.val with | .base _ true => .one | _ => .zero
      invFun := fun | .zero => ⟨.base i false, mem_fiberSet_iff.mpr (by simp)⟩
                    | .one => ⟨.base i true, mem_fiberSet_iff.mpr (by simp)⟩
      left_inv := fun x ↦ Fiber.ext <| by
        obtain ⟨b, hb⟩ := fiber_coe_base x; cases b <;> simp [hb]
      right_inv := fun b ↦ by cases b <;> rfl }
    (fun x y ↦ by
      obtain ⟨bx, hbx⟩ := fiber_coe_base x; obtain ⟨by_, hby⟩ := fiber_coe_base y
      cases bx <;> cases by_ <;> simp [Equiv.coe_fn_mk, hbx, hby, Two.zero_eq, Two.one_eq])
    (by simp [Equiv.coe_fn_mk, Two.one_eq])
    (fun x ↦ by
      obtain ⟨bx, hbx⟩ := fiber_coe_base x
      cases bx <;> simp [Equiv.coe_fn_mk, hbx, Two.zero_eq, Two.one_eq])

theorem fiberEquivTwo_coe_twoFiberEps_symm_zero {I : Type*} [SemilatticeSup I] [OrderBot I]
    (i : I) : (fiberEquivTwo_coe_twoFiberEps i).symm 0 = 0 := Fiber.ext (by simp)
theorem fiberEquivTwo_coe_twoFiberEps_symm_one {I : Type*} [SemilatticeSup I] [OrderBot I]
    (i : I) : (fiberEquivTwo_coe_twoFiberEps i).symm 1 = 1 := Fiber.ext (by simp)

end Prop65

/-- Multi-fiber witness: `TwoFiber Bool` has a nontrivial 2-element skeleton. -/
theorem twoFiber_bool_nontrivial_skeleton : Nontrivial (Skeleton (TwoFiber Bool)) :=
  ⟨(TwoFiber.skeletonOrderIso Bool).symm false, (TwoFiber.skeletonOrderIso Bool).symm true,
    fun h ↦ Bool.false_ne_true ((TwoFiber.skeletonOrderIso Bool).symm.injective h)⟩

/-- Multi-fiber witness: `TwoFiber Bool` is a non-Boolean `MKAlgebra` (`∉ baCloseds`). -/
theorem twoFiber_bool_not_mem_baCloseds :
    ¬ (Bundled.of (c := iUbandLang.Structure) (TwoFiber Bool) ∈
      (baCloseds.{0} : Set (Bundled.{0} iUbandLang.Structure))) := fun h ↦
  not_subsingleton_iff_nontrivial.mpr twoFiber_bool_nontrivial_skeleton
    ((subsingleton_skeleton_iff_mem_baCloseds (TwoFiber Bool)).mpr h)

/-- Multi-fiber witness: `TwoFiberEps Bool` has a nontrivial 3-element skeleton. -/
theorem twoFiberEps_bool_nontrivial_skeleton : Nontrivial (Skeleton (TwoFiberEps Bool)) :=
  ⟨(TwoFiberEps.skeletonOrderIso Bool).symm (false : Bool),
    (TwoFiberEps.skeletonOrderIso Bool).symm ⊤,
    fun h ↦ WithTop.coe_ne_top ((TwoFiberEps.skeletonOrderIso Bool).symm.injective h)⟩

/-- Sanity check on `PUnit`: `TwoFiberEps PUnit` is `iUbandLang`-isomorphic to `M3`. -/
def twoFiberEpsPUnitEquivM3 : TwoFiberEps PUnit ≃[iUbandLang] M3 :=
  IMonoid.mkEquiv
    { toFun := fun | .base () false => .zero | .base () true => .one | .eps => .eps
      invFun := fun | .zero => .base () false | .one => .base () true | .eps => .eps
      left_inv := by rintro (⟨⟨⟩, _ | _⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
    (by rintro (⟨⟨⟩, _ | _⟩ | ⟨⟩) (⟨⟨⟩, _ | _⟩ | ⟨⟩) <;> simp [M3.zero_eq, M3.one_eq])
    (by simp [M3.one_eq])
    (by rintro (⟨⟨⟩, _ | _⟩ | ⟨⟩) <;> simp [M3.zero_eq, M3.one_eq])

end Papers.arxiv_2503_10816
