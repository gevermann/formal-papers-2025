module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Engel
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
public import PaperLib.RingTheory.LaurentSeries.Virasoro

/-!
# General Whittaker Pairs, Whittaker Modules, and Universal Whittaker Modules

This module formalizes the general representation-theoretic preliminaries on Whittaker pairs,
Whittaker functions, Whittaker vectors, and universal Whittaker modules over complex Lie algebras
under standard Lean axioms, from:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Definitions & Results

* `Papers.arxiv_2509_24574.IsLocallyNilpotentAction`,
  `Papers.arxiv_2509_24574.IsWhittakerPair`: joint local nilpotency of Lie-algebra actions and
  ordered Lie algebra pairs `(L, a)` such that `a` acts jointly locally nilpotently on `L ⧸ a` and
  the lower central series of `a` has trivial intersection.
* `Papers.arxiv_2509_24574.WhittakerFunction`, `Papers.arxiv_2509_24574.whittakerSpace`,
  `Papers.arxiv_2509_24574.IsWhittakerVector`, `Papers.arxiv_2509_24574.IsWhittakerModule`:
  Lie algebra homomorphisms `φ : a →ₗ⁅ℂ⁆ ℂ`, spaces `V_φ` of Whittaker vectors of type `φ`, and
  cyclically generated Whittaker modules.
* `Papers.arxiv_2509_24574.whittakerShift_locallyNilpotent`,
  `Papers.arxiv_2509_24574.whittakerEnvelopingSubalgebra_locallyNilpotent`,
  `Papers.arxiv_2509_24574.whittaker_sub_locallyNilpotent`,
  `Papers.arxiv_2509_24574.exists_nonzero_mem_whittakerSpace_of_ne_bot`,
  `Papers.arxiv_2509_24574.isIrreducible_of_whittakerSpace_le_span`,
  `Papers.arxiv_2509_24574.isIrreducible_of_finrank_whittakerSpace_eq_one`: joint local
  nilpotency of `a^(φ)` and `x - φ(x)` on any Whittaker module, existence of nonzero Whittaker
  vectors in nonzero submodules, and irreducibility when `dim V_φ = 1`.
* `Papers.arxiv_2509_24574.whittakerVector_type_eq`: uniqueness of the Whittaker function type
  of any nonzero Whittaker vector in a Whittaker module of type `φ`.
* `Papers.arxiv_2509_24574.UniversalWhittakerModule`,
  `Papers.arxiv_2509_24574.liftWhittaker`, `Papers.arxiv_2509_24574.pbwComplementEquiv`:
  the universal Whittaker module `U(L) ⧸ I_φ`, its universal mapping property, and its PBW
  complement isomorphism `U(b) ≃ₗ[ℂ] UniversalWhittakerModule a φ`.
-/

public section

namespace Papers.arxiv_2509_24574

open LieAlgebra LieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Definitions

/-- A Lie algebra `a` acts *(jointly) locally nilpotently* on an `a`-module `M` if for every
`m : M` there exists `n : ℕ` such that `a^n • m = 0`, i.e., every `n`-fold iterated bracket
`⁅x₁, ⁅x₂, ... ⁅xₙ, m⁆...⁆⁆` vanishes. -/
@[expose] def IsLocallyNilpotentAction (a M : Type*) [LieRing a] [AddCommGroup M]
    [LieRingModule a M] : Prop :=
  ∀ m : M, ∃ n : ℕ, ∀ xs : List a, xs.length = n → xs.foldr (fun x u ↦ ⁅x, u⁆) m = 0

private lemma foldr_bracket_zero {a M : Type*} [LieRing a] [AddCommGroup M]
    [LieRingModule a M] (xs : List a) :
    xs.foldr (fun x u ↦ ⁅x, u⁆) (0 : M) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- If every `n`-element iterated bracket from `a` annihilates `m : M`, then every iterated
bracket of length at least `n` also annihilates `m`. -/
theorem isLocallyNilpotentAction_foldr_of_le {a M : Type*} [LieRing a] [AddCommGroup M]
    [LieRingModule a M] {n : ℕ} {m : M}
    (hn : ∀ xs : List a, xs.length = n → xs.foldr (fun x u ↦ ⁅x, u⁆) m = 0)
    {xs : List a} (hxs : n ≤ xs.length) :
    xs.foldr (fun x u ↦ ⁅x, u⁆) m = 0 := by
  rw [← List.take_append_drop (xs.length - n) xs, List.foldr_append,
    hn (xs.drop (xs.length - n)) (by simp; omega)]
  exact foldr_bracket_zero _

/-- Joint local nilpotency of `a` on `M` is equivalent to every cyclic `a`-submodule
`LieSubmodule.lieSpan ℂ a {m}` being nilpotent as a Lie module over `a`. -/
theorem isLocallyNilpotentAction_iff_isNilpotent_lieSpan (a M : Type*)
    [LieRing a] [LieAlgebra ℂ a] [AddCommGroup M] [Module ℂ M]
    [LieRingModule a M] [LieModule ℂ a M] :
    IsLocallyNilpotentAction a M ↔
      ∀ m : M, LieModule.IsNilpotent a (LieSubmodule.lieSpan ℂ a {m}) := by
  constructor
  · intro h m
    obtain ⟨n, hn⟩ := h m
    rw [LieSubmodule.isNilpotent_iff_exists_lcs_eq_bot]
    refine ⟨n, ?_⟩
    let genSpan : ℕ → Submodule ℂ M := fun k ↦
      Submodule.span ℂ
        {u : M | ∃ ys : List a, k ≤ ys.length ∧ ys.foldr (fun x t ↦ ⁅x, t⁆) m = u}
    have hspan_le : (LieSubmodule.lieSpan ℂ a {m} : Submodule ℂ M) ≤ genSpan 0 := by
      let S : LieSubmodule ℂ a M :=
        { toSubmodule := genSpan 0
          lie_mem := by
            intro x u hu
            change u ∈ genSpan 0 at hu
            change ⁅x, u⁆ ∈ genSpan 0
            refine Submodule.span_induction ?_ (by simp)
              (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)
              (fun c u _ h₁ ↦ by rw [lie_smul]; exact Submodule.smul_mem _ c h₁) hu
            rintro _ ⟨ys, -, rfl⟩
            exact Submodule.subset_span ⟨x :: ys, Nat.zero_le _, rfl⟩ }
      exact (LieSubmodule.lieSpan_le (N := S)).mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨[], le_rfl, rfl⟩))
    have hlcs_le : ∀ k : ℕ, ((LieSubmodule.lieSpan ℂ a {m}).lcs k : Submodule ℂ M) ≤
        genSpan k := by
      intro k
      induction k with
      | zero => exact hspan_le
      | succ k ih =>
        rw [LieSubmodule.lcs_succ, LieSubmodule.lieIdeal_oper_eq_linear_span]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, u, _, rfl⟩
        have hu' : (u : M) ∈ genSpan k := ih u.property
        change ⁅(x : a), (u : M)⁆ ∈ genSpan (k + 1)
        refine Submodule.span_induction ?_ (by simp)
          (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun c u _ h₁ ↦ by rw [lie_smul]; exact Submodule.smul_mem _ c h₁) hu'
        rintro _ ⟨ys, hys, rfl⟩
        exact Submodule.subset_span ⟨(x : a) :: ys, Nat.succ_le_succ hys, rfl⟩
    rw [LieSubmodule.eq_bot_iff]
    intro u hu
    have hu' : u ∈ genSpan n := hlcs_le n hu
    refine Submodule.span_induction ?_ rfl
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
      (fun c u _ h₁ ↦ by rw [h₁, smul_zero]) hu'
    rintro _ ⟨ys, hys, rfl⟩
    exact isLocallyNilpotentAction_foldr_of_le hn hys
  · intro h m
    have hnilp := h m
    rw [LieSubmodule.isNilpotent_iff_exists_lcs_eq_bot] at hnilp
    obtain ⟨n, hn⟩ := hnilp
    refine ⟨n, fun xs hxs ↦ ?_⟩
    have hmem : ∀ ys : List a,
        ys.foldr (fun x u ↦ ⁅x, u⁆) m ∈ (LieSubmodule.lieSpan ℂ a {m}).lcs ys.length := by
      intro ys
      induction ys with
      | nil => exact LieSubmodule.subset_lieSpan rfl
      | cons x ys ih =>
        rw [List.foldr_cons, List.length_cons, LieSubmodule.lcs_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ih
    have hm := hmem xs
    rw [hxs, hn, LieSubmodule.mem_bot] at hm
    exact hm

/-- Joint local nilpotency implies pointwise nilpotency of each `x : a`. -/
theorem IsLocallyNilpotentAction.pow_toEnd_eq_zero {a M : Type*} [LieRing a] [AddCommGroup M]
    [Module ℂ M] [LieRingModule a M] [LieAlgebra ℂ a] [LieModule ℂ a M]
    (h : IsLocallyNilpotentAction a M) (x : a) (m : M) :
    ∃ n : ℕ, ((LieModule.toEnd ℂ a M x) ^ n) m = 0 := by
  obtain ⟨n, hn⟩ := h m
  refine ⟨n, ?_⟩
  have hpow : ∀ k : ℕ, ((LieModule.toEnd ℂ a M x) ^ k) m =
      (List.replicate k x).foldr (fun y u ↦ ⁅y, u⁆) m := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', List.replicate_succ, List.foldr_cons, ← ih]
      rfl
  rw [hpow n]
  exact hn (List.replicate n x) (List.length_replicate ..)

/-- An ordered pair `(L, a)` consisting of a complex Lie algebra `L` and a Lie subalgebra `a` is a
*Whittaker pair* if `a` acts jointly locally nilpotently on `L ⧸ a` and the lower central series of
`a` intersects in `⊥`. -/
@[expose] def IsWhittakerPair (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) : Prop :=
  IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule) ∧
    (⨅ i : ℕ, LieModule.lowerCentralSeries ℂ a a i = ⊥)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A *Whittaker function* on a Lie subalgebra `a` of `L` is a complex Lie algebra homomorphism
`a →ₗ⁅ℂ⁆ ℂ`, realized via `TrivialLieModule ℂ a ℂ` equipped with the zero Lie bracket. -/
abbrev WhittakerFunction (a : LieSubalgebra ℂ L) :=
  a →ₗ⁅ℂ⁆ TrivialLieModule ℂ a ℂ

namespace WhittakerFunction

variable {a : LieSubalgebra ℂ L}

/-- Evaluation of a Whittaker function `φ` at an element `x : a` as a complex scalar. -/
@[expose] def apply (φ : WhittakerFunction a) (x : a) : ℂ :=
  φ x

/-- Construct a `WhittakerFunction` from a `ℂ`-linear functional `f : a →ₗ[ℂ] ℂ` that vanishes on
all Lie brackets `⁅x, y⁆` in `a`. -/
@[expose] def mkOfLinear (f : a →ₗ[ℂ] ℂ) (hf : ∀ x y : a, f ⁅x, y⁆ = 0) :
    WhittakerFunction a where
  toLinearMap := f
  map_lie' {x y} := hf x y

@[simp, grind =]
theorem mkOfLinear_apply (f : a →ₗ[ℂ] ℂ) (hf : ∀ x y : a, f ⁅x, y⁆ = 0) (x : a) :
    (mkOfLinear f hf).apply x = f x :=
  rfl

@[ext]
theorem ext {φ ψ : WhittakerFunction a} (h : ∀ x : a, φ.apply x = ψ.apply x) : φ = ψ :=
  LieHom.ext h

@[simp, grind =]
theorem apply_zero (φ : WhittakerFunction a) : φ.apply 0 = 0 :=
  map_zero φ

@[simp, grind =]
theorem apply_add (φ : WhittakerFunction a) (x y : a) :
    φ.apply (x + y) = φ.apply x + φ.apply y :=
  map_add φ x y

@[simp, grind =]
theorem apply_sub (φ : WhittakerFunction a) (x y : a) :
    φ.apply (x - y) = φ.apply x - φ.apply y :=
  map_sub φ x y

@[simp, grind =]
theorem apply_neg (φ : WhittakerFunction a) (x : a) :
    φ.apply (-x) = -φ.apply x :=
  map_neg φ x

@[simp, grind =]
theorem apply_smul (φ : WhittakerFunction a) (c : ℂ) (x : a) :
    φ.apply (c • x) = c * φ.apply x :=
  map_smul φ c x

@[simp, grind =]
theorem apply_lie (φ : WhittakerFunction a) (x y : a) :
    φ.apply ⁅x, y⁆ = 0 :=
  φ.map_lie x y

/-- The `ℂ`-algebra homomorphism `UniversalEnvelopingAlgebra ℂ a →ₐ[ℂ] ℂ` extending a Whittaker
function `φ : WhittakerFunction a`. -/
@[expose] noncomputable def toAlgebraHom (φ : WhittakerFunction a) :
    UniversalEnvelopingAlgebra ℂ a →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := (φ : a →ₗ[ℂ] TrivialLieModule ℂ a ℂ)
      map_lie' := fun {x y} ↦ by
        change φ.apply ⁅x, y⁆ = φ.apply x * φ.apply y - φ.apply y * φ.apply x
        rw [φ.apply_lie, mul_comm, sub_self] }

theorem toAlgebraHom_ι (φ : WhittakerFunction a) (x : a) :
    φ.toAlgebraHom (UniversalEnvelopingAlgebra.ι ℂ x) = φ.apply x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

end WhittakerFunction

variable (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- The subspace `V_φ = {v ∈ V | ∀ x ∈ a, ⁅x, v⁆ = φ(x) • v}` of Whittaker vectors of type `φ` in
an `L`-module `V`. -/
@[expose] def whittakerSpace : Submodule ℂ V where
  carrier := {v : V | ∀ x : a, ⁅(x : L), v⁆ = φ.apply x • v}
  zero_mem' x := by simp
  add_mem' {u v} hu hv x := by rw [lie_add, hu x, hv x, smul_add]
  smul_mem' c {v} hv x := by rw [lie_smul, hv x, smul_comm]

@[grind =]
theorem mem_whittakerSpace_iff {v : V} :
    v ∈ whittakerSpace a φ V ↔ ∀ x : a, ⁅(x : L), v⁆ = φ.apply x • v :=
  Iff.rfl

variable {V}

/-- A vector `v ∈ V` is a *Whittaker vector of type `φ`* if `⁅x, v⁆ = φ(x) • v` for all `x ∈ a`. -/
@[expose] def IsWhittakerVector (v : V) : Prop :=
  v ∈ whittakerSpace a φ V

@[simp]
theorem isWhittakerVector_iff_mem {v : V} :
    IsWhittakerVector a φ v ↔ v ∈ whittakerSpace a φ V :=
  Iff.rfl

variable (V)

/-- A Lie module `V` over `L` is a *Whittaker module of type `φ`* if `V` is generated as an
`L`-module by a nonzero Whittaker vector of type `φ`. -/
@[expose] def IsWhittakerModule : Prop :=
  ∃ w ∈ whittakerSpace a φ V, w ≠ 0 ∧ LieSubmodule.lieSpan ℂ L {w} = ⊤

end Definitions

section StructuralLemmas

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}

/-- The shifted linear endomorphism `x - φ(x) id` on `V` associated with `x : a`. -/
@[expose] def whittakerShiftOp (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (x : a) : Module.End ℂ V :=
  LieModule.toEnd ℂ L V (x : L) - φ.apply x • LinearMap.id

/-- The map `x ↦ (x - φ(x) id)` from `a` to `Module.End ℂ V` is a Lie algebra homomorphism. -/
@[expose] def whittakerShiftLieHom (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] :
    a →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap :=
    { toFun := whittakerShiftOp a φ V
      map_add' := fun x y ↦ by
        ext v
        simp [whittakerShiftOp, add_smul]
        abel
      map_smul' := fun c x ↦ by
        ext v
        simp [whittakerShiftOp, mul_smul, smul_sub] }
  map_lie' {x y} := by
    ext v
    simp only [whittakerShiftOp,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LieModule.toEnd_apply_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, LieSubalgebra.coe_bracket, lie_lie,
      WhittakerFunction.apply_lie, zero_smul, sub_zero]
    simp only [lie_sub, lie_smul, smul_sub, smul_smul, mul_comm]
    abel

/-- The Lie subalgebra `a^(φ) = {ι(x) - φ(x) | x ∈ a}` inside `UniversalEnvelopingAlgebra ℂ L`. -/
@[expose] def whittakerEnvelopingSubalgebra (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    LieSubalgebra ℂ (UniversalEnvelopingAlgebra ℂ L) where
  carrier := Set.range fun x : a ↦
    UniversalEnvelopingAlgebra.ι ℂ (x : L) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x)
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    change UniversalEnvelopingAlgebra.ι ℂ ((x : L) + (y : L)) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply (x + y)) = _
    rw [map_add, WhittakerFunction.apply_add, map_add]
    abel_nf
    abel
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    refine ⟨c • x, ?_⟩
    simp only [SetLike.val_smul, map_smul, WhittakerFunction.apply_smul,
      Algebra.algebraMap_eq_smul_one, mul_smul, smul_sub]
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨⁅x, y⁆, ?_⟩
    simp only [LieRing.of_associative_ring_bracket, Algebra.algebraMap_eq_smul_one,
      sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      smul_sub, WhittakerFunction.apply_lie, zero_smul, sub_zero, LieSubalgebra.coe_bracket]
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    simp only [smul_smul, mul_comm (φ.apply x) (φ.apply y)]
    abel_nf

theorem mem_whittakerEnvelopingSubalgebra_iff {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}
    {u : UniversalEnvelopingAlgebra ℂ L} :
    u ∈ whittakerEnvelopingSubalgebra a φ ↔
      ∃ x : a, UniversalEnvelopingAlgebra.ι ℂ (x : L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x) = u :=
  ⟨by rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩, by rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

private lemma foldr_linearMap_zero {α : Type*} (F : α → Module.End ℂ V) (xs : List α) :
    xs.foldr (fun x m ↦ F x m) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma foldr_linearMap_add {α : Type*} (F : α → Module.End ℂ V) (xs : List α)
    (u v : V) :
    xs.foldr (fun x m ↦ F x m) (u + v) =
      xs.foldr (fun x m ↦ F x m) u + xs.foldr (fun x m ↦ F x m) v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma foldr_linearMap_smul {α : Type*} (F : α → Module.End ℂ V) (xs : List α)
    (c : ℂ) (v : V) :
    xs.foldr (fun x m ↦ F x m) (c • v) = c • xs.foldr (fun x m ↦ F x m) v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma foldr_linearMap_sum {α : Type*} (F : α → Module.End ℂ V) (xs : List α)
    (vs : List V) :
    xs.foldr (fun x m ↦ F x m) vs.sum =
      (vs.map fun v ↦ xs.foldr (fun x m ↦ F x m) v).sum := by
  induction vs with
  | nil => simp [foldr_linearMap_zero]
  | cons v vs ih => simp [foldr_linearMap_add, ih]

private lemma foldr_linearMap_of_le {α : Type*} (F : α → Module.End ℂ V) {n : ℕ} {v : V}
    (hn : ∀ ys : List α, ys.length = n → ys.foldr (fun x m ↦ F x m) v = 0)
    {xs : List α} (hxs : n ≤ xs.length) :
    xs.foldr (fun x m ↦ F x m) v = 0 := by
  rw [← List.take_append_drop (xs.length - n) xs, List.foldr_append,
    hn (xs.drop (xs.length - n)) (by simp; omega)]
  exact foldr_linearMap_zero F _

omit [Module ℂ V] in
private lemma list_sum_eq_zero_of_forall {l : List V} (hl : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [hl x (List.mem_cons_self), ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))]

omit [Module ℂ V] in
private lemma list_sum_map_add {β : Type*} (l : List β) (g h : β → V) :
    (l.map fun x ↦ g x + h x).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private def splitPairs {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    (splitPairs xs).map (fun p ↦ (x :: p.1, p.2)) ++
      (splitPairs xs).map (fun p ↦ (p.1, x :: p.2))

private lemma mem_splitPairs_length {α : Type*} {xs : List α} {p : List α × List α}
    (hp : p ∈ splitPairs xs) :
    p.1.length + p.2.length = xs.length := by
  induction xs generalizing p with
  | nil =>
    simp only [splitPairs, List.mem_singleton] at hp
    subst hp
    rfl
  | cons x xs ih =>
    simp only [splitPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have h := ih hq
      simp only [List.length_cons]
      omega
    · have h := ih hq
      simp only [List.length_cons]
      omega

private lemma foldr_bracket_mk {a : LieSubalgebra ℂ L} (xs : List a) (z : L) :
    xs.foldr (fun (x : a) (q : L ⧸ a.toLieSubmodule) ↦ ⁅x, q⁆)
        (Submodule.Quotient.mk z : L ⧸ a.toLieSubmodule) =
      Submodule.Quotient.mk (xs.foldr (fun (x : a) (t : L) ↦ ⁅(x : L), t⁆) z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    rfl

private lemma foldr_whittakerShiftOp_bracket (xs : List a) (z : L) (u : V) :
    xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) ⁅z, u⁆ =
      ((splitPairs xs).map fun p ↦
        ⁅p.1.foldr (fun (x : a) (t : L) ↦ ⁅(x : L), t⁆) z,
          p.2.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u⁆).sum := by
  let f : List a × List a → V := fun p ↦
    ⁅p.1.foldr (fun (x : a) (t : L) ↦ ⁅(x : L), t⁆) z,
      p.2.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u⁆
  change xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) ⁅z, u⁆ = ((splitPairs xs).map f).sum
  induction xs with
  | nil => simp [splitPairs, f]
  | cons x xs ih =>
    rw [List.foldr_cons, ih, map_list_sum, List.map_map]
    have hstep : ∀ p : List a × List a,
        whittakerShiftOp a φ V x (f p) = f (x :: p.1, p.2) + f (p.1, x :: p.2) := by
      intro p
      dsimp only [f]
      simp only [whittakerShiftOp, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, lie_lie, lie_sub, lie_smul,
        List.foldr_cons]
      abel
    simp_rw [Function.comp_def, hstep]
    rw [list_sum_map_add]
    dsimp only [splitPairs]
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl

private def whittakerFiltration (w : V) : ℕ → Submodule ℂ V
  | 0 => Submodule.span ℂ {w}
  | k + 1 => whittakerFiltration w k ⊔
      Submodule.span ℂ {v' : V | ∃ z : L, ∃ v ∈ whittakerFiltration w k, ⁅z, v⁆ = v'}

omit [LieAlgebra ℂ L] [LieModule ℂ L V] in
private lemma whittakerFiltration_mono (w : V) : Monotone (whittakerFiltration (L := L) w) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

omit [LieAlgebra ℂ L] [LieModule ℂ L V] in
private lemma iSup_whittakerFiltration_eq_top {w : V} (hgen : LieSubmodule.lieSpan ℂ L {w} = ⊤) :
    ⨆ k : ℕ, whittakerFiltration (L := L) w k = ⊤ := by
  let M : LieSubmodule ℂ L V :=
    { toSubmodule := ⨆ k : ℕ, whittakerFiltration (L := L) w k
      lie_mem := by
        intro z v hv
        change v ∈ ⨆ k : ℕ, whittakerFiltration (L := L) w k at hv
        change ⁅z, v⁆ ∈ ⨆ k : ℕ, whittakerFiltration (L := L) w k
        rw [Submodule.mem_iSup_of_directed _ (whittakerFiltration_mono w).directed_le] at hv ⊢
        obtain ⟨k, hk⟩ := hv
        refine ⟨k + 1, Submodule.mem_sup_right (Submodule.subset_span ⟨z, v, hk, rfl⟩)⟩ }
  have hle : LieSubmodule.lieSpan ℂ L {w} ≤ M := by
    refine LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span rfl)
  rw [hgen, top_le_iff] at hle
  exact congrArg LieSubmodule.toSubmodule hle

/-- **Lemma 2.1(1)** (`\label{ALZ}`, joint shift action): if `a` acts jointly locally
nilpotently on `L ⧸ a` and `V` is a Whittaker module of type `φ`, then the shifted operators
`x - φ(x)` act jointly locally nilpotently on `V`. -/
theorem whittakerShift_locallyNilpotent
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (v : V) :
    ∃ n : ℕ, ∀ xs : List a, xs.length = n →
      xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) v = 0 := by
  obtain ⟨w, hw, -, hgen⟩ := hV
  have hv_sup : v ∈ ⨆ k : ℕ, whittakerFiltration (L := L) w k := by
    rw [iSup_whittakerFiltration_eq_top hgen]
    trivial
  rw [Submodule.mem_iSup_of_directed _ (whittakerFiltration_mono w).directed_le] at hv_sup
  obtain ⟨k, hk⟩ := hv_sup
  induction k generalizing v with
  | zero =>
    rw [whittakerFiltration, Submodule.mem_span_singleton] at hk
    obtain ⟨c, rfl⟩ := hk
    refine ⟨1, fun xs hxs ↦ ?_⟩
    rcases xs with _ | ⟨x, xs⟩
    · simp at hxs
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
      subst hnil
      simp [whittakerShiftOp, hw x, smul_comm c (φ.apply x) w]
  | succ k ih =>
    let Nsub : Submodule ℂ V :=
      { carrier := {u : V | ∃ n : ℕ, ∀ xs : List a, xs.length = n →
          xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u = 0}
        zero_mem' := ⟨0, fun xs _ ↦ foldr_linearMap_zero _ xs⟩
        add_mem' := by
          rintro u₁ u₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
          refine ⟨n₁ + n₂, fun xs hxs ↦ ?_⟩
          rw [foldr_linearMap_add,
            foldr_linearMap_of_le (whittakerShiftOp a φ V) hn₁ (by omega),
            foldr_linearMap_of_le (whittakerShiftOp a φ V) hn₂ (by omega), add_zero]
        smul_mem' := by
          rintro c u ⟨n, hn⟩
          refine ⟨n, fun xs hxs ↦ ?_⟩
          rw [foldr_linearMap_smul, hn xs hxs, smul_zero] }
    change v ∈ Nsub
    rw [whittakerFiltration, Submodule.mem_sup] at hk
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hk
    refine Submodule.add_mem _ (ih v₁ hv₁) ?_
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ Submodule.add_mem _ hu₁ hu₂)
      (fun c u _ hu ↦ Submodule.smul_mem _ c hu) hv₂
    rintro _ ⟨z, u, hu, rfl⟩
    obtain ⟨m₁, hm₁⟩ := hloc (Submodule.Quotient.mk z)
    obtain ⟨m₂, hm₂⟩ := ih u hu
    refine ⟨m₁ + 2 * m₂, fun xs hxs ↦ ?_⟩
    let xs₁ := xs.take m₂
    let xs₂ := xs.drop m₂
    have hxs₁ : xs₁.length = m₂ := by simp [xs₁, hxs]; omega
    have hxs₂ : xs₂.length = m₁ + m₂ := by simp [xs₂, hxs]; omega
    rw [← List.take_append_drop m₂ xs]
    change (xs₁ ++ xs₂).foldr (fun x m ↦ whittakerShiftOp a φ V x m) ⁅z, u⁆ = 0
    rw [List.foldr_append, foldr_whittakerShiftOp_bracket, foldr_linearMap_sum, List.map_map]
    refine list_sum_eq_zero_of_forall ?_
    intro term hterm
    rw [List.mem_map] at hterm
    obtain ⟨⟨ys, zs⟩, hp, rfl⟩ := hterm
    have hlen : ys.length + zs.length = m₁ + m₂ := by
      have hp' := mem_splitPairs_length hp
      simpa [hxs₂] using hp'
    dsimp only [Function.comp_apply]
    by_cases hys : ys.length < m₁
    · have hzs : m₂ ≤ zs.length := by omega
      have hzero : zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u = 0 :=
        foldr_linearMap_of_le (whittakerShiftOp a φ V) hm₂ hzs
      rw [hzero, lie_zero, foldr_linearMap_zero]
    · have hys_ge : m₁ ≤ ys.length := Nat.le_of_not_lt hys
      have hq : ys.foldr (fun (x : a) (q : L ⧸ a.toLieSubmodule) ↦ ⁅x, q⁆)
          (Submodule.Quotient.mk z : L ⧸ a.toLieSubmodule) = 0 :=
        isLocallyNilpotentAction_foldr_of_le hm₁ hys_ge
      rw [foldr_bracket_mk, Submodule.Quotient.mk_eq_zero] at hq
      let y' : a := ⟨ys.foldr (fun (x : a) (t : L) ↦ ⁅(x : L), t⁆) z, hq⟩
      have hsplit :
          ⁅(y' : L), zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u⁆ =
            whittakerShiftOp a φ V y' (zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u) +
              φ.apply y' • zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u := by
        simp [whittakerShiftOp]
      change xs₁.foldr (fun x m ↦ whittakerShiftOp a φ V x m)
          ⁅(y' : L), zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u⁆ = 0
      rw [hsplit, foldr_linearMap_add, foldr_linearMap_smul]
      have hterm1 :
          xs₁.foldr (fun x m ↦ whittakerShiftOp a φ V x m)
            (whittakerShiftOp a φ V y' (zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u)) =
              0 := by
        have hcat :
            xs₁.foldr (fun x m ↦ whittakerShiftOp a φ V x m)
              (whittakerShiftOp a φ V y' (zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u)) =
              (xs₁ ++ y' :: zs).foldr (fun x m ↦ whittakerShiftOp a φ V x m) u := by
          rw [List.foldr_append, List.foldr_cons]
        rw [hcat]
        exact foldr_linearMap_of_le (whittakerShiftOp a φ V) hm₂
          (by simp only [List.length_append, List.length_cons, hxs₁]; omega)
      have hterm2 :
          xs₁.foldr (fun x m ↦ whittakerShiftOp a φ V x m)
            (zs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) u) = 0 := by
        rw [← List.foldr_append]
        exact foldr_linearMap_of_le (whittakerShiftOp a φ V) hm₂
          (by simp only [List.length_append, hxs₁]; omega)
      rw [hterm1, hterm2, smul_zero, add_zero]

/-- **Lemma 2.1(1)** (`\label{ALZ}`, elementwise corollary): if `a` acts jointly locally
nilpotently on `L ⧸ a` and `V` is a Whittaker module of type `φ`, then `x - φ(x)` acts locally
nilpotently on `V` for every `x : a`. -/
theorem whittaker_sub_locallyNilpotent
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (x : a) (v : V) :
    ∃ n : ℕ, ((LieModule.toEnd ℂ L V (x : L) -
      φ.apply x • (LinearMap.id : Module.End ℂ V)) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := whittakerShift_locallyNilpotent hloc hV v
  refine ⟨n, ?_⟩
  have hpow : ∀ k : ℕ, ((whittakerShiftOp a φ V x) ^ k) v =
      (List.replicate k x).foldr (fun y m ↦ whittakerShiftOp a φ V y m) v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', List.replicate_succ, List.foldr_cons, ← ih]
      rfl
  change ((whittakerShiftOp a φ V x) ^ n) v = 0
  rw [hpow n]
  exact hn (List.replicate n x) (List.length_replicate ..)

/-- **Lemma 2.1(1)**: the Lie subalgebra `a^(φ) ⊆ U(L)` acts jointly locally
nilpotently on any Whittaker module `V` of type `φ` when `a` acts jointly locally nilpotently on
`L ⧸ a`. -/
theorem whittakerEnvelopingSubalgebra_locallyNilpotent
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (v : V) :
    ∃ n : ℕ, ∀ us : List (whittakerEnvelopingSubalgebra a φ), us.length = n →
      us.foldr (fun (u : whittakerEnvelopingSubalgebra a φ) m ↦
        TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V u.1 m) v = 0 := by
  obtain ⟨n, hn⟩ := whittakerShift_locallyNilpotent hloc hV v
  refine ⟨n, fun us hus ↦ ?_⟩
  classical
  let pick : whittakerEnvelopingSubalgebra a φ → a :=
    fun u ↦ (mem_whittakerEnvelopingSubalgebra_iff.mp u.property).choose
  have hpick : ∀ (u : whittakerEnvelopingSubalgebra a φ) (m : V),
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V u.1 m =
        whittakerShiftOp a φ V (pick u) m := by
    intro u m
    have hx := (mem_whittakerEnvelopingSubalgebra_iff.mp u.property).choose_spec
    dsimp only [pick]
    conv_lhs => rw [← hx]
    simp [whittakerShiftOp, Algebra.algebraMap_eq_smul_one]
  have hfold :
      us.foldr (fun (u : whittakerEnvelopingSubalgebra a φ) m ↦
        TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V u.1 m) v =
      (us.map pick).foldr (fun x m ↦ whittakerShiftOp a φ V x m) v := by
    clear hus
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih, hpick]
  rw [hfold]
  exact hn (us.map pick) (by simp [hus])

/-- Every single element of `a^(φ) ⊆ U(L)` acts locally nilpotently on any Whittaker module `V` of
type `φ` when `a` acts jointly locally nilpotently on `L ⧸ a`. -/
theorem whittakerEnvelopingSubalgebra_isNilpotent_apply
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (u : whittakerEnvelopingSubalgebra a φ) (v : V) :
    ∃ n : ℕ,
      (TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V
          (u : UniversalEnvelopingAlgebra ℂ L) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := whittakerEnvelopingSubalgebra_locallyNilpotent hloc hV v
  refine ⟨n, ?_⟩
  have hpow : ∀ k : ℕ,
      (TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V u.1 ^ k) v =
      (List.replicate k u).foldr (fun (w : whittakerEnvelopingSubalgebra a φ) m ↦
        TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V w.1 m) v := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', List.replicate_succ, List.foldr_cons, ← ih]
      rfl
  change (TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V u.1 ^ n) v = 0
  rw [hpow n]
  exact hn (List.replicate n u) (List.length_replicate ..)

end StructuralLemmas

section OrbitAndIrreducibility

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}

/-- The `U(a)`-orbit `U(a) • v` inside an `L`-module `V`. -/
@[expose] noncomputable def aEnvelopingOrbit (a : LieSubalgebra ℂ L)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (v : V) : Submodule ℂ V :=
  Submodule.span ℂ
    (Set.range fun u : UniversalEnvelopingAlgebra ℂ a ↦
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ L V
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl u) v)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

private lemma foldr_whittakerShiftOp_mem {M : LieSubmodule ℂ L V} (xs : List a)
    {v : V} (hv : v ∈ M) :
    xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) v ∈ M := by
  induction xs with
  | nil => exact hv
  | cons x xs ih =>
    rw [List.foldr_cons]
    exact M.sub_mem (M.lie_mem ih) (M.smul_mem _ ih)

/-- **Lemma 2.1(2)**: if `a` acts jointly locally nilpotently on `L ⧸ a` and
`V` is a Whittaker module of type `φ`, then every nonzero Lie submodule `M` of `V` contains a
nonzero Whittaker vector of type `φ`. -/
theorem exists_nonzero_mem_whittakerSpace_of_ne_bot
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) {M : LieSubmodule ℂ L V} (hM : M ≠ ⊥) :
    ∃ v ∈ M, v ∈ whittakerSpace a φ V ∧ v ≠ 0 := by
  classical
  have hM' : (M : Submodule ℂ V) ≠ ⊥ := fun h ↦ hM (LieSubmodule.toSubmodule_injective h)
  obtain ⟨v₀, hv₀M, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM'
  have hnilp := whittakerShift_locallyNilpotent hloc hV v₀
  let n₀ := Nat.find hnilp
  have hn₀ : ∀ xs : List a, xs.length = n₀ →
      xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) v₀ = 0 :=
    Nat.find_spec hnilp
  have hn₀_ne_zero : n₀ ≠ 0 := by
    intro h0
    have hzero := hn₀ [] h0.symm
    exact hv₀0 hzero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne_zero
  have hk_lt : k < n₀ := by omega
  have hnot := Nat.find_min hnilp hk_lt
  push Not at hnot
  obtain ⟨xs, hxs_len, hv_ne0⟩ := hnot
  refine ⟨xs.foldr (fun x m ↦ whittakerShiftOp a φ V x m) v₀,
    foldr_whittakerShiftOp_mem xs hv₀M, fun x ↦ ?_, hv_ne0⟩
  have hx := hn₀ (x :: xs) (by simp [hxs_len, hk])
  rw [List.foldr_cons] at hx
  exact sub_eq_zero.mp hx

/-- **Lemma 2.1(3)**: if `a` acts jointly locally nilpotently on `L ⧸ a`, `V` is
generated by a nonzero Whittaker vector `w` of type `φ`, and `V_φ` is spanned by `w`, then `V` is
an irreducible `L`-module and a simple `U(L)`-module. -/
theorem isIrreducible_of_whittakerSpace_le_span
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    {w : V} (hw : w ∈ whittakerSpace a φ V) (hw0 : w ≠ 0)
    (hgen : LieSubmodule.lieSpan ℂ L {w} = ⊤)
    (hspan : whittakerSpace a φ V ≤ Submodule.span ℂ {w}) :
    LieModule.IsIrreducible ℂ L V ∧
      let _ : Module (UniversalEnvelopingAlgebra ℂ L) V :=
        TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V
      IsSimpleModule (UniversalEnvelopingAlgebra ℂ L) V := by
  have hirr : LieModule.IsIrreducible ℂ L V := by
    have : Nontrivial V := ⟨⟨w, 0, hw0⟩⟩
    refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
    obtain ⟨v, hvM, hvφ, hv0⟩ :=
      exists_nonzero_mem_whittakerSpace_of_ne_bot hloc ⟨w, hw, hw0, hgen⟩ hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan hvφ)
    have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
    have hwM : w ∈ M := by
      have hsmul : c⁻¹ • (c • w) ∈ M := M.smul_mem c⁻¹ hvM
      simpa [inv_smul_smul₀ hc0] using hsmul
    rw [eq_top_iff, ← hgen]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hwM)
  refine ⟨hirr, ?_⟩
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) V :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V
  let _ : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) V :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L V
  exact (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ L V)).mp hirr

/-- **Lemma 2.1(3)** (`\label{ALZ}`, dimension form): if `a` acts jointly locally nilpotently
on `L ⧸ a`, `V` is a Whittaker module of type `φ`, and `dim V_φ = 1`, then `V` is an
irreducible `L`-module and a simple `U(L)`-module. -/
theorem isIrreducible_of_finrank_whittakerSpace_eq_one
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (hdim : Module.finrank ℂ (whittakerSpace a φ V) = 1) :
    LieModule.IsIrreducible ℂ L V ∧
      let _ : Module (UniversalEnvelopingAlgebra ℂ L) V :=
        TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L V
      IsSimpleModule (UniversalEnvelopingAlgebra ℂ L) V := by
  obtain ⟨w, hw, hw0, hgen⟩ := hV
  have hspan : whittakerSpace a φ V ≤ Submodule.span ℂ {w} := by
    let W' : Submodule ℂ (whittakerSpace a φ V) :=
      Submodule.span ℂ {(⟨w, hw⟩ : whittakerSpace a φ V)}
    have hW'_dim : Module.finrank ℂ W' = 1 :=
      finrank_span_singleton (fun h ↦ hw0 (congrArg Subtype.val h))
    have hW'_top : W' = ⊤ := by
      have : FiniteDimensional ℂ (whittakerSpace a φ V) :=
        Module.finite_of_finrank_pos (by omega)
      exact Submodule.eq_top_of_finrank_eq (hW'_dim.trans hdim.symm)
    intro v hv
    have hvW' : (⟨v, hv⟩ : whittakerSpace a φ V) ∈ W' := hW'_top ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvW'
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  exact isIrreducible_of_whittakerSpace_le_span hloc hw hw0 hgen hspan

/-- **Lemma 2.2**: in a Whittaker module `V` of type `φ`, every nonzero Whittaker
vector has type `φ`. -/
theorem whittakerVector_type_eq
    (hloc : IsLocallyNilpotentAction a (L ⧸ a.toLieSubmodule))
    (hV : IsWhittakerModule a φ V) (ψ : WhittakerFunction a) {v : V}
    (hv : v ∈ whittakerSpace a ψ V) (hv0 : v ≠ 0) :
    ψ = φ := by
  ext x
  have hstep : (LieModule.toEnd ℂ L V (x : L) -
      φ.apply x • (LinearMap.id : Module.End ℂ V)) v =
      (ψ.apply x - φ.apply x) • v := by
    change ⁅(x : L), v⁆ - φ.apply x • v = (ψ.apply x - φ.apply x) • v
    rw [hv x, sub_smul]
  have hpow : ∀ n : ℕ, ((LieModule.toEnd ℂ L V (x : L) -
      φ.apply x • (LinearMap.id : Module.End ℂ V)) ^ n) v =
      (ψ.apply x - φ.apply x) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (LieModule.toEnd ℂ L V (x : L) - φ.apply x • (LinearMap.id : Module.End ℂ V))
          (((LieModule.toEnd ℂ L V (x : L) -
            φ.apply x • (LinearMap.id : Module.End ℂ V)) ^ n) v) =
        (ψ.apply x - φ.apply x) ^ (n + 1) • v
      rw [ih, map_smul, hstep, smul_smul, ← pow_succ]
  obtain ⟨n, hn⟩ := whittaker_sub_locallyNilpotent hloc hV x v
  rw [hpow n, smul_eq_zero] at hn
  rcases hn with hpow0 | rfl
  · have hzero : ψ.apply x - φ.apply x = 0 := by
      induction n with
      | zero => simp at hpow0
      | succ n ihn =>
        rw [pow_succ, mul_eq_zero] at hpow0
        rcases hpow0 with h1 | h2
        · exact ihn h1
        · exact h2
    exact sub_eq_zero.mp hzero
  · exact absurd rfl hv0

end OrbitAndIrreducibility

section UniversalModule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The left ideal `I_φ` of `UniversalEnvelopingAlgebra ℂ L` generated by
`{ι(x) - φ(x) | x ∈ a}`. -/
@[expose] def whittakerLeftIdeal (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    Submodule (UniversalEnvelopingAlgebra ℂ L) (UniversalEnvelopingAlgebra ℂ L) :=
  Submodule.span (UniversalEnvelopingAlgebra ℂ L)
    (Set.range fun x : a ↦
      UniversalEnvelopingAlgebra.ι ℂ (x : L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x))

/-- The *universal Whittaker module* `W(a, φ) = U(L) ⧸ I_φ` associated to `(L, a)` of type `φ`. -/
abbrev UniversalWhittakerModule (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :=
  UniversalEnvelopingAlgebra ℂ L ⧸ whittakerLeftIdeal a φ

instance instLieRingModuleUniversalWhittakerModule
    (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    LieRingModule L (UniversalWhittakerModule a φ) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ L (UniversalWhittakerModule a φ)

instance instLieModuleUniversalWhittakerModule
    (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    LieModule ℂ L (UniversalWhittakerModule a φ) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ L (UniversalWhittakerModule a φ)

/-- The canonical cyclic generator `v_φ = 1 + I_φ` of `UniversalWhittakerModule a φ`. -/
@[expose] def whittakerGen (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    UniversalWhittakerModule a φ :=
  Submodule.Quotient.mk 1

@[simp]
theorem smul_whittakerGen (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (u : UniversalEnvelopingAlgebra ℂ L) :
    u • whittakerGen a φ = Submodule.Quotient.mk u := by
  change Submodule.Quotient.mk (u * 1) = Submodule.Quotient.mk u
  rw [mul_one]

/-- The canonical generator `whittakerGen a φ` is a Whittaker vector of type `φ`. -/
theorem whittakerGen_mem_whittakerSpace (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    whittakerGen a φ ∈ whittakerSpace a φ (UniversalWhittakerModule a φ) := by
  intro x
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, smul_whittakerGen, whittakerGen,
    ← Submodule.Quotient.mk_smul, ← Algebra.algebraMap_eq_smul_one, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The canonical generator `whittakerGen a φ` generates `UniversalWhittakerModule a φ` as a Lie
module over `L`. -/
theorem lieSpan_whittakerGen_eq_top (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a) :
    LieSubmodule.lieSpan ℂ L {whittakerGen a φ} = ⊤ := by
  apply (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso
    (fun z m ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket ℂ L
      (UniversalWhittakerModule a φ) z m).symm)).injective
  rw [TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan, map_top, eq_top_iff]
  intro m _
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← smul_whittakerGen]
  exact Submodule.smul_mem _ u (Submodule.subset_span rfl)

/-- **Universal mapping property of `UniversalWhittakerModule a φ`**: any Whittaker vector `w` of
type `φ` in an `L`-module `M` determines a unique `L`-module homomorphism
`UniversalWhittakerModule a φ →ₗ⁅ℂ,L⁆ M` sending `whittakerGen a φ` to `w`. -/
@[expose] noncomputable def liftWhittaker {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    {w : M} (hw : w ∈ whittakerSpace a φ M) :
    UniversalWhittakerModule a φ →ₗ⁅ℂ,L⁆ M :=
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) M :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L M
  let _ : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) M :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L M
  let f₀ : UniversalEnvelopingAlgebra ℂ L →ₗ[UniversalEnvelopingAlgebra ℂ L] M :=
    { toFun := fun u ↦ u • w
      map_add' := fun u v ↦ add_smul u v w
      map_smul' := fun u v ↦ mul_smul u v w }
  have hker : whittakerLeftIdeal a φ ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change (UniversalEnvelopingAlgebra.ι ℂ (x : L) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x)) • w = 0
    rw [sub_smul, TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul, algebraMap_smul, hw x,
      sub_self]
  let f₁ : UniversalWhittakerModule a φ →ₗ[UniversalEnvelopingAlgebra ℂ L] M :=
    (whittakerLeftIdeal a φ).liftQ f₀ hker
  (TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv
    (fun z m ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket ℂ L
      (UniversalWhittakerModule a φ) z m).symm)
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul ℂ L M)).symm f₁

@[simp]
theorem liftWhittaker_whittakerGen {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    {w : M} (hw : w ∈ whittakerSpace a φ M) :
    liftWhittaker hw (whittakerGen a φ) = w := by
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) M :=
    TauCeti.UniversalEnvelopingAlgebra.asModule ℂ L M
  let _ : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) M :=
    TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule ℂ L M
  rw [liftWhittaker, TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv_symm]
  change (1 : UniversalEnvelopingAlgebra ℂ L) • w = w
  exact one_smul _ w

theorem liftWhittaker_surjective {a : LieSubalgebra ℂ L} {φ : WhittakerFunction a}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    {w : M} (hw : w ∈ whittakerSpace a φ M) (hgen : LieSubmodule.lieSpan ℂ L {w} = ⊤) :
    Function.Surjective (liftWhittaker hw) := by
  rw [← LieModuleHom.range_eq_top, eq_top_iff, ← hgen]
  refine LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr ?_)
  exact ⟨whittakerGen a φ, liftWhittaker_whittakerGen hw⟩

private lemma mk_mul_map_incl_eq (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (w : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ a) :
    (Submodule.Quotient.mk (w * TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl u) :
      UniversalWhittakerModule a φ) =
      φ.toAlgebraHom u • Submodule.Quotient.mk w := by
  revert w
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    intro w
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, φ.toAlgebraHom_ι, LieSubalgebra.coe_incl]
    have hsplit : w * UniversalEnvelopingAlgebra.ι ℂ (x : L) =
        w * (UniversalEnvelopingAlgebra.ι ℂ (x : L) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x)) +
        φ.apply x • w := by
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
        sub_add_cancel]
    rw [hsplit, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
    have hmem : w * (UniversalEnvelopingAlgebra.ι ℂ (x : L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (φ.apply x)) ∈ whittakerLeftIdeal a φ :=
      Submodule.smul_mem _ w (Submodule.subset_span ⟨x, rfl⟩)
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, zero_add]
  | algebraMap c =>
    intro w
    simp [Algebra.algebraMap_eq_smul_one, Submodule.Quotient.mk_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    intro w
    rw [map_add, mul_add, Submodule.Quotient.mk_add, ih₁, ih₂, map_add, add_smul]
  | mul u₁ u₂ ih₁ ih₂ =>
    intro w
    rw [map_mul, ← mul_assoc, ih₂, ih₁, map_mul, mul_comm, mul_smul]

/-- **PBW Complement Isomorphism**: if `b : LieSubalgebra ℂ L` is a complementary Lie subalgebra
to `a` (`IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L)`), then `u ↦ u • whittakerGen a φ` is a
`ℂ`-linear isomorphism `UniversalEnvelopingAlgebra ℂ b ≃ₗ[ℂ] UniversalWhittakerModule a φ`. -/
@[expose] noncomputable def pbwComplementEquiv (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (b : LieSubalgebra ℂ L) (hcompl : IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L))
    [Module.Free ℂ b] [Module.Free ℂ a] :
    UniversalEnvelopingAlgebra ℂ b ≃ₗ[ℂ] UniversalWhittakerModule a φ :=
  let Ub := UniversalEnvelopingAlgebra ℂ b
  let Ua := UniversalEnvelopingAlgebra ℂ a
  let U := UniversalEnvelopingAlgebra ℂ L
  let mulEq : Ub ⊗[ℂ] Ua ≃ₗ[ℂ] U := LieSubalgebra.mulEquiv b a hcompl
  let proj : Ub ⊗[ℂ] Ua →ₗ[ℂ] Ub :=
    TensorProduct.lift
      { toFun := fun ub ↦ φ.toAlgebraHom.toLinearMap.smulRight ub
        map_add' := fun u₁ u₂ ↦ by
          apply LinearMap.ext; intro ua
          simp [smul_add]
        map_smul' := fun c u ↦ by
          apply LinearMap.ext; intro ua
          simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, RingHom.id_apply]
          exact smul_comm _ _ _ }
  let psi : U →ₗ[ℂ] Ub := proj.comp mulEq.symm.toLinearMap
  have hpsi_tmul : ∀ (ub : Ub) (ua : Ua),
      psi (TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl ub *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua) =
        φ.toAlgebraHom ua • ub := by
    intro ub ua
    have hmul : TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl ub *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua = mulEq (ub ⊗ₜ ua) :=
      (LieSubalgebra.mulEquiv_tmul b a hcompl ub ua).symm
    rw [hmul]
    change proj (mulEq.symm (mulEq (ub ⊗ₜ ua))) = φ.toAlgebraHom ua • ub
    rw [LinearEquiv.symm_apply_apply]
    dsimp only [proj]
    rw [TensorProduct.lift.tmul]
    rfl
  let K : Submodule U U :=
    { carrier := {u : U | ∀ w : U, psi (w * u) = 0}
      zero_mem' := fun w ↦ by simp
      add_mem' := fun {u₁ u₂} h₁ h₂ w ↦ by rw [mul_add, map_add, h₁ w, h₂ w, add_zero]
      smul_mem' := fun c {u} h w ↦ by
        change psi (w * (c * u)) = 0
        rw [← mul_assoc]
        exact h (w * c) }
  have hle : whittakerLeftIdeal a φ ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩ w
    obtain ⟨tw, rfl⟩ := mulEq.surjective w
    induction tw using TensorProduct.inductionOn with
    | tmul wb wa =>
      have hfactor :
          mulEq (wb ⊗ₜ wa) *
            (UniversalEnvelopingAlgebra.ι ℂ (x : L) - algebraMap ℂ U (φ.apply x)) =
            TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl wb *
              TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl
                (wa * (UniversalEnvelopingAlgebra.ι ℂ x - algebraMap ℂ Ua (φ.apply x))) := by
        rw [LieSubalgebra.mulEquiv_tmul, map_mul, map_sub,
          TauCeti.UniversalEnvelopingAlgebra.map_ι, AlgHom.commutes, mul_assoc]
        rfl
      rw [hfactor, hpsi_tmul, map_mul, map_sub, φ.toAlgebraHom_ι, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self, mul_zero, zero_smul]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, add_mul, map_add, ih₁, ih₂, add_zero]
  have hker : ∀ u ∈ whittakerLeftIdeal a φ, psi u = 0 := fun u hu ↦ by
    simpa using hle hu 1
  let invMap : UniversalWhittakerModule a φ →ₗ[ℂ] Ub :=
    ((whittakerLeftIdeal a φ).restrictScalars ℂ).liftQ psi
      (fun u hu ↦ LinearMap.mem_ker.mpr (hker u hu))
  let fwdMap : Ub →ₗ[ℂ] UniversalWhittakerModule a φ :=
    { toFun := fun ub ↦ TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl ub • whittakerGen a φ
      map_add' := fun u₁ u₂ ↦ by rw [map_add, add_smul]
      map_smul' := fun c u ↦ by rw [map_smul, RingHom.id_apply, smul_assoc] }
  LinearEquiv.ofLinearMap fwdMap invMap
    (by
      apply LinearMap.ext
      intro m
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      obtain ⟨t, rfl⟩ := mulEq.surjective u
      induction t using TensorProduct.inductionOn with
      | tmul ub ua =>
        change fwdMap (psi (mulEq (ub ⊗ₜ ua))) = Submodule.Quotient.mk (mulEq (ub ⊗ₜ ua))
        rw [LieSubalgebra.mulEquiv_tmul, hpsi_tmul]
        simp only [fwdMap, LinearMap.coe_mk, AddHom.coe_mk, smul_whittakerGen]
        rw [map_smul, Submodule.Quotient.mk_smul, mk_mul_map_incl_eq]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [map_add, Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂])
    (by
      apply LinearMap.ext
      intro ub
      change psi (TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl ub * 1) = ub
      rw [← map_one (TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl), hpsi_tmul, map_one,
        one_smul])

theorem pbwComplementEquiv_apply (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (b : LieSubalgebra ℂ L) (hcompl : IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L))
    [Module.Free ℂ b] [Module.Free ℂ a] (u : UniversalEnvelopingAlgebra ℂ b) :
    pbwComplementEquiv a φ b hcompl u =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ b.incl u • whittakerGen a φ :=
  rfl

@[simp]
theorem pbwComplementEquiv_one (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (b : LieSubalgebra ℂ L) (hcompl : IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L))
    [Module.Free ℂ b] [Module.Free ℂ a] :
    pbwComplementEquiv a φ b hcompl 1 = whittakerGen a φ := by
  simp [pbwComplementEquiv_apply]

/-- Whenever `a` admits a complementary Lie subalgebra `b` in `L`, the canonical generator
`whittakerGen a φ` of `UniversalWhittakerModule a φ` is nonzero. -/
theorem whittakerGen_ne_zero (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (b : LieSubalgebra ℂ L) (hcompl : IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L)) :
    whittakerGen a φ ≠ 0 := by
  let : Module.Free ℂ b := Module.Free.of_divisionRing ℂ b
  let : Module.Free ℂ a := Module.Free.of_divisionRing ℂ a
  let aug : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ :=
    UniversalEnvelopingAlgebra.lift ℂ 0
  have h10 : (1 : UniversalEnvelopingAlgebra ℂ b) ≠ 0 := by
    intro h
    have haug := congrArg aug h
    simp at haug
  intro hgen
  rw [← pbwComplementEquiv_one a φ b hcompl, ← map_zero (pbwComplementEquiv a φ b hcompl)] at hgen
  exact h10 ((pbwComplementEquiv a φ b hcompl).injective hgen)

/-- Whenever `a` admits a complementary Lie subalgebra `b` in `L`, the universal Whittaker module
`UniversalWhittakerModule a φ` is a Whittaker module of type `φ`. -/
theorem isWhittakerModule_universalWhittakerModule (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    (b : LieSubalgebra ℂ L) (hcompl : IsCompl (b : Submodule ℂ L) (a : Submodule ℂ L)) :
    IsWhittakerModule a φ (UniversalWhittakerModule a φ) :=
  ⟨whittakerGen a φ, whittakerGen_mem_whittakerSpace a φ, whittakerGen_ne_zero a φ b hcompl,
    lieSpan_whittakerGen_eq_top a φ⟩

end UniversalModule

end Papers.arxiv_2509_24574
