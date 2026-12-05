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

public import PaperLib.Algebra.Lie.Biderivation.KillingVanishing
public import Papers.arxiv_2503_13059.LeviDecomposition

import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Submodule.Finrank

/-!
# Reduction to Perfect Lie Algebras with Abelian Radical

Let `K` be a field of characteristic zero and `L` a finite-dimensional perfect Lie `K`-algebra
with Levi decomposition `L = R(L) ⊕ S` (`IsCompl (LieAlgebra.radical K L).toSubmodule
S.toSubmodule`). Decomposing the `S`-module `R(L)` into `N₁ = ⁅S, R(L)⁆` and
`N₂ = LieModule.maxTrivSubmodule K ↥S ↥(LieAlgebra.radical K L)` (`R(L) = N₁ ⊕ N₂`), this module
formalizes Section 4 of `arXiv:2503.13059v1`:

1. **Generation of the radical by `[S, R(L)]`**: when `L` is perfect, `N₁ = ⁅S, R(L)⁆` generates
   `R(L)` as a Lie algebra (`lieSpan_commutatorRadical_eq_top`), so any Lie derivation of `R(L)`
   vanishing on `N₁` vanishes identically (`eq_zero_of_eq_zero_on_commutatorRadical`).
2. **Abelianization when `R(L)` has no 1-dimensional `S`-submodules**:
   if `R(L)` admits no 1-dimensional `S`-submodules (equivalently `N₂ = ⊥`), then the abelianized
   radical semidirect sum `AbelianLie ↥(R(L)) ⋊⁅AbelianLie.lieHom K ↥S ↥(R(L))⁆ ↥S` is a
   finite-dimensional perfect Lie algebra with abelian radical admitting a nonzero
   $A_{BD}$-structure (`exists_abelianRadical_of_no_one_dim_submodule`,
   `exists_abelianRadical_of_maxTrivSubmodule_eq_bot`).
3. **Projection onto `N₁` when `S ∘ S ≠ 0` or `S ∘ N₁ ≠ 0`**:
   if either `∃ a a' : S, φ a a' ≠ 0` or `∃ (a : S) (r₁ : N₁), φ a r₁ ≠ 0`, projecting onto `N₁`
   produces a nonzero $A_{BD}$-structure on the finite-dimensional perfect Lie algebra
   `AbelianLie ↥N₁ ⋊⁅AbelianLie.lieHom K ↥S ↥N₁⁆ ↥S` with abelian radical
   (`exists_abelianRadical_of_levi_prod_ne_zero`).
4. **Annihilation of `N₁` when `S ∘ N₁ = 0`**:
   if `φ` vanishes on `S × N₁`, then `φ` vanishes on `S × R(L)` and on `L × N₁`
   (`apply_eq_zero_of_levi_commutator_eq_zero`).
5. **General reduction to abelian radical**:
   if there exists a finite-dimensional perfect Lie `K`-algebra admitting a nonzero
   $A_{BD}$-structure, then there exists a finite-dimensional perfect Lie `K`-algebra with
   abelian radical also admitting a nonzero $A_{BD}$-structure
   (`exists_abelianRadical_isABDStructure_of_exists_isABDStructure`).

## Main declarations

* `commutatorRadical`, `invariantRadical`, `lieSpan_commutatorRadical_eq_top`,
  `eq_zero_of_eq_zero_on_commutatorRadical`.
* `exists_abelianRadical_of_maxTrivSubmodule_eq_bot`,
  `exists_abelianRadical_of_no_one_dim_submodule`.
* `exists_abelianRadical_of_levi_prod_ne_zero`.
* `apply_eq_zero_of_levi_commutator_eq_zero`.
* `exists_abelianRadical_of_levi_annihilates`,
  `exists_abelianRadical_isABDStructure_of_exists_isABDStructure`.

## Source correspondence

* `arXiv:2503.13059v1`, Section 4:
  - `\label{proposition22}` (Proposition 4.1) —
    `exists_abelianRadical_of_maxTrivSubmodule_eq_bot`,
    `exists_abelianRadical_of_no_one_dim_submodule`.
  - `\label{proposition23}` (Proposition 4.2) —
    `exists_abelianRadical_of_levi_prod_ne_zero`.
  - `\label{lemma23}` (Lemma 4.1) —
    `apply_eq_zero_of_levi_commutator_eq_zero`.
  - `\label{propreduc}` (Proposition 4.3) —
    `exists_abelianRadical_of_levi_annihilates`,
    `exists_abelianRadical_isABDStructure_of_exists_isABDStructure`.

## Formalization Notes

None. *(Proof-structure note: Lemma 4.1 in `arXiv:2503.13059v1` prints
`g ∘ n₁ = {0}` in its statement whereas its proof and Proposition 4.3 use `s ∘ R(g) = {0}` and
`g ∘ n₂ = {0}`, formalized here in `apply_eq_zero_of_levi_commutator_eq_zero`; the literal
`g ∘ n₁ = {0}` statement also holds as a consequence of Theorem 5.1 and is formalized in
`apply_commutatorRadical_eq_zero_of_derivedSeries_one_eq_top` in `Main.lean`.)*
-/

@[expose] public section

namespace Papers.arxiv_2503_13059

open _root_.LieBiderivation
open Papers.arxiv_2503_13059.LieBiderivation
open LieAlgebra LieAlgebra.SemiDirectSum

universe u v

/-! ### 1. Radical decomposition and Lie generation by `[S, R(L)]` -/

section RadicalDecomposition

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (S : LieSubalgebra K L)

/-- The commutator `S`-submodule `N₁ = ⁅S, R(L)⁆` of the solvable radical `R(L)`. -/
abbrev commutatorRadical : LieSubmodule K ↥S ↥(radical K L) :=
  ⁅(⊤ : LieIdeal K ↥S), (⊤ : LieSubmodule K ↥S ↥(radical K L))⁆

/-- The `S`-invariant submodule `N₂ = R(L)^S` of the solvable radical `R(L)`. -/
abbrev invariantRadical : LieSubmodule K ↥S ↥(radical K L) :=
  LieModule.maxTrivSubmodule K ↥S ↥(radical K L)

omit [CharZero K] [FiniteDimensional K L] in
private lemma exists_add_eq_of_isCompl
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule) (x : L) :
    ∃ r ∈ radical K L, ∃ a ∈ S, r + a = x := by
  have hx : x ∈ (radical K L).toSubmodule ⊔ S.toSubmodule := by
    rw [hS.codisjoint.eq_top]; exact Submodule.mem_top
  exact Submodule.mem_sup.mp hx

private lemma map_mem_commutatorRadical_of_mem
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (f : ↥(radical K L) →ₗ[K] ↥(radical K L))
    (hf_bracket : ∀ (a : ↥S) (u : ↥(radical K L)), f ⁅a, u⁆ = ⁅a, f u⁆)
    {n₁ : ↥(radical K L)} (hn₁ : n₁ ∈ commutatorRadical S) :
    f n₁ ∈ commutatorRadical S := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  have hn₁' : n₁ ∈ (⁅(⊤ : LieIdeal K ↥S), commutatorRadical S⁆).toSubmodule := by
    change n₁ ∈ ⁅(⊤ : LieIdeal K ↥S), commutatorRadical S⁆
    rw [LieModule.lie_top_lie_top_eq]
    exact hn₁
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hn₁'
  suffices ∀ x ∈ Submodule.span K
      {y : ↥(radical K L) | ∃ a ∈ (⊤ : LieIdeal K ↥S), ∃ u ∈ commutatorRadical S, ⁅a, u⁆ = y},
      f x ∈ commutatorRadical S from this n₁ hn₁'
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, _, u, _, rfl⟩ := h
    rw [hf_bracket a u]
    exact LieSubmodule.lie_mem_lie trivial trivial
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private lemma lie_mem_commutatorRadical_of_mem_invariant
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    {r₂ : ↥(radical K L)} (hr₂ : r₂ ∈ invariantRadical S)
    {n₁ : ↥(radical K L)} (hn₁ : n₁ ∈ commutatorRadical S) :
    ⁅r₂, n₁⁆ ∈ commutatorRadical S := by
  let adR₂ : ↥(radical K L) →ₗ[K] ↥(radical K L) :=
    { toFun := fun x ↦ ⁅r₂, x⁆
      map_add' := fun x y ↦ lie_add r₂ x y
      map_smul' := fun c x ↦ lie_smul c r₂ x }
  exact map_mem_commutatorRadical_of_mem S hS adR₂ (fun a u ↦ by
    have har₂ : ⁅a, r₂⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule K ↥S ↥(radical K L) r₂).mp hr₂ a
    apply Subtype.ext
    change ⁅(r₂ : L), ⁅(a : L), (u : L)⁆⁆ = ⁅(a : L), ⁅(r₂ : L), (u : L)⁆⁆
    rw [leibniz_lie (a : L) (r₂ : L) (u : L)]
    have har₂' : ⁅(a : L), (r₂ : L)⁆ = 0 := congrArg Subtype.val har₂
    rw [har₂', zero_lie, zero_add]) hn₁

omit [CharZero K] [FiniteDimensional K L] in
private lemma derivedSeries_eq_top_of_surjective {Q : Type*} [LieRing Q] [LieAlgebra K Q]
    (f : L →ₗ⁅K⁆ Q) (hf : Function.Surjective f) (hL : derivedSeries K L 1 = ⊤) :
    derivedSeries K Q 1 = ⊤ := by
  have hmem : ∀ (k : ℕ) (x : L), x ∈ derivedSeries K L k → f x ∈ derivedSeries K Q k := by
    intro k
    induction k with
    | zero => intro _ _; trivial
    | succ k ih =>
      intro x hx
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ] at hx ⊢
      change x ∈ (⁅derivedSeriesOfIdeal K L k ⊤, derivedSeriesOfIdeal K L k ⊤⁆).toSubmodule at hx
      change f x ∈ (⁅derivedSeriesOfIdeal K Q k ⊤, derivedSeriesOfIdeal K Q k ⊤⁆).toSubmodule
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        rw [LieHom.map_lie]
        exact Submodule.subset_span ⟨f a, ih a ha, f b, ih b hb, rfl⟩
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add u v _ _ hu hv =>
        rw [map_add]
        exact add_mem hu hv
      | smul c u _ hu =>
        rw [map_smul]
        exact Submodule.smul_mem _ c hu
  rw [eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := hf q
  exact hmem 1 x (hL ▸ LieSubmodule.mem_top x)

omit [CharZero K] in
private theorem subsingleton_of_isSolvable_of_derivedSeries_one_eq_top {Q : Type*}
    [LieRing Q] [LieAlgebra K Q] [IsSolvable Q] (hQ : derivedSeries K Q 1 = ⊤) :
    Subsingleton Q := by
  have hall : ∀ k : ℕ, derivedSeries K Q k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, ih,
        ← derivedSeriesOfIdeal_zero K Q ⊤, ← derivedSeriesOfIdeal_succ]
      exact hQ
  obtain ⟨k, hk⟩ := IsSolvable.solvable (R := K) (L := Q)
  have hbot : (⊥ : LieIdeal K Q) = ⊤ := hk.symm.trans (hall k)
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ (⊥ : LieIdeal K Q) := hbot ▸ LieSubmodule.mem_top x
  have hy : y ∈ (⊥ : LieIdeal K Q) := hbot ▸ LieSubmodule.mem_top y
  rw [LieSubmodule.mem_bot] at hx hy
  rw [hx, hy]

/-- When `L` is a finite-dimensional perfect Lie algebra over a field `K` of characteristic zero
and `S` is a Levi complement, the commutator `S`-submodule `N₁ = ⁅S, R(L)⁆` generates the entire
solvable radical `R(L)` as a Lie algebra. -/
theorem lieSpan_commutatorRadical_eq_top
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hL : derivedSeries K L 1 = ⊤) :
    LieSubalgebra.lieSpan K ↥(radical K L)
      (commutatorRadical S : Set ↥(radical K L)) = ⊤ := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  set M : LieSubalgebra K ↥(radical K L) :=
    LieSubalgebra.lieSpan K ↥(radical K L) (commutatorRadical S : Set ↥(radical K L))
  have hS_mem {a : ↥S} {r : ↥(radical K L)} : ⁅a, r⁆ ∈ M :=
    LieSubalgebra.subset_lieSpan (LieSubmodule.lie_mem_lie trivial trivial)
  have hN₂_stable {r₂ : ↥(radical K L)} (hr₂ : r₂ ∈ invariantRadical S)
      {m : ↥(radical K L)} (hm : m ∈ M) : ⁅r₂, m⁆ ∈ M := by
    induction hm using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      exact LieSubalgebra.subset_lieSpan (lie_mem_commutatorRadical_of_mem_invariant S hS hr₂ hx)
    | zero =>
      rw [lie_zero]
      exact zero_mem M
    | add x y _ _ hx hy =>
      rw [lie_add]
      exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [lie_smul]
      exact M.smul_mem c hx
    | lie x y hx_mem hy_mem hx hy =>
      rw [leibniz_lie]
      exact M.add_mem (M.lie_mem hx hy_mem) (M.lie_mem hx_mem hy)
  have hM_ideal : ∀ (r m : ↥(radical K L)), m ∈ M → ⁅r, m⁆ ∈ M := by
    intro r m hm
    have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule K ↥S ↥(radical K L)
    have hr : r ∈ commutatorRadical S ⊔ invariantRadical S := by
      rw [hcompl.codisjoint.eq_top]; exact LieSubmodule.mem_top r
    obtain ⟨n₁, hn₁, r₂, hr₂, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hr
    rw [add_lie]
    exact M.add_mem (M.lie_mem (LieSubalgebra.subset_lieSpan hn₁) hm) (hN₂_stable hr₂ hm)
  let I : LieIdeal K ↥(radical K L) :=
    { toSubmodule := M.toSubmodule
      lie_mem := fun {r m} hm ↦ hM_ideal r m hm }
  let Q := ↥(radical K L) ⧸ I
  let pR : L →ₗ[K] ↥(radical K L) :=
    (radical K L).toSubmodule.projectionOnto S.toSubmodule hS
  have hpR_add (a : ↥S) (r : ↥(radical K L)) : pR ((a : L) + (r : L)) = r := by
    rw [add_comm, map_add, Submodule.projectionOnto_apply_left hS r,
      Submodule.projectionOnto_apply_right hS a, add_zero]
  let π : L →ₗ⁅K⁆ Q :=
    { toLinearMap := I.mkQ.toLinearMap ∘ₗ pR
      map_lie' := fun {x y} ↦ by
        obtain ⟨rx, hrx, ax, hax, rfl⟩ := exists_add_eq_of_isCompl S hS x
        obtain ⟨ry, hry, ay, hay, rfl⟩ := exists_add_eq_of_isCompl S hS y
        let a : ↥S := ⟨ax, hax⟩
        let a' : ↥S := ⟨ay, hay⟩
        let r : ↥(radical K L) := ⟨rx, hrx⟩
        let r' : ↥(radical K L) := ⟨ry, hry⟩
        have hx' : rx + ax = (a : L) + (r : L) := add_comm rx ax
        have hy' : ry + ay = (a' : L) + (r' : L) := add_comm ry ay
        rw [hx', hy']
        let u : ↥(radical K L) := ⁅a, r'⁆ - ⁅a', r⁆ + ⁅r, r'⁆
        have hbr : ⁅(a : L) + (r : L), (a' : L) + (r' : L)⁆ = ((⁅a, a'⁆ : ↥S) : L) + (u : L) := by
          simp only [u, add_lie, lie_add, LieSubalgebra.coe_bracket, LieSubmodule.coe_add,
            LieSubmodule.coe_sub, LieSubalgebra.coe_bracket_of_module,
            LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket]
          rw [← lie_skew (r : L) (a' : L)]
          abel
        change I.mkQ (pR ⁅(a : L) + (r : L), (a' : L) + (r' : L)⁆) =
          ⁅I.mkQ (pR ((a : L) + (r : L))), I.mkQ (pR ((a' : L) + (r' : L)))⁆
        rw [hbr, hpR_add, hpR_add, hpR_add, ← LieHom.map_lie]
        apply (Submodule.Quotient.eq I.toSubmodule).mpr
        have hsub : u - ⁅r, r'⁆ = ⁅a, r'⁆ - ⁅a', r⁆ := add_sub_cancel_right _ _
        rw [hsub]
        exact I.sub_mem hS_mem hS_mem }
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨r, rfl⟩ := I.surjective_mkQ q
    refine ⟨(0 : ↥S) + (r : L), ?_⟩
    change I.mkQ (pR ((0 : ↥S) + (r : L))) = I.mkQ r
    rw [ZeroMemClass.coe_zero, zero_add, Submodule.projectionOnto_apply_left hS r]
  have : IsSolvable Q := Function.Surjective.lieAlgebra_isSolvable I.surjective_mkQ
  have hQ_perf : derivedSeries K Q 1 = ⊤ := derivedSeries_eq_top_of_surjective π hπ_surj hL
  have : Subsingleton Q := subsingleton_of_isSolvable_of_derivedSeries_one_eq_top hQ_perf
  rw [eq_top_iff]
  intro r _
  have h0 : I.mkQ r = I.mkQ 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp h0

/-- Any Lie derivation of `R(L)` that vanishes on `N₁ = ⁅S, R(L)⁆` vanishes identically when
`L = R(L) ⊕ S` is perfect. -/
theorem eq_zero_of_eq_zero_on_commutatorRadical
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hL : derivedSeries K L 1 = ⊤)
    (D : LieDerivation K ↥(radical K L) ↥(radical K L))
    (hD : ∀ n₁ ∈ commutatorRadical S, D n₁ = 0) :
    D = 0 := by
  refine LieDerivation.ext fun r ↦ ?_
  simp only [LieDerivation.zero_apply]
  have hr : r ∈ LieSubalgebra.lieSpan K ↥(radical K L)
      (commutatorRadical S : Set ↥(radical K L)) := by
    rw [lieSpan_commutatorRadical_eq_top S hS hL]; exact trivial
  induction hr using LieSubalgebra.lieSpan_induction with
  | mem x hx => exact hD x hx
  | zero => exact map_zero D
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | lie x y _ _ hx hy => rw [D.apply_lie_eq_add, hx, hy, zero_lie, lie_zero, add_zero]

end RadicalDecomposition

/-! ### 2. Proposition 4.1: Abelianization when `R(L)` has no 1-dimensional `S`-submodules -/

section Proposition41

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (S : LieSubalgebra K L)

/-- **Proposition 4.1, invariant-free form**: if `L = R(L) ⊕ S` is a
finite-dimensional Lie algebra over a field `K` of characteristic zero admitting a nonzero
$A_{BD}$-structure and `R(L)^S = ⊥`, then `AbelianLie ↥(R(L)) ⋊⁅AbelianLie.lieHom K ↥S ↥(R(L))⁆ ↥S`
is a finite-dimensional perfect Lie algebra with abelian radical admitting a nonzero
$A_{BD}$-structure. -/
theorem exists_abelianRadical_of_maxTrivSubmodule_eq_bot
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hInv : invariantRadical S = ⊥)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) (hφ_ne : φ ≠ 0) :
    ∃ (L' : Type v) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (_ : IsLieAbelian (radical K L')) (φ' : L' →ₗ[K] L' →ₗ[K] L'),
      derivedSeries K L' 1 = ⊤ ∧ IsABDStructure φ' ∧ φ' ≠ 0 := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  have hS_perf : derivedSeries K ↥S 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K ↥S
  have hInv' : LieModule.maxTrivSubmodule K ↥S ↥(radical K L) = ⊥ := hInv
  have htop_rad : commutatorRadical S = ⊤ := by
    have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule K ↥S ↥(radical K L)
    rw [hInv'] at hcompl
    exact hcompl.codisjoint.eq_top.symm ▸ (sup_bot_eq (commutatorRadical S)).symm
  let L' := AbelianLie ↥(radical K L) ⋊⁅AbelianLie.lieHom K ↥S ↥(radical K L)⁆ ↥S
  have hL'_perf : derivedSeries K L' 1 = ⊤ :=
    AbelianLie.derivedSeries_one_semiDirect_eq_top_iff.mpr ⟨hS_perf, htop_rad⟩
  have hL'_rad : radical K L' = (projr (AbelianLie.lieHom K ↥S ↥(radical K L))).ker :=
    AbelianLie.radical_eq_ker_projr K ↥S ↥(radical K L)
  have : IsLieAbelian (radical K L') := by
    rw [hL'_rad]
    exact AbelianLie.instIsLieAbelianKerProjr
  obtain ⟨F, G, Δ, hφ_eq, hF, hG_der, hΔ_symm, hGF, hΔG⟩ :=
    (isABDStructure_iff_exists_levi_maps hS).mp hφ
  have hnot_inv (r : ↥(radical K L)) (hr : r ≠ 0) :
      r ∉ LieModule.maxTrivSubmodule K ↥S ↥(radical K L) := by
    rw [hInv', LieSubmodule.mem_bot]
    exact hr
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  by_cases hF0 : F = 0
  · by_cases hG0 : G = 0
    · have hΔ0 : Δ ≠ 0 := by
        intro hΔ0
        apply hφ_ne
        refine LinearMap.ext₂ fun x y ↦ ?_
        obtain ⟨rx, hrx, ax, hax, rfl⟩ := exists_add_eq_of_isCompl S hS x
        obtain ⟨ry, hry, ay, hay, rfl⟩ := exists_add_eq_of_isCompl S hS y
        rw [add_comm rx ax, add_comm ry ay]
        change φ ((⟨ax, hax⟩ : ↥S) + (⟨rx, hrx⟩ : ↥(radical K L)))
          ((⟨ay, hay⟩ : ↥S) + (⟨ry, hry⟩ : ↥(radical K L))) = 0
        rw [hφ_eq, hF0, hG0, hΔ0]
        simp
      let Δ_lin : ↥(radical K L) →ₗ[K] Module.End K ↥(radical K L) :=
        { toFun := fun r ↦ (Δ r).toLinearMap
          map_add' := fun r₁ r₂ ↦ by ext u; simp
          map_smul' := fun c r ↦ by ext u; simp }
      have hΔ_lin_ne : Δ_lin ≠ 0 := by
        intro h0
        apply hΔ0
        refine LinearMap.ext fun r ↦ LieDerivation.ext fun r' ↦ ?_
        exact LinearMap.congr_fun (LinearMap.congr_fun h0 r) r'
      refine ⟨abelianSemiDirectProdDelta ↥S Δ_lin, hL'_perf,
        isABDStructure_abelianSemiDirectProdDelta (fun r r' ↦ hΔ_symm r r') (fun a r r' ↦ ?_),
        (abelianSemiDirectProdDelta_ne_zero_iff Δ_lin).mpr hΔ_lin_ne⟩
      have h := hΔG r r' a
      simp only [hG0, LinearMap.zero_apply, lie_zero, zero_lie, add_zero] at h
      exact h
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ↥(radical K L), G r₀ ≠ 0 := by
        by_contra! hall
        exact hG0 (LinearMap.ext hall)
      refine ⟨abelianSemiDirectProdG ↥S G, hL'_perf,
        isABDStructure_abelianSemiDirectProdG (fun a a' r' ↦ ?_),
        (abelianSemiDirectProdG_ne_zero_iff_notMem G).mpr ⟨r₀, hnot_inv (G r₀) hr₀⟩⟩
      have h := hGF a a' r'
      simp only [hF0, LinearMap.zero_apply, lie_zero, zero_lie, add_zero] at h
      exact h
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ↥S, F a₀ ≠ 0 := by
      by_contra! hall
      exact hF0 (LinearMap.ext hall)
    exact ⟨abelianSemiDirectProdF F, hL'_perf,
      isABDStructure_abelianSemiDirectProdF hF,
      (abelianSemiDirectProdF_ne_zero_iff_notMem F).mpr ⟨a₀, hnot_inv (F a₀) ha₀⟩⟩

/-- **Proposition 4.1, 1-dimensional submodule form**: if `R(L)` has no
`1`-dimensional `S`-submodules, then `R(L)^S = ⊥`, so the abelianized semidirect sum is perfect
and admits a nonzero $A_{BD}$-structure. -/
theorem exists_abelianRadical_of_no_one_dim_submodule
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hno1 : ∀ W : LieSubmodule K ↥S ↥(radical K L), Module.finrank K W ≠ 1)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) (hφ_ne : φ ≠ 0) :
    ∃ (L' : Type v) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (_ : IsLieAbelian (radical K L')) (φ' : L' →ₗ[K] L' →ₗ[K] L'),
      derivedSeries K L' 1 = ⊤ ∧ IsABDStructure φ' ∧ φ' ≠ 0 := by
  have hInv : invariantRadical S = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    by_contra hr0
    let W : LieSubmodule K ↥S ↥(radical K L) :=
      { toSubmodule := Submodule.span K {r}
        lie_mem := fun {a _} hx ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          have har : ⁅a, r⁆ = 0 :=
            (LieModule.mem_maxTrivSubmodule K ↥S ↥(radical K L) r).mp hr a
          rw [lie_smul, har, smul_zero]
          exact Submodule.zero_mem _ }
    exact hno1 W (finrank_span_singleton hr0)
  exact exists_abelianRadical_of_maxTrivSubmodule_eq_bot S hS hInv hφ hφ_ne

end Proposition41

/-! ### 3. Proposition 4.2 and Lemma 4.1: Splitting `R(L) = N₁ ⊕ N₂` -/

section Proposition42AndLemma41

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (S : LieSubalgebra K L)

/-- **Proposition 4.2**: on a finite-dimensional perfect Lie algebra
`L = R(L) ⊕ S` over a field `K` of characteristic zero with an $A_{BD}$-structure `φ`, if either
`∃ a a' : S, φ a a' ≠ 0` or `∃ (a : S) (r₁ : commutatorRadical S), φ a r₁ ≠ 0`, then
`AbelianLie ↥(commutatorRadical S) ⋊⁅AbelianLie.lieHom K ↥S ↥(commutatorRadical S)⁆ ↥S` is a
finite-dimensional perfect Lie algebra with abelian radical admitting a nonzero
$A_{BD}$-structure. -/
theorem exists_abelianRadical_of_levi_prod_ne_zero
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ)
    (hne : (∃ a a' : ↥S, φ (a : L) (a' : L) ≠ 0) ∨
      (∃ (a : ↥S) (r₁ : commutatorRadical S), φ (a : L) ((r₁ : ↥(radical K L)) : L) ≠ 0)) :
    ∃ (L' : Type v) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (_ : IsLieAbelian (radical K L')) (φ' : L' →ₗ[K] L' →ₗ[K] L'),
      derivedSeries K L' 1 = ⊤ ∧ IsABDStructure φ' ∧ φ' ≠ 0 := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  have hS_perf : derivedSeries K ↥S 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K ↥S
  let N₁ := commutatorRadical S
  have hN₁_top : ⁅(⊤ : LieIdeal K ↥S), (⊤ : LieSubmodule K ↥S ↥N₁)⁆ = ⊤ :=
    LieModule.lie_top_restrict_lie_top_eq_top K ↥S ↥(radical K L)
  let L' := AbelianLie ↥N₁ ⋊⁅AbelianLie.lieHom K ↥S ↥N₁⁆ ↥S
  have hL'_perf : derivedSeries K L' 1 = ⊤ :=
    AbelianLie.derivedSeries_one_semiDirect_eq_top_iff.mpr ⟨hS_perf, hN₁_top⟩
  have hL'_rad : radical K L' = (projr (AbelianLie.lieHom K ↥S ↥N₁)).ker :=
    AbelianLie.radical_eq_ker_projr K ↥S ↥N₁
  have : IsLieAbelian (radical K L') := by
    rw [hL'_rad]
    exact AbelianLie.instIsLieAbelianKerProjr
  let π₁ : ↥(radical K L) →ₗ⁅K,↥S⁆ ↥N₁ :=
    LieModule.commutatorProj K ↥S ↥(radical K L)
  obtain ⟨F, G, Δ, hφ_eq, hF, hG_der, hΔ_symm, hGF, hΔG⟩ :=
    (isABDStructure_iff_exists_levi_maps hS).mp hφ
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  by_cases hs : ∃ a a' : ↥S, φ (a : L) (a' : L) ≠ 0
  · obtain ⟨a₀, a₀', ha₀⟩ := hs
    let F₁ : ↥S →ₗ[K] ↥N₁ := π₁.toLinearMap ∘ₗ F
    have hF₁_comm (a a' : ↥S) : ⁅a, F₁ a'⁆ = ⁅a', F₁ a⁆ := by
      change ⁅a, π₁ (F a')⁆ = ⁅a', π₁ (F a)⁆
      rw [← π₁.map_lie, ← π₁.map_lie, hF a a']
    have hF₁_ne : ∃ a a' : ↥S, ⁅a, F₁ a'⁆ ≠ 0 := by
      refine ⟨a₀, a₀', fun h0 ↦ ha₀ ?_⟩
      have h1 : φ ((a₀ : ↥S) + (0 : ↥(radical K L))) ((a₀' : ↥S) + (0 : ↥(radical K L))) =
          ((⁅a₀, F a₀'⁆ : ↥(radical K L)) : L) := by
        rw [hφ_eq]; simp
      simp only [ZeroMemClass.coe_zero, add_zero] at h1
      have h3 : ((⁅a₀, F₁ a₀'⁆ : ↥N₁) : ↥(radical K L)) = ⁅a₀, F a₀'⁆ := by
        change ((⁅a₀, π₁ (F a₀')⁆ : ↥N₁) : ↥(radical K L)) = ⁅a₀, F a₀'⁆
        rw [LieSubmodule.coe_bracket, LieModule.lie_coe_commutatorProj]
      rw [h1, ← h3, h0]
      simp
    exact ⟨abelianSemiDirectProdF F₁, hL'_perf,
      isABDStructure_abelianSemiDirectProdF hF₁_comm,
      (abelianSemiDirectProdF_ne_zero_iff F₁).mpr hF₁_ne⟩
  · obtain ⟨a₀, r₁₀, ha₀⟩ := hne.resolve_left hs
    have hs0 : ∀ a a' : ↥S, φ (a : L) (a' : L) = 0 := by
      intro a a'
      by_contra hne'
      exact hs ⟨a, a', hne'⟩
    have hF0 : ∀ a a' : ↥S, ⁅a, F a'⁆ = 0 := by
      intro a a'
      have h1 : φ ((a : ↥S) + (0 : ↥(radical K L))) ((a' : ↥S) + (0 : ↥(radical K L))) =
          ((⁅a, F a'⁆ : ↥(radical K L)) : L) := by
        rw [hφ_eq]; simp
      simp only [ZeroMemClass.coe_zero, add_zero] at h1
      exact Subtype.ext (h1.symm.trans (hs0 a a'))
    let G₁ : ↥N₁ →ₗ[K] ↥N₁ := π₁.toLinearMap ∘ₗ G ∘ₗ N₁.toSubmodule.subtype
    have hG₁_comm (a a' : ↥S) (r : ↥N₁) : ⁅a, G₁ ⁅a', r⁆⁆ = ⁅a', ⁅a, G₁ r⁆⁆ := by
      apply Subtype.ext
      change ((⁅a, π₁ (G ((⁅a', r⁆ : ↥N₁) : ↥(radical K L)))⁆ : ↥N₁) : ↥(radical K L)) =
        ((⁅a', ⁅a, π₁ (G (r : ↥(radical K L)))⁆⁆ : ↥N₁) : ↥(radical K L))
      simp only [LieSubmodule.coe_bracket, π₁]
      rw [LieModule.lie_coe_commutatorProj, LieModule.lie_coe_commutatorProj]
      have h := hGF a a' (r : ↥(radical K L))
      rw [hF0 a a', zero_lie, add_zero] at h
      exact h
    have hG₁_ne : ∃ (a : ↥S) (r : ↥N₁), ⁅a, G₁ r⁆ ≠ 0 := by
      refine ⟨a₀, r₁₀, fun h0 ↦ ha₀ ?_⟩
      have h1 : φ ((a₀ : ↥S) + (0 : ↥(radical K L)))
          ((0 : ↥S) + ((r₁₀ : ↥(radical K L)) : L)) =
          ((⁅a₀, G (r₁₀ : ↥(radical K L))⁆ : ↥(radical K L)) : L) := by
        rw [hφ_eq]; simp
      simp only [ZeroMemClass.coe_zero, add_zero, zero_add] at h1
      have h2 : ((⁅a₀, G₁ r₁₀⁆ : ↥N₁) : ↥(radical K L)) = ⁅a₀, G (r₁₀ : ↥(radical K L))⁆ := by
        change ((⁅a₀, π₁ (G (r₁₀ : ↥(radical K L)))⁆ : ↥N₁) : ↥(radical K L)) =
          ⁅a₀, G (r₁₀ : ↥(radical K L))⁆
        rw [LieSubmodule.coe_bracket, LieModule.lie_coe_commutatorProj]
      rw [h1, ← h2, h0]
      simp
    exact ⟨abelianSemiDirectProdG ↥S G₁, hL'_perf,
      isABDStructure_abelianSemiDirectProdG hG₁_comm,
      (abelianSemiDirectProdG_ne_zero_iff G₁).mpr hG₁_ne⟩

private lemma levi_maps_annihilate_of_levi_commutator_eq_zero
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hL : derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ)
    (hS_N₁ : ∀ (a : ↥S) (r₁ : commutatorRadical S),
      φ (a : L) ((r₁ : ↥(radical K L)) : L) = 0) :
    ∃ (F : ↥S →ₗ[K] ↥(radical K L))
      (G : ↥(radical K L) →ₗ[K] ↥(radical K L))
      (Δ : ↥(radical K L) →ₗ[K] LieDerivation K ↥(radical K L) ↥(radical K L)),
      (∀ (a a' : ↥S) (r r' : ↥(radical K L)),
        φ ((a : L) + (r : L)) ((a' : L) + (r' : L)) =
          ((⁅a, F a'⁆ + ⁅a, G r'⁆ + ⁅a', G r⁆ + Δ r r' : ↥(radical K L)) : L)) ∧
      (∀ a a' : ↥S, ⁅a, F a'⁆ = ⁅a', F a⁆) ∧
      (∀ (a : ↥S) (r : ↥(radical K L)), ⁅a, G r⁆ = 0) ∧
      (∀ r r' : ↥(radical K L), Δ r r' = Δ r' r) ∧
      (∀ (a : ↥S) (r r' : ↥(radical K L)), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆) ∧
      (∀ r₂ : invariantRadical S, Δ (r₂ : ↥(radical K L)) = 0) := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  obtain ⟨F, G, Δ, hφ_eq, hF, hG_der, hΔ_symm, _, hΔG⟩ :=
    (isABDStructure_iff_exists_levi_maps hS).mp hφ
  have hG_zero : ∀ (a : ↥S) (r : ↥(radical K L)), ⁅a, G r⁆ = 0 := by
    intro a r
    let Da : LieDerivation K ↥(radical K L) ↥(radical K L) :=
      { toLinearMap :=
          { toFun := fun u ↦ ⁅a, G u⁆
            map_add' := fun u v ↦ by rw [map_add, lie_add]
            map_smul' := fun c u ↦ by rw [map_smul, lie_smul]; rfl }
        leibniz' := fun u v ↦ by
          change ⁅a, G ⁅u, v⁆⁆ = ⁅u, ⁅a, G v⁆⁆ - ⁅v, ⁅a, G u⁆⁆
          rw [hG_der a u v, ← lie_skew ⁅a, G u⁆ v]
          abel }
    have hDa_N₁ : ∀ n₁ ∈ commutatorRadical S, Da n₁ = 0 := by
      intro n₁ hn₁
      have h1 : φ ((a : ↥S) + (0 : ↥(radical K L))) ((0 : ↥S) + ((n₁ : ↥(radical K L)) : L)) =
          ((⁅a, G n₁⁆ : ↥(radical K L)) : L) := by
        rw [hφ_eq]; simp
      simp only [ZeroMemClass.coe_zero, add_zero, zero_add] at h1
      exact Subtype.ext (h1.symm.trans (hS_N₁ a ⟨n₁, hn₁⟩))
    have hDa0 := eq_zero_of_eq_zero_on_commutatorRadical S hS hL Da hDa_N₁
    exact LieDerivation.congr_fun hDa0 r
  have hΔ_equiv : ∀ (a : ↥S) (r r' : ↥(radical K L)), Δ r ⁅a, r'⁆ = ⁅a, Δ r r'⁆ := by
    intro a r r'
    have h := hΔG r r' a
    rw [hG_zero a r, zero_lie, add_zero] at h
    exact h
  have hΔ_N₂ : ∀ r₂ : invariantRadical S, Δ (r₂ : ↥(radical K L)) = 0 := by
    intro r₂
    refine eq_zero_of_eq_zero_on_commutatorRadical S hS hL (Δ (r₂ : ↥(radical K L))) ?_
    intro n₁ hn₁
    have hinv : ∀ r : ↥(radical K L), Δ r (r₂ : ↥(radical K L)) ∈ invariantRadical S := by
      intro r
      rw [LieModule.mem_maxTrivSubmodule]
      intro a
      rw [← hΔ_equiv a r (r₂ : ↥(radical K L))]
      have har₂ : ⁅a, (r₂ : ↥(radical K L))⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule K ↥S ↥(radical K L) (r₂ : ↥(radical K L))).mp r₂.2 a
      rw [har₂, map_zero]
    have hmem_inv : Δ (r₂ : ↥(radical K L)) n₁ ∈ invariantRadical S := by
      rw [hΔ_symm]
      exact hinv n₁
    have hmem_comm : Δ (r₂ : ↥(radical K L)) n₁ ∈ commutatorRadical S :=
      map_mem_commutatorRadical_of_mem S hS (Δ (r₂ : ↥(radical K L))).toLinearMap
        (fun a u ↦ hΔ_equiv a (r₂ : ↥(radical K L)) u) hn₁
    have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule K ↥S ↥(radical K L)
    exact (LieSubmodule.mem_bot _).mp (hcompl.disjoint.le_bot ⟨hmem_comm, hmem_inv⟩)
  exact ⟨F, G, Δ, hφ_eq, hF, hG_zero, hΔ_symm, hΔ_equiv, hΔ_N₂⟩

/-- **Lemma 4.1 (`\label{lemma23}`, corrected radical-invariant statement)**: if `L = R(L) ⊕ S` is
a finite-dimensional perfect Lie algebra over a field `K` of characteristic zero and `φ` is an
$A_{BD}$-structure satisfying `φ a r₁ = 0` for all `a : S` and `r₁ ∈ ⁅S, R(L)⁆`, then `φ`
annihilates `S × R(L)` and `L × R(L)^S`. -/
theorem apply_eq_zero_of_levi_commutator_eq_zero
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hL : derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ)
    (hS_N₁ : ∀ (a : ↥S) (r₁ : commutatorRadical S),
      φ (a : L) ((r₁ : ↥(radical K L)) : L) = 0) :
    (∀ (a : ↥S) (r : ↥(radical K L)), φ (a : L) (r : L) = 0) ∧
    (∀ (x : L) (r₂ : invariantRadical S), φ x ((r₂ : ↥(radical K L)) : L) = 0) := by
  obtain ⟨F, G, Δ, hφ_eq, _, hG_zero, hΔ_symm, _, hΔ_N₂⟩ :=
    levi_maps_annihilate_of_levi_commutator_eq_zero S hS hL hφ hS_N₁
  refine ⟨fun a r ↦ ?_, fun x r₂ ↦ ?_⟩
  · have h1 : φ ((a : ↥S) + (0 : ↥(radical K L))) ((0 : ↥S) + (r : L)) =
        ((⁅a, G r⁆ : ↥(radical K L)) : L) := by
      rw [hφ_eq]; simp
    simp only [ZeroMemClass.coe_zero, add_zero, zero_add] at h1
    rw [h1, hG_zero a r, ZeroMemClass.coe_zero]
  · have hx : x ∈ (radical K L).toSubmodule ⊔ S.toSubmodule := by
      rw [hS.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨rx, hrx, ax, hax, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_comm rx ax]
    have h1 : φ ((⟨ax, hax⟩ : ↥S) + ((⟨rx, hrx⟩ : ↥(radical K L)) : L))
        ((0 : ↥S) + ((r₂ : ↥(radical K L)) : L)) =
        ((⁅(⟨ax, hax⟩ : ↥S), G (r₂ : ↥(radical K L))⁆ +
          Δ (⟨rx, hrx⟩ : ↥(radical K L)) (r₂ : ↥(radical K L)) : ↥(radical K L)) : L) := by
      rw [hφ_eq]; simp
    simp only [ZeroMemClass.coe_zero, zero_add] at h1
    rw [h1, hG_zero, hΔ_symm, hΔ_N₂ r₂]
    simp

end Proposition42AndLemma41

/-! ### 4. Proposition 4.3: General reduction to abelian radical -/

section Proposition43

/-- When `L = R(L) ⊕ S` is finite-dimensional perfect over `K` (`CharZero K`), `φ` is a nonzero
$A_{BD}$-structure on `L`, and `φ` vanishes on `S × S` and on `S × ⁅S, R(L)⁆`, projecting `Δ` onto
`N₁ = ⁅S, R(L)⁆` yields a nonzero $A_{BD}$-structure on the finite-dimensional perfect Lie algebra
`AbelianLie ↥(commutatorRadical S) ⋊⁅AbelianLie.lieHom K ↥S ↥(commutatorRadical S)⁆ ↥S` with
abelian radical. -/
theorem exists_abelianRadical_of_levi_annihilates
    {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L]
    (S : LieSubalgebra K L)
    (hS : IsCompl (radical K L).toSubmodule S.toSubmodule)
    (hL : derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) (hφ_ne : φ ≠ 0)
    (hS_S : ∀ a a' : ↥S, φ (a : L) (a' : L) = 0)
    (hS_N₁ : ∀ (a : ↥S) (r₁ : commutatorRadical S),
      φ (a : L) ((r₁ : ↥(radical K L)) : L) = 0) :
    ∃ (L' : Type v) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (_ : IsLieAbelian (radical K L')) (φ' : L' →ₗ[K] L' →ₗ[K] L'),
      derivedSeries K L' 1 = ⊤ ∧ IsABDStructure φ' ∧ φ' ≠ 0 := by
  have : IsKilling K ↥S := isKilling_of_isCompl_radical hS
  have hS_perf : derivedSeries K ↥S 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K ↥S
  let N₁ := commutatorRadical S
  have hN₁_top : ⁅(⊤ : LieIdeal K ↥S), (⊤ : LieSubmodule K ↥S ↥N₁)⁆ = ⊤ :=
    LieModule.lie_top_restrict_lie_top_eq_top K ↥S ↥(radical K L)
  let L' := AbelianLie ↥N₁ ⋊⁅AbelianLie.lieHom K ↥S ↥N₁⁆ ↥S
  have hL'_perf : derivedSeries K L' 1 = ⊤ :=
    AbelianLie.derivedSeries_one_semiDirect_eq_top_iff.mpr ⟨hS_perf, hN₁_top⟩
  have hL'_rad : radical K L' = (projr (AbelianLie.lieHom K ↥S ↥N₁)).ker :=
    AbelianLie.radical_eq_ker_projr K ↥S ↥N₁
  have : IsLieAbelian (radical K L') := by
    rw [hL'_rad]
    exact AbelianLie.instIsLieAbelianKerProjr
  obtain ⟨F, G, Δ, hφ_eq, _, hG_zero, hΔ_symm, hΔ_equiv, hΔ_N₂⟩ :=
    levi_maps_annihilate_of_levi_commutator_eq_zero S hS hL hφ hS_N₁
  have hF_zero : ∀ a a' : ↥S, ⁅a, F a'⁆ = 0 := by
    intro a a'
    have h1 : φ ((a : ↥S) + (0 : ↥(radical K L))) ((a' : ↥S) + (0 : ↥(radical K L))) =
        ((⁅a, F a'⁆ : ↥(radical K L)) : L) := by
      rw [hφ_eq]; simp
    simp only [ZeroMemClass.coe_zero, add_zero] at h1
    exact Subtype.ext (h1.symm.trans (hS_S a a'))
  let π₁ : ↥(radical K L) →ₗ⁅K,↥S⁆ ↥N₁ :=
    LieModule.commutatorProj K ↥S ↥(radical K L)
  let Δ₁ : ↥N₁ →ₗ[K] Module.End K ↥N₁ :=
    { toFun := fun r₁ ↦
        π₁.toLinearMap ∘ₗ
          (Δ (r₁ : ↥(radical K L)) : ↥(radical K L) →ₗ[K] ↥(radical K L)) ∘ₗ
          N₁.toSubmodule.subtype
      map_add' := fun u v ↦ by
        ext w
        simp [map_add]
      map_smul' := fun c u ↦ by
        ext w
        simp [map_smul] }
  have hΔ₁_symm (r₁ r₁' : ↥N₁) : Δ₁ r₁ r₁' = Δ₁ r₁' r₁ := by
    change π₁ (Δ (r₁ : ↥(radical K L)) (r₁' : ↥(radical K L))) =
      π₁ (Δ (r₁' : ↥(radical K L)) (r₁ : ↥(radical K L)))
    rw [hΔ_symm]
  have hΔ₁_equiv (a : ↥S) (r₁ r₁' : ↥N₁) : Δ₁ r₁ ⁅a, r₁'⁆ = ⁅a, Δ₁ r₁ r₁'⁆ := by
    change π₁ (Δ (r₁ : ↥(radical K L)) ((⁅a, r₁'⁆ : ↥N₁) : ↥(radical K L))) =
      ⁅a, π₁ (Δ (r₁ : ↥(radical K L)) (r₁' : ↥(radical K L)))⁆
    rw [LieSubmodule.coe_bracket, hΔ_equiv, π₁.map_lie]
  have hΔ₁_ne : Δ₁ ≠ 0 := by
    intro hΔ₁0
    have hΔ_N₁ : ∀ r₁ : ↥N₁, Δ (r₁ : ↥(radical K L)) = 0 := by
      intro r₁
      refine eq_zero_of_eq_zero_on_commutatorRadical S hS hL (Δ (r₁ : ↥(radical K L))) ?_
      intro n₁ hn₁
      have hπ0 : π₁ (Δ (r₁ : ↥(radical K L)) n₁) = 0 :=
        LinearMap.congr_fun (LinearMap.congr_fun hΔ₁0 r₁) ⟨n₁, hn₁⟩
      have hinv : Δ (r₁ : ↥(radical K L)) n₁ ∈ invariantRadical S := by
        change Δ (r₁ : ↥(radical K L)) n₁ ∈ LieModule.maxTrivSubmodule K ↥S ↥(radical K L)
        rw [← LieModule.ker_commutatorProj (K := K) (S := ↥S) (M := ↥(radical K L))]
        exact hπ0
      have hcomm : Δ (r₁ : ↥(radical K L)) n₁ ∈ commutatorRadical S :=
        map_mem_commutatorRadical_of_mem S hS (Δ (r₁ : ↥(radical K L))).toLinearMap
          (fun a u ↦ hΔ_equiv a (r₁ : ↥(radical K L)) u) hn₁
      have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule K ↥S ↥(radical K L)
      exact (LieSubmodule.mem_bot _).mp (hcompl.disjoint.le_bot ⟨hcomm, hinv⟩)
    have hΔ_all : ∀ r : ↥(radical K L), Δ r = 0 := by
      intro r
      have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule K ↥S ↥(radical K L)
      have hr : r ∈ commutatorRadical S ⊔ invariantRadical S := by
        rw [hcompl.codisjoint.eq_top]; exact LieSubmodule.mem_top r
      obtain ⟨n₁, hn₁, r₂, hr₂, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hr
      rw [map_add, hΔ_N₁ ⟨n₁, hn₁⟩, hΔ_N₂ ⟨r₂, hr₂⟩, add_zero]
    apply hφ_ne
    refine LinearMap.ext₂ fun x y ↦ ?_
    have hx : x ∈ (radical K L).toSubmodule ⊔ S.toSubmodule := by
      rw [hS.codisjoint.eq_top]; exact Submodule.mem_top
    have hy : y ∈ (radical K L).toSubmodule ⊔ S.toSubmodule := by
      rw [hS.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨rx, hrx, ax, hax, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨ry, hry, ay, hay, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_comm rx ax, add_comm ry ay]
    change φ ((⟨ax, hax⟩ : ↥S) + ((⟨rx, hrx⟩ : ↥(radical K L)) : L))
      ((⟨ay, hay⟩ : ↥S) + ((⟨ry, hry⟩ : ↥(radical K L)) : L)) = 0
    rw [hφ_eq, hF_zero, hG_zero, hG_zero, hΔ_all]
    simp
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance,
    abelianSemiDirectProdDelta ↥S Δ₁, hL'_perf,
    isABDStructure_abelianSemiDirectProdDelta hΔ₁_symm hΔ₁_equiv,
    (abelianSemiDirectProdDelta_ne_zero_iff Δ₁).mpr hΔ₁_ne⟩

/-- **Proposition 4.3**: over any field `K` of characteristic zero, if there
exists a finite-dimensional perfect Lie `K`-algebra `L` admitting a nonzero $A_{BD}$-structure,
then there exists a finite-dimensional perfect Lie `K`-algebra `L'` with abelian radical
(`IsLieAbelian (radical K L')`) also admitting a nonzero $A_{BD}$-structure. -/
theorem exists_abelianRadical_isABDStructure_of_exists_isABDStructure
    (K : Type u) [Field K] [CharZero K]
    (hex : ∃ (L : Type v) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
      (φ : L →ₗ[K] L →ₗ[K] L),
      derivedSeries K L 1 = ⊤ ∧ IsABDStructure φ ∧ φ ≠ 0) :
    ∃ (L' : Type v) (_ : LieRing L') (_ : LieAlgebra K L') (_ : FiniteDimensional K L')
      (_ : IsLieAbelian (radical K L')) (φ' : L' →ₗ[K] L' →ₗ[K] L'),
      derivedSeries K L' 1 = ⊤ ∧ IsABDStructure φ' ∧ φ' ≠ 0 := by
  obtain ⟨L, _, _, _, φ, hL, hφ, hφ_ne⟩ := hex
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement (K := K) (L := L)
  by_cases hne : (∃ a a' : ↥S, φ (a : L) (a' : L) ≠ 0) ∨
      (∃ (a : ↥S) (r₁ : commutatorRadical S), φ (a : L) ((r₁ : ↥(radical K L)) : L) ≠ 0)
  · exact exists_abelianRadical_of_levi_prod_ne_zero S hS hφ hne
  · push Not at hne
    exact exists_abelianRadical_of_levi_annihilates S hS hL hφ hφ_ne hne.1 hne.2

end Proposition43

end Papers.arxiv_2503_13059
