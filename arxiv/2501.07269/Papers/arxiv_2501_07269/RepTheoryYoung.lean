module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.RepTheorySlice
public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup

import Mathlib.Tactic.FinCases
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Decomposition

/-!
# Young Decomposition of Johnson Slice Modules `V_l`

This module identifies the Johnson slice module `V_l = ℂ[Johnson.Slice (ZMod n) l]` (`2 * l ≤ n`)
with the complexified Young permutation module `ℂ ⊗_ℚ M^{(n-l, l)}` and establishes its
isotypic Specht decomposition `V_l = ⨁_{i=0}^l U_i` (`\label{se:reptheory}`, `main.tex:269-278`).

## Main declarations

* `sliceRepEquivPermutationModule`: `S_n`-equivariant equivalence between
  `TauCeti.permutationModule (R := ℂ) (Nat.Partition.twoRow n l hl)` and `sliceRep n l`.
* `sliceIsotypic`: `TauCeti.spechtIsotypicComponent (sliceRep n l) μ`.
* `spechtMult_sliceRep`: multiplicity formula `TauCeti.spechtMult (sliceRep n l) lam =
  if ∃ j ≤ l, lam = twoRow n j _ then 1 else 0`.
* `isIrreducible_sliceIsotypic_twoRow`: each `U_i^{(l)}` (`i ≤ l`) is irreducible and
  equivalent to `TauCeti.spechtModule (R := ℂ) (twoRow n i _)`.
* `isInternal_sliceIsotypic_twoRow`: `V_l` splits internally as `⨁_{i=0}^l U_i^{(l)}`.
* `range_inclMap_eq_iSup_sliceIsotypic`, `disjoint_range_inclMap_sliceIsotypic`,
  `sup_range_inclMap_sliceIsotypic`, `ker_downSumMap_eq_sliceIsotypic`:
  identification of `V_{l'}` inside `V_k` and `U_l = ker d`.
* `finrank_sliceIsotypic_twoRow`: `finrank ℂ U_i^{(l)} = C(n, i) - C(n, i - 1)` for `1 ≤ i ≤ l`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 3
(lines 269–278).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Finset
open CategoryTheory

namespace Papers.arxiv_2501_07269

private lemma natCast_factorial_neZero (d : ℕ) : NeZero (d.factorial : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩

private lemma twoRow_sort_length_of_pos {n l : ℕ} (hl0 : 0 < l) (hl : 2 * l ≤ n) :
    ((Nat.Partition.twoRow n l hl).parts.sort (· ≥ ·)).length = 2 := by
  rw [Nat.Partition.sort_parts_twoRow, ite_eq_left hl0]
  rfl

private lemma youngBlock_twoRow_lt_two {n l : ℕ} (hl0 : 0 < l) (hl : 2 * l ≤ n) (j : Fin n) :
    (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 2 :=
  Nat.lt_of_lt_of_eq (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j).isLt
    (twoRow_sort_length_of_pos hl0 hl)

private noncomputable def baseTwoRowFinset (n l : ℕ) (hl : 2 * l ≤ n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) = 1

private lemma card_baseTwoRowFinset {n l : ℕ} (hl0 : 0 < l) (hl : 2 * l ≤ n) :
    #(baseTwoRowFinset n l hl) = l := by
  have hlt1 : #(Finset.univ.filter fun j : Fin n ↦
      (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 1) = n - l := by
    rw [TauCeti.card_filter_youngBlock_lt (Nat.Partition.twoRow n l hl) 1,
      Nat.Partition.sort_parts_twoRow, ite_eq_left hl0]
    simp
  have hpart : (Finset.univ.filter fun j : Fin n ↦
        (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 1) ∪
      baseTwoRowFinset n l hl = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, baseTwoRowFinset]
    have hj : (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 2 :=
      youngBlock_twoRow_lt_two hl0 hl j
    exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦
        (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 1)
      (baseTwoRowFinset n l hl) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, baseTwoRowFinset] at hj1 hj2
    omega
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hlt1] at hcard
  omega

private noncomputable def baseTwoRowSlice (n l : ℕ) [NeZero n] (hl0 : 0 < l) (hl : 2 * l ≤ n) :
    Johnson.Slice (ZMod n) l :=
  ⟨(baseTwoRowFinset n l hl).map (ZMod.finEquiv n).toEmbedding, by
    rw [Finset.card_map, card_baseTwoRowFinset hl0 hl]⟩

private lemma permSlice_baseTwoRowSlice_eq_iff {n l : ℕ} [NeZero n] (hl0 : 0 < l) (hl : 2 * l ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    permSlice (permFinEquivZMod n σ) (baseTwoRowSlice n l hl0 hl) = baseTwoRowSlice n l hl0 hl ↔
      σ ∈ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl) := by
  rw [Subtype.ext_iff, permSlice_val, baseTwoRowSlice]
  have himg : ((baseTwoRowFinset n l hl).map (ZMod.finEquiv n).toEmbedding).map
      (permFinEquivZMod n σ).toEmbedding =
      ((baseTwoRowFinset n l hl).map σ.toEmbedding).map (ZMod.finEquiv n).toEmbedding := by
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨σ i, ⟨i, hi, rfl⟩, (permFinEquivZMod_apply σ i).symm⟩
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨ZMod.finEquiv n i, ⟨i, hi, rfl⟩, permFinEquivZMod_apply σ i⟩
  change (((baseTwoRowFinset n l hl).map (ZMod.finEquiv n).toEmbedding).map
      (permFinEquivZMod n σ).toEmbedding =
      (baseTwoRowFinset n l hl).map (ZMod.finEquiv n).toEmbedding) ↔ _
  rw [himg, Finset.map_inj, TauCeti.mem_youngSubgroup_iff]
  constructor
  · intro hS
    ext j
    have hj : σ j ∈ baseTwoRowFinset n l hl ↔ j ∈ baseTwoRowFinset n l hl := by
      have hmem : σ j ∈ (baseTwoRowFinset n l hl).map σ.toEmbedding ↔
          j ∈ baseTwoRowFinset n l hl := by simp
      rw [← hmem, hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseTwoRowFinset] at hj
    have h1 : (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) (σ j) : ℕ) < 2 :=
      youngBlock_twoRow_lt_two hl0 hl (σ j)
    have h2 : (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ) < 2 :=
      youngBlock_twoRow_lt_two hl0 hl j
    change ((TauCeti.youngBlock (Nat.Partition.twoRow n l hl) (σ j) : ℕ) =
      (TauCeti.youngBlock (Nat.Partition.twoRow n l hl) j : ℕ))
    omega
  · intro hcomp
    ext j
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
      true_and, baseTwoRowFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hfi : TauCeti.youngBlock (Nat.Partition.twoRow n l hl) (σ i) =
          TauCeti.youngBlock (Nat.Partition.twoRow n l hl) i := congrFun hcomp i
      rw [hfi]; exact hi
    · intro hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      have hfi : TauCeti.youngBlock (Nat.Partition.twoRow n l hl) (σ (σ.symm j)) =
          TauCeti.youngBlock (Nat.Partition.twoRow n l hl) (σ.symm j) :=
        congrFun hcomp (σ.symm j)
      rw [σ.apply_symm_apply] at hfi
      rw [← hfi]
      exact hj

private noncomputable def slicePermQuotEquivZero (n : ℕ) [NeZero n] (hl : 2 * 0 ≤ n) :
    (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n 0 hl)) ≃
      Johnson.Slice (ZMod n) 0 := by
  classical
  let μ := Nat.Partition.twoRow n 0 hl
  have htop : TauCeti.youngSubgroup μ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro σ
    rw [TauCeti.mem_youngSubgroup_iff]
    ext j
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hlen : (μ.parts.sort (· ≥ ·)).length = 1 := by
      rw [Nat.Partition.sort_parts_twoRow, ite_eq_right (lt_irrefl 0), ite_eq_left hn]
      rfl
    have hlt1 : ∀ x : Fin n, (TauCeti.youngBlock μ x : ℕ) = 0 := fun x ↦ by
      have hlt : (TauCeti.youngBlock μ x : ℕ) < 1 :=
        Nat.lt_of_lt_of_eq (TauCeti.youngBlock μ x).isLt hlen
      omega
    change (TauCeti.youngBlock μ (σ j) : ℕ) = (TauCeti.youngBlock μ j : ℕ)
    rw [hlt1, hlt1]
  exact
    { toFun := fun _ ↦ ⟨∅, rfl⟩
      invFun := fun _ ↦ QuotientGroup.mk 1
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H σ =>
          rw [QuotientGroup.eq, htop]
          trivial
      right_inv := fun A ↦ Subtype.ext (Finset.card_eq_zero.mp A.2).symm }

private noncomputable def slicePermQuotEquivPos (n l : ℕ) [NeZero n] (hl0 : 0 < l)
    (hl : 2 * l ≤ n) :
    (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) ≃
      Johnson.Slice (ZMod n) l := by
  classical
  let A₀ := baseTwoRowSlice n l hl0 hl
  let f : (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) →
      Johnson.Slice (ZMod n) l := fun q ↦
    Quotient.liftOn' q (fun σ ↦ permSlice (permFinEquivZMod n σ) A₀) fun g₁ g₂ hrel ↦ by
      have hmem := (permSlice_baseTwoRowSlice_eq_iff hl0 hl (g₁⁻¹ * g₂)).mpr
        (QuotientGroup.leftRel_apply.mp hrel)
      have h1 : permSlice (permFinEquivZMod n g₁)
          (permSlice (permFinEquivZMod n (g₁⁻¹ * g₂)) A₀) =
          permSlice (permFinEquivZMod n g₁) A₀ := congrArg _ hmem
      have h1' : permSlice (permFinEquivZMod n g₂) A₀ =
          permSlice (permFinEquivZMod n g₁) A₀ := by
        simpa [← permSlice_mul, ← map_mul, mul_inv_cancel_left] using h1
      exact h1'.symm
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hEq
      induction q₁ using QuotientGroup.induction_on with
      | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H g₂ =>
          rw [QuotientGroup.eq, ← permSlice_baseTwoRowSlice_eq_iff hl0 hl]
          change permSlice (permFinEquivZMod n g₁) A₀ =
            permSlice (permFinEquivZMod n g₂) A₀ at hEq
          have h2 := congrArg (permSlice (permFinEquivZMod n g₁⁻¹)) hEq.symm
          have h3 : permSlice (permFinEquivZMod n (g₁⁻¹ * g₂)) A₀ = A₀ := by
            simpa [map_mul, permSlice_mul, ← permSlice_mul] using h2
          exact h3
    · intro B
      obtain ⟨π, hπ⟩ := permSlice_transitive A₀ B
      refine ⟨QuotientGroup.mk ((permFinEquivZMod n).symm π), ?_⟩
      change permSlice (permFinEquivZMod n ((permFinEquivZMod n).symm π)) A₀ = B
      simpa using hπ
  exact Equiv.ofBijective f hbij

/-- Equivariant bijection between cosets of the two-row Young subgroup `S_{n-l} × S_l` and
`Johnson.Slice (ZMod n) l`. -/
noncomputable def slicePermQuotEquiv (n l : ℕ) [NeZero n] (hl : 2 * l ≤ n) :
    (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) ≃
      Johnson.Slice (ZMod n) l :=
  if hl0 : l = 0 then by subst hl0; exact slicePermQuotEquivZero n hl
  else slicePermQuotEquivPos n l (Nat.pos_of_ne_zero hl0) hl

theorem slicePermQuotEquiv_smul (n l : ℕ) [NeZero n] (hl : 2 * l ≤ n)
    (σ : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) :
    slicePermQuotEquiv n l hl (σ • q) =
      permSlice (permFinEquivZMod n σ) (slicePermQuotEquiv n l hl q) := by
  by_cases hl0 : l = 0
  · subst hl0
    apply Subtype.ext
    have hsub : ∀ A : Johnson.Slice (ZMod n) 0, A.1 = ∅ := fun A ↦ Finset.card_eq_zero.mp A.2
    rw [hsub (slicePermQuotEquiv n 0 hl (σ • q)), permSlice_val,
      hsub (slicePermQuotEquiv n 0 hl q), Finset.map_empty]
  · have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
    rw [slicePermQuotEquiv, dite_eq_right hl0]
    induction q using QuotientGroup.induction_on with
    | H g =>
      change permSlice (permFinEquivZMod n (σ * g)) (baseTwoRowSlice n l hlpos hl) =
        permSlice (permFinEquivZMod n σ)
          (permSlice (permFinEquivZMod n g) (baseTwoRowSlice n l hlpos hl))
      rw [map_mul, permSlice_mul]

/-- Equivalence of `ℂ S_n`-representations between `TauCeti.permutationModule` for
`Nat.Partition.twoRow n l hl` and `sliceRep n l`. -/
noncomputable def sliceRepEquivPermutationModule (n l : ℕ) [NeZero n] (hl : 2 * l ≤ n) :
    (TauCeti.permutationModule (R := ℂ) (Nat.Partition.twoRow n l hl)).ρ.Equiv
      (sliceRep n l) where
  toLinearEquiv :=
    (MonoidAlgebra.basis (Equiv.Perm (Fin n) ⧸
        TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) ℂ).equiv
      (sliceBasis n l) (slicePermQuotEquiv n l hl)
  isIntertwining' σ := by
    refine LinearMap.ext fun v ↦ ?_
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply] at hx hy ⊢
      simp only [map_add, hx, hy]
    | single q c =>
      have hsm : MonoidAlgebra.single q c =
          c • MonoidAlgebra.basis
            (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n l hl)) ℂ q := by
        simp [MonoidAlgebra.basis_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsm, map_smul]
      congr 1
      change (MonoidAlgebra.basis _ ℂ).equiv (sliceBasis n l) (slicePermQuotEquiv n l hl)
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin n)) _ σ (MonoidAlgebra.single q 1)) =
        sliceRep n l σ ((MonoidAlgebra.basis _ ℂ).equiv (sliceBasis n l)
          (slicePermQuotEquiv n l hl) (MonoidAlgebra.basis _ ℂ q))
      rw [Representation.ofMulAction_single, ← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply,
        Module.Basis.equiv_apply, sliceBasis_apply, sliceBasisVec_def,
        sliceBasis_apply, sliceBasisVec_def, sliceRep_apply_single, slicePermQuotEquiv_smul]

/-- The `lam`-isotypic component of the Johnson slice module `V_l`. -/
noncomputable def sliceIsotypic (n l : ℕ) [NeZero n] (lam : n.Partition) :
    Subrepresentation (sliceRep n l) :=
  TauCeti.spechtIsotypicComponent (sliceRep n l) lam

theorem sliceIsotypic_def (n l : ℕ) [NeZero n] (lam : n.Partition) :
    sliceIsotypic n l lam = TauCeti.spechtIsotypicComponent (sliceRep n l) lam := (rfl)

private lemma intertwiningMap_spechtModule_eq_zero_of_ne {n : ℕ} (lam ν : n.Partition)
    (hne : lam ≠ ν) :
    Subsingleton (Representation.IntertwiningMap
      (TauCeti.spechtModule (R := ℚ) lam).ρ (TauCeti.spechtModule (R := ℚ) ν).ρ) := by
  have _ : NeZero (n.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)⟩
  have hIrr₁ : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) lam).ρ :=
    TauCeti.isIrreducible_spechtModule_of_neZero_factorial ℚ lam
  have hIrr₂ : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) ν).ρ :=
    TauCeti.isIrreducible_spechtModule_of_neZero_factorial ℚ ν
  refine ⟨fun f g ↦ sub_eq_zero.mp ?_⟩
  by_contra hnz
  let h := f - g
  have hker : h.ker = ⊥ := by
    refine (hIrr₁.eq_bot_or_eq_top h.ker).resolve_right fun htop ↦ hnz ?_
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
    exact LinearMap.mem_ker.mp (show x ∈ h.ker.toSubmodule by rw [htop]; trivial)
  have hrange : h.range = ⊤ := by
    refine (hIrr₂.eq_bot_or_eq_top h.range).resolve_left fun hbot ↦ hnz ?_
    exact (Representation.IntertwiningMap.eq_zero_iff_range_eq_bot h).mpr hbot
  have hinj : Function.Injective h := fun x y hxy ↦ sub_eq_zero.mp <| by
    have hx : x - y ∈ h.ker.toSubmodule := LinearMap.mem_ker.mpr <| by
      change h.toLinearMap (x - y) = 0
      rw [map_sub, show h.toLinearMap x = h.toLinearMap y from hxy, sub_self]
    rw [hker] at hx
    exact (Submodule.mem_bot ℚ).mp hx
  have hsurj : Function.Surjective h :=
    (Representation.IntertwiningMap.surjective_iff_range_eq_top h).mpr hrange
  let eqv : Representation.Equiv (TauCeti.spechtModule (R := ℚ) lam).ρ
      (TauCeti.spechtModule (R := ℚ) ν).ρ :=
    { toLinearEquiv := LinearEquiv.ofBijective h.toLinearMap ⟨hinj, hsurj⟩
      isIntertwining' := h.isIntertwining' }
  exact hne ((TauCeti.spechtModule_nonempty_equiv_iff_eq ℚ lam ν).mp ⟨eqv⟩)

private noncomputable def repHomEquivIntertwiningMap {R G : Type*} [CommRing R] [Monoid G]
    (A B : Rep R G) : (A ⟶ B) ≃ₗ[R] Representation.IntertwiningMap A.ρ B.ρ where
  toFun f := f.hom
  invFun f := Rep.ofHom f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma spechtMult_equiv {F : Type*} [Field F] {d : ℕ} {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F (Equiv.Perm (Fin d)) V}
    {σ : Representation F (Equiv.Perm (Fin d)) W}
    (e : ρ.Equiv σ) (lam : d.Partition) :
    TauCeti.spechtMult ρ lam = TauCeti.spechtMult σ lam := by
  rw [TauCeti.spechtMult_def, TauCeti.spechtMult_def]
  let equivHom : Representation.IntertwiningMap (TauCeti.spechtModule (R := F) lam).ρ ρ ≃ₗ[F]
      Representation.IntertwiningMap (TauCeti.spechtModule (R := F) lam).ρ σ :=
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun f ↦ e.symm.toIntertwiningMap.comp f
      map_add' := fun f g ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ by
        change e (f x + g x) = e (f x) + e (g x); exact map_add e _ _)
      map_smul' := fun r f ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ by
        change e (r • f x) = r • e (f x); exact map_smul e _ _)
      left_inv := fun _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
        e.symm_apply_apply _)
      right_inv := fun _ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦
        e.apply_symm_apply _) }
  exact equivHom.finrank_eq

/-- Multiplicity of `S^lam` in `V_l` (`2 * l ≤ n`) equals `kostkaNumber lam (twoRow n l hl)`,
which is `1` if `lam = (n - j, j)` for some `j ≤ l` and `0` otherwise. -/
theorem spechtMult_sliceRep {n l : ℕ} [NeZero n] (hl : 2 * l ≤ n) (lam : n.Partition) :
    TauCeti.spechtMult (sliceRep n l) lam =
      if ∃ (j : ℕ) (hj : j ≤ l), lam = Nat.Partition.twoRow n j (by omega) then 1 else 0 := by
  classical
  have _ := natCast_factorial_neZero n
  have _ : NeZero (n.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)⟩
  let μ := Nat.Partition.twoRow n l hl
  have h1 : TauCeti.spechtMult (sliceRep n l) lam =
      TauCeti.spechtMult (TauCeti.permutationModule (R := ℂ) μ).ρ lam :=
    (spechtMult_equiv (sliceRepEquivPermutationModule n l hl) lam).symm
  have h2 : TauCeti.spechtMult (TauCeti.permutationModule (R := ℂ) μ).ρ lam =
      TauCeti.spechtMult (TauCeti.permutationModule (R := ℚ) μ).ρ lam := by
    rw [← TauCeti.finrank_invariants_spechtModule_eq_spechtMult_ofMulAction ℂ lam
        (TauCeti.youngSubgroup μ),
      TauCeti.finrank_invariants_spechtModule_eq_rat ℂ lam (TauCeti.youngSubgroup μ),
      TauCeti.finrank_invariants_spechtModule_eq_spechtMult_ofMulAction ℚ lam
        (TauCeti.youngSubgroup μ)]
  obtain ⟨eRat⟩ := TauCeti.nonempty_equiv_permutationModule_directSum_spechtModule μ
  let B : (Σ lam' : n.Partition, Fin (TauCeti.kostkaNumber lam' μ)) →
      Rep ℚ (Equiv.Perm (Fin n)) := fun i ↦
    Rep.of (TauCeti.spechtModule (R := ℚ) i.1).ρ
  let A : Rep ℚ (Equiv.Perm (Fin n)) := Rep.of (TauCeti.spechtModule (R := ℚ) lam).ρ
  let toLin : ∀ i, (A ⟶ B i) →ₗ[ℚ] (A.V →ₗ[ℚ] (B i).V) := fun i ↦
    { toFun := fun f ↦ f.hom.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : ∀ i, Module.Finite ℚ (A ⟶ B i) := fun i ↦
    Module.Finite.of_injective (toLin i) fun f₁ f₂ h ↦
      Rep.hom_ext (Representation.IntertwiningMap.ext h)
  have h3 : TauCeti.spechtMult (TauCeti.permutationModule (R := ℚ) μ).ρ lam =
      TauCeti.kostkaNumber lam μ := by
    rw [spechtMult_equiv eRat lam, TauCeti.spechtMult_def,
      ← (repHomEquivIntertwiningMap A
        (Rep.of (Representation.directSum fun i ↦ (B i).ρ))).finrank_eq,
      (Rep.homDirectSumLinearEquiv A B).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
    have hterm : ∀ lam' : n.Partition,
        ∑ j : Fin (TauCeti.kostkaNumber lam' μ),
          Module.finrank ℚ (A ⟶ B ⟨lam', j⟩) =
          if lam = lam' then TauCeti.kostkaNumber lam μ else 0 := fun lam' ↦ by
      by_cases hEq : lam = lam'
      · subst hEq
        have hdim : ∀ j : Fin (TauCeti.kostkaNumber lam μ),
            Module.finrank ℚ (A ⟶ B ⟨lam, j⟩) = 1 := fun j ↦ by
          rw [(repHomEquivIntertwiningMap A (B ⟨lam, j⟩)).finrank_eq]
          exact TauCeti.finrank_intertwiningMap_spechtModule_self ℚ lam
        simp [hdim]
      · have _ : ∀ j : Fin (TauCeti.kostkaNumber lam' μ),
            Subsingleton (A ⟶ B ⟨lam', j⟩) := fun j ↦
          (repHomEquivIntertwiningMap A (B ⟨lam', j⟩)).toEquiv.subsingleton_congr.mpr
            (intertwiningMap_spechtModule_eq_zero_of_ne lam lam' hEq)
        simp [hEq, Module.finrank_zero_of_subsingleton]
    simp_rw [hterm]
    simp
  rw [h1, h2, h3, TauCeti.kostkaNumber_twoRow hl lam]

/-- When `lam` is not a two-row partition `(n - j, j)` with `j ≤ l`, its isotypic component
in `V_l` is `⊥`. -/
theorem sliceIsotypic_eq_bot_of_not_twoRow {n l : ℕ} [NeZero n] (hl : 2 * l ≤ n)
    {lam : n.Partition}
    (hnot : ¬ ∃ (j : ℕ) (hj : j ≤ l), lam = Nat.Partition.twoRow n j (by omega)) :
    (sliceIsotypic n l lam).toSubmodule = ⊥ := by
  have _ := natCast_factorial_neZero n
  have hdim : Module.finrank ℂ (sliceIsotypic n l lam).toSubmodule = 0 := by
    rw [sliceIsotypic_def, TauCeti.finrank_spechtIsotypicComponent, spechtMult_sliceRep hl lam,
      ite_eq_right hnot, zero_mul]
  exact Submodule.finrank_eq_zero.mp hdim

/-- Each two-row isotypic component `U_j^{(l)}` (`j ≤ l`) in `V_l` is irreducible and
isomorphic to `TauCeti.spechtModule (R := ℂ) (twoRow n j _)`. -/
theorem isIrreducible_sliceIsotypic_twoRow {n l j : ℕ} [NeZero n] (hl : 2 * l ≤ n)
    (hj : j ≤ l) :
    Representation.IsIrreducible
        (sliceIsotypic n l (Nat.Partition.twoRow n j (by omega))).toRepresentation ∧
      Nonempty ((sliceIsotypic n l (Nat.Partition.twoRow n j (by omega))).toRepresentation.Equiv
        (TauCeti.spechtModule (R := ℂ) (Nat.Partition.twoRow n j (by omega))).ρ) := by
  have _ := natCast_factorial_neZero n
  let μ := Nat.Partition.twoRow n j (by omega)
  have hmult : TauCeti.spechtMult (sliceRep n l) μ = 1 := by
    rw [spechtMult_sliceRep hl μ, ite_eq_left ⟨j, hj, rfl⟩]
  obtain ⟨S, hS_int, hS_irr⟩ :=
    TauCeti.exists_isInternal_spechtIsotypicComponent_copies (sliceRep n l) μ
  let i0 : Fin (TauCeti.spechtMult (sliceRep n l) μ) := ⟨0, by rw [hmult]; exact Nat.zero_lt_one⟩
  have htop : (S i0).toSubmodule = ⊤ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hS_int
    have huniq : ∀ i : Fin (TauCeti.spechtMult (sliceRep n l) μ), i = i0 := fun i ↦ by
      apply Fin.ext
      have hi : (i : ℕ) < 1 := Nat.lt_of_lt_of_eq i.isLt hmult
      omega
    have hsup : ⨆ i, (S i).toSubmodule = (S i0).toSubmodule :=
      le_antisymm (iSup_le fun i ↦ by rw [huniq i]) (le_iSup (fun i ↦ (S i).toSubmodule) i0)
    rw [← hsup, hS_int.2]
  let eTop : (S i0).toRepresentation.Equiv (sliceIsotypic n l μ).toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofTop (S i0).toSubmodule htop
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  obtain ⟨hIrr, ⟨eSp⟩⟩ := hS_irr i0
  exact ⟨Representation.isIrreducible_of_linearEquiv eTop.toLinearEquiv
      (fun g v ↦ eTop.toIntertwiningMap.isIntertwining _ _ g v) hIrr,
    ⟨eTop.symm.trans eSp⟩⟩

/-- Dimension of `U_j^{(l)}` equals `finrank ℚ (spechtModule (R := ℚ) (twoRow n j _))`. -/
theorem finrank_sliceIsotypic_twoRow_eq_specht {n l j : ℕ} [NeZero n] (hl : 2 * l ≤ n)
    (hj : j ≤ l) :
    Module.finrank ℂ (sliceIsotypic n l (Nat.Partition.twoRow n j (by omega))).toSubmodule =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n j (by omega))) := by
  have _ := natCast_factorial_neZero n
  let μ := Nat.Partition.twoRow n j (by omega)
  rw [sliceIsotypic_def, TauCeti.finrank_spechtIsotypicComponent, spechtMult_sliceRep hl μ,
    ite_eq_left ⟨j, hj, rfl⟩, one_mul, TauCeti.finrank_spechtModule_eq_rat ℂ μ]

/-- Internal direct sum decomposition `V_l = ⨁_{i=0}^l U_i^{(l)}`. -/
theorem isInternal_sliceIsotypic_twoRow {n l : ℕ} [NeZero n] (hl : 2 * l ≤ n) :
    DirectSum.IsInternal fun i : Fin (l + 1) ↦
      (sliceIsotypic n l (Nat.Partition.twoRow n i.1 (by omega))).toSubmodule := by
  classical
  have _ := natCast_factorial_neZero n
  have hall := TauCeti.isInternal_spechtIsotypicComponent (sliceRep n l)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hall ⊢
  let f : Fin (l + 1) → n.Partition := fun i ↦ Nat.Partition.twoRow n i.1 (by omega)
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦
    Fin.ext (Nat.Partition.twoRow_inj hEq)
  refine ⟨hall.1.comp hfinj, ?_⟩
  refine le_antisymm le_top ?_
  rw [← hall.2]
  refine iSup_le fun lam ↦ ?_
  by_cases hex : ∃ (j : ℕ) (hj : j ≤ l), lam = Nat.Partition.twoRow n j (by omega)
  · obtain ⟨j, hj, rfl⟩ := hex
    exact le_iSup (fun i : Fin (l + 1) ↦ (sliceIsotypic n l (f i)).toSubmodule)
      ⟨j, Nat.lt_succ_of_le hj⟩
  · rw [show (TauCeti.spechtIsotypicComponent (sliceRep n l) lam).toSubmodule =
      (sliceIsotypic n l lam).toSubmodule from rfl, sliceIsotypic_eq_bot_of_not_twoRow hl hex]
    exact bot_le

private lemma map_inclMap_sliceIsotypic_le {n l l' : ℕ} [NeZero n] (lam : n.Partition) :
    ((sliceIsotypic n l lam).toSubmodule).map (inclMap n l l') ≤
      (sliceIsotypic n l' lam).toSubmodule := by
  have _ := natCast_factorial_neZero n
  rintro _ ⟨v, hv, rfl⟩
  rw [← inclIntertwining_apply, Subrepresentation.mem_toSubmodule]
  change v ∈ sliceIsotypic n l lam at hv
  rw [sliceIsotypic_def, TauCeti.mem_spechtIsotypicComponent_iff] at hv ⊢
  rw [← (inclIntertwining n l l').apply_asAlgebraHom, hv]

/-- For `i ≤ l ≤ k` (`2 * k ≤ n`), `inclMap n l k` maps `U_i^{(l)}` isomorphically onto
`U_i^{(k)}` (`main.tex:271-277`). -/
theorem map_inclMap_sliceIsotypic_twoRow {n i l k : ℕ} [NeZero n]
    (hil : i ≤ l) (hlk : l ≤ k) (hk : 2 * k ≤ n) :
    ((sliceIsotypic n l (Nat.Partition.twoRow n i (by omega))).toSubmodule).map
        (inclMap n l k) =
      (sliceIsotypic n k (Nat.Partition.twoRow n i (by omega))).toSubmodule := by
  let μ := Nat.Partition.twoRow n i (by omega)
  refine Submodule.eq_of_le_of_finrank_eq (map_inclMap_sliceIsotypic_le μ) ?_
  rw [(Submodule.equivMapOfInjective (inclMap n l k) (inclMap_injective hlk hk) _).symm.finrank_eq,
    finrank_sliceIsotypic_twoRow_eq_specht (by omega) hil,
    finrank_sliceIsotypic_twoRow_eq_specht hk (hil.trans hlk)]

/-- Inside `V_k` (`2 * k ≤ n`), the image of `inclMap n l k` (`l ≤ k`) is `⨁_{i=0}^l U_i^{(k)}`
(`main.tex:271-277`). -/
theorem range_inclMap_eq_iSup_sliceIsotypic {n l k : ℕ} [NeZero n] (hlk : l ≤ k)
    (hk : 2 * k ≤ n) :
    LinearMap.range (inclMap n l k) =
      ⨆ i : Fin (l + 1),
        (sliceIsotypic n k (Nat.Partition.twoRow n i.1 (by omega))).toSubmodule := by
  have hVl := isInternal_sliceIsotypic_twoRow (n := n) (l := l) (by omega)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hVl
  rw [← Submodule.map_top (inclMap n l k), ← hVl.2, Submodule.map_iSup]
  refine iSup_congr fun i ↦ ?_
  exact map_inclMap_sliceIsotypic_twoRow (Nat.le_of_lt_succ i.2) hlk hk

/-- For `1 ≤ l ≤ k` (`2 * k ≤ n`), `range (inclMap n (l - 1) k)` and `U_l^{(k)}` are
disjoint submodules of `V_k` (`main.tex:277`). -/
theorem disjoint_range_inclMap_sliceIsotypic {n l k : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hlk : l ≤ k) (hk : 2 * k ≤ n) :
    Disjoint (LinearMap.range (inclMap n (l - 1) k))
      (sliceIsotypic n k (Nat.Partition.twoRow n l (by omega))).toSubmodule := by
  have hVk := isInternal_sliceIsotypic_twoRow (n := n) (l := k) hk
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hVk
  rw [range_inclMap_eq_iSup_sliceIsotypic (by omega) hk]
  have hle : (⨆ i : Fin ((l - 1) + 1),
        (sliceIsotypic n k (Nat.Partition.twoRow n i.1 (by omega))).toSubmodule) ≤
      ⨆ (j : Fin (k + 1)) (_ : j ≠ ⟨l, Nat.lt_succ_of_le hlk⟩),
        (sliceIsotypic n k (Nat.Partition.twoRow n j.1 (by omega))).toSubmodule := by
    refine iSup_le fun i ↦ ?_
    have hi_ne : (⟨i.1, by omega⟩ : Fin (k + 1)) ≠ ⟨l, Nat.lt_succ_of_le hlk⟩ := by
      intro hEq
      have := Fin.mk.inj hEq
      omega
    exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ ⟨l, Nat.lt_succ_of_le hlk⟩) ↦
      (sliceIsotypic n k (Nat.Partition.twoRow n j.1 (by omega))).toSubmodule)
      ⟨i.1, by omega⟩ hi_ne
  exact (hVk.1 ⟨l, Nat.lt_succ_of_le hlk⟩).symm.mono_left hle

theorem sup_range_inclMap_sliceIsotypic {n l k : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hlk : l ≤ k) (hk : 2 * k ≤ n) :
    LinearMap.range (inclMap n (l - 1) k) ⊔
        (sliceIsotypic n k (Nat.Partition.twoRow n l (by omega))).toSubmodule =
      LinearMap.range (inclMap n l k) := by
  rw [range_inclMap_eq_iSup_sliceIsotypic (by omega) hk,
    range_inclMap_eq_iSup_sliceIsotypic hlk hk]
  refine le_antisymm ?_ ?_
  · refine sup_le (iSup_le fun i ↦ le_iSup (fun j : Fin (l + 1) ↦
      (sliceIsotypic n k (Nat.Partition.twoRow n j.1 (by omega))).toSubmodule) ⟨i.1, by omega⟩)
      (le_iSup (fun j : Fin (l + 1) ↦
        (sliceIsotypic n k (Nat.Partition.twoRow n j.1 (by omega))).toSubmodule) ⟨l, by omega⟩)
  · refine iSup_le fun j ↦ ?_
    by_cases hjl : j.1 = l
    · have hj_eq : j = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext hjl
      rw [hj_eq]
      exact le_sup_right
    · refine le_trans ?_ le_sup_left
      exact le_iSup (fun i : Fin ((l - 1) + 1) ↦
        (sliceIsotypic n k (Nat.Partition.twoRow n i.1 (by omega))).toSubmodule)
        ⟨j.1, by omega⟩

/-- Dimension of `U_l^{(k)}` for `1 ≤ l ≤ k`, `2 * k ≤ n` (`main.tex:277`):
`finrank ℂ U_l^{(k)} = C(n, l) - C(n, l - 1)`. -/
theorem finrank_sliceIsotypic_twoRow {n l k : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hlk : l ≤ k) (hk : 2 * k ≤ n) :
    Module.finrank ℂ
        (sliceIsotypic n k (Nat.Partition.twoRow n l (by omega))).toSubmodule =
      n.choose l - n.choose (l - 1) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (inclMap n (l - 1) k))
    (sliceIsotypic n k (Nat.Partition.twoRow n l (by omega))).toSubmodule
  rw [sup_range_inclMap_sliceIsotypic hl1 hlk hk,
    (disjoint_range_inclMap_sliceIsotypic hl1 hlk hk).eq_bot, finrank_bot, add_zero] at hsum
  have hd1 : Module.finrank ℂ (LinearMap.range (inclMap n (l - 1) k)) = n.choose (l - 1) := by
    rw [LinearMap.finrank_range_of_inj (inclMap_injective (by omega) hk), finrank_sliceModule]
  have hd2 : Module.finrank ℂ (LinearMap.range (inclMap n l k)) = n.choose l := by
    rw [LinearMap.finrank_range_of_inj (inclMap_injective hlk hk), finrank_sliceModule]
  rw [hd1, hd2] at hsum
  omega

private noncomputable def downSumIntertwining (n l' l : ℕ) [NeZero n] :
    Representation.IntertwiningMap (sliceRep n l') (sliceRep n l) where
  toLinearMap := downSumMap n l' l
  isIntertwining' σ := LinearMap.ext fun v ↦ downSumMap_equivariant n l' l σ v

/-- For `1 ≤ l` and `2 * l ≤ n`, `ker (downSumMap n l (l - 1)) = U_l^{(l)}`. -/
theorem ker_downSumMap_eq_sliceIsotypic {n l : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hl : 2 * l ≤ n) :
    LinearMap.ker (downSumMap n l (l - 1)) =
      (sliceIsotypic n l (Nat.Partition.twoRow n l hl)).toSubmodule := by
  have _ := natCast_factorial_neZero n
  let μ := Nat.Partition.twoRow n l hl
  have hsub : (sliceIsotypic n l μ).toSubmodule ≤ LinearMap.ker (downSumMap n l (l - 1)) := by
    intro v hv
    rw [LinearMap.mem_ker]
    have hv_iso : downSumMap n l (l - 1) v ∈
        (sliceIsotypic n (l - 1) μ).toSubmodule := by
      change v ∈ sliceIsotypic n l μ at hv
      change downSumMap n l (l - 1) v ∈ sliceIsotypic n (l - 1) μ
      rw [sliceIsotypic_def, TauCeti.mem_spechtIsotypicComponent_iff] at hv ⊢
      change (sliceRep n (l - 1)).asAlgebraHom (TauCeti.spechtBlockIdempotent ℂ μ)
        (downSumIntertwining n l (l - 1) v) = downSumIntertwining n l (l - 1) v
      rw [← (downSumIntertwining n l (l - 1)).apply_asAlgebraHom, hv]
    have hbot : (sliceIsotypic n (l - 1) μ).toSubmodule = ⊥ := by
      apply sliceIsotypic_eq_bot_of_not_twoRow (by omega)
      rintro ⟨j, hj, hEq⟩
      have hj_eq := Nat.Partition.twoRow_inj hEq
      omega
    rw [hbot] at hv_iso
    exact (Submodule.mem_bot ℂ).mp hv_iso
  have hdisj := disjoint_ker_downSumMap_range_inclMap hl1 hl
  have hfin_ge : Module.finrank ℂ (LinearMap.ker (downSumMap n l (l - 1))) ≤
      Module.finrank ℂ (sliceIsotypic n l μ).toSubmodule := by
    have hle := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (downSumMap n l (l - 1))) (LinearMap.range (inclMap n (l - 1) l))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hle
    let supSub : Submodule ℂ (MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :=
      LinearMap.ker (downSumMap n l (l - 1)) ⊔ LinearMap.range (inclMap n (l - 1) l)
    have hle_top : Module.finrank ℂ supSub ≤ n.choose l :=
      (Submodule.finrank_le supSub).trans_eq (finrank_sliceModule n l)
    have hle' : Module.finrank ℂ (LinearMap.ker (downSumMap n l (l - 1))) +
        Module.finrank ℂ (LinearMap.range (inclMap n (l - 1) l)) ≤ n.choose l :=
      hle.symm.trans_le hle_top
    have hd_rng : Module.finrank ℂ (LinearMap.range (inclMap n (l - 1) l)) =
        n.choose (l - 1) := by
      rw [LinearMap.finrank_range_of_inj (inclMap_injective (by omega) hl), finrank_sliceModule]
    have hd_iso : Module.finrank ℂ (sliceIsotypic n l μ).toSubmodule =
        n.choose l - n.choose (l - 1) := finrank_sliceIsotypic_twoRow hl1 le_rfl hl
    rw [hd_rng] at hle'
    rw [hd_iso]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) hfin_ge)).symm

end Papers.arxiv_2501_07269
