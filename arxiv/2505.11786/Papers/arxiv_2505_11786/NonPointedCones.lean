module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.OrderedDualDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Non-Pointed Symmetric Cones

This module classifies all non-pointed `Sym`-invariant cones in `ℕ →₀ ℝ` (`t:non-pointed-cones`),
nonzero `Sym`-invariant subspaces of `ℕ →₀ ℝ` (`p:sym-space`), non-pointed `Sym(n)`-invariant
cones in `Fin n → ℝ` for `n ≥ 2` (`p:non-pointed-local-cones`), and nonzero `Sym(n)`-invariant
subspaces of `Fin n → ℝ` for `n ≥ 2` (`l:sym-space-local`).

## Main declarations

- `onesLocal`, `nonnegConeLocal`, `nonposConeLocal`, `localD1`–`localD5`, `localD2Sub`,
  `localD5Sub`, `local_eq_top_iff_exists_pos_neg_localCoordSum`,
  `localSymInvariant_nonzero_submodule_iff`, `nonPointed_localSymInvariant_cone_iff`,
  `lineal_ne_bot_localSymInvariant_cone_iff`: local non-pointed cones and subspaces (`n ≥ 2`).
- `onesGlobal`, `globalC1`–`globalC4`, `globalC2Sub`, `smul_onesGlobal_mem_of_coordSum_ne_zero`,
  `eq_top_iff_exists_pos_neg_coordSum`, `globalC2Sub_le_of_exists_ne_coords`,
  `symInvariant_nonzero_submodule_iff`, `nonPointed_symInvariant_cone_iff`,
  `lineal_ne_bot_symInvariant_cone_iff`, `isSymEquivFG_of_nonPointed_symInvariant`:
  global non-pointed cones and subspaces.

## Source correspondence

Corresponds to Section 5.1 (`t:non-pointed-cones`, `p:sym-space`, `l:big-cone`, `c:entire-cone`,
`l:subspace`, `p:non-pointed-local-cones`, `l:local-big-cone`, `l:sym-space-local`) of
`Minkowski-Weyl-and-Gordan_arXiv.tex` (`arXiv:2505.11786v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators Pointwise Matrix

/-! ### Shared support, permutation, and halfspace helpers -/

section Helpers

/-- A pointed cone is salient iff its lineality space is `⊥`. -/
lemma salient_iff_lineal_eq_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) : (C : ConvexCone ℝ E).Salient ↔ C.lineal = ⊥ := by
  rw [PointedCone.salient_iff_inter_neg_eq_singleton, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun ⟨_, hu⟩ ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦
    hu x ⟨(PointedCone.mem_lineal.mp hx).1, by simpa using (PointedCone.mem_lineal.mp hx).2⟩,
    fun hb ↦ ⟨⟨C.zero_mem, by simp⟩, fun x ⟨hx, hnx⟩ ↦ ?_⟩⟩
  have hm : x ∈ C.lineal := PointedCone.mem_lineal.mpr ⟨hx, by simpa using hnx⟩
  rwa [hb, Submodule.mem_bot] at hm

private lemma not_salient_of_mem_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : PointedCone ℝ E} {u : E} (hu : u ∈ D) (hnu : -u ∈ D) (hunz : u ≠ 0) :
    ¬ (D : ConvexCone ℝ E).Salient := fun h ↦ hunz <| by
  have hm : u ∈ D.lineal := PointedCone.mem_lineal.mpr ⟨hu, hnu⟩
  rwa [(salient_iff_lineal_eq_bot D).mp h, Submodule.mem_bot] at hm

private lemma finsupp_eq_sum_single_real (u : ℕ →₀ ℝ) :
    u = ∑ i ∈ u.support, u i • Finsupp.single i (1 : ℝ) := by
  conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Any `u : ℕ →₀ α` vanishes at indices `≥ u.support.sup Nat.succ`. -/
lemma finsupp_vanish_of_sup_le {α : Type*} [Zero α] {u : ℕ →₀ α} {N : ℕ}
    (hN : u.support.sup Nat.succ ≤ N) (j : ℕ) (hj : N ≤ j) : u j = 0 := by
  by_contra hnz
  have hle : j + 1 ≤ u.support.sup Nat.succ := Finset.le_sup (Finsupp.mem_support_iff.mpr hnz)
  omega

private lemma embedFinLinear_truncFinsupp_of_vanish {N : ℕ} {u : ℕ →₀ ℝ}
    (hu : ∀ j, N ≤ j → u j = 0) : embedFinLinear N (truncFinsupp N u) = u := by
  ext j; by_cases hj : j < N
  · rw [embedFinLinear_apply_lt _ hj, truncFinsupp_apply]
  · rw [embedFinLinear_apply_ge _ (not_lt.mp hj), hu j (not_lt.mp hj)]

/-- Invariance of the conic hull of an additive monoid image under equivariant linear maps. -/
lemma cone_hull_map_invariant {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
    (i : G →+ V) (M : AddSubmonoid G) (fV : V →ₗ[ℝ] V) (fG : G →+ G)
    (hcomm : ∀ g, fV (i g) = i (fG g)) (hM : ∀ g ∈ M, fG g ∈ M)
    {x : V} (hx : x ∈ PointedCone.hull ℝ (i '' (M : Set G))) :
    fV x ∈ PointedCone.hull ℝ (i '' (M : Set G)) := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨u, hu, rfl⟩; rw [hcomm]; exact PointedCone.subset_hull ⟨fG u, hM u hu, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have h : fV ((c : ℝ) • a) = (c : ℝ) • fV a := map_smul _ (c : ℝ) a
    change fV ((c : ℝ) • a) ∈ _; rw [h]; exact PointedCone.smul_mem _ c.2 ha

/-- Every transposition on `ℕ` belongs to `Equiv.Perm.finitary ℕ`. -/
lemma swapPerm_mem_finitary (j k : ℕ) : Equiv.swap j k ∈ Equiv.Perm.finitary ℕ := by
  rw [Equiv.Perm.mem_finitary]
  refine ((Set.finite_singleton j).union (Set.finite_singleton k)).subset fun i hi ↦ ?_
  by_contra h; simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
  exact hi (by simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def,
    Equiv.swap_apply_of_ne_of_ne h.1 h.2])

/-- Existence of a permutation in `Equiv.Perm (Fin n)` mapping an ordered distinct pair `(a, b)`
to `(c, d)`. -/
lemma exists_local_pair_map {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin n), σ a = c ∧ σ b = d := by
  let f : Fin 2 ↪ Fin n := ⟨![a, b], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let g : Fin 2 ↪ Fin n := ⟨![c, d], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  exact ⟨σ, hσ 0, hσ 1⟩

/-- Coordinate evaluation helper for the first two standard basis vectors in `Fin n → α`. -/
lemma pair_single_eval {α : Type*} [Ring α] {n : ℕ} (hn : 2 ≤ n)
    (e0 e1 : Fin n → α) (he0 : e0 = Pi.single ⟨0, by omega⟩ 1)
    (he1 : e1 = Pi.single ⟨1, by omega⟩ 1) :
    e0 ⟨0, by omega⟩ = 1 ∧ e0 ⟨1, by omega⟩ = 0 ∧
      e1 ⟨0, by omega⟩ = 0 ∧ e1 ⟨1, by omega⟩ = 1 := by
  classical subst he0 he1
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact ⟨Pi.single_eq_same _ _, Pi.single_eq_of_ne h01.symm _,
    Pi.single_eq_of_ne h01 _, Pi.single_eq_same _ _⟩

private lemma localCoordSum_single {n : ℕ} (i : Fin n) (a : ℝ) :
    localCoordSum n (Pi.single i a) = a := by classical rw [localCoordSum_apply]; simp

private lemma isLocalSym_of_cs {n : ℕ} (P : ℝ → Prop) {S : Set (Fin n → ℝ)}
    (h : ∀ u, u ∈ S ↔ P (localCoordSum n u)) : IsLocalSymInvariant S := by
  rw [isLocalSymInvariant_def]; intro σ u hu; rw [h, localCoordSum_localSymAct]; exact (h u).mp hu
private lemma isSym_of_cs (P : ℝ → Prop) {S : Set (ℕ →₀ ℝ)}
    (h : ∀ u, u ∈ S ↔ P (coordSum u)) : IsSymInvariant S := by
  rw [isSymInvariant_def]; intro σ u hu; rw [h, coordSum_symAct]; exact (h u).mp hu

/-- Pairwise distinctness of four `SetLike` elements via two separating witnesses. -/
lemma pairwise_four_of_sep {α C : Type*} [SetLike C α] {A₁ A₂ A₃ A₄ : C}
    {a b : α} (ha1 : a ∈ A₁) (hb1 : b ∈ A₁) (ha3 : a ∈ A₃) (ha2 : a ∉ A₂) (ha4 : a ∉ A₄)
    (hb4 : b ∈ A₄) (hb2 : b ∉ A₂) (hb3 : b ∉ A₃) : List.Pairwise (· ≠ ·) [A₁, A₂, A₃, A₄] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  exact ⟨⟨fun h ↦ ha2 (h ▸ ha1), fun h ↦ hb3 (h ▸ hb1), fun h ↦ ha4 (h ▸ ha1)⟩,
    ⟨fun h ↦ ha2 (h ▸ ha3), fun h ↦ hb2 (h ▸ hb4)⟩, fun h ↦ ha4 (h ▸ ha3)⟩

/-- Pairwise distinctness of five `SetLike` elements via four separating witnesses. -/
lemma pairwise_five_of_sep {α C : Type*} [SetLike C α] {A₁ A₂ A₃ A₄ A₅ : C}
    {a b d o : α} (ha1 : a ∈ A₁) (hb1 : b ∈ A₁) (ha3 : a ∈ A₃) (ha2 : a ∉ A₂)
    (ha4 : a ∉ A₄) (ha5 : a ∉ A₅) (hb4 : b ∈ A₄) (hb2 : b ∉ A₂) (hb3 : b ∉ A₃)
    (hd2 : d ∈ A₂) (hd5 : d ∉ A₅) (ho5 : o ∈ A₅) (ho4 : o ∉ A₄) :
    List.Pairwise (· ≠ ·) [A₁, A₂, A₃, A₄, A₅] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  exact ⟨⟨fun h ↦ ha2 (h ▸ ha1), fun h ↦ hb3 (h ▸ hb1), fun h ↦ ha4 (h ▸ ha1),
      fun h ↦ ha5 (h ▸ ha1)⟩,
    ⟨fun h ↦ ha2 (h ▸ ha3), fun h ↦ hb2 (h ▸ hb4), fun h ↦ hd5 (h ▸ hd2)⟩,
    ⟨fun h ↦ ha4 (h ▸ ha3), fun h ↦ ha5 (h ▸ ha3)⟩, fun h ↦ ho4 (h ▸ ho5)⟩

private def nonnegHalfspaceCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : PointedCone ℝ E where
  carrier := {u | 0 ≤ φ u}; zero_mem' := by simp
  add_mem' hx hy := by change 0 ≤ φ _; rw [map_add]; exact add_nonneg hx hy
  smul_mem' c _ hx := by
    change 0 ≤ φ ((c : ℝ) • _); rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hx
private def nonposHalfspaceCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : PointedCone ℝ E := nonnegHalfspaceCone (-φ)

private lemma cone_nonneg_ker_eq_sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) (P : PointedCone ℝ E) (K : Submodule ℝ E) (hK : K = LinearMap.ker φ)
    (e : E) (heP : e ∈ P) (hφe : φ e = 1) (hP_nn : ∀ u ∈ P, 0 ≤ φ u) :
    nonnegHalfspaceCone φ = P ⊔ PointedCone.ofSubmodule K := by
  subst hK; refine le_antisymm (fun u hu ↦ ?_) (sup_le hP_nn fun u hu ↦ ?_)
  · change 0 ≤ φ u at hu; rw [Submodule.mem_sup]
    refine ⟨φ u • e, PointedCone.smul_mem _ hu heP, u - φ u • e, ?_, add_sub_cancel _ _⟩
    rw [PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker]; simp [hφe]
  · rw [PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker] at hu; change 0 ≤ φ u; rw [hu]
private lemma cone_nonpos_ker_eq_sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) (P : PointedCone ℝ E) (K : Submodule ℝ E) (hK : K = LinearMap.ker φ)
    (e : E) (heP : e ∈ P) (hφe : φ e = -1) (hP_np : ∀ u ∈ P, φ u ≤ 0) :
    nonposHalfspaceCone φ = P ⊔ PointedCone.ofSubmodule K :=
  cone_nonneg_ker_eq_sup (-φ) P K (by rw [hK]; ext; simp) e heP (by simp [hφe])
    (fun u hu ↦ by simp [hP_np u hu])

private lemma mem_cone_of_ker_le_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} {φ : E →ₗ[ℝ] ℝ} (hK : PointedCone.ofSubmodule (LinearMap.ker φ) ≤ C)
    {u e : E} (hu : u ∈ C) (hupos : 0 < φ u) (hφe : φ e = 1) : e ∈ C :=
  (C.smul_mem_iff hupos).mp <| by
    rw [show φ u • e = u + (φ u • e - u) by abel]
    exact C.add_mem hu (hK (PointedCone.mem_ofSubmodule_iff.mpr
      (LinearMap.mem_ker.mpr (by simp [hφe]))))
private lemma cone_ker_four_way {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} {φ : E →ₗ[ℝ] ℝ} (hK : PointedCone.ofSubmodule (LinearMap.ker φ) ≤ C)
    (e : E) (hφe : φ e = 1) (hboth : (∃ u ∈ C, 0 < φ u) → (∃ v ∈ C, φ v < 0) → C = ⊤)
    (hpos_le : e ∈ C → nonnegHalfspaceCone φ ≤ C)
    (hneg_le : -e ∈ C → nonposHalfspaceCone φ ≤ C) :
    C = ⊤ ∨ C = PointedCone.ofSubmodule (LinearMap.ker φ) ∨
      C = nonnegHalfspaceCone φ ∨ C = nonposHalfspaceCone φ := by
  by_cases hpos : ∃ u ∈ C, 0 < φ u <;> by_cases hneg : ∃ v ∈ C, φ v < 0
  · exact Or.inl (hboth hpos hneg)
  · push Not at hneg; rcases hpos with ⟨u, hu, hupos⟩
    exact Or.inr <| Or.inr <| Or.inl <|
      le_antisymm (fun x hx ↦ hneg x hx) (hpos_le (mem_cone_of_ker_le_of_pos hK hu hupos hφe))
  · push Not at hpos; rcases hneg with ⟨v, hv, hvneg⟩
    refine Or.inr <| Or.inr <| Or.inr <| le_antisymm (fun x hx ↦ by
      change 0 ≤ (-φ) x; simp [hpos x hx]) (hneg_le (mem_cone_of_ker_le_of_pos (φ := -φ)
      (fun x hx ↦ hK (by simpa [PointedCone.mem_ofSubmodule_iff] using hx))
      hv (by simp [hvneg]) (by simp [hφe])))
  · push Not at hpos hneg
    exact Or.inr <| Or.inl <| le_antisymm (fun x hx ↦ PointedCone.mem_ofSubmodule_iff.mpr
      (LinearMap.mem_ker.mpr (le_antisymm (hpos x hx) (hneg x hx)))) hK

private lemma hull_symOrbit_signed_single_zero_eq (s : ℝ) (hs : s = 1 ∨ s = -1) :
    PointedCone.hull ℝ (symOrbit ({s • Finsupp.single 0 (1 : ℝ)} : Set (ℕ →₀ ℝ))) =
      if s = 1 then nonnegConeGlobal else nonposConeGlobal := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hy ↦ ?_) fun u hu ↦ ?_
  · rcases mem_symOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩
    rw [map_smul, symAct_single]
    rcases hs with rfl | rfl
    · simp only [↓reduceIte, one_smul, SetLike.mem_coe, mem_nonnegConeGlobal_iff,
        Finsupp.single_apply]
      exact fun _ ↦ by split_ifs <;> norm_num
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, SetLike.mem_coe,
        mem_nonposConeGlobal_iff, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      exact fun _ ↦ by split_ifs <;> norm_num
  · rw [finsupp_eq_sum_single_real u]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    let σ : Equiv.Perm.finitary ℕ := ⟨Equiv.swap 0 i, swapPerm_mem_finitary 0 i⟩
    have hmem : s • Finsupp.single i (1 : ℝ) ∈ PointedCone.hull ℝ _ := PointedCone.subset_hull
      (mem_symOrbit_iff.mpr ⟨σ, s • Finsupp.single 0 1, Set.mem_singleton _, by
        rw [map_smul, symAct_single]; simp [σ]⟩)
    rcases hs with rfl | rfl
    · simp only [↓reduceIte] at hu ⊢
      exact PointedCone.smul_mem _ ((mem_nonnegConeGlobal_iff.mp hu) i) (by simpa using hmem)
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hu
      rw [show u i • Finsupp.single i (1 : ℝ) = (-u i) • ((-1 : ℝ) • Finsupp.single i 1) by
        rw [smul_smul]; ring_nf]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr ((mem_nonposConeGlobal_iff.mp hu) i)) hmem

private lemma localSupportSize_lt_of_zero_at {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ)
    (i₀ : Fin n) (hi₀ : w i₀ = 0) : localSupportSize w < n := by
  classical rw [localSupportSize_def]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) ⊆ Finset.univ.erase i₀ := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rintro rfl; exact hi hi₀
  exact (Finset.card_le_card hsub).trans_lt
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)

private lemma symOrbit_union (A B : Set (ℕ →₀ ℝ)) : PointedCone.hull ℝ (symOrbit (A ∪ B)) =
    PointedCone.hull ℝ (symOrbit A) ⊔ PointedCone.hull ℝ (symOrbit B) := by
  rw [show symOrbit (A ∪ B) = symOrbit A ∪ symOrbit B by
    ext y; simp only [mem_symOrbit_iff, Set.mem_union]; aesop]; exact Submodule.span_union _ _

end Helpers

/-! ### Local non-pointed cones and subspaces -/

section LocalCones

/-- The all-ones vector `(1, ..., 1)` in `Fin n → ℝ`. -/
def onesLocal (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
lemma onesLocal_def (n : ℕ) : onesLocal n = fun _ : Fin n ↦ 1 := by rfl
@[simp] lemma onesLocal_apply (n : ℕ) (i : Fin n) : onesLocal n i = 1 := by rfl
@[simp] lemma localCoordSum_onesLocal (n : ℕ) : localCoordSum n (onesLocal n) = n := by
  simp [localCoordSum_apply]

/-- The local nonnegative orthant cone `ℝ^n_{≥ 0}` in `Fin n → ℝ`. -/
def nonnegConeLocal (n : ℕ) : PointedCone ℝ (Fin n → ℝ) where
  carrier := {u | ∀ i : Fin n, 0 ≤ u i}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonneg (hx i) (hy i); smul_mem' c _ hx i := mul_nonneg c.2 (hx i)
@[simp] lemma mem_nonnegConeLocal_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ nonnegConeLocal n ↔ ∀ i : Fin n, 0 ≤ u i := by rfl

/-- The local nonpositive orthant cone `ℝ^n_{≤ 0}` in `Fin n → ℝ`. -/
def nonposConeLocal (n : ℕ) : PointedCone ℝ (Fin n → ℝ) where
  carrier := {u | ∀ i : Fin n, u i ≤ 0}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonpos (hx i) (hy i)
  smul_mem' c _ hx i := mul_nonpos_of_nonneg_of_nonpos c.2 (hx i)
@[simp] lemma mem_nonposConeLocal_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ nonposConeLocal n ↔ ∀ i : Fin n, u i ≤ 0 := by rfl

/-- The ambient space `Fin n → ℝ` as a pointed cone (`D_1`). -/
def localD1 (n : ℕ) : PointedCone ℝ (Fin n → ℝ) := ⊤
lemma localD1_def (n : ℕ) : localD1 n = (⊤ : PointedCone ℝ (Fin n → ℝ)) := by rfl
lemma mem_localD1 {n : ℕ} {u : Fin n → ℝ} : u ∈ localD1 n := by rw [localD1_def]; trivial

/-- The hyperplane `{u : Fin n → ℝ | localCoordSum n u = 0}` as a subspace. -/
def localD2Sub (n : ℕ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (localCoordSum n)
lemma localD2Sub_def (n : ℕ) : localD2Sub n = LinearMap.ker (localCoordSum n) := by rfl
@[simp] lemma mem_localD2Sub_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD2Sub n ↔ localCoordSum n u = 0 := by rw [localD2Sub_def, LinearMap.mem_ker]

/-- The cone `D_2 = {u : Fin n → ℝ | localCoordSum n u = 0}`. -/
def localD2 (n : ℕ) : PointedCone ℝ (Fin n → ℝ) := localD2Sub n
lemma localD2_def (n : ℕ) : localD2 n = (localD2Sub n : PointedCone ℝ (Fin n → ℝ)) := by rfl
@[simp] lemma mem_localD2_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD2 n ↔ localCoordSum n u = 0 := by
  rw [localD2_def, PointedCone.mem_ofSubmodule_iff, mem_localD2Sub_iff]

/-- The halfspace cone `D_3 = {u : Fin n → ℝ | 0 ≤ localCoordSum n u}`. -/
def localD3 (n : ℕ) : PointedCone ℝ (Fin n → ℝ) := nonnegHalfspaceCone (localCoordSum n)
@[simp] lemma mem_localD3_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD3 n ↔ 0 ≤ localCoordSum n u := by rfl

/-- The halfspace cone `D_4 = {u : Fin n → ℝ | localCoordSum n u ≤ 0}`. -/
def localD4 (n : ℕ) : PointedCone ℝ (Fin n → ℝ) := nonposHalfspaceCone (localCoordSum n)
@[simp] lemma mem_localD4_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD4 n ↔ localCoordSum n u ≤ 0 := neg_nonneg

/-- The diagonal line `D_5 = ℝ · onesLocal n` as a subspace of `Fin n → ℝ`. -/
def localD5Sub (n : ℕ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesLocal n}
lemma localD5Sub_def (n : ℕ) : localD5Sub n = Submodule.span ℝ {onesLocal n} := by rfl
lemma mem_localD5Sub_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD5Sub n ↔ ∃ a : ℝ, a • onesLocal n = u := by
  rw [localD5Sub_def, Submodule.mem_span_singleton]
lemma mem_localD5Sub_iff_forall_eq {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD5Sub n ↔ ∀ i j : Fin n, u i = u j := by
  rw [mem_localD5Sub_iff]; refine ⟨by rintro ⟨a, rfl⟩ i j; simp, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  · exact ⟨u ⟨0, hn⟩, funext fun i ↦ by simpa using h ⟨0, hn⟩ i⟩

/-- The cone `D_5 = ℝ · onesLocal n` in `Fin n → ℝ`. -/
def localD5 (n : ℕ) : PointedCone ℝ (Fin n → ℝ) := localD5Sub n
lemma localD5_def (n : ℕ) : localD5 n = (localD5Sub n : PointedCone ℝ (Fin n → ℝ)) := by rfl
lemma mem_localD5_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ localD5 n ↔ ∃ a : ℝ, a • onesLocal n = u := by
  rw [localD5_def, PointedCone.mem_ofSubmodule_iff, mem_localD5Sub_iff]

lemma localSymInvariant_localD1 (n : ℕ) : IsLocalSymInvariant (localD1 n : Set (Fin n → ℝ)) :=
  isLocalSym_of_cs (fun _ ↦ True) fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_localD1⟩
lemma localSymInvariant_localD2Sub (n : ℕ) :
    IsLocalSymInvariant (localD2Sub n : Set (Fin n → ℝ)) :=
  isLocalSym_of_cs (· = 0) fun _ ↦ mem_localD2Sub_iff
lemma localSymInvariant_localD2 (n : ℕ) : IsLocalSymInvariant (localD2 n : Set (Fin n → ℝ)) :=
  isLocalSym_of_cs (· = 0) fun _ ↦ mem_localD2_iff
lemma localSymInvariant_localD3 (n : ℕ) : IsLocalSymInvariant (localD3 n : Set (Fin n → ℝ)) :=
  isLocalSym_of_cs (0 ≤ ·) fun _ ↦ mem_localD3_iff
lemma localSymInvariant_localD4 (n : ℕ) : IsLocalSymInvariant (localD4 n : Set (Fin n → ℝ)) :=
  isLocalSym_of_cs (· ≤ 0) fun _ ↦ mem_localD4_iff
lemma localSymInvariant_localD5Sub (n : ℕ) :
    IsLocalSymInvariant (localD5Sub n : Set (Fin n → ℝ)) := by
  rw [isLocalSymInvariant_def]; intro _ _ hu; rcases mem_localD5Sub_iff.mp hu with ⟨a, rfl⟩
  exact mem_localD5Sub_iff.mpr ⟨a, funext fun i ↦ by simp [localSymAct_apply]⟩
lemma localSymInvariant_localD5 (n : ℕ) : IsLocalSymInvariant (localD5 n : Set (Fin n → ℝ)) := by
  rw [isLocalSymInvariant_def]; intro _ _ hu; rcases mem_localD5_iff.mp hu with ⟨a, rfl⟩
  exact mem_localD5_iff.mpr ⟨a, funext fun i ↦ by simp [localSymAct_apply]⟩

/-- Alternative description of `localD2Sub n` for `n ≥ 2` as `ℝ · Sym(n)(e_0 - e_1)`. -/
theorem localD2Sub_eq_span_localSymOrbit {n : ℕ} (hn : 2 ≤ n) :
    localD2Sub n = Submodule.span ℝ (localSymOrbit
      ({Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
        Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)} : Set (Fin n → ℝ))) := by
  classical let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr fun _ hy ↦ ?_)
  · have hdec : u = localCoordSum n u • e0 + ∑ i : Fin n, u i • (Pi.single i 1 - e0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, localCoordSum_apply]
      rw [show (∑ i : Fin n, u i • Pi.single i (1 : ℝ)) = u by
        ext j; simp [Finset.sum_apply, Pi.single_apply], add_sub_cancel]
    rw [hdec, mem_localD2Sub_iff.mp hu, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [e0]
    · obtain ⟨σ, hσ0, hσ1⟩ := exists_local_pair_map
        (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]) (Ne.symm hi)
      rw [show Pi.single i (1 : ℝ) - e0 = -(localSymAct n σ (e0 - e1)) by
        rw [map_sub, localSymAct_single, localSymAct_single, hσ0, hσ1, neg_sub]]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span
        (mem_localSymOrbit_iff.mpr ⟨σ, _, rfl, rfl⟩)))
  · rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩; simp [localCoordSum_single]

/-- Alternative description of `localD2 n` for `n ≥ 2` as `ℝ · Sym(n)(e_0 - e_1)`. -/
theorem localD2_eq_span_localSymOrbit {n : ℕ} (hn : 2 ≤ n) :
    localD2 n = PointedCone.ofSubmodule (Submodule.span ℝ (localSymOrbit
      ({Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
        Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)} : Set (Fin n → ℝ)))) := by
  rw [localD2_def, localD2Sub_eq_span_localSymOrbit hn]

/-- Alternative description of `localD3 n` for `n ≥ 1` as `nonnegConeLocal n ⊔ localD2 n`. -/
theorem localD3_eq_sup {n : ℕ} (hn : 1 ≤ n) : localD3 n = nonnegConeLocal n ⊔ localD2 n := by
  classical
  exact (cone_nonneg_ker_eq_sup (localCoordSum n) (nonnegConeLocal n) (localD2Sub n)
    (localD2Sub_def n) (Pi.single ⟨0, hn⟩ 1)
    (fun i ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num)
    (localCoordSum_single ⟨0, hn⟩ 1) fun u hu ↦ by
      rw [localCoordSum_apply]; exact Finset.sum_nonneg fun i _ ↦ hu i).trans
    (by rw [localD2_def])

/-- Alternative description of `localD4 n` for `n ≥ 1` as `nonposConeLocal n ⊔ localD2 n`. -/
theorem localD4_eq_sup {n : ℕ} (hn : 1 ≤ n) : localD4 n = nonposConeLocal n ⊔ localD2 n := by
  classical
  exact (cone_nonpos_ker_eq_sup (localCoordSum n) (nonposConeLocal n) (localD2Sub n)
    (localD2Sub_def n) (-Pi.single ⟨0, hn⟩ 1)
    (fun i ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num)
    (by simp [localCoordSum_single]) fun u hu ↦ by
      rw [localCoordSum_apply]; exact Finset.sum_nonpos fun i _ ↦ hu i).trans
    (by rw [localD2_def])

/-- For `n ≥ 2`, the three nonzero `Sym(n)`-invariant subspaces `⊤`, `localD2Sub n`, and
`localD5Sub n` are pairwise distinct and nonzero. -/
theorem localSubspaces_pairwise_ne {n : ℕ} (hn : 2 ≤ n) :
    List.Pairwise (· ≠ ·) [(⊤ : Submodule ℝ (Fin n → ℝ)), localD2Sub n, localD5Sub n, ⊥] := by
  classical
  let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1; let e1 : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
  obtain ⟨he0_0, he0_1, he1_0, he1_1⟩ := pair_single_eval (α := ℝ) hn e0 e1 rfl rfl
  have hnot5 : ∀ v : Fin n → ℝ, v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ → v ∉ localD5Sub n :=
    fun v hne h ↦ hne (mem_localD5Sub_iff_forall_eq.mp h _ _)
  have hbot {v : Fin n → ℝ} (hv : v ⟨0, by omega⟩ ≠ 0) {L : Submodule ℝ (Fin n → ℝ)}
      (hvL : v ∈ L) : L ≠ ⊥ := fun h ↦
    hv (congr_fun ((Submodule.mem_bot ℝ).mp (h ▸ hvL : v ∈ ⊥)) ⟨0, by omega⟩)
  have hd2 : e0 - e1 ∈ localD2Sub n := by simp [e0, e1, localCoordSum_single]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ hnot5 e0 (by rw [he0_0, he0_1]; norm_num) (h ▸ Submodule.mem_top),
      hbot (v := e0) (by rw [he0_0]; norm_num) Submodule.mem_top⟩,
    ⟨fun h ↦ hnot5 (e0 - e1) (by
        rw [Pi.sub_apply, Pi.sub_apply, he0_0, he0_1, he1_0, he1_1]
        norm_num) (h ▸ hd2),
      hbot (v := e0 - e1) (by rw [Pi.sub_apply, he0_0, he1_0]; norm_num) hd2⟩,
    hbot (v := onesLocal n) (by simp) (by rw [localD5Sub_def]; exact Submodule.subset_span rfl)⟩
  have hm := mem_localD2Sub_iff.mp (h ▸ Submodule.mem_top : e0 ∈ localD2Sub n)
  simp [e0, localCoordSum_single] at hm

/-- For `n ≥ 2`, the five local cones `localD1 n`, ..., `localD5 n` are pairwise distinct. -/
theorem localCones_pairwise_ne {n : ℕ} (hn : 2 ≤ n) :
    List.Pairwise (· ≠ ·) [localD1 n, localD2 n, localD3 n, localD4 n, localD5 n] := by
  classical
  let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1; let e1 : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
  obtain ⟨he0_0, he0_1, he1_0, he1_1⟩ := pair_single_eval (α := ℝ) hn e0 e1 rfl rfl
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnot5 : ∀ v : Fin n → ℝ, v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ → v ∉ localD5 n := fun v hne h ↦
    hne (mem_localD5Sub_iff_forall_eq.mp (PointedCone.mem_ofSubmodule_iff.mp h) _ _)
  refine pairwise_five_of_sep (a := e0) (b := -e0) (d := e0 - e1) (o := onesLocal n)
    mem_localD1 mem_localD1 (by simp [e0, localCoordSum_single])
    (by simp [e0, localCoordSum_single]) (by simp [e0, localCoordSum_single])
    (hnot5 _ (by rw [he0_0, he0_1]; norm_num)) (by simp [e0, localCoordSum_single])
    (by simp [e0, localCoordSum_single]) (by simp [e0, localCoordSum_single])
    (by simp [e0, e1, localCoordSum_single])
    (hnot5 _ (by rw [Pi.sub_apply, Pi.sub_apply, he0_0, he0_1, he1_0, he1_1]; norm_num))
    (by rw [localD5_def, PointedCone.mem_ofSubmodule_iff]; exact Submodule.subset_span rfl)
    (by rw [mem_localD4_iff, localCoordSum_onesLocal]; linarith)

private def onesPrefixLocal (n m : ℕ) : Fin n → ℝ := fun i ↦ if (i : ℕ) < m then 1 else 0
private lemma smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero {n : ℕ}
    {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : IsLocalSymInvariant (C_n : Set (Fin n → ℝ)))
    {w : Fin n → ℝ} (hw : w ∈ C_n) (hsum : localCoordSum n w ≠ 0)
    {m : ℕ} (hm_supp : localSupportSize w ≤ m) (hmn : m ≤ n) :
    (if 0 < localCoordSum n w then (1 : ℝ) else -1) • onesPrefixLocal n m ∈ C_n := by
  classical let suppSet := Finset.univ.filter fun i : Fin n ↦ w i ≠ 0
  have hs_le : suppSet.card ≤ m := by simpa [localSupportSize_def, suppSet] using hm_supp
  have hm_pos : 0 < m := lt_of_lt_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    fun hemp ↦ hsum (by
      rw [localCoordSum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_contra hnz; exact Finset.notMem_empty i (hemp ▸ by simp [suppSet, hnz])))) hs_le
  let s := suppSet.card; let e := suppSet.equivFin.symm
  let f : Fin s ↪ Fin n := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let g : Fin s ↪ Fin n := ⟨fun i ↦ ⟨(i : ℕ), lt_of_lt_of_le (lt_of_lt_of_le i.isLt hs_le) hmn⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let v := localSymAct n σ w; have hv_supp : ∀ j : Fin n, m ≤ (j : ℕ) → v j = 0 := fun j hj ↦ by
    by_contra hjnz; have hpre : σ.symm j ∈ suppSet := by
      simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [v, localSymAct_apply] using hjnz
    let i := e.symm ⟨σ.symm j, hpre⟩
    have h1 : σ (f i) = j := by
      rw [show f i = σ.symm j from congrArg Subtype.val (e.apply_symm_apply ⟨σ.symm j, hpre⟩),
        Equiv.apply_symm_apply]
    have hval := congrArg Fin.val (h1.symm.trans (hσ i))
    have hilt : (i : ℕ) < s := i.isLt; have hgi : (g i : ℕ) = (i : ℕ) := rfl; omega
  let T : Fin n → ℝ := ∑ π : Equiv.Perm (Fin m), localSymAct n (embedPermPad hmn π) v
  have hT_mem : T ∈ C_n := Submodule.sum_mem _ fun π _ ↦
    hC.localSymAct_mem (embedPermPad hmn π) (hC.localSymAct_mem σ hw)
  have hT_inv (τ : Equiv.Perm (Fin m)) : localSymAct n (embedPermPad hmn τ) T = T := by
    rw [map_sum]; simp_rw [← localSymAct_mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
  let c : ℝ := T ⟨0, lt_of_lt_of_le hm_pos hmn⟩
  have hT_eq : T = c • onesPrefixLocal n m := by
    ext j; rw [Pi.smul_apply, smul_eq_mul, onesPrefixLocal]; by_cases hj : (j : ℕ) < m
    · simp only [hj, ↓reduceIte, mul_one]; let τ := Equiv.swap (⟨0, hm_pos⟩ : Fin m) ⟨j, hj⟩
      have h0 : (embedPermPad hmn τ).symm j = ⟨0, lt_of_lt_of_le hm_pos hmn⟩ := by
        rw [Equiv.symm_apply_eq, embedPermPad_apply_lt hmn τ hm_pos]; ext; simp [τ]
      exact (congr_fun (hT_inv τ) j).symm.trans (by rw [localSymAct_apply, h0])
    · simp only [hj, ↓reduceIte, mul_zero]; dsimp only [T]; rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun π _ ↦ ?_; rw [localSymAct_apply]
      have hsymm : (embedPermPad hmn π).symm j = j := by
        rw [Equiv.symm_apply_eq]; exact (embedPermPad_apply_ge hmn π (not_lt.mp hj)).symm
      rw [hsymm, hv_supp j (not_lt.mp hj)]
  have hsum_pref : localCoordSum n (onesPrefixLocal n m) = m := by
    rw [localCoordSum_apply, show (∑ i : Fin n, onesPrefixLocal n m i) =
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card : ℝ) by simp [onesPrefixLocal]]
    congr 1; conv_rhs => rw [← Finset.card_range m]
    exact Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hmn⟩,
        by simp [Finset.mem_range.mp hk], rfl⟩
  have hcoord : c * (m : ℝ) = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * localCoordSum n w := by
    have h1 : localCoordSum n T = c * (m : ℝ) := by rw [hT_eq, map_smul, smul_eq_mul, hsum_pref]
    have h2 : localCoordSum n T = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * localCoordSum n w :=
      by dsimp only [T, v]; rw [map_sum]; simp [localCoordSum_localSymAct]
    linarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hcardR : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) := Nat.cast_pos.mpr Fintype.card_pos
  split_ifs with hpos
  · have hc_pos : 0 < c := by nlinarith
    rw [show (1 : ℝ) • onesPrefixLocal n m = c⁻¹ • T by
      rw [one_smul, hT_eq, inv_smul_smul₀ hc_pos.ne']]
    exact PointedCone.smul_mem _ (inv_nonneg.mpr hc_pos.le) hT_mem
  · have hneg : localCoordSum n w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsum
    have hc_neg : c < 0 := by nlinarith
    rw [show (-1 : ℝ) • onesPrefixLocal n m = (-c)⁻¹ • T by
      rw [hT_eq, smul_smul]; ext j; simp [hc_neg.ne]]
    exact PointedCone.smul_mem _ (inv_nonneg.mpr (neg_pos.mpr hc_neg).le) hT_mem

private lemma signedConeLocal_le_of_single_mem {n : ℕ} {C_n : PointedCone ℝ (Fin n → ℝ)}
    (hC : IsLocalSymInvariant (C_n : Set (Fin n → ℝ))) {i0 : Fin n} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (he0 : s • Pi.single i0 (1 : ℝ) ∈ C_n) :
    (if s = 1 then nonnegConeLocal n else nonposConeLocal n) ≤ C_n := by
  classical intro x hx; rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hmem : s • Pi.single i (1 : ℝ) ∈ C_n := by
    simpa [map_smul, localSymAct_single] using hC.localSymAct_mem (Equiv.swap i0 i) he0
  rcases hs with rfl | rfl
  · simp only [↓reduceIte] at hx ⊢
    rw [one_smul] at hmem; exact PointedCone.smul_mem _ (hx i) hmem
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hx ⊢
    rw [show x i • Pi.single i (1 : ℝ) = (-x i) • ((-1 : ℝ) • Pi.single i 1) by
      rw [smul_smul]; ring_nf]
    exact PointedCone.smul_mem _ (neg_nonneg.mpr (hx i)) hmem

/-- Lemma (`l:local-big-cone`): for `n ≥ 2`, a `Sym(n)`-invariant cone `C_n` equals `⊤` iff it
contains elements `u, v` with `localSupportSize u < n`, `localSupportSize v < n`,
`0 < localCoordSum n u`, and `localCoordSum n v < 0`. -/
theorem local_eq_top_iff_exists_pos_neg_localCoordSum {n : ℕ} (hn : 2 ≤ n)
    {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : IsLocalSymInvariant (C_n : Set (Fin n → ℝ))) :
    C_n = ⊤ ↔ ∃ u ∈ C_n, ∃ v ∈ C_n, localSupportSize u < n ∧ localSupportSize v < n ∧
      0 < localCoordSum n u ∧ localCoordSum n v < 0 := by
  classical refine ⟨fun h ↦ ?_, fun ⟨u, hu, v, hv, hu_supp, hv_supp, hu_pos, hv_neg⟩ ↦ ?_⟩
  · subst h; let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
    have hs := localSupportSize_lt_of_zero_at (by omega) e0 ⟨1, by omega⟩
      (by simp [e0, Fin.ext_iff])
    exact ⟨e0, Submodule.mem_top, -e0, Submodule.mem_top, hs, by rwa [localSupportSize_neg],
      by simp [e0, localCoordSum_single], by simp [e0, localCoordSum_single]⟩
  · have h1n := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hu hu_pos.ne'
      (le_of_lt hu_supp) le_rfl
    have h1n1 := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hu hu_pos.ne'
      (Nat.le_sub_one_of_lt hu_supp) (Nat.sub_le n 1)
    have hn1n := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hv hv_neg.ne
      (le_of_lt hv_supp) le_rfl
    have hn1n1 := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hv hv_neg.ne
      (Nat.le_sub_one_of_lt hv_supp) (Nat.sub_le n 1)
    simp only [hu_pos, ↓reduceIte, one_smul, not_lt_of_gt hv_neg, neg_one_smul]
      at h1n h1n1 hn1n hn1n1
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    have hdiff : onesPrefixLocal n n - onesPrefixLocal n (n - 1) = Pi.single lastIdx 1 := by
      ext j; simp only [Pi.sub_apply, onesPrefixLocal, Pi.single_apply, Fin.ext_iff, lastIdx,
        j.isLt, ↓reduceIte]
      by_cases h1 : (j : ℕ) < n - 1 <;>
        simp [h1, show (j : ℕ) = n - 1 ↔ ¬(j : ℕ) < n - 1 by omega]
    have hnn := signedConeLocal_le_of_single_mem hC (s := 1) (Or.inl rfl) (by
      rw [one_smul, ← hdiff, sub_eq_add_neg]; exact C_n.add_mem h1n hn1n1)
    have hnp := signedConeLocal_le_of_single_mem hC (s := -1) (Or.inr rfl) (by
      rw [neg_one_smul, show -Pi.single lastIdx (1 : ℝ) =
        onesPrefixLocal n (n - 1) + (-onesPrefixLocal n n) by rw [← hdiff]; abel]
      exact C_n.add_mem h1n1 hn1n)
    simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hnn hnp
    rw [eq_top_iff]; intro x _; rw [show x = (fun i ↦ max (x i) 0) + (fun i ↦ min (x i) 0) by
      ext i; simp]
    exact C_n.add_mem (hnn fun i ↦ le_max_right _ _) (hnp fun i ↦ min_le_right _ _)

private lemma localD2Sub_le_of_exists_ne_coords {n : ℕ} (hn : 2 ≤ n)
    {L_n : Submodule ℝ (Fin n → ℝ)} (hL : IsLocalSymInvariant (L_n : Set (Fin n → ℝ)))
    (hdiff : ∃ u ∈ L_n, ∃ j k : Fin n, u j ≠ u k) : localD2Sub n ≤ L_n := by
  classical rcases hdiff with ⟨u, hu, j, k, hjk_val⟩
  have hjk : j ≠ k := fun h ↦ hjk_val (by subst h; rfl)
  let σ := Equiv.swap j k
  have hsub_eq : u - localSymAct n σ u = (u j - u k) • (Pi.single j (1 : ℝ) - Pi.single k 1) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, localSymAct_apply,
      Pi.single_apply, σ, Equiv.symm_swap]
    by_cases hij : j = i <;> by_cases hik : k = i
    · subst hij; exact absurd hik.symm hjk
    · subst hij; simp [hjk]
    · subst hik; simp [Ne.symm hij]
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hik)]
      simp [Ne.symm hij, Ne.symm hik]
  have hejk : Pi.single j (1 : ℝ) - Pi.single k (1 : ℝ) ∈ L_n := by
    have h1 := L_n.smul_mem (u j - u k)⁻¹ (L_n.sub_mem hu (hL.localSymAct_mem σ hu))
    rwa [hsub_eq, inv_smul_smul₀ (sub_ne_zero.mpr hjk_val)] at h1
  obtain ⟨τ, hτ0, hτ1⟩ := exists_local_pair_map hjk
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
  have he01 : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) -
      Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℝ) ∈ L_n := by
    simpa [map_sub, localSymAct_single, hτ0, hτ1] using hL.localSymAct_mem τ hejk
  rw [localD2Sub_eq_span_localSymOrbit hn, Submodule.span_le]; intro _ hy
  rcases mem_localSymOrbit_iff.mp hy with ⟨π, _, rfl, rfl⟩; exact hL.localSymAct_mem π he01

private lemma local_eq_top_of_D2_le_of_ones_mem {n : ℕ} (hn : 2 ≤ n)
    {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : IsLocalSymInvariant (C_n : Set (Fin n → ℝ)))
    (hD2 : localD2 n ≤ C_n) (hp : onesLocal n ∈ C_n) (hn1 : -onesLocal n ∈ C_n) : C_n = ⊤ := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1
  let w : Fin n → ℝ := (e0 - e1) + onesLocal n
  have hs : localSupportSize w < n :=
    localSupportSize_lt_of_zero_at (by omega) w ⟨1, by omega⟩ (by simp [w, e0, e1, Fin.ext_iff])
  have hwp : 0 < localCoordSum n w := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp [w, e0, e1, localCoordSum_single]; linarith
  have hw_mem : w ∈ C_n := C_n.add_mem (hD2 (by simp [e0, e1, localCoordSum_single])) hp
  have hnw_mem : -w ∈ C_n := by
    rw [show -w = -(e0 - e1) + (-onesLocal n) by dsimp only [w]; abel]
    exact C_n.add_mem (hD2 (by simp [e0, e1, localCoordSum_single])) hn1
  exact (local_eq_top_iff_exists_pos_neg_localCoordSum hn hC).mpr
    ⟨w, hw_mem, -w, hnw_mem, hs, by rwa [localSupportSize_neg], hwp, by simp; linarith⟩

/-- Lemma (`l:sym-space-local`): for `n ≥ 2`, the only nonzero `Sym(n)`-invariant subspaces of
`Fin n → ℝ` are `⊤`, `localD2Sub n`, and `localD5Sub n`. -/
theorem localSymInvariant_nonzero_submodule_iff {n : ℕ} (hn : 2 ≤ n)
    {L_n : Submodule ℝ (Fin n → ℝ)} :
    (IsLocalSymInvariant (L_n : Set (Fin n → ℝ)) ∧ L_n ≠ ⊥) ↔
      L_n = ⊤ ∨ L_n = localD2Sub n ∨ L_n = localD5Sub n := by
  classical constructor
  · rintro ⟨hL, hne⟩; obtain ⟨u, hu, hunz⟩ : ∃ u ∈ L_n, u ≠ 0 := by
      by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff L_n).mpr h)
    by_cases hall_eq : ∀ v ∈ L_n, ∀ j k : Fin n, v j = v k
    · right; right; refine le_antisymm (fun v hv ↦ mem_localD5Sub_iff_forall_eq.mpr
        (hall_eq v hv)) ?_
      rw [localD5Sub_def, Submodule.span_singleton_le_iff_mem]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := by
        by_contra h; push Not at h; exact hunz (funext h)
      exact (show (u i)⁻¹ • u = onesLocal n from funext fun j ↦ by
        simp [hall_eq u hu j i, inv_mul_cancel₀ hi]) ▸ L_n.smul_mem (u i)⁻¹ hu
    · push Not at hall_eq; rcases hall_eq with ⟨u₀, hu₀, j, k, hjk⟩
      have hD2_le := localD2Sub_le_of_exists_ne_coords hn hL ⟨u₀, hu₀, j, k, hjk⟩
      by_cases hsum : ∀ v ∈ L_n, localCoordSum n v = 0
      · exact Or.inr (Or.inl (le_antisymm (fun v hv ↦ mem_localD2Sub_iff.mpr (hsum v hv)) hD2_le))
      · left; push Not at hsum; rcases hsum with ⟨v, hv, hvnz⟩
        have h1n : onesLocal n ∈ L_n := by
          have h := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero (C_n := L_n) hL hv hvnz
            (localSupportSize_le v) le_rfl
          rw [show onesPrefixLocal n n = onesLocal n from
            funext fun i ↦ by simp [onesPrefixLocal, i.isLt]] at h
          split_ifs at h; · simpa using h
          · simpa using L_n.neg_mem (show (-1 : ℝ) • onesLocal n ∈ L_n from h)
        have htop :=
          local_eq_top_of_D2_le_of_ones_mem hn (C_n := (L_n : PointedCone ℝ (Fin n → ℝ))) hL
            (fun x hx ↦ hD2_le (PointedCone.mem_ofSubmodule_iff.mp (localD2_def n ▸ hx)))
            h1n (L_n.neg_mem h1n)
        ext x; exact SetLike.ext_iff.mp htop x
  · have hne := localSubspaces_pairwise_ne hn
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true] at hne
    rintro (rfl | rfl | rfl)
    · exact ⟨localSymInvariant_localD1 n, hne.1.2.2⟩
    · exact ⟨localSymInvariant_localD2Sub n, hne.2.1.2⟩
    · exact ⟨localSymInvariant_localD5Sub n, hne.2.2⟩

/-- Proposition (`p:non-pointed-local-cones`): for `n ≥ 2`, the non-pointed `Sym(n)`-invariant
cones in `Fin n → ℝ` are precisely `localD1 n`, `localD2 n`, `localD3 n`, `localD4 n`, and
`localD5 n`. -/
theorem nonPointed_localSymInvariant_cone_iff {n : ℕ} (hn : 2 ≤ n)
    {C_n : PointedCone ℝ (Fin n → ℝ)} :
    (IsLocalSymInvariant (C_n : Set (Fin n → ℝ)) ∧ ¬ (C_n : ConvexCone ℝ (Fin n → ℝ)).Salient) ↔
      C_n = localD1 n ∨ C_n = localD2 n ∨ C_n = localD3 n ∨
        C_n = localD4 n ∨ C_n = localD5 n := by
  classical let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ℝ := Pi.single ⟨1, by omega⟩ 1; constructor
  · rintro ⟨hC, hns⟩; rw [salient_iff_lineal_eq_bot] at hns
    have hlin_inv : IsLocalSymInvariant (C_n.lineal : Set (Fin n → ℝ)) := by
      rw [isLocalSymInvariant_def]; intro σ _ hu
      rw [SetLike.mem_coe, PointedCone.mem_lineal] at hu ⊢
      exact ⟨hC.localSymAct_mem σ hu.1, by rw [← map_neg]; exact hC.localSymAct_mem σ hu.2⟩
    rcases (localSymInvariant_nonzero_submodule_iff hn).mp ⟨hlin_inv, hns⟩ with htop | hD2 | hD5
    · left; rw [localD1_def, eq_top_iff]; exact fun x _ ↦ C_n.lineal_le (htop ▸ Submodule.mem_top)
    · have hD2_le : localD2 n ≤ C_n := fun x hx ↦ C_n.lineal_le (hD2 ▸ mem_localD2_iff.mp hx)
      have hker_le : PointedCone.ofSubmodule (LinearMap.ker (localCoordSum n)) ≤ C_n := by
        rw [← localD2Sub_def, ← localD2_def]; exact hD2_le
      have hone : onesPrefixLocal n n = onesLocal n :=
        funext fun i ↦ by simp [onesPrefixLocal, i.isLt]
      rcases cone_ker_four_way hker_le e0 (localCoordSum_single _ 1)
        (fun ⟨u, hu, hupos⟩ ⟨v, hv, hvneg⟩ ↦ by
          have hp1 := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hu hupos.ne'
            (m := n) (localSupportSize_le u) le_rfl
          have hn1 := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero hC hv hvneg.ne
            (m := n) (localSupportSize_le v) le_rfl
          simp only [hupos, ↓reduceIte, one_smul, not_lt_of_gt hvneg, neg_one_smul, hone]
            at hp1 hn1
          exact local_eq_top_of_D2_le_of_ones_mem hn hC hD2_le hp1 hn1)
        (fun he0 ↦ by
          have hle := signedConeLocal_le_of_single_mem hC (s := 1) (Or.inl rfl)
            (by rwa [one_smul])
          simp only [↓reduceIte] at hle
          rw [show nonnegHalfspaceCone (localCoordSum n) = localD3 n from rfl,
            localD3_eq_sup (by omega)]; exact sup_le hle hD2_le)
        (fun hne0 ↦ by
          have hle := signedConeLocal_le_of_single_mem hC (s := -1) (Or.inr rfl)
            (by rwa [neg_one_smul])
          simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hle
          rw [show nonposHalfspaceCone (localCoordSum n) = localD4 n from rfl,
            localD4_eq_sup (by omega)]; exact sup_le hle hD2_le) with h | h | h | h
      · exact Or.inl (h.trans (localD1_def n).symm)
      · exact Or.inr (Or.inl (h.trans (by rw [localD2_def, localD2Sub_def])))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hD5_le : localD5 n ≤ C_n := fun x hx ↦
        C_n.lineal_le (hD5 ▸ PointedCone.mem_ofSubmodule_iff.mp hx)
      by_cases hex : ∃ u ∈ C_n, u ∉ localD5 n
      · rcases hex with ⟨u, hu, hunot5⟩
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [localD5_def, PointedCone.mem_ofSubmodule_iff, mem_localD5Sub_iff_forall_eq] at hunot5
        push Not at hunot5; rcases hunot5 with ⟨j, k, hjk⟩
        obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
        obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
        have hlt : u imin < u imax := by
          by_contra hge
          have := hmin j (Finset.mem_univ j); have := hmax j (Finset.mem_univ j)
          have := hmin k (Finset.mem_univ k); have := hmax k (Finset.mem_univ k)
          exact hjk (by linarith)
        have hneg (a : ℝ) : -(a • onesLocal n) ∈ C_n := hD5_le (by
          rw [localD5_def, PointedCone.mem_ofSubmodule_iff]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        have hp_pos : 0 < localCoordSum n (u - u imin • onesLocal n) := by
          rw [localCoordSum_apply]; exact Finset.sum_pos'
            (fun i _ ↦ by change 0 ≤ u i - u imin * 1; simp [hmin i (Finset.mem_univ _)])
            ⟨imax, Finset.mem_univ _, by change 0 < u imax - u imin * 1; simp [hlt]⟩
        have hp_neg : localCoordSum n (u - u imax • onesLocal n) < 0 := by
          rw [localCoordSum_apply]; exact Finset.sum_neg'
            (fun i _ ↦ by change u i - u imax * 1 ≤ 0; simpa using hmax i (Finset.mem_univ _))
            ⟨imin, Finset.mem_univ _, by change u imin - u imax * 1 < 0; simpa using hlt⟩
        exact Or.inl <| ((local_eq_top_iff_exists_pos_neg_localCoordSum hn hC).mpr
          ⟨u - u imin • onesLocal n, by rw [sub_eq_add_neg]; exact C_n.add_mem hu (hneg _),
           u - u imax • onesLocal n, by rw [sub_eq_add_neg]; exact C_n.add_mem hu (hneg _),
           localSupportSize_lt_of_zero_at (by omega) _ imin (by simp),
           localSupportSize_lt_of_zero_at (by omega) _ imax (by simp),
           hp_pos, hp_neg⟩).trans (localD1_def n).symm
      · push Not at hex; exact Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hex hD5_le))))
  · have hd_nz : e0 - e1 ≠ 0 := fun h ↦ by
      have := congr_fun h ⟨0, by omega⟩; simp [e0, e1, Fin.ext_iff] at this
    have h1_nz : onesLocal n ≠ 0 := fun h ↦ by have := congr_fun h ⟨0, by omega⟩; simp at this
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨localSymInvariant_localD1 n, not_salient_of_mem_neg mem_localD1 mem_localD1 hd_nz⟩
    · exact ⟨localSymInvariant_localD2 n, not_salient_of_mem_neg
        (by simp [e0, e1, localCoordSum_single]) (by simp [e0, e1, localCoordSum_single]) hd_nz⟩
    · exact ⟨localSymInvariant_localD3 n, not_salient_of_mem_neg
        (by simp [e0, e1, localCoordSum_single]) (by simp [e0, e1, localCoordSum_single]) hd_nz⟩
    · exact ⟨localSymInvariant_localD4 n, not_salient_of_mem_neg
        (by simp [e0, e1, localCoordSum_single]) (by simp [e0, e1, localCoordSum_single]) hd_nz⟩
    · exact ⟨localSymInvariant_localD5 n, not_salient_of_mem_neg
        (by rw [mem_localD5_iff]; exact ⟨1, one_smul _ _⟩)
        (by rw [mem_localD5_iff]; exact ⟨-1, neg_one_smul _ _⟩) h1_nz⟩

/-- Lineality-space form of `nonPointed_localSymInvariant_cone_iff`. -/
theorem lineal_ne_bot_localSymInvariant_cone_iff {n : ℕ} (hn : 2 ≤ n)
    {C_n : PointedCone ℝ (Fin n → ℝ)} :
    (IsLocalSymInvariant (C_n : Set (Fin n → ℝ)) ∧ C_n.lineal ≠ ⊥) ↔
      C_n = localD1 n ∨ C_n = localD2 n ∨ C_n = localD3 n ∨
        C_n = localD4 n ∨ C_n = localD5 n := by
  have hiff := nonPointed_localSymInvariant_cone_iff hn (C_n := C_n)
  rw [salient_iff_lineal_eq_bot] at hiff; exact hiff

end LocalCones

/-! ### Global non-pointed cones and subspaces -/

section GlobalCones

/-- The indicator vector `e_0 + ⋯ + e_{n-1}` in `ℕ →₀ ℝ`. -/
noncomputable def onesGlobal (n : ℕ) : ℕ →₀ ℝ := ∑ i ∈ Finset.range n, Finsupp.single i (1 : ℝ)
lemma onesGlobal_def (n : ℕ) :
    onesGlobal n = ∑ i ∈ Finset.range n, Finsupp.single i (1 : ℝ) := by rfl
@[simp] lemma onesGlobal_apply (n i : ℕ) : onesGlobal n i = if i < n then 1 else 0 := by
  rw [onesGlobal_def, Finsupp.finsetSum_apply]; by_cases hi : i < n
  · rw [Finset.sum_eq_single i] <;> simp_all
  · exact (Finset.sum_eq_zero fun b hb ↦ by
      simp [show b ≠ i from fun h ↦ hi (h ▸ Finset.mem_range.mp hb)]).trans (by simp [hi])
@[simp] lemma onesGlobal_zero : onesGlobal 0 = 0 := by ext i; simp
lemma onesGlobal_succ (n : ℕ) : onesGlobal (n + 1) = onesGlobal n + Finsupp.single n (1 : ℝ) := by
  rw [onesGlobal_def, Finset.sum_range_succ, ← onesGlobal_def]
@[simp] lemma coordSum_onesGlobal (n : ℕ) : coordSum (onesGlobal n) = n := by
  rw [onesGlobal_def, map_sum]; simp

/-- The ambient space `ℕ →₀ ℝ` as a pointed cone (`C_1`). -/
noncomputable def globalC1 : PointedCone ℝ (ℕ →₀ ℝ) := ⊤
lemma globalC1_def : globalC1 = (⊤ : PointedCone ℝ (ℕ →₀ ℝ)) := by rfl
lemma mem_globalC1 {u : ℕ →₀ ℝ} : u ∈ globalC1 := by rw [globalC1_def]; trivial

/-- The hyperplane `{u : ℕ →₀ ℝ | coordSum u = 0}` as a linear subspace. -/
noncomputable def globalC2Sub : Submodule ℝ (ℕ →₀ ℝ) := LinearMap.ker coordSum
lemma globalC2Sub_def : globalC2Sub = LinearMap.ker coordSum := by rfl
@[simp] lemma mem_globalC2Sub_iff {u : ℕ →₀ ℝ} : u ∈ globalC2Sub ↔ coordSum u = 0 := by
  rw [globalC2Sub_def, LinearMap.mem_ker]

/-- The cone `C_2 = {u : ℕ →₀ ℝ | coordSum u = 0}`. -/
noncomputable def globalC2 : PointedCone ℝ (ℕ →₀ ℝ) := globalC2Sub
lemma globalC2_def : globalC2 = (globalC2Sub : PointedCone ℝ (ℕ →₀ ℝ)) := by rfl
@[simp] lemma mem_globalC2_iff {u : ℕ →₀ ℝ} : u ∈ globalC2 ↔ coordSum u = 0 := by
  rw [globalC2_def, PointedCone.mem_ofSubmodule_iff, mem_globalC2Sub_iff]

/-- The halfspace cone `C_3 = {u : ℕ →₀ ℝ | 0 ≤ coordSum u}`. -/
noncomputable def globalC3 : PointedCone ℝ (ℕ →₀ ℝ) := nonnegHalfspaceCone coordSum
@[simp] lemma mem_globalC3_iff {u : ℕ →₀ ℝ} : u ∈ globalC3 ↔ 0 ≤ coordSum u := by rfl

/-- The halfspace cone `C_4 = {u : ℕ →₀ ℝ | coordSum u ≤ 0}`. -/
noncomputable def globalC4 : PointedCone ℝ (ℕ →₀ ℝ) := nonposHalfspaceCone coordSum
@[simp] lemma mem_globalC4_iff {u : ℕ →₀ ℝ} : u ∈ globalC4 ↔ coordSum u ≤ 0 := neg_nonneg

lemma symInvariant_globalC1 : IsSymInvariant (globalC1 : Set (ℕ →₀ ℝ)) :=
  isSym_of_cs (fun _ ↦ True) fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_globalC1⟩
lemma symInvariant_globalC2Sub : IsSymInvariant (globalC2Sub : Set (ℕ →₀ ℝ)) :=
  isSym_of_cs (· = 0) fun _ ↦ mem_globalC2Sub_iff
lemma symInvariant_globalC2 : IsSymInvariant (globalC2 : Set (ℕ →₀ ℝ)) :=
  isSym_of_cs (· = 0) fun _ ↦ mem_globalC2_iff
lemma symInvariant_globalC3 : IsSymInvariant (globalC3 : Set (ℕ →₀ ℝ)) :=
  isSym_of_cs (0 ≤ ·) fun _ ↦ mem_globalC3_iff
lemma symInvariant_globalC4 : IsSymInvariant (globalC4 : Set (ℕ →₀ ℝ)) :=
  isSym_of_cs (· ≤ 0) fun _ ↦ mem_globalC4_iff

/-- Alternative description of `globalC2Sub` as the linear span of `Sym(e_0 - e_1)`. -/
theorem globalC2Sub_eq_span_symOrbit : globalC2Sub =
    Submodule.span ℝ (symOrbit {Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ)}) := by
  classical refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr fun _ hy ↦ ?_)
  · let N := max 2 (u.support.sup Nat.succ)
    have hu_eq : embedFinLinear N (truncFinsupp N u) = u :=
      embedFinLinear_truncFinsupp_of_vanish (finsupp_vanish_of_sup_le (le_max_right _ _))
    have huN : truncFinsupp N u ∈ localD2Sub N := by
      rw [mem_localD2Sub_iff, ← coordSum_embedFinLinear, hu_eq]; exact mem_globalC2Sub_iff.mp hu
    rw [localD2Sub_eq_span_localSymOrbit (le_max_left _ _)] at huN
    have hmap : Submodule.map (embedFinLinear N) (Submodule.span ℝ (localSymOrbit
        ({Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) -
          Pi.single (⟨1, by omega⟩ : Fin N) (1 : ℝ)} : Set (Fin N → ℝ)))) ≤
        Submodule.span ℝ (symOrbit {Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ)}) := by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, hy, rfl⟩
      rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩
      rw [← symAct_embedPerm_embedFinLinear, map_sub, embedFinLinear_single,
        embedFinLinear_single]
      exact Submodule.subset_span (mem_symOrbit_iff.mpr ⟨embedPerm N σ, _, rfl, rfl⟩)
    rw [← hu_eq]; exact hmap ⟨truncFinsupp N u, huN, rfl⟩
  · rcases mem_symOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩; simp [coordSum_single]

/-- Alternative description of `globalC2` as the linear span of `Sym(e_0 - e_1)`. -/
theorem globalC2_eq_span_symOrbit : globalC2 = PointedCone.ofSubmodule
    (Submodule.span ℝ (symOrbit {Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ)})) := by
  rw [globalC2_def, globalC2Sub_eq_span_symOrbit]

/-- Alternative description of `globalC3` as `nonnegConeGlobal ⊔ globalC2`. -/
theorem globalC3_eq_sup : globalC3 = nonnegConeGlobal ⊔ globalC2 :=
  (cone_nonneg_ker_eq_sup coordSum nonnegConeGlobal globalC2Sub globalC2Sub_def
    (Finsupp.single 0 1) (mem_nonnegConeGlobal_iff.mpr fun i ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num) (coordSum_single 0 1) fun u hu ↦ by
      rw [coordSum_apply]
      exact Finset.sum_nonneg fun i _ ↦ (mem_nonnegConeGlobal_iff.mp hu) i).trans
    (by rw [globalC2_def])

/-- Alternative description of `globalC4` as `nonposConeGlobal ⊔ globalC2`. -/
theorem globalC4_eq_sup : globalC4 = nonposConeGlobal ⊔ globalC2 :=
  (cone_nonpos_ker_eq_sup coordSum nonposConeGlobal globalC2Sub globalC2Sub_def
    (-Finsupp.single 0 1) (mem_nonposConeGlobal_iff.mpr fun i ↦ by
      rw [Finsupp.neg_apply, Finsupp.single_apply]; split_ifs <;> norm_num)
    (by simp [coordSum_single]) fun u hu ↦ by
      rw [coordSum_apply]; exact Finset.sum_nonpos fun i _ ↦
        (mem_nonposConeGlobal_iff.mp hu) i).trans (by rw [globalC2_def])

/-- The two nonzero `Sym`-invariant subspaces `⊤` and `globalC2Sub` are distinct and nonzero. -/
theorem globalSubspaces_pairwise_ne :
    (⊤ : Submodule ℝ (ℕ →₀ ℝ)) ≠ globalC2Sub ∧
      (⊤ : Submodule ℝ (ℕ →₀ ℝ)) ≠ ⊥ ∧ globalC2Sub ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : Finsupp.single 0 (1 : ℝ) ∈ globalC2Sub := h ▸ Submodule.mem_top
    rw [mem_globalC2Sub_iff, coordSum_single] at hm; norm_num at hm
  · have := DFunLike.congr_fun ((Submodule.mem_bot ℝ).mp
      (h ▸ Submodule.mem_top : Finsupp.single 0 (1 : ℝ) ∈ ⊥)) 0; simp at this
  · have hm : Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ) ∈
        (⊥ : Submodule ℝ (ℕ →₀ ℝ)) := h ▸ mem_globalC2Sub_iff.mpr (by simp)
    have := DFunLike.congr_fun ((Submodule.mem_bot ℝ).mp hm) 0; simp at this

/-- The four cones `globalC1`, `globalC2`, `globalC3`, `globalC4` are pairwise distinct. -/
theorem globalCones_pairwise_ne :
    List.Pairwise (· ≠ ·) [globalC1, globalC2, globalC3, globalC4] :=
  pairwise_four_of_sep (a := Finsupp.single 0 (1 : ℝ)) (b := -Finsupp.single 0 (1 : ℝ))
    mem_globalC1 mem_globalC1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Claim (`c:entire-cone`): for any `Sym`-invariant cone `C`, vector `w ∈ C` with
`coordSum w ≠ 0`, and `n ≥ w.support.card`, `ω • onesGlobal n ∈ C` where `ω` is the sign of
`coordSum w`. -/
theorem smul_onesGlobal_mem_of_coordSum_ne_zero {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC : IsSymInvariant (C : Set (ℕ →₀ ℝ))) {w : ℕ →₀ ℝ} (hw : w ∈ C)
    (hsum : coordSum w ≠ 0) {n : ℕ} (hn : w.support.card ≤ n) :
    (if 0 < coordSum w then (1 : ℝ) else -1) • onesGlobal n ∈ C := by
  let N := max n (w.support.sup Nat.succ)
  have hinv : IsLocalSymInvariant (embedFinLinear N ⁻¹' (C : Set (ℕ →₀ ℝ))) := by
    rw [isLocalSymInvariant_def]; intro σ u hu; change embedFinLinear N (localSymAct N σ u) ∈ C
    rw [← symAct_embedPerm_embedFinLinear]; exact hC.symAct_mem (embedPerm N σ) hu
  have hw_eq : embedFinLinear N (truncFinsupp N w) = w :=
    embedFinLinear_truncFinsupp_of_vanish (finsupp_vanish_of_sup_le (le_max_right _ _))
  have hsum_eq : localCoordSum N (truncFinsupp N w) = coordSum w := by
    rw [← coordSum_embedFinLinear, hw_eq]
  have hsupp_eq : localSupportSize (truncFinsupp N w) = w.support.card := by
    rw [← supportSize_embedFinLinear, hw_eq, supportSize_def]
  have hres := smul_onesPrefixLocal_mem_of_localCoordSum_ne_zero
    (C_n := C.comap (embedFinLinear N)) hinv (by change embedFinLinear N _ ∈ C; rwa [hw_eq])
    (hsum_eq.symm ▸ hsum) (hsupp_eq.symm ▸ hn) (le_max_left _ _)
  have hemb : embedFinLinear N (onesPrefixLocal N n) = onesGlobal n := by
    ext j; rw [embedFinLinear_apply, onesGlobal_apply]; split_ifs with hj1 hj2 hj3
    · simp [onesPrefixLocal, hj2]
    · simp [onesPrefixLocal, hj2]
    · exact absurd (lt_of_lt_of_le hj3 (le_max_left _ _)) hj1
    · rfl
  change embedFinLinear N _ ∈ C at hres; rwa [hsum_eq, map_smul, hemb] at hres

/-- Lemma (`l:big-cone`): a `Sym`-invariant cone `C` equals `⊤` iff it contains elements of both
positive and negative coordinate sum. -/
theorem eq_top_iff_exists_pos_neg_coordSum {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC : IsSymInvariant (C : Set (ℕ →₀ ℝ))) :
    C = ⊤ ↔ ∃ u ∈ C, ∃ v ∈ C, 0 < coordSum u ∧ coordSum v < 0 := by
  refine ⟨fun h ↦ h ▸ ⟨Finsupp.single 0 1, Submodule.mem_top, Finsupp.single 0 (-1),
    Submodule.mem_top, by simp, by simp⟩, fun ⟨u, hu, v, hv, hu_pos, hv_neg⟩ ↦ ?_⟩
  let l := max u.support.card v.support.card
  have hp1 := smul_onesGlobal_mem_of_coordSum_ne_zero hC hu hu_pos.ne'
    (n := l + 1) ((le_max_left _ _).trans (Nat.le_succ l))
  have hn0 := smul_onesGlobal_mem_of_coordSum_ne_zero hC hv hv_neg.ne (n := l) (le_max_right _ _)
  have hp0 := smul_onesGlobal_mem_of_coordSum_ne_zero hC hu hu_pos.ne' (n := l) (le_max_left _ _)
  have hn1 := smul_onesGlobal_mem_of_coordSum_ne_zero hC hv hv_neg.ne
    (n := l + 1) ((le_max_right _ _).trans (Nat.le_succ l))
  simp only [hu_pos, ↓reduceIte, one_smul, not_lt_of_gt hv_neg, neg_one_smul] at hp1 hn0 hp0 hn1
  have hel_pos : Finsupp.single l (1 : ℝ) ∈ C := by
    rw [show Finsupp.single l (1 : ℝ) = onesGlobal (l + 1) + (-onesGlobal l) by
      rw [onesGlobal_succ, add_comm (onesGlobal l), add_assoc, add_neg_cancel, add_zero]]
    exact C.add_mem hp1 hn0
  have hel_neg : -Finsupp.single l (1 : ℝ) ∈ C := by
    rw [show -Finsupp.single l (1 : ℝ) = onesGlobal l + (-onesGlobal (l + 1)) by
      rw [onesGlobal_succ, neg_add, ← add_assoc, add_neg_cancel, zero_add]]
    exact C.add_mem hp0 hn1
  rw [eq_top_iff]; intro x _; rw [finsupp_eq_sum_single_real x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let σ : Equiv.Perm.finitary ℕ := ⟨Equiv.swap l i, swapPerm_mem_finitary l i⟩
  rcases le_or_gt 0 (x i) with hxi | hxi
  · exact PointedCone.smul_mem _ hxi (by simpa [symAct_single, σ] using hC.symAct_mem σ hel_pos)
  · rw [show x i • Finsupp.single i (1 : ℝ) = (-x i) • (-Finsupp.single i (1 : ℝ)) by
      rw [smul_neg, neg_smul, neg_neg]]
    exact PointedCone.smul_mem _ (neg_nonneg.mpr hxi.le)
      (by simpa [map_neg, symAct_single, σ] using hC.symAct_mem σ hel_neg)

/-- Lemma (`l:subspace`): any `Sym`-invariant subspace containing a vector with two distinct
coordinates contains `globalC2Sub`. -/
theorem globalC2Sub_le_of_exists_ne_coords {L : Submodule ℝ (ℕ →₀ ℝ)}
    (hL : IsSymInvariant (L : Set (ℕ →₀ ℝ))) (hdiff : ∃ u ∈ L, ∃ j k : ℕ, u j ≠ u k) :
    globalC2Sub ≤ L := by
  classical rcases hdiff with ⟨u, hu, j, k, hjk_val⟩
  let N := max (u.support.sup Nat.succ) (max 2 (max (j + 1) (k + 1)))
  have hinv : IsLocalSymInvariant (embedFinLinear N ⁻¹' (L : Set (ℕ →₀ ℝ))) := by
    rw [isLocalSymInvariant_def]; intro σ v hv; change embedFinLinear N (localSymAct N σ v) ∈ L
    rw [← symAct_embedPerm_embedFinLinear]; exact hL.symAct_mem (embedPerm N σ) hv
  have huN : truncFinsupp N u ∈ L.comap (embedFinLinear N) := by
    change embedFinLinear N (truncFinsupp N u) ∈ L
    rwa [embedFinLinear_truncFinsupp_of_vanish (finsupp_vanish_of_sup_le (le_max_left _ _))]
  have hD2_le : localD2Sub N ≤ L.comap (embedFinLinear N) := localD2Sub_le_of_exists_ne_coords
    ((le_max_left _ _).trans (le_max_right _ _)) hinv
    ⟨truncFinsupp N u, huN, ⟨j, by omega⟩, ⟨k, by omega⟩, by simpa using hjk_val⟩
  have he01 : Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ) ∈ L := by
    have hm := hD2_le (show Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) -
      Pi.single (⟨1, by omega⟩ : Fin N) (1 : ℝ) ∈ localD2Sub N by simp [localCoordSum_single])
    change embedFinLinear N _ ∈ L at hm
    rwa [map_sub, embedFinLinear_single, embedFinLinear_single] at hm
  rw [globalC2Sub_eq_span_symOrbit, Submodule.span_le]; intro _ hy
  rcases mem_symOrbit_iff.mp hy with ⟨π, _, rfl, rfl⟩; exact hL.symAct_mem π he01

/-- Proposition (`p:sym-space`): the nonzero `Sym`-invariant subspaces of `ℕ →₀ ℝ` are
precisely `⊤` and `globalC2Sub`. -/
theorem symInvariant_nonzero_submodule_iff {L : Submodule ℝ (ℕ →₀ ℝ)} :
    (IsSymInvariant (L : Set (ℕ →₀ ℝ)) ∧ L ≠ ⊥) ↔ L = ⊤ ∨ L = globalC2Sub := by
  refine ⟨fun ⟨hL, hne⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ h ▸ ⟨symInvariant_globalC1, globalSubspaces_pairwise_ne.2.1⟩)
    (fun h ↦ h ▸ ⟨symInvariant_globalC2Sub, globalSubspaces_pairwise_ne.2.2⟩)⟩
  obtain ⟨u, hu, hunz⟩ : ∃ u ∈ L, u ≠ 0 := by
    by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff L).mpr h)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, u i ≠ 0 := by by_contra h; push Not at h; exact hunz (Finsupp.ext h)
  have hk : u (u.support.sup id + 1) = 0 := by
    by_contra hknz; have hle : u.support.sup id + 1 ≤ u.support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hknz)
    omega
  have hC2_le := globalC2Sub_le_of_exists_ne_coords hL ⟨u, hu, i, u.support.sup id + 1, by
    rw [hk]; exact hi⟩
  by_cases hsum : ∀ v ∈ L, coordSum v = 0
  · exact Or.inr (le_antisymm (fun v hv ↦ mem_globalC2Sub_iff.mpr (hsum v hv)) hC2_le)
  · left; push Not at hsum; rcases hsum with ⟨v, hv, hvnz⟩
    have hC_top : (L : PointedCone ℝ (ℕ →₀ ℝ)) = ⊤ := (eq_top_iff_exists_pos_neg_coordSum hL).mpr
      (by rcases lt_or_gt_of_ne hvnz with hn | hp
          · exact ⟨-v, L.neg_mem hv, v, hv, by simpa using neg_pos.mpr hn, hn⟩
          · exact ⟨v, hv, -v, L.neg_mem hv, hp, by simpa using neg_neg_of_pos hp⟩)
    ext x; exact SetLike.ext_iff.mp hC_top x

/-- Theorem (`t:non-pointed-cones`, classification): the non-pointed `Sym`-invariant cones in
`ℕ →₀ ℝ` are precisely `globalC1`, `globalC2`, `globalC3`, and `globalC4`. -/
theorem nonPointed_symInvariant_cone_iff {C : PointedCone ℝ (ℕ →₀ ℝ)} :
    (IsSymInvariant (C : Set (ℕ →₀ ℝ)) ∧ ¬ (C : ConvexCone ℝ (ℕ →₀ ℝ)).Salient) ↔
      C = globalC1 ∨ C = globalC2 ∨ C = globalC3 ∨ C = globalC4 := by
  constructor
  · rintro ⟨hC, hns⟩; rw [salient_iff_lineal_eq_bot] at hns
    have hlin_inv : IsSymInvariant (C.lineal : Set (ℕ →₀ ℝ)) := by
      rw [isSymInvariant_def]; intro σ _ hu; rw [SetLike.mem_coe, PointedCone.mem_lineal] at hu ⊢
      exact ⟨hC.symAct_mem σ hu.1, by rw [← map_neg]; exact hC.symAct_mem σ hu.2⟩
    rcases symInvariant_nonzero_submodule_iff.mp ⟨hlin_inv, hns⟩ with htop | hC2
    · left; rw [globalC1_def, eq_top_iff]; exact fun x _ ↦ C.lineal_le (htop ▸ Submodule.mem_top)
    · have hC2_le : globalC2 ≤ C := fun x hx ↦ C.lineal_le (hC2 ▸ mem_globalC2_iff.mp hx)
      have hker_le : PointedCone.ofSubmodule (LinearMap.ker coordSum) ≤ C := by
        rw [← globalC2Sub_def, ← globalC2_def]; exact hC2_le
      rcases cone_ker_four_way hker_le (Finsupp.single 0 1) (coordSum_single 0 1)
        (fun ⟨u, hu, hupos⟩ ⟨v, hv, hvneg⟩ ↦
          (eq_top_iff_exists_pos_neg_coordSum hC).mpr ⟨u, hu, v, hv, hupos, hvneg⟩)
        (fun he0 ↦ by
          rw [show nonnegHalfspaceCone coordSum = globalC3 from rfl, globalC3_eq_sup]
          refine sup_le (fun x hx ↦ ?_) hC2_le
          have h1 := hull_symOrbit_signed_single_zero_eq 1 (Or.inl rfl)
          simp only [↓reduceIte, one_smul] at h1; rw [← h1] at hx
          exact (Submodule.span_le.mpr fun _ hy ↦ by
            rcases mem_symOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩; exact hC.symAct_mem σ he0) hx)
        (fun hne0 ↦ by
          rw [show nonposHalfspaceCone coordSum = globalC4 from rfl, globalC4_eq_sup]
          refine sup_le (fun x hx ↦ ?_) hC2_le
          have h1 := hull_symOrbit_signed_single_zero_eq (-1) (Or.inr rfl)
          simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_smul] at h1
          rw [← h1] at hx
          exact (Submodule.span_le.mpr fun _ hy ↦ by
            rcases mem_symOrbit_iff.mp hy with ⟨σ, _, rfl, rfl⟩; exact hC.symAct_mem σ hne0) hx)
        with h | h | h | h
      · exact Or.inl (h.trans globalC1_def.symm)
      · exact Or.inr (Or.inl (h.trans (by rw [globalC2_def, globalC2Sub_def])))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · have hd_nz : Finsupp.single 0 (1 : ℝ) - Finsupp.single 1 (1 : ℝ) ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨symInvariant_globalC1, not_salient_of_mem_neg mem_globalC1 mem_globalC1 hd_nz⟩
    · exact ⟨symInvariant_globalC2, not_salient_of_mem_neg (by simp) (by simp) hd_nz⟩
    · exact ⟨symInvariant_globalC3, not_salient_of_mem_neg (by simp) (by simp) hd_nz⟩
    · exact ⟨symInvariant_globalC4, not_salient_of_mem_neg (by simp) (by simp) hd_nz⟩

/-- Lineality-space form of `nonPointed_symInvariant_cone_iff`. -/
theorem lineal_ne_bot_symInvariant_cone_iff {C : PointedCone ℝ (ℕ →₀ ℝ)} :
    (IsSymInvariant (C : Set (ℕ →₀ ℝ)) ∧ C.lineal ≠ ⊥) ↔
      C = globalC1 ∨ C = globalC2 ∨ C = globalC3 ∨ C = globalC4 := by
  have hiff := nonPointed_symInvariant_cone_iff (C := C)
  rw [salient_iff_lineal_eq_bot] at hiff; exact hiff

/-- Theorem (`t:non-pointed-cones`, finite generation): every non-pointed `Sym`-invariant cone in
`ℕ →₀ ℝ` is `Sym`-equivariantly finitely generated. -/
theorem isSymEquivFG_of_nonPointed_symInvariant {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC : IsSymInvariant (C : Set (ℕ →₀ ℝ))) (hns : ¬ (C : ConvexCone ℝ (ℕ →₀ ℝ)).Salient) :
    IsSymEquivFG C := by
  classical let e0 : ℕ →₀ ℝ := Finsupp.single 0 (1 : ℝ)
  let d01 : ℕ →₀ ℝ := e0 - Finsupp.single 1 (1 : ℝ)
  have hpos_eq := hull_symOrbit_signed_single_zero_eq 1 (Or.inl rfl)
  simp only [↓reduceIte, one_smul] at hpos_eq
  have hneg_eq := hull_symOrbit_signed_single_zero_eq (-1) (Or.inr rfl)
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_smul] at hneg_eq
  have hC2_eq : globalC2 = PointedCone.hull ℝ (symOrbit ({d01, -d01} : Set (ℕ →₀ ℝ))) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hy ↦ ?_)
    · rw [globalC2_eq_span_symOrbit]; intro x hx
      rcases Submodule.mem_sup.mp ((PointedCone.span_eq_hull_neg_sup_hull ℝ
        (symOrbit {d01})).le hx) with ⟨a, ha, b, hb, rfl⟩
      refine Submodule.add_mem _ ((Submodule.span_le.mpr ?_) ha) ((Submodule.span_le.mpr ?_) hb)
      · intro y hy; rw [Set.mem_neg, mem_symOrbit_iff] at hy; rcases hy with ⟨σ, z, hz, hzy⟩
        rw [Set.mem_singleton_iff.mp hz] at hzy
        exact PointedCone.subset_hull (mem_symOrbit_iff.mpr ⟨σ, -d01, by simp,
          by rw [map_neg, hzy, neg_neg]⟩)
      · intro y hy; rcases mem_symOrbit_iff.mp hy with ⟨σ, z, hz, rfl⟩
        rw [Set.mem_singleton_iff.mp hz]
        exact PointedCone.subset_hull (mem_symOrbit_iff.mpr ⟨σ, d01, by simp, rfl⟩)
    · rcases mem_symOrbit_iff.mp hy with ⟨σ, z, hz, rfl⟩
      rw [SetLike.mem_coe, mem_globalC2_iff, coordSum_symAct]
      rcases hz with rfl | hz <;> simp_all [d01, e0]
  rw [isSymEquivFG_def]
  rcases nonPointed_symInvariant_cone_iff.mp ⟨hC, hns⟩ with rfl | rfl | rfl | rfl
  · refine ⟨{e0, -e0}, le_antisymm (fun x _ ↦ ?_) le_top⟩
    rw [Finset.coe_pair, ← Set.singleton_union, symOrbit_union, hpos_eq, hneg_eq,
      show x = x.mapRange (max · 0) (by simp) + x.mapRange (min · 0) (by simp) by ext i; simp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_nonnegConeGlobal_iff.mpr fun _ ↦ by
      simp)) (Submodule.mem_sup_right (mem_nonposConeGlobal_iff.mpr fun _ ↦ by simp))
  · exact ⟨{d01, -d01}, by simpa [Finset.coe_pair] using hC2_eq⟩
  · exact ⟨{e0, d01, -d01}, by rw [globalC3_eq_sup, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, ← Set.singleton_union, symOrbit_union, hpos_eq, hC2_eq]⟩
  · exact ⟨{-e0, d01, -d01}, by rw [globalC4_eq_sup, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, ← Set.singleton_union, symOrbit_union, hneg_eq, hC2_eq]⟩

end GlobalCones

end Papers.arxiv_2505_11786
