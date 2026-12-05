module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10080.Preliminaries
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Algebra

import Mathlib.GroupTheory.Perm.Fin

/-!
# Matching Distance on Pointed Multiset Spaces $\mathbb{N}[X]$

This module formalizes the matching distance $d_{\mathbb{N}[X]}$ on pointed finite multisets and
the resulting metrizable abelian topological monoid $\mathbb{N}[X]$ (`MultisetSpace X e`),
corresponding to Definition 3.1, Proposition 3.2, Remark 3.3, and Theorem 3.4 of Donghan Kim,
*Metric Topologies on Multiset Spaces as Topological Monoids and Their Group Completion*
(`arXiv:2510.10080v1`), proved under standard Lean axioms.

## Main declarations

- `symTupleDist`, `symDist`: matching distance on ordered $n$-tuples `Fin n → X` and on the $n$-th
  symmetric power `Sym X n`.
- `symDist_cons_cons`, `symDist_symPad`, `symDist_symPadIter`: cancellation of a shared entry
  (`symDist (x ::ₛ s) (x ::ₛ t) = symDist s t`) and invariance under basepoint padding.
- `multisetDistRaw`, `multisetDist`: the matching distance $d_{\mathbb{N}[X]}$ on
  `PointedMultiset X e`, defined as the infimum over padded representations of length
  $N \ge m + n$ and shown to attain the same minimum for all $N \ge \max(m, n)$.
- `multisetDist_nonneg`, `multisetDist_self`, `multisetDist_comm`, `multisetDist_triangle`,
  `eq_of_multisetDist_eq_zero`, `multisetDist_add_le`, `multisetDist_add_right`,
  `multisetDist_add_left`, `multisetMetricSpace`: metric space axioms, $1$-Lipschitz subadditivity,
  and translation invariance of $d_{\mathbb{N}[X]}$.
- `MultisetSpace`, `MultisetSpace.instAddCommMonoid`, `MultisetSpace.instIsCancelAdd`,
  `MultisetSpace.instPseudoMetricSpace`, `MultisetSpace.instMetricSpace`,
  `MultisetSpace.instLipschitzAdd`, `MultisetSpace.instContinuousAdd`: the metrizable abelian
  topological monoid $\mathbb{N}[X]$ with canonical isometric singleton embedding `ofPoint` and
  additive equivalences to `PointedMultiset X e`, `InfiniteSymProd X e`, and
  `↥({e}ᶜ : Set X) →₀ ℕ`.

## Source correspondence

- Section 3, Definition 3.1: `multisetDistRaw`, `multisetDist`.
- Section 3, Proposition 3.2: `multisetDist_inclSym_eq_symDist`,
  `multisetDist_nonneg`, `multisetDist_self`, `multisetDist_comm`, `multisetDist_triangle`,
  `eq_of_multisetDist_eq_zero`, `multisetMetricSpace`.
- Section 3, Remark 3.3:
  `multisetDist_inclSym_eq_symDist_of_max_le`.
- Section 3, Theorem 3.4: `MultisetSpace`,
  `MultisetSpace.dist_add_le`, `MultisetSpace.instLipschitzAdd`,
  `MultisetSpace.instContinuousAdd`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_10080

/-! ### Matching distance on ordered tuples and symmetric powers -/

section SymDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Matching distance between two ordered `n`-tuples `f, g : Fin n → X`, defined as the minimum
over all permutations `σ ∈ Sₙ` of `∑ i, dist (f i) (g (σ i))`. -/
noncomputable def symTupleDist {n : ℕ} (f g : Fin n → X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, dist (f i) (g (σ i))

/-- Definitional unfolding of `symTupleDist`. -/
theorem symTupleDist_def {n : ℕ} (f g : Fin n → X) :
    symTupleDist f g =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, dist (f i) (g (σ i)) :=
  rfl

/-- `symTupleDist f g` is bounded above by `∑ i, dist (f i) (g (σ i))` for every `σ`. -/
theorem symTupleDist_le {n : ℕ} (f g : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    symTupleDist f g ≤ ∑ i : Fin n, dist (f i) (g (σ i)) :=
  Finset.inf'_le (fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (f i) (g (τ i)))
    (Finset.mem_univ σ)

/-- There exists a permutation `σ : Equiv.Perm (Fin n)` realizing `symTupleDist f g`. -/
theorem exists_perm_eq_symTupleDist {n : ℕ} (f g : Fin n → X) :
    ∃ σ : Equiv.Perm (Fin n), (∑ i : Fin n, dist (f i) (g (σ i))) = symTupleDist f g := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (f i) (g (σ i))
  exact ⟨σ, hσ.symm⟩

private theorem symTupleDist_comp_left_le {n : ℕ} (f g : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    symTupleDist (f ∘ τ) g ≤ symTupleDist f g := by
  refine Finset.le_inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, dist (f i) (g (σ i))) fun σ _ ↦ ?_
  calc
    symTupleDist (f ∘ τ) g ≤ ∑ i : Fin n, dist ((f ∘ τ) i) (g ((σ * τ) i)) :=
      symTupleDist_le (f ∘ τ) g (σ * τ)
    _ = ∑ j : Fin n, dist (f j) (g (σ j)) := Equiv.sum_comp τ fun j ↦ dist (f j) (g (σ j))

/-- Reindexing the left argument of `symTupleDist` by a permutation leaves it unchanged. -/
theorem symTupleDist_comp_left {n : ℕ} (f g : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    symTupleDist (f ∘ τ) g = symTupleDist f g := by
  refine le_antisymm (symTupleDist_comp_left_le f g τ) ?_
  have h := symTupleDist_comp_left_le (f ∘ τ) g τ⁻¹
  have hcomp : (f ∘ ⇑τ) ∘ ⇑τ⁻¹ = f := funext fun i ↦ by simp
  rwa [hcomp] at h

private theorem symTupleDist_comp_right_le {n : ℕ} (f g : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    symTupleDist f (g ∘ τ) ≤ symTupleDist f g := by
  refine Finset.le_inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦
    ∑ i : Fin n, dist (f i) (g (σ i))) fun σ _ ↦ ?_
  calc
    symTupleDist f (g ∘ τ) ≤ ∑ i : Fin n, dist (f i) ((g ∘ τ) ((τ⁻¹ * σ) i)) :=
      symTupleDist_le f (g ∘ τ) (τ⁻¹ * σ)
    _ = ∑ i : Fin n, dist (f i) (g (σ i)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.Perm.mul_apply]

/-- Reindexing the right argument of `symTupleDist` by a permutation leaves it unchanged. -/
theorem symTupleDist_comp_right {n : ℕ} (f g : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    symTupleDist f (g ∘ τ) = symTupleDist f g := by
  refine le_antisymm (symTupleDist_comp_right_le f g τ) ?_
  have h := symTupleDist_comp_right_le f (g ∘ τ) τ⁻¹
  have hcomp : (g ∘ ⇑τ) ∘ ⇑τ⁻¹ = g := funext fun i ↦ by simp
  rwa [hcomp] at h

/-- Matching distance $d_n(s, t) = \min_{\sigma \in S_n} \sum_{i=1}^n d(x_i, y_{\sigma(i)})$
on the $n$-th symmetric power `Sym X n`. -/
noncomputable def symDist {n : ℕ} (s t : Sym X n) : ℝ :=
  symTupleDist (Sym.ofFn_surjective s).choose (Sym.ofFn_surjective t).choose

/-- On `Sym.ofFn f` and `Sym.ofFn g`, `symDist` agrees with `symTupleDist f g`. -/
@[simp, grind =]
theorem symDist_ofFn {n : ℕ} (f g : Fin n → X) :
    symDist (Sym.ofFn f) (Sym.ofFn g) = symTupleDist f g := by
  have hf : Sym.ofFn (Sym.ofFn_surjective (Sym.ofFn f)).choose = Sym.ofFn f :=
    (Sym.ofFn_surjective (Sym.ofFn f)).choose_spec
  have hg : Sym.ofFn (Sym.ofFn_surjective (Sym.ofFn g)).choose = Sym.ofFn g :=
    (Sym.ofFn_surjective (Sym.ofFn g)).choose_spec
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hf
  obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hg
  have hL : (Sym.ofFn_surjective (Sym.ofFn f)).choose = f ∘ ⇑σ⁻¹ := by
    funext i
    have hi := congrFun hσ (σ⁻¹ i)
    simpa [Function.comp_apply] using hi
  have hR : (Sym.ofFn_surjective (Sym.ofFn g)).choose = g ∘ ⇑τ⁻¹ := by
    funext i
    have hi := congrFun hτ (τ⁻¹ i)
    simpa [Function.comp_apply] using hi
  rw [symDist, hL, hR, symTupleDist_comp_left, symTupleDist_comp_right]

/-- There exists a permutation `σ : Equiv.Perm (Fin n)` realizing
`symDist (Sym.ofFn f) (Sym.ofFn g)`. -/
theorem exists_perm_eq_symDist {n : ℕ} (f g : Fin n → X) :
    ∃ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, dist (f i) (g (σ i))) = symDist (Sym.ofFn f) (Sym.ofFn g) := by
  rw [symDist_ofFn]
  exact exists_perm_eq_symTupleDist f g

/-- `symDist (Sym.ofFn f) (Sym.ofFn g)` is bounded above by the permuted coordinatewise sum. -/
theorem symDist_ofFn_le {n : ℕ} (f g : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    symDist (Sym.ofFn f) (Sym.ofFn g) ≤ ∑ i : Fin n, dist (f i) (g (σ i)) := by
  rw [symDist_ofFn]
  exact symTupleDist_le f g σ

/-- `symDist` is nonnegative. -/
theorem symDist_nonneg {n : ℕ} (s t : Sym X n) : 0 ≤ symDist s t := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f g
  rw [← hσ]
  exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- `symDist s s = 0` for every `s : Sym X n`. -/
@[simp, grind =]
theorem symDist_self {n : ℕ} (s : Sym X n) : symDist s s = 0 := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  refine le_antisymm ?_ (symDist_nonneg _ _)
  calc
    symDist (Sym.ofFn f) (Sym.ofFn f) ≤ ∑ i : Fin n, dist (f i) (f ((1 : Equiv.Perm (Fin n)) i)) :=
      symDist_ofFn_le f f 1
    _ = 0 := by simp

/-- `symDist` on `Sym X 0` is `0`. -/
@[simp, grind =]
theorem symDist_zero (s t : Sym X 0) : symDist s t = 0 := by
  rw [Sym.eq_nil_of_card_zero s, Sym.eq_nil_of_card_zero t, symDist_self]

/-- On `Sym X 1`, `symDist` of singletons equals `dist`. -/
@[simp, grind =]
theorem symDist_replicate_one (x y : X) :
    symDist (Sym.replicate 1 x) (Sym.replicate 1 y) = dist x y := by
  have hx : Sym.replicate 1 x = Sym.ofFn (fun _ : Fin 1 ↦ x) := Sym.coe_injective <| by
    rw [Sym.coe_replicate, Sym.coe_ofFn, List.ofFn_succ, List.ofFn_zero]; rfl
  have hy : Sym.replicate 1 y = Sym.ofFn (fun _ : Fin 1 ↦ y) := Sym.coe_injective <| by
    rw [Sym.coe_replicate, Sym.coe_ofFn, List.ofFn_succ, List.ofFn_zero]; rfl
  rw [hx, hy, symDist_ofFn, symTupleDist_def]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ by simp)
  exact (Finset.inf'_le
    (fun τ : Equiv.Perm (Fin 1) ↦ ∑ i : Fin 1, dist x y) (Finset.mem_univ 1)).trans_eq (by simp)

/-- `symDist` is symmetric. -/
theorem symDist_comm {n : ℕ} (s t : Sym X n) : symDist s t = symDist t s := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ⟩ := exists_perm_eq_symDist g f
    calc
      symDist (Sym.ofFn f) (Sym.ofFn g) ≤ ∑ i : Fin n, dist (f i) (g (τ⁻¹ i)) :=
        symDist_ofFn_le f g τ⁻¹
      _ = ∑ j : Fin n, dist (f (τ j)) (g j) := (Equiv.sum_comp τ _).symm.trans <|
        Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ j : Fin n, dist (g j) (f (τ j)) := Finset.sum_congr rfl fun j _ ↦ dist_comm _ _
      _ = symDist (Sym.ofFn g) (Sym.ofFn f) := hτ
  · obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f g
    calc
      symDist (Sym.ofFn g) (Sym.ofFn f) ≤ ∑ i : Fin n, dist (g i) (f (σ⁻¹ i)) :=
        symDist_ofFn_le g f σ⁻¹
      _ = ∑ j : Fin n, dist (g (σ j)) (f j) := (Equiv.sum_comp σ _).symm.trans <|
        Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ j : Fin n, dist (f j) (g (σ j)) := Finset.sum_congr rfl fun j _ ↦ dist_comm _ _
      _ = symDist (Sym.ofFn f) (Sym.ofFn g) := hσ

/-- `symDist` satisfies the triangle inequality on `Sym X n`. -/
theorem symDist_triangle {n : ℕ} (s t u : Sym X n) :
    symDist s u ≤ symDist s t + symDist t u := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  obtain ⟨h, rfl⟩ := Sym.ofFn_surjective u
  obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f g
  obtain ⟨τ, hτ⟩ := exists_perm_eq_symDist g h
  calc
    symDist (Sym.ofFn f) (Sym.ofFn h) ≤ ∑ i : Fin n, dist (f i) (h ((τ * σ) i)) :=
      symDist_ofFn_le f h (τ * σ)
    _ ≤ ∑ i : Fin n, (dist (f i) (g (σ i)) + dist (g (σ i)) (h (τ (σ i)))) :=
      Finset.sum_le_sum fun i _ ↦ dist_triangle _ _ _
    _ = (∑ i : Fin n, dist (f i) (g (σ i))) + ∑ i : Fin n, dist (g (σ i)) (h (τ (σ i))) :=
      Finset.sum_add_distrib
    _ = (∑ i : Fin n, dist (f i) (g (σ i))) + ∑ j : Fin n, dist (g j) (h (τ j)) := by
      rw [Equiv.sum_comp σ fun j ↦ dist (g j) (h (τ j))]
    _ = symDist (Sym.ofFn f) (Sym.ofFn g) + symDist (Sym.ofFn g) (Sym.ofFn h) := by
      rw [hσ, hτ]

end SymDist

/-- On a metric space `X`, `symDist s t = 0` implies `s = t`. -/
theorem eq_of_symDist_eq_zero {X : Type*} [MetricSpace X] {n : ℕ} {s t : Sym X n}
    (h0 : symDist s t = 0) : s = t := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f g
  rw [h0] at hσ
  have hzero : ∀ i : Fin n, dist (f i) (g (σ i)) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ dist_nonneg)).mp hσ i (Finset.mem_univ i)
  refine Sym.ofFn_eq_ofFn_iff.mpr ⟨σ⁻¹, funext fun i ↦ ?_⟩
  have hi := dist_eq_zero.mp (hzero (σ⁻¹ i))
  have hinv : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
  change f (σ⁻¹ i) = g i
  rw [hinv] at hi
  exact hi

section SymDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Subadditivity of `symDist` under `Sym.append`. -/
theorem symDist_append_le {m n : ℕ} (s₁ t₁ : Sym X m) (s₂ t₂ : Sym X n) :
    symDist (s₁.append s₂) (t₁.append t₂) ≤ symDist s₁ t₁ + symDist s₂ t₂ := by
  obtain ⟨f₁, rfl⟩ := Sym.ofFn_surjective s₁
  obtain ⟨g₁, rfl⟩ := Sym.ofFn_surjective t₁
  obtain ⟨f₂, rfl⟩ := Sym.ofFn_surjective s₂
  obtain ⟨g₂, rfl⟩ := Sym.ofFn_surjective t₂
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_eq_symDist f₁ g₁
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_eq_symDist f₂ g₂
  let σ : Equiv.Perm (Fin (m + n)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)
  have hcast : ∀ i : Fin m, σ (Fin.castAdd n i) = Fin.castAdd n (σ₁ i) := fun i ↦ by
    simp [σ, ← finSumFinEquiv_apply_left]
  have hnat : ∀ j : Fin n, σ (Fin.natAdd m j) = Fin.natAdd m (σ₂ j) := fun j ↦ by
    simp [σ, ← finSumFinEquiv_apply_right]
  rw [← Sym.ofFn_fin_append, ← Sym.ofFn_fin_append]
  calc
    symDist (Sym.ofFn (Fin.append f₁ f₂)) (Sym.ofFn (Fin.append g₁ g₂)) ≤
        ∑ i : Fin (m + n), dist (Fin.append f₁ f₂ i) (Fin.append g₁ g₂ (σ i)) :=
      symDist_ofFn_le (Fin.append f₁ f₂) (Fin.append g₁ g₂) σ
    _ = (∑ i : Fin m, dist (Fin.append f₁ f₂ (Fin.castAdd n i))
            (Fin.append g₁ g₂ (σ (Fin.castAdd n i)))) +
        (∑ j : Fin n, dist (Fin.append f₁ f₂ (Fin.natAdd m j))
            (Fin.append g₁ g₂ (σ (Fin.natAdd m j)))) :=
      Fin.sum_univ_add (f := fun i : Fin (m + n) ↦
        dist (Fin.append f₁ f₂ i) (Fin.append g₁ g₂ (σ i)))
    _ = (∑ i : Fin m, dist (f₁ i) (g₁ (σ₁ i))) + ∑ j : Fin n, dist (f₂ j) (g₂ (σ₂ j)) := by
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.append_left, hcast, Fin.append_left]
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_right, hnat, Fin.append_right]
    _ = symDist (Sym.ofFn f₁) (Sym.ofFn g₁) + symDist (Sym.ofFn f₂) (Sym.ofFn g₂) := by
      rw [hσ₁, hσ₂]

private def permConsZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun i ↦ (σ i).succ
  invFun := Fin.cases 0 fun i ↦ (σ⁻¹ i).succ
  left_inv := Fin.cases rfl fun i ↦ by simp
  right_inv := Fin.cases rfl fun i ↦ by simp

private lemma permConsZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permConsZero σ 0 = 0 := rfl

private lemma permConsZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permConsZero σ i.succ = (σ i).succ := rfl

private def permRemoveZero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(τ i.succ).1 - 1, by
    have hne : τ i.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
    have hpos : 0 < (τ i.succ).1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    omega⟩
  invFun i := ⟨(τ.symm i.succ).1 - 1, by
    have h0inv : τ.symm 0 = 0 := by simpa using congrArg τ.symm h0.symm
    have hne : τ.symm i.succ ≠ 0 := fun h ↦
      Fin.succ_ne_zero i (τ.symm.injective (h.trans h0inv.symm))
    have hpos : 0 < (τ.symm i.succ).1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    omega⟩
  left_inv i := by
    ext
    have hne : τ i.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
    have hpos : 0 < (τ i.succ).1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    have hsucc : Fin.succ ⟨(τ i.succ).1 - 1, by omega⟩ = τ i.succ := by
      ext; simp; omega
    change (τ.symm (Fin.succ ⟨(τ i.succ).1 - 1, _⟩)).1 - 1 = i.1
    rw [hsucc, τ.symm_apply_apply]
    simp
  right_inv i := by
    ext
    have h0inv : τ.symm 0 = 0 := by simpa using congrArg τ.symm h0.symm
    have hne : τ.symm i.succ ≠ 0 := fun h ↦
      Fin.succ_ne_zero i (τ.symm.injective (h.trans h0inv.symm))
    have hpos : 0 < (τ.symm i.succ).1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    have hsucc : Fin.succ ⟨(τ.symm i.succ).1 - 1, by omega⟩ = τ.symm i.succ := by
      ext; simp; omega
    change (τ (Fin.succ ⟨(τ.symm i.succ).1 - 1, _⟩)).1 - 1 = i.1
    rw [hsucc, τ.apply_symm_apply]
    simp

private lemma succ_permRemoveZero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0)
    (i : Fin n) : (permRemoveZero τ h0 i).succ = τ i.succ := by
  ext
  have hne : τ i.succ ≠ 0 := fun h ↦ Fin.succ_ne_zero i (τ.injective (h.trans h0.symm))
  have hpos : 0 < (τ i.succ).1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  change (τ i.succ).1 - 1 + 1 = (τ i.succ).1
  omega

/-- Adjoining the same point `x : X` to two unordered `n`-tuples does not change their matching
distance: `symDist (x ::ₛ s) (x ::ₛ t) = symDist s t`. -/
@[simp, grind =]
theorem symDist_cons_cons {n : ℕ} (x : X) (s t : Sym X n) :
    symDist (x ::ₛ s) (x ::ₛ t) = symDist s t := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  rw [← Sym.ofFn_cons x f, ← Sym.ofFn_cons x g]
  let fx : Fin (n + 1) → X := Fin.cons x f
  let gx : Fin (n + 1) → X := Fin.cons x g
  change symDist (Sym.ofFn fx) (Sym.ofFn gx) = symDist (Sym.ofFn f) (Sym.ofFn g)
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist f g
    have hsum : ∑ i : Fin (n + 1), dist (fx i) (gx (permConsZero σ i)) =
        ∑ i : Fin n, dist (f i) (g (σ i)) := by
      rw [Fin.sum_univ_succ]
      simp [fx, gx, permConsZero_zero, permConsZero_succ]
    calc
      symDist (Sym.ofFn fx) (Sym.ofFn gx) ≤
          ∑ i : Fin (n + 1), dist (fx i) (gx (permConsZero σ i)) :=
        symDist_ofFn_le fx gx (permConsZero σ)
      _ = ∑ i : Fin n, dist (f i) (g (σ i)) := hsum
      _ = symDist (Sym.ofFn f) (Sym.ofFn g) := hσ
  · obtain ⟨τ, hτ⟩ := exists_perm_eq_symDist fx gx
    let τ' : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) (τ 0) * τ
    have hτ'0 : τ' 0 = 0 := by simp [τ']
    let σ : Equiv.Perm (Fin n) := permRemoveZero τ' hτ'0
    have hσ_eq : ∑ i : Fin n, dist (f i) (g (σ i)) =
        ∑ i : Fin (n + 1), dist (fx i) (gx (τ' i)) := by
      symm
      rw [Fin.sum_univ_succ]
      have hz : dist (fx 0) (gx (τ' 0)) = 0 := by simp [fx, gx, hτ'0]
      have hs : ∑ i : Fin n, dist (fx i.succ) (gx (τ' i.succ)) =
          ∑ i : Fin n, dist (f i) (g (σ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfx : fx i.succ = f i := by simp [fx]
        have hgx : gx (τ' i.succ) = g (σ i) := by
          rw [← succ_permRemoveZero τ' hτ'0 i]
          simp [gx, σ]
        rw [hfx, hgx]
      rw [hz, zero_add, hs]
    have hσ_le : symDist (Sym.ofFn f) (Sym.ofFn g) ≤
        ∑ i : Fin (n + 1), dist (fx i) (gx (τ' i)) :=
      (symDist_ofFn_le f g σ).trans_eq hσ_eq
    refine hσ_le.trans (le_trans ?_ hτ.le)
    by_cases h0 : τ 0 = 0
    · have hswap : Equiv.swap (0 : Fin (n + 1)) (τ 0) = 1 := by
        rw [h0]
        ext i
        simp
      have hτeq : τ' = τ := by simp [τ', hswap]
      rw [hτeq]
    · let k : Fin (n + 1) := τ⁻¹ 0
      have hk0 : k ≠ 0 := fun hk ↦ h0 (by simpa [k] using congrArg τ hk.symm)
      have hτ'k : τ' k = τ 0 := by simp [τ', k]
      let S : Finset (Fin (n + 1)) := (Finset.univ.erase 0).erase k
      have hkS : k ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
      have hsplit : ∀ φ : Fin (n + 1) → ℝ,
          ∑ i : Fin (n + 1), φ i = φ 0 + φ k + ∑ i ∈ S, φ i := fun φ ↦ by
        rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ 0),
          ← Finset.add_sum_erase (Finset.univ.erase 0) φ hkS, add_assoc]
      rw [hsplit (fun i ↦ dist (fx i) (gx (τ' i))),
        hsplit (fun i ↦ dist (fx i) (gx (τ i)))]
      have h0term : dist (fx 0) (gx (τ' 0)) = 0 := by simp [fx, gx, hτ'0]
      have hkterm : dist (fx k) (gx (τ' k)) ≤
          dist (fx 0) (gx (τ 0)) + dist (fx k) (gx (τ k)) := by
        have hfk : gx (τ k) = x := by simp [gx, k]
        have hf0 : fx 0 = x := by simp [fx]
        rw [hτ'k, hfk, hf0]
        linarith [dist_triangle (fx k) x (gx (τ 0)), dist_comm x (gx (τ 0))]
      have hS : ∑ i ∈ S, dist (fx i) (gx (τ' i)) =
          ∑ i ∈ S, dist (fx i) (gx (τ i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hτi0 : τ i ≠ 0 := fun h ↦ hik (τ.injective (h.trans (by simp [k])))
        have hτiτ0 : τ i ≠ τ 0 := fun h ↦ hi0 (τ.injective h)
        simp [τ', Equiv.swap_apply_of_ne_of_ne hτi0 hτiτ0]
      linarith

/-- Basepoint padding `symPad e` preserves `symDist`. -/
theorem symDist_symPad (e : X) {n : ℕ} (s t : Sym X n) :
    symDist (symPad e s) (symPad e t) = symDist s t :=
  symDist_cons_cons e s t

/-- Iterated basepoint padding preserves `symDist` for any `N ≥ max m n`. -/
theorem symDist_symPadIter_of_max_le (e : X) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (s : Sym X m) (t : Sym X n) :
    symDist (symPadIter e hm s) (symPadIter e hn t) =
      symDist (symPadIter e (le_max_left m n) s) (symPadIter e (le_max_right m n) t) := by
  have hmax : max m n ≤ N := max_le hm hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmax
  induction d generalizing N with
  | zero =>
    obtain rfl : N = max m n := by omega
    rfl
  | succ d ih =>
    let N' : ℕ := max m n + d
    have hN : N = N' + 1 := by omega
    subst hN
    have hm' : m ≤ N' := (le_max_left m n).trans (Nat.le_add_right _ d)
    have hn' : n ≤ N' := (le_max_right m n).trans (Nat.le_add_right _ d)
    rw [symPadIter_succ e hm' s, symPadIter_succ e hn' t, symDist_symPad,
      ih hm' hn' (Nat.le_add_right (max m n) d) rfl]

/-- Iterated basepoint padding to any two common lengths `N₁, N₂ ≥ max m n` gives the same
`symDist`. -/
theorem symDist_symPadIter_eq (e : X) {m n N₁ N₂ : ℕ} (hm₁ : m ≤ N₁) (hn₁ : n ≤ N₁)
    (hm₂ : m ≤ N₂) (hn₂ : n ≤ N₂) (s : Sym X m) (t : Sym X n) :
    symDist (symPadIter e hm₁ s) (symPadIter e hn₁ t) =
      symDist (symPadIter e hm₂ s) (symPadIter e hn₂ t) :=
  (symDist_symPadIter_of_max_le e hm₁ hn₁ s t).trans
    (symDist_symPadIter_of_max_le e hm₂ hn₂ s t).symm

end SymDist

/-! ### Matching distance $d_{\mathbb{N}[X]}$ on `PointedMultiset X e` -/

section MultisetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Raw matching distance between `s : Sym X m` and `t : Sym X n`, defined as the infimum over
`N ≥ m + n` of `symDist` between the basepoint-padded tuples in `Sym X N`. -/
noncomputable def multisetDistRaw (e : X) {m n : ℕ} (s : Sym X m) (t : Sym X n) : ℝ :=
  sInf { r : ℝ | ∃ (N : ℕ) (hN : m + n ≤ N),
    r = symDist (symPadIter e (le_trans (Nat.le_add_right m n) hN) s)
      (symPadIter e (le_trans (Nat.le_add_left n m) hN) t) }

/-- Definitional unfolding of `multisetDistRaw`. -/
theorem multisetDistRaw_def (e : X) {m n : ℕ} (s : Sym X m) (t : Sym X n) :
    multisetDistRaw e s t =
      sInf { r : ℝ | ∃ (N : ℕ) (hN : m + n ≤ N),
        r = symDist (symPadIter e (le_trans (Nat.le_add_right m n) hN) s)
          (symPadIter e (le_trans (Nat.le_add_left n m) hN) t) } :=
  rfl

/-- `multisetDistRaw e s t` equals `symDist (symPadIter e hm s) (symPadIter e hn t)` for every
`N ≥ max m n`. -/
theorem multisetDistRaw_eq_symDist (e : X) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (s : Sym X m) (t : Sym X n) :
    multisetDistRaw e s t = symDist (symPadIter e hm s) (symPadIter e hn t) := by
  let c : ℝ := symDist (symPadIter e hm s) (symPadIter e hn t)
  have hset : { r : ℝ | ∃ (K : ℕ) (hK : m + n ≤ K),
      r = symDist (symPadIter e (le_trans (Nat.le_add_right m n) hK) s)
        (symPadIter e (le_trans (Nat.le_add_left n m) hK) t) } = {c} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact symDist_symPadIter_eq e _ _ hm hn s t
    · rintro rfl
      exact ⟨m + n, le_rfl, (symDist_symPadIter_eq e _ _ hm hn s t).symm⟩
  rw [multisetDistRaw, hset, csInf_singleton]

theorem multisetDistRaw_congr (e : X) {p₁ q₁ p₂ q₂ : Σ n : ℕ, Sym X n}
    (hp : (symDirectLimitSetoid X e).r p₁ q₁) (hq : (symDirectLimitSetoid X e).r p₂ q₂) :
    multisetDistRaw e p₁.2 p₂.2 = multisetDistRaw e q₁.2 q₂.2 := by
  let N : ℕ := (p₁.1 + q₁.1) + (p₂.1 + q₂.1)
  have hp₁ : p₁.1 ≤ N := (Nat.le_add_right p₁.1 q₁.1).trans (Nat.le_add_right _ _)
  have hq₁ : q₁.1 ≤ N := (Nat.le_add_left q₁.1 p₁.1).trans (Nat.le_add_right _ _)
  have hp₂ : p₂.1 ≤ N := (Nat.le_add_right p₂.1 q₂.1).trans (Nat.le_add_left _ _)
  have hq₂ : q₂.1 ≤ N := (Nat.le_add_left q₂.1 p₂.1).trans (Nat.le_add_left _ _)
  have h1 : symPadIter e hp₁ p₁.2 = symPadIter e hq₁ q₁.2 := by
    rw [← symPadIter_trans e (Nat.le_add_right p₁.1 q₁.1) (Nat.le_add_right (p₁.1 + q₁.1) _),
      ← symPadIter_trans e (Nat.le_add_left q₁.1 p₁.1) (Nat.le_add_right (p₁.1 + q₁.1) _), hp]
  have h2 : symPadIter e hp₂ p₂.2 = symPadIter e hq₂ q₂.2 := by
    rw [← symPadIter_trans e (Nat.le_add_right p₂.1 q₂.1) (Nat.le_add_left (p₂.1 + q₂.1) _),
      ← symPadIter_trans e (Nat.le_add_left q₂.1 p₂.1) (Nat.le_add_left (p₂.1 + q₂.1) _), hq]
  rw [multisetDistRaw_eq_symDist e hp₁ hp₂, multisetDistRaw_eq_symDist e hq₁ hq₂, h1, h2]

/-- Matching distance $d_{\mathbb{N}[X]}$ on `PointedMultiset X e`. -/
noncomputable def multisetDist (e : X) (u v : PointedMultiset X e) : ℝ :=
  Quotient.liftOn₂ u v (fun p q ↦ multisetDistRaw e p.2 q.2)
    (fun _ _ _ _ hp hq ↦ multisetDistRaw_congr e hp hq)

/-- For any `N ≥ max m n`, `multisetDist e (inclSym e m s) (inclSym e n t)` equals
`symDist (symPadIter e hm s) (symPadIter e hn t)`. -/
theorem multisetDist_inclSym_eq_symDist_of_max_le (e : X) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (s : Sym X m) (t : Sym X n) :
    multisetDist e (inclSym e m s) (inclSym e n t) =
      symDist (symPadIter e hm s) (symPadIter e hn t) :=
  multisetDistRaw_eq_symDist e hm hn s t

/-- For any `N ≥ m + n`, `multisetDist e (inclSym e m s) (inclSym e n t)` equals
`symDist` of the `N`-padded representatives. -/
theorem multisetDist_inclSym_eq_symDist (e : X) {m n N : ℕ} (hN : m + n ≤ N)
    (s : Sym X m) (t : Sym X n) :
    multisetDist e (inclSym e m s) (inclSym e n t) =
      symDist (symPadIter e (le_trans (Nat.le_add_right m n) hN) s)
        (symPadIter e (le_trans (Nat.le_add_left n m) hN) t) :=
  multisetDistRaw_eq_symDist e _ _ s t

/-- On equal-length inclusions `Sym X n`, `multisetDist` coincides with `symDist`. -/
@[simp, grind =]
theorem multisetDist_inclSym_self_len (e : X) {n : ℕ} (s t : Sym X n) :
    multisetDist e (inclSym e n s) (inclSym e n t) = symDist s t := by
  rw [multisetDist_inclSym_eq_symDist_of_max_le e (le_refl n) (le_refl n) s t,
    symPadIter_rfl, symPadIter_rfl]

/-- `multisetDist` is nonnegative. -/
theorem multisetDist_nonneg (e : X) (u v : PointedMultiset X e) : 0 ≤ multisetDist e u v := by
  obtain ⟨m, s, rfl⟩ := exists_inclSym u
  obtain ⟨n, t, rfl⟩ := exists_inclSym v
  rw [multisetDist_inclSym_eq_symDist_of_max_le e (le_max_left m n) (le_max_right m n)]
  exact symDist_nonneg _ _

/-- `multisetDist e u u = 0` for all `u : PointedMultiset X e`. -/
@[simp, grind =]
theorem multisetDist_self (e : X) (u : PointedMultiset X e) : multisetDist e u u = 0 := by
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  rw [multisetDist_inclSym_self_len, symDist_self]

/-- `multisetDist` is symmetric. -/
theorem multisetDist_comm (e : X) (u v : PointedMultiset X e) :
    multisetDist e u v = multisetDist e v u := by
  obtain ⟨m, s, rfl⟩ := exists_inclSym u
  obtain ⟨n, t, rfl⟩ := exists_inclSym v
  rw [multisetDist_inclSym_eq_symDist_of_max_le e (le_max_left m n) (le_max_right m n),
    multisetDist_inclSym_eq_symDist_of_max_le e (le_max_right m n) (le_max_left m n),
    symDist_comm]

/-- `multisetDist` satisfies the triangle inequality. -/
theorem multisetDist_triangle (e : X) (u v w : PointedMultiset X e) :
    multisetDist e u w ≤ multisetDist e u v + multisetDist e v w := by
  obtain ⟨m, s, rfl⟩ := exists_inclSym u
  obtain ⟨n, t, rfl⟩ := exists_inclSym v
  obtain ⟨k, r, rfl⟩ := exists_inclSym w
  let N : ℕ := m + n + k
  have hm : m ≤ N := by omega
  have hn : n ≤ N := by omega
  have hk : k ≤ N := by omega
  rw [multisetDist_inclSym_eq_symDist_of_max_le e hm hk,
    multisetDist_inclSym_eq_symDist_of_max_le e hm hn,
    multisetDist_inclSym_eq_symDist_of_max_le e hn hk]
  exact symDist_triangle _ _ _

end MultisetDist

/-- On a metric space `X`, `multisetDist e u v = 0` implies `u = v`. -/
theorem eq_of_multisetDist_eq_zero {X : Type*} [MetricSpace X] {e : X} {u v : PointedMultiset X e}
    (h0 : multisetDist e u v = 0) : u = v := by
  obtain ⟨m, s, rfl⟩ := exists_inclSym u
  obtain ⟨n, t, rfl⟩ := exists_inclSym v
  rw [multisetDist_inclSym_eq_symDist_of_max_le e (le_max_left m n) (le_max_right m n)] at h0
  have heq := eq_of_symDist_eq_zero h0
  rw [← inclSym_symPadIter e (le_max_left m n) s, ← inclSym_symPadIter e (le_max_right m n) t, heq]

section MultisetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- `multisetDist` on singletons agrees with `dist` on `X`. -/
@[simp, grind =]
theorem multisetDist_ofPoint_ofPoint (e x y : X) :
    multisetDist e (ofPoint e x) (ofPoint e y) = dist x y := by
  rw [ofPoint, ofPoint, multisetDist_inclSym_self_len, symDist_replicate_one]

/-- The matching distance from `ofPoint e x` to `0` is `dist x e`. -/
@[simp, grind =]
theorem multisetDist_ofPoint_zero (e x : X) :
    multisetDist e (ofPoint e x) 0 = dist x e := by
  rw [← ofPoint_base e, multisetDist_ofPoint_ofPoint]

/-- Distance from `inclSym e n (Sym.ofFn f)` to `0` is the sum of distances to the basepoint. -/
theorem multisetDist_inclSym_zero (e : X) {n : ℕ} (f : Fin n → X) :
    multisetDist e (inclSym e n (Sym.ofFn f)) 0 = ∑ i : Fin n, dist (f i) e := by
  have h0 : (0 : PointedMultiset X e) = inclSym e n (Sym.replicate n e) :=
    (inclSym_replicate_base e n).symm
  rw [h0, multisetDist_inclSym_self_len, PaperLib.Sym.replicate_eq_ofFn, symDist_ofFn,
    symTupleDist_def]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
  exact Finset.inf'_le
    (fun τ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, dist (f i) e) (Finset.mem_univ 1)

/-- Subadditivity of `multisetDist` under addition (`1`-Lipschitzness of `+` with respect to the
$\ell^1$ product metric). -/
theorem multisetDist_add_le (e : X) (u₁ u₂ v₁ v₂ : PointedMultiset X e) :
    multisetDist e (u₁ + u₂) (v₁ + v₂) ≤ multisetDist e u₁ v₁ + multisetDist e u₂ v₂ := by
  obtain ⟨m₁, s₁, rfl⟩ := exists_inclSym u₁
  obtain ⟨m₂, s₂, rfl⟩ := exists_inclSym u₂
  obtain ⟨n₁, t₁, rfl⟩ := exists_inclSym v₁
  obtain ⟨n₂, t₂, rfl⟩ := exists_inclSym v₂
  let N₁ : ℕ := max m₁ n₁
  let N₂ : ℕ := max m₂ n₂
  have hm₁ : m₁ ≤ N₁ := le_max_left m₁ n₁
  have hn₁ : n₁ ≤ N₁ := le_max_right m₁ n₁
  have hm₂ : m₂ ≤ N₂ := le_max_left m₂ n₂
  have hn₂ : n₂ ≤ N₂ := le_max_right m₂ n₂
  rw [← inclSym_symPadIter e hm₁ s₁, ← inclSym_symPadIter e hn₁ t₁,
    ← inclSym_symPadIter e hm₂ s₂, ← inclSym_symPadIter e hn₂ t₂,
    inclSym_add, inclSym_add, multisetDist_inclSym_self_len,
    multisetDist_inclSym_self_len, multisetDist_inclSym_self_len]
  exact symDist_append_le _ _ _ _

/-- Adding a single point on both sides preserves `multisetDist`. -/
theorem multisetDist_add_ofPoint_right (e : X) (u v : PointedMultiset X e) (x : X) :
    multisetDist e (u + ofPoint e x) (v + ofPoint e x) = multisetDist e u v := by
  obtain ⟨m, s, rfl⟩ := exists_inclSym u
  obtain ⟨n, t, rfl⟩ := exists_inclSym v
  let N : ℕ := max m n
  have hm : m ≤ N := le_max_left m n
  have hn : n ≤ N := le_max_right m n
  rw [← inclSym_symPadIter e hm s, ← inclSym_symPadIter e hn t]
  have hcons : ∀ w : Sym X N,
      inclSym e N w + ofPoint e x = inclSym e (N + 1) (x ::ₛ w) := fun w ↦ by
    rw [ofPoint, inclSym_add]
    congr 1
    exact Sym.coe_injective <| by
      simp [Sym.coe_append, Sym.coe_replicate, Sym.coe_cons, add_comm (w : Multiset X)]
  rw [hcons (symPadIter e hm s), hcons (symPadIter e hn t),
    multisetDist_inclSym_self_len, multisetDist_inclSym_self_len, symDist_cons_cons]

/-- Translation invariance of `multisetDist` on the right. -/
theorem multisetDist_add_right (e : X) (u v w : PointedMultiset X e) :
    multisetDist e (u + w) (v + w) = multisetDist e u v := by
  obtain ⟨k, r, rfl⟩ := exists_inclSym w
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective r
  induction k with
  | zero =>
    rw [inclSym_zero, add_zero, add_zero]
  | succ k ih =>
    have hsplit : inclSym e (k + 1) (Sym.ofFn f) =
        inclSym e k (Sym.ofFn (Fin.tail f)) + ofPoint e (f 0) := by
      rw [ofPoint, inclSym_add]
      have h0 : Fin.cons (f 0) (Fin.tail f) = f := Fin.cons_self_tail f
      congr 1
      apply Sym.coe_injective
      rw [Sym.coe_append, Sym.coe_replicate, Multiset.replicate_one, Sym.coe_ofFn, Sym.coe_ofFn,
        ← h0, List.ofFn_succ]
      simp [add_comm]
    rw [hsplit, ← add_assoc u, ← add_assoc v, multisetDist_add_ofPoint_right, ih]

/-- Translation invariance of `multisetDist` on the left. -/
theorem multisetDist_add_left (e : X) (u v w : PointedMultiset X e) :
    multisetDist e (w + u) (w + v) = multisetDist e u v := by
  rw [add_comm w u, add_comm w v, multisetDist_add_right]

end MultisetDist

/-- Reducible metric space structure on `PointedMultiset X e` induced by `multisetDist`. Kept
reducible rather than a global instance so `PointedMultiset X e` avoids topology diamonds. -/
@[instance_reducible]
noncomputable def multisetMetricSpace (X : Type*) [MetricSpace X] (e : X) :
    MetricSpace (PointedMultiset X e) where
  dist := multisetDist e
  dist_self := multisetDist_self e
  dist_comm := multisetDist_comm e
  dist_triangle := multisetDist_triangle e
  eq_of_dist_eq_zero := eq_of_multisetDist_eq_zero

/-! ### The multiset metric space $\mathbb{N}[X]$ (`MultisetSpace X e`) -/

/-- The multiset metric space $\mathbb{N}[X]$ of a pointed metric space `(X, e)`, carrying the
matching metric $d_{\mathbb{N}[X]}$ and additive commutative monoid structure. -/
@[ext]
structure MultisetSpace (X : Type*) (e : X) where
  /-- Underlying pointed multiset in `PointedMultiset X e`. -/
  val : PointedMultiset X e

namespace MultisetSpace

/-- Additive commutative monoid structure on `MultisetSpace X e`. -/
instance instAddCommMonoid {X : Type*} {e : X} : AddCommMonoid (MultisetSpace X e) where
  zero := ⟨0⟩
  add u v := ⟨u.val + v.val⟩
  add_assoc u v w := MultisetSpace.ext (add_assoc u.val v.val w.val)
  zero_add u := MultisetSpace.ext (zero_add u.val)
  add_zero u := MultisetSpace.ext (add_zero u.val)
  add_comm u v := MultisetSpace.ext (add_comm u.val v.val)
  nsmul n u := ⟨n • u.val⟩
  nsmul_zero u := MultisetSpace.ext (zero_nsmul u.val)
  nsmul_succ n u := MultisetSpace.ext (succ_nsmul u.val n)

/-- Addition on `MultisetSpace X e` is cancellative. -/
instance instIsCancelAdd {X : Type*} {e : X} : IsCancelAdd (MultisetSpace X e) where
  add_left_cancel _ _ _ h := MultisetSpace.ext (add_left_cancel (congrArg val h))
  add_right_cancel _ _ _ h := MultisetSpace.ext (add_right_cancel (congrArg val h))

/-- `(0 : MultisetSpace X e).val = 0`. -/
@[simp, grind =]
theorem val_zero {X : Type*} {e : X} : (0 : MultisetSpace X e).val = 0 := rfl

/-- `(u + v).val = u.val + v.val`. -/
@[simp, grind =]
theorem val_add {X : Type*} {e : X} (u v : MultisetSpace X e) : (u + v).val = u.val + v.val := rfl

/-- Canonical map `Sym X n → MultisetSpace X e`. -/
def ofSym {X : Type*} (e : X) (n : ℕ) (s : Sym X n) : MultisetSpace X e := ⟨inclSym e n s⟩

/-- Definitional unfolding of `MultisetSpace.ofSym`. -/
theorem ofSym_def {X : Type*} (e : X) (n : ℕ) (s : Sym X n) : ofSym e n s = ⟨inclSym e n s⟩ := rfl

/-- `(ofSym e n s).val = inclSym e n s`. -/
@[simp, grind =]
theorem val_ofSym {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    (ofSym e n s).val = inclSym e n s := rfl

/-- Every `ofSym e n : Sym X n → MultisetSpace X e` is injective. -/
theorem ofSym_injective {X : Type*} (e : X) (n : ℕ) : Function.Injective (ofSym e n) :=
  fun _ _ h ↦ inclSym_injective e n (congrArg val h)

/-- Adjoining `e` via `Sym.cons` leaves `MultisetSpace.ofSym` unchanged. -/
@[simp, grind =]
theorem ofSym_cons_base {X : Type*} (e : X) (n : ℕ) (s : Sym X n) :
    ofSym e (n + 1) (e ::ₛ s) = ofSym e n s := MultisetSpace.ext (inclSym_cons_base e n s)

/-- Iterated basepoint padding commutes with `MultisetSpace.ofSym`. -/
@[simp, grind =]
theorem ofSym_symPadIter {X : Type*} (e : X) {m N : ℕ} (h : m ≤ N) (s : Sym X m) :
    ofSym e N (symPadIter e h s) = ofSym e m s := MultisetSpace.ext (inclSym_symPadIter e h s)

/-- Adding two `ofSym` elements concatenates them via `Sym.append`. -/
@[simp, grind =]
theorem ofSym_add {X : Type*} (e : X) (m n : ℕ) (s : Sym X m) (t : Sym X n) :
    ofSym e m s + ofSym e n t = ofSym e (m + n) (s.append t) := rfl

/-- Every element of `MultisetSpace X e` lies in `Set.range (ofSym e n)` for some `n : ℕ`. -/
theorem exists_ofSym {X : Type*} {e : X} (u : MultisetSpace X e) :
    ∃ (n : ℕ) (s : Sym X n), ofSym e n s = u :=
  let ⟨n, s, hs⟩ := exists_inclSym u.val; ⟨n, s, MultisetSpace.ext hs⟩

/-- Canonical singleton embedding `x ↦ [x]` of `X` into `MultisetSpace X e`. -/
def ofPoint {X : Type*} (e : X) (x : X) : MultisetSpace X e :=
  ⟨Papers.arxiv_2510_10080.ofPoint e x⟩

/-- Definitional unfolding of `MultisetSpace.ofPoint`. -/
theorem ofPoint_def {X : Type*} (e : X) (x : X) :
    ofPoint e x = ⟨Papers.arxiv_2510_10080.ofPoint e x⟩ := rfl

/-- `(ofPoint e x).val = Papers.arxiv_2510_10080.ofPoint e x`. -/
@[simp, grind =]
theorem val_ofPoint {X : Type*} (e : X) (x : X) :
    (ofPoint e x).val = Papers.arxiv_2510_10080.ofPoint e x := rfl

/-- `MultisetSpace.ofPoint e` sends the basepoint `e` to `0`. -/
@[simp, grind =]
theorem ofPoint_base {X : Type*} (e : X) : ofPoint e e = 0 :=
  MultisetSpace.ext (Papers.arxiv_2510_10080.ofPoint_base e)

/-- `MultisetSpace.ofPoint e : X → MultisetSpace X e` is injective. -/
theorem ofPoint_injective {X : Type*} (e : X) : Function.Injective (ofPoint e) :=
  fun _ _ h ↦ Papers.arxiv_2510_10080.ofPoint_injective e (congrArg val h)

/-- Multiplicity of `x : X` in `u : MultisetSpace X e` (`0` at `e`). -/
noncomputable def multiplicity {X : Type*} {e : X} (u : MultisetSpace X e) (x : X) : ℕ :=
  Papers.arxiv_2510_10080.multiplicity u.val x

/-- Definitional unfolding of `MultisetSpace.multiplicity`. -/
theorem multiplicity_def {X : Type*} {e : X} (u : MultisetSpace X e) (x : X) :
    u.multiplicity x = Papers.arxiv_2510_10080.multiplicity u.val x := rfl

/-- Multiplicity at `e` is `0`. -/
@[simp, grind =]
theorem multiplicity_base {X : Type*} {e : X} (u : MultisetSpace X e) : u.multiplicity e = 0 :=
  Papers.arxiv_2510_10080.multiplicity_base u.val

/-- Multiplicity of `0` is `0`. -/
@[simp, grind =]
theorem multiplicity_zero {X : Type*} {e : X} (x : X) :
    (0 : MultisetSpace X e).multiplicity x = 0 :=
  Papers.arxiv_2510_10080.multiplicity_zero x

/-- Multiplicity is additive on `MultisetSpace X e`. -/
@[simp, grind =]
theorem multiplicity_add {X : Type*} {e : X} (u v : MultisetSpace X e) (x : X) :
    (u + v).multiplicity x = u.multiplicity x + v.multiplicity x :=
  Papers.arxiv_2510_10080.multiplicity_add u.val v.val x

/-- Extensionality for `MultisetSpace X e` via multiplicities away from `e`. -/
theorem ext_multiplicity {X : Type*} {e : X} {u v : MultisetSpace X e}
    (h : ∀ x ≠ e, u.multiplicity x = v.multiplicity x) : u = v :=
  MultisetSpace.ext (PointedMultiset.ext_multiplicity h)

/-- Total non-basepoint count of `u : MultisetSpace X e`. -/
noncomputable def nonBaseCount {X : Type*} {e : X} (u : MultisetSpace X e) : ℕ :=
  Papers.arxiv_2510_10080.nonBaseCount u.val

/-- Canonical additive equivalence `MultisetSpace X e ≃+ PointedMultiset X e`. -/
def equivPointedMultiset (X : Type*) (e : X) : MultisetSpace X e ≃+ PointedMultiset X e where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Canonical additive equivalence `MultisetSpace X e ≃+ InfiniteSymProd X e`. -/
def equivInfiniteSymProd (X : Type*) (e : X) : MultisetSpace X e ≃+ InfiniteSymProd X e where
  toFun u := ⟨u.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Canonical additive equivalence `MultisetSpace X e ≃+ (↥({e}ᶜ : Set X) →₀ ℕ)`. -/
noncomputable def equivFinsupp (X : Type*) (e : X) :
    MultisetSpace X e ≃+ (↥({e}ᶜ : Set X) →₀ ℕ) :=
  (equivPointedMultiset X e).trans (pointedMultisetEquivFinsupp X e)

/-- Pseudometric space instance on `MultisetSpace X e` induced by `multisetDist`. -/
noncomputable instance instPseudoMetricSpace {X : Type*} [PseudoMetricSpace X] {e : X} :
    PseudoMetricSpace (MultisetSpace X e) where
  dist u v := multisetDist e u.val v.val
  dist_self u := multisetDist_self e u.val
  dist_comm u v := multisetDist_comm e u.val v.val
  dist_triangle u v w := multisetDist_triangle e u.val v.val w.val

/-- Metric space instance on `MultisetSpace X e` induced by `multisetDist` when `X` is a metric
space. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] {e : X} :
    MetricSpace (MultisetSpace X e) where
  eq_of_dist_eq_zero h0 := MultisetSpace.ext (eq_of_multisetDist_eq_zero h0)

/-- Evaluation of `dist` on `MultisetSpace X e`. -/
theorem dist_def {X : Type*} [PseudoMetricSpace X] {e : X} (u v : MultisetSpace X e) :
    dist u v = multisetDist e u.val v.val := rfl

/-- Evaluation of `dist` on `MultisetSpace.ofSym` elements via `symDist` of padded tuples. -/
theorem dist_ofSym_eq_symDist {X : Type*} [PseudoMetricSpace X] (e : X) {m n N : ℕ}
    (hm : m ≤ N) (hn : n ≤ N) (s : Sym X m) (t : Sym X n) :
    dist (ofSym e m s) (ofSym e n t) = symDist (symPadIter e hm s) (symPadIter e hn t) :=
  multisetDist_inclSym_eq_symDist_of_max_le e hm hn s t

/-- On equal-length inclusions, `dist` on `MultisetSpace X e` agrees with `symDist`. -/
@[simp, grind =]
theorem dist_ofSym_self_len {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ} (s t : Sym X n) :
    dist (ofSym e n s) (ofSym e n t) = symDist s t :=
  multisetDist_inclSym_self_len e s t

/-- `MultisetSpace.ofPoint e : X → MultisetSpace X e` is an isometry. -/
theorem isometry_ofPoint {X : Type*} [PseudoMetricSpace X] (e : X) :
    Isometry (ofPoint e : X → MultisetSpace X e) :=
  Isometry.of_dist_eq fun x y ↦ multisetDist_ofPoint_ofPoint e x y

/-- Distance from `ofPoint e x` to `0` is `dist x e`. -/
@[simp, grind =]
theorem dist_ofPoint_zero {X : Type*} [PseudoMetricSpace X] (e x : X) :
    dist (ofPoint e x) 0 = dist x e :=
  multisetDist_ofPoint_zero e x

/-- Distance from `ofSym e n (Sym.ofFn f)` to `0` is `∑ i, dist (f i) e`. -/
theorem dist_ofSym_zero {X : Type*} [PseudoMetricSpace X] (e : X) {n : ℕ} (f : Fin n → X) :
    dist (ofSym e n (Sym.ofFn f)) 0 = ∑ i : Fin n, dist (f i) e :=
  multisetDist_inclSym_zero e f

/-- Addition on `MultisetSpace X e` is `1`-Lipschitz with respect to the $\ell^1$ product metric:
`dist (u₁ + u₂) (v₁ + v₂) ≤ dist u₁ v₁ + dist u₂ v₂`. -/
theorem dist_add_le {X : Type*} [PseudoMetricSpace X] {e : X}
    (u₁ u₂ v₁ v₂ : MultisetSpace X e) :
    dist (u₁ + u₂) (v₁ + v₂) ≤ dist u₁ v₁ + dist u₂ v₂ :=
  multisetDist_add_le e u₁.val u₂.val v₁.val v₂.val

/-- Right translation invariance of `dist` on `MultisetSpace X e`. -/
@[simp, grind =]
theorem dist_add_right {X : Type*} [PseudoMetricSpace X] {e : X}
    (u v w : MultisetSpace X e) : dist (u + w) (v + w) = dist u v :=
  multisetDist_add_right e u.val v.val w.val

/-- Left translation invariance of `dist` on `MultisetSpace X e`. -/
@[simp, grind =]
theorem dist_add_left {X : Type*} [PseudoMetricSpace X] {e : X}
    (u v w : MultisetSpace X e) : dist (w + u) (w + v) = dist u v :=
  multisetDist_add_left e u.val v.val w.val

/-- Addition on `MultisetSpace X e` is Lipschitz (`2`-Lipschitz for Mathlib's sup product metric,
`1`-Lipschitz for the $\ell^1$ product metric). -/
instance instLipschitzAdd {X : Type*} [PseudoMetricSpace X] {e : X} :
    LipschitzAdd (MultisetSpace X e) where
  lipschitz_add := ⟨2, LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hsum : dist (p.1 + p.2) (q.1 + q.2) ≤ dist p.1 q.1 + dist p.2 q.2 :=
      dist_add_le p.1 p.2 q.1 q.2
    have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    norm_num; linarith⟩

/-- `(MultisetSpace X e, +)` is a topological abelian monoid (`ContinuousAdd`). -/
instance instContinuousAdd {X : Type*} [PseudoMetricSpace X] {e : X} :
    ContinuousAdd (MultisetSpace X e) :=
  inferInstance

end MultisetSpace

end Papers.arxiv_2510_10080
