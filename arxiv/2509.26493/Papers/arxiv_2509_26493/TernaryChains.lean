module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2509_26493.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Chains, Weighted-Chain Optimality, and Uniqueness Criteria in the Ternary Cube

This module formalizes basic chains, coordinate types, permutation orbits, and the abstract
weighted-chain optimality and uniqueness criteria in $\{0, 1, 2\}^n$ for `arXiv:2509.26493` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26493.ternaryType_sum`, `Papers.arxiv_2509_26493.card_ternaryTypeSet`,
  `Papers.arxiv_2509_26493.exists_perm_of_ternaryType_eq`,
  `Papers.arxiv_2509_26493.CubeStep.ternaryType_eq`.
- `Papers.arxiv_2509_26493.basicChainOfCoords`,
  `Papers.arxiv_2509_26493.isBasicTernaryChain_iff_exists_coords`,
  `Papers.arxiv_2509_26493.ternaryChainFamilyFinset`,
  `Papers.arxiv_2509_26493.mem_ternaryChainFamilyFinset`,
  `Papers.arxiv_2509_26493.exists_basicChain_head_of_width`,
  `Papers.arxiv_2509_26493.exists_basicChain_mem_family_getLast_eq`.
- `Papers.arxiv_2509_26493.allOnesTernary`,
  `Papers.arxiv_2509_26493.card_le_optimalTernarySet_of_weights`,
  `Papers.arxiv_2509_26493.eq_optimalTernarySet_of_weights`,
  `Papers.arxiv_2509_26493.exists_counterexample_lemma_b11111_n_eq_one`.

## Source correspondence

Source: `main.tex` (`arXiv:2509.26493`):
- `\label{section_d2_overview}` (lines 369–426), `\label{basic_definition}` (lines 403–415):
  ternary type counts, trinomials, permutations, `basicChainOfCoords`, symmetric basic chains,
  and the width-$2$ example in $\{0, 1, 2\}^5$ (line 417).
- Lines 450–494, `\label{b11111_can_be_0}` (lines 467–494): `ternaryChainFamilyFinset`,
  `card_le_optimalTernarySet_of_weights`, `eq_optimalTernarySet_of_weights` ($n \ge 2$), and
  `exists_counterexample_lemma_b11111_n_eq_one`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for the $n \ge 2$ guard in
`\label{b11111_can_be_0}` when $[(1, \dots, 1)]$ has weight $0$
(`exists_counterexample_lemma_b11111_n_eq_one`).
-/

public section
namespace Papers.arxiv_2509_26493
open scoped Finset

/-! ### Cube steps, ternary types, trinomial counts, and coordinate permutations -/

/-- For every point $x \in \{0, 1, 2\}^n$, the counts of $0$s, $1$s, and $2$s sum to $n$. -/
theorem ternaryType_sum {n : ℕ} (x : Fin n → Fin 3) :
    ternaryCount 0 x + ternaryCount 1 x + ternaryCount 2 x = n := by
  simp only [ternaryCount_apply, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n, ((if x i = 0 then 1 else 0) + (if x i = 1 then 1 else 0)) +
      (if x i = 2 then 1 else 0) = 1 := fun i ↦ by generalize x i = v; fin_cases v <;> decide
  simp [h1]

/-- The coordinate sum $|x|$ of $x \in \{0, 1, 2\}^n$ equals $b + 2c$. -/
theorem coordSum_eq_ternaryCount {n : ℕ} (x : Fin n → Fin 3) :
    coordSum x = ternaryCount 1 x + 2 * ternaryCount 2 x := by
  simp only [coordSum_apply, ternaryCount_apply, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by generalize x i = v; fin_cases v <;> decide
theorem coordSum_add_ternaryCount_zero {n : ℕ} (x : Fin n → Fin 3) :
    coordSum x + ternaryCount 0 x = n + ternaryCount 2 x := by
  have := ternaryType_sum x; have := coordSum_eq_ternaryCount x; omega
theorem coordSum_le_mul {d n : ℕ} (x : Fin n → Fin (d + 1)) : coordSum x ≤ d * n := by
  rw [coordSum_apply]
  exact (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).isLt).trans (by simp [mul_comm])
theorem ternaryType_eq_relations {n a b c : ℕ} {x : Fin n → Fin 3}
    (hx : ternaryType x = (a, b, c)) :
    a + b + c = n ∧ coordSum x = b + 2 * c ∧ coordSum x + a = n + c ∧
      Int.natAbs ((coordSum x : ℤ) - (n : ℤ)) = Int.natAbs ((a : ℤ) - (c : ℤ)) := by
  rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨rfl, rfl, rfl⟩
  have hs := ternaryType_sum x; have hc := coordSum_eq_ternaryCount x
  refine ⟨hs, hc, by omega, ?_⟩
  rw [show (coordSum x : ℤ) - n = -((ternaryCount 0 x : ℤ) - ternaryCount 2 x) by omega]
  exact Int.natAbs_neg _
theorem isTernaryLowerLayer_iff_of_ternaryType {n a b c : ℕ} {x : Fin n → Fin 3}
    (hx : ternaryType x = (a, b, c)) : IsTernaryLowerLayer n (coordSum x) ↔ c ≤ a := by
  have := (ternaryType_eq_relations hx).2.2.1; rw [isTernaryLowerLayer_iff]; omega
theorem isTernaryUpperLayer_iff_of_ternaryType {n a b c : ℕ} {x : Fin n → Fin 3}
    (hx : ternaryType x = (a, b, c)) : IsTernaryUpperLayer n (coordSum x) ↔ a ≤ c := by
  have := (ternaryType_eq_relations hx).2.2.1; rw [isTernaryUpperLayer_iff]; omega
theorem card_ternaryTypeSet_of_add_ne {n a b c : ℕ} (h : a + b + c ≠ n) :
    #(ternaryTypeSet n a b c) = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    fun _ hx ↦ h (ternaryType_eq_relations (mem_ternaryTypeSet.mp hx)).1)

/-- Exact cardinality $\binom{n}{c}\binom{n - c}{a}$ of `ternaryTypeSet n a b c` ($a+b+c=n$). -/
theorem card_ternaryTypeSet_of_add_eq {n a b c : ℕ} (h : a + b + c = n) :
    #(ternaryTypeSet n a b c) = n.choose c * (n - c).choose a := by
  let S := ((Finset.univ : Finset (Fin n)).powersetCard c).sigma
    fun s₂ ↦ (Finset.univ \ s₂).powersetCard a
  have hcardS : #S = n.choose c * (n - c).choose a := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun s₂ hs₂ ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hs₂).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact smul_eq_mul _ _
  rw [← hcardS]; refine Finset.card_bij
    (fun x _ ↦ ⟨Finset.univ.filter (fun i ↦ x i = 2), Finset.univ.filter (fun i ↦ x i = 0)⟩)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun ⟨s₂, s₀⟩ hp ↦ ?_)
  · rw [mem_ternaryTypeSet, ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨ha, _, hc⟩; rw [ternaryCount_apply] at ha hc
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hc⟩, fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hi ⊢; omega,
      ha⟩
  · rw [Sigma.mk.injEq] at heq; rcases heq with ⟨heq2, heq0⟩; ext i
    have hi2 := Finset.ext_iff.mp heq2 i; have hi0 := Finset.ext_iff.mp (eq_of_heq heq0) i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2 hi0; omega
  · rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨_, hs₂c⟩, ⟨hs₀sub, hs₀a⟩⟩
    let x : Fin n → Fin 3 := fun i ↦ if i ∈ s₀ then 0 else if i ∈ s₂ then 2 else 1
    have hf2 : Finset.univ.filter (fun i ↦ x i = 2) = s₂ := by
      ext i; have : i ∈ s₀ → i ∉ s₂ := fun hi0 ↦ (Finset.mem_sdiff.mp (hs₀sub hi0)).2
      simp only [x, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
    have hf0 : Finset.univ.filter (fun i ↦ x i = 0) = s₀ := by
      ext i; simp only [x, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
    refine ⟨x, ?_, by simp [hf2, hf0]⟩; rw [mem_ternaryTypeSet, ternaryType_apply]
    have hc0 : ternaryCount 0 x = a := by rw [ternaryCount_apply, hf0, hs₀a]
    have hc2 : ternaryCount 2 x = c := by rw [ternaryCount_apply, hf2, hs₂c]
    have hc1 : ternaryCount 1 x = b := by have := ternaryType_sum x; omega
    exact Prod.ext hc0 (Prod.ext hc1 hc2)

/-- Integer cardinality of `ternaryTypeSet n a b c` in terms of `trinomial n a c`. -/
theorem card_ternaryTypeSet (n a b c : ℕ) :
    (#(ternaryTypeSet n a b c) : ℤ) =
      if a + b + c = n then trinomial n (a : ℤ) (c : ℤ) else 0 := by
  split_ifs with h
  · rw [card_ternaryTypeSet_of_add_eq h, trinomial_natCast (by omega)]; push_cast; rfl
  · simp [card_ternaryTypeSet_of_add_ne h]
theorem card_ternaryTypeSet_eq_multinomial {n a b c : ℕ} (h : a + b + c = n) :
    #(ternaryTypeSet n a b c) = Nat.multinomial Finset.univ ![a, b, c] := by
  rw [card_ternaryTypeSet_of_add_eq h,
    show (Finset.univ : Finset (Fin 3)) = insert 2 {0, 1} by decide,
    Nat.multinomial_insert (by decide), Nat.binomial_eq_choose (by decide),
    show ∑ i ∈ ({0, 1} : Finset (Fin 3)), (![a, b, c] : Fin 3 → ℕ) i = a + b from
      Finset.sum_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show c + (a + b) = n by omega, show a + b = n - c by omega]
theorem ternaryTypeSet_nonempty {n a b c : ℕ} (h : a + b + c = n) :
    (ternaryTypeSet n a b c).Nonempty := by
  rw [← Finset.card_pos, card_ternaryTypeSet_eq_multinomial h]; exact Nat.multinomial_pos _ _
theorem trinomial_symm (n : ℕ) (a c : ℤ) : trinomial n a c = trinomial n c a := by
  by_cases h : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ)
  · rcases h with ⟨ha, hc, hsum⟩; lift a to ℕ using ha; lift c to ℕ using hc
    rw [trinomial_natCast (by exact_mod_cast hsum), trinomial_natCast (by omega)]; norm_cast
    rw [← Nat.choose_symm (by omega : c ≤ n), Nat.choose_mul (by omega : a ≤ n - c),
      show n - c - a = n - a - c by omega, Nat.choose_symm (by omega : c ≤ n - a)]
  · rw [trinomial_def, trinomial_def]; split_ifs <;> omega
theorem coordSum_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin (d + 1)) :
    coordSum (x ∘ σ) = coordSum x := by
  rw [coordSum_apply, coordSum_apply]; exact Equiv.sum_comp σ fun i ↦ (x i).val
theorem ternaryCount_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin 3)
    (x : Fin n → Fin 3) : ternaryCount v (x ∘ σ) = ternaryCount v x := by
  rw [ternaryCount_apply, ternaryCount_apply]
  exact Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)
theorem ternaryType_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 3) :
    ternaryType (x ∘ σ) = ternaryType x := by
  rw [ternaryType_apply, ternaryType_apply, ternaryCount_comp_perm, ternaryCount_comp_perm,
    ternaryCount_comp_perm]

/-- Two points in $\{0, 1, 2\}^n$ with equal `ternaryType` differ by a coordinate perm. -/
theorem exists_perm_of_ternaryType_eq {n : ℕ} {x y : Fin n → Fin 3}
    (hxy : ternaryType x = ternaryType y) : ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  rw [ternaryType_apply, ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hxy
  rcases hxy with ⟨h0, h1, h2⟩; rw [ternaryCount_apply, ternaryCount_apply] at h0 h1 h2
  let e : ∀ v : Fin 3, {i : Fin n // y i = v} ≃ {i : Fin n // x i = v} := fun v ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]; fin_cases v <;> simp_all)
  exact ⟨(Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)),
    funext fun i ↦ (e (y i) ⟨i, rfl⟩).2⟩
private theorem map_comp_perm_symm {α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → α)) : (γ.map (· ∘ σ)).map (· ∘ σ.symm) = γ := by
  rw [List.map_map]; convert List.map_id γ; funext x i; simp
theorem cubeStepAt_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (x y : Fin n → Fin (d + 1)) : CubeStepAt j (x ∘ σ) (y ∘ σ) ↔ CubeStepAt (σ j) x y := by
  rw [cubeStepAt_iff, cubeStepAt_iff]
  exact ⟨fun ⟨hoff, hj⟩ ↦ ⟨fun i hi ↦ by
      simpa using hoff (σ.symm i) (fun h ↦ hi (by simpa using congrArg σ h)), hj⟩,
    fun ⟨hoff, hj⟩ ↦ ⟨fun i hi ↦ hoff (σ i) (fun h ↦ hi (σ.injective h)), hj⟩⟩
theorem cubeStep_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → Fin (d + 1)) :
    CubeStep (x ∘ σ) (y ∘ σ) ↔ CubeStep x y := by
  rw [cubeStep_iff, cubeStep_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, (cubeStepAt_comp_perm σ j x y).mp hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by rwa [cubeStepAt_comp_perm, σ.apply_symm_apply]⟩⟩
theorem isCubeChain_map_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin (d + 1))) : IsCubeChain d n (γ.map (· ∘ σ)) ↔ IsCubeChain d n γ := by
  simp only [isCubeChain_iff, List.length_map, List.getElem_map, ne_eq, List.map_eq_nil_iff,
    cubeStep_comp_perm]
theorem isSymmetricCubeChain_map_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin (d + 1))) :
    IsSymmetricCubeChain d n (γ.map (· ∘ σ)) ↔ IsSymmetricCubeChain d n γ := by
  rw [isSymmetricCubeChain_iff, isSymmetricCubeChain_iff]
  constructor <;> rintro ⟨hne, hsum⟩ <;> exact ⟨by simpa using hne, by
    simpa only [List.head_map, List.getLast_map, coordSum_comp_perm] using hsum⟩
theorem chainWidth_map_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin (d + 1))) : chainWidth (γ.map (· ∘ σ)) = chainWidth γ := by
  rw [chainWidth_apply, chainWidth_apply]
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩) <;>
  · rw [mem_chainStepCoords] at hj ⊢; rcases hj with ⟨⟨i, hi⟩, hne⟩
    exact ⟨⟨i, by simpa using hi⟩, by simpa using hne⟩
@[simp] theorem isBasicTernaryChain_map_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin 3)) :
    IsBasicTernaryChain n (γ.map (· ∘ σ)) ↔ IsBasicTernaryChain n γ := by
  have aux : ∀ (τ : Equiv.Perm (Fin n)) (δ : List (Fin n → Fin 3)),
      IsBasicTernaryChain n δ → IsBasicTernaryChain n (δ.map (· ∘ τ)) := fun τ δ hδ ↦ by
    rw [isBasicTernaryChain_def] at hδ ⊢; rcases hδ with ⟨hc, js, hs, ht, hi0, hl0⟩
    refine ⟨(isCubeChain_map_comp_perm τ δ).mpr hc,
      fun i ↦ τ.symm (js ⟨i.val, by simpa using i.isLt⟩), fun ⟨i, hi⟩ ↦ by
        simp only [List.length_map, List.getElem_map] at hi ⊢
        rw [cubeStepAt_comp_perm, τ.apply_symm_apply]; exact hs ⟨i, hi⟩, fun i hi ↦ ?_,
      fun h0 ↦ by simp only [List.length_map] at h0; simpa [τ.apply_symm_apply] using hi0 h0,
      fun h0 ↦ by simp only [List.length_map] at h0; simpa [τ.apply_symm_apply] using hl0 h0⟩
    simp only [List.length_map] at hi; rcases ht i hi with ⟨h2, h0⟩ | heq
    · exact Or.inl (by simpa [τ.apply_symm_apply] using ⟨h2, h0⟩)
    · exact Or.inr (congrArg τ.symm heq)
  exact ⟨fun h ↦ map_comp_perm_symm σ γ ▸ aux σ.symm _ h, aux σ γ⟩
theorem isInTernaryChainFamily_map_comp_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin 3)) :
    IsInTernaryChainFamily n k (γ.map (· ∘ σ)) ↔ IsInTernaryChainFamily n k γ := by
  rw [isInTernaryChainFamily_iff, isInTernaryChainFamily_iff, isBasicTernaryChain_map_comp_perm,
    chainWidth_map_comp_perm, isSymmetricCubeChain_map_comp_perm, List.length_map]
theorem chainStartsAt_map_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (γ : List (Fin n → Fin 3)) (x : Fin n → Fin 3) :
    ChainStartsAt (γ.map (· ∘ σ)) (x ∘ σ) ↔ ChainStartsAt γ x := by
  rw [chainStartsAt_def, chainStartsAt_def]
  have hinj : Function.Injective (fun y : Fin n → Fin 3 ↦ y ∘ σ) := fun y₁ y₂ h ↦
    funext fun i ↦ by simpa using congrFun h (σ.symm i)
  constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨by simpa using hne, by
    simpa only [List.head_map, List.getLast_map, hinj.eq_iff, coordSum_comp_perm] using h⟩
theorem CubeStepAt.coordSum_eq {d n : ℕ} {j : Fin n} {x y : Fin n → Fin (d + 1)}
    (h : CubeStepAt j x y) : coordSum y = coordSum x + 1 := by
  rcases cubeStepAt_iff.mp h with ⟨hoff, hj⟩
  have hrest : ∑ i ∈ Finset.univ.erase j, (y i).val = ∑ i ∈ Finset.univ.erase j, (x i).val :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hoff i (Finset.ne_of_mem_erase hi)]
  rw [coordSum_apply, coordSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) _ _ (Finset.mem_univ j), hrest]; omega
theorem CubeStepAt.le_and_ne {d n : ℕ} {j : Fin n} {x y : Fin n → Fin (d + 1)}
    (h : CubeStepAt j x y) : x ≤ y ∧ x ≠ y := by
  rcases cubeStepAt_iff.mp h with ⟨hoff, hj⟩
  refine ⟨fun i ↦ ?_, fun heq ↦ by rw [heq] at hj; omega⟩
  rcases eq_or_ne i j with rfl | hij <;> [exact Fin.le_def.mpr (by omega); rw [hoff i hij]]
private theorem CubeStepAt.eq_update {d n : ℕ} {j : Fin n} {x y : Fin n → Fin (d + 1)}
    (h : CubeStepAt j x y) {v : Fin (d + 1)} (hv : (x j).val + 1 = v.val) :
    y = Function.update x j v := funext fun i ↦ by
  rcases eq_or_ne i j with rfl | hij
  · simp [Fin.ext ((cubeStepAt_iff.mp h).2.trans hv)]
  · rw [Function.update_of_ne hij, ((cubeStepAt_iff.mp h).1 i hij).symm]
theorem CubeStep.coordSum_eq {d n : ℕ} {x y : Fin n → Fin (d + 1)} (h : CubeStep x y) :
    coordSum y = coordSum x + 1 := (cubeStep_iff.mp h).choose_spec.coordSum_eq
theorem CubeStep.le {d n : ℕ} {x y : Fin n → Fin (d + 1)} (h : CubeStep x y) : x ≤ y :=
  (cubeStep_iff.mp h).choose_spec.le_and_ne.1
theorem CubeStep.ne {d n : ℕ} {x y : Fin n → Fin (d + 1)} (h : CubeStep x y) : x ≠ y :=
  (cubeStep_iff.mp h).choose_spec.le_and_ne.2
private theorem ternaryCount_update {n : ℕ} (x : Fin n → Fin 3) (j : Fin n) (u v : Fin 3) :
    ternaryCount v (Function.update x j u) + (if x j = v then 1 else 0) =
      ternaryCount v x + (if u = v then 1 else 0) := by
  simp only [ternaryCount_apply, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) _ _ (Finset.mem_univ j)]
  have h : ∑ i ∈ Finset.univ.erase j, (if Function.update x j u i = v then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if x i = v then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, h]; omega
private theorem ternaryCount_pos_of_eq {n : ℕ} {x : Fin n → Fin 3} {j : Fin n} {v : Fin 3}
    (h : x j = v) : 1 ≤ ternaryCount v x := by
  rw [ternaryCount_apply]; exact Finset.card_pos.mpr ⟨j, by simp [h]⟩
private theorem ternaryType_update {n a b c : ℕ} {x : Fin n → Fin 3} (j : Fin n)
    (hx : ternaryType x = (a, b, c)) (hxj : x j = 0) :
    1 ≤ a ∧ ternaryType (Function.update x j 1) = (a - 1, b + 1, c) ∧
      ternaryType (Function.update x j 2) = (a - 1, b, c + 1) := by
  rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨rfl, rfl, rfl⟩
  have u10 := ternaryCount_update x j 1 0; have u11 := ternaryCount_update x j 1 1
  have u12 := ternaryCount_update x j 1 2; have u20 := ternaryCount_update x j 2 0
  have u21 := ternaryCount_update x j 2 1; have u22 := ternaryCount_update x j 2 2
  simp (config := { decide := true }) only [hxj, ↓reduceIte] at u10 u11 u12 u20 u21 u22
  refine ⟨ternaryCount_pos_of_eq hxj, ?_, ?_⟩ <;> rw [ternaryType_apply] <;>
    simp only [Prod.mk.injEq] <;> omega

/-- Type transition under a covering step in $\{0, 1, 2\}^n$. -/
theorem CubeStep.ternaryType_eq {n a b c : ℕ} {x y : Fin n → Fin 3}
    (hstep : CubeStep x y) (hx : ternaryType x = (a, b, c)) :
    (1 ≤ a ∧ ternaryType y = (a - 1, b + 1, c)) ∨
      (1 ≤ b ∧ ternaryType y = (a, b - 1, c + 1)) := by
  rcases cubeStep_iff.mp hstep with ⟨j, hj⟩; have hjval := (cubeStepAt_iff.mp hj).2
  have hlt : (x j).val < 2 := by have := (y j).isLt; omega
  rcases (by omega : (x j).val = 0 ∨ (x j).val = 1) with h0 | h1
  · rw [hj.eq_update (v := 1) (by simp [h0])]
    obtain ⟨ha, ht1, _⟩ := ternaryType_update j hx (Fin.ext h0); exact Or.inl ⟨ha, ht1⟩
  · have hxj : x j = 1 := Fin.ext h1
    rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨rfl, rfl, rfl⟩
    have u0 := ternaryCount_update x j 2 0; have u1 := ternaryCount_update x j 2 1
    have u2 := ternaryCount_update x j 2 2
    simp (config := { decide := true }) only [hxj, ↓reduceIte] at u0 u1 u2
    refine Or.inr ⟨ternaryCount_pos_of_eq hxj, ?_⟩
    rw [hj.eq_update (v := 2) (by simp [h1]), ternaryType_apply]
    simp only [Prod.mk.injEq]; omega
theorem IsCubeChain.ne_nil {d n : ℕ} {γ : List (Fin n → Fin (d + 1))} (hγ : IsCubeChain d n γ) :
    γ ≠ [] := (isCubeChain_iff.mp hγ).1
theorem IsCubeChain.coordSum_getElem {d n : ℕ} {γ : List (Fin n → Fin (d + 1))}
    (hγ : IsCubeChain d n γ) (i : ℕ) (hi : i < γ.length) :
    coordSum (γ[i]) = coordSum (γ[0]'(List.length_pos_of_ne_nil hγ.ne_nil)) + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [((isCubeChain_iff.mp hγ).2 i hi).coordSum_eq, ih (Nat.lt_of_succ_lt hi)]; omega
theorem IsCubeChain.nodup {d n : ℕ} {γ : List (Fin n → Fin (d + 1))} (hγ : IsCubeChain d n γ) :
    γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq; simp only at heq
  have hci := hγ.coordSum_getElem i hi; have hcj := hγ.coordSum_getElem j hj
  rw [heq] at hci; ext; simp only; omega
theorem IsCubeChain.getElem_lt_and_strictDiffCount_le {d n : ℕ}
    {γ : List (Fin n → Fin (d + 1))} (hγ : IsCubeChain d n γ)
    {i j : ℕ} (hij : i < j) (hj : j < γ.length) :
    γ[i]'(Nat.lt_trans hij hj) ≤ γ[j] ∧ γ[i]'(Nat.lt_trans hij hj) ≠ γ[j] ∧
      strictDiffCount (γ[i]'(Nat.lt_trans hij hj)) (γ[j]) ≤ chainWidth γ := by
  have h_le : γ[i]'(Nat.lt_trans hij hj) ≤ γ[j] := by
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := ((isCubeChain_iff.mp hγ).2 j hj).le
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt <;>
        [exact hstep; exact le_trans (ih hlt (Nat.lt_of_succ_lt hj)) hstep]
  refine ⟨h_le, fun heq ↦ by
    have h1 := hγ.coordSum_getElem i (Nat.lt_trans hij hj); have h2 := hγ.coordSum_getElem j hj
    rw [heq] at h1; omega, ?_⟩
  rw [strictDiffCount_def, chainWidth_apply]; refine Finset.card_le_card fun c hc ↦ ?_
  rw [mem_strictDiffCoords] at hc; rw [mem_chainStepCoords]; by_contra hnot; push Not at hnot
  have heq_all : ∀ (m : ℕ) (hm : m < γ.length), i ≤ m →
      (γ[m]) c = (γ[i]'(Nat.lt_trans hij hj)) c := fun m hm him ↦ by
    induction m with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le him with rfl | hmlt; · rfl
      exact (hnot ⟨m, by omega⟩).symm.trans (ih (Nat.lt_of_succ_lt hm) (Nat.le_of_lt_succ hmlt))
  exact (ne_of_lt hc) (heq_all j hj (Nat.le_of_lt hij)).symm

/-! ### Characterization of basic chains and the candidate chain family $\mathcal{C}$ -/

/-- Explicit basic chain in $\{0, 1, 2\}^n$ starting at $x_0$ along `coords`. -/
def basicChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 3) : List (Fin n) → List (Fin n → Fin 3)
  | [] => [x₀]
  | j :: js => x₀ :: Function.update x₀ j 1 :: basicChainOfCoords (Function.update x₀ j 2) js
@[simp] theorem basicChainOfCoords_nil {n : ℕ} (x₀ : Fin n → Fin 3) :
    basicChainOfCoords x₀ [] = [x₀] := by rfl
@[simp] theorem basicChainOfCoords_cons {n : ℕ} (x₀ : Fin n → Fin 3) (j : Fin n)
    (js : List (Fin n)) : basicChainOfCoords x₀ (j :: js) =
      x₀ :: Function.update x₀ j 1 :: basicChainOfCoords (Function.update x₀ j 2) js := by rfl
@[simp] theorem length_basicChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 3) (coords : List (Fin n)) :
    (basicChainOfCoords x₀ coords).length = 2 * coords.length + 1 := by
  induction coords generalizing x₀ <;> simp [*]; omega
theorem basicChainOfCoords_ne_nil {n : ℕ} (x₀ : Fin n → Fin 3) (coords : List (Fin n)) :
    basicChainOfCoords x₀ coords ≠ [] := by cases coords <;> simp
@[simp] theorem head_basicChainOfCoords {n : ℕ} (x₀ : Fin n → Fin 3) (coords : List (Fin n))
    (hne : basicChainOfCoords x₀ coords ≠ [] := basicChainOfCoords_ne_nil x₀ coords) :
    (basicChainOfCoords x₀ coords).head hne = x₀ := by cases coords <;> rfl
theorem getLast_basicChainOfCoords_apply {n : ℕ} (x₀ : Fin n → Fin 3) (coords : List (Fin n))
    (i : Fin n)
    (hne : basicChainOfCoords x₀ coords ≠ [] := basicChainOfCoords_ne_nil x₀ coords) :
    (basicChainOfCoords x₀ coords).getLast hne i = if i ∈ coords then 2 else x₀ i := by
  induction coords generalizing x₀ with
  | nil => rfl
  | cons j js ih =>
    rw [show (basicChainOfCoords x₀ (j :: js)).getLast hne =
        (basicChainOfCoords (Function.update x₀ j 2) js).getLast (basicChainOfCoords_ne_nil _ _)
        from (List.getLast_cons (List.cons_ne_nil _ _)).trans
          (List.getLast_cons (basicChainOfCoords_ne_nil _ _)), ih (Function.update x₀ j 2)]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
private theorem cubeStepAt_update_zero_one {n : ℕ} {x₀ : Fin n → Fin 3} {j : Fin n}
    (hj : x₀ j = 0) : CubeStepAt j x₀ (Function.update x₀ j 1) :=
  cubeStepAt_iff.mpr ⟨fun _ hi ↦ by simp [Function.update_of_ne hi], by simp [hj]⟩
private theorem cubeStepAt_update_one_two {n : ℕ} (x₀ : Fin n → Fin 3) (j : Fin n) :
    CubeStepAt j (Function.update x₀ j 1) (Function.update x₀ j 2) :=
  cubeStepAt_iff.mpr ⟨fun _ hi ↦ by simp [Function.update_of_ne hi], by simp⟩
private theorem zero_on_tail_update {n : ℕ} {x₀ : Fin n → Fin 3} {j₀ : Fin n}
    {cs : List (Fin n)} (hj₀ : j₀ ∉ cs) (hz : ∀ j ∈ j₀ :: cs, x₀ j = 0) :
    ∀ j ∈ cs, Function.update x₀ j₀ 2 j = 0 := fun j hj ↦ by
  rw [Function.update_of_ne (fun e ↦ by subst e; exact hj₀ hj)]
  exact hz j (List.mem_cons_of_mem j₀ hj)
theorem isBasicTernaryChain_basicChainOfCoords {n : ℕ} {x₀ : Fin n → Fin 3}
    {coords : List (Fin n)} (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0) :
    IsBasicTernaryChain n (basicChainOfCoords x₀ coords) := by
  induction coords generalizing x₀ with
  | nil =>
    rw [basicChainOfCoords_nil, isBasicTernaryChain_def]
    exact ⟨isCubeChain_iff.mpr ⟨by simp, fun _ hi ↦ by simp at hi⟩, Fin.elim0,
      fun i ↦ Fin.elim0 i, fun _ hi ↦ by simp at hi, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | cons j₀ cs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj₀_not, hcs_nd⟩
    have hx₀j₀ : x₀ j₀ = 0 := hz j₀ List.mem_cons_self; rw [basicChainOfCoords_cons]
    set x₁ := Function.update x₀ j₀ 1; set x₂ := Function.update x₀ j₀ 2
    have ih' := ih hcs_nd (zero_on_tail_update hj₀_not hz); set γ' := basicChainOfCoords x₂ cs
    have hne' : γ' ≠ [] := basicChainOfCoords_ne_nil x₂ cs
    rw [isBasicTernaryChain_def] at ih' ⊢
    rcases ih' with ⟨_, js', hstep', htrans', hinit', hlast'⟩
    have hγ'_zero : γ'[0]'(List.length_pos_of_ne_nil hne') = x₂ := by
      rw [← List.head_eq_getElem_zero hne']; exact head_basicChainOfCoords x₂ cs
    let js : Fin ((x₀ :: x₁ :: γ').length - 1) → Fin n := fun idx ↦
      if h : idx.val = 0 ∨ idx.val = 1 then j₀ else js' ⟨idx.val - 2,
        by have hlt := idx.isLt; simp only [List.length_cons] at hlt; omega⟩
    have hstep : ∀ idx : Fin ((x₀ :: x₁ :: γ').length - 1),
        CubeStepAt (js idx) ((x₀ :: x₁ :: γ')[idx.val]) ((x₀ :: x₁ :: γ')[idx.val + 1]) := by
      rintro ⟨_ | _ | k, hi⟩
      · simpa [js, x₁] using cubeStepAt_update_zero_one hx₀j₀
      · simpa [js, x₁, x₂, hγ'_zero] using cubeStepAt_update_one_two x₀ j₀
      · simpa [js] using hstep' ⟨k, by simp only [List.length_cons] at hi; omega⟩
    refine ⟨isCubeChain_iff.mpr ⟨by simp, fun i hi ↦
        cubeStep_iff.mpr ⟨js ⟨i, by omega⟩, hstep ⟨i, by omega⟩⟩⟩, js, hstep, ?_,
      fun _ ↦ by simpa [js] using hx₀j₀, fun _ ↦ ?_⟩
    · rintro (_ | _ | k) hi; · right; simp [js]
      · exact Or.inl ⟨by simp [js, hγ'_zero, x₂],
          by simpa [js, hγ'_zero] using hinit' (by simp only [List.length_cons] at hi; omega)⟩
      · simpa [js] using htrans' k (by simp only [List.length_cons] at hi; omega)
    · have hlen_pos : 0 < γ'.length := List.length_pos_of_ne_nil hne'
      rw [← List.getLast_eq_getElem (by simp), List.getLast_cons (by simp),
        List.getLast_cons hne', List.getLast_eq_getElem hne']
      dsimp only [js]; split_ifs with h
      · simp only [List.length_cons] at h
        rw [show γ'[γ'.length - 1]'(by omega) = γ'[0]'hlen_pos by congr 1; omega, hγ'_zero]
        simp [x₂]
      · simp only [List.length_cons] at h; convert hlast' (by omega) using 2; ext; simp
private theorem exists_coords_of_isBasicTernaryChain_aux {n : ℕ} :
    ∀ (L : ℕ) (γ : List (Fin n → Fin 3)), γ.length ≤ L → IsBasicTernaryChain n γ →
      ∃ (x₀ : Fin n → Fin 3) (coords : List (Fin n)),
        coords.Nodup ∧ (∀ j ∈ coords, x₀ j = 0) ∧ γ = basicChainOfCoords x₀ coords := by
  intro L; induction L with
  | zero =>
    intro γ _ hγ
    have := List.length_pos_of_ne_nil (isBasicTernaryChain_def n γ ▸ hγ).1.ne_nil; omega
  | succ L ih =>
    intro γ hL hγ; rw [isBasicTernaryChain_def] at hγ
    rcases hγ with ⟨hchain, js, hstep, htrans, hinit, hlast⟩
    rcases γ with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩⟩
    · exact absurd rfl hchain.ne_nil
    · exact ⟨x₀, [], List.nodup_nil, by simp, rfl⟩
    · exfalso; have h0 : 0 < ([x₀, x₁] : List (Fin n → Fin 3)).length - 1 := by simp
      have hs0 := (cubeStepAt_iff.mp (hstep ⟨0, h0⟩)).2; rw [hinit h0] at hs0
      have hl0 := hlast h0
      simp only [Nat.reduceAdd, List.length_cons, List.length_nil, Nat.add_one_sub_one,
        Fin.zero_eta, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_succ,
        List.getElem_cons_zero, zero_add, tsub_self] at hs0 hl0
      rw [hl0] at hs0; exact absurd hs0 (by decide)
    · have h0 : 0 < (x₀ :: x₁ :: x₂ :: rest).length - 1 := by simp
      have h1 : 1 < (x₀ :: x₁ :: x₂ :: rest).length - 1 := by simp
      let j₀ := js ⟨0, h0⟩; have hx₀j₀ : x₀ j₀ = 0 := hinit h0
      have hx₁_eq : x₁ = Function.update x₀ j₀ 1 := (hstep ⟨0, h0⟩).eq_update (v := 1)
        (by change (x₀ j₀).val + 1 = (1 : Fin 3).val; simp [hx₀j₀])
      have hjs1 : js ⟨1, h1⟩ = j₀ := by
        rcases htrans 0 h1 with ⟨h2, _⟩ | heq; swap; · exact heq.symm
        change x₁ j₀ = 2 at h2; simp [hx₁_eq] at h2
      have hx₂_eq : x₂ = Function.update x₀ j₀ 2 :=
        ((by rw [← hjs1]; exact hstep ⟨1, h1⟩ : CubeStepAt j₀ x₁ x₂).eq_update (v := 2)
          (by simp [hx₁_eq])).trans (by simp [hx₁_eq])
      have hγ'_basic : IsBasicTernaryChain n (x₂ :: rest) := by
        rcases rest with _ | ⟨x₃, rest'⟩
        · exact isBasicTernaryChain_basicChainOfCoords List.nodup_nil (by simp)
        · rw [isBasicTernaryChain_def]
          let js' : Fin ((x₂ :: x₃ :: rest').length - 1) → Fin n :=
            fun k ↦ js ⟨k.val + 2, by simp at k ⊢; omega⟩
          have hstep' : ∀ k : Fin ((x₂ :: x₃ :: rest').length - 1), CubeStepAt (js' k)
              ((x₂ :: x₃ :: rest')[k.val]) ((x₂ :: x₃ :: rest')[k.val + 1]) :=
            fun ⟨k, hk⟩ ↦ hstep ⟨k + 2, by simp at hk ⊢; omega⟩
          refine ⟨isCubeChain_iff.mpr ⟨by simp, fun k hk ↦
              cubeStep_iff.mpr ⟨js' ⟨k, by omega⟩, hstep' ⟨k, by omega⟩⟩⟩, js', hstep',
            fun k hk ↦ htrans (k + 2) (by simp at hk ⊢; omega), fun _ ↦ ?_, fun _ ↦ ?_⟩
          · have h2 : 1 + 1 < (x₀ :: x₁ :: x₂ :: x₃ :: rest').length - 1 := by simp
            rcases htrans 1 h2 with ⟨_, h0'⟩ | heq; · exact h0'
            exfalso; have hs2 := (cubeStepAt_iff.mp (hstep ⟨2, h2⟩)).2
            rw [← heq, hjs1] at hs2; change ((x₃ j₀).val) = ((x₂ j₀).val) + 1 at hs2
            have : (x₂ j₀).val = 2 := by simp [hx₂_eq]
            have := (x₃ j₀).isLt; omega
          · rw [← List.getLast_eq_getElem (by simp),
              show (x₂ :: x₃ :: rest').getLast (by simp) =
                (x₀ :: x₁ :: x₂ :: x₃ :: rest').getLast (by simp) by simp,
              List.getLast_eq_getElem (by simp)]; exact hlast h0
      obtain ⟨x₂', cs, hcs_nd, hcs_z, hγ'_eq⟩ :=
        ih (x₂ :: rest) (by simp at hL ⊢; omega) hγ'_basic
      obtain rfl : x₂' = x₂ := by
        have hh := congrArg List.head? hγ'_eq; cases cs <;> simp at hh <;> exact hh.symm
      have hj₀_not : j₀ ∉ cs := fun hm ↦ by have h0' := hcs_z j₀ hm; simp [hx₂_eq] at h0'
      refine ⟨x₀, j₀ :: cs, List.nodup_cons.mpr ⟨hj₀_not, hcs_nd⟩, fun j hj ↦ ?_,
        by rw [basicChainOfCoords_cons, ← hx₁_eq, ← hx₂_eq, ← hγ'_eq]⟩
      rcases List.mem_cons.mp hj with rfl | hjcs; · exact hx₀j₀
      simpa [hx₂_eq, Function.update_of_ne (fun e : j = j₀ ↦ hj₀_not (e ▸ hjcs))] using
        hcs_z j hjcs

/-- Exact structural characterization of basic chains in $\{0, 1, 2\}^n$. -/
theorem isBasicTernaryChain_iff_exists_coords {n : ℕ} {γ : List (Fin n → Fin 3)} :
    IsBasicTernaryChain n γ ↔ ∃ (x₀ : Fin n → Fin 3) (coords : List (Fin n)),
      coords.Nodup ∧ (∀ j ∈ coords, x₀ j = 0) ∧ γ = basicChainOfCoords x₀ coords :=
  ⟨exists_coords_of_isBasicTernaryChain_aux γ.length γ le_rfl,
    fun ⟨_, _, hnd, hz, h⟩ ↦ h ▸ isBasicTernaryChain_basicChainOfCoords hnd hz⟩
theorem chainStepCoords_basicChainOfCoords {n : ℕ} {x₀ : Fin n → Fin 3} {coords : List (Fin n)}
    (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0) :
    chainStepCoords (basicChainOfCoords x₀ coords) = coords.toFinset := by
  induction coords generalizing x₀ with
  | nil => ext j; simp
  | cons j₀ cs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj₀_not, hcs_nd⟩
    let x₁ := Function.update x₀ j₀ 1; let x₂ := Function.update x₀ j₀ 2
    let γ' := basicChainOfCoords x₂ cs
    have hγ'_zero : γ'[0]'(by simp [γ']) = x₂ := by
      rw [← List.head_eq_getElem_zero]; exact head_basicChainOfCoords x₂ cs
    ext j; rw [basicChainOfCoords_cons, List.toFinset_cons, Finset.mem_insert,
      ← ih hcs_nd (zero_on_tail_update hj₀_not hz), mem_chainStepCoords, mem_chainStepCoords]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_ | _ | k, hi⟩, hne⟩
      · exact Or.inl (by by_contra h; exact hne (by simp [Function.update_of_ne h]))
      · left; by_contra h; apply hne; change x₁ j = (γ'[0]'(by simp [γ'])) j
        rw [hγ'_zero]; simp [x₁, x₂, Function.update_of_ne h]
      · exact Or.inr ⟨⟨k, by simp at hi ⊢; omega⟩, by simpa using hne⟩
    · rintro (rfl | ⟨⟨k, hk⟩, hne⟩)
      · exact ⟨⟨0, by simp⟩, by simp [hz _ List.mem_cons_self]⟩
      · exact ⟨⟨k + 2, by simp at hk ⊢; omega⟩, by simpa using hne⟩
theorem chainWidth_basicChainOfCoords {n : ℕ} {x₀ : Fin n → Fin 3} {coords : List (Fin n)}
    (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0) :
    chainWidth (basicChainOfCoords x₀ coords) = coords.length := by
  rw [chainWidth_apply, chainStepCoords_basicChainOfCoords hnd hz,
    List.toFinset_card_of_nodup hnd]
theorem IsBasicTernaryChain.length_eq {n : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : IsBasicTernaryChain n γ) : γ.length = 2 * chainWidth γ + 1 := by
  obtain ⟨x₀, coords, hnd, hz, rfl⟩ := isBasicTernaryChain_iff_exists_coords.mp hγ
  rw [length_basicChainOfCoords, chainWidth_basicChainOfCoords hnd hz]
theorem IsBasicTernaryChain.isCubeChain {n : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : IsBasicTernaryChain n γ) : IsCubeChain 2 n γ := (isBasicTernaryChain_def n γ ▸ hγ).1

/-- Explicit width-$2$ basic chain example in $\{0, 1, 2\}^5$. -/
def exampleBasicTernaryChain : List (Fin 5 → Fin 3) :=
  [![0, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 1, 1, 2, 0], ![1, 1, 1, 2, 0], ![2, 1, 1, 2, 0]]
theorem exampleBasicTernaryChain_def : exampleBasicTernaryChain =
    [![0, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 1, 1, 2, 0], ![1, 1, 1, 2, 0],
      ![2, 1, 1, 2, 0]] := by rfl
theorem isBasicTernaryChain_exampleBasicTernaryChain :
    IsBasicTernaryChain 5 exampleBasicTernaryChain ∧
      chainWidth exampleBasicTernaryChain = 2 := by
  have heq : exampleBasicTernaryChain =
      basicChainOfCoords (![0, 1, 1, 0, 0] : Fin 5 → Fin 3) ([3, 0] : List (Fin 5)) := by decide
  rw [heq]; exact ⟨isBasicTernaryChain_basicChainOfCoords (by decide) (by decide),
    chainWidth_basicChainOfCoords (by decide) (by decide)⟩
theorem length_coords_le_of_ternaryType {n a b c : ℕ} {x₀ : Fin n → Fin 3}
    {coords : List (Fin n)} (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0)
    (hx₀ : ternaryType x₀ = (a, b, c)) : coords.length ≤ a := by
  rw [ternaryType_apply, Prod.mk.injEq] at hx₀
  rw [← hx₀.1, ternaryCount_apply, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun j hj ↦ by simp [hz j (List.mem_toFinset.mp hj)]

/-- Type sequence along `basicChainOfCoords x₀ coords`. -/
theorem ternaryType_basicChainOfCoords_steps {n a b c : ℕ} {x₀ : Fin n → Fin 3}
    {coords : List (Fin n)} (hnd : coords.Nodup) (hz : ∀ j ∈ coords, x₀ j = 0)
    (hx₀ : ternaryType x₀ = (a, b, c)) :
    ternaryType ((basicChainOfCoords x₀ coords)[0]'(by simp)) = (a, b, c) ∧
      ∀ t : ℕ, 1 ≤ t → (ht : t ≤ coords.length) →
        ternaryType ((basicChainOfCoords x₀ coords)[2 * t - 1]'(by simp; omega)) =
            (a - t, b + 1, c + t - 1) ∧
          ternaryType ((basicChainOfCoords x₀ coords)[2 * t]'(by simp; omega)) =
            (a - t, b, c + t) := by
  refine ⟨by rw [← List.head_eq_getElem_zero (basicChainOfCoords_ne_nil x₀ coords),
      head_basicChainOfCoords]; exact hx₀, ?_⟩
  induction coords generalizing x₀ a c with
  | nil => intro t ht1 ht0; simp at ht0; omega
  | cons j₀ cs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj₀_not, hcs_nd⟩
    obtain ⟨_, hx₁_type, hx₂_type⟩ := ternaryType_update j₀ hx₀ (hz j₀ List.mem_cons_self)
    let x₂ := Function.update x₀ j₀ 2
    intro t ht1 ht_le; rcases Nat.eq_or_lt_of_le ht1 with rfl | _
    · refine ⟨hx₁_type, ?_⟩; change ternaryType ((basicChainOfCoords x₂ cs)[0]'(by simp)) = _
      rw [← List.head_eq_getElem_zero (basicChainOfCoords_ne_nil x₂ cs),
        head_basicChainOfCoords]; exact hx₂_type
    · simp only [List.length_cons] at ht_le
      obtain ⟨hodd, heven⟩ := ih hcs_nd (zero_on_tail_update hj₀_not hz) hx₂_type (t - 1)
        (by omega) (by omega)
      rw [show (basicChainOfCoords x₀ (j₀ :: cs))[2 * t - 1]'(by simp; omega) =
          (basicChainOfCoords x₂ cs)[2 * (t - 1) - 1]'(by simp; omega) by
          simp [basicChainOfCoords_cons, show 2 * t - 1 = 2 * (t - 1) - 1 + 2 by omega, x₂],
        show (basicChainOfCoords x₀ (j₀ :: cs))[2 * t]'(by simp; omega) =
          (basicChainOfCoords x₂ cs)[2 * (t - 1)]'(by simp; omega) by
          simp [basicChainOfCoords_cons, show 2 * t = 2 * (t - 1) + 2 by omega, x₂],
        hodd, heven]
      exact ⟨by ext <;> simp <;> omega, by ext <;> simp <;> omega⟩
theorem IsBasicTernaryChain.ternaryType_getLast {n a b c : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : IsBasicTernaryChain n γ) (hne : γ ≠ [])
    (hx₀ : ternaryType (γ.head hne) = (a, b, c)) : chainWidth γ ≤ a ∧
      ternaryType (γ.getLast hne) = (a - chainWidth γ, b, c + chainWidth γ) := by
  obtain ⟨x₀, coords, hnd, hz, rfl⟩ := isBasicTernaryChain_iff_exists_coords.mp hγ
  rw [head_basicChainOfCoords] at hx₀; rw [chainWidth_basicChainOfCoords hnd hz]
  refine ⟨length_coords_le_of_ternaryType hnd hz hx₀, ?_⟩
  rcases coords.eq_nil_or_concat with rfl | ⟨_, _, hconcat⟩; · simpa using hx₀
  rw [show (basicChainOfCoords x₀ coords).getLast hne =
    (basicChainOfCoords x₀ coords)[2 * coords.length]'(by simp) by
      rw [List.getLast_eq_getElem]; congr 1; simp]
  exact ((ternaryType_basicChainOfCoords_steps hnd hz hx₀).2 coords.length
    (by rw [hconcat]; simp) le_rfl).2
theorem IsBasicTernaryChain.isSymmetricCubeChain_iff_ternaryType {n a b c : ℕ}
    {γ : List (Fin n → Fin 3)} (hγ : IsBasicTernaryChain n γ) (hne : γ ≠ [])
    (hx₀ : ternaryType (γ.head hne) = (a, b, c)) :
    (IsSymmetricCubeChain 2 n γ ↔ ternaryType (γ.getLast hne) = (c, b, a)) ∧
      (IsSymmetricCubeChain 2 n γ ↔ c ≤ a ∧ a - c = chainWidth γ) := by
  obtain ⟨hw_le, hlast_type⟩ := hγ.ternaryType_getLast hne hx₀
  obtain ⟨_, hc_head, _, _⟩ := ternaryType_eq_relations hx₀
  obtain ⟨_, hc_last, _, _⟩ := ternaryType_eq_relations hlast_type
  have hsymm_iff : IsSymmetricCubeChain 2 n γ ↔ c ≤ a ∧ a - c = chainWidth γ := by
    rw [isSymmetricCubeChain_iff]; exact ⟨fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨hne, by omega⟩⟩
  refine ⟨?_, hsymm_iff⟩; rw [hsymm_iff, hlast_type, Prod.mk.injEq, Prod.mk.injEq]; omega

/-- Finite set of all chains in $\{0, 1, 2\}^n$ in the candidate family $\mathcal{C}$. -/
def ternaryChainFamilyFinset (n k : ℕ) : Finset (List (Fin n → Fin 3)) :=
  ((Finset.range (k + 1)).biUnion fun w ↦
    (Finset.univ : Finset ((Fin n → Fin 3) × (Fin w → Fin n))).filter
      (fun p ↦ (List.ofFn p.2).Nodup ∧ ∀ i : Fin w, p.1 (p.2 i) = 0) |>.image
        fun p ↦ basicChainOfCoords p.1 (List.ofFn p.2)).filter fun γ ↦
    if hne : γ ≠ [] then chainWidth γ = k ∨
      (coordSum (γ.head hne) + coordSum (γ.getLast hne) = 2 * n ∧ chainWidth γ < k) else False
theorem ternaryChainFamilyFinset_def (n k : ℕ) : ternaryChainFamilyFinset n k =
    ((Finset.range (k + 1)).biUnion fun w ↦
      (Finset.univ : Finset ((Fin n → Fin 3) × (Fin w → Fin n))).filter
        (fun p ↦ (List.ofFn p.2).Nodup ∧ ∀ i : Fin w, p.1 (p.2 i) = 0) |>.image
          fun p ↦ basicChainOfCoords p.1 (List.ofFn p.2)).filter fun γ ↦
      if hne : γ ≠ [] then chainWidth γ = k ∨
        (coordSum (γ.head hne) + coordSum (γ.getLast hne) = 2 * n ∧ chainWidth γ < k)
      else False := by rfl
@[simp] theorem mem_ternaryChainFamilyFinset {n k : ℕ} {γ : List (Fin n → Fin 3)} :
    γ ∈ ternaryChainFamilyFinset n k ↔ IsInTernaryChainFamily n k γ := by
  rw [ternaryChainFamilyFinset_def, Finset.mem_filter, isInTernaryChainFamily_iff]; constructor
  · rintro ⟨hmem, hcond⟩; rcases Finset.mem_biUnion.mp hmem with ⟨w, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨p, hf_mem, rfl⟩
    rcases Finset.mem_filter.mp hf_mem with ⟨_, hnd, hz⟩
    have hbasic := isBasicTernaryChain_basicChainOfCoords hnd fun j hj ↦
      let ⟨i, hi⟩ := List.mem_ofFn.mp hj; hi ▸ hz i
    have hne := basicChainOfCoords_ne_nil p.1 (List.ofFn p.2)
    rw [dite_eq_left_of_eq_true (eq_true hne)] at hcond; have hlen := hbasic.length_eq
    rcases hcond with hwk | ⟨hsymm, hwlt⟩ <;> [exact ⟨hbasic, Or.inl ⟨hwk, by omega⟩⟩;
      exact ⟨hbasic, Or.inr ⟨isSymmetricCubeChain_iff.mpr ⟨hne, hsymm⟩, by omega, by omega⟩⟩]
  · rintro ⟨hbasic, hfam⟩; have hlen := hbasic.length_eq
    have hw_le : chainWidth γ ≤ k := by rcases hfam with ⟨hw, _⟩ | ⟨_, hw, _⟩ <;> omega
    obtain ⟨x₀, coords, hnd, hz, rfl⟩ := isBasicTernaryChain_iff_exists_coords.mp hbasic
    have hcw := chainWidth_basicChainOfCoords hnd hz
    refine ⟨Finset.mem_biUnion.mpr ⟨coords.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨⟨x₀, fun i : Fin coords.length ↦ coords[i.val]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.ofFn_getElem] using hnd,
          fun i ↦ hz _ (List.getElem_mem _)⟩, by simp [List.ofFn_getElem]⟩⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true (basicChainOfCoords_ne_nil x₀ coords))]
    rcases hfam with ⟨hw, _⟩ | ⟨hsymm, _, hlt⟩ <;>
      [exact Or.inl hw; exact Or.inr ⟨(isSymmetricCubeChain_iff.mp hsymm).2, by omega⟩]
theorem singleton_mem_ternaryChainFamilyFinset {n k : ℕ} {x : Fin n → Fin 3}
    (hx : coordSum x = n) : [x] ∈ ternaryChainFamilyFinset n k := by
  rw [mem_ternaryChainFamilyFinset, isInTernaryChainFamily_iff]
  have hcw : chainWidth [x] = 0 :=
    chainWidth_basicChainOfCoords (x₀ := x) (coords := []) List.nodup_nil (by simp)
  refine ⟨isBasicTernaryChain_basicChainOfCoords List.nodup_nil (by simp), ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | _; · exact Or.inl ⟨hcw, rfl⟩
  refine Or.inr ⟨isSymmetricCubeChain_iff.mpr ⟨by simp, ?_⟩, by rw [hcw]; omega, by simp; omega⟩
  rw [List.head_cons, List.getLast_singleton, hx]; omega

/-- The modular set $B = \{x : |x| \equiv n \pmod{2k + 1}\}$ is a bounded-width antichain. -/
theorem isBoundedWidthAntichain_optimalTernarySet (n k : ℕ) :
    IsBoundedWidthAntichain 2 n k (optimalTernarySet n k) := by
  rw [isBoundedWidthAntichain_iff]; intro x hx y hy hne hxy; rw [mem_optimalTernarySet] at hx hy
  have hcoord_lt : coordSum x < coordSum y := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ < y i₀ := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ le_antisymm (hxy i) (hall i))
    rw [coordSum_apply, coordSum_apply]
    exact Finset.sum_lt_sum (fun i _ ↦ Fin.val_le_of_le (hxy i))
      ⟨i₀, Finset.mem_univ i₀, Fin.lt_def.mp hi₀⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    show (y i).val ≤ (x i).val + if i ∈ strictDiffCoords x y then 2 else 0 by
      split_ifs with hi
      · have := (y i).isLt; omega
      · rw [mem_strictDiffCoords, not_lt] at hi
        have := Fin.val_le_of_le (hxy i); have := Fin.val_le_of_le hi; omega
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_comm, ← coordSum_apply, ← coordSum_apply] at hsum
  rw [strictDiffCount_def]; dsimp only
  have := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' (Nat.le_of_lt hcoord_lt)).mp (hx.trans hy.symm)); omega
theorem card_filter_mem_chain_le_one_of_chainWidth_le {d n k : ℕ}
    {A : Finset (Fin n → Fin (d + 1))} (hA : IsBoundedWidthAntichain d n k A)
    {γ : List (Fin n → Fin (d + 1))} (hchain : IsCubeChain d n γ) (hw : chainWidth γ ≤ k) :
    #(A.filter (· ∈ γ)) ≤ 1 := by
  have aux : ∀ {i j : ℕ} (hij : i < j) (hj : j < γ.length),
      γ[i]'(Nat.lt_trans hij hj) ∈ A → γ[j] ∈ A → False := fun hij hj hiA hjA ↦ by
    obtain ⟨hle, hne', hcnt⟩ := hchain.getElem_lt_and_strictDiffCount_le hij hj
    have := (isBoundedWidthAntichain_iff.mp hA) _ hiA _ hjA hne' hle; omega
  rw [Finset.card_le_one_iff]; intro x y hx hy; rw [Finset.mem_filter] at hx hy; by_contra hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.2
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.2
  rcases Nat.lt_or_gt_of_ne (fun e : i = j ↦ hne (by subst e; rfl)) with hij | hji <;>
    [exact aux hij hj hx.1 hy.1; exact aux hji hi hy.1 hx.1]
theorem card_filter_mem_chain_le_one {n k : ℕ} {A : Finset (Fin n → Fin 3)}
    (hA : IsBoundedWidthAntichain 2 n k A) {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) : #(A.filter (· ∈ γ)) ≤ 1 := by
  obtain ⟨hbasic, hfam⟩ := isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ)
  exact card_filter_mem_chain_le_one_of_chainWidth_le hA hbasic.isCubeChain
    (by rcases hfam with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega)

/-- Every chain $\gamma \in \mathcal{C}$ meets `optimalTernarySet n k` in a unique element. -/
theorem existsUnique_mem_optimalTernarySet_and_mem_chain {n k : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) : ∃! x, x ∈ optimalTernarySet n k ∧ x ∈ γ := by
  have hle1 := card_filter_mem_chain_le_one (isBoundedWidthAntichain_optimalTernarySet n k) hγ
  suffices hex : ∃ x, x ∈ optimalTernarySet n k ∧ x ∈ γ from let ⟨x, hx⟩ := hex
    ⟨x, hx, fun y hy ↦ Finset.card_le_one_iff.mp hle1
      (Finset.mem_filter.mpr hy) (Finset.mem_filter.mpr hx)⟩
  obtain ⟨hbasic, hfam⟩ := isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ)
  have hchain := hbasic.isCubeChain; have hne := hchain.ne_nil
  let m₀ := coordSum (γ[0]'(List.length_pos_of_ne_nil hne))
  rcases hfam with ⟨_, hlen⟩ | ⟨hsymm, _, _⟩
  · let q := 2 * k + 1; let r := (n % q + q - m₀ % q) % q
    have hr : r < γ.length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
    refine ⟨γ[r], ?_, List.getElem_mem hr⟩
    rw [mem_optimalTernarySet, hchain.coordSum_getElem r hr]; dsimp only [q, r]
    have := Nat.mod_lt m₀ (by omega : 0 < 2 * k + 1)
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show m₀ % (2 * k + 1) + (n % (2 * k + 1) + (2 * k + 1) - m₀ % (2 * k + 1)) =
        n % (2 * k + 1) + (2 * k + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))]
  · have hlen_eq := hbasic.length_eq; let w := chainWidth γ
    obtain ⟨_, hsum⟩ := isSymmetricCubeChain_iff.mp hsymm
    rw [List.head_eq_getElem_zero, show γ.getLast hne = γ[2 * w]'(by omega) by
      rw [List.getLast_eq_getElem]; congr 1; omega,
      hchain.coordSum_getElem (2 * w) (by omega)] at hsum
    exact ⟨γ[w]'(by omega), by rw [mem_optimalTernarySet, hchain.coordSum_getElem w (by omega),
      show coordSum γ[0] + w = n by omega], List.getElem_mem (by omega)⟩
theorem card_filter_optimalTernarySet_mem_chain {n k : ℕ} {γ : List (Fin n → Fin 3)}
    (hγ : γ ∈ ternaryChainFamilyFinset n k) :
    #((optimalTernarySet n k).filter (· ∈ γ)) = 1 := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_mem_optimalTernarySet_and_mem_chain hγ
  exact Finset.card_eq_one.mpr ⟨x, Finset.ext fun y ↦ by
    simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨huniq y, fun h ↦ h ▸ hx⟩⟩

/-! ### Weighted-chain optimality, uniqueness, and the $n = 1$ boundary counterexample -/

/-- All-ones center point $(1, 1, \dots, 1) \in \{0, 1, 2\}^n$. -/
def allOnesTernary (n : ℕ) : Fin n → Fin 3 := fun _ ↦ 1
theorem allOnesTernary_def (n : ℕ) : allOnesTernary n = fun _ ↦ 1 := by rfl
@[simp] theorem allOnesTernary_apply (n : ℕ) (i : Fin n) : allOnesTernary n i = 1 := by rfl
theorem coordSum_allOnesTernary (n : ℕ) : coordSum (allOnesTernary n) = n := by
  simp [coordSum_apply]
theorem ternaryType_allOnesTernary (n : ℕ) : ternaryType (allOnesTernary n) = (0, n, 0) := by
  simp [ternaryType_apply, ternaryCount_apply]
theorem eq_allOnesTernary_iff {n : ℕ} {x : Fin n → Fin 3} :
    x = allOnesTernary n ↔ ternaryType x = (0, n, 0) := by
  refine ⟨fun h ↦ h ▸ ternaryType_allOnesTernary n, fun h ↦ funext fun i ↦ ?_⟩
  rw [ternaryType_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  have h0 : x i ≠ 0 := fun hi ↦ by have := ternaryCount_pos_of_eq hi; omega
  have h2 : x i ≠ 2 := fun hi ↦ by have := ternaryCount_pos_of_eq hi; omega
  rw [allOnesTernary_apply]; generalize x i = v at h0 h2; fin_cases v <;> simp_all
private theorem sum_card_filter_mul_weight {𝕜 : Type*} [CommSemiring 𝕜]
    {n k : ℕ} {w : List (Fin n → Fin 3) → 𝕜}
    (hw_sum : ∀ x : Fin n → Fin 3,
      (∑ γ ∈ (ternaryChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    (A : Finset (Fin n → Fin 3)) :
    (#A : 𝕜) = ∑ γ ∈ ternaryChainFamilyFinset n k, (#(A.filter (· ∈ γ)) : 𝕜) * w γ := by
  have h1 : (#A : 𝕜) =
      ∑ x ∈ A, ∑ γ ∈ ternaryChainFamilyFinset n k, if x ∈ γ then w γ else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.cast_one, ← hw_sum x, Finset.sum_filter]
  rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Non-negative chain weights summing to $1$ at every point imply that `optimalTernarySet n k`
has maximum cardinality among all bounded-width antichains in $\{0, 1, 2\}^n$. -/
theorem card_le_optimalTernarySet_of_weights {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n k : ℕ} {w : List (Fin n → Fin 3) → 𝕜}
    (hw_nonneg : ∀ γ ∈ ternaryChainFamilyFinset n k, 0 ≤ w γ)
    (hw_sum : ∀ x : Fin n → Fin 3,
      (∑ γ ∈ (ternaryChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    {A : Finset (Fin n → Fin 3)} (hA : IsBoundedWidthAntichain 2 n k A) :
    #A ≤ #(optimalTernarySet n k) := by
  have hle : (#A : 𝕜) ≤ (#(optimalTernarySet n k) : 𝕜) := by
    rw [sum_card_filter_mul_weight hw_sum A, sum_card_filter_mul_weight hw_sum _]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    rw [card_filter_optimalTernarySet_mem_chain hγ, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_mem_chain_le_one hA hγ)
      (hw_nonneg γ hγ)
  exact_mod_cast hle
private def revPoint {n : ℕ} (x : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i ↦ ⟨2 - (x i).val, by omega⟩
private theorem revPoint_revPoint {n : ℕ} (x : Fin n → Fin 3) : revPoint (revPoint x) = x :=
  funext fun i ↦ Fin.ext (by dsimp [revPoint]; have := (x i).isLt; omega)
private theorem revPoint_inj {n : ℕ} : Function.Injective (@revPoint n) :=
  Function.LeftInverse.injective revPoint_revPoint
private theorem revPoint_ones (n : ℕ) : revPoint (allOnesTernary n) = allOnesTernary n :=
  funext fun _ ↦ Fin.ext (by simp [revPoint])
private theorem coordSum_revPoint {n : ℕ} (x : Fin n → Fin 3) :
    coordSum (revPoint x) = 2 * n - coordSum x := by
  have : coordSum (revPoint x) + coordSum x = 2 * n := by
    rw [coordSum_apply, coordSum_apply, ← Finset.sum_add_distrib]
    simp [show ∀ i : Fin n, (revPoint x i).val + (x i).val = 2 from
      fun i ↦ by dsimp [revPoint]; have := (x i).isLt; omega, mul_comm]
  omega
private theorem le_revPoint_iff {n : ℕ} {x y : Fin n → Fin 3} :
    revPoint y ≤ revPoint x ↔ x ≤ y := by
  have h : ∀ {a b : Fin n → Fin 3}, a ≤ b → revPoint b ≤ revPoint a := fun {a b} hab i ↦
    Fin.le_def.mpr (by have := Fin.le_def.mp (hab i); have := (a i).isLt
                       have := (b i).isLt; dsimp [revPoint]; omega)
  exact ⟨fun hyx ↦ by simpa [revPoint_revPoint] using h hyx, h⟩
private theorem strictDiffCount_revPoint {n : ℕ} (x y : Fin n → Fin 3) :
    strictDiffCount (revPoint y) (revPoint x) = strictDiffCount x y := by
  rw [strictDiffCount_apply, strictDiffCount_apply]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, revPoint]
  have := (x i).isLt; have := (y i).isLt; omega
private theorem not_bwa_of_rev {n k : ℕ} {B' : Finset (Fin n → Fin 3)}
    (hB' : IsBoundedWidthAntichain 2 n k B') {v y : Fin n → Fin 3}
    (hyB : revPoint y ∈ B') (hvB : v ∈ B') (huy : revPoint v ≤ y)
    (hne : revPoint v ≠ y) (hcnt : strictDiffCount (revPoint v) y ≤ k) : False := by
  have := (isBoundedWidthAntichain_iff.mp hB') (revPoint y) hyB v hvB
    (fun e ↦ hne (revPoint_inj (e.trans (revPoint_revPoint v).symm)).symm)
    (by rw [← revPoint_revPoint v, le_revPoint_iff]; exact huy)
  rw [← strictDiffCount_revPoint (revPoint v) y, revPoint_revPoint] at hcnt; omega
private theorem exists_middle_cover_of_le_allOnes {n k : ℕ} (hn : 2 ≤ n) {u : Fin n → Fin 3}
    (hle : u ≤ allOnesTernary n) (hne : u ≠ allOnesTernary n)
    (hcnt : strictDiffCount u (allOnesTernary n) ≤ k) :
    ∃ y : Fin n → Fin 3, coordSum y = n ∧ y ≠ allOnesTernary n ∧
      u ≤ y ∧ u ≠ y ∧ strictDiffCount u y ≤ k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ = 0 := by
    by_contra hall; push Not at hall; refine hne (funext fun i ↦ Fin.ext ?_)
    have := Fin.le_def.mp (hle i); have : (u i).val ≠ 0 := fun h0 ↦ hall i (Fin.ext h0)
    simp only [allOnesTernary_apply, Fin.val_one] at *; omega
  let i₁ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁ : i₁ ≠ i₀ := fun e ↦ by
    have hv := congrArg Fin.val e; by_cases h0 : i₀.val = 0 <;> simp [i₁, h0] at hv; omega
  let y : Fin n → Fin 3 := fun i ↦ if i = i₀ then 0 else if i = i₁ then 2 else 1
  have hz1 : CubeStepAt i₁ (allOnesTernary n) (Function.update (allOnesTernary n) i₁ 2) :=
    cubeStepAt_iff.mpr ⟨fun _ h ↦ by simp [Function.update_of_ne h], by simp⟩
  have hyz : CubeStepAt i₀ y (Function.update (allOnesTernary n) i₁ 2) := cubeStepAt_iff.mpr
    ⟨fun i h ↦ by by_cases h1 : i = i₁ <;> simp [y, h, h1, hi₁, Function.update_of_ne],
      by simp [y, hi₁.symm]⟩
  have hy_sum : coordSum y = n := by
    have := hz1.coordSum_eq; have := hyz.coordSum_eq; rw [coordSum_allOnesTernary] at *; omega
  refine ⟨y, hy_sum, fun e ↦ by have := congrFun e i₁; simp [y, hi₁] at this, fun i ↦ ?_,
    fun e ↦ by have h1 := Fin.le_def.mp (hle i₁); rw [e] at h1; simp [y, hi₁] at h1, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | h0; · simp [y, hi₀]
    rcases eq_or_ne i i₁ with rfl | h1
    · simp only [y, hi₁, ↓reduceIte]; exact Fin.le_def.mpr (by have := (u i₁).isLt; omega)
    · simpa [y, h0, h1] using hle i
  · have hi₀_m : i₀ ∈ strictDiffCoords u (allOnesTernary n) := by simp [hi₀]
    have hsub : strictDiffCoords u y ⊆
        insert i₁ ((strictDiffCoords u (allOnesTernary n)).erase i₀) := fun i hi ↦ by
      rw [mem_strictDiffCoords] at hi; rcases eq_or_ne i i₁ with rfl | h1; · simp
      have h0 : i ≠ i₀ := fun e ↦ by subst e; simp [y, hi₀] at hi
      simp only [y, h0, h1, ↓reduceIte] at hi
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, by simpa using hi⟩)
    rw [strictDiffCount_def] at hcnt ⊢; dsimp only at hcnt ⊢
    have : 0 < #(strictDiffCoords u (allOnesTernary n)) := Finset.card_pos.mpr ⟨i₀, hi₀_m⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_of_mem hi₀_m] at this; omega
private theorem exists_gt_in_layer {n k d : ℕ} {u : Fin n → Fin 3}
    (hd1 : 1 ≤ d) (hdk : d ≤ 2 * k) (hsum : coordSum u + d ≤ n) :
    ∃ z : Fin n → Fin 3,
      coordSum z = coordSum u + d ∧ u ≤ z ∧ u ≠ z ∧ strictDiffCount u z ≤ k := by
  obtain ⟨S, hS_sub, hS_c⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i : Fin n ↦ u i = 0) (n := (d + 1) / 2)
    (by rw [← ternaryCount_apply]; have := coordSum_add_ternaryCount_zero u; omega)
  have hz : ∀ j ∈ S.toList, u j = 0 := fun j hj ↦
    (Finset.mem_filter.mp (hS_sub (Finset.mem_toList.mp hj))).2
  have hc := (isBasicTernaryChain_basicChainOfCoords S.nodup_toList hz).isCubeChain
  have hlt : d < (basicChainOfCoords u S.toList).length := by simp [hS_c]; omega
  have h0 : (basicChainOfCoords u S.toList)[0]'(by omega) = u := by
    rw [← List.head_eq_getElem_zero]; exact head_basicChainOfCoords u S.toList
  obtain ⟨hle, hne, hcnt⟩ := hc.getElem_lt_and_strictDiffCount_le (by omega : 0 < d) hlt
  rw [h0] at hle hne hcnt
  rw [chainWidth_basicChainOfCoords S.nodup_toList hz, Finset.length_toList, hS_c] at hcnt
  exact ⟨_, by rw [hc.coordSum_getElem d hlt, h0], hle, hne, by omega⟩
/-- Existence of a basic chain in `ternaryChainFamilyFinset n k` of width `w` starting at `x`. -/
theorem exists_basicChain_head_of_width {n k w : ℕ} {x : Fin n → Fin 3}
    (hwk : w ≤ k) (hw0 : w ≤ ternaryCount 0 x) (hfam : w = k ∨ coordSum x + w = n) :
    ∃ γ ∈ ternaryChainFamilyFinset n k, ∃ hne : γ ≠ [],
      IsCubeChain 2 n γ ∧ γ.length = 2 * w + 1 ∧
      γ.head hne = x ∧ coordSum (γ.getLast hne) = coordSum x + 2 * w := by
  rw [ternaryCount_apply] at hw0; obtain ⟨S, hS_sub, hS_c⟩ := Finset.exists_subset_card_eq hw0
  have hlen : S.toList.length = w := by simp [hS_c]
  have hz : ∀ j ∈ S.toList, x j = 0 := fun j hj ↦
    (Finset.mem_filter.mp (hS_sub (Finset.mem_toList.mp hj))).2
  let γ := basicChainOfCoords x S.toList; have hne := basicChainOfCoords_ne_nil x S.toList
  have hbasic := isBasicTernaryChain_basicChainOfCoords S.nodup_toList hz
  have hchain := hbasic.isCubeChain
  have hcw : chainWidth γ = w := by rw [chainWidth_basicChainOfCoords S.nodup_toList hz, hlen]
  have hlast_sum : coordSum (γ.getLast hne) = coordSum x + 2 * w := by
    rw [List.getLast_eq_getElem hne,
      show γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) =
        γ[2 * w]'(by simp [γ, hlen]) by congr 1; simp [γ, hlen],
      hchain.coordSum_getElem (2 * w) (by simp [hlen]),
      ← List.head_eq_getElem_zero hne, head_basicChainOfCoords]
  refine ⟨γ, mem_ternaryChainFamilyFinset.mpr (isInTernaryChainFamily_iff.mpr ⟨hbasic, ?_⟩),
    hne, hchain, by simp [γ, hlen], head_basicChainOfCoords x S.toList, hlast_sum⟩
  rcases eq_or_lt_of_le hwk with rfl | hwlt; · exact Or.inl ⟨hcw, by simp [γ, hlen]⟩
  have := hfam.resolve_left (ne_of_lt hwlt)
  refine Or.inr ⟨isSymmetricCubeChain_iff.mpr ⟨hne, ?_⟩, by omega, by simp [γ, hlen]; omega⟩
  rw [head_basicChainOfCoords, hlast_sum]; omega
/-- Existence of a basic chain in `ternaryChainFamilyFinset n k` of width `k` ending at `x`. -/
theorem exists_basicChain_mem_family_getLast_eq {n k : ℕ} {x : Fin n → Fin 3}
    (hc2 : k ≤ ternaryCount 2 x) :
    ∃ γ ∈ ternaryChainFamilyFinset n k, ∃ hne : γ ≠ [], IsCubeChain 2 n γ ∧
      γ.length = 2 * k + 1 ∧ γ.getLast hne = x ∧
      coordSum x = coordSum (γ.head hne) + 2 * k := by
  rw [ternaryCount_apply] at hc2; obtain ⟨S, hS_sub, hS_c⟩ := Finset.exists_subset_card_eq hc2
  let x₀ : Fin n → Fin 3 := fun j ↦ if j ∈ S then 0 else x j
  have hlen : S.toList.length = k := by simp [hS_c]
  have hz : ∀ j ∈ S.toList, x₀ j = 0 := fun j hj ↦ by simp [x₀, Finset.mem_toList.mp hj]
  let γ := basicChainOfCoords x₀ S.toList; have hne := basicChainOfCoords_ne_nil x₀ S.toList
  have hlast : γ.getLast hne = x := funext fun j ↦ by
    rw [getLast_basicChainOfCoords_apply]; by_cases hj : j ∈ S
    · simp [x₀, hj, (Finset.mem_filter.mp (hS_sub hj)).2]
    · simp [x₀, hj]
  have hbasic := isBasicTernaryChain_basicChainOfCoords S.nodup_toList hz
  have hchain := hbasic.isCubeChain
  refine ⟨γ, mem_ternaryChainFamilyFinset.mpr (isInTernaryChainFamily_iff.mpr ⟨hbasic, Or.inl
      ⟨by rw [chainWidth_basicChainOfCoords S.nodup_toList hz, hlen], by simp [γ, hlen]⟩⟩),
    hne, hchain, by simp [γ, hlen], hlast, ?_⟩
  rw [← hlast, show γ.getLast hne = γ[2 * k]'(by simp [γ, hlen]) by
      rw [List.getLast_eq_getElem]; congr 1; simp [γ, hlen],
    hchain.coordSum_getElem (2 * k) (by simp [hlen]), List.head_eq_getElem_zero]

/-- Strictly positive chain weights on all chains in $\mathcal{C}$ except possibly
$[(1, \dots, 1)]$ imply uniqueness of `optimalTernarySet n k` for $n \ge 2$. -/
theorem eq_optimalTernarySet_of_weights {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n k : ℕ} (hn : 2 ≤ n) {w : List (Fin n → Fin 3) → 𝕜}
    (hw0 : 0 ≤ w [allOnesTernary n])
    (hw_pos : ∀ γ ∈ ternaryChainFamilyFinset n k, γ ≠ [allOnesTernary n] → 0 < w γ)
    (hw_sum : ∀ x : Fin n → Fin 3,
      (∑ γ ∈ (ternaryChainFamilyFinset n k).filter (fun γ ↦ x ∈ γ), w γ) = 1)
    {B' : Finset (Fin n → Fin 3)} (hB' : IsBoundedWidthAntichain 2 n k B')
    (hcard : #B' = #(optimalTernarySet n k)) : B' = optimalTernarySet n k := by
  have hw_nn : ∀ γ ∈ ternaryChainFamilyFinset n k, 0 ≤ w γ := fun γ _ ↦
    if h : γ = [allOnesTernary n] then h ▸ hw0 else le_of_lt (hw_pos γ ‹_› h)
  have htight : ∀ γ ∈ ternaryChainFamilyFinset n k, γ ≠ [allOnesTernary n] →
      ∃ x ∈ B', x ∈ γ := fun γ hγ hne_ones ↦ by
    have heq_sum : ∑ δ ∈ ternaryChainFamilyFinset n k, (#(B'.filter (· ∈ δ)) : 𝕜) * w δ =
        ∑ δ ∈ ternaryChainFamilyFinset n k, w δ := by
      have h1 := sum_card_filter_mul_weight hw_sum B'
      rw [hcard, sum_card_filter_mul_weight hw_sum (optimalTernarySet n k)] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun δ hδ ↦ by
        rw [card_filter_optimalTernarySet_mem_chain hδ, Nat.cast_one, one_mul])
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun δ hδ ↦ by
      simpa using mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_mem_chain_le_one hB' hδ : (#(B'.filter (· ∈ δ)) : 𝕜) ≤ 1)
        (hw_nn δ hδ)).mp heq_sum γ hγ
    have hc1 : #(B'.filter (· ∈ γ)) = 1 := by
      have h1 : (#(B'.filter (· ∈ γ)) : 𝕜) = 1 :=
        mul_right_cancel₀ (ne_of_gt (hw_pos γ hγ hne_ones)) (hterm_eq.trans (one_mul _).symm)
      exact_mod_cast h1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(B'.filter (· ∈ γ)))
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hmid_ne : ∀ y : Fin n → Fin 3, coordSum y = n → y ≠ allOnesTernary n → y ∈ B' :=
    fun y hy hne ↦ by
      obtain ⟨_, hxB', hxm⟩ :=
        htight [y] (singleton_mem_ternaryChainFamilyFinset hy) (by simp [hne])
      exact (List.mem_singleton.mp hxm) ▸ hxB'
  have hmid : cubeLayer 2 n n ⊆ B' := fun y hy ↦ by
    rw [mem_cubeLayer] at hy; rcases eq_or_ne y (allOnesTernary n) with rfl | h
    · by_contra hnot
      have hna : ¬ IsBoundedWidthAntichain 2 n k (insert (allOnesTernary n) B') := fun ha ↦ by
        have := card_le_optimalTernarySet_of_weights hw_nn hw_sum ha
        rw [Finset.card_insert_of_notMem hnot, hcard] at this; omega
      rw [isBoundedWidthAntichain_iff_not_exists, not_not] at hna
      rcases hna with ⟨u, hu, v, hv, huv_ne, huv_le, huv_cnt⟩
      rw [Finset.mem_insert] at hu hv; rcases hu with rfl | huB' <;> rcases hv with rfl | hvB'
      · exact huv_ne rfl
      · obtain ⟨y', hy'_s, hy'_ne, huy', hy'_u, hy'_c⟩ := exists_middle_cover_of_le_allOnes
          (k := k) hn (by rwa [← revPoint_ones n, le_revPoint_iff])
          (fun e ↦ huv_ne (revPoint_inj (e.trans (revPoint_ones n).symm)).symm)
          (by rw [← revPoint_ones n, strictDiffCount_revPoint]; exact huv_cnt)
        exact not_bwa_of_rev hB'
          (hmid_ne (revPoint y') (by rw [coordSum_revPoint, hy'_s]; omega)
            (fun e ↦ hy'_ne (revPoint_inj (e.trans (revPoint_ones n).symm))))
          hvB' huy' hy'_u hy'_c
      · obtain ⟨y, hy_s, hy_ne, huy_le, huy_ne, _⟩ :=
          exists_middle_cover_of_le_allOnes hn huv_le huv_ne huv_cnt
        have := (isBoundedWidthAntichain_iff.mp hB') u huB' y (hmid_ne y hy_s hy_ne)
          huy_ne huy_le; omega
      · have := (isBoundedWidthAntichain_iff.mp hB') u huB' v hvB' huv_ne huv_le; omega
    · exact hmid_ne y hy h
  suffices hsub : optimalTernarySet n k ⊆ B' from
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h0 : optimalTernarySet n 0 = Finset.univ :=
      Finset.ext fun x ↦ by simp [mem_optimalTernarySet, Nat.mod_one]
    rw [h0]; exact (Finset.eq_univ_of_card B' (by simpa [h0] using hcard)).ge
  · have hlow : ∀ r : ℕ, r * (2 * k + 1) ≤ n → cubeLayer 2 n (n - r * (2 * k + 1)) ⊆ B' := by
      intro r; induction r with
      | zero => intro _; simpa using hmid
      | succ r ih =>
        intro hr x hx; rw [mem_cubeLayer] at hx
        have hmul : (r + 1) * (2 * k + 1) = r * (2 * k + 1) + (2 * k + 1) := by ring
        obtain ⟨γ, hγ_mem, hne_γ, hchain, hlen_γ, hhead, _⟩ :=
          exists_basicChain_head_of_width (k := k) (w := k) (x := x) le_rfl
            (by have := coordSum_add_ternaryCount_zero x; omega) (Or.inl rfl)
        obtain ⟨u, huB', huγ⟩ := htight γ hγ_mem
          (fun e ↦ by rw [e] at hlen_γ; simp at hlen_γ; omega)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huγ; rcases Nat.eq_zero_or_pos i with rfl | _
        · rwa [← List.head_eq_getElem_zero hne_γ, hhead] at huB'
        · exfalso; have hsum_i := hchain.coordSum_getElem i hi
          rw [← List.head_eq_getElem_zero hne_γ, hhead, hx] at hsum_i
          have := coordSum_add_ternaryCount_zero (γ[i])
          obtain ⟨z, _, hle, hne, _⟩ := exists_gt_in_layer
            (k := k) (d := 2 * k + 1 - i) (u := γ[i]) (by omega) (by omega) (by omega)
          have := (isBoundedWidthAntichain_iff.mp hB') _ huB' z
            (ih (by omega) (mem_cubeLayer.mpr (by omega))) hne hle; omega
    have hupp : ∀ r : ℕ, r * (2 * k + 1) ≤ n → cubeLayer 2 n (n + r * (2 * k + 1)) ⊆ B' := by
      intro r; induction r with
      | zero => intro _; simpa using hmid
      | succ r ih =>
        intro hr x hx; rw [mem_cubeLayer] at hx
        have hmul : (r + 1) * (2 * k + 1) = r * (2 * k + 1) + (2 * k + 1) := by ring
        obtain ⟨γ, hγ_mem, hne_γ, hchain, hlen_γ, hlast, _⟩ :=
          exists_basicChain_mem_family_getLast_eq (k := k) (x := x) (by
            have := coordSum_add_ternaryCount_zero x
            have := Nat.le_mul_of_pos_left (2 * k + 1) (by omega : 0 < r + 1); omega)
        obtain ⟨u, huB', huγ⟩ := htight γ hγ_mem
          (fun e ↦ by rw [e] at hlen_γ; simp at hlen_γ; omega)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huγ; rcases eq_or_ne i (2 * k) with rfl | _
        · rwa [show γ[2 * k]'hi = x by rw [← hlast, List.getLast_eq_getElem]; congr 1; omega]
            at huB'
        · exfalso; have hsum_i := hchain.coordSum_getElem i hi
          rw [← List.head_eq_getElem_zero hne_γ] at hsum_i; have := coordSum_le_mul (γ[i])
          obtain ⟨z', hz'_sum, hle', hne', hc'⟩ := exists_gt_in_layer (k := k)
            (u := revPoint (γ[i])) (d := i + 1) (by omega) (by omega)
            (by rw [coordSum_revPoint]; omega)
          exact not_bwa_of_rev hB' (ih (by omega) (mem_cubeLayer.mpr
            (by rw [coordSum_revPoint, hz'_sum, coordSum_revPoint]; omega))) huB' hle' hne' hc'
    intro x hx; rw [mem_optimalTernarySet] at hx; have := coordSum_le_mul x
    by_cases hle_n : coordSum x ≤ n
    · rcases (Nat.modEq_iff_dvd' hle_n).mp hx with ⟨r, _⟩
      exact hlow r (by rw [mul_comm]; omega) (mem_cubeLayer.mpr (by rw [mul_comm]; omega))
    · rcases (Nat.modEq_iff_dvd' (by omega)).mp hx.symm with ⟨r, _⟩
      exact hupp r (by rw [mul_comm]; omega) (mem_cubeLayer.mpr (by rw [mul_comm]; omega))

/-- Genuine-carrier counterexample at $n = 1, k = 1$ showing that the $n \ge 2$ hypothesis in
`eq_optimalTernarySet_of_weights` is sharp when $w([(1, \dots, 1)]) = 0$. -/
theorem exists_counterexample_lemma_b11111_n_eq_one :
    ∃ (w : List (Fin 1 → Fin 3) → ℚ) (B' : Finset (Fin 1 → Fin 3)),
      0 ≤ w [allOnesTernary 1] ∧
      (∀ γ ∈ ternaryChainFamilyFinset 1 1, γ ≠ [allOnesTernary 1] → 0 < w γ) ∧
      (∀ x : Fin 1 → Fin 3,
        (∑ γ ∈ (ternaryChainFamilyFinset 1 1).filter (fun γ ↦ x ∈ γ), w γ) = 1) ∧
      IsBoundedWidthAntichain 2 1 1 B' ∧ #B' = #(optimalTernarySet 1 1) ∧
      B' ≠ optimalTernarySet 1 1 := by
  let γ₀ : List (Fin 1 → Fin 3) :=
    basicChainOfCoords (![0] : Fin 1 → Fin 3) ([0] : List (Fin 1))
  let w : List (Fin 1 → Fin 3) → ℚ := fun γ ↦ if γ = γ₀ then 1 else 0
  have hγ₀_mem : γ₀ ∈ ternaryChainFamilyFinset 1 1 := by
    rw [mem_ternaryChainFamilyFinset, isInTernaryChainFamily_iff]
    exact ⟨isBasicTernaryChain_basicChainOfCoords (by decide) (by decide),
      Or.inl ⟨by rw [chainWidth_basicChainOfCoords (by decide) (by decide)]; rfl, rfl⟩⟩
  have hne_γ : [allOnesTernary 1] ≠ γ₀ := by decide
  have hfam : ∀ γ ∈ ternaryChainFamilyFinset 1 1, γ = γ₀ ∨ γ = [allOnesTernary 1] := by
    intro γ hγ
    obtain ⟨hb, hf⟩ := isInTernaryChainFamily_iff.mp (mem_ternaryChainFamilyFinset.mp hγ)
    obtain ⟨x₀, cs, hnd, hz, rfl⟩ := isBasicTernaryChain_iff_exists_coords.mp hb
    have hcw := chainWidth_basicChainOfCoords hnd hz
    rcases cs with _ | ⟨j₀, _ | ⟨j₁, _⟩⟩
    · rcases hf with ⟨hw, _⟩ | ⟨hsymm, _, _⟩
      · simp at hcw; simp [hcw] at hw
      · obtain ⟨_, hsum⟩ := isSymmetricCubeChain_iff.mp hsymm
        simp only [basicChainOfCoords_nil, List.head_cons, List.getLast_singleton,
          coordSum_apply, Fin.sum_univ_one] at hsum ⊢
        exact Or.inr (congrArg (· :: []) (funext fun i ↦ by
          rw [Subsingleton.elim i 0]; ext; simp; omega))
    · rw [Subsingleton.elim j₀ 0] at hz ⊢
      exact Or.inl (by rw [show x₀ = ![0] from funext fun i ↦ by
        rw [Subsingleton.elim i 0]; simpa using hz 0 List.mem_cons_self])
    · exact absurd (Subsingleton.elim j₀ j₁ ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1
  have hopt : optimalTernarySet 1 1 = {allOnesTernary 1} := by
    ext x
    simp only [mem_optimalTernarySet, Finset.mem_singleton, coordSum_apply, Fin.sum_univ_one]
    exact ⟨fun h ↦ funext fun i ↦ by
      rw [Subsingleton.elim i 0]; ext; have := (x 0).isLt; simp; omega, fun h ↦ by simp [h]⟩
  refine ⟨w, {![0]}, by simp [w, hne_γ], fun γ hγ hne ↦ ?_, fun x ↦ ?_, ?_, by simp [hopt], ?_⟩
  · rcases hfam γ hγ with rfl | rfl <;> [simp [w]; exact absurd rfl hne]
  · rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ hγ₀_mem,
      Finset.sum_eq_zero fun γ hγ ↦ by simp [w, Finset.ne_of_mem_erase hγ]]
    simp [w, show ∀ x : Fin 1 → Fin 3, x ∈ γ₀ by decide]
  · rw [isBoundedWidthAntichain_iff]
    intro _ hx _ hy hne; simp only [Finset.mem_singleton] at hx hy
    subst hx hy; exact absurd rfl hne
  · rw [hopt]; decide

end Papers.arxiv_2509_26493
