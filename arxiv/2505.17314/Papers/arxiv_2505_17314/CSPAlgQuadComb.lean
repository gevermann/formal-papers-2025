module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgBrutePass
public import Papers.arxiv_2505_17314.CSPWrap

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations for Theorem 4.3(2): Degree-`≤ 2`, Arity-`≤ 2` CSP Optimization

Formalizes the combinatorial decomposition and 3D dyadic diagonal-dominance pruning invariants for
Theorem 4.3(2) (`article.tex:174, 480, 895–934`) of `arXiv:2505.17314` under standard Lean axioms:

1. **Balanced exponent triple (`quadA1`, `quadA2`, `quadA3`) and `quadOmega`**:
   `(⌊k / 3⌋, ⌈k / 3⌉, ⌈(k - 1) / 3⌉)` with `quadA1 k + quadA2 k + quadA3 k = k` and
   `2 ≤ a_r + a_s ≤ quadOmega k ≤ k` for `3 ≤ k`.
2. **Degree-`≤ 2`, arity-`≤ 2` monomial evaluation & `Nodup` pairwise bound**:
   expresses `Φ.eval (decide (· ∈ S))` in terms of `brutePosCell 2` and `bruteNegCell 2` at
   `canonSubsetAddr 2` addresses (`n + (n + 1) * n`, `u + (n + 1) * n`, `u + (n + 1) * v`), and
   proves that on duplicate-free set instances (`x.inst.constraints.Nodup`), every pairwise cell
   `(u < v)` is bounded by `32 * F.length` (`O(1)`).
3. **Tripartite strictly-increasing tuple split & shifted non-negative node/cross weights**:
   bijects `S ∈ powersetCard k (Fin n)` with strictly-ordered triples `(t_1, t_2, t_3)` of lengths
   `(quadA1 k, quadA2 k, quadA3 k)` and decomposes `Φ.eval` into shifted `ℕ` node and cross weights.
4. **3D dyadic diagonal-dominance box pruning (`dyadicPruneBoxes`, `dyadicRefineStep`)**:
   proves the `≤ m_d^{a_2 + a_3} + m_d^{a_1 + a_3} + m_d^{a_1 + a_2}` active-box bound and exact
   optimality of `D`-level dyadic refinement on non-increasingly sorted tuple lists.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Balanced Exponent Triple `(quadA1 k, quadA2 k, quadA3 k)` and `quadOmega k` -/

/-- First balanced exponent `⌊k / 3⌋` in Theorem 4.3(2) (`article.tex:174, 480`). -/
@[expose] def quadA1 (k : ℕ) : ℕ := k / 3

/-- Second balanced exponent `⌈k / 3⌉ = (k + 2) / 3` in Theorem 4.3(2) (`article.tex:174, 480`). -/
@[expose] def quadA2 (k : ℕ) : ℕ := (k + 2) / 3

/-- Third balanced exponent `⌈(k - 1) / 3⌉ = (k + 1) / 3` in Theorem 4.3(2)
(`article.tex:174, 480`). -/
@[expose] def quadA3 (k : ℕ) : ℕ := (k + 1) / 3

/-- Exact formulas for `quadA1`, `quadA2`, and `quadA3`. -/
theorem quadA_eq (k : ℕ) :
    quadA1 k = k / 3 ∧ quadA2 k = (k + 2) / 3 ∧ quadA3 k = (k + 1) / 3 :=
  ⟨rfl, rfl, rfl⟩

/-- Rectangular matrix multiplication exponent `ω(⌊k/3⌋, ⌈k/3⌉, ⌈(k-1)/3⌉)` governing Theorem 4.3(2)
(`article.tex:174, 480`). -/
@[expose] noncomputable def quadOmega (k : ℕ) : ℝ :=
  rectMatMulOmega (quadA1 k) (quadA2 k) (quadA3 k)

/-- Expansion of `quadOmega k` via `rectMatMulOmega`. -/
theorem quadOmega_eq (k : ℕ) :
    quadOmega k = rectMatMulOmega (k / 3) ((k + 2) / 3) ((k + 1) / 3) := rfl

/-- Positivity and sum identity `quadA1 k + quadA2 k + quadA3 k = k` for `3 ≤ k`. -/
theorem quadA_pos_and_sum {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ quadA1 k ∧ 1 ≤ quadA2 k ∧ 1 ≤ quadA3 k ∧
    quadA1 k + quadA2 k + quadA3 k = k := by
  dsimp only [quadA1, quadA2, quadA3]
  omega

/-- Lower and upper bounds on `quadOmega k` for `3 ≤ k`:
`2 ≤ quadOmega k`, every pair sum `a_r + a_s ≤ quadOmega k`, and `quadOmega k ≤ k`. -/
theorem quadOmega_bounds {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ quadOmega k ∧
    (quadA1 k + quadA2 k : ℝ) ≤ quadOmega k ∧
    (quadA2 k + quadA3 k : ℝ) ≤ quadOmega k ∧
    (quadA1 k + quadA3 k : ℝ) ≤ quadOmega k ∧
    quadOmega k ≤ (k : ℝ) := by
  obtain ⟨h1, h2, h3, hsum⟩ := quadA_pos_and_sum hk
  have hmax := max_le_rectMatMulOmega h1 h2 h3
  have hab : (quadA1 k + quadA2 k : ℝ) ≤ quadOmega k :=
    (le_max_left _ _).trans hmax
  have hbc : (quadA2 k + quadA3 k : ℝ) ≤ quadOmega k :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
  have hac : (quadA1 k + quadA3 k : ℝ) ≤ quadOmega k :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
  have h2_le : (2 : ℝ) ≤ (quadA1 k + quadA2 k : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ quadA1 k + quadA2 k)
  have hle_k : quadOmega k ≤ (k : ℝ) := by
    calc quadOmega k
        ≤ (quadA1 k + quadA2 k + quadA3 k : ℝ) :=
          rectMatMulOmega_le_sum (quadA1 k) (quadA2 k) (quadA3 k)
      _ = (k : ℝ) := by exact_mod_cast hsum
  exact ⟨h2_le.trans hab, hab, hbc, hac, hle_k⟩

/-! ### 2. `canonSubsetAddr 2` Addresses, Arity-`≤ 2` Evaluation, and `Nodup` Pairwise Bound -/

/-- Exact `canonSubsetAddr 2` address of the empty subset `∅ ⊆ Fin n`. -/
theorem canonSubsetAddr_two_empty (n : ℕ) :
    canonSubsetAddr 2 (∅ : Finset (Fin n)) = n + (n + 1) * n := by
  have hc : IsCanonPadTuple (∅ : Finset (Fin n)) ![n, n] := by
    refine ⟨fun i ↦ by fin_cases i <;> exact le_rfl,
      fun i j _ ↦ by fin_cases i <;> fin_cases j <;> exact le_rfl,
      fun i _ _ hlt ↦ by fin_cases i <;> exact absurd hlt (Nat.lt_irrefl n),
      fun u ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty u), ?_⟩⟩
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (Nat.ne_of_lt u.isLt).symm
  have hEq := (isCanonPadTuple_canonPadTuple (k := 2) (U := (∅ : Finset (Fin n))) (by simp)).unique
    hc
  simp [canonSubsetAddr_eq, hEq]

/-- Exact `canonSubsetAddr 2` address of a singleton `{u} ⊆ Fin n`. -/
theorem canonSubsetAddr_two_singleton {n : ℕ} (u : Fin n) :
    canonSubsetAddr 2 ({u} : Finset (Fin n)) = u.val + (n + 1) * n := by
  have hc : IsCanonPadTuple ({u} : Finset (Fin n)) ![u.val, n] := by
    refine ⟨fun i ↦ by fin_cases i <;> [exact u.isLt.le; exact le_rfl],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact u.isLt.le
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _),
      fun i j hij hlt ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact u.isLt
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _),
      fun v ↦ ⟨fun hv ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hv]; exact ⟨0, rfl⟩
    · fin_cases i
      · exact Finset.mem_singleton.mpr (Fin.ext hi.symm)
      · exact absurd hi (Nat.ne_of_lt v.isLt).symm
  have hEq := (isCanonPadTuple_canonPadTuple (k := 2) (U := ({u} : Finset (Fin n)))
    (by simp)).unique hc
  simp [canonSubsetAddr_eq, hEq]

/-- Exact `canonSubsetAddr 2` address of an ordered pair `{u, v} ⊆ Fin n` (`u < v`). -/
theorem canonSubsetAddr_two_pair {n : ℕ} {u v : Fin n} (huv : u < v) :
    canonSubsetAddr 2 ({u, v} : Finset (Fin n)) = u.val + (n + 1) * v.val := by
  have huv_val : u.val < v.val := Fin.lt_def.mp huv
  have hc : IsCanonPadTuple ({u, v} : Finset (Fin n)) ![u.val, v.val] := by
    refine ⟨fun i ↦ by fin_cases i <;> [exact u.isLt.le; exact v.isLt.le],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact huv_val.le
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _),
      fun i j hij _ ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact huv_val
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _),
      fun x ↦ ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxv
      · exact ⟨0, rfl⟩
      · rw [Finset.mem_singleton.mp hxv]; exact ⟨1, rfl⟩
    · fin_cases i
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hi.symm))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hi.symm)))
  have hcard : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hEq := (isCanonPadTuple_canonPadTuple (k := 2) hcard).unique hc
  simp [canonSubsetAddr_eq, hEq]

/-- Ordered pairs `(u, v) ∈ S ×ˢ S` with `u < v`. -/
@[expose] def orderedPairsOf {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun p ↦ p.1 < p.2

private lemma powerset_le_two_sum_eq {n : ℕ} (S : Finset (Fin n))
    (g : Finset (Fin n) → ℤ) :
    ∑ U ∈ S.powerset.filter (fun U ↦ U.card ≤ 2), g U =
      g ∅ + ∑ u ∈ S, g {u} + ∑ p ∈ orderedPairsOf S, g {p.1, p.2} := by
  have hpart : S.powerset.filter (fun U ↦ U.card ≤ 2) =
      (S.powersetCard 0 ∪ S.powersetCard 1) ∪ S.powersetCard 2 := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
    by_cases hsub : U ⊆ S
    · simp only [hsub, true_and]; omega
    · simp only [hsub, false_and, or_self]
  have hd01 : Disjoint (S.powersetCard 0) (S.powersetCard 1) :=
    Finset.disjoint_left.mpr fun U h0 h1 ↦ by
      have := (Finset.mem_powersetCard.mp h0).2
      have := (Finset.mem_powersetCard.mp h1).2
      omega
  have hd012 : Disjoint (S.powersetCard 0 ∪ S.powersetCard 1) (S.powersetCard 2) :=
    Finset.disjoint_left.mpr fun U h01 h2 ↦ by
      have c2 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_powersetCard.mp h0).2; omega
      · have := (Finset.mem_powersetCard.mp h1).2; omega
  rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01]
  have hs0 : ∑ U ∈ S.powersetCard 0, g U = g ∅ := by simp
  have hs1 : ∑ U ∈ S.powersetCard 1, g U = ∑ u ∈ S, g {u} := by
    symm
    refine Finset.sum_bij (fun u _ ↦ ({u} : Finset (Fin n)))
      (fun u hu ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.singleton_subset_iff.mpr hu, Finset.card_singleton u⟩)
      (fun u₁ _ u₂ _ hEq ↦ Finset.singleton_injective hEq)
      (fun U hU ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hUS, hc1⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    exact ⟨u, Finset.singleton_subset_iff.mp hUS, rfl⟩
  have hs2 : ∑ U ∈ S.powersetCard 2, g U = ∑ p ∈ orderedPairsOf S, g {p.1, p.2} := by
    symm
    refine Finset.sum_bij (fun p _ ↦ {p.1, p.2})
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun U hU ↦ ?_)
      (fun _ _ ↦ rfl)
    · obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxp
      · exact h1
      · exact (Finset.mem_singleton.mp hxp) ▸ h2
    · have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        hEq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      have hn1 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := hEq.symm ▸ Finset.mem_insert_self _ _
      have hn2 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) :=
        hEq.symm ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at hlt₁ hlt₂ hm1 hm2 hn1 hn2
      have ha : a₁ = a₂ := by
        have h1 := Fin.lt_def.mp hlt₁; have h2 := Fin.lt_def.mp hlt₂
        rcases hm1 with rfl | rfl
        · rfl
        · rcases hn2 with h | h <;> (have := congrArg Fin.val h; omega)
      subst ha
      rcases hm2 with rfl | rfl
      · exact absurd hlt₁ (lt_irrefl _)
      · rfl
    · obtain ⟨hUS, hc2⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      have haS : a ∈ S := hUS (Finset.mem_insert_self a {b})
      have hbS : b ∈ S := hUS (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hbS⟩, hlt⟩, rfl⟩
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbS, haS⟩, hgt⟩, ?_⟩
        ext x; simp [or_comm]
  rw [hs0, hs1, hs2]

private lemma list_nodup_sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {L : List α} (hnd : L.Nodup) (f : α → β) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), List.map_cons, List.sum_cons,
      ih hnd.2]

/-- Exact arity-`≤ 2` evaluation theorem via `brutePosCell 2` and `bruteNegCell 2`: for any
`Φ : CSPInstance F` with `familyMaxArity F ≤ 2` and any subset `S : Finset (Fin Φ.n)`,
`(Φ.eval (decide (· ∈ S)) : ℤ)` equals the signed sum of `brutePosCell 2 - bruteNegCell 2` over
`∅`, `{u}` (`u ∈ S`), and `{u, v}` (`u < v ∈ S`). -/
theorem eval_eq_deg2Cell_sum {F : ConstraintFamily} (har : familyMaxArity F ≤ 2)
    (Φ : CSPInstance F) (S : Finset (Fin Φ.n)) :
    let n := Φ.n
    let cell (addr : ℕ) : ℤ :=
      (brutePosCell 2 Φ.constraints addr : ℤ) - (bruteNegCell 2 Φ.constraints addr : ℤ)
    (Φ.eval (fun u ↦ decide (u ∈ S)) : ℤ) =
      cell (n + (n + 1) * n) +
      (∑ u ∈ S, cell (u.val + (n + 1) * n)) +
      (∑ p ∈ orderedPairsOf S, cell (p.1.val + (n + 1) * p.2.val)) := by
  intro n cell
  let a : Fin n → Bool := fun u ↦ decide (u ∈ S)
  let P2 := S.powerset.filter fun U ↦ U.card ≤ 2
  have hper_c : ∀ c : CSPConstraint F n,
      ∑ U ∈ P2,
        ((brutePosSubList 2 c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr 2 U) : ℤ) -
         (bruteNegSubList 2 c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr 2 U) : ℤ)) =
      boolToInt ((F[c.predIdx]).pred (a ∘ c.vars)) := by
    intro c
    have har_c : (F[c.predIdx]).arity ≤ 2 := (arity_get_le_familyMaxArity F c.predIdx).trans har
    obtain ⟨hnd_A, hcomp_A⟩ := allSubsetsList_nodup_and_complete (F[c.predIdx]).arity
    have htoFinset_A : (allSubsetsList (F[c.predIdx]).arity).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun A ↦ List.mem_toFinset.mpr (hcomp_A A)
    have hlist_to_finset : ∀ U : Finset (Fin n),
        (brutePosSubList 2 c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr 2 U) : ℤ) -
        (bruteNegSubList 2 c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr 2 U) : ℤ) =
        ∑ A : Finset (Fin (F[c.predIdx]).arity),
          if (A.image c.vars).card ≤ 2 ∧ canonSubsetAddr 2 (A.image c.vars) = canonSubsetAddr 2 U
          then charPolyCoeff (F[c.predIdx]).pred A else 0 := by
      intro U
      rw [brutePosSubList_eq_sum, bruteNegSubList_eq_sum, Nat.cast_list_sum, Nat.cast_list_sum,
        List.map_map, List.map_map, ← list_nodup_sum_toFinset hnd_A,
        ← list_nodup_sum_toFinset hnd_A, htoFinset_A, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hcond :
          (A.image c.vars).card ≤ 2 ∧ canonSubsetAddr 2 (A.image c.vars) = canonSubsetAddr 2 U
      · simp only [hcond, and_self, ↓reduceIte]
        exact (brutePosNegCoeff_bounds_and_diff F c.predIdx A).2.2
      · simp [hcond]
    simp_rw [hlist_to_finset]
    rw [Finset.sum_comm, ← eval_charPoly (F[c.predIdx]).pred (a ∘ c.vars), charPoly_eq_sum,
      map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Function.comp_apply]
    have hU_card : (A.image c.vars).card ≤ 2 :=
      Finset.card_image_le.trans ((Finset.card_le_univ A).trans (by simpa using har_c))
    by_cases hsub : A.image c.vars ⊆ S
    · have hU_mem : A.image c.vars ∈ P2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hU_card⟩
      rw [Finset.sum_eq_single (A.image c.vars)
        (fun U hU hne ↦ ite_eq_right fun h ↦
          hne (canonSubsetAddr_injective (Finset.mem_filter.mp hU).2 hU_card h.2.symm))
        (fun hnot ↦ absurd hU_mem hnot)]
      simp only [hU_card, true_and, ↓reduceIte]
      have hprod1 : (∏ j ∈ A, boolToInt (a (c.vars j))) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have : c.vars j ∈ S := hsub (Finset.mem_image_of_mem c.vars hj)
          simp [a, this]
      rw [hprod1, mul_one]
    · obtain ⟨u, hu_img, hu_notS⟩ := Finset.not_subset.mp hsub
      obtain ⟨j₀, hj₀A, rfl⟩ := Finset.mem_image.mp hu_img
      have hprod0 : (∏ j ∈ A, boolToInt (a (c.vars j))) = 0 :=
        Finset.prod_eq_zero hj₀A (by simp [a, hu_notS])
      rw [hprod0, mul_zero]
      refine Finset.sum_eq_zero fun U hU ↦ ite_eq_right fun ⟨_, hEqAddr⟩ ↦ ?_
      have hEqSet := canonSubsetAddr_injective hU_card (Finset.mem_filter.mp hU).2 hEqAddr
      exact hu_notS
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          (hEqSet ▸ Finset.mem_image_of_mem c.vars hj₀A))
  have hsum_P2 : ∑ U ∈ P2, cell (canonSubsetAddr 2 U) = (Φ.eval a : ℤ) := by
    rw [CSPInstance.eval_cast_eq_sum]
    dsimp only [cell]
    have hcon : ∀ cs : List (CSPConstraint F n),
        ∑ U ∈ P2,
          ((brutePosCell 2 cs (canonSubsetAddr 2 U) : ℤ) -
           (bruteNegCell 2 cs (canonSubsetAddr 2 U) : ℤ)) =
        (cs.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        rw [List.map_cons, List.sum_cons, ← ih, ← hper_c c, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        simp only [brutePosCell_cons, bruteNegCell_cons, Nat.cast_add]
        ring
    exact hcon Φ.constraints
  rw [← hsum_P2, powerset_le_two_sum_eq S (fun U ↦ cell (canonSubsetAddr 2 U)),
    canonSubsetAddr_two_empty]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by rw [canonSubsetAddr_two_singleton]
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [canonSubsetAddr_two_pair (Finset.mem_filter.mp hp).2]

/-- On a duplicate-free set instance (`x.nodup`) with `familyMaxArity F ≤ 2`, every pairwise cell
`(u < v)` has `brutePosCell 2` and `bruteNegCell 2` bounded by the constant `32 * F.length`. -/
theorem brutePosNegCell_two_pair_le_of_nodup {F : ConstraintFamily} (har : familyMaxArity F ≤ 2)
    (x : CSPSetInstance F) {u v : Fin x.inst.n} (huv : u < v) :
    let n := x.inst.n
    let addr := u.val + (n + 1) * v.val
    brutePosCell 2 x.inst.constraints addr ≤ 32 * F.length ∧
    bruteNegCell 2 x.inst.constraints addr ≤ 32 * F.length := by
  classical
  intro n addr
  have haddr_eq : canonSubsetAddr 2 ({u, v} : Finset (Fin n)) = addr :=
    canonSubsetAddr_two_pair huv
  have huv_ne : u ≠ v := ne_of_lt huv
  let matchesPair (c : CSPConstraint F n) : Prop :=
    ∃ h2 : (F[c.predIdx]).arity = 2,
      (c.vars ⟨0, by omega⟩ = u ∧ c.vars ⟨1, by omega⟩ = v) ∨
      (c.vars ⟨0, by omega⟩ = v ∧ c.vars ⟨1, by omega⟩ = u)
  have hzero_of_not : ∀ c : CSPConstraint F n, ¬matchesPair c →
      brutePosSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr = 0 ∧
      bruteNegSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr = 0 := by
    intro c hnot
    have hnone : ∀ A : Finset (Fin (F[c.predIdx]).arity),
        ¬((A.image c.vars).card ≤ 2 ∧ canonSubsetAddr 2 (A.image c.vars) = addr) := by
      rintro A ⟨hcardA, hEq⟩
      rw [← haddr_eq] at hEq
      have hset : A.image c.vars = {u, v} :=
        canonSubsetAddr_injective hcardA (by simp [Finset.card_pair huv_ne]) hEq
      have hcard2 : (A.image c.vars).card = 2 := by rw [hset, Finset.card_pair huv_ne]
      have har_le : (F[c.predIdx]).arity ≤ 2 := (arity_get_le_familyMaxArity F c.predIdx).trans har
      have har_ge : 2 ≤ (F[c.predIdx]).arity :=
        hcard2 ▸ Finset.card_image_le.trans ((Finset.card_le_univ A).trans (by simp))
      have har2 : (F[c.predIdx]).arity = 2 := le_antisymm har_le har_ge
      apply hnot
      refine ⟨har2, ?_⟩
      have hu_mem : u ∈ A.image c.vars := hset.symm ▸ Finset.mem_insert_self u {v}
      have hv_mem : v ∈ A.image c.vars :=
        hset.symm ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v))
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu_mem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv_mem
      have hij_ne : i ≠ j := fun e ↦ huv_ne (hi.symm.trans ((congrArg c.vars e).trans hj))
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj1 : j.val = 1 := by have := j.isLt; have := congrArg Fin.val hi_eq; omega
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        exact Or.inl ⟨hi_eq ▸ hi, hj_eq ▸ hj⟩
      · have hi1 : i.val = 1 := by have := i.isLt; omega
        have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hj0 : j.val = 0 := by
          by_contra hnz
          have hj1 : j.val = 1 := by have := j.isLt; omega
          exact hij_ne (Fin.ext (hi1.trans hj1.symm))
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        exact Or.inr ⟨hj_eq ▸ hj, hi_eq ▸ hi⟩
    constructor
    · rw [brutePosSubList_eq_sum]
      exact List.sum_eq_zero fun v hv ↦ by
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp hv
        exact ite_eq_right (hnone A)
    · rw [bruteNegSubList_eq_sum]
      exact List.sum_eq_zero fun v hv ↦ by
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp hv
        exact ite_eq_right (hnone A)
  have hle_16 : ∀ c : CSPConstraint F n,
      brutePosSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr ≤ 16 ∧
      bruteNegSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr ≤ 16 := fun c ↦ by
    have hb := brutePosNegSubList_le 2 c (allSubsetsList (F[c.predIdx]).arity) addr
    have hlen : (allSubsetsList (F[c.predIdx]).arity).length ≤ 4 := by
      rw [length_allSubsetsList]
      have har_c : (F[c.predIdx]).arity ≤ 2 := (arity_get_le_familyMaxArity F c.predIdx).trans har
      exact Nat.pow_le_pow_right (by decide) har_c
    have hpow : 2 ^ familyMaxArity F ≤ 4 := Nat.pow_le_pow_right (by decide) har
    exact ⟨hb.1.trans (Nat.mul_le_mul hlen hpow), hb.2.trans (Nat.mul_le_mul hlen hpow)⟩
  let M_set := x.inst.constraints.toFinset.filter matchesPair
  have hcard_M : M_set.card ≤ 2 * F.length := by
    let tag (c : {c // c ∈ M_set}) : Fin F.length × Bool :=
      let hm := (Finset.mem_filter.mp c.2).2
      (c.1.predIdx, decide (c.1.vars ⟨0, by have := hm.choose; omega⟩ = u))
    have hinj : Function.Injective tag := by
      rintro ⟨⟨p₁, v₁⟩, hc₁⟩ ⟨⟨p₂, v₂⟩, hc₂⟩ hEq
      have hp : p₁ = p₂ := congrArg Prod.fst hEq
      subst hp
      have hm₁ := (Finset.mem_filter.mp hc₁).2
      have hm₂ := (Finset.mem_filter.mp hc₂).2
      have har2 : (F[p₁]).arity = 2 := hm₁.choose
      have hb_eq : decide (v₁ ⟨0, by omega⟩ = u) = decide (v₂ ⟨0, by omega⟩ = u) :=
        congrArg Prod.snd hEq
      have hv_eq : v₁ = v₂ := by
        funext j
        have hj_lt : j.val < 2 := har2 ▸ j.isLt
        rcases hm₁.choose_spec with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
          rcases hm₂.choose_spec with ⟨h20, h21⟩ | ⟨h20, h21⟩
        · rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; exact h10.trans h20.symm
          · have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj]; exact h11.trans h21.symm
        · have h10' : v₁ ⟨0, by omega⟩ = u := h10
          have h20' : v₂ ⟨0, by omega⟩ = v := h20
          rw [h10', h20'] at hb_eq; simp [huv_ne.symm] at hb_eq
        · have h10' : v₁ ⟨0, by omega⟩ = v := h10
          have h20' : v₂ ⟨0, by omega⟩ = u := h20
          rw [h10', h20'] at hb_eq; simp [huv_ne.symm] at hb_eq
        · rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; exact h10.trans h20.symm
          · have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj]; exact h11.trans h21.symm
      exact Subtype.ext (by subst hv_eq; rfl)
    have hle := Fintype.card_le_of_injective tag hinj
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.mul_comm] using hle
  have hsum_bound : ∀ (f : CSPConstraint F n → ℕ),
      (∀ c, ¬matchesPair c → f c = 0) →
      (∀ c, f c ≤ 16) →
      (x.inst.constraints.map f).sum ≤ 16 * M_set.card := by
    intro f hf0 hf16
    rw [← list_nodup_sum_toFinset x.nodup]
    calc ∑ c ∈ x.inst.constraints.toFinset, f c
        = ∑ c ∈ M_set, f c := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_
          exact hf0 c fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hc, hm⟩)
      _ ≤ ∑ _c ∈ M_set, 16 := Finset.sum_le_sum fun c _ ↦ hf16 c
      _ = 16 * M_set.card := by simp [Nat.mul_comm]
  have hp_le := hsum_bound
    (fun c ↦ brutePosSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr)
    (fun c hc ↦ (hzero_of_not c hc).1) (fun c ↦ (hle_16 c).1)
  have hn_le := hsum_bound
    (fun c ↦ bruteNegSubList 2 c (allSubsetsList (F[c.predIdx]).arity) addr)
    (fun c hc ↦ (hzero_of_not c hc).2) (fun c ↦ (hle_16 c).2)
  rw [brutePosCell_eq_sum, bruteNegCell_eq_sum]
  exact ⟨hp_le.trans (by omega), hn_le.trans (by omega)⟩

/-! ### 3. Tripartite Strictly-Increasing Tuple Split and Shifted Node / Cross Weights -/

/-- Valid strictly-increasing tripartite split `(t_1, t_2, t_3)` of lengths
`(quadA1 k, quadA2 k, quadA3 k)` (`3 ≤ k`). -/
@[expose] def ValidTriTriple {n k : ℕ} (hk : 3 ≤ k)
    (t1 : Fin (quadA1 k) → Fin n)
    (t2 : Fin (quadA2 k) → Fin n)
    (t3 : Fin (quadA3 k) → Fin n) : Prop :=
  have h := quadA_pos_and_sum hk
  StrictMono t1 ∧ StrictMono t2 ∧ StrictMono t3 ∧
  t1 ⟨quadA1 k - 1, by omega⟩ < t2 ⟨0, by omega⟩ ∧
  t2 ⟨quadA2 k - 1, by omega⟩ < t3 ⟨0, by omega⟩

/-- Underlying `k`-element `Finset (Fin n)` of a tripartite tuple `(t_1, t_2, t_3)`. -/
@[expose] def triUnion {n k : ℕ}
    (t1 : Fin (quadA1 k) → Fin n)
    (t2 : Fin (quadA2 k) → Fin n)
    (t3 : Fin (quadA3 k) → Fin n) : Finset (Fin n) :=
  Finset.univ.image t1 ∪ Finset.univ.image t2 ∪ Finset.univ.image t3

/-- Every valid tripartite tuple `(t_1, t_2, t_3)` satisfies `t_1 i < t_2 j`, `t_2 j < t_3 l`,
`t_1 i < t_3 l`, and `(triUnion t1 t2 t3).card = k`. -/
theorem validTriTriple_lt_and_card {n k : ℕ} (hk : 3 ≤ k)
    {t1 : Fin (quadA1 k) → Fin n} {t2 : Fin (quadA2 k) → Fin n} {t3 : Fin (quadA3 k) → Fin n}
    (hv : ValidTriTriple hk t1 t2 t3) :
    (∀ i j, t1 i < t2 j) ∧
    (∀ j l, t2 j < t3 l) ∧
    (∀ i l, t1 i < t3 l) ∧
    (triUnion t1 t2 t3).card = k := by
  obtain ⟨ha1, ha2, ha3, hsum⟩ := quadA_pos_and_sum hk
  obtain ⟨hm1, hm2, hm3, h12, h23⟩ := hv
  have hlt12 : ∀ i j, t1 i < t2 j := fun i j ↦
    lt_of_le_of_lt (hm1.monotone (Fin.le_def.mpr (by have := i.isLt; dsimp; omega)))
      (lt_of_lt_of_le h12 (hm2.monotone (Fin.le_def.mpr (Nat.zero_le _))))
  have hlt23 : ∀ j l, t2 j < t3 l := fun j l ↦
    lt_of_le_of_lt (hm2.monotone (Fin.le_def.mpr (by have := j.isLt; dsimp; omega)))
      (lt_of_lt_of_le h23 (hm3.monotone (Fin.le_def.mpr (Nat.zero_le _))))
  have hlt13 : ∀ i l, t1 i < t3 l := fun i l ↦
    lt_trans (hlt12 i ⟨0, by omega⟩) (hlt23 ⟨0, by omega⟩ l)
  have hd12 : Disjoint (Finset.univ.image t1) (Finset.univ.image t2) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hx2
      exact ne_of_lt (hlt12 i j) hEq.symm
  have hd12_3 : Disjoint (Finset.univ.image t1 ∪ Finset.univ.image t2) (Finset.univ.image t3) :=
    Finset.disjoint_left.mpr fun x hx12 hx3 ↦ by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx3
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hx1
        exact ne_of_lt (hlt13 i l) hEq
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hx2
        exact ne_of_lt (hlt23 j l) hEq
  have hcard : (triUnion t1 t2 t3).card = k := by
    dsimp only [triUnion]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ hm1.injective,
      Finset.card_image_of_injective _ hm2.injective,
      Finset.card_image_of_injective _ hm3.injective]
    simpa using hsum
  exact ⟨hlt12, hlt23, hlt13, hcard⟩

/-- Conversely, every `S ∈ (Finset.univ : Finset (Fin n)).powersetCard k` (`3 ≤ k`) arises as
`triUnion t1 t2 t3` for a valid tripartite tuple `(t_1, t_2, t_3)`. -/
theorem exists_validTriTriple_of_mem_powersetCard {n k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    ∃ (t1 : Fin (quadA1 k) → Fin n) (t2 : Fin (quadA2 k) → Fin n) (t3 : Fin (quadA3 k) → Fin n),
      ValidTriTriple hk t1 t2 t3 ∧ triUnion t1 t2 t3 = S := by
  obtain ⟨ha1, ha2, ha3, hsum⟩ := quadA_pos_and_sum hk
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = k := (Finset.length_sort (· ≤ ·)).trans hScard
  have hL_pw : L.Pairwise (· < ·) := by
    have hle := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    unfold List.Nodup at hnd
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hle a b ha hb hab) (hnd a b ha hb hab)
  let t1 (i : Fin (quadA1 k)) : Fin n := L[i.val]'(by have := i.isLt; omega)
  let t2 (j : Fin (quadA2 k)) : Fin n := L[quadA1 k + j.val]'(by have := j.isLt; omega)
  let t3 (l : Fin (quadA3 k)) : Fin n :=
    L[quadA1 k + quadA2 k + l.val]'(by have := l.isLt; omega)
  have hlt_L : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b → L[a]'ha < L[b]'hb :=
    fun ha hb hab ↦ List.pairwise_iff_getElem.mp hL_pw _ _ ha hb hab
  refine ⟨t1, t2, t3,
    ⟨fun i₁ i₂ h ↦ hlt_L _ _ (Fin.lt_def.mp h),
     fun j₁ j₂ h ↦ hlt_L _ _ (by have := Fin.lt_def.mp h; omega),
     fun l₁ l₂ h ↦ hlt_L _ _ (by have := Fin.lt_def.mp h; omega),
     hlt_L _ _ (by omega),
     hlt_L _ _ (by omega)⟩, ?_⟩
  ext v
  simp only [triUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · intro hv
    have hm : v ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hv
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hm
    by_cases h1 : idx < quadA1 k
    · exact Or.inl (Or.inl ⟨⟨idx, h1⟩, hEq⟩)
    · by_cases h2 : idx < quadA1 k + quadA2 k
      · refine Or.inl (Or.inr ⟨⟨idx - quadA1 k, by omega⟩, ?_⟩)
        dsimp only [t2]
        convert hEq using 2; omega
      · refine Or.inr ⟨⟨idx - (quadA1 k + quadA2 k), by omega⟩, ?_⟩
        dsimp only [t3]
        convert hEq using 2; omega

/-- Node-weight shift `16 * m * (a + a^2)` ensuring all node weights are non-negative `ℕ`. -/
@[expose] def quadNodeShift (m a : ℕ) : ℕ :=
  (a + a * a) * (16 * m)

/-- Formula for `quadNodeShift m a`. -/
theorem quadNodeShift_eq (m a : ℕ) : quadNodeShift m a = (a + a * a) * (16 * m) := rfl

/-- Shifted non-negative node weight `NW_r^+(t)` of a strictly-increasing tuple `t : Fin a → Fin n`.
-/
@[expose] def quadNodeWeight {F : ConstraintFamily} (Φ : CSPInstance F) {a : ℕ}
    (t : Fin a → Fin Φ.n) : ℕ :=
  let n := Φ.n
  let m := Φ.constraints.length
  let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin a × Fin a ↦ p.1 < p.2
  let posPart :=
    (∑ i : Fin a, brutePosCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
    (∑ p ∈ pairs, brutePosCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val))
  let negPart :=
    (∑ i : Fin a, bruteNegCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
    (∑ p ∈ pairs, bruteNegCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val))
  (quadNodeShift m a + posPart) - negPart

/-- Arithmetic formula for `quadNodeWeight Φ t`. -/
theorem quadNodeWeight_eq {F : ConstraintFamily} (Φ : CSPInstance F) {a : ℕ}
    (t : Fin a → Fin Φ.n) :
    quadNodeWeight Φ t =
      (quadNodeShift Φ.constraints.length a +
        ((∑ i : Fin a, brutePosCell 2 Φ.constraints ((t i).val + (Φ.n + 1) * Φ.n)) +
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : Fin a × Fin a ↦ p.1 < p.2,
            brutePosCell 2 Φ.constraints ((t p.1).val + (Φ.n + 1) * (t p.2).val))) -
        ((∑ i : Fin a, bruteNegCell 2 Φ.constraints ((t i).val + (Φ.n + 1) * Φ.n)) +
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : Fin a × Fin a ↦ p.1 < p.2,
            bruteNegCell 2 Φ.constraints ((t p.1).val + (Φ.n + 1) * (t p.2).val)) := rfl

/-- Cross-weight shift `a_r * a_s * (32 * F.length)` (`O(1)`!) ensuring all cross weights on
`Nodup` set instances are non-negative `ℕ`. -/
@[expose] def quadCrossShift (F : ConstraintFamily) (ar as : ℕ) : ℕ :=
  ar * as * (32 * F.length)

/-- Formula for `quadCrossShift F ar as`. -/
theorem quadCrossShift_eq (F : ConstraintFamily) (ar as : ℕ) :
    quadCrossShift F ar as = ar * as * (32 * F.length) := rfl

/-- Shifted non-negative cross weight `CW_{rs}^+(t_r, t_s)` between `t_r : Fin ar → Fin n` and
`t_s : Fin as → Fin n`. -/
@[expose] def quadCrossWeight {F : ConstraintFamily} (Φ : CSPInstance F) {ar as : ℕ}
    (tr : Fin ar → Fin Φ.n) (ts : Fin as → Fin Φ.n) : ℕ :=
  let n := Φ.n
  let posPart :=
    ∑ i : Fin ar, ∑ j : Fin as, brutePosCell 2 Φ.constraints ((tr i).val + (n + 1) * (ts j).val)
  let negPart :=
    ∑ i : Fin ar, ∑ j : Fin as, bruteNegCell 2 Φ.constraints ((tr i).val + (n + 1) * (ts j).val)
  (quadCrossShift F ar as + posPart) - negPart

/-- Arithmetic formula for `quadCrossWeight Φ tr ts`. -/
theorem quadCrossWeight_eq {F : ConstraintFamily} (Φ : CSPInstance F) {ar as : ℕ}
    (tr : Fin ar → Fin Φ.n) (ts : Fin as → Fin Φ.n) :
    quadCrossWeight Φ tr ts =
      (quadCrossShift F ar as +
        ∑ i : Fin ar, ∑ j : Fin as,
          brutePosCell 2 Φ.constraints ((tr i).val + (Φ.n + 1) * (ts j).val)) -
        ∑ i : Fin ar, ∑ j : Fin as,
          bruteNegCell 2 Φ.constraints ((tr i).val + (Φ.n + 1) * (ts j).val) := rfl

/-- Upper bound and signed integer value of `quadNodeWeight` when `familyMaxArity F ≤ 2`. -/
theorem quadNodeWeight_bounds_and_eq {F : ConstraintFamily} (har : familyMaxArity F ≤ 2)
    (Φ : CSPInstance F) {a : ℕ} (t : Fin a → Fin Φ.n) :
    let n := Φ.n
    let m := Φ.constraints.length
    let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin a × Fin a ↦ p.1 < p.2
    quadNodeWeight Φ t ≤ 2 * quadNodeShift m a ∧
    (quadNodeWeight Φ t : ℤ) - (quadNodeShift m a : ℤ) =
      (∑ i : Fin a,
        ((brutePosCell 2 Φ.constraints ((t i).val + (n + 1) * n) : ℤ) -
         (bruteNegCell 2 Φ.constraints ((t i).val + (n + 1) * n) : ℤ))) +
      (∑ p ∈ pairs,
        ((brutePosCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val) : ℤ) -
         (bruteNegCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val) : ℤ))) := by
  intro n m pairs
  have hcell16 : ∀ addr,
      brutePosCell 2 Φ.constraints addr ≤ 16 * m ∧
      bruteNegCell 2 Φ.constraints addr ≤ 16 * m := fun addr ↦ by
    have hb := brutePosNegCell_le 2 Φ.constraints addr
    have hpow : 4 ^ familyMaxArity F ≤ 16 := Nat.pow_le_pow_right (by decide) har
    exact ⟨hb.1.trans (Nat.mul_le_mul_right m hpow), hb.2.trans (Nat.mul_le_mul_right m hpow)⟩
  have hp_card : pairs.card ≤ a * a :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hpos_le :
      (∑ i : Fin a, brutePosCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
      (∑ p ∈ pairs, brutePosCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val)) ≤
      quadNodeShift m a := by
    have h1 : ∑ i : Fin a, brutePosCell 2 Φ.constraints ((t i).val + (n + 1) * n) ≤
        a * (16 * m) :=
      (Finset.sum_le_sum fun i _ ↦ (hcell16 _).1).trans (by simp)
    have h2 : ∑ p ∈ pairs, brutePosCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val) ≤
        (a * a) * (16 * m) :=
      (Finset.sum_le_sum fun p _ ↦ (hcell16 _).1).trans
        (by simpa using Nat.mul_le_mul_right (16 * m) hp_card)
    dsimp only [quadNodeShift]; nlinarith
  have hneg_le :
      (∑ i : Fin a, bruteNegCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
      (∑ p ∈ pairs, bruteNegCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val)) ≤
      quadNodeShift m a := by
    have h1 : ∑ i : Fin a, bruteNegCell 2 Φ.constraints ((t i).val + (n + 1) * n) ≤
        a * (16 * m) :=
      (Finset.sum_le_sum fun i _ ↦ (hcell16 _).2).trans (by simp)
    have h2 : ∑ p ∈ pairs, bruteNegCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val) ≤
        (a * a) * (16 * m) :=
      (Finset.sum_le_sum fun p _ ↦ (hcell16 _).2).trans
        (by simpa using Nat.mul_le_mul_right (16 * m) hp_card)
    dsimp only [quadNodeShift]; nlinarith
  dsimp only [quadNodeWeight, n, m, pairs] at hpos_le hneg_le ⊢
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- Constant upper bound `2 * quadCrossShift F ar as` (`O(1)`) and signed integer value of
`quadCrossWeight` on duplicate-free set instances whenever `∀ i j, tr i < ts j`. -/
theorem quadCrossWeight_bounds_and_eq {F : ConstraintFamily} (har : familyMaxArity F ≤ 2)
    (x : CSPSetInstance F) {ar as : ℕ}
    (tr : Fin ar → Fin x.inst.n) (ts : Fin as → Fin x.inst.n)
    (hlt : ∀ i j, tr i < ts j) :
    let n := x.inst.n
    quadCrossWeight x.inst tr ts ≤ 2 * quadCrossShift F ar as ∧
    (quadCrossWeight x.inst tr ts : ℤ) - (quadCrossShift F ar as : ℤ) =
      ∑ i : Fin ar, ∑ j : Fin as,
        ((brutePosCell 2 x.inst.constraints ((tr i).val + (n + 1) * (ts j).val) : ℤ) -
         (bruteNegCell 2 x.inst.constraints ((tr i).val + (n + 1) * (ts j).val) : ℤ)) := by
  intro n
  have hpos_le :
      (∑ i : Fin ar, ∑ j : Fin as,
        brutePosCell 2 x.inst.constraints ((tr i).val + (n + 1) * (ts j).val)) ≤
      quadCrossShift F ar as := by
    calc _ ≤ ∑ _i : Fin ar, ∑ _j : Fin as, (32 * F.length) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (brutePosNegCell_two_pair_le_of_nodup har x (hlt i j)).1
      _ = quadCrossShift F ar as := by simp [quadCrossShift, Nat.mul_assoc]
  have hneg_le :
      (∑ i : Fin ar, ∑ j : Fin as,
        bruteNegCell 2 x.inst.constraints ((tr i).val + (n + 1) * (ts j).val)) ≤
      quadCrossShift F ar as := by
    calc _ ≤ ∑ _i : Fin ar, ∑ _j : Fin as, (32 * F.length) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (brutePosNegCell_two_pair_le_of_nodup har x (hlt i j)).2
      _ = quadCrossShift F ar as := by simp [quadCrossShift, Nat.mul_assoc]
  dsimp only [quadCrossWeight, n] at hpos_le hneg_le ⊢
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_sum, Finset.sum_sub_distrib]
  ring

/-- Total constant shift added across all 3 node weights and 3 cross weights. -/
@[expose] def quadTotalShift (F : ConstraintFamily) (k m : ℕ) : ℕ :=
  quadNodeShift m (quadA1 k) + quadNodeShift m (quadA2 k) + quadNodeShift m (quadA3 k) +
  quadCrossShift F (quadA1 k) (quadA2 k) + quadCrossShift F (quadA2 k) (quadA3 k) +
  quadCrossShift F (quadA1 k) (quadA3 k)

/-- Sum decomposition of `quadTotalShift F k m`. -/
theorem quadTotalShift_eq (F : ConstraintFamily) (k m : ℕ) :
    quadTotalShift F k m =
      quadNodeShift m (quadA1 k) + quadNodeShift m (quadA2 k) + quadNodeShift m (quadA3 k) +
      quadCrossShift F (quadA1 k) (quadA2 k) + quadCrossShift F (quadA2 k) (quadA3 k) +
      quadCrossShift F (quadA1 k) (quadA3 k) := rfl

/-- Master tripartite evaluation identity on duplicate-free set instances (`3 ≤ k`,
`familyMaxArity F ≤ 2`): for any valid tripartite tuple `(t_1, t_2, t_3)`,
`posEmpty + NW_1 + NW_2 + NW_3 + CW_{12} + CW_{23} + CW_{13}` equals
`x.inst.eval (decide (· ∈ triUnion t1 t2 t3)) + negEmpty + quadTotalShift F k m`. -/
theorem quadTripartite_eval_eq {F : ConstraintFamily} {k : ℕ} (hk : 3 ≤ k)
    (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F)
    {t1 : Fin (quadA1 k) → Fin x.inst.n}
    {t2 : Fin (quadA2 k) → Fin x.inst.n}
    {t3 : Fin (quadA3 k) → Fin x.inst.n}
    (hv : ValidTriTriple hk t1 t2 t3) :
    let n := x.inst.n
    let m := x.inst.constraints.length
    let emptyAddr := n + (n + 1) * n
    brutePosCell 2 x.inst.constraints emptyAddr +
      (quadNodeWeight x.inst t1 + quadNodeWeight x.inst t2 + quadNodeWeight x.inst t3) +
      (quadCrossWeight x.inst t1 t2 + quadCrossWeight x.inst t2 t3 +
        quadCrossWeight x.inst t1 t3) =
    x.inst.eval (fun u ↦ decide (u ∈ triUnion t1 t2 t3)) +
      bruteNegCell 2 x.inst.constraints emptyAddr + quadTotalShift F k m := by
  intro n m emptyAddr
  obtain ⟨hlt12, hlt23, hlt13, _⟩ := validTriTriple_lt_and_card hk hv
  obtain ⟨hm1, hm2, hm3, _, _⟩ := hv
  let S := triUnion t1 t2 t3
  let cell (addr : ℕ) : ℤ :=
    (brutePosCell 2 x.inst.constraints addr : ℤ) - (bruteNegCell 2 x.inst.constraints addr : ℤ)
  have hev := eval_eq_deg2Cell_sum har x.inst S
  have hnw1 := (quadNodeWeight_bounds_and_eq har x.inst t1).2
  have hnw2 := (quadNodeWeight_bounds_and_eq har x.inst t2).2
  have hnw3 := (quadNodeWeight_bounds_and_eq har x.inst t3).2
  have hcw12 := (quadCrossWeight_bounds_and_eq har x t1 t2 hlt12).2
  have hcw23 := (quadCrossWeight_bounds_and_eq har x t2 t3 hlt23).2
  have hcw13 := (quadCrossWeight_bounds_and_eq har x t1 t3 hlt13).2
  have hd12 : Disjoint (Finset.univ.image t1) (Finset.univ.image t2) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hx2
      exact ne_of_lt (hlt12 i j) hEq.symm
  have hd12_3 : Disjoint (Finset.univ.image t1 ∪ Finset.univ.image t2) (Finset.univ.image t3) :=
    Finset.disjoint_left.mpr fun _ hx12 hx3 ↦ by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx3
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hx1; exact ne_of_lt (hlt13 i l) hEq
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hx2; exact ne_of_lt (hlt23 j l) hEq
  have hlin_split : ∑ u ∈ S, cell (u.val + (n + 1) * n) =
      (∑ i : Fin (quadA1 k), cell ((t1 i).val + (n + 1) * n)) +
      (∑ j : Fin (quadA2 k), cell ((t2 j).val + (n + 1) * n)) +
      (∑ l : Fin (quadA3 k), cell ((t3 l).val + (n + 1) * n)) := by
    dsimp only [S, triUnion]
    rw [Finset.sum_union hd12_3, Finset.sum_union hd12,
      Finset.sum_image (fun _ _ _ _ h ↦ hm1.injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ hm2.injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ hm3.injective h)]
  have hpair_split : ∑ p ∈ orderedPairsOf S, cell (p.1.val + (n + 1) * p.2.val) =
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (quadA1 k) × Fin (quadA1 k) ↦
        p.1 < p.2), cell ((t1 p.1).val + (n + 1) * (t1 p.2).val)) +
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (quadA2 k) × Fin (quadA2 k) ↦
        p.1 < p.2), cell ((t2 p.1).val + (n + 1) * (t2 p.2).val)) +
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (quadA3 k) × Fin (quadA3 k) ↦
        p.1 < p.2), cell ((t3 p.1).val + (n + 1) * (t3 p.2).val)) +
      (∑ i : Fin (quadA1 k), ∑ j : Fin (quadA2 k), cell ((t1 i).val + (n + 1) * (t2 j).val)) +
      (∑ j : Fin (quadA2 k), ∑ l : Fin (quadA3 k), cell ((t2 j).val + (n + 1) * (t3 l).val)) +
      (∑ i : Fin (quadA1 k), ∑ l : Fin (quadA3 k), cell ((t1 i).val + (n + 1) * (t3 l).val)) := by
    let P11 := ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (quadA1 k) × Fin (quadA1 k) ↦ p.1 < p.2)).image fun p ↦ (t1 p.1, t1 p.2)
    let P22 := ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (quadA2 k) × Fin (quadA2 k) ↦ p.1 < p.2)).image fun p ↦ (t2 p.1, t2 p.2)
    let P33 := ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (quadA3 k) × Fin (quadA3 k) ↦ p.1 < p.2)).image fun p ↦ (t3 p.1, t3 p.2)
    let P12 := (Finset.univ ×ˢ Finset.univ : Finset (Fin (quadA1 k) × Fin (quadA2 k))).image
      fun p ↦ (t1 p.1, t2 p.2)
    let P23 := (Finset.univ ×ˢ Finset.univ : Finset (Fin (quadA2 k) × Fin (quadA3 k))).image
      fun p ↦ (t2 p.1, t3 p.2)
    let P13 := (Finset.univ ×ˢ Finset.univ : Finset (Fin (quadA1 k) × Fin (quadA3 k))).image
      fun p ↦ (t1 p.1, t3 p.2)
    have htag : ∀ u ∈ S,
        (∃ i, t1 i = u) ∧ ¬(∃ j, t2 j = u) ∧ ¬(∃ l, t3 l = u) ∨
        ¬(∃ i, t1 i = u) ∧ (∃ j, t2 j = u) ∧ ¬(∃ l, t3 l = u) ∨
        ¬(∃ i, t1 i = u) ∧ ¬(∃ j, t2 j = u) ∧ (∃ l, t3 l = u) := by
      intro u hu
      simp only [S, triUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩
      · exact Or.inl ⟨⟨i, rfl⟩,
          fun ⟨j, h⟩ ↦ ne_of_lt (hlt12 i j) h.symm,
          fun ⟨l, h⟩ ↦ ne_of_lt (hlt13 i l) h.symm⟩
      · exact Or.inr (Or.inl ⟨fun ⟨i, h⟩ ↦ ne_of_lt (hlt12 i j) h, ⟨j, rfl⟩,
          fun ⟨l, h⟩ ↦ ne_of_lt (hlt23 j l) h.symm⟩)
      · exact Or.inr (Or.inr ⟨fun ⟨i, h⟩ ↦ ne_of_lt (hlt13 i l) h,
          fun ⟨j, h⟩ ↦ ne_of_lt (hlt23 j l) h, ⟨l, rfl⟩⟩)
    have hP_eq : orderedPairsOf S = P11 ∪ P22 ∪ P33 ∪ P12 ∪ P23 ∪ P13 := by
      ext ⟨u, v⟩
      simp only [orderedPairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        P11, P22, P33, P12, P23, P13, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hvS⟩, huv⟩
        simp only [S, triUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hu hvS
        rcases hu with (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) | ⟨l₁, rfl⟩ <;>
          rcases hvS with (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) | ⟨l₂, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨(i₁, i₂), hm1.lt_iff_lt.mp huv, rfl, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inr ⟨(i₁, j₂), rfl, rfl⟩))
        · exact Or.inr ⟨(i₁, l₂), rfl, rfl⟩
        · exact absurd huv (not_lt_of_gt (hlt12 i₂ j₁))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(j₁, j₂), hm2.lt_iff_lt.mp huv, rfl, rfl⟩))))
        · exact Or.inl (Or.inr ⟨(j₁, l₂), rfl, rfl⟩)
        · exact absurd huv (not_lt_of_gt (hlt13 i₂ l₁))
        · exact absurd huv (not_lt_of_gt (hlt23 j₂ l₁))
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(l₁, l₂), hm3.lt_iff_lt.mp huv, rfl, rfl⟩)))
      · have hS1 : ∀ i, t1 i ∈ S := fun i ↦ by simp [S, triUnion]
        have hS2 : ∀ j, t2 j ∈ S := fun j ↦ by simp [S, triUnion]
        have hS3 : ∀ l, t3 l ∈ S := fun l ↦ by simp [S, triUnion]
        rintro (((((⟨⟨a, b⟩, hlt, rfl, rfl⟩ | ⟨⟨a, b⟩, hlt, rfl, rfl⟩) |
          ⟨⟨a, b⟩, hlt, rfl, rfl⟩) | ⟨⟨a, b⟩, rfl, rfl⟩) | ⟨⟨a, b⟩, rfl, rfl⟩) |
          ⟨⟨a, b⟩, rfl, rfl⟩)
        · exact ⟨⟨hS1 a, hS1 b⟩, hm1 hlt⟩
        · exact ⟨⟨hS2 a, hS2 b⟩, hm2 hlt⟩
        · exact ⟨⟨hS3 a, hS3 b⟩, hm3 hlt⟩
        · exact ⟨⟨hS1 a, hS2 b⟩, hlt12 a b⟩
        · exact ⟨⟨hS2 a, hS3 b⟩, hlt23 a b⟩
        · exact ⟨⟨hS1 a, hS3 b⟩, hlt13 a b⟩
    have hdisj_pair : ∀ {A B : Finset (Fin n × Fin n)},
        (∀ p ∈ A, p ∉ B) → Disjoint A B :=
      fun h ↦ Finset.disjoint_left.mpr h
    have h1_ne_2 : ∀ i j, t1 i ≠ t2 j := fun i j ↦ ne_of_lt (hlt12 i j)
    have h2_ne_3 : ∀ j l, t2 j ≠ t3 l := fun j l ↦ ne_of_lt (hlt23 j l)
    have h1_ne_3 : ∀ i l, t1 i ≠ t3 l := fun i l ↦ ne_of_lt (hlt13 i l)
    have hd_a : Disjoint P11 P22 := hdisj_pair fun _ hp hq ↦ by
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', _, hEq'⟩ := Finset.mem_image.mp hq
      exact h1_ne_2 p'.1 q'.1 (congrArg Prod.fst hEq').symm
    have hd_b : Disjoint (P11 ∪ P22) P33 := hdisj_pair fun _ hp hq ↦ by
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp1
        exact h1_ne_3 p'.1 q'.1 (congrArg Prod.fst hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp2
        exact h2_ne_3 p'.1 q'.1 (congrArg Prod.fst hEq')
    have hd_c : Disjoint (P11 ∪ P22 ∪ P33) P12 := hdisj_pair fun _ hp hq ↦ by
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_union] at hp
      rcases hp with (hp1 | hp2) | hp3
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp1
        exact h1_ne_2 p'.2 q'.2 (congrArg Prod.snd hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp2
        exact h1_ne_2 q'.1 p'.1 (congrArg Prod.fst hEq').symm
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp3
        exact h1_ne_3 q'.1 p'.1 (congrArg Prod.fst hEq').symm
    have hd_d : Disjoint (P11 ∪ P22 ∪ P33 ∪ P12) P23 := hdisj_pair fun _ hp hq ↦ by
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_union] at hp
      rcases hp with ((hp1 | hp2) | hp3) | hp12
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp1
        exact h1_ne_2 p'.1 q'.1 (congrArg Prod.fst hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp2
        exact h2_ne_3 p'.2 q'.2 (congrArg Prod.snd hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp3
        exact h2_ne_3 q'.1 p'.1 (congrArg Prod.fst hEq').symm
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp12
        exact h1_ne_2 p'.1 q'.1 (congrArg Prod.fst hEq')
    have hd_e : Disjoint (P11 ∪ P22 ∪ P33 ∪ P12 ∪ P23) P13 := hdisj_pair fun _ hp hq ↦ by
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_union] at hp
      rcases hp with (((hp1 | hp2) | hp3) | hp12) | hp23
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp1
        exact h1_ne_3 p'.2 q'.2 (congrArg Prod.snd hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp2
        exact h1_ne_2 q'.1 p'.1 (congrArg Prod.fst hEq').symm
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp3
        exact h1_ne_3 q'.1 p'.1 (congrArg Prod.fst hEq').symm
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp12
        exact h2_ne_3 p'.2 q'.2 (congrArg Prod.snd hEq')
      · obtain ⟨p', _, hEq'⟩ := Finset.mem_image.mp hp23
        exact h1_ne_2 q'.1 p'.1 (congrArg Prod.fst hEq').symm
    rw [hP_eq, Finset.sum_union hd_e, Finset.sum_union hd_d, Finset.sum_union hd_c,
      Finset.sum_union hd_b, Finset.sum_union hd_a,
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm1.injective (congrArg Prod.fst h))
        (hm1.injective (congrArg Prod.snd h))),
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm2.injective (congrArg Prod.fst h))
        (hm2.injective (congrArg Prod.snd h))),
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm3.injective (congrArg Prod.fst h))
        (hm3.injective (congrArg Prod.snd h))),
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm1.injective (congrArg Prod.fst h))
        (hm2.injective (congrArg Prod.snd h))),
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm2.injective (congrArg Prod.fst h))
        (hm3.injective (congrArg Prod.snd h))),
      Finset.sum_image (fun p _ q _ h ↦ Prod.ext (hm1.injective (congrArg Prod.fst h))
        (hm3.injective (congrArg Prod.snd h))),
      Finset.sum_product, Finset.sum_product, Finset.sum_product]
  have hz :
      ((brutePosCell 2 x.inst.constraints emptyAddr : ℤ) +
        ((quadNodeWeight x.inst t1 : ℤ) + (quadNodeWeight x.inst t2 : ℤ) +
          (quadNodeWeight x.inst t3 : ℤ)) +
        ((quadCrossWeight x.inst t1 t2 : ℤ) + (quadCrossWeight x.inst t2 t3 : ℤ) +
          (quadCrossWeight x.inst t1 t3 : ℤ))) =
      ((x.inst.eval (fun u ↦ decide (u ∈ S)) : ℤ) +
        (bruteNegCell 2 x.inst.constraints emptyAddr : ℤ) + (quadTotalShift F k m : ℤ)) := by
    dsimp only [quadTotalShift]
    push_cast
    dsimp only at hev hnw1 hnw2 hnw3 hcw12 hcw23 hcw13
    rw [hev, hlin_split, hpair_split]
    dsimp only [cell] at hlin_split hpair_split ⊢
    linarith
  exact_mod_cast hz

/-! ### 4. 3D Dyadic Diagonal-Dominance Pruning and Exact Optimality Theorem -/

/-- A 3D box index `(I1, I2, I3) : ℕ × ℕ × ℕ`. -/
abbrev Box3 := ℕ × ℕ × ℕ

/-- Shift `t = min(b.1, min(b.2.1, b.2.2))` of a 3D box `b`. -/
@[expose] def boxShift (b : Box3) : ℕ :=
  min b.1 (min b.2.1 b.2.2)

/-- Formula for `boxShift b`. -/
theorem boxShift_eq (b : Box3) : boxShift b = min b.1 (min b.2.1 b.2.2) := rfl

/-- Diagonal identifier `(b.1 - t, b.2.1 - t, b.2.2 - t)` of a 3D box `b`. -/
@[expose] def boxDiag (b : Box3) : Box3 :=
  let t := boxShift b
  (b.1 - t, b.2.1 - t, b.2.2 - t)

/-- Coordinate formula for `boxDiag b`. -/
theorem boxDiag_eq (b : Box3) :
    boxDiag b = (b.1 - boxShift b, b.2.1 - boxShift b, b.2.2 - boxShift b) := rfl

/-- Every 3D box satisfies `b = (d.1 + t, d.2.1 + t, d.2.2 + t)` with
`d.1 = 0 ∨ d.2.1 = 0 ∨ d.2.2 = 0`. -/
theorem boxDiag_add_boxShift (b : Box3) :
    let t := boxShift b
    let d := boxDiag b
    (d.1 + t, d.2.1 + t, d.2.2 + t) = b ∧ (d.1 = 0 ∨ d.2.1 = 0 ∨ d.2.2 = 0) := by
  rcases b with ⟨i1, i2, i3⟩
  dsimp only [boxShift, boxDiag]
  refine ⟨Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)), ?_⟩
  omega

/-- If two boxes `b*` and `b` lie on the same diagonal (`boxDiag b* = boxDiag b`) and
`boxShift b* < boxShift b`, then `b*` is strictly smaller than `b` in ALL THREE coordinates. -/
theorem box_strict_lt_of_same_diag {bStar b : Box3}
    (hdiag : boxDiag bStar = boxDiag b) (hlt : boxShift bStar < boxShift b) :
    bStar.1 < b.1 ∧ bStar.2.1 < b.2.1 ∧ bStar.2.2 < b.2.2 := by
  have h1 := (boxDiag_add_boxShift bStar).1
  have h2 := (boxDiag_add_boxShift b).1
  rw [hdiag] at h1
  rcases bStar with ⟨a1, a2, a3⟩
  rcases b with ⟨c1, c2, c3⟩
  have e1 : (boxDiag (c1, c2, c3)).1 + boxShift (a1, a2, a3) = a1 := congrArg Prod.fst h1
  have e2 : (boxDiag (c1, c2, c3)).2.1 + boxShift (a1, a2, a3) = a2 :=
    congrArg (fun p ↦ p.2.1) h1
  have e3 : (boxDiag (c1, c2, c3)).2.2 + boxShift (a1, a2, a3) = a3 :=
    congrArg (fun p ↦ p.2.2) h1
  have f1 : (boxDiag (c1, c2, c3)).1 + boxShift (c1, c2, c3) = c1 := congrArg Prod.fst h2
  have f2 : (boxDiag (c1, c2, c3)).2.1 + boxShift (c1, c2, c3) = c2 :=
    congrArg (fun p ↦ p.2.1) h2
  have f3 : (boxDiag (c1, c2, c3)).2.2 + boxShift (c1, c2, c3) = c3 :=
    congrArg (fun p ↦ p.2.2) h2
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-- Number of distinct diagonals among boxes in `[0, M1) × [0, M2) × [0, M3)` is at most
`M2 * M3 + M1 * M3 + M1 * M2`. -/
theorem card_diags_in_box_grid_le (M1 M2 M3 : ℕ) (S : Finset Box3)
    (hbounds : ∀ b ∈ S, b.1 < M1 ∧ b.2.1 < M2 ∧ b.2.2 < M3)
    (hinj : ∀ b₁ ∈ S, ∀ b₂ ∈ S, boxDiag b₁ = boxDiag b₂ → b₁ = b₂) :
    S.card ≤ M2 * M3 + M1 * M3 + M1 * M2 := by
  let D := S.image boxDiag
  have hcard_eq : S.card = D.card :=
    (Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ hEq ↦ hinj b₁ hb₁ b₂ hb₂ hEq).symm
  let D1 := (Finset.range M2 ×ˢ Finset.range M3).image fun p ↦ (0, p.1, p.2)
  let D2 := (Finset.range M1 ×ˢ Finset.range M3).image fun p ↦ (p.1, 0, p.2)
  let D3 := (Finset.range M1 ×ˢ Finset.range M2).image fun p ↦ (p.1, p.2, 0)
  have hsub : D ⊆ D1 ∪ D2 ∪ D3 := by
    intro d hd
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hb1, hb2, hb3⟩ := hbounds b hbS
    have hd_lt : (boxDiag b).1 < M1 ∧ (boxDiag b).2.1 < M2 ∧ (boxDiag b).2.2 < M3 := by
      dsimp only [boxDiag]; exact ⟨by omega, by omega, by omega⟩
    rcases (boxDiag_add_boxShift b).2 with h0 | h0 | h0
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
      refine Finset.mem_image.mpr ⟨((boxDiag b).2.1, (boxDiag b).2.2),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd_lt.2.1, Finset.mem_range.mpr hd_lt.2.2⟩, ?_⟩
      rcases hd : boxDiag b with ⟨x1, x2, x3⟩; rw [hd] at h0; dsimp at h0; subst h0; rfl
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      refine Finset.mem_image.mpr ⟨((boxDiag b).1, (boxDiag b).2.2),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd_lt.1, Finset.mem_range.mpr hd_lt.2.2⟩, ?_⟩
      rcases hd : boxDiag b with ⟨x1, x2, x3⟩; rw [hd] at h0; dsimp at h0; subst h0; rfl
    · refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_image.mpr ⟨((boxDiag b).1, (boxDiag b).2.1),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd_lt.1, Finset.mem_range.mpr hd_lt.2.1⟩, ?_⟩
      rcases hd : boxDiag b with ⟨x1, x2, x3⟩; rw [hd] at h0; dsimp at h0; subst h0; rfl
  have hc1 : D1.card ≤ M2 * M3 := Finset.card_image_le.trans (by simp)
  have hc2 : D2.card ≤ M1 * M3 := Finset.card_image_le.trans (by simp)
  have hc3 : D3.card ≤ M1 * M2 := Finset.card_image_le.trans (by simp)
  calc S.card = D.card := hcard_eq
    _ ≤ (D1 ∪ D2 ∪ D3).card := Finset.card_le_card hsub
    _ ≤ (D1 ∪ D2).card + D3.card := Finset.card_union_le _ _
    _ ≤ D1.card + D2.card + D3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ M2 * M3 + M1 * M3 + M1 * M2 := by omega

/-- Specification of a diagonal-pruned active-box set `nextBoxes` obtained from `prevBoxes` at
refinement step `(s_prev = 2 * s_next)` for exponent triple `(a1, a2, a3)` and valid-triangle
relation ` ValidTri : ℕ → ℕ → ℕ → Prop`. -/
structure IsDyadicRefinement (a1 a2 a3 sNext : ℕ) (ValidTri : ℕ → ℕ → ℕ → Prop)
    (prevBoxes nextBoxes : List Box3) : Prop where
  /-- Every box in `nextBoxes` contains at least one valid triangle. -/
  all_valid : ∀ b ∈ nextBoxes,
    ∃ v1 v2 v3,
      b.1 * sNext ^ a1 ≤ v1 ∧ v1 < (b.1 + 1) * sNext ^ a1 ∧
      b.2.1 * sNext ^ a2 ≤ v2 ∧ v2 < (b.2.1 + 1) * sNext ^ a2 ∧
      b.2.2 * sNext ^ a3 ≤ v3 ∧ v3 < (b.2.2 + 1) * sNext ^ a3 ∧
      ValidTri v1 v2 v3
  /-- Every valid child of any box in `prevBoxes` is dominated on its diagonal by some box in
  `nextBoxes` with smaller or equal `boxShift`. -/
  covers_children : ∀ p ∈ prevBoxes,
    ∀ c1 < 2 ^ a1, ∀ c2 < 2 ^ a2, ∀ c3 < 2 ^ a3,
      let child : Box3 := (2 ^ a1 * p.1 + c1, 2 ^ a2 * p.2.1 + c2, 2 ^ a3 * p.2.2 + c3)
      (∃ v1 v2 v3,
        child.1 * sNext ^ a1 ≤ v1 ∧ v1 < (child.1 + 1) * sNext ^ a1 ∧
        child.2.1 * sNext ^ a2 ≤ v2 ∧ v2 < (child.2.1 + 1) * sNext ^ a2 ∧
        child.2.2 * sNext ^ a3 ≤ v3 ∧ v3 < (child.2.2 + 1) * sNext ^ a3 ∧
        ValidTri v1 v2 v3) →
      ∃ bStar ∈ nextBoxes, boxDiag bStar = boxDiag child ∧ boxShift bStar ≤ boxShift child

/-- One-step optimality preservation of 3D dyadic diagonal-dominance pruning: if `nw1, nw2, nw3`
are non-increasing (`u ≤ v → nw v ≤ nw u`), `sNext > 0`, and `prevBoxes` contains a box containing
a valid triangle of score `≥ OPT`, then so does `nextBoxes`! -/
theorem dyadicRefinement_preserves_opt {a1 a2 a3 sNext OPT : ℕ}
    {ValidTri : ℕ → ℕ → ℕ → Prop}
    {nw1 nw2 nw3 : ℕ → ℕ}
    (hs : 0 < sNext)
    (hmono1 : ∀ {u v : ℕ}, u ≤ v → nw1 v ≤ nw1 u)
    (hmono2 : ∀ {u v : ℕ}, u ≤ v → nw2 v ≤ nw2 u)
    (hmono3 : ∀ {u v : ℕ}, u ≤ v → nw3 v ≤ nw3 u)
    {prevBoxes nextBoxes : List Box3}
    (href : IsDyadicRefinement a1 a2 a3 sNext ValidTri prevBoxes nextBoxes)
    (hprev : ∃ p ∈ prevBoxes, ∃ v1 v2 v3,
      p.1 * (2 * sNext) ^ a1 ≤ v1 ∧ v1 < (p.1 + 1) * (2 * sNext) ^ a1 ∧
      p.2.1 * (2 * sNext) ^ a2 ≤ v2 ∧ v2 < (p.2.1 + 1) * (2 * sNext) ^ a2 ∧
      p.2.2 * (2 * sNext) ^ a3 ≤ v3 ∧ v3 < (p.2.2 + 1) * (2 * sNext) ^ a3 ∧
      ValidTri v1 v2 v3 ∧ OPT ≤ nw1 v1 + nw2 v2 + nw3 v3) :
    ∃ b ∈ nextBoxes, ∃ u1 u2 u3,
      b.1 * sNext ^ a1 ≤ u1 ∧ u1 < (b.1 + 1) * sNext ^ a1 ∧
      b.2.1 * sNext ^ a2 ≤ u2 ∧ u2 < (b.2.1 + 1) * sNext ^ a2 ∧
      b.2.2 * sNext ^ a3 ≤ u3 ∧ u3 < (b.2.2 + 1) * sNext ^ a3 ∧
      ValidTri u1 u2 u3 ∧ OPT ≤ nw1 u1 + nw2 u2 + nw3 u3 := by
  obtain ⟨p, hp_mem, v1, v2, v3, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hv3_lo, hv3_hi, hv_tri, hopt⟩ :=
    hprev
  have hchild_coord : ∀ (a I v : ℕ),
      I * (2 * sNext) ^ a ≤ v → v < (I + 1) * (2 * sNext) ^ a →
      ∃ c < 2 ^ a,
        (2 ^ a * I + c) * sNext ^ a ≤ v ∧ v < (2 ^ a * I + c + 1) * sNext ^ a := by
    intro a I v hlo hhi
    have hsp : 0 < sNext ^ a := Nat.pow_pos hs
    have h2p : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hmul_pow : (2 * sNext) ^ a = 2 ^ a * sNext ^ a := Nat.mul_pow 2 sNext a
    rw [hmul_pow] at hlo hhi
    let J := v / sNext ^ a
    have hJ_lo : J * sNext ^ a ≤ v := Nat.div_mul_le_self v (sNext ^ a)
    have hJ_hi : v < (J + 1) * sNext ^ a := by
      rw [Nat.succ_mul, Nat.mul_comm J (sNext ^ a)]
      have hdm := Nat.div_add_mod v (sNext ^ a)
      have hmod := Nat.mod_lt v hsp
      dsimp only [J]
      omega
    have hIJ_lo : 2 ^ a * I ≤ J := by
      by_contra hnot
      have hle : J + 1 ≤ 2 ^ a * I := by omega
      have h1 := Nat.mul_le_mul_right (sNext ^ a) hle
      have h2 : (2 ^ a * I) * sNext ^ a = I * (2 ^ a * sNext ^ a) := by ring
      omega
    have hIJ_hi : J < 2 ^ a * (I + 1) := by
      by_contra hnot
      have hle : 2 ^ a * (I + 1) ≤ J := by omega
      have h1 := Nat.mul_le_mul_right (sNext ^ a) hle
      have h2 : (2 ^ a * (I + 1)) * sNext ^ a = (I + 1) * (2 ^ a * sNext ^ a) := by ring
      omega
    refine ⟨J - 2 ^ a * I, by rw [Nat.mul_succ] at hIJ_hi; omega, ?_, ?_⟩
    · rw [show 2 ^ a * I + (J - 2 ^ a * I) = J from by omega]; exact hJ_lo
    · rw [show 2 ^ a * I + (J - 2 ^ a * I) + 1 = J + 1 from by omega]; exact hJ_hi
  obtain ⟨c1, hc1, hj1_lo, hj1_hi⟩ := hchild_coord a1 p.1 v1 hv1_lo hv1_hi
  obtain ⟨c2, hc2, hj2_lo, hj2_hi⟩ := hchild_coord a2 p.2.1 v2 hv2_lo hv2_hi
  obtain ⟨c3, hc3, hj3_lo, hj3_hi⟩ := hchild_coord a3 p.2.2 v3 hv3_lo hv3_hi
  let child : Box3 := (2 ^ a1 * p.1 + c1, 2 ^ a2 * p.2.1 + c2, 2 ^ a3 * p.2.2 + c3)
  obtain ⟨bStar, hb_mem, hdiag, hshift_le⟩ :=
    href.covers_children p hp_mem c1 hc1 c2 hc2 c3 hc3
      ⟨v1, v2, v3, hj1_lo, hj1_hi, hj2_lo, hj2_hi, hj3_lo, hj3_hi, hv_tri⟩
  rcases Nat.eq_or_lt_of_le hshift_le with hEq_t | hlt_t
  · have hb_eq : bStar = child := by
      have h1 := (boxDiag_add_boxShift bStar).1
      have h2 := (boxDiag_add_boxShift child).1
      rw [hdiag, hEq_t] at h1
      exact h1.symm.trans h2
    exact ⟨bStar, hb_mem, v1, v2, v3, hb_eq ▸ hj1_lo, hb_eq ▸ hj1_hi, hb_eq ▸ hj2_lo,
      hb_eq ▸ hj2_hi, hb_eq ▸ hj3_lo, hb_eq ▸ hj3_hi, hv_tri, hopt⟩
  · obtain ⟨hlt1, hlt2, hlt3⟩ := box_strict_lt_of_same_diag hdiag hlt_t
    obtain ⟨u1, u2, u3, hu1_lo, hu1_hi, hu2_lo, hu2_hi, hu3_lo, hu3_hi, hu_tri⟩ :=
      href.all_valid bStar hb_mem
    have hu1_le : u1 ≤ v1 := by
      have : (bStar.1 + 1) * sNext ^ a1 ≤ child.1 * sNext ^ a1 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt1)
      dsimp only [child] at this; omega
    have hu2_le : u2 ≤ v2 := by
      have : (bStar.2.1 + 1) * sNext ^ a2 ≤ child.2.1 * sNext ^ a2 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt2)
      dsimp only [child] at this; omega
    have hu3_le : u3 ≤ v3 := by
      have : (bStar.2.2 + 1) * sNext ^ a3 ≤ child.2.2 * sNext ^ a3 :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt3)
      dsimp only [child] at this; omega
    have h1 := hmono1 hu1_le
    have h2 := hmono2 hu2_le
    have h3 := hmono3 hu3_le
    exact ⟨bStar, hb_mem, u1, u2, u3, hu1_lo, hu1_hi, hu2_lo, hu2_hi, hu3_lo, hu3_hi, hu_tri,
      by omega⟩

end Papers.arxiv_2505_17314

end
