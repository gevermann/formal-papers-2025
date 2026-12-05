module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19276.SREToAutomata

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# State Elimination and Kleene–Schützenberger Characterization for SREs

Formalization of `lemma: automata-to-SRE` (`main.tex:662-686`) and `thm:kleene-characterisation`
(`main.tex:653-658`) of *Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.plusSeries`: finite-per-word Kleene plus
  `∑_{k=1}^{|w|} nonemptyPow f k w`.
* `SREClosure`: smallest class containing `{dirac [σ] | σ : α}` closed under convex combinations,
  Cauchy products, and discounted Kleene star.
* `diracNilWFA`: 1-state normalized locally stochastic WFA realizing `dirac []`.

## Main results

* `automata_to_sre_of_nil_zero`: constructive `ε`-free state elimination for `f [] = 0`.
* `mem_sreClosure_iff_exists_sre`: equivalence between `SREClosure α` and `SRE.semantics`.
* `not_exists_sre_dirac_nil`, `not_automata_to_sre_literal`, `not_kleene_characterisation_literal`:
  disproofs of the literal unrestricted claims via `dirac []`.
* `kleene_characterisation_nil_zero` (Sharp Repair A): `SREClosure α f ↔`
  `IsStochasticRational f ∧ f [] = 0`.
* `kleene_characterisation_with_dirac_nil` (Sharp Repair B): characterization on all of `α*`.
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators

/-! ### Weighted SREs and constructive `ε`-free state elimination (`lemma: automata-to-SRE`) -/

section StateElimination

variable {α : Type*}

/-- Finite-per-word Kleene plus `f⁺(w) = ∑_{k=1}^{|w|} nonemptyPow f k w`. -/
def plusSeries (f : QuantLang α) : QuantLang α := fun w ↦
  ∑ k ∈ Finset.Icc 1 w.length, nonemptyPow f k w

theorem plusSeries_nil (f : QuantLang α) : plusSeries f [] = 0 := by
  simp [plusSeries]

private theorem nonemptyPow_smul (m : ℝ) (f : QuantLang α) (k : ℕ) (w : List α) :
    nonemptyPow (fun u ↦ m * f u) k w = m ^ k * nonemptyPow f k w := by
  induction k generalizing w with
  | zero => simp [nonemptyPow_zero]
  | succ k ih =>
    rw [nonemptyPow_succ, nonemptyPow_succ, pow_succ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (w.drop i)]
    ring

private theorem plusSeries_smul_eq_discountedStar {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (f : QuantLang α) :
    plusSeries (fun u ↦ m * f u) = fun w ↦ (m / (1 - m)) * discountedStar (1 - m) f w := by
  funext w
  rw [plusSeries, discountedStar_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [nonemptyPow_smul]
  have h1m_ne : 1 - m ≠ 0 := by linarith
  have hsub : 1 - (1 - m) = m := by ring
  rw [hsub]
  have hpow : m * m ^ (k - 1) = m ^ k := by
    cases k with
    | zero => omega
    | succ k => simp [pow_succ']
  calc m ^ k * nonemptyPow f k w
      = (m * m ^ (k - 1)) * nonemptyPow f k w := by rw [hpow]
    _ = m / (1 - m) * ((1 - m) * m ^ (k - 1) * nonemptyPow f k w) := by
        field_simp [h1m_ne]

private def IsWSRE (g : QuantLang α) : Prop :=
  g = 0 ∨ ∃ (m : ℝ) (r : SRE α), 0 < m ∧ g = fun w ↦ m * r.semantics w

private theorem isWSRE_zero : IsWSRE (0 : QuantLang α) := Or.inl rfl

private theorem isWSRE_nonneg {g : QuantLang α} (hg : IsWSRE g) (w : List α) : 0 ≤ g w := by
  rcases hg with rfl | ⟨m, r, hm, rfl⟩
  · exact le_rfl
  · exact mul_nonneg hm.le (r.semantics_isStochastic.nonneg w)

private theorem isWSRE_nil {g : QuantLang α} (hg : IsWSRE g) : g [] = 0 := by
  rcases hg with rfl | ⟨m, r, _, rfl⟩
  · rfl
  · simp [r.semantics_nil]

private theorem isWSRE_summable {g : QuantLang α} (hg : IsWSRE g) : Summable g := by
  rcases hg with rfl | ⟨m, r, _, rfl⟩
  · exact summable_zero
  · exact r.semantics_isStochastic.summable.mul_left m

private theorem isWSRE_smul {c : ℝ} (hc : 0 ≤ c) {g : QuantLang α} (hg : IsWSRE g) :
    IsWSRE (fun w ↦ c * g w) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · left; funext w; simp
  · rcases hg with rfl | ⟨m, r, hm, rfl⟩
    · left; funext w; simp
    · right
      refine ⟨c * m, r, mul_pos hcpos hm, ?_⟩
      funext w; ring

private theorem isWSRE_dirac_singleton {c : ℝ} (hc : 0 ≤ c) (σ : α) :
    IsWSRE (fun w ↦ c * dirac [σ] w) := by
  have h1 : IsWSRE (dirac [σ]) :=
    Or.inr ⟨1, SRE.atom σ, one_pos, by funext w; simp [SRE.semantics_atom]⟩
  exact isWSRE_smul hc h1

private theorem isWSRE_add {g₁ g₂ : QuantLang α} (h₁ : IsWSRE g₁) (h₂ : IsWSRE g₂) :
    IsWSRE (fun w ↦ g₁ w + g₂ w) := by
  rcases h₁ with rfl | ⟨m₁, r₁, hm₁, rfl⟩
  · simpa using h₂
  · rcases h₂ with rfl | ⟨m₂, r₂, hm₂, rfl⟩
    · right; exact ⟨m₁, r₁, hm₁, by funext w; simp⟩
    · have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
      let p : ℝ := m₁ / (m₁ + m₂)
      have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hm₁ hm, (div_lt_one hm).mpr (by linarith)⟩
      right
      refine ⟨m₁ + m₂, SRE.convex p hp r₁ r₂, hm, ?_⟩
      funext w
      rw [SRE.semantics_convex, convexComb_apply]
      dsimp only [p]
      have hne : m₁ + m₂ ≠ 0 := hm.ne'
      field_simp [hne]
      ring

private theorem isWSRE_finset_sum {ι : Type*} (s : Finset ι) (g : ι → QuantLang α)
    (hg : ∀ i ∈ s, IsWSRE (g i)) : IsWSRE (fun w ↦ ∑ i ∈ s, g i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (funext fun _ ↦ Finset.sum_empty)
  | @insert a s ha ih =>
    have hsum : (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w := by
      funext w; exact Finset.sum_insert ha
    rw [hsum]
    exact isWSRE_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem isWSRE_cauchyProd {g₁ g₂ : QuantLang α} (h₁ : IsWSRE g₁) (h₂ : IsWSRE g₂) :
    IsWSRE (cauchyProd g₁ g₂) := by
  rcases h₁ with rfl | ⟨m₁, r₁, hm₁, rfl⟩
  · left; funext w; simp [cauchyProd_apply]
  · rcases h₂ with rfl | ⟨m₂, r₂, hm₂, rfl⟩
    · left; funext w; simp [cauchyProd_apply]
    · right
      refine ⟨m₁ * m₂, SRE.prod r₁ r₂, mul_pos hm₁ hm₂, ?_⟩
      funext w
      rw [SRE.semantics_prod]
      simp only [cauchyProd_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem isWSRE_plusSeries {g : QuantLang α} (hg : IsWSRE g) (hlt : totalMass g < 1) :
    IsWSRE (plusSeries g) := by
  rcases hg with rfl | ⟨m, r, hm, rfl⟩
  · left
    funext w
    rw [plusSeries]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    cases k with
    | zero => omega
    | succ k => simp [nonemptyPow_succ]
  · have htot : totalMass (fun w ↦ m * r.semantics w) = m := by
      rw [totalMass_eq_tsum]
      have h := (r.semantics_isStochastic.hasSum.mul_left m).tsum_eq
      simpa using h
    have hm1 : m < 1 := htot ▸ hlt
    have hp : 1 - m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    right
    refine ⟨m / (1 - m), SRE.star (1 - m) hp r, div_pos hm (by linarith), ?_⟩
    rw [plusSeries_smul_eq_discountedStar hm hm1 r.semantics, SRE.semantics_star]

private theorem exists_sre_of_isWSRE_of_isStochastic {g : QuantLang α} (hg : IsWSRE g)
    (hst : IsStochastic g) : ∃ r : SRE α, r.semantics = g := by
  rcases hg with rfl | ⟨m, r, hm, rfl⟩
  · exact absurd (hst.hasSum.unique hasSum_zero) one_ne_zero
  · have hm1 : m = 1 := by
      have h1 := (r.semantics_isStochastic.hasSum.mul_left m).unique hst.hasSum
      linarith
    exact ⟨r, by funext w; simp [hm1]⟩

/-- Associativity of the Cauchy product of quantitative languages. -/
private theorem cauchyProd_assoc (f g h : QuantLang α) :
    cauchyProd (cauchyProd f g) h = cauchyProd f (cauchyProd g h) := by
  funext w
  simp only [cauchyProd_apply, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (w.length + 1),
        ∑ j ∈ Finset.range ((w.take k).length + 1),
          f ((w.take k).take j) * g ((w.take k).drop j) * h (w.drop k) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        f (w.take p.2) * (g ((w.take p.1).drop p.2) * h (w.drop p.1)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [List.length_take_of_le hk_le]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [List.take_take, Nat.min_eq_left hj_le, mul_assoc]
  have h2 : ∑ j ∈ Finset.range (w.length + 1),
        ∑ m ∈ Finset.range ((w.drop j).length + 1),
          f (w.take j) * (g ((w.drop j).take m) * h ((w.drop j).drop m)) =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun j ↦ Finset.range (w.length - j + 1)),
        f (w.take q.1) * (g ((w.drop q.1).take q.2) * h (w.drop (q.1 + q.2))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.length_drop]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [List.drop_drop]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine Sigma.ext ?_ ?_
    · dsimp; omega
    · rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hdrop_take : (w.take p.1).drop p.2 = (w.drop p.2).take (p.1 - p.2) := by
      rw [List.drop_take]
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    rw [hdrop_take, hadd]

/-- Nonempty-path weight from `i` to `j` in `W : WFA α (Fin n)` using only strictly intermediate
states of index `< k`. -/
private def pathWeight {n : ℕ} (W : WFA α (Fin n)) (k : ℕ) (i j : Fin n) : List α → ℝ
  | [] => 0
  | [a] => W.mu a i j
  | a :: b :: u =>
      ∑ r : Fin n, if r.1 < k then W.mu a i r * pathWeight W k r j (b :: u) else 0

private theorem pathWeight_nonneg {n : ℕ} {W : WFA α (Fin n)} (hW : W.IsNonneg) (k : ℕ)
    (i j : Fin n) (w : List α) : 0 ≤ pathWeight W k i j w := by
  have hW' := WFA.isNonneg_iff.mp hW
  induction w generalizing i with
  | nil => exact le_rfl
  | cons a w ih =>
    cases w with
    | nil => exact hW'.2.1 a i j
    | cons b u =>
      rw [pathWeight]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      split_ifs
      · exact mul_nonneg (hW'.2.1 a i r) (ih r)
      · exact le_rfl

private theorem pathWeight_zero_eq_fintype [Fintype α] {n : ℕ} (W : WFA α (Fin n)) (i j : Fin n) :
    pathWeight W 0 i j = fun w ↦ ∑ a : α, W.mu a i j * dirac [a] w := by
  funext w
  cases w with
  | nil =>
    simp only [pathWeight]
    exact (Finset.sum_eq_zero fun a _ ↦ by
      rw [dirac_of_ne (List.cons_ne_nil a []).symm, mul_zero]).symm
  | cons a w =>
    cases w with
    | nil =>
      simp only [pathWeight]
      rw [Finset.sum_eq_single a]
      · rw [dirac_self, mul_one]
      · intro b _ hba
        rw [dirac_of_ne (by simp [Ne.symm hba]), mul_zero]
      · intro habs; exact (habs (Finset.mem_univ a)).elim
    | cons b u =>
      simp only [pathWeight, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun c _ ↦ by rw [dirac_of_ne (by simp), mul_zero]).symm

private theorem pathWeight_top_tail {n : ℕ} (W : WFA α (Fin n)) (i : Fin n)
    (a : α) (u : List α) :
    ∑ j : Fin n, pathWeight W n i j (a :: u) * W.gam j = W.tail (a :: u) i := by
  induction u generalizing i a with
  | nil =>
    simp [pathWeight, Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct]
  | cons b u ih =>
    simp only [pathWeight, Fin.is_lt, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin n,
        ∑ j : Fin n, W.mu a i r * pathWeight W n r j (b :: u) * W.gam j =
          W.mu a i r * W.tail (b :: u) r := fun r ↦ by
      rw [← ih r b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner]
    rfl

private theorem pathWeight_top_series {n : ℕ} (W : WFA α (Fin n)) (heps : W.series [] = 0) :
    W.series = fun w ↦ ∑ i : Fin n, ∑ j : Fin n, W.lam i * W.gam j * pathWeight W n i j w := by
  funext w
  cases w with
  | nil => simp [heps, pathWeight]
  | cons a u =>
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, ← pathWeight_top_tail W _ a u,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem sum_pathWeight_length_le [Fintype α] {n : ℕ} {W : WFA α (Fin n)} (hW : W.IsNonneg)
    (k : ℕ) (L : ℕ) (hL : 1 ≤ L) (i j : Fin n) :
    ∑ v : Fin L → α, pathWeight W k i j (List.ofFn v) ≤ (W.totalMatrix ^ L) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  rw [add_comm]
  induction m generalizing i with
  | zero =>
    let e : α ≃ (Fin 1 → α) :=
      { toFun := fun a _ ↦ a
        invFun := fun v ↦ v 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by ext x; fin_cases x; rfl }
    rw [← Fintype.sum_equiv e (fun a ↦ pathWeight W k i j (List.ofFn (e a)))
      (fun v ↦ pathWeight W k i j (List.ofFn v)) (fun _ ↦ rfl)]
    have h1 : ∀ a : α, pathWeight W k i j (List.ofFn (e a)) = W.mu a i j := fun a ↦ by
      have : List.ofFn (e a) = [a] := by simp [e]
      rw [this, pathWeight]
    simp_rw [h1]
    rw [pow_one, WFA.totalMatrix_apply]
  | succ m ih =>
    let e : (α × (Fin (m + 1) → α)) ≃ (Fin (m + 2) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, fun x ↦ v x.succ)
        left_inv := fun ⟨a, v⟩ ↦ by simp
        right_inv := fun v ↦ by ext x; refine Fin.cases ?_ ?_ x <;> simp }
    rw [← Fintype.sum_equiv e (fun p ↦ pathWeight W k i j (List.ofFn (e p)))
      (fun v ↦ pathWeight W k i j (List.ofFn v)) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hW' := WFA.isNonneg_iff.mp hW
    have hcons : ∀ (a : α) (v : Fin (m + 1) → α),
        pathWeight W k i j (List.ofFn (e (a, v))) ≤
          ∑ r : Fin n, W.mu a i r * pathWeight W k r j (List.ofFn v) := fun a v ↦ by
      have hlist : List.ofFn (e (a, v)) = a :: v 0 :: List.ofFn (fun x : Fin m ↦ v x.succ) := by
        change List.ofFn (Fin.cons a v) = _
        rw [List.ofFn_succ, List.ofFn_succ]
        rfl
      have hvlist : List.ofFn v = v 0 :: List.ofFn (fun x : Fin m ↦ v x.succ) := by
        rw [List.ofFn_succ]
      rw [hlist, pathWeight, ← hvlist]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hW'.2.1 a i r) (pathWeight_nonneg hW k r j _)
    calc ∑ a : α, ∑ v : Fin (m + 1) → α, pathWeight W k i j (List.ofFn (e (a, v)))
        ≤ ∑ a : α, ∑ v : Fin (m + 1) → α,
            ∑ r : Fin n, W.mu a i r * pathWeight W k r j (List.ofFn v) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun v _ ↦ hcons a v
      _ = ∑ r : Fin n, W.totalMatrix i r *
            ∑ v : Fin (m + 1) → α, pathWeight W k r j (List.ofFn v) := by
          trans ∑ a : α, ∑ r : Fin n, W.mu a i r *
              ∑ v : Fin (m + 1) → α, pathWeight W k r j (List.ofFn v)
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ by
              rw [← Finset.sum_mul, WFA.totalMatrix_apply]
      _ ≤ ∑ r : Fin n, W.totalMatrix i r * (W.totalMatrix ^ (m + 1)) r j :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r) (W.totalMatrix_nonneg hW i r)
      _ = (W.totalMatrix ^ (m + 2)) i j := by
          symm
          rw [pow_succ', Matrix.mul_apply]

/-- Recursive decomposition of paths from `i` to `j` with `t` internal visits to state `m`. -/
private def visitsWeight {n : ℕ} (W : WFA α (Fin n)) (k : ℕ) (m i j : Fin n) : ℕ → QuantLang α
  | 0 => pathWeight W k i j
  | t + 1 => cauchyProd (pathWeight W k i m) (visitsWeight W k m m j t)

private theorem visitsWeight_eq_zero_of_length_le {n : ℕ} (W : WFA α (Fin n)) (k : ℕ)
    (m i j : Fin n) (t : ℕ) (w : List α) (h : w.length ≤ t) :
    visitsWeight W k m i j t w = 0 := by
  induction t generalizing i w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst hw; rfl
  | succ t ih =>
    rw [visitsWeight, cauchyProd_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp [pathWeight]
    · have hdrop : (w.drop r).length ≤ t := by rw [List.length_drop]; omega
      rw [ih m (w.drop r) hdrop, mul_zero]

private theorem visitsWeight_mm_eq_nonemptyPow {n : ℕ} (W : WFA α (Fin n)) (k : ℕ) (m : Fin n)
    (t : ℕ) :
    visitsWeight W k m m m t = nonemptyPow (pathWeight W k m m) (t + 1) := by
  induction t with
  | zero =>
    funext w
    rw [visitsWeight, nonemptyPow_one]
    cases w <;> simp [pathWeight]
  | succ t ih =>
    rw [visitsWeight, ih, ← nonemptyPow_succ_eq_cauchyProd (by rfl : pathWeight W k m m [] = 0)]

private theorem visitsWeight_mj_succ {n : ℕ} (W : WFA α (Fin n)) (k : ℕ) (m j : Fin n) (t : ℕ) :
    visitsWeight W k m m j (t + 1) =
      cauchyProd (nonemptyPow (pathWeight W k m m) (t + 1)) (pathWeight W k m j) := by
  induction t with
  | zero =>
    rw [visitsWeight, visitsWeight]
    have h1 : nonemptyPow (pathWeight W k m m) 1 = pathWeight W k m m := by
      funext w; rw [nonemptyPow_one]; cases w <;> simp [pathWeight]
    rw [h1]
  | succ t ih =>
    rw [visitsWeight, ih, ← cauchyProd_assoc,
      ← nonemptyPow_succ_eq_cauchyProd (by rfl : pathWeight W k m m [] = 0)]

private theorem pathWeight_succ_eq_sum_visits {n : ℕ} (W : WFA α (Fin n)) {k : ℕ} (hk : k < n)
    (i j : Fin n) (w : List α) :
    pathWeight W (k + 1) i j w =
      ∑ t ∈ Finset.range w.length, visitsWeight W k ⟨k, hk⟩ i j t w := by
  let m : Fin n := ⟨k, hk⟩
  induction hlen : w.length using Nat.strong_induction_on generalizing i w with
  | _ L ih =>
    cases w with
    | nil => subst hlen; simp [pathWeight]
    | cons a u =>
      cases u with
      | nil => subst hlen; simp [pathWeight, visitsWeight]
      | cons b u =>
        subst hlen
        have hLu : (b :: u).length < (a :: b :: u).length := by simp
        have hstep : pathWeight W (k + 1) i j (a :: b :: u) =
            (∑ r : Fin n, if r.1 < k then W.mu a i r * pathWeight W (k + 1) r j (b :: u) else 0) +
              W.mu a i m * pathWeight W (k + 1) m j (b :: u) := by
          rw [pathWeight]
          have hsplit : ∀ r : Fin n,
              (if r.1 < k + 1 then W.mu a i r * pathWeight W (k + 1) r j (b :: u) else 0) =
              (if r.1 < k then W.mu a i r * pathWeight W (k + 1) r j (b :: u) else 0) +
              (if r = m then W.mu a i r * pathWeight W (k + 1) r j (b :: u) else 0) := fun r ↦ by
            by_cases h1 : r.1 < k
            · have h2 : r.1 < k + 1 := by omega
              have hne : r ≠ m := fun h ↦ by subst h; simp [m] at h1
              simp [h1, h2, hne]
            · by_cases heq : r = m
              · subst heq; simp [m]
              · have h2 : ¬(r.1 < k + 1) := by
                  intro hlt
                  apply heq
                  apply Fin.ext
                  dsimp [m]; omega
                simp [h1, heq, h2]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [hstep]
        have hih_r : ∀ r : Fin n, pathWeight W (k + 1) r j (b :: u) =
            ∑ t ∈ Finset.range (b :: u).length, visitsWeight W k m r j t (b :: u) := fun r ↦
          ih (b :: u).length hLu r (b :: u) rfl
        simp_rw [hih_r]
        have hterm1 : (∑ r : Fin n, if r.1 < k then
              W.mu a i r * ∑ t ∈ Finset.range (b :: u).length, visitsWeight W k m r j t (b :: u)
              else 0) =
            ∑ t ∈ Finset.range (b :: u).length, ∑ r : Fin n,
              if r.1 < k then W.mu a i r * visitsWeight W k m r j t (b :: u) else 0 := by
          have hrew : ∀ r : Fin n,
              (if r.1 < k then W.mu a i r * ∑ t ∈ Finset.range (b :: u).length,
                visitsWeight W k m r j t (b :: u) else 0) =
              ∑ t ∈ Finset.range (b :: u).length,
                if r.1 < k then W.mu a i r * visitsWeight W k m r j t (b :: u) else 0 := fun r ↦ by
            split_ifs
            · exact Finset.mul_sum _ _ _
            · simp
          simp_rw [hrew]
          exact Finset.sum_comm
        rw [hterm1, Finset.mul_sum]
        have hlen_bu : (b :: u).length = u.length + 1 := rfl
        have hlen_abu : (a :: b :: u).length = u.length + 2 := rfl
        rw [hlen_bu, hlen_abu, Finset.sum_range_succ' (n := u.length + 1)]
        have ht0 : (∑ r : Fin n, if r.1 < k then W.mu a i r * visitsWeight W k m r j 0 (b :: u)
            else 0) = visitsWeight W k m i j 0 (a :: b :: u) := rfl
        have htsucc : ∀ s : ℕ,
            (∑ r : Fin n, if r.1 < k then
              W.mu a i r * visitsWeight W k m r j (s + 1) (b :: u) else 0) +
              W.mu a i m * visitsWeight W k m m j s (b :: u) =
            visitsWeight W k m i j (s + 1) (a :: b :: u) := fun s ↦ by
          rw [visitsWeight, cauchyProd_apply]
          have hbu_len : (a :: b :: u).length + 1 = (b :: u).length + 2 := by simp
          rw [hbu_len, Finset.sum_range_succ', Finset.sum_range_succ']
          have h0 : pathWeight W k i m ((a :: b :: u).take 0) *
              visitsWeight W k m m j s ((a :: b :: u).drop 0) = 0 := by simp [pathWeight]
          have h1 : pathWeight W k i m ((a :: b :: u).take 1) *
              visitsWeight W k m m j s ((a :: b :: u).drop 1) =
              W.mu a i m * visitsWeight W k m m j s (b :: u) := by simp [pathWeight]
          rw [h0, add_zero, h1]
          congr 1
          have hge2 : ∀ p ∈ Finset.range (b :: u).length,
              pathWeight W k i m ((a :: b :: u).take (p + 2)) *
                visitsWeight W k m m j s ((a :: b :: u).drop (p + 2)) =
              ∑ r : Fin n, if r.1 < k then
                W.mu a i r * (pathWeight W k r m ((b :: u).take (p + 1)) *
                  visitsWeight W k m m j s ((b :: u).drop (p + 1))) else 0 := fun p _ ↦ by
            have htk : (a :: b :: u).take (p + 2) = a :: b :: u.take p := rfl
            have htk' : (b :: u).take (p + 1) = b :: u.take p := rfl
            have hdr : (a :: b :: u).drop (p + 2) = (b :: u).drop (p + 1) := rfl
            rw [htk, htk', hdr, pathWeight, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs
            · ring
            · simp
          rw [Finset.sum_congr rfl hge2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs with hr
          · rw [visitsWeight, cauchyProd_apply,
              Finset.sum_range_succ']
            have h0' : pathWeight W k r m ((b :: u).take 0) *
                visitsWeight W k m m j s ((b :: u).drop 0) = 0 := by simp [pathWeight]
            rw [h0', add_zero, Finset.mul_sum]
          · simp
        rw [Finset.sum_range_succ' (n := u.length)
          (f := fun t ↦ ∑ r : Fin n, if r.1 < k then
            W.mu a i r * visitsWeight W k m r j t (b :: u) else 0),
          ht0]
        have hstep_sum :
            (∑ s ∈ Finset.range u.length, ∑ r : Fin n,
              if r.1 < k then W.mu a i r * visitsWeight W k m r j (s + 1) (b :: u) else 0) +
            ∑ s ∈ Finset.range (u.length + 1), W.mu a i m * visitsWeight W k m m j s (b :: u) =
            ∑ s ∈ Finset.range (u.length + 1), visitsWeight W k m i j (s + 1) (a :: b :: u) := by
          have hlast : (∑ r : Fin n, if r.1 < k then
              W.mu a i r * visitsWeight W k m r j (u.length + 1) (b :: u) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            split_ifs
            · rw [visitsWeight_eq_zero_of_length_le W k m r j (u.length + 1) (b :: u) (by simp),
                mul_zero]
            · rfl
          have hadd_zero :
              (∑ s ∈ Finset.range u.length, ∑ r : Fin n,
                if r.1 < k then W.mu a i r * visitsWeight W k m r j (s + 1) (b :: u) else 0) =
              ∑ s ∈ Finset.range (u.length + 1), ∑ r : Fin n,
                if r.1 < k then W.mu a i r * visitsWeight W k m r j (s + 1) (b :: u) else 0 := by
            rw [Finset.sum_range_succ, hlast, add_zero]
          rw [hadd_zero, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ htsucc s
        linarith

private theorem pathWeight_succ_eq_plusSeries {n : ℕ} (W : WFA α (Fin n)) {k : ℕ} (hk : k < n)
    (i j : Fin n) (w : List α) :
    pathWeight W (k + 1) i j w =
      pathWeight W k i j w +
        cauchyProd (pathWeight W k i ⟨k, hk⟩) (pathWeight W k ⟨k, hk⟩ j) w +
        cauchyProd (pathWeight W k i ⟨k, hk⟩)
          (cauchyProd (plusSeries (pathWeight W k ⟨k, hk⟩ ⟨k, hk⟩))
            (pathWeight W k ⟨k, hk⟩ j)) w := by
  let m : Fin n := ⟨k, hk⟩
  rw [pathWeight_succ_eq_sum_visits W hk i j w]
  cases w with
  | nil =>
    simp [pathWeight, cauchyProd_apply]
  | cons a u =>
    cases u with
    | nil =>
      simp only [List.length_singleton, Finset.sum_range_one, visitsWeight]
      have h0 : cauchyProd (pathWeight W k i m) (pathWeight W k m j) [a] = 0 := by
        simp [cauchyProd_apply, Finset.sum_range_succ, pathWeight]
      have h1 : cauchyProd (pathWeight W k i m)
          (cauchyProd (plusSeries (pathWeight W k m m)) (pathWeight W k m j)) [a] = 0 := by
        simp [cauchyProd_apply, Finset.sum_range_succ, pathWeight,
          plusSeries_nil]
      rw [h0, h1, add_zero, add_zero]
    | cons b u =>
      have hlen : (a :: b :: u).length = u.length + 2 := rfl
      rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
      have ht0 : visitsWeight W k m i j 0 (a :: b :: u) = pathWeight W k i j (a :: b :: u) := rfl
      have ht1 : visitsWeight W k m i j 1 (a :: b :: u) =
          cauchyProd (pathWeight W k i m) (pathWeight W k m j) (a :: b :: u) := rfl
      rw [ht0, ht1]
      have htail : ∑ t ∈ Finset.range u.length, visitsWeight W k m i j (t + 2) (a :: b :: u) =
          cauchyProd (pathWeight W k i m)
            (cauchyProd (plusSeries (pathWeight W k m m)) (pathWeight W k m j)) (a :: b :: u) := by
        have hstep : ∀ t : ℕ, visitsWeight W k m i j (t + 2) (a :: b :: u) =
            cauchyProd (pathWeight W k i m)
              (cauchyProd (nonemptyPow (pathWeight W k m m) (t + 1))
                (pathWeight W k m j)) (a :: b :: u) := fun t ↦ by
          rw [visitsWeight, visitsWeight_mj_succ]
        simp_rw [hstep, cauchyProd_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [← Finset.mul_sum]
        by_cases hr0 : r = 0
        · subst hr0; simp [pathWeight]
        · congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.sum_mul]
          by_cases hs_end : ((a :: b :: u).drop r).length ≤ s
          · have hdrop_nil : ((a :: b :: u).drop r).drop s = [] :=
              List.drop_eq_nil_iff.mpr hs_end
            simp [hdrop_nil, pathWeight]
          · congr 1
            let v := ((a :: b :: u).drop r).take s
            have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            have hslt : s < ((a :: b :: u).drop r).length := not_le.mp hs_end
            have hdl : ((a :: b :: u).drop r).length = u.length + 2 - r := by simp
            have hv_eq : v.length = s := List.length_take_of_le hslt.le
            have hv_le : v.length ≤ u.length := by omega
            change ∑ t ∈ Finset.range u.length,
                nonemptyPow (pathWeight W k m m) (t + 1) v = plusSeries (pathWeight W k m m) v
            rw [plusSeries]
            have hsub : Finset.range v.length ⊆ Finset.range u.length := Finset.range_mono hv_le
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_nbij (· + 1) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
                (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
              · rw [Finset.mem_range] at ht
                rw [Finset.mem_Icc]
                omega
              · rw [Finset.mem_coe, Finset.mem_Icc] at hx
                refine ⟨x - 1, ?_, by dsimp; omega⟩
                rw [Finset.mem_coe, Finset.mem_range]
                omega
            · intro t _ ht
              rw [Finset.mem_range, not_lt] at ht
              exact nonemptyPow_eq_zero_of_length_lt _ (by omega)
      linarith

private theorem totalMass_pathWeight_self_lt_one [Fintype α] {n : ℕ} {W : WFA α (Fin n)}
    (hW : W.IsNonneg) (hr : matrixSpectralRadius W.totalMatrix < 1) {k : ℕ} (hk : k < n) :
    totalMass (pathWeight W k ⟨k, hk⟩ ⟨k, hk⟩) < 1 := by
  let m : Fin n := ⟨k, hk⟩
  have hMnn := W.totalMatrix_nonneg hW
  have hfin_k1 : Summable (pathWeight W (k + 1) m m) := by
    rw [summable_list_iff_summable_length (pathWeight_nonneg hW (k + 1) m m)]
    refine Summable.of_nonneg_of_le
      (fun L ↦ Finset.sum_nonneg fun v _ ↦ pathWeight_nonneg hW (k + 1) m m _)
      (fun L ↦ ?_)
      (hasSum_pow_apply_of_matrixSpectralRadius_lt_one hMnn hr m m).summable
    cases L with
    | zero =>
      have h0 : ∑ v : Fin 0 → α, pathWeight W (k + 1) m m (List.ofFn v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have : List.ofFn v = [] := List.eq_nil_of_length_eq_zero (by simp)
          rw [this, pathWeight]
      rw [h0]
      exact pow_nonneg_of_nonneg hMnn 0 m m
    | succ L => exact sum_pathWeight_length_le hW (k + 1) (L + 1) (Nat.succ_pos L) m m
  have hfin_k : Summable (pathWeight W k m m) := by
    rw [summable_list_iff_summable_length (pathWeight_nonneg hW k m m)]
    refine Summable.of_nonneg_of_le
      (fun L ↦ Finset.sum_nonneg fun v _ ↦ pathWeight_nonneg hW k m m _)
      (fun L ↦ ?_)
      (hasSum_pow_apply_of_matrixSpectralRadius_lt_one hMnn hr m m).summable
    cases L with
    | zero =>
      have h0 : ∑ v : Fin 0 → α, pathWeight W k m m (List.ofFn v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have : List.ofFn v = [] := List.eq_nil_of_length_eq_zero (by simp)
          rw [this, pathWeight]
      rw [h0]
      exact pow_nonneg_of_nonneg hMnn 0 m m
    | succ L => exact sum_pathWeight_length_le hW k (L + 1) (Nat.succ_pos L) m m
  let s : ℝ := totalMass (pathWeight W k m m)
  have hs_eq : s = ∑' w : List α, pathWeight W k m m w := totalMass_eq_tsum _
  have hs_nn : 0 ≤ s := hs_eq ▸ tsum_nonneg (pathWeight_nonneg hW k m m)
  have hpow_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, s ^ (t + 1) ≤
      totalMass (pathWeight W (k + 1) m m) := fun N ↦ by
    have hsum_t : ∀ t : ℕ, HasSum (nonemptyPow (pathWeight W k m m) (t + 1)) (s ^ (t + 1)) := by
      intro t
      rw [hs_eq]
      exact hasSum_nonemptyPow (pathWeight_nonneg hW k m m) rfl hfin_k.hasSum (t + 1)
        (Nat.succ_pos t)
    have hsumN : HasSum (fun w ↦ ∑ t ∈ Finset.range N, nonemptyPow (pathWeight W k m m) (t + 1) w)
        (∑ t ∈ Finset.range N, s ^ (t + 1)) :=
      hasSum_sum fun t _ ↦ hsum_t t
    have hle_w : ∀ w : List α,
        ∑ t ∈ Finset.range N, nonemptyPow (pathWeight W k m m) (t + 1) w ≤
          pathWeight W (k + 1) m m w := fun w ↦ by
      rw [pathWeight_succ_eq_sum_visits W hk m m w]
      have hm_eq : (⟨k, hk⟩ : Fin n) = m := rfl
      simp_rw [hm_eq, visitsWeight_mm_eq_nonemptyPow]
      by_cases hN : N ≤ w.length
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
          fun t _ _ ↦ nonemptyPow_nonneg (pathWeight_nonneg hW k m m) (t + 1) w
      · have hsub : Finset.range w.length ⊆ Finset.range N := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        intro t _ ht
        rw [Finset.mem_range, not_lt] at ht
        exact nonemptyPow_eq_zero_of_length_lt _ (by omega)
    rw [totalMass_eq_tsum]
    exact hasSum_le hle_w hsumN hfin_k1.hasSum
  by_contra hge
  push Not at hge
  obtain ⟨N, hN⟩ := exists_nat_gt (totalMass (pathWeight W (k + 1) m m))
  have h1 : (N : ℝ) ≤ ∑ t ∈ Finset.range N, s ^ (t + 1) := by
    calc (N : ℝ) = ∑ _t ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Finset.range N, s ^ (t + 1) :=
        Finset.sum_le_sum fun t _ ↦ one_le_pow₀ hge
  linarith [hpow_le N]

private theorem isWSRE_pathWeight [Fintype α] {n : ℕ} {W : WFA α (Fin n)} (hW : W.IsNonneg)
    (hr : matrixSpectralRadius W.totalMatrix < 1) :
    ∀ k ≤ n, ∀ i j : Fin n, IsWSRE (pathWeight W k i j) := by
  intro k
  induction k with
  | zero =>
    intro _ i j
    rw [pathWeight_zero_eq_fintype]
    exact isWSRE_finset_sum Finset.univ _ fun a _ ↦
      isWSRE_dirac_singleton ((WFA.isNonneg_iff.mp hW).2.1 a i j) a
  | succ k ih =>
    intro hk i j
    have hklt : k < n := hk
    have ihk := ih (Nat.le_of_succ_le hk)
    have hplus : IsWSRE (plusSeries (pathWeight W k ⟨k, hklt⟩ ⟨k, hklt⟩)) :=
      isWSRE_plusSeries (ihk ⟨k, hklt⟩ ⟨k, hklt⟩) (totalMass_pathWeight_self_lt_one hW hr hklt)
    have heq : pathWeight W (k + 1) i j = fun w ↦
        (pathWeight W k i j w +
          cauchyProd (pathWeight W k i ⟨k, hklt⟩) (pathWeight W k ⟨k, hklt⟩ j) w) +
          cauchyProd (pathWeight W k i ⟨k, hklt⟩)
            (cauchyProd (plusSeries (pathWeight W k ⟨k, hklt⟩ ⟨k, hklt⟩))
              (pathWeight W k ⟨k, hklt⟩ j)) w := by
      funext w
      exact pathWeight_succ_eq_plusSeries W hklt i j w
    rw [heq]
    exact isWSRE_add
      (isWSRE_add (ihk i j) (isWSRE_cauchyProd (ihk i ⟨k, hklt⟩) (ihk ⟨k, hklt⟩ j)))
      (isWSRE_cauchyProd (ihk i ⟨k, hklt⟩) (isWSRE_cauchyProd hplus (ihk ⟨k, hklt⟩ j)))

/-- **Sharp Repair of `lemma: automata-to-SRE`** (`main.tex:662-686`): every stochastic rational
language with `f [] = 0` (in particular, every stochastic language realized by a locally
sub-stochastic WFA with `W.series [] = 0`) is realized by a Stochastic Regular Expression. -/
theorem automata_to_sre_of_nil_zero [Finite α] {f : QuantLang α}
    (hf : IsStochasticRational f) (heps : f [] = 0) :
    ∃ r : SRE α, r.semantics = f := by
  rcases nonempty_fintype α with ⟨_⟩
  rw [isStochasticRational_iff, isRationalNonneg_iff] at hf
  rcases hf with ⟨hst, n₀, W₀, hW₀, rfl⟩
  obtain ⟨n, W, hW, htrim, hser⟩ := W₀.exists_trim_equiv hW₀
  have hstW : IsStochastic W.series := hser ▸ hst
  have hepsW : W.series [] = 0 := by rw [hser]; exact heps
  have hr : matrixSpectralRadius W.totalMatrix < 1 :=
    W.spectralRadius_lt_one_of_summable_of_isTrim hW htrim hstW.summable
  have hW' := WFA.isNonneg_iff.mp hW
  have hwsre : IsWSRE W.series := by
    rw [pathWeight_top_series W hepsW]
    refine isWSRE_finset_sum Finset.univ _ fun i _ ↦
      isWSRE_finset_sum Finset.univ _ fun j _ ↦
        isWSRE_smul (mul_nonneg (hW'.1 i) (hW'.2.2 j)) (isWSRE_pathWeight hW hr n le_rfl i j)
  obtain ⟨r, hr_eq⟩ := exists_sre_of_isWSRE_of_isStochastic hwsre hstW
  exact ⟨r, hr_eq.trans hser⟩

end StateElimination

/-! ### Theorem `thm:kleene-characterisation`: Counterexamples and Sharp Repairs A & B -/

section KleeneCharacterisation

/-- The smallest class of quantitative languages over `α` containing `{dirac [σ] | σ : α}` and
closed under convex combinations (`p ∈ (0, 1)`), Cauchy products, and discounted Kleene star
(`p ∈ (0, 1)`) (`thm:kleene-characterisation`, `main.tex:653-658`). -/
inductive SREClosure (α : Type*) : QuantLang α → Prop where
  | atom (σ : α) : SREClosure α (dirac [σ])
  | convex {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {f₁ f₂ : QuantLang α}
      (h₁ : SREClosure α f₁) (h₂ : SREClosure α f₂) : SREClosure α (convexComb p f₁ f₂)
  | prod {f₁ f₂ : QuantLang α} (h₁ : SREClosure α f₁) (h₂ : SREClosure α f₂) :
      SREClosure α (cauchyProd f₁ f₂)
  | star {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {f : QuantLang α} (h : SREClosure α f) :
      SREClosure α (discountedStar p f)

/-- `SREClosure α` coincides exactly with the image of `SRE.semantics`. -/
theorem mem_sreClosure_iff_exists_sre {α : Type*} (f : QuantLang α) :
    SREClosure α f ↔ ∃ r : SRE α, r.semantics = f := by
  constructor
  · intro h
    induction h with
    | atom σ => exact ⟨SRE.atom σ, SRE.semantics_atom σ⟩
    | convex hp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, rfl⟩; rcases ih₂ with ⟨r₂, rfl⟩
      exact ⟨SRE.convex _ hp r₁ r₂, SRE.semantics_convex _ hp r₁ r₂⟩
    | prod _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, rfl⟩; rcases ih₂ with ⟨r₂, rfl⟩
      exact ⟨SRE.prod r₁ r₂, SRE.semantics_prod r₁ r₂⟩
    | star hp _ ih =>
      rcases ih with ⟨r, rfl⟩
      exact ⟨SRE.star _ hp r, SRE.semantics_star _ hp r⟩
  · rintro ⟨r, rfl⟩
    induction r with
    | atom σ => rw [SRE.semantics_atom]; exact SREClosure.atom σ
    | convex p hp r₁ r₂ ih₁ ih₂ => rw [SRE.semantics_convex]; exact SREClosure.convex hp ih₁ ih₂
    | prod r₁ r₂ ih₁ ih₂ => rw [SRE.semantics_prod]; exact SREClosure.prod ih₁ ih₂
    | star p hp r ih => rw [SRE.semantics_star]; exact SREClosure.star hp ih

/-- 1-state normalized locally stochastic (and strictly locally sub-stochastic) WFA realizing the
empty-word Dirac distribution `dirac []`. -/
def diracNilWFA (α : Type*) : WFA α (Fin 1) where
  lam := ![1]
  mu _ := 0
  gam := ![1]

theorem diracNilWFA_series (α : Type*) : (diracNilWFA α).series = dirac ([] : List α) := by
  funext w
  cases w with
  | nil =>
    rw [dirac_self]
    simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
      dotProduct, diracNilWFA]
  | cons a w =>
    rw [dirac_of_ne (List.cons_ne_nil a w)]
    simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
      mulVec, dotProduct, diracNilWFA]

theorem diracNilWFA_spec {α : Type*} [Fintype α] :
    (diracNilWFA α).IsNormalizedLocallyStochastic ∧
    (diracNilWFA α).IsStrictlyLocallySubStochastic ∧
    matrixSpectralRadius (diracNilWFA α).totalMatrix < 1 ∧
    IsStochasticRational (dirac ([] : List α)) := by
  have hnn : (diracNilWFA α).IsNonneg := by
    rw [WFA.isNonneg_iff]
    exact ⟨fun i ↦ by fin_cases i; norm_num [diracNilWFA],
      fun _ i j ↦ by fin_cases i; fin_cases j; norm_num [diracNilWFA],
      fun i ↦ by fin_cases i; norm_num [diracNilWFA]⟩
  have hnorm : (diracNilWFA α).IsNormalizedLocallyStochastic := by
    rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff]
    exact ⟨⟨hnn, fun i ↦ by fin_cases i; simp [diracNilWFA]⟩, by simp [diracNilWFA]⟩
  have hstrict : (diracNilWFA α).IsStrictlyLocallySubStochastic := by
    rw [WFA.isStrictlyLocallySubStochastic_iff, isStrictlyRowSubStochastic_iff,
      isRowSubStochastic_iff]
    exact ⟨hnn, ⟨fun i j ↦ by simp [WFA.totalMatrix_apply, diracNilWFA],
      fun i ↦ by simp [WFA.totalMatrix_apply, diracNilWFA]⟩,
      0, by simp [WFA.totalMatrix_apply, diracNilWFA]⟩
  have hrad : matrixSpectralRadius (diracNilWFA α).totalMatrix < 1 := by
    refine matrixSpectralRadius_lt_one_of_pow_rowSum_lt ((diracNilWFA α).totalMatrix_nonneg hnn)
      (N := 1) fun i ↦ ?_
    simp [pow_one, WFA.totalMatrix_apply, diracNilWFA]
  have hrat : IsStochasticRational (dirac ([] : List α)) := by
    rw [isStochasticRational_iff, isRationalNonneg_iff]
    exact ⟨dirac_isStochastic [], 1, diracNilWFA α, hnn, diracNilWFA_series α⟩
  exact ⟨hnorm, hstrict, hrad, hrat⟩

/-- No SRE can realize the empty-word Dirac distribution `dirac []`. -/
theorem not_exists_sre_dirac_nil (α : Type*) : ¬∃ r : SRE α, r.semantics = dirac ([] : List α) := by
  rintro ⟨r, hr⟩
  have h0 := r.semantics_nil
  rw [hr, dirac_self] at h0
  exact one_ne_zero h0

/-- **Counterexample to literal `lemma: automata-to-SRE`** (`main.tex:662-666`): `diracNilWFA Unit`
is normalized locally stochastic, strictly locally sub-stochastic, and has spectral radius `0 < 1`,
yet its language `dirac []` cannot be represented by any SRE. -/
theorem not_automata_to_sre_literal :
    ∃ W : WFA Unit (Fin 1), W.IsNormalizedLocallyStochastic ∧ W.IsStrictlyLocallySubStochastic ∧
      matrixSpectralRadius W.totalMatrix < 1 ∧ ¬∃ r : SRE Unit, r.semantics = W.series := by
  obtain ⟨hnorm, hstrict, hrad, _⟩ := diracNilWFA_spec (α := Unit)
  refine ⟨diracNilWFA Unit, hnorm, hstrict, hrad, ?_⟩
  rw [diracNilWFA_series]
  exact not_exists_sre_dirac_nil Unit

/-- **Counterexample to literal `thm:kleene-characterisation`** (`main.tex:653-658`): `dirac []`
belongs to `S^{rat}_{ℝ≥0}(Unit*)` yet does not belong to `SREClosure Unit`. -/
theorem not_kleene_characterisation_literal :
    ¬∀ f : QuantLang Unit, IsStochasticRational f ↔ SREClosure Unit f := by
  intro hall
  have hrat : IsStochasticRational (dirac ([] : List Unit)) := (diracNilWFA_spec (α := Unit)).2.2.2
  have hmem := (hall (dirac [])).mp hrat
  exact not_exists_sre_dirac_nil Unit ((mem_sreClosure_iff_exists_sre (dirac [])).mp hmem)

/-- **Sharp Repair A of `thm:kleene-characterisation`** (`main.tex:653-658`, matching `main.tex:198`
and `main.tex:718`): `SREClosure α` is precisely the class of stochastic rational languages
assigning weight `0` to the empty word `ε`. -/
theorem kleene_characterisation_nil_zero {α : Type*} [Finite α]
    (f : QuantLang α) :
    SREClosure α f ↔ IsStochasticRational f ∧ f [] = 0 := by
  rcases nonempty_fintype α with ⟨_⟩
  rw [mem_sreClosure_iff_exists_sre]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨n, W, hnorm, _, hser⟩ := sre_to_automaton r
    have hnn :=
      (WFA.isLocallyStochastic_iff.mp (WFA.isNormalizedLocallyStochastic_iff.mp hnorm).1).1
    refine ⟨?_, r.semantics_nil⟩
    rw [isStochasticRational_iff, isRationalNonneg_iff]
    exact ⟨r.semantics_isStochastic, n, W, hnn, hser⟩
  · rintro ⟨hf, heps⟩
    exact automata_to_sre_of_nil_zero hf heps

/-- **Sharp Repair B of `thm:kleene-characterisation`** (full `α*` including `ε`): a quantitative
language `f : QuantLang α` belongs to `S^{rat}_{ℝ≥0}(α*)` if and only if it is `dirac []`, the
semantics of an SRE, or a convex combination `p • dirac [] + (1 - p) • r.semantics` (`p ∈ (0, 1)`).
-/
theorem kleene_characterisation_with_dirac_nil {α : Type*} [Finite α]
    (f : QuantLang α) :
    IsStochasticRational f ↔
      f = dirac [] ∨ (∃ r : SRE α, f = r.semantics) ∨
        ∃ (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ r : SRE α,
          f = convexComb p (dirac []) r.semantics := by
  classical
  rcases nonempty_fintype α with ⟨_⟩
  constructor
  · intro hf
    have hst := (isStochasticRational_iff.mp hf).1
    have h0le : 0 ≤ f [] := hst.nonneg []
    have hle1 : f [] ≤ 1 := le_hasSum hst.hasSum [] fun w _ ↦ hst.nonneg w
    rcases h0le.eq_or_lt with h0 | hpos
    · right; left
      obtain ⟨r, hr⟩ := automata_to_sre_of_nil_zero hf h0.symm
      exact ⟨r, hr.symm⟩
    · rcases hle1.eq_or_lt with h1 | hlt1
      · left
        funext w
        by_cases hw : w = []
        · subst hw; rw [h1, dirac_self]
        · rw [dirac_of_ne hw]
          have hpair : f [] + f w ≤ 1 := by
            have hsub := sum_le_hasSum ({[], w} : Finset (List α))
              (fun u _ ↦ hst.nonneg u) hst.hasSum
            simpa [Finset.sum_pair (Ne.symm hw)] using hsub
          linarith [hst.nonneg w]
      · right; right
        let p : ℝ := f []
        have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt1⟩
        let g : QuantLang α := fun w ↦ if w = [] then 0 else f w / (1 - p)
        have h1p_pos : 0 < 1 - p := by dsimp only [p]; linarith
        have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ by
          dsimp only [g]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hst.nonneg w) h1p_pos.le
        have hf_eq : f = convexComb p (dirac []) g := by
          funext w
          rw [convexComb_apply]
          by_cases hw : w = []
          · subst hw; simp [p, g, dirac_self]
          · simp only [g, hw, ↓reduceIte, dirac_of_ne hw, mul_zero, zero_add]
            field_simp [h1p_pos.ne']
        have hg_sum : HasSum g 1 := by
          have hsub : HasSum (fun w ↦ f w - p * dirac [] w) (1 - p) := by
            have hdir := (dirac_isStochastic ([] : List α)).hasSum.mul_left p
            simpa [mul_one] using hst.hasSum.sub hdir
          have hdiv := hsub.div_const (1 - p)
          rw [div_self h1p_pos.ne'] at hdiv
          refine hdiv.congr_fun fun w ↦ ?_
          by_cases hw : w = []
          · subst hw; simp [p, g, dirac_self]
          · simp [g, hw, dirac_of_ne hw]
        have hg_rat : IsRationalNonneg g := by
          obtain ⟨n₀, W₀, hW₀, hser₀⟩ :=
            isRationalNonneg_iff.mp (isStochasticRational_iff.mp hf).2
          let Wg2 : WFA α (Fin n₀ ⊕ Fin n₀) :=
            { lam := Sum.elim (fun q ↦ (1 - p)⁻¹ * W₀.lam q) (fun _ ↦ 0)
              mu := fun a ↦ Matrix.fromBlocks 0 (W₀.mu a) 0 (W₀.mu a)
              gam := Sum.elim (fun _ ↦ 0) W₀.gam }
          have hW₀' := WFA.isNonneg_iff.mp hW₀
          have hWg2_nn : Wg2.IsNonneg := by
            rw [WFA.isNonneg_iff]
            refine ⟨fun q ↦ ?_, fun a r s ↦ ?_, fun q ↦ ?_⟩
            · cases q with
              | inl q₀ => exact mul_nonneg (inv_nonneg.mpr h1p_pos.le) (hW₀'.1 q₀)
              | inr _ => exact le_rfl
            · cases r <;> cases s <;> simp [Wg2, hW₀'.2.1]
            · cases q with
              | inl _ => exact le_rfl
              | inr q₀ => exact hW₀'.2.2 q₀
          have htailR : ∀ (w : List α) (q : Fin n₀), Wg2.tail w (Sum.inr q) = W₀.tail w q := by
            intro w
            induction w with
            | nil => intro _; rfl
            | cons a w ih =>
              intro q
              rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
              simp [mulVec, dotProduct, Fintype.sum_sum_type, Wg2, ih]
          have hser2 : Wg2.series = g := by
            funext w
            cases w with
            | nil =>
              simp [g, Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
                dotProduct, Fintype.sum_sum_type, Wg2]
            | cons a u =>
              have htailL : ∀ q : Fin n₀, Wg2.tail (a :: u) (Sum.inl q) = W₀.tail (a :: u) q := by
                intro q
                rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
                simp [mulVec, dotProduct, Fintype.sum_sum_type, Wg2, htailR u]
              simp only [g, List.cons_ne_nil, ↓reduceIte, ← hser₀,
                Cslib.Automata.Weighted.Rep.series, dotProduct, Fintype.sum_sum_type, htailL]
              simp only [Wg2, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
              rw [div_eq_inv_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [← hser2]
          exact isRationalNonneg_of_wfa Wg2 hWg2_nn
        have hg_rat_st : IsStochasticRational g :=
          isStochasticRational_iff.mpr ⟨isStochastic_mk hg_nn hg_sum, hg_rat⟩
        obtain ⟨r, hr⟩ := automata_to_sre_of_nil_zero hg_rat_st (by simp [g])
        exact ⟨p, hp, r, by rw [hf_eq, hr]⟩
  · rintro (rfl | ⟨r, rfl⟩ | ⟨p, hp, r, rfl⟩)
    · exact (diracNilWFA_spec (α := α)).2.2.2
    · exact ((kleene_characterisation_nil_zero r.semantics).mp
        ((mem_sreClosure_iff_exists_sre r.semantics).mpr ⟨r, rfl⟩)).1
    · obtain ⟨n, W, hnorm, hrW, hser⟩ := sre_to_automaton r
      have hnorm0 := (diracNilWFA_spec (α := α)).1
      have hrad0 := (diracNilWFA_spec (α := α)).2.2.1
      obtain ⟨hloc, _, hserC⟩ := convexWFA_spec hp hnorm0 hnorm hrad0 hrW
      have hnn :=
        (WFA.isLocallyStochastic_iff.mp (WFA.isNormalizedLocallyStochastic_iff.mp hloc).1).1
      rw [isStochasticRational_iff]
      refine ⟨convexComb_isStochastic (dirac_isStochastic []) r.semantics_isStochastic
        ⟨hp.1.le, hp.2.le⟩, ?_⟩
      rw [← diracNilWFA_series α, ← hser, ← hserC]
      exact isRationalNonneg_of_wfa (convexWFA p (diracNilWFA α) W) hnn

end KleeneCharacterisation

end Papers.arxiv_2510_19276
