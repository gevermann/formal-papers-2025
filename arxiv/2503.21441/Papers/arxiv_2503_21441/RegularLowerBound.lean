module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.RegularCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Graph Lower Bound Construction and Non-Vacuity Witnesses

This module formalizes Remark 3 (`rem:countSparseSubgraphsExample`, `main.tex:880-892`) of
Cameron Seth, *A Tolerant Independent Set Tester* (`arXiv:2503.21441`), together with
unconditional non-degenerate joint-hypothesis witnesses for `graph_container_lemma` and
`counting_sparse_subgraphs_regular`:

* `Papers.arxiv_2503_21441.disjointCompleteBipartite`,
  `Papers.arxiv_2503_21441.disjointCompleteBipartite_isRegularOfDegree`, and
  `Papers.arxiv_2503_21441.disjointCompleteBipartite_sparse_subgraphs_lower_bound`: the
  `d`-regular graph of `m` disjoint copies of `K_{d,d}` and its sparse-subgraph lower bound.
* `Papers.arxiv_2503_21441.graph_container_lemma_nonvacuous` and
  `Papers.arxiv_2503_21441.counting_sparse_subgraphs_regular_nonvacuous`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section DisjointBipartiteExample

/-- The `d`-regular graph formed by `m` disjoint copies of the complete bipartite graph `K_{d,d}`
on `2 m d` vertices (`rem:countSparseSubgraphsExample`, `main.tex:882`). -/
def disjointCompleteBipartite (m d : ℕ) : SimpleGraph (Fin m × Bool × Fin d) where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

instance instDecidableRelDisjointCompleteBipartite (m d : ℕ) :
    DecidableRel (disjointCompleteBipartite m d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2.1 ≠ v.2.1))

/-- `disjointCompleteBipartite m d` is `d`-regular. -/
theorem disjointCompleteBipartite_isRegularOfDegree (m d : ℕ) :
    (disjointCompleteBipartite m d).IsRegularOfDegree d := by
  intro ⟨i, b, x⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hne : (disjointCompleteBipartite m d).neighborFinset (i, b, x) =
      (Finset.univ : Finset (Fin d)).image fun y ↦ (i, !b, y) := by
    ext ⟨j, c, y⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [disjointCompleteBipartite, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hbc⟩
      refine ⟨y, rfl, ?_, rfl⟩
      cases b <;> cases c <;> simp_all
    · rintro ⟨_, rfl, rfl, rfl⟩
      cases b <;> simp
  rw [hne, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with _ h2; injection h2),
    Finset.card_univ, Fintype.card_fin]

/-- Variance identity for subset sizes on `Fin d`:
`∑_{A : Finset (Fin d)} (2 |A| - d)² = d * 2^d`. -/
private theorem sum_sq_two_mul_card_sub (d : ℕ) :
    ∑ A : Finset (Fin d), ((2 * (A.card : ℝ) - (d : ℝ)) ^ 2) = (d : ℝ) * (2 : ℝ) ^ d := by
  induction d with
  | zero =>
    simp [Finset.eq_empty_of_isEmpty]
  | succ d ih =>
    let split : Finset (Fin (d + 1)) ≃ Bool × Finset (Fin d) :=
      { toFun := fun A ↦ (0 ∈ A, Finset.univ.filter fun i : Fin d ↦ i.succ ∈ A)
        invFun := fun p ↦
          (if p.1 then {0} else ∅) ∪ p.2.image Fin.succ
        left_inv := fun A ↦ by
          ext x
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · by_cases h : (0 : Fin (d + 1)) ∈ A <;> simp [h]
          · by_cases h : (0 : Fin (d + 1)) ∈ A <;>
              simp [h, Fin.succ_ne_zero, Fin.succ_inj]
        right_inv := fun ⟨b, B⟩ ↦ by
          apply Prod.ext
          · cases b <;> simp [Fin.succ_ne_zero]
          · ext i
            cases b <;> simp [Fin.succ_ne_zero, Fin.succ_inj] }
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcard_t : ∀ B : Finset (Fin d),
        ((split.symm (true, B)).card : ℝ) = (B.card : ℝ) + 1 := by
      intro B
      have hdisj : Disjoint ({0} : Finset (Fin (d + 1))) (B.image Fin.succ) := by
        simp [Fin.succ_ne_zero]
      change (({0} ∪ B.image Fin.succ).card : ℝ) = (B.card : ℝ) + 1
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_image_of_injective _ (Fin.succ_injective d)]
      push_cast; ring
    have hcard_f : ∀ B : Finset (Fin d),
        ((split.symm (false, B)).card : ℝ) = (B.card : ℝ) := by
      intro B
      change ((∅ ∪ B.image Fin.succ).card : ℝ) = (B.card : ℝ)
      rw [Finset.empty_union, Finset.card_image_of_injective _ (Fin.succ_injective d)]
    have hsum :
        (∑ B : Finset (Fin d), (2 * ((split.symm (true, B)).card : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2) +
          (∑ B : Finset (Fin d), (2 * ((split.symm (false, B)).card : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2) =
          ∑ B : Finset (Fin d), (2 * (2 * (B.card : ℝ) - (d : ℝ)) ^ 2 + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [hcard_t B, hcard_f B]
      push_cast
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- At least `(3 / 4) * 2^d` subsets of `Fin d` have size strictly greater than `d / 4` when
`d ≥ 16`. -/
private theorem card_large_subsets_ge {d : ℕ} (hd : 16 ≤ d) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ d ≤
      (#((Finset.univ : Finset (Finset (Fin d))).filter fun A ↦ d / 4 < A.card) : ℝ) := by
  let small := (Finset.univ : Finset (Finset (Fin d))).filter fun A ↦ A.card ≤ d / 4
  let large := (Finset.univ : Finset (Finset (Fin d))).filter fun A ↦ d / 4 < A.card
  have hsmall_le : (small.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ d := by
    have h1 : (small.card : ℝ) * ((d : ℝ) / 2) ^ 2 ≤
        ∑ A ∈ small, (2 * (A.card : ℝ) - (d : ℝ)) ^ 2 := by
      calc
        (small.card : ℝ) * ((d : ℝ) / 2) ^ 2
            = ∑ _A ∈ small, ((d : ℝ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ small, (2 * (A.card : ℝ) - (d : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun A hA ↦ ?_
              have hle : A.card ≤ d / 4 := (Finset.mem_filter.mp hA).2
              have hle_r : (A.card : ℝ) ≤ (d : ℝ) / 4 := by
                have : 4 * A.card ≤ d := by omega
                have : (4 : ℝ) * (A.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
                linarith
              nlinarith
    have h2 : ∑ A ∈ small, (2 * (A.card : ℝ) - (d : ℝ)) ^ 2 ≤ (d : ℝ) * (2 : ℝ) ^ d := by
      rw [← sum_sq_two_mul_card_sub d]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
    have hd_r : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3 : (small.card : ℝ) * (d : ℝ) ^ 2 ≤ 4 * (d : ℝ) * (2 : ℝ) ^ d := by nlinarith
    have h4 : (small.card : ℝ) * (d : ℝ) ≤ 4 * (2 : ℝ) ^ d :=
      le_of_mul_le_mul_right (by nlinarith : (small.card : ℝ) * (d : ℝ) * (d : ℝ) ≤
        (4 * (2 : ℝ) ^ d) * (d : ℝ)) (by linarith)
    nlinarith
  have hadd : (small.card : ℝ) + (large.card : ℝ) = (2 : ℝ) ^ d := by
    have hnat : small.card + large.card = (Finset.univ : Finset (Finset (Fin d))).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin d)))) (p := fun A ↦ A.card ≤ d / 4)
      have heq : (Finset.univ : Finset (Finset (Fin d))).filter (fun A ↦ ¬ A.card ≤ d / 4) =
          large := by
        ext A; simp only [large, Finset.mem_filter, not_le]
      rwa [heq] at h
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  linarith

private theorem div_pow_le_choose {d r : ℕ} (hr : r ≤ d) (hr_pos : 0 < r) :
    ((d : ℝ) / (r : ℝ)) ^ r ≤ (d.choose r : ℝ) := by
  have h1 : ∀ j < r, ((d : ℝ) / (r : ℝ)) ≤ ((d - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ) := by
    intro j hj
    have hrj_pos : (0 : ℝ) < ((r - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - j)
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    rw [div_le_div_iff₀ hr_pos_r hrj_pos, Nat.cast_sub (by omega : j ≤ d),
      Nat.cast_sub (by omega : j ≤ r)]
    have hdr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hprod_le : ((d : ℝ) / (r : ℝ)) ^ r ≤
      (∏ j ∈ Finset.range r, ((d - j : ℕ) : ℝ)) / (∏ j ∈ Finset.range r, ((r - j : ℕ) : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    calc
      ((d : ℝ) / (r : ℝ)) ^ r = ∏ _j ∈ Finset.range r, ((d : ℝ) / (r : ℝ)) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range r, (((d - j : ℕ) : ℝ) / ((r - j : ℕ) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              (fun j hj ↦ h1 j (Finset.mem_range.mp hj))
  have hdesc_eq : ∀ a m : ℕ, ∏ j ∈ Finset.range m, (a - j) = a.descFactorial m := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  have hnum : ∏ j ∈ Finset.range r, ((d - j : ℕ) : ℝ) = (d.descFactorial r : ℝ) := by
    rw [← Nat.cast_prod, hdesc_eq]
  have hden : ∏ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) = (r.factorial : ℝ) := by
    rw [← Nat.cast_prod, hdesc_eq, Nat.descFactorial_self]
  rw [hnum, hden] at hprod_le
  refine hprod_le.trans ?_
  have hid : (r.factorial : ℝ) * (d.choose r : ℝ) = (d.descFactorial r : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d r).symm
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀ hfac_pos, mul_comm, hid]

/-- **Remark 3 (`rem:countSparseSubgraphsExample`, `main.tex:880-892`)**:
In the `d`-regular graph `disjointCompleteBipartite m d` on `n = 2 m d` vertices (`m ≥ 1`,
`k ≥ 1`, `128 * k ≤ d`), the number of induced subgraphs of edge density at most
`(1 / k) * (d / n)` is at least
`2 ^ ((n / 2) * (1 + 1 / (2 d) + (1 / 256) * log₂(128 k) / k))`. -/
theorem disjointCompleteBipartite_sparse_subgraphs_lower_bound {m d : ℕ} {k : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 128 * k ≤ (d : ℝ)) :
    let n : ℝ := (Fintype.card (Fin m × Bool × Fin d) : ℝ)
    (2 : ℝ) ^ ((n / 2) * (1 + 1 / (2 * (d : ℝ)) +
        (1 / 256) * Real.logb 2 (128 * k) / k)) ≤
      (Nat.card {J : Finset (Fin m × Bool × Fin d) //
        subgraphEdgeDensity (disjointCompleteBipartite m d) J ≤
          (1 / k) * ((d : ℝ) / n)} : ℝ) := by
  classical
  intro n
  have hn_eq : n = 2 * (m : ℝ) * (d : ℝ) := by
    simp only [n, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast; ring
  have hd_ge128 : 128 ≤ d := by
    have : (128 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_pos : 0 < k := by linarith
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  set r : ℕ := ⌊(d : ℝ) / (128 * k)⌋₊
  have hr_ge1 : 1 ≤ r := Nat.le_floor (by simpa using (one_le_div (by positivity)).mpr hd)
  have hr_le_real : (r : ℝ) ≤ (d : ℝ) / (128 * k) := Nat.floor_le (by positivity)
  have hr_ge_half : (d : ℝ) / (256 * k) ≤ (r : ℝ) := by
    have hlt : (d : ℝ) / (128 * k) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
    have h2 : (d : ℝ) / (128 * k) = 2 * ((d : ℝ) / (256 * k)) := by ring
    linarith
  have hr_lt_quarter : r ≤ d / 4 := by
    have h1 : (r : ℝ) ≤ (d : ℝ) / 128 := hr_le_real.trans (div_le_div_of_nonneg_left hd_pos.le
      (by norm_num) (by linarith))
    have h2 : 128 * r ≤ d := by
      have : (128 : ℝ) * (r : ℝ) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    omega
  let largeHalf : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Finset (Fin d))).filter fun A ↦ d / 4 < A.card
  let smallHalf : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Fin d)).powersetCard r
  let copyChoice := Bool × {A : Finset (Fin d) // A ∈ largeHalf} ×
    {B : Finset (Fin d) // B ∈ smallHalf}
  let mkSubset : (Fin m → copyChoice) → Finset (Fin m × Bool × Fin d) := fun f ↦
    (Finset.univ : Finset (Fin m)).biUnion fun i ↦
      let c := f i
      (c.2.1.1.image fun x ↦ (i, c.1, x)) ∪ (c.2.2.1.image fun y ↦ (i, !c.1, y))
  have hmem_mk : ∀ (f : Fin m → copyChoice) (i : Fin m) (b : Bool) (x : Fin d),
      (i, b, x) ∈ mkSubset f ↔
        (b = (f i).1 ∧ x ∈ (f i).2.1.1) ∨ (b = !(f i).1 ∧ x ∈ (f i).2.2.1) := by
    intro f i b x
    simp only [mkSubset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨j, ⟨y, hy, rfl, rfl, rfl⟩ | ⟨y, hy, rfl, rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, hy⟩
      · exact Or.inr ⟨rfl, hy⟩
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact ⟨i, Or.inl ⟨x, hx, rfl, rfl, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨x, hx, rfl, rfl, rfl⟩⟩
  have hslice : ∀ (f : Fin m → copyChoice) (i : Fin m) (b : Bool),
      ((Finset.univ : Finset (Fin d)).filter fun x ↦ (i, b, x) ∈ mkSubset f) =
        if b = (f i).1 then (f i).2.1.1 else (f i).2.2.1 := by
    intro f i b
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_mk]
    by_cases hb : b = (f i).1
    · subst hb; simp
    · have hb' : b = !(f i).1 := by cases b <;> cases hfi : (f i).1 <;> simp_all
      simp [hb']
  have hinj : Function.Injective mkSubset := by
    intro f₁ f₂ heq
    funext i
    have hside : (f₁ i).1 = (f₂ i).1 := by
      by_contra hne
      have hcard1 : ((Finset.univ : Finset (Fin d)).filter
          fun x ↦ (i, (f₁ i).1, x) ∈ mkSubset f₁).card > d / 4 := by
        rw [hslice]; simp only [↓reduceIte]
        exact (Finset.mem_filter.mp (f₁ i).2.1.2).2
      have hcard2 : ((Finset.univ : Finset (Fin d)).filter
          fun x ↦ (i, (f₁ i).1, x) ∈ mkSubset f₂).card = r := by
        rw [hslice]; simp only [hne, ↓reduceIte]
        exact (Finset.mem_powersetCard.mp (f₂ i).2.2.2).2
      rw [heq] at hcard1
      omega
    have hA : (f₁ i).2.1.1 = (f₂ i).2.1.1 := by
      have h1 := hslice f₁ i (f₁ i).1
      have h2 := hslice f₂ i (f₂ i).1
      rw [heq] at h1
      simp only [↓reduceIte] at h1 h2
      rw [← hside] at h2
      exact h1.symm.trans h2
    have hB : (f₁ i).2.2.1 = (f₂ i).2.2.1 := by
      have h1 := hslice f₁ i !(f₁ i).1
      have h2 := hslice f₂ i !(f₂ i).1
      rw [heq] at h1
      have hne1 : (!(f₁ i).1) ≠ (f₁ i).1 := by cases (f₁ i).1 <;> simp
      have hne2 : (!(f₂ i).1) ≠ (f₂ i).1 := by cases (f₂ i).1 <;> simp
      simp only [eq_false hne1, ↓reduceIte] at h1
      simp only [eq_false hne2, ↓reduceIte] at h2
      rw [← hside] at h2
      exact h1.symm.trans h2
    rcases hf₁ : f₁ i with ⟨b₁, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩
    rcases hf₂ : f₂ i with ⟨b₂, ⟨A₂, hA₂⟩, ⟨B₂, hB₂⟩⟩
    rw [hf₁, hf₂] at hside hA hB
    simp only at hside hA hB
    subst hside; subst hA; subst hB; rfl
  have hsparse_mk : ∀ f : Fin m → copyChoice,
      subgraphEdgeDensity (disjointCompleteBipartite m d) (mkSubset f) ≤
        (1 / k) * ((d : ℝ) / n) := by
    intro f
    let J := mkSubset f
    have hJ_card : m * (d / 4 + 1) ≤ J.card := by
      let part : Fin m → Finset (Fin m × Bool × Fin d) :=
        fun i ↦ (f i).2.1.1.image fun x ↦ (i, (f i).1, x)
      have hsub : (Finset.univ : Finset (Fin m)).biUnion part ⊆ J := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hvi⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) part := by
        intro i _ j _ hij
        change Disjoint (part i) (part j)
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rcases Finset.mem_image.mp hvi with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hvj with ⟨y, _, heq⟩
        exact hij (congrArg Prod.fst heq).symm
      have hcard_u := Finset.card_biUnion hdisj
      have hge : ∑ i : Fin m, (part i).card ≥ m * (d / 4 + 1) := by
        calc
          ∑ i : Fin m, (part i).card
              ≥ ∑ _i : Fin m, (d / 4 + 1) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Finset.card_image_of_injective _
                  (fun _ _ h ↦ by injection h with _ h2; injection h2)]
                exact (Finset.mem_filter.mp (f i).2.1.2).2
          _ = m * (d / 4 + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact hge.trans (hcard_u ▸ Finset.card_le_card hsub)
    have hJ_gt : n / 8 < (J.card : ℝ) := by
      have hd4 : (d : ℝ) / 4 < ((d / 4 + 1 : ℕ) : ℝ) := by
        have : d < 4 * (d / 4 + 1) := by omega
        have : (d : ℝ) < 4 * ((d / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hmul : (m : ℝ) * ((d : ℝ) / 4) < (m : ℝ) * ((d / 4 + 1 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hd4 hm_pos
      have hcast : (m : ℝ) * ((d / 4 + 1 : ℕ) : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_card
      rw [hn_eq]
      linarith
    have hJ_ge2 : 2 ≤ J.card := by
      have : 2 ≤ m * (d / 4 + 1) := by nlinarith
      omega
    have hE_le : inducedEdgeCount (disjointCompleteBipartite m d) J ≤ m * r * d := by
      let minors : Finset (Fin m × Bool × Fin d) :=
        (Finset.univ : Finset (Fin m)).biUnion fun i ↦
          (f i).2.2.1.image fun y ↦ (i, !(f i).1, y)
      have hminors_sub : minors ⊆ J := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hvi⟩
      have hminors_card : minors.card ≤ m * r := by
        calc
          minors.card ≤ ∑ i : Fin m, ((f i).2.2.1.image fun y ↦ (i, !(f i).1, y)).card :=
            Finset.card_biUnion_le
          _ = ∑ _i : Fin m, r := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.card_image_of_injective _
                  (fun _ _ h ↦ by injection h with _ h2; injection h2)]
                exact (Finset.mem_powersetCard.mp (f i).2.2.2).2
          _ = m * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2E : inducedEdgeCount (disjointCompleteBipartite m d) J ≤
          ∑ v ∈ minors, (disjointCompleteBipartite m d).inducedDeg J v := by
        have hsum_deg := two_mul_inducedEdgeCount (disjointCompleteBipartite m d) J
        have hno_inner : ∀ u ∈ J \ minors, ∀ v ∈ J \ minors,
            ¬ (disjointCompleteBipartite m d).Adj u v := by
          intro ⟨i, b, x⟩ hu ⟨j, c, y⟩ hv hadj
          rcases hadj with ⟨hij, hbc⟩
          subst hij
          have hu' := Finset.mem_sdiff.mp hu
          have hv' := Finset.mem_sdiff.mp hv
          have hu_side : b = (f i).1 := by
            rcases (hmem_mk f i b x).mp hu'.1 with ⟨hb, _⟩ | ⟨hb, hx⟩
            · exact hb
            · exfalso
              exact hu'.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨x, hx, by rw [hb]⟩⟩)
          have hv_side : c = (f i).1 := by
            rcases (hmem_mk f i c y).mp hv'.1 with ⟨hc, _⟩ | ⟨hc, hy⟩
            · exact hc
            · exfalso
              exact hv'.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨y, hy, by rw [hc]⟩⟩)
          exact hbc (hu_side.trans hv_side.symm)
        have hno_minors : ∀ u ∈ minors, ∀ v ∈ minors,
            ¬ (disjointCompleteBipartite m d).Adj u v := by
          intro ⟨i, b, x⟩ hu ⟨j, c, y⟩ hv hadj
          rcases hadj with ⟨hij, hbc⟩
          subst hij
          rcases Finset.mem_biUnion.mp hu with ⟨i', _, hui'⟩
          rcases Finset.mem_image.mp hui' with ⟨x', _, hux⟩
          injection hux with hi' hb'
          rcases Finset.mem_biUnion.mp hv with ⟨j', _, hvj'⟩
          rcases Finset.mem_image.mp hvj' with ⟨y', _, hvy⟩
          injection hvy with hj' hc'
          have hb_eq : b = !(f i).1 := by rw [← hi']; exact (congrArg Prod.fst hb').symm
          have hc_eq : c = !(f i).1 := by
            dsimp only at hj'; rw [← hj']; exact (congrArg Prod.fst hc').symm
          exact hbc (hb_eq.trans hc_eq.symm)
        have hdeg_sum_eq :
            ∑ v ∈ J, (disjointCompleteBipartite m d).inducedDeg J v =
              2 * ∑ v ∈ minors, (disjointCompleteBipartite m d).inducedDeg J v := by
          have h1 : ∑ v ∈ J, (disjointCompleteBipartite m d).inducedDeg J v =
              (∑ v ∈ minors, (disjointCompleteBipartite m d).inducedDeg J v) +
                (∑ v ∈ J \ minors, (disjointCompleteBipartite m d).inducedDeg J v) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hminors_sub]
          have h2 : ∑ v ∈ minors, (disjointCompleteBipartite m d).inducedDeg J v =
              #((disjointCompleteBipartite m d).interedges minors (J \ minors)) := by
            rw [card_interedges_eq_sum_inducedDeg]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
            congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨huJ, hadj⟩
              exact ⟨⟨huJ, fun hum ↦ hno_minors v hv u hum hadj⟩, hadj⟩
            · rintro ⟨⟨huJ, _⟩, hadj⟩
              exact ⟨huJ, hadj⟩
          have h3 : ∑ v ∈ J \ minors, (disjointCompleteBipartite m d).inducedDeg J v =
              #((disjointCompleteBipartite m d).interedges (J \ minors) minors) := by
            rw [card_interedges_eq_sum_inducedDeg]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
            congr 1; ext u
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨huJ, hadj⟩
              refine ⟨?_, hadj⟩
              by_contra hum
              exact hno_inner v hv u (Finset.mem_sdiff.mpr ⟨huJ, hum⟩) hadj
            · rintro ⟨hum, hadj⟩
              exact ⟨hminors_sub hum, hadj⟩
          rw [h1, h2, h3,
            card_interedges_comm (G := disjointCompleteBipartite m d) (J \ minors) minors]
          ring
        omega
      refine h2E.trans ?_
      calc
        ∑ v ∈ minors, (disjointCompleteBipartite m d).inducedDeg J v
            ≤ ∑ v ∈ minors, (disjointCompleteBipartite m d).degree v := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              rw [inducedDeg_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun u hu ↦
                ((disjointCompleteBipartite m d).mem_neighborFinset v u).mpr
                  (Finset.mem_filter.mp hu).2
        _ = minors.card * d := by
              rw [Finset.sum_congr rfl fun v _ ↦
                disjointCompleteBipartite_isRegularOfDegree m d v, Finset.sum_const, smul_eq_mul]
        _ ≤ m * r * d := Nat.mul_le_mul_right d hminors_card
    rw [subgraphEdgeDensity_le_iff hJ_ge2]
    have hch_ge : n ^ 2 / 256 ≤ (J.card.choose 2 : ℝ) := by
      have h1 : (J.card : ℝ) ^ 2 / 4 ≤ (J.card.choose 2 : ℝ) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ J.card * (J.card - 1) := by
          rcases Nat.even_or_odd J.card with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (J.card - 1), by rw [ht]; ring⟩
          · have hsub : J.card - 1 = 2 * t := by omega
            exact ⟨J.card * t, by rw [hsub]; ring⟩
        have hcast : ((J.card * (J.card - 1) / 2 : ℕ) : ℝ) =
            ((J.card : ℝ) * ((J.card : ℝ) - 1)) / 2 := by
          rw [Nat.cast_div heven (by norm_num), Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ J.card), Nat.cast_one]
          norm_num
        rw [hcast]
        have hJ2r : (2 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_ge2
        nlinarith
      have h2 : (n / 8) ^ 2 / 4 ≤ (J.card : ℝ) ^ 2 / 4 := by nlinarith
      linarith
    have hE_r : (inducedEdgeCount (disjointCompleteBipartite m d) J : ℝ) ≤
        (d : ℝ) * n / (256 * k) := by
      have h1 : (inducedEdgeCount (disjointCompleteBipartite m d) J : ℝ) ≤
          (m : ℝ) * (r : ℝ) * (d : ℝ) := by exact_mod_cast hE_le
      refine h1.trans ?_
      have h2 : (m : ℝ) * (r : ℝ) * (d : ℝ) ≤ (m : ℝ) * ((d : ℝ) / (128 * k)) * (d : ℝ) := by
        have hfac : 0 ≤ (m : ℝ) * (d : ℝ) := by positivity
        nlinarith
      refine h2.trans ?_
      rw [hn_eq]
      have heq : (m : ℝ) * ((d : ℝ) / (128 * k)) * (d : ℝ) =
          (d : ℝ) * (2 * (m : ℝ) * (d : ℝ)) / (256 * k) := by
        field_simp [hk_pos.ne']; ring
      exact heq.le
    have hrhs_ge : (d : ℝ) * n / (256 * k) ≤ (1 / k) * ((d : ℝ) / n) * (J.card.choose 2 : ℝ) := by
      have h1 : (1 / k) * ((d : ℝ) / n) * (n ^ 2 / 256) ≤
          (1 / k) * ((d : ℝ) / n) * (J.card.choose 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hch_ge (by positivity)
      have heq : (1 / k) * ((d : ℝ) / n) * (n ^ 2 / 256) = (d : ℝ) * n / (256 * k) := by
        field_simp [hk_pos.ne', hn_pos.ne']
      linarith
    exact hE_r.trans hrhs_ge
  let toSub : (Fin m → copyChoice) → {J : Finset (Fin m × Bool × Fin d) //
      subgraphEdgeDensity (disjointCompleteBipartite m d) J ≤ (1 / k) * ((d : ℝ) / n)} :=
    fun f ↦ ⟨mkSubset f, hsparse_mk f⟩
  have htoSub_inj : Function.Injective toSub := fun f₁ f₂ h ↦ hinj (congrArg Subtype.val h)
  have hcard_ge_nat : Fintype.card (Fin m → copyChoice) ≤
      Nat.card {J : Finset (Fin m × Bool × Fin d) //
        subgraphEdgeDensity (disjointCompleteBipartite m d) J ≤ (1 / k) * ((d : ℝ) / n)} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toSub htoSub_inj
  have hcard_copy : (Fintype.card (Fin m → copyChoice) : ℝ) =
      (2 * (largeHalf.card : ℝ) * (d.choose r : ℝ)) ^ m := by
    simp only [copyChoice, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_fin, smallHalf, Finset.card_powersetCard, Finset.card_univ]
    push_cast
    ring
  have hcopy_lb :
      (2 : ℝ) ^ ((d : ℝ) + 1 / 2 + (r : ℝ) * Real.logb 2 (128 * k)) ≤
        2 * (largeHalf.card : ℝ) * (d.choose r : ℝ) := by
    have hlarge := card_large_subsets_ge (by omega : 16 ≤ d)
    have h32 : (2 : ℝ) ^ ((1 / 2 : ℝ)) ≤ (3 / 2 : ℝ) := by
      have hsq : ((2 : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    have hchoose_ge : (128 * k) ^ r ≤ (d.choose r : ℝ) := by
      have h1 : 128 * k ≤ (d : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hr_ge1 : (0 : ℝ) < (r : ℝ))]
        have h2 := (le_div_iff₀ (by positivity)).mp hr_le_real
        linarith
      exact (pow_le_pow_left₀ (by positivity) h1 r).trans
        (div_pow_le_choose (hr_lt_quarter.trans (Nat.div_le_self d 4)) hr_ge1)
    have hpow_eq : (128 * k) ^ r = (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (128 * k)) := by
      have h128 : 128 * k = (2 : ℝ) ^ (Real.logb 2 (128 * k)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      conv_lhs => rw [h128]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow_eq] at hchoose_ge
    have hleft : (2 : ℝ) ^ ((d : ℝ) + 1 / 2) ≤ 2 * (largeHalf.card : ℝ) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      nlinarith
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul hleft hchoose_ge (by positivity) (by positivity)
  have hpow_m :
      (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) + 1 / 2 + (r : ℝ) * Real.logb 2 (128 * k))) ≤
        (2 * (largeHalf.card : ℝ) * (d.choose r : ℝ)) ^ m := by
    have h1 := pow_le_pow_left₀ (by positivity) hcopy_lb m
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hfinal_exp :
      (n / 2) * (1 + 1 / (2 * (d : ℝ)) + (1 / 256) * Real.logb 2 (128 * k) / k) ≤
        (m : ℝ) * ((d : ℝ) + 1 / 2 + (r : ℝ) * Real.logb 2 (128 * k)) := by
    have hlog_pos : 0 ≤ Real.logb 2 (128 * k) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have h1 : (d : ℝ) / (256 * k) * Real.logb 2 (128 * k) ≤
        (r : ℝ) * Real.logb 2 (128 * k) :=
      mul_le_mul_of_nonneg_right hr_ge_half hlog_pos
    have heq : (n / 2) * (1 + 1 / (2 * (d : ℝ)) + (1 / 256) * Real.logb 2 (128 * k) / k) =
        (m : ℝ) * ((d : ℝ) + 1 / 2 + (d : ℝ) / (256 * k) * Real.logb 2 (128 * k)) := by
      rw [hn_eq]
      field_simp [hd_pos.ne', hk_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
  have hcast_final : (Fintype.card (Fin m → copyChoice) : ℝ) ≤
      (Nat.card {J : Finset (Fin m × Bool × Fin d) //
        subgraphEdgeDensity (disjointCompleteBipartite m d) J ≤ (1 / k) * ((d : ℝ) / n)} : ℝ) := by
    exact_mod_cast hcard_ge_nat
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hfinal_exp).trans
    (hpow_m.trans (hcard_copy ▸ hcast_final))

end DisjointBipartiteExample

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness that the hypotheses of `graph_container_lemma` are
jointly satisfiable on a non-trivial graph (`⊤ : SimpleGraph (Fin 20)` with `ρ = 1/2`, `ε = 1/16`)
and on a nonempty sparse subset `J = {0}`. -/
theorem graph_container_lemma_nonvacuous :
    ∃ (G : SimpleGraph (Fin 20)) (ρ ε ℓ : ℝ) (J : Finset (Fin 20)),
      0 < ε ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ε < ρ ^ 2 / 2 ∧
      1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ ∧
      IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε ∧
      J.Nonempty ∧
      (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 := by
  refine ⟨⊤, 1 / 2, 1 / 16, 1024 * 256, {0}, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ⟨0, Finset.mem_singleton_self 0⟩, ?_⟩
  · have hlog : Real.logb 2 (1 / (1 / 16 : ℝ)) = 4 := by
      have h16 : (1 / (1 / 16 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog]
    norm_num
  · rw [isEpsFar_hasRhoIndepSet_iff]
    intro U hUcard
    have hfloor : ⌊(1 / 2 : ℝ) * (Fintype.card (Fin 20) : ℝ)⌋₊ = 10 := by
      simp only [Fintype.card_fin]
      norm_num
    rw [hfloor] at hUcard
    have hE : inducedEdgeCount (⊤ : SimpleGraph (Fin 20)) U = U.card.choose 2 := by
      have h2 := two_mul_inducedEdgeCount (⊤ : SimpleGraph (Fin 20)) U
      have hdeg : ∀ v ∈ U, (⊤ : SimpleGraph (Fin 20)).inducedDeg U v = U.card - 1 := by
        intro v hv
        rw [inducedDeg_eq_card_filter]
        have heq : U.filter (fun u ↦ (⊤ : SimpleGraph (Fin 20)).Adj v u) = U.erase v := by
          ext u
          simp only [Finset.mem_filter, SimpleGraph.top_adj, Finset.mem_erase]
          exact ⟨fun ⟨hu, hne⟩ ↦ ⟨hne.symm, hu⟩, fun ⟨hne, hu⟩ ↦ ⟨hu, hne.symm⟩⟩
        rw [heq, Finset.card_erase_of_mem hv]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul] at h2
      rw [Nat.choose_two_right]
      have heven : 2 ∣ U.card * (U.card - 1) := by
        rcases Nat.even_or_odd U.card with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (U.card - 1), by rw [ht]; ring⟩
        · have hsub : U.card - 1 = 2 * t := by omega
          exact ⟨U.card * t, by rw [hsub]; ring⟩
      omega
    rw [hE, hUcard, Fintype.card_fin, Nat.choose_two_right]
    norm_num
  · have hE0 : inducedEdgeCount (⊤ : SimpleGraph (Fin 20)) {0} = 0 := by
      simpa using inducedEdgeCount_le_choose_two (⊤ : SimpleGraph (Fin 20)) {0}
    rw [hE0]
    norm_num

/-- Unconditional non-degenerate witness that the hypotheses of `counting_sparse_subgraphs_regular`
are jointly satisfiable on a non-trivial `4`-regular graph (`disjointCompleteBipartite 1 4`). -/
theorem counting_sparse_subgraphs_regular_nonvacuous :
    ∀ c : ℝ, 0 < c →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite) (d : ℕ) (k : ℝ),
        1 ≤ d ∧ G.IsRegularOfDegree d ∧
        c * (Real.logb 2 (Fintype.card V : ℝ)) ^ 9 ≤ k ∧
        1 < Fintype.card V := by
  intro c _
  refine ⟨Fin 1 × Bool × Fin 4, inferInstance, disjointCompleteBipartite 1 4, inferInstance, 4,
    c * (Real.logb 2 (Fintype.card (Fin 1 × Bool × Fin 4) : ℝ)) ^ 9,
    by norm_num, disjointCompleteBipartite_isRegularOfDegree 1 4, le_rfl, ?_⟩
  simp

end NonVacuityWitnesses

end Papers.arxiv_2503_21441
