module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_17745.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Compactly Supported Cutoff Functions (Section 4)

Multi-index Leibniz rule, product derivative comparison principle, and the explicit `C^p`-smooth
radial cutoff function `cutoffPsi` of Lemma 4.1 in Sergey G. Bobkov and Friedrich Götze,
*A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745`).

## Main declarations

- `Papers.arxiv_2506_17745.multiIndexIic`, `multiIndexChoose`, `partialDeriv_mul_leibniz`,
  `partialDeriv_finset_prod_bound`: multi-index Leibniz formula and product comparison principle.
- `Papers.arxiv_2506_17745.betaNormConst`, `cutoffV`, `cutoffPsi`: Beta normalization constant
  `A_p`, one-dimensional transition function `v`, and radial cutoff `ψ` on `ℝ^d`.
- `Papers.arxiv_2506_17745.abs_partialDeriv_cutoffPsi_le`, `lemma_4_1_exists_cutoff`:
  dimension-free `C^p` derivative bounds (Lemma 4.1).
- `Papers.arxiv_2506_17745.norm_fderiv_cutoffPsi_one_le`: dimension-free Euclidean gradient norm
  bound `‖∇ψ‖ ≤ 4` for `p = 1`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 4:
  Lemma 4.1 and equations `(4.1)`–`(4.7)`.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped BigOperators Topology
open Filter Set

/-! ### Multi-index order interval, binomial coefficients, and Leibniz rule -/

/-- Finset of all multi-indices `β : Fin d → ℕ` with `β i ≤ α i` for every `i`. -/
def multiIndexIic {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Iic (α i)

@[simp]
theorem mem_multiIndexIic_iff {d : ℕ} {α β : Fin d → ℕ} :
    β ∈ multiIndexIic α ↔ ∀ i : Fin d, β i ≤ α i := by
  simp [multiIndexIic, Fintype.mem_piFinset]

/-- Multi-index binomial coefficient `∏ i, Nat.choose (α i) (β i)`. -/
def multiIndexChoose {d : ℕ} (α β : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, Nat.choose (α i) (β i)

theorem multiIndexChoose_def {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexChoose α β = ∏ i : Fin d, Nat.choose (α i) (β i) := by rw [multiIndexChoose]

private def unitIdx {d : ℕ} (i : Fin d) : Fin d → ℕ := Function.update (0 : Fin d → ℕ) i 1

private theorem multiIndexLen_unitIdx {d : ℕ} (i : Fin d) :
    multiIndexLen (unitIdx i) = 1 := by simp [unitIdx]

private theorem unitIdx_apply {d : ℕ} (i j : Fin d) :
    unitIdx i j = if j = i then 1 else 0 := by simp [unitIdx, Function.update_apply]

private theorem eq_zero_of_multiIndexLen_eq_zero {d : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = 0) : α = 0 := funext fun i ↦ by
  have hi : α i ≤ ∑ j : Fin d, α j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [← multiIndexLen_def] at hi; simp only [Pi.zero_apply]; omega

private theorem exists_pos_of_multiIndexLen_pos {d : ℕ} {α : Fin d → ℕ}
    (h : 1 ≤ multiIndexLen α) : ∃ i : Fin d, 1 ≤ α i := by
  by_contra hnone; push Not at hnone
  have h0 : multiIndexLen α = 0 := by
    rw [multiIndexLen_def]; exact Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hnone j)
  omega

private theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ j ∈ s, ContDiff ℝ n (f j)) :
    ContDiff ℝ n (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ j ∈ insert a s, f j x) = fun x ↦ f a x * ∏ j ∈ s, f j x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem partialDeriv_congr_nhds {d : ℕ} (α : Fin d → ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : u =ᶠ[𝓝 x] v) : partialDeriv α u x = partialDeriv α v x := by
  rw [partialDeriv_def, partialDeriv_def,
    (Filter.EventuallyEq.iteratedFDeriv h (𝕜 := ℝ) (multiIndexLen α)).eq_of_nhds]

private theorem partialDeriv_const {d : ℕ} (α : Fin d → ℕ) (c : ℝ)
    (hα : 1 ≤ multiIndexLen α) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun _ ↦ c) x = 0 := by
  rw [partialDeriv_def, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hα)]; simp

private theorem partialDeriv_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (α : Fin d → ℕ) (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ j ∈ s, ContDiff ℝ (multiIndexLen α) (f j)) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv α (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using partialDeriv_zero_fun α x
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ j ∈ insert a s, f j y) = fun y ↦ f a y + ∑ j ∈ s, f j y from
        funext fun y ↦ Finset.sum_insert ha,
      partialDeriv_add α (hf a (Finset.mem_insert_self a s))
        (ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) x,
      Finset.sum_insert ha, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem multiIndexList_get_count {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    (Finset.univ.filter fun k : Fin (multiIndexLen α) ↦
      (multiIndexList α).get (k.cast (multiIndexList_length α).symm) = j).card = α j := by
  classical
  rw [← multiIndexList_count α j, show (multiIndexList α).count j =
      ((List.finRange (multiIndexList α).length).filter
        fun k ↦ ((multiIndexList α).get k == j)).length from by
    rw [List.count_eq_length_filter]
    conv_lhs => rw [← List.ofFn_get (l := multiIndexList α)]
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]; rfl,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  refine Finset.card_bij (fun k _ ↦ k.cast (multiIndexList_length α).symm)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simpa only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨k.cast (multiIndexList_length α), by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hk
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and], by ext; rfl⟩)

private theorem partialDeriv_add_unitIdx_outer {d : ℕ} (α : Fin d → ℕ) (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ((multiIndexLen α + 1 : ℕ) : WithTop ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (α + unitIdx i) u x =
      fderiv ℝ (partialDeriv α u) x (EuclideanSpace.single i 1) := by
  classical
  set n := multiIndexLen α
  let g : Fin n → Fin d := fun k ↦ (multiIndexList α).get (k.cast (multiIndexList_length α).symm)
  let idx : Fin (n + 1) → Fin d := Fin.cons i g
  have hcount : ∀ j : Fin d,
      (Finset.univ.filter fun k : Fin (n + 1) ↦ idx k = j).card = (α + unitIdx i) j := fun j ↦ by
    rw [Finset.card_filter, Fin.sum_univ_succ]; simp only [idx, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, multiIndexList_get_count α j, Pi.add_apply, unitIdx_apply]
    by_cases hji : j = i
    · subst hji; simp [add_comm]
    · simp [Ne.symm hji, hji]
  rw [← iteratedFDeriv_eq_partialDeriv_of_count (α + unitIdx i)
      (by rw [multiIndexLen_add, multiIndexLen_unitIdx]) hu x idx hcount,
    iteratedFDeriv_succ_apply_left, show idx 0 = i by simp [idx],
    show Fin.tail (fun k : Fin (n + 1) ↦ EuclideanSpace.single (idx k) (1 : ℝ)) = basisTuple α
      from funext fun k ↦ by simp [Fin.tail, idx, basisTuple_def, g]]
  have hcd1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ n u) :=
    (hu.of_le (by exact_mod_cast (by omega : 1 + n ≤ n + 1))).iteratedFDeriv_right le_rfl
  let ev := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ (basisTuple α)
  rw [show partialDeriv α u = ev ∘ iteratedFDeriv ℝ n u from
      funext fun y ↦ by simp [partialDeriv_def, ev, n],
    fderiv_comp x ev.differentiableAt (hcd1.differentiable (by decide) x)]
  simp [ev]

private theorem partialDeriv_add_unitIdx_inner {d : ℕ} (α : Fin d → ℕ) (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ((multiIndexLen α + 1 : ℕ) : WithTop ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (α + unitIdx i) u x =
      partialDeriv α (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x := by
  classical
  set n := multiIndexLen α
  let g : Fin n → Fin d := fun k ↦ (multiIndexList α).get (k.cast (multiIndexList_length α).symm)
  let idx : Fin (n + 1) → Fin d := Fin.snoc g i
  have hcount : ∀ j : Fin d,
      (Finset.univ.filter fun k : Fin (n + 1) ↦ idx k = j).card = (α + unitIdx i) j := fun j ↦ by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [idx, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.card_filter, multiIndexList_get_count α j, Pi.add_apply, unitIdx_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji, hji]
  rw [← iteratedFDeriv_eq_partialDeriv_of_count (α + unitIdx i)
      (by rw [multiIndexLen_add, multiIndexLen_unitIdx]) hu x idx hcount,
    iteratedFDeriv_succ_apply_right,
    show Fin.init (fun k : Fin (n + 1) ↦ EuclideanSpace.single (idx k) (1 : ℝ)) = basisTuple α
      from funext fun k ↦ by simp [Fin.init, idx, basisTuple_def, g],
    show idx (Fin.last n) = i by simp [idx]]
  have hfderiv_cd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fderiv ℝ u) :=
    (hu.of_le (by exact_mod_cast le_rfl)).fderiv_right (m := n) le_rfl
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hcomp := congrArg (fun M ↦ M (basisTuple α))
    (ev.iteratedFDeriv_comp_left (hfderiv_cd.contDiffAt (x := x)) (n := n)
      (by exact_mod_cast (le_rfl : n ≤ n)))
  simpa [partialDeriv_def, ev, Function.comp_def, n] using hcomp.symm

private theorem multiIndexChoose_add_unitIdx {d : ℕ} (α' γ : Fin d → ℕ) (i : Fin d)
    (hγ : γ ∈ multiIndexIic (α' + unitIdx i)) :
    (if 1 ≤ γ i then (multiIndexChoose α' (γ - unitIdx i) : ℝ) else 0) +
    (if γ i ≤ α' i then (multiIndexChoose α' γ : ℝ) else 0) =
      (multiIndexChoose (α' + unitIdx i) γ : ℝ) := by
  classical
  have hγi : γ i ≤ α' i + 1 := by
    simpa [Pi.add_apply, unitIdx_apply] using (mem_multiIndexIic_iff.mp hγ) i
  have hnat :
      (if 1 ≤ γ i then multiIndexChoose α' (γ - unitIdx i) else 0) +
      (if γ i ≤ α' i then multiIndexChoose α' γ else 0) =
        multiIndexChoose (α' + unitIdx i) γ := by
    set P : ℕ := ∏ j ∈ Finset.univ.erase i, Nat.choose ((α' + unitIdx i) j) (γ j)
    have hsplit : ∀ a b : Fin d → ℕ, multiIndexChoose a b =
        Nat.choose (a i) (b i) * ∏ j ∈ Finset.univ.erase i, Nat.choose (a j) (b j) := fun a b ↦ by
      rw [multiIndexChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : multiIndexChoose α' (γ - unitIdx i) = Nat.choose (α' i) (γ i - 1) * P := by
      rw [hsplit, show (γ - unitIdx i) i = γ i - 1 by simp [unitIdx_apply]]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        simp [Pi.add_apply, Pi.sub_apply, unitIdx_apply, Finset.ne_of_mem_erase hj]
    have h2 : multiIndexChoose α' γ = Nat.choose (α' i) (γ i) * P := by
      rw [hsplit]; congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        simp [Pi.add_apply, unitIdx_apply, Finset.ne_of_mem_erase hj]
    rw [h1, h2, hsplit (α' + unitIdx i) γ,
      show (α' + unitIdx i) i = α' i + 1 by simp [unitIdx_apply]]
    cases hgi : γ i with
    | zero => simp [P]
    | succ k =>
      by_cases hklt : k + 1 ≤ α' i
      · simp [hklt, ← add_mul, Nat.choose_succ_succ, P]
      · obtain rfl : k = α' i := by omega
        simp [Nat.choose_self, P]
  have hcast : ((if 1 ≤ γ i then multiIndexChoose α' (γ - unitIdx i) else 0 : ℕ) : ℝ) +
      ((if γ i ≤ α' i then multiIndexChoose α' γ else 0 : ℕ) : ℝ) =
      (multiIndexChoose (α' + unitIdx i) γ : ℝ) := by exact_mod_cast hnat
  simpa [apply_ite (Nat.cast (R := ℝ))] using hcast

/-- Multi-index Leibniz rule for `partialDeriv α (u * v)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem partialDeriv_mul_leibniz {d : ℕ} (α : Fin d → ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (multiIndexLen α : ℕ) u) (hv : ContDiff ℝ (multiIndexLen α : ℕ) v)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun z ↦ u z * v z) x =
      ∑ β ∈ multiIndexIic α,
        (multiIndexChoose α β : ℝ) * partialDeriv β u x * partialDeriv (α - β) v x := by
  classical
  suffices h : ∀ (m : ℕ) (α : Fin d → ℕ), multiIndexLen α = m →
      ∀ {u v : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (m : ℕ) u → ContDiff ℝ (m : ℕ) v →
        ∀ x : EuclideanSpace ℝ (Fin d), partialDeriv α (fun z ↦ u z * v z) x =
          ∑ β ∈ multiIndexIic α,
            (multiIndexChoose α β : ℝ) * partialDeriv β u x * partialDeriv (α - β) v x from
    h (multiIndexLen α) α rfl hu hv x
  intro m
  induction m with
  | zero =>
    intro α hα u v _ _ x
    obtain rfl := eq_zero_of_multiIndexLen_eq_zero hα
    have hIic : multiIndexIic (0 : Fin d → ℕ) = {0} := by
      ext β; simp only [mem_multiIndexIic_iff, Finset.mem_singleton, Pi.zero_apply, Nat.le_zero]
      exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
    rw [hIic, Finset.sum_singleton]
    simp [multiIndexChoose_def, show (0 : Fin d → ℕ) - 0 = 0 from funext fun j ↦ by simp]
  | succ m ih =>
    intro α hα u v hu hv x
    obtain ⟨i, hi⟩ := exists_pos_of_multiIndexLen_pos (by omega : 1 ≤ multiIndexLen α)
    let α' : Fin d → ℕ := Function.update α i (α i - 1)
    have hα_eq : α = α' + unitIdx i := funext fun j ↦ by
      by_cases hji : j = i <;> simp [α', unitIdx_apply, hji]; omega
    have hα'_len : multiIndexLen α' = m := by
      have : multiIndexLen α = multiIndexLen α' + 1 := by
        rw [hα_eq, multiIndexLen_add, multiIndexLen_unitIdx]
      omega
    have huv : ContDiff ℝ ((multiIndexLen α' + 1 : ℕ) : WithTop ℕ∞) (fun z ↦ u z * v z) := by
      rw [hα'_len]; exact hu.mul hv
    rw [hα_eq, partialDeriv_add_unitIdx_outer α' i huv x,
      show partialDeriv α' (fun z ↦ u z * v z) =
        fun z ↦ ∑ β ∈ multiIndexIic α',
          (multiIndexChoose α' β : ℝ) * partialDeriv β u z * partialDeriv (α' - β) v z from
        funext fun z ↦ ih α' hα'_len (hu.of_le (by exact_mod_cast Nat.le_succ m))
          (hv.of_le (by exact_mod_cast Nat.le_succ m)) z]
    have hβ_len : ∀ β ∈ multiIndexIic α', multiIndexLen β ≤ m ∧ multiIndexLen (α' - β) ≤ m :=
      fun β hβ ↦ ⟨by rw [← hα'_len, multiIndexLen_def, multiIndexLen_def]
                     exact Finset.sum_le_sum fun j _ ↦ (mem_multiIndexIic_iff.mp hβ) j,
                  by rw [← hα'_len, multiIndexLen_def, multiIndexLen_def]
                     exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le _ _⟩
    have hsum_deriv : HasFDerivAt
        (fun z ↦ ∑ β ∈ multiIndexIic α',
          (multiIndexChoose α' β : ℝ) * partialDeriv β u z * partialDeriv (α' - β) v z)
        (∑ β ∈ multiIndexIic α',
          (multiIndexChoose α' β : ℝ) •
            (partialDeriv (α' - β) v x • fderiv ℝ (partialDeriv β u) x +
              partialDeriv β u x • fderiv ℝ (partialDeriv (α' - β) v) x)) x := by
      refine HasFDerivAt.fun_sum fun β hβ ↦ ?_
      have hdu := (contDiff_partialDeriv (m := 1) (k := 1) β (hu.of_le (by exact_mod_cast
        (by have := (hβ_len β hβ).1; omega : 1 + multiIndexLen β ≤ m + 1)))
        le_rfl).differentiable (by decide) x
      have hdv := (contDiff_partialDeriv (m := 1) (k := 1) (α' - β) (hv.of_le (by exact_mod_cast
        (by have := (hβ_len β hβ).2; omega : 1 + multiIndexLen (α' - β) ≤ m + 1)))
        le_rfl).differentiable (by decide) x
      convert (hdu.hasFDerivAt.mul hdv.hasFDerivAt).const_mul (multiIndexChoose α' β : ℝ) using 1
      · funext z; simp only [Pi.mul_apply]; ring
      · ext w; simp [smul_eq_mul]; ring
    rw [hsum_deriv.fderiv, FunLike.coe_sum, Finset.sum_apply]
    have hsplit :
        (∑ β ∈ multiIndexIic α', ((multiIndexChoose α' β : ℝ) •
            (partialDeriv (α' - β) v x • fderiv ℝ (partialDeriv β u) x +
              partialDeriv β u x • fderiv ℝ (partialDeriv (α' - β) v) x))
            (EuclideanSpace.single i 1)) =
        (∑ β ∈ multiIndexIic α', (multiIndexChoose α' β : ℝ) *
          partialDeriv (β + unitIdx i) u x * partialDeriv (α' - β) v x) +
        (∑ β ∈ multiIndexIic α', (multiIndexChoose α' β : ℝ) *
          partialDeriv β u x * partialDeriv ((α' - β) + unitIdx i) v x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hu1 := (partialDeriv_add_unitIdx_outer β i (hu.of_le (by exact_mod_cast
        (by have := (hβ_len β hβ).1; omega : multiIndexLen β + 1 ≤ m + 1))) x).symm
      have hv1 := (partialDeriv_add_unitIdx_outer (α' - β) i (hv.of_le (by exact_mod_cast
        (by have := (hβ_len β hβ).2; omega : multiIndexLen (α' - β) + 1 ≤ m + 1))) x).symm
      simp only [smul_apply, add_apply, smul_eq_mul, hu1, hv1]; ring
    rw [hsplit]
    have hsum1 :
        ∑ β ∈ multiIndexIic α', (multiIndexChoose α' β : ℝ) *
          partialDeriv (β + unitIdx i) u x * partialDeriv (α' - β) v x =
        ∑ γ ∈ multiIndexIic (α' + unitIdx i), if 1 ≤ γ i then
          (multiIndexChoose α' (γ - unitIdx i) : ℝ) *
            partialDeriv γ u x * partialDeriv (α' + unitIdx i - γ) v x else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun β _ ↦ β + unitIdx i)
        (fun β hβ ↦ Finset.mem_filter.mpr ⟨mem_multiIndexIic_iff.mpr fun j ↦
          Nat.add_le_add_right ((mem_multiIndexIic_iff.mp hβ) j) _, by simp [unitIdx_apply]⟩)
        (fun _ _ _ _ h ↦ funext fun j ↦ by
          have := congrFun h j; simp only [Pi.add_apply] at this; omega)
        (fun γ hγ ↦ by
          rw [Finset.mem_filter, mem_multiIndexIic_iff] at hγ
          refine ⟨γ - unitIdx i, mem_multiIndexIic_iff.mpr fun j ↦ ?_, funext fun j ↦ ?_⟩
          · have hj := hγ.1 j; simp only [Pi.sub_apply, Pi.add_apply, unitIdx_apply] at hj ⊢
            by_cases hji : j = i <;> simp [hji] at hj ⊢ <;> omega
          · simp only [Pi.add_apply, Pi.sub_apply, unitIdx_apply]
            by_cases hji : j = i <;> simp [hji]; subst hji; omega)
        (fun β _ ↦ by
          rw [show β + unitIdx i - unitIdx i = β from funext fun j ↦ by simp,
            show α' + unitIdx i - (β + unitIdx i) = α' - β from
              funext fun j ↦ by simp only [Pi.add_apply, Pi.sub_apply]; omega])
    have hsum2 :
        ∑ β ∈ multiIndexIic α', (multiIndexChoose α' β : ℝ) *
          partialDeriv β u x * partialDeriv ((α' - β) + unitIdx i) v x =
        ∑ γ ∈ multiIndexIic (α' + unitIdx i), if γ i ≤ α' i then
          (multiIndexChoose α' γ : ℝ) *
            partialDeriv γ u x * partialDeriv (α' + unitIdx i - γ) v x else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun β _ ↦ β)
        (fun β hβ ↦ Finset.mem_filter.mpr ⟨mem_multiIndexIic_iff.mpr fun j ↦
          le_trans ((mem_multiIndexIic_iff.mp hβ) j) (Nat.le_add_right _ _),
          (mem_multiIndexIic_iff.mp hβ) i⟩)
        (fun _ _ _ _ h ↦ h)
        (fun γ hγ ↦ by
          rw [Finset.mem_filter, mem_multiIndexIic_iff] at hγ
          refine ⟨γ, mem_multiIndexIic_iff.mpr fun j ↦ ?_, rfl⟩
          by_cases hji : j = i
          · subst hji; exact hγ.2
          · simpa [Pi.add_apply, unitIdx_apply, hji] using hγ.1 j)
        (fun β hβ ↦ by
          rw [show α' + unitIdx i - β = (α' - β) + unitIdx i from funext fun j ↦ by
            have := (mem_multiIndexIic_iff.mp hβ) j
            simp only [Pi.add_apply, Pi.sub_apply]; omega])
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← multiIndexChoose_add_unitIdx α' γ i hγ]
    split_ifs <;> ring

/-- Generalized product derivative comparison principle (equations `(4.4)`–`(4.7)`):
if each factor `f j` has all partial derivatives up to order `m` at `x` bounded in absolute value
by the nonnegative partial derivatives of `g j` at `x₀`, then the same holds for the `n`-fold
product. -/
theorem partialDeriv_finset_prod_bound {d n m : ℕ}
    (f g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ j : Fin n, ContDiff ℝ (m : ℕ∞) (f j))
    (hg : ∀ j : Fin n, ContDiff ℝ (m : ℕ∞) (g j))
    {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hg_nonneg : ∀ (j : Fin n) (β : Fin d → ℕ), multiIndexLen β ≤ m →
      0 ≤ partialDeriv β (g j) x₀)
    (hfg : ∀ (j : Fin n) (β : Fin d → ℕ), multiIndexLen β ≤ m →
      |partialDeriv β (f j) x| ≤ partialDeriv β (g j) x₀)
    (γ : Fin d → ℕ) (hγ : multiIndexLen γ ≤ m) :
    |partialDeriv γ (fun z ↦ ∏ j : Fin n, f j z) x| ≤
      partialDeriv γ (fun z ↦ ∏ j : Fin n, g j z) x₀ := by
  induction n generalizing γ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hγ0 : multiIndexLen γ = 0
    · obtain rfl := eq_zero_of_multiIndexLen_eq_zero hγ0; simp
    · rw [partialDeriv_const γ 1 (Nat.pos_of_ne_zero hγ0) x,
        partialDeriv_const γ 1 (Nat.pos_of_ne_zero hγ0) x₀]; simp
  | succ n ih =>
    have hle : ((multiIndexLen γ : ℕ) : WithTop ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hγ
    rw [show (fun z ↦ ∏ j : Fin (n + 1), f j z) = fun z ↦ f 0 z * ∏ j : Fin n, f j.succ z from
        funext fun z ↦ Fin.prod_univ_succ (fun j : Fin (n + 1) ↦ f j z),
      show (fun z ↦ ∏ j : Fin (n + 1), g j z) = fun z ↦ g 0 z * ∏ j : Fin n, g j.succ z from
        funext fun z ↦ Fin.prod_univ_succ (fun j : Fin (n + 1) ↦ g j z),
      partialDeriv_mul_leibniz γ ((hf 0).of_le hle)
        ((contDiff_finset_prod Finset.univ (fun j : Fin n ↦ f j.succ) fun j _ ↦ hf j.succ).of_le
          hle) x,
      partialDeriv_mul_leibniz γ ((hg 0).of_le hle)
        ((contDiff_finset_prod Finset.univ (fun j : Fin n ↦ g j.succ) fun j _ ↦ hg j.succ).of_le
          hle) x₀]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
    have hβ_le : multiIndexLen β ≤ m := le_trans (by
      rw [multiIndexLen_def, multiIndexLen_def]
      exact Finset.sum_le_sum fun i _ ↦ (mem_multiIndexIic_iff.mp hβ) i) hγ
    have hsub_le : multiIndexLen (γ - β) ≤ m := le_trans (by
      rw [multiIndexLen_def, multiIndexLen_def]
      exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _) hγ
    have hih := ih (fun j ↦ f j.succ) (fun j ↦ g j.succ) (fun j ↦ hf j.succ) (fun j ↦ hg j.succ)
      (fun j ↦ hg_nonneg j.succ) (fun j ↦ hfg j.succ) (γ - β) hsub_le
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hfg 0 β hβ_le) hih (abs_nonneg _) (hg_nonneg 0 β hβ_le)) (Nat.cast_nonneg _)

/-! ### Partial derivatives of monomials and `‖x‖^2` -/

private theorem partialDeriv_multiIndexPow_step {d : ℕ} (r : Fin d → ℕ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow z r) x
      (EuclideanSpace.single i 1) = (r i : ℝ) * multiIndexPow x (r - unitIdx i) := by
  classical
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∏ j ∈ Finset.univ.erase i, (z j) ^ (r j)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow z r) =
      (fun z ↦ (z i) ^ (r i)) * P := funext fun z ↦ by
    rw [Pi.mul_apply, multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_finset_prod (Finset.univ.erase i)
      (fun j (z : EuclideanSpace ℝ (Fin d)) ↦ (z j) ^ (r j)) fun j _ ↦
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).pow (r j)
  have hP_zero : fderiv ℝ P x (EuclideanSpace.single i 1) = 0 := by
    have hconst : ∀ t : ℝ, P (x + t • EuclideanSpace.single i 1) = P x := fun t ↦
      Finset.prod_congr rfl fun j hj ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply, Finset.ne_of_mem_erase hj]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hd : HasFDerivAt P (fderiv ℝ P x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using (hP_cd.differentiable (by decide) x).hasFDerivAt
    exact (hd.comp_hasDerivAt 0 hline).unique (by
      simpa [Function.comp_def, hconst] using hasDerivAt_const (0 : ℝ) (P x))
  have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ (r i))
      (((r i : ℝ) * (x i) ^ (r i - 1)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      x := by
    convert (hasDerivAt_pow (r i) (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt using 1
    funext z; rfl
  have hmul := hpow.mul (hP_cd.differentiable (by decide) x).hasFDerivAt
  rw [hfun, hmul.fderiv]
  have hproj1 : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1) = 1 := by change (EuclideanSpace.single i (1 : ℝ)) i = 1; simp
  simp only [add_apply, smul_apply, smul_eq_mul, hP_zero, mul_zero, zero_add, hproj1, mul_one]
  rw [show P x * ((r i : ℝ) * (x i) ^ (r i - 1)) = (r i : ℝ) * ((x i) ^ (r i - 1) * P x) by ring,
    multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (r - unitIdx i) i = r i - 1 by simp [unitIdx_apply]]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by
    simp [Pi.sub_apply, unitIdx_apply, Finset.ne_of_mem_erase hj]

private theorem partialDeriv_multiIndexPow {d : ℕ} (γ r : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv γ (fun z ↦ multiIndexPow z r) x =
      (∏ j : Fin d, (Nat.descFactorial (r j) (γ j) : ℝ)) * multiIndexPow x (r - γ) := by
  classical
  suffices h : ∀ (m : ℕ) (γ r : Fin d → ℕ), multiIndexLen γ = m →
      ∀ x : EuclideanSpace ℝ (Fin d), partialDeriv γ (fun z ↦ multiIndexPow z r) x =
        (∏ j : Fin d, (Nat.descFactorial (r j) (γ j) : ℝ)) * multiIndexPow x (r - γ) from
    h (multiIndexLen γ) γ r rfl x
  intro m; induction m with
  | zero =>
    intro γ r hγ x; obtain rfl := eq_zero_of_multiIndexLen_eq_zero hγ
    simp [show r - 0 = r from funext fun j ↦ by simp]
  | succ m ih =>
    intro γ r hγ x
    obtain ⟨i, hi⟩ := exists_pos_of_multiIndexLen_pos (by omega : 1 ≤ multiIndexLen γ)
    let γ' : Fin d → ℕ := Function.update γ i (γ i - 1)
    have hγ_eq : γ = γ' + unitIdx i := funext fun j ↦ by
      by_cases hji : j = i <;> simp [γ', unitIdx_apply, hji]; omega
    have hγ'_len : multiIndexLen γ' = m := by
      have : multiIndexLen γ = multiIndexLen γ' + 1 := by
        rw [hγ_eq, multiIndexLen_add, multiIndexLen_unitIdx]
      omega
    rw [hγ_eq, partialDeriv_add_unitIdx_outer γ' i ((contDiff_multiIndexPow r).of_le (by simp)) x,
      show partialDeriv γ' (fun z ↦ multiIndexPow z r) =
        fun z ↦ (∏ j : Fin d, (Nat.descFactorial (r j) (γ' j) : ℝ)) * multiIndexPow z (r - γ')
        from funext fun z ↦ ih γ' r hγ'_len z]
    have hc :=
      (((contDiff_multiIndexPow (r - γ')).differentiable (by decide) x).hasFDerivAt).const_mul
        (∏ j : Fin d, (Nat.descFactorial (r j) (γ' j) : ℝ))
    rw [hc.fderiv, smul_apply, smul_eq_mul, partialDeriv_multiIndexPow_step (r - γ') i x,
      show (r - γ') - unitIdx i = r - (γ' + unitIdx i) from
        funext fun j ↦ by simp only [Pi.sub_apply, Pi.add_apply]; omega, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (Nat.descFactorial (r j) ((γ' + unitIdx i) j) : ℝ)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, (Nat.descFactorial (r j) (γ' j) : ℝ) =
        ∏ j ∈ Finset.univ.erase i, (Nat.descFactorial (r j) ((γ' + unitIdx i) j) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Pi.add_apply, unitIdx_apply, Finset.ne_of_mem_erase hj]
    have hdesc : (Nat.descFactorial (r i) (γ' i) : ℝ) * ((r - γ') i : ℝ) =
        (Nat.descFactorial (r i) ((γ' + unitIdx i) i) : ℝ) := by
      rw [show (γ' + unitIdx i) i = γ' i + 1 by simp [unitIdx_apply], Pi.sub_apply, mul_comm]
      exact_mod_cast (Nat.descFactorial_succ (r i) (γ' i)).symm
    rw [hrest, ← hdesc]; ring

private noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ (1 : ℝ))

private theorem multiIndexPow_onesVec {d : ℕ} (r : Fin d → ℕ) :
    multiIndexPow (onesVec d) r = 1 := by simp [multiIndexPow_def, onesVec]

private theorem partialDeriv_multiIndexPow_onesVec {d : ℕ} (γ r : Fin d → ℕ) :
    partialDeriv γ (fun z ↦ multiIndexPow z r) (onesVec d) =
      ∏ j : Fin d, (Nat.descFactorial (r j) (γ j) : ℝ) := by
  rw [partialDeriv_multiIndexPow, multiIndexPow_onesVec, mul_one]

private theorem partialDeriv_norm_sq_bound {d : ℕ} (γ : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    |partialDeriv γ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) x| ≤
      partialDeriv γ (fun z ↦ multiIndexPow z (fun _ ↦ 2)) (onesVec d) := by
  classical
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ j : Fin d, multiIndexPow z (Function.update 0 j 2) := funext fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, multiIndexPow_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Finset.prod_eq_one fun k hk ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    simp
  rw [hnorm_eq, partialDeriv_finset_sum Finset.univ γ _
    (fun j _ ↦ (contDiff_multiIndexPow _).of_le (by simp)) x, partialDeriv_multiIndexPow_onesVec]
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [show ∑ j : Fin d, partialDeriv 0 (fun z ↦ multiIndexPow z (Function.update 0 j 2)) x =
        ‖x‖ ^ 2 by simpa using (congrFun hnorm_eq x).symm, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.zero_apply, Nat.descFactorial_zero, Nat.cast_one, Finset.prod_const_one]
    nlinarith [norm_nonneg x]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, γ j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hγ0 (funext h)
    have hzero_term : ∀ j k : Fin d, k ≠ j → γ k ≠ 0 →
        partialDeriv γ (fun z ↦ multiIndexPow z (Function.update 0 j 2)) x = 0 := by
      intro j k hkj hγk; rw [partialDeriv_multiIndexPow]
      have hz : (∏ l : Fin d,
          (Nat.descFactorial (Function.update (0 : Fin d → ℕ) j 2 l) (γ l) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by
          rw [Function.update_of_ne hkj, Pi.zero_apply]
          cases h : γ k with
          | zero => exact absurd h hγk
          | succ m => simp [Nat.descFactorial_succ])
      rw [hz, zero_mul]
    by_cases hother : ∃ j₁ : Fin d, j₁ ≠ j₀ ∧ γ j₁ ≠ 0
    · obtain ⟨j₁, hne, hj₁⟩ := hother
      rw [Finset.sum_eq_zero fun j _ ↦ if h : j = j₀ then hzero_term j j₁ (h ▸ hne) hj₁
          else hzero_term j j₀ (Ne.symm h) hj₀, abs_zero]
      exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · push Not at hother
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ hzero_term j j₀ (Ne.symm hne) hj₀)
        (fun h ↦ absurd (Finset.mem_univ j₀) h), partialDeriv_multiIndexPow]
      have hprod_eq : ∀ f : Fin d → ℕ, f j₀ = 2 →
          ∏ j : Fin d, (Nat.descFactorial (f j) (γ j) : ℝ) = (Nat.descFactorial 2 (γ j₀) : ℝ) := by
        intro f hf
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hf,
          Finset.prod_eq_one fun j hj ↦ by simp [hother j (Finset.ne_of_mem_erase hj)], mul_one]
      rw [hprod_eq (fun _ ↦ 2) rfl, hprod_eq (Function.update 0 j₀ 2) (by simp),
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (abs_multiIndexPow_le_one_of_norm_le_one hx _)
        (Nat.cast_nonneg _)).trans_eq (mul_one _)

/-! ### Beta normalization constant `A_p` and 1D cutoff `cutoffV` -/

/-- Beta normalization constant `A_p = ∫_0^1 (s (1 - s))^p ds` from eq. `(4.2)`. -/
noncomputable def betaNormConst (p : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, (s * (1 - s)) ^ p

theorem betaNormConst_def (p : ℕ) :
    betaNormConst p = ∫ s in (0 : ℝ)..1, (s * (1 - s)) ^ p := by rw [betaNormConst]

theorem betaNormConst_ge (p : ℕ) :
    (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ p ≤ betaNormConst p := by
  rw [betaNormConst_def]
  have hcont : Continuous (fun s : ℝ ↦ (s * (1 - s)) ^ p) := by fun_prop
  have hi := fun a b ↦ hcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 4)) (hi (3 / 4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) (3 / 4))]
  have hnn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ ∫ s in a..b, (s * (1 - s)) ^ p :=
    fun a b ha hab hb ↦ intervalIntegral.integral_nonneg hab fun s hs ↦
      pow_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])) p
  have hnn1 := hnn 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
  have hnn3 := hnn (3 / 4) 1 (by norm_num) (by norm_num) le_rfl
  have hmid : (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ p ≤
      ∫ s in (1 / 4 : ℝ)..(3 / 4), (s * (1 - s)) ^ p := by
    rw [show (1 / 2 : ℝ) * (3 / 16 : ℝ) ^ p = ∫ _s in (1 / 4 : ℝ)..(3 / 4), (3 / 16 : ℝ) ^ p by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hi (1 / 4) (3 / 4)) fun s hs ↦ pow_le_pow_left₀ (by norm_num) (by nlinarith [hs.1, hs.2]) p
  linarith

theorem betaNormConst_pos (p : ℕ) : 0 < betaNormConst p :=
  lt_of_lt_of_le (by positivity) (betaNormConst_ge p)

private theorem betaNormConst_one : betaNormConst 1 = 1 / 6 := by
  rw [betaNormConst_def]
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) ((s * (1 - s)) ^ 1) s := fun s _ ↦ by
    convert ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 3) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun s : ℝ ↦ (s * (1 - s)) ^ 1).intervalIntegrable 0 1)]; norm_num

/-- One-dimensional `C^p`-smooth transition function `v(t)` from eq. `(4.2)`. -/
noncomputable def cutoffV (p : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 1 then (betaNormConst p)⁻¹ * ∫ s in (0 : ℝ)..t, (s * (1 - s)) ^ p
  else 1

theorem cutoffV_def (p : ℕ) (t : ℝ) :
    cutoffV p t =
      if t ≤ 0 then 0
      else if t < 1 then (betaNormConst p)⁻¹ * ∫ s in (0 : ℝ)..t, (s * (1 - s)) ^ p
      else 1 := by rw [cutoffV]

theorem cutoffV_eq_zero {p : ℕ} {t : ℝ} (ht : t ≤ 0) :
    cutoffV p t = 0 := by rw [cutoffV_def]; simp [ht]

theorem cutoffV_eq_one {p : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    cutoffV p t = 1 := by rw [cutoffV_def]; simp [show ¬(t ≤ 0) by linarith, not_lt.mpr ht]

private theorem cutoffV_eq_integral_on_Icc {p : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cutoffV p t = (betaNormConst p)⁻¹ * ∫ s in (0 : ℝ)..t, (s * (1 - s)) ^ p := by
  rw [cutoffV_def]
  by_cases h0 : t ≤ 0
  · obtain rfl := le_antisymm h0 ht0; simp
  · by_cases h1 : t < 1
    · simp [h0, h1]
    · obtain rfl := le_antisymm ht1 (not_lt.mp h1)
      simp only [h0, h1, ↓reduceIte, ← betaNormConst_def, inv_mul_cancel₀ (betaNormConst_pos p).ne']

theorem cutoffV_mem_Icc (p : ℕ) (t : ℝ) : cutoffV p t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : t ≤ 0
  · rw [cutoffV_eq_zero h0]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h0
    by_cases h1 : 1 ≤ t
    · rw [cutoffV_eq_one h1]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at h1
      rw [cutoffV_eq_integral_on_Icc h0.le h1.le]
      have hpos := betaNormConst_pos p
      have hcont : Continuous (fun s : ℝ ↦ (s * (1 - s)) ^ p) := by fun_prop
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..t, (s * (1 - s)) ^ p :=
        intervalIntegral.integral_nonneg h0.le fun s hs ↦
          pow_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) p
      have hnn2 : 0 ≤ ∫ s in t..1, (s * (1 - s)) ^ p :=
        intervalIntegral.integral_nonneg h1.le fun s hs ↦
          pow_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])) p
      have hsum : (∫ s in (0 : ℝ)..t, (s * (1 - s)) ^ p) + (∫ s in t..1, (s * (1 - s)) ^ p) =
          betaNormConst p := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1), ← betaNormConst_def]
      exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) hnn1,
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)).trans_eq
          (inv_mul_cancel₀ hpos.ne')⟩

private noncomputable def piecewiseZero (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then F t else 0

private theorem continuous_piecewiseZero {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : F 0 = 0) (h1 : F 1 = 0) : Continuous (piecewiseZero F) := by
  have h1c : ContinuousOn (piecewiseZero F) (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [piecewiseZero, h0]
      · simp [piecewiseZero, not_le.mpr (lt_of_le_of_ne ht ht0)]
  have h2c : ContinuousOn (piecewiseZero F) (Set.Icc 0 1) :=
    hF.continuousOn.congr fun t ht ↦ by simp [piecewiseZero, ht.1, ht.2]
  have h3c : ContinuousOn (piecewiseZero F) (Set.Ici 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      by_cases ht1 : t = 1
      · subst ht1; simp [piecewiseZero, h1]
      · simp [piecewiseZero, not_le.mpr (lt_of_le_of_ne ht (Ne.symm ht1))]
  have h123 := (h1c.union_of_isClosed h2c isClosed_Iic isClosed_Icc).union_of_isClosed
    h3c (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [show (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ from by
    ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases ht0 : t ≤ 0
    · exact Or.inl (Or.inl ht0)
    · exact (le_or_gt t 1).elim (fun h ↦ Or.inl (Or.inr ⟨le_of_not_ge ht0, h⟩))
        (fun h ↦ Or.inr h.le)] at h123
  exact continuousOn_univ.mp h123

private theorem hasDerivAt_piecewiseIcc {f G G' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hf0 : ∀ t ≤ 0, f t = c₀) (hf1 : ∀ t, 1 ≤ t → f t = c₁)
    (hfIcc : ∀ t, 0 ≤ t → t ≤ 1 → f t = G t)
    (hG : ∀ t, HasDerivAt G (G' t) t) (hG'0 : G' 0 = 0) (hG'1 : G' 1 = 0) (t : ℝ) :
    HasDerivAt f (piecewiseZero G' t) t := by
  by_cases hlt0 : t < 0
  · rw [show piecewiseZero G' t = 0 by simp [piecewiseZero, not_le.mpr hlt0]]
    exact (hasDerivAt_const t c₀).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt0] with s hs; exact hf0 s hs.le)
  · by_cases hgt1 : 1 < t
    · rw [show piecewiseZero G' t = 0 by simp [piecewiseZero, not_le.mpr hgt1]]
      exact (hasDerivAt_const t c₁).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hgt1] with s hs; exact hf1 s hs.le)
    · by_cases ht0 : t = 0
      · subst ht0; rw [show piecewiseZero G' 0 = 0 by simp [piecewiseZero, hG'0]]
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
        refine ((hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) c₀).congr hf0 (hf0 0 le_rfl)).union ?_
        refine (by simpa [hG'0] using (hG 0).hasDerivWithinAt (s := Set.Ici 0) :
          HasDerivWithinAt G 0 (Set.Ici 0) 0).congr_of_eventuallyEq ?_ (hfIcc 0 le_rfl zero_le_one)
        filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with s hs
        exact hfIcc s hs.1 hs.2.le
      · by_cases ht1 : t = 1
        · subst ht1; rw [show piecewiseZero G' 1 = 0 by simp [piecewiseZero, hG'1]]
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
          refine HasDerivWithinAt.union ?_
            ((hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) c₁).congr hf1 (hf1 1 le_rfl))
          refine (by simpa [hG'1] using (hG 1).hasDerivWithinAt (s := Set.Iic 1) :
            HasDerivWithinAt G 0 (Set.Iic 1) 1).congr_of_eventuallyEq ?_
            (hfIcc 1 zero_le_one le_rfl)
          filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with s hs
          exact hfIcc s hs.1.le hs.2
        · have h0lt : 0 < t := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm ht0)
          have hlt1 : t < 1 := lt_of_le_of_ne (not_lt.mp hgt1) ht1
          rw [show piecewiseZero G' t = G' t by simp [piecewiseZero, h0lt.le, hlt1.le]]
          exact (hG t).congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhds h0lt hlt1] with s hs; exact hfIcc s hs.1.le hs.2.le)

private theorem contDiff_piecewiseZero :
    ∀ (k : ℕ) {F : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F →
      (∀ j ≤ k, iteratedDeriv j F 0 = 0 ∧ iteratedDeriv j F 1 = 0) →
      ContDiff ℝ (k : ℕ∞) (piecewiseZero F)
  | 0, F, hF, hzero => by
    simpa using (contDiff_zero (𝕜 := ℝ)).mpr (continuous_piecewiseZero hF.continuous
      (by simpa using (hzero 0 le_rfl).1) (by simpa using (hzero 0 le_rfl).2))
  | k + 1, F, hF, hzero => by
    have hhas : ∀ t : ℝ, HasDerivAt (piecewiseZero F) (piecewiseZero (deriv F) t) t :=
      hasDerivAt_piecewiseIcc (c₀ := 0) (c₁ := 0)
        (fun s hs ↦ by by_cases h : s = 0
                       · subst h; simp [piecewiseZero, (by simpa using (hzero 0 (Nat.zero_le _)).1)]
                       · simp [piecewiseZero, not_le.mpr (lt_of_le_of_ne hs h)])
        (fun s hs ↦ by by_cases h : s = 1
                       · subst h; simp [piecewiseZero, (by simpa using (hzero 0 (Nat.zero_le _)).2)]
                       · simp [piecewiseZero, not_le.mpr (lt_of_le_of_ne hs (Ne.symm h))])
        (fun s hs0 hs1 ↦ by simp [piecewiseZero, hs0, hs1])
        (fun s ↦ (hF.differentiable (by decide) s).hasDerivAt)
        (by simpa [iteratedDeriv_one] using (hzero 1 (by omega)).1)
        (by simpa [iteratedDeriv_one] using (hzero 1 (by omega)).2)
    rw [show (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((k : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hhas t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (piecewiseZero F) = piecewiseZero (deriv F) from funext fun t ↦ (hhas t).deriv]
    exact contDiff_piecewiseZero k (by simpa using hF.iterate_deriv 1) fun j hj ↦ by
      rw [← iteratedDeriv_succ']; exact hzero (j + 1) (Nat.add_le_add_right hj 1)

private theorem iteratedDeriv_betaKernel_zero_one {p : ℕ} {j : ℕ} (hj : j < p) :
    iteratedDeriv j (fun t : ℝ ↦ (betaNormConst p)⁻¹ * (t * (1 - t)) ^ p) 0 = 0 ∧
    iteratedDeriv j (fun t : ℝ ↦ (betaNormConst p)⁻¹ * (t * (1 - t)) ^ p) 1 = 0 := by
  let F : ℝ → ℝ := fun t ↦ (betaNormConst p)⁻¹ * (t * (1 - t)) ^ p
  have h0 : iteratedDeriv j F 0 = 0 := by
    rw [show F = (fun t : ℝ ↦ t ^ p) * (fun t : ℝ ↦ (betaNormConst p)⁻¹ * (1 - t) ^ p) from
        funext fun t ↦ by simp only [F, Pi.mul_apply, mul_pow]; ring,
      iteratedDeriv_mul (by fun_prop : ContDiff ℝ j fun t : ℝ ↦ t ^ p).contDiffAt
        (by fun_prop : ContDiff ℝ j fun t : ℝ ↦ (betaNormConst p)⁻¹ * (1 - t) ^ p).contDiffAt]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [iteratedDeriv_pow, zero_pow (by omega : p - k ≠ 0)]
  have h1 : iteratedDeriv j F 1 = 0 := by
    have hneg := iteratedDeriv_comp_neg j (fun u ↦ F (u + 1)) 0
    rw [show (fun t : ℝ ↦ F (-t + 1)) = F from funext fun t ↦ by simp only [F]; ring_nf, h0,
      neg_zero, show iteratedDeriv j (fun y ↦ F (y + 1)) 0 = iteratedDeriv j F 1 by
        simpa using congrFun (iteratedDeriv_comp_add_const j F 1) 0, smul_eq_mul] at hneg
    exact (mul_eq_zero.mp hneg.symm).resolve_left (pow_ne_zero j (by norm_num))
  exact ⟨h0, h1⟩

private theorem hasDerivAt_cutoffV {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    HasDerivAt (cutoffV p)
      (piecewiseZero (fun s : ℝ ↦ (betaNormConst p)⁻¹ * (s * (1 - s)) ^ p) t) t := by
  have hcont : Continuous (fun r : ℝ ↦ (r * (1 - r)) ^ p) := by fun_prop
  refine hasDerivAt_piecewiseIcc (c₀ := 0) (c₁ := 1)
    (fun _ ↦ cutoffV_eq_zero) (fun _ ↦ cutoffV_eq_one)
    (fun _ ↦ cutoffV_eq_integral_on_Icc) (fun u ↦ ?_)
    (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hp)])
    (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hp)]) t
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u)) hcont.continuousAt
  simpa using hd.const_mul (betaNormConst p)⁻¹

theorem contDiff_cutoffV (p : ℕ) (hp : 1 ≤ p) : ContDiff ℝ (p : ℕ∞) (cutoffV p) := by
  let F : ℝ → ℝ := fun s ↦ (betaNormConst p)⁻¹ * (s * (1 - s)) ^ p
  have hhas : ∀ t : ℝ, HasDerivAt (cutoffV p) (piecewiseZero F t) t := hasDerivAt_cutoffV hp
  rw [show (((p : ℕ) : ℕ∞) : WithTop ℕ∞) = (((p - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 by
      exact_mod_cast (Nat.sub_add_cancel hp).symm, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hhas t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [show deriv (cutoffV p) = piecewiseZero F from funext fun t ↦ (hhas t).deriv]
  exact contDiff_piecewiseZero (p - 1) (by fun_prop) fun j hj ↦
    iteratedDeriv_betaKernel_zero_one (by omega)

/-! ### Radial `C^p` cutoff function `cutoffPsi` and Lemma 4.1 -/

/-- Radial `C^p`-smooth cutoff function `ψ(x) = 1 - v((4 ‖x‖^2 - 1) / 3)` from eq. `(4.3)`. -/
noncomputable def cutoffPsi (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - cutoffV p ((4 * ‖x‖ ^ 2 - 1) / 3)

theorem cutoffPsi_def (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoffPsi d p x = 1 - cutoffV p ((4 * ‖x‖ ^ 2 - 1) / 3) := by rw [cutoffPsi]

private noncomputable def radialArg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * ‖x‖ ^ 2 - 1) / 3

private theorem contDiff_radialArg (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialArg (d := d)) :=
  ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 3

theorem contDiff_cutoffPsi (d p : ℕ) (hp : 1 ≤ p) : ContDiff ℝ (p : ℕ∞) (cutoffPsi d p) := by
  rw [show cutoffPsi d p = fun x ↦ 1 - cutoffV p (radialArg x) from
    funext fun x ↦ by simp [cutoffPsi_def, radialArg]]
  exact contDiff_const.sub ((contDiff_cutoffV p hp).comp ((contDiff_radialArg d).of_le (by simp)))

theorem cutoffPsi_mem_Icc (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cutoffPsi d p x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cutoffPsi_def]; have hv := cutoffV_mem_Icc p ((4 * ‖x‖ ^ 2 - 1) / 3)
  exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

theorem cutoffPsi_eq_one (d p : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) :
    cutoffPsi d p x = 1 := by
  rw [cutoffPsi_def, cutoffV_eq_zero (by nlinarith [norm_nonneg x])]; ring

theorem cutoffPsi_eq_zero (d p : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    cutoffPsi d p x = 0 := by
  rw [cutoffPsi_def, cutoffV_eq_one (by nlinarith [norm_nonneg x])]; ring

private theorem hasFDerivAt_radialArg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialArg (d := d)) ((8 / 3 : ℝ) • innerSL ℝ x) x := by
  have hns : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).norm_sq
    simp only [id_eq, ContinuousLinearMap.comp_id] at h
    rwa [show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x by
      simpa using (Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x)).symm] at h
  convert (((hns.const_mul 4).sub_const 1).mul_const (3 : ℝ)⁻¹) using 1
  · funext z; simp [radialArg, div_eq_mul_inv]
  · ext v; simp [smul_apply, smul_eq_mul]; ring

private theorem abs_partialDeriv_radialArg_le {d : ℕ} (γ : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    |partialDeriv γ (radialArg (d := d)) x| ≤
      (4 / 3 : ℝ) * partialDeriv γ (fun z ↦ multiIndexPow z (fun _ ↦ 2)) (onesVec d) := by
  by_cases hγ0 : multiIndexLen γ = 0
  · obtain rfl := eq_zero_of_multiIndexLen_eq_zero hγ0
    rw [partialDeriv_zero_index, partialDeriv_zero_index, multiIndexPow_onesVec, mul_one, radialArg,
      abs_of_nonneg (by nlinarith [norm_nonneg x])]; nlinarith [norm_nonneg x]
  · have hcd_ns : ContDiff ℝ (multiIndexLen γ) (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) :=
      contDiff_norm_sq ℝ
    rw [show radialArg (d := d) = fun z ↦ (4 / 3 : ℝ) * ‖z‖ ^ 2 - (1 / 3 : ℝ) from
        funext fun z ↦ by simp only [radialArg]; ring,
      partialDeriv_sub γ (contDiff_const.mul hcd_ns) contDiff_const x,
      partialDeriv_const γ (1 / 3) (Nat.pos_of_ne_zero hγ0) x, sub_zero,
      partialDeriv_const_mul γ (4 / 3) hcd_ns x, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (partialDeriv_norm_sq_bound γ hx2) (by norm_num)

private theorem abs_partialDeriv_one_sub_radialArg_le {d : ℕ} (γ : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    |partialDeriv γ (fun z ↦ 1 - radialArg z) x| ≤
      (4 / 3 : ℝ) * partialDeriv γ (fun z ↦ multiIndexPow z (fun _ ↦ 2)) (onesVec d) := by
  by_cases hγ0 : multiIndexLen γ = 0
  · obtain rfl := eq_zero_of_multiIndexLen_eq_zero hγ0
    rw [partialDeriv_zero_index, partialDeriv_zero_index, multiIndexPow_onesVec, mul_one, radialArg,
      abs_of_nonneg (by nlinarith [norm_nonneg x])]; nlinarith [norm_nonneg x]
  · rw [partialDeriv_sub γ contDiff_const ((contDiff_radialArg d).of_le (by simp)) x,
      partialDeriv_const γ 1 (Nat.pos_of_ne_zero hγ0) x, zero_sub, abs_neg]
    exact abs_partialDeriv_radialArg_le γ hx1 hx2

private theorem abs_partialDeriv_betaPoly_le {d p : ℕ} (γ : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    |partialDeriv γ (fun z : EuclideanSpace ℝ (Fin d) ↦
        (radialArg z * (1 - radialArg z)) ^ p) x| ≤
      (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ) := by
  set m := multiIndexLen γ
  let f : Fin (p + p) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j z ↦ if j.val < p then radialArg z else 1 - radialArg z
  let g : Fin (p + p) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ z ↦ (4 / 3 : ℝ) * multiIndexPow z (fun _ ↦ 2)
  have hf_prod : (fun z : EuclideanSpace ℝ (Fin d) ↦ (radialArg z * (1 - radialArg z)) ^ p) =
      fun z ↦ ∏ j : Fin (p + p), f j z := funext fun z ↦ by
    rw [mul_pow, Fin.prod_univ_add,
      Finset.prod_congr rfl fun j _ ↦ show f (Fin.castAdd p j) z = radialArg z by simp [f],
      Finset.prod_congr rfl fun j _ ↦ show f (Fin.natAdd p j) z = 1 - radialArg z by simp [f]]
    simp
  have hg_prod : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin (p + p), g j z) =
      fun z ↦ (4 / 3 : ℝ) ^ (2 * p) * multiIndexPow z (fun _ ↦ 4 * p) := funext fun z ↦ by
    simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show p + p = 2 * p by omega]; congr 1
    rw [multiIndexPow_def, multiIndexPow_def, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]; congr 1; omega
  have hg_eq : ∀ (j : Fin (p + p)) (β : Fin d → ℕ),
      partialDeriv β (g j) (onesVec d) =
        (4 / 3 : ℝ) * partialDeriv β (fun z ↦ multiIndexPow z (fun _ ↦ 2)) (onesVec d) :=
    fun _ β ↦ partialDeriv_const_mul β (4 / 3)
      ((contDiff_multiIndexPow _).of_le (by simp)) (onesVec d)
  rw [hf_prod]
  refine (partialDeriv_finset_prod_bound f g
    (fun j ↦ by
      by_cases hj : j.val < p
      · rw [show f j = radialArg from funext fun z ↦ by simp [f, hj]]
        exact (contDiff_radialArg d).of_le (by simp)
      · rw [show f j = fun z ↦ 1 - radialArg z from funext fun z ↦ by simp [f, hj]]
        exact (contDiff_const.sub (contDiff_radialArg d)).of_le (by simp))
    (fun _ ↦ (contDiff_const.mul (contDiff_multiIndexPow _)).of_le (by simp))
    (fun j β _ ↦ by
      rw [hg_eq j β, partialDeriv_multiIndexPow_onesVec]
      exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (fun j β _ ↦ by
      rw [hg_eq j β]
      by_cases hj : j.val < p
      · rw [show f j = radialArg from funext fun z ↦ by simp [f, hj]]
        exact abs_partialDeriv_radialArg_le β hx1 hx2
      · rw [show f j = fun z ↦ 1 - radialArg z from funext fun z ↦ by simp [f, hj]]
        exact abs_partialDeriv_one_sub_radialArg_le β hx1 hx2) γ le_rfl).trans ?_
  rw [hg_prod, partialDeriv_const_mul γ _ ((contDiff_multiIndexPow _).of_le (by simp)) (onesVec d),
    partialDeriv_multiIndexPow_onesVec]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show m = ∑ i : Fin d, γ i from multiIndexLen_def γ, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i _; exact_mod_cast Nat.descFactorial_le_pow (4 * p) (γ i)

private theorem partialDeriv_cutoffPsi_eq_zero_outside {d p : ℕ} (hp : 1 ≤ p)
    {γ : Fin d → ℕ} (hγ_pos : 1 ≤ multiIndexLen γ) (hγ_le : multiIndexLen γ ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2 ∨ 1 ≤ ‖x‖) :
    partialDeriv γ (cutoffPsi d p) x = 0 := by
  have hcont : Continuous (partialDeriv γ (cutoffPsi d p)) :=
    (contDiff_partialDeriv (m := 0) (k := 0) γ
      ((contDiff_cutoffPsi d p hp).of_le (by exact_mod_cast (by omega : 0 + multiIndexLen γ ≤ p)))
      le_rfl).continuous
  have hlim : ∀ (c : ℕ → ℝ), Tendsto c atTop (𝓝 1) →
      (∀ n, partialDeriv γ (cutoffPsi d p) (c n • x) = 0) →
      partialDeriv γ (cutoffPsi d p) x = 0 := fun c hc hsz ↦
    tendsto_nhds_unique
      ((hcont.tendsto x).comp (by simpa using hc.smul (tendsto_const_nhds (x := x))))
      (by simp [Function.comp_def, hsz])
  have hinv_t : ∀ k : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + k)⁻¹) atTop (𝓝 0) := fun k ↦
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlt_zero : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ < 1 / 2 →
      partialDeriv γ (cutoffPsi d p) z = 0 := fun z hz ↦ by
    rw [partialDeriv_congr_nhds γ (v := fun _ ↦ (1 : ℝ)) (by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact cutoffPsi_eq_one d p hw.le), partialDeriv_const γ 1 hγ_pos z]
  have hgt_zero : ∀ z : EuclideanSpace ℝ (Fin d), 1 < ‖z‖ →
      partialDeriv γ (cutoffPsi d p) z = 0 := fun z hz ↦ by
    rw [partialDeriv_congr_nhds γ (v := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact cutoffPsi_eq_zero d p hw.le), partialDeriv_zero_fun]
  rcases hx with hx_le | hx_ge
  · by_cases hlt : ‖x‖ < 1 / 2
    · exact hlt_zero x hlt
    · refine hlim (fun n ↦ 1 - ((n : ℝ) + 2)⁻¹)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_t 2)) fun n ↦ hlt_zero _ ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hle2 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [norm_smul, Real.norm_of_nonneg (by linarith), le_antisymm hx_le (not_lt.mp hlt)]; linarith
  · by_cases hgt : 1 < ‖x‖
    · exact hgt_zero x hgt
    · refine hlim (fun n ↦ 1 + ((n : ℝ) + 1)⁻¹)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv_t 1)) fun n ↦ hgt_zero _ ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith

private theorem partialDeriv_coord {d : ℕ} (i : Fin d) (β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv β (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x =
      if β = 0 then x i else if β = unitIdx i then 1 else 0 := by
  classical
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) =
      fun z ↦ multiIndexPow z (unitIdx i) := funext fun z ↦ by
    rw [multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finset.prod_eq_one fun j hj ↦ by simp [unitIdx_apply, Finset.ne_of_mem_erase hj]]
    simp [unitIdx_apply]
  rw [hfun, partialDeriv_multiIndexPow]
  by_cases hβ0 : β = 0
  · subst hβ0; simp [show unitIdx i - 0 = unitIdx i from funext fun j ↦ by simp, ← congrFun hfun x]
  · simp only [hβ0, ↓reduceIte]
    by_cases hβ1 : β = unitIdx i
    · subst hβ1
      simp only [↓reduceIte, show unitIdx i - unitIdx i = 0 from funext fun j ↦ by simp,
        multiIndexPow_zero_index, mul_one]
      exact Finset.prod_eq_one fun j _ ↦ by by_cases h : j = i <;> simp [unitIdx_apply, h]
    · simp only [hβ1, ↓reduceIte]
      have hex : ∃ j : Fin d, unitIdx i j < β j := by
        by_contra hall; push Not at hall
        have hi1 : β i ≤ 1 := by simpa [unitIdx_apply] using hall i
        have hne_zero : ∀ j, j ≠ i → β j = 0 := fun j hji ↦ by
          simpa [unitIdx_apply, hji] using hall j
        by_cases h0 : β i = 0
        · exact hβ0 (funext fun j ↦ by by_cases hji : j = i <;> simp [hji, h0, hne_zero])
        · exact hβ1 (funext fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp [unitIdx_apply]; omega
            · simp [unitIdx_apply, hji, hne_zero j hji])
      obtain ⟨j, hj⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]), zero_mul]

/-- Explicit dimension-free derivative bound for `cutoffPsi d p`: for every `1 ≤ p` and every
multi-index `γ` of length `≤ p`, `|D^γ ψ(x)| ≤ 128^p · p^{|γ|}`. -/
theorem abs_partialDeriv_cutoffPsi_le {d p : ℕ} (hp : 1 ≤ p)
    (γ : Fin d → ℕ) (hγ : multiIndexLen γ ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv γ (cutoffPsi d p) x| ≤ (128 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by
  classical
  by_cases hγ0 : multiIndexLen γ = 0
  · obtain rfl := eq_zero_of_multiIndexLen_eq_zero hγ0
    rw [partialDeriv_zero_index, multiIndexLen_zero, pow_zero, mul_one]
    have hmem := cutoffPsi_mem_Icc d p x
    rw [abs_of_nonneg hmem.1]; exact hmem.2.trans (one_le_pow₀ (by norm_num))
  · have hγ_pos : 1 ≤ multiIndexLen γ := Nat.pos_of_ne_zero hγ0
    by_cases hx_out : ‖x‖ ≤ 1 / 2 ∨ 1 ≤ ‖x‖
    · rw [partialDeriv_cutoffPsi_eq_zero_outside hp hγ_pos hγ hx_out, abs_zero]; positivity
    · push Not at hx_out; obtain ⟨hx_lo, hx_hi⟩ := hx_out
      obtain ⟨i, hi⟩ := exists_pos_of_multiIndexLen_pos hγ_pos
      let γ' : Fin d → ℕ := Function.update γ i (γ i - 1)
      have hγ_eq : γ = γ' + unitIdx i := funext fun j ↦ by
        by_cases hji : j = i <;> simp [γ', unitIdx_apply, hji]; omega
      have hγ_len : multiIndexLen γ = multiIndexLen γ' + 1 := by
        rw [hγ_eq, multiIndexLen_add, multiIndexLen_unitIdx]
      let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (radialArg z * (1 - radialArg z)) ^ p
      have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
        ((contDiff_radialArg d).mul (contDiff_const.sub (contDiff_radialArg d))).pow p
      have hfd_ann : (fun z ↦ fderiv ℝ (cutoffPsi d p) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
          fun z ↦ -(8 / (3 * betaNormConst p)) * (z i * f z) := by
        filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hx_lo, hx_hi⟩] with z hz
        have hz1 : 1 / 2 < ‖z‖ := hz.1; have hz2 : ‖z‖ < 1 := hz.2
        have hy0 : 0 ≤ radialArg z := by unfold radialArg; nlinarith
        have hy1 : radialArg z ≤ 1 := by unfold radialArg; nlinarith
        have hcomp : HasFDerivAt (cutoffPsi d p)
            (-(piecewiseZero (fun s ↦ (betaNormConst p)⁻¹ * (s * (1 - s)) ^ p) (radialArg z) •
              ((8 / 3 : ℝ) • innerSL ℝ z))) z := by
          convert (hasFDerivAt_const (1 : ℝ) z).sub
            ((hasDerivAt_cutoffV hp (radialArg z)).comp_hasFDerivAt z (hasFDerivAt_radialArg z))
            using 1
          · funext w; simp [cutoffPsi_def, radialArg]
          · simp
        rw [hcomp.fderiv]
        simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
          piecewiseZero, hy0, hy1, and_self, ↓reduceIte, f]
        rw [EuclideanSpace.inner_single_right]; simp; ring
      have hproj_cd : ContDiff ℝ (multiIndexLen γ') (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
      have hcd_psi : ContDiff ℝ ((multiIndexLen γ' + 1 : ℕ) : WithTop ℕ∞) (cutoffPsi d p) :=
        (contDiff_cutoffPsi d p hp).of_le (by exact_mod_cast (by omega : multiIndexLen γ' + 1 ≤ p))
      rw [hγ_eq, partialDeriv_add_unitIdx_inner γ' i hcd_psi x, partialDeriv_congr_nhds γ' hfd_ann,
        partialDeriv_const_mul γ' (-(8 / (3 * betaNormConst p)))
          (hproj_cd.mul (hf_cd.of_le (by simp))) x,
        abs_mul, abs_neg, abs_of_nonneg (by have := betaNormConst_pos p; positivity), ← hγ_eq]
      have hprod_bound :
          |partialDeriv γ' (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * f z) x| ≤
            2 * (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ') := by
        rw [partialDeriv_mul_leibniz γ' hproj_cd (hf_cd.of_le (by simp)) x]
        have hne01 : (unitIdx i : Fin d → ℕ) ≠ 0 := fun h ↦ by
          have := congrFun h i; simp [unitIdx_apply] at this
        have h0_mem : (0 : Fin d → ℕ) ∈ multiIndexIic γ' :=
          mem_multiIndexIic_iff.mpr fun _ ↦ Nat.zero_le _
        rw [← Finset.add_sum_erase _ _ h0_mem,
          show (multiIndexChoose γ' 0 : ℝ) *
              partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x *
              partialDeriv (γ' - 0) f x = x i * partialDeriv γ' f x from by
            simp [multiIndexChoose_def, show γ' - 0 = γ' from funext fun j ↦ by simp],
          show ∑ β ∈ (multiIndexIic γ').erase 0, (multiIndexChoose γ' β : ℝ) *
              partialDeriv β (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x *
              partialDeriv (γ' - β) f x =
            if unitIdx i ∈ multiIndexIic γ' then
              (γ' i : ℝ) * partialDeriv (γ' - unitIdx i) f x else 0 from by
            by_cases h1_mem : unitIdx i ∈ multiIndexIic γ'
            · simp only [h1_mem, ↓reduceIte]
              rw [Finset.sum_eq_single (unitIdx i)]
              · simp only [partialDeriv_coord, hne01, ↓reduceIte, mul_one]; congr 1
                exact_mod_cast (by
                  rw [multiIndexChoose_def,
                    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                    Finset.prod_eq_one fun j hj ↦ by
                      simp [unitIdx_apply, Finset.ne_of_mem_erase hj]]
                  simp [unitIdx_apply] : multiIndexChoose γ' (unitIdx i) = γ' i)
              · intro β hβ hne1
                simp only [partialDeriv_coord, (Finset.mem_erase.mp hβ).1, hne1, ↓reduceIte]; ring
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne01, h1_mem⟩) h
            · simp only [h1_mem, ↓reduceIte]
              refine Finset.sum_eq_zero fun β hβ ↦ ?_
              have hne1 : β ≠ unitIdx i := fun h ↦ h1_mem (h ▸ (Finset.mem_erase.mp hβ).2)
              simp only [partialDeriv_coord, (Finset.mem_erase.mp hβ).1, hne1, ↓reduceIte]; ring]
        have hterm1 : |x i * partialDeriv γ' f x| ≤
            (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ') := by
          rw [abs_mul]
          exact (mul_le_mul ((PiLp.norm_apply_le x i).trans hx_hi.le)
            (abs_partialDeriv_betaPoly_le (p := p) γ' hx_lo.le hx_hi.le)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hterm2 :
            |if unitIdx i ∈ multiIndexIic γ' then
              (γ' i : ℝ) * partialDeriv (γ' - unitIdx i) f x else 0| ≤
            (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ') := by
          split_ifs with h1_mem
          · have h1i : 1 ≤ γ' i := by
              simpa [unitIdx_apply] using (mem_multiIndexIic_iff.mp h1_mem) i
            have hlen_sub : multiIndexLen (γ' - unitIdx i) + 1 = multiIndexLen γ' := by
              have hadd : (γ' - unitIdx i) + unitIdx i = γ' := funext fun j ↦ by
                by_cases hji : j = i <;> simp [unitIdx_apply, hji]; subst hji; omega
              conv_rhs => rw [← hadd, multiIndexLen_add, multiIndexLen_unitIdx]
            have hγi_le : (γ' i : ℝ) ≤ 4 * (p : ℝ) := by
              have h1 : γ' i ≤ multiIndexLen γ' := by
                rw [multiIndexLen_def]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              exact_mod_cast (by omega : γ' i ≤ 4 * p)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            calc (γ' i : ℝ) * |partialDeriv (γ' - unitIdx i) f x|
                ≤ (4 * (p : ℝ)) * ((4 / 3 : ℝ) ^ (2 * p) *
                    (4 * (p : ℝ)) ^ (multiIndexLen (γ' - unitIdx i))) :=
                  mul_le_mul hγi_le
                    (abs_partialDeriv_betaPoly_le (p := p) (γ' - unitIdx i) hx_lo.le hx_hi.le)
                    (abs_nonneg _) (by positivity)
              _ = (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ') := by
                  rw [← hlen_sub, pow_succ]; ring
          · rw [abs_zero]; positivity
        exact (abs_add_le _ _).trans (by linarith)
      have h1 : 8 / (3 * betaNormConst p) ≤ (16 / 3 : ℝ) * (16 / 3 : ℝ) ^ p := by
        rw [div_mul_eq_div_mul_one_div, one_div]
        exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (betaNormConst_ge p))
          (by norm_num)).trans_eq (by rw [mul_inv, ← inv_pow, inv_div, inv_div]; ring)
      have h4p : (4 : ℝ) ^ (multiIndexLen γ' + 1) ≤ (4 : ℝ) ^ p :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpp : (p : ℝ) ^ (multiIndexLen γ') ≤ (p : ℝ) ^ (multiIndexLen γ) :=
        pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
      have h3p : (8 / 3 : ℝ) ≤ (3 : ℝ) ^ p :=
        (by norm_num : (8 / 3 : ℝ) ≤ (3 : ℝ) ^ 1).trans (pow_le_pow_right₀ (by norm_num) hp)
      calc 8 / (3 * betaNormConst p) *
            |partialDeriv γ' (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * f z) x|
          ≤ ((16 / 3 : ℝ) * (16 / 3 : ℝ) ^ p) *
              (2 * (4 / 3 : ℝ) ^ (2 * p) * (4 * (p : ℝ)) ^ (multiIndexLen γ')) :=
            mul_le_mul h1 hprod_bound (abs_nonneg _) (by positivity)
        _ = (8 / 3 : ℝ) * (16 / 3 : ℝ) ^ p * (16 / 9 : ℝ) ^ p *
              (4 : ℝ) ^ (multiIndexLen γ' + 1) * (p : ℝ) ^ (multiIndexLen γ') := by
            rw [show (4 / 3 : ℝ) ^ (2 * p) = (16 / 9 : ℝ) ^ p by rw [pow_mul]; norm_num,
              mul_pow, pow_succ]; ring
        _ ≤ (3 : ℝ) ^ p * (16 / 3 : ℝ) ^ p * (16 / 9 : ℝ) ^ p *
              (4 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by gcongr
        _ = (1024 / 9 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        _ ≤ (128 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by gcongr; norm_num

/-- Lemma 4.1 (`arXiv:2506.17745`, Section 4): there exists an absolute constant `c > 0` such that
for every dimension `d` and smoothness order `p ≥ 1`, there is a `C^p`-smooth radial cutoff
`ψ : ℝ^d → [0, 1]` equal to `1` on `‖x‖ ≤ 1/2`, equal to `0` on `‖x‖ ≥ 1`, and satisfying
`|D^γ ψ(x)| ≤ c^p · p^{|γ|}` for all `|γ| ≤ p`. -/
theorem lemma_4_1_exists_cutoff :
    ∃ c : ℝ, 0 < c ∧ ∀ (d p : ℕ), 1 ≤ p →
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (p : ℕ∞) ψ ∧
        (∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, ‖x‖ ≤ 1 / 2 → ψ x = 1) ∧
        (∀ x, 1 ≤ ‖x‖ → ψ x = 0) ∧ ∀ γ : Fin d → ℕ, multiIndexLen γ ≤ p → ∀ x,
          |partialDeriv γ ψ x| ≤ c ^ p * (p : ℝ) ^ (multiIndexLen γ) :=
  ⟨128, by norm_num, fun d p hp ↦
    ⟨cutoffPsi d p, contDiff_cutoffPsi d p hp, cutoffPsi_mem_Icc d p,
      fun _ ↦ cutoffPsi_eq_one d p, fun _ ↦ cutoffPsi_eq_zero d p,
      fun γ hγ x ↦ abs_partialDeriv_cutoffPsi_le hp γ hγ x⟩⟩

/-- Dimension-free Euclidean gradient norm bound `‖∇ψ(x)‖ ≤ 4` for the `p = 1` cutoff
`cutoffPsi d 1` (used in Theorem 1.1). -/
theorem norm_fderiv_cutoffPsi_one_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (cutoffPsi d 1) x‖ ≤ 4 := by
  let G : ℝ → ℝ := piecewiseZero (fun s : ℝ ↦ (betaNormConst 1)⁻¹ * (s * (1 - s)) ^ 1)
  have hfd : HasFDerivAt (cutoffPsi d 1) (-(G (radialArg x) • ((8 / 3 : ℝ) • innerSL ℝ x))) x := by
    convert (hasFDerivAt_const (1 : ℝ) x).sub
      ((hasDerivAt_cutoffV le_rfl (radialArg x)).comp_hasFDerivAt x (hasFDerivAt_radialArg x))
      using 1
    · funext w; simp [cutoffPsi_def, radialArg]
    · simp [G]
  rw [hfd.fderiv, norm_neg, norm_smul, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
  by_cases hx : ‖x‖ ≤ 1
  · have hG : |G (radialArg x)| ≤ 3 / 2 := by
      simp only [G, piecewiseZero, betaNormConst_one]
      split_ifs with h
      · rw [pow_one, abs_of_nonneg (by nlinarith [h.1, h.2])]
        nlinarith [sq_nonneg (radialArg x - 1 / 2)]
      · norm_num
    calc |G (radialArg x)| * ((8 / 3 : ℝ) * ‖x‖) ≤ (3 / 2 : ℝ) * ((8 / 3 : ℝ) * 1) := by gcongr
      _ = 4 := by norm_num
  · push Not at hx
    have harg : 1 < radialArg x := by unfold radialArg; nlinarith
    rw [show G (radialArg x) = 0 by simp [G, piecewiseZero, not_le.mpr harg], abs_zero, zero_mul]
    norm_num

end Papers.arxiv_2506_17745
