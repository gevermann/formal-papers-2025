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

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Papers.arxiv_2506_17745.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Probability.SingularSPDE.RoughTaylorCalc

/-!
# Section 2: Zolotarev Semi-Norms, Taylor Bounds, Lower Bound, and Homogeneity

Formalization of Section 2 (Lemmas 2.1–2.2, Remark 2.3, Corollary 2.4) together with the
Section 1 max-sliced lower bound and dilation homogeneity for Zolotarev distances from
Sergey G. Bobkov and Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev
Distances* (`arXiv:2506.17745`).

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Sections 1 and 2
  (lines 192–410): eq. `(1.3)`, lower bound `ζ_p(μ, ν) ≥ sup_{|θ|=1} ζ_p(μ_θ, ν_θ)`,
  Lemma 2.1, Lemma 2.2, Remark 2.3, eq. `(2.6)`, and Corollary 2.4.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators Convolution Topology
open MeasureTheory Set Filter

/-! ### Multi-index sphere, partial derivative calculus, and multidimensional Taylor formula -/

/-- Finite set of multi-indices `α : Fin d → ℕ` of total length `|α| = k`. -/
def multiIndexSphere (d k : ℕ) : Finset (Fin d → ℕ) :=
  Finset.piAntidiag Finset.univ k

theorem multiIndexSphere_def (d k : ℕ) :
    multiIndexSphere d k = Finset.piAntidiag Finset.univ k := by
  rw [multiIndexSphere]

@[simp]
theorem mem_multiIndexSphere_iff {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexSphere d k ↔ multiIndexLen α = k := by
  rw [multiIndexSphere_def, Finset.mem_piAntidiag, multiIndexLen_def]; simp

private theorem eq_zero_of_multiIndexLen_zero {d : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = 0) : α = 0 := funext fun i ↦ by
  have hle : α i ≤ multiIndexLen α := by
    rw [multiIndexLen_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simpa using Nat.eq_zero_of_le_zero (h ▸ hle)

private theorem exists_split_of_multiIndexLen_succ {d n : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = n + 1) :
    ∃ (i : Fin d) (β : Fin d → ℕ),
      α = Function.update (0 : Fin d → ℕ) i 1 + β ∧ multiIndexLen β = n := by
  classical
  have ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra h0; push Not at h0
    have hz : multiIndexLen α = 0 := by
      rw [multiIndexLen_def]; exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
    omega
  let ei : Fin d → ℕ := Function.update 0 i 1
  let β : Fin d → ℕ := Function.update α i (α i - 1)
  have heq : ei + β = α := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [ei, β]; omega
    · simp [ei, β, hji]
  have hadd := multiIndexLen_add ei β; rw [heq, h, multiIndexLen_single] at hadd
  exact ⟨i, β, heq.symm, by omega⟩

private theorem multiIndexPow_single {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    multiIndexPow y (Function.update (0 : Fin d → ℕ) i 1) = y i := by
  classical
  rw [multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_eq_one fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  simp

private theorem count_multiIndexList_get {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (Finset.univ.filter fun k : Fin (multiIndexLen α) ↦
      (multiIndexList α).get (k.cast (multiIndexList_length α).symm) = i).card = α i := by
  rw [← multiIndexList_count α i]
  have hcard : (multiIndexList α).count i = ((List.finRange (multiIndexList α).length).filter
      fun k ↦ ((multiIndexList α).get k == i)).length := by
    rw [List.count_eq_length_filter]
    conv_lhs => rw [← List.ofFn_get (l := multiIndexList α)]
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]; rfl
  rw [hcard, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  exact Finset.card_bij (fun k _ ↦ k.cast (multiIndexList_length α).symm)
    (fun _ hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨k.cast (multiIndexList_length α), by simpa using hk, by ext; rfl⟩)

/-- Composition of mixed partial derivatives: `D^{α + β} u = D^α (D^β u)`. -/
theorem partialDeriv_add_index {d : ℕ} (α β : Fin d → ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ((multiIndexLen α + multiIndexLen β : ℕ) : WithTop ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (α + β) u x = partialDeriv α (partialDeriv β u) x := by
  rw [partialDeriv_def α (partialDeriv β u) x,
    show partialDeriv β u = fun z ↦ iteratedFDeriv ℝ (multiIndexLen β) u z (basisTuple β) from
      funext fun z ↦ partialDeriv_def β u z,
    ProbabilityTheory.iteratedFDeriv_eval_const (basisTuple β) (multiIndexLen α)
      (by exact_mod_cast hu) x (basisTuple α)]
  let gα : Fin (multiIndexLen α) → Fin d :=
    fun k ↦ (multiIndexList α).get (k.cast (multiIndexList_length α).symm)
  let gβ : Fin (multiIndexLen β) → Fin d :=
    fun k ↦ (multiIndexList β).get (k.cast (multiIndexList_length β).symm)
  let idx : Fin (multiIndexLen α + multiIndexLen β) → Fin d := Fin.append gα gβ
  rw [show Fin.append (basisTuple α) (basisTuple β) = fun k ↦ EuclideanSpace.single (idx k) 1 from
    funext fun k ↦ Fin.addCases (fun _ ↦ by simp [idx, basisTuple_def, gα])
      (fun _ ↦ by simp [idx, basisTuple_def, gβ]) k]
  refine (iteratedFDeriv_eq_partialDeriv_of_count (α + β) (multiIndexLen_add α β) hu x idx
    fun i ↦ ?_).symm
  have hcard : (Finset.univ.filter fun k ↦ idx k = i).card =
      (Finset.univ.filter fun k ↦ gα k = i).card + (Finset.univ.filter fun k ↦ gβ k = i).card := by
    simp only [Finset.card_filter, Fin.sum_univ_add, idx, Fin.append_left, Fin.append_right]
  rw [hcard, count_multiIndexList_get α i, count_multiIndexList_get β i, Pi.add_apply]

private theorem partialDeriv_single_eq_fderiv {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) u x =
      fderiv ℝ u x (EuclideanSpace.single i 1) := by
  classical
  simpa [iteratedFDeriv_one_apply] using (iteratedFDeriv_eq_partialDeriv_of_count
    (Function.update (0 : Fin d → ℕ) i 1) (multiIndexLen_single i 1) hu x (fun _ : Fin 1 ↦ i)
    fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]).symm

private theorem partialDeriv_single_eq_deriv {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) u x =
      deriv (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [partialDeriv_single_eq_fderiv i hu x]
  have h1 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using (hu.differentiable (by simp) x).hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add x)
    ).deriv.symm

private theorem partialDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (α : Fin d → ℕ)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ j ∈ s, ContDiff ℝ (multiIndexLen α) (f j)) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv α (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using partialDeriv_zero_fun α x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [partialDeriv_add α (hf a (Finset.mem_insert_self a s))
      (ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) x,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem partialDeriv_single_multiIndexPow {d : ℕ} (i : Fin d) (β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) (fun y ↦ multiIndexPow y β) x =
      if β i = 0 then 0 else (β i : ℝ) * multiIndexPow x (Function.update β i (β i - 1)) := by
  classical
  rw [partialDeriv_single_eq_deriv i ((contDiff_multiIndexPow β).of_le (by simp)) x,
    show (fun t : ℝ ↦ multiIndexPow (x + t • EuclideanSpace.single i 1) β) =
      fun t : ℝ ↦ (x i + t) ^ (β i) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (β j) from
        funext fun t ↦ by
          rw [multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          exact congrArg₂ (· * ·) (by simp)
            (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])]
  split_ifs with hβ
  · simp [hβ]
  · rw [((((hasDerivAt_id' (0 : ℝ)).const_add (x i)).fun_pow (β i)).mul_const
      (∏ j ∈ Finset.univ.erase i, (x j) ^ (β j))).deriv, add_zero, mul_one, mul_assoc]; congr 1
    rw [multiIndexPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact congrArg₂ (· * ·) (by simp)
      (Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

private theorem partialDeriv_multiIndexPow_formula {d : ℕ} :
    ∀ (n : ℕ) (α β : Fin d → ℕ), multiIndexLen α = n → ∀ x : EuclideanSpace ℝ (Fin d),
      partialDeriv α (fun y ↦ multiIndexPow y β) x =
        if ∀ i, α i ≤ β i then
          (∏ i : Fin d, ((β i).descFactorial (α i) : ℝ)) * multiIndexPow x (β - α)
        else 0 := by
  classical
  intro n; induction n with
  | zero =>
    intro α β hα x; obtain rfl := eq_zero_of_multiIndexLen_zero hα
    simp [partialDeriv_zero_index, show β - (0 : Fin d → ℕ) = β by ext i; simp]
  | succ n ih =>
    intro α β hα x
    rcases exists_split_of_multiIndexLen_succ hα with ⟨i, α', hα_eq, hlen'⟩
    let ei : Fin d → ℕ := Function.update 0 i 1
    rw [show α = α' + ei by rw [hα_eq, add_comm],
      partialDeriv_add_index α' ei ((contDiff_multiIndexPow β).of_le (by simp)) x,
      show partialDeriv ei (fun y ↦ multiIndexPow y β) = fun y ↦ if β i = 0 then 0
        else (β i : ℝ) * multiIndexPow y (Function.update β i (β i - 1)) from
        funext fun y ↦ partialDeriv_single_multiIndexPow i β y]
    by_cases hβi : β i = 0
    · simp only [hβi, ↓reduceIte, partialDeriv_zero_fun,
        show ¬ ∀ j, (α' + ei) j ≤ β j from fun hle ↦ by have := hle i; simp [ei, hβi] at this]
    · simp only [hβi, ↓reduceIte]
      let β' : Fin d → ℕ := Function.update β i (β i - 1)
      rw [partialDeriv_const_mul α' (β i : ℝ) ((contDiff_multiIndexPow β').of_le (by simp)) x,
        ih α' β' hlen' x]
      have hiff : (∀ j, α' j ≤ β' j) ↔ (∀ j, (α' + ei) j ≤ β j) :=
        ⟨fun h j ↦ by specialize h j; by_cases hji : j = i <;> simp [β', ei, hji] at h ⊢ <;> omega,
         fun h j ↦ by specialize h j; by_cases hji : j = i <;> simp [β', ei, hji] at h ⊢ <;> omega⟩
      split_ifs with h1 h2 h2
      · rw [show β' - α' = β - (α' + ei) from funext fun j ↦ by
            by_cases hji : j = i <;> simp [β', ei, hji]; omega, ← mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
        have hhead : (β i : ℝ) * ((β' i).descFactorial (α' i) : ℝ) =
            ((β i).descFactorial ((α' + ei) i) : ℝ) := by
          have hαi : (α' + ei) i = α' i + 1 := by simp [ei]
          have hβ'i : β' i = β i - 1 := by simp [β']
          rw [hαi, hβ'i]
          cases hb : β i with
          | zero => exact absurd hb hβi
          | succ b =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.succ_descFactorial_succ b (α' i), Nat.cast_mul]
        exact congrArg₂ (· * ·) hhead
          (Finset.prod_congr rfl fun j hj ↦ by simp [β', ei, Finset.ne_of_mem_erase hj])
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · exact mul_zero _

/-- Higher-order partial derivatives of a monomial of smaller degree vanish identically. -/
theorem partialDeriv_multiIndexPow_of_len_gt {d : ℕ} {α β : Fin d → ℕ}
    (h : multiIndexLen β < multiIndexLen α) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ multiIndexPow y β) x = 0 := by
  rw [partialDeriv_multiIndexPow_formula (multiIndexLen α) α β rfl x]
  have hnot : ¬ ∀ i, α i ≤ β i := fun hle ↦ by
    have : multiIndexLen α ≤ multiIndexLen β := by
      rw [multiIndexLen_def, multiIndexLen_def]; exact Finset.sum_le_sum fun i _ ↦ hle i
    omega
  simp only [hnot, ↓reduceIte]

/-- Evaluation at the origin of `D^α (x^β)` equals `α!` if `α = β` and `0` otherwise. -/
theorem partialDeriv_multiIndexPow_zero {d : ℕ} (α β : Fin d → ℕ) :
    partialDeriv α (fun y ↦ multiIndexPow y β) 0 =
      if α = β then (multiIndexFact α : ℝ) else 0 := by
  rw [partialDeriv_multiIndexPow_formula (multiIndexLen α) α β rfl 0]
  by_cases hEq : α = β
  · subst hEq; simp [show α - α = 0 by ext i; simp, Nat.descFactorial_self, multiIndexFact_def]
  · simp only [hEq, ↓reduceIte]; split_ifs with hle
    · have ⟨i, hi⟩ : ∃ i, α i < β i := by
        by_contra h; push Not at h; exact hEq (funext fun i ↦ le_antisymm (hle i) (h i))
      have hpow0 : multiIndexPow (0 : EuclideanSpace ℝ (Fin d)) (β - α) = 0 := by
        rw [multiIndexPow_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [PiLp.zero_apply, zero_pow (by simp only [Pi.sub_apply]; omega)])
      rw [hpow0, mul_zero]
    · rfl

private theorem hasDerivAt_line_eq_sum_partialDeriv {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ (1 : ℕ) v) (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ v (x + t • y))
      (∑ i : Fin d, y i * partialDeriv (Function.update (0 : Fin d → ℕ) i 1) v (x + s • y)) s := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ v (x + t • y)) (fderiv ℝ v (x + s • y) y) s :=
    ((hv.differentiable (by simp) (x + s • y)).hasFDerivAt).comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const y).const_add x)
  have hval : fderiv ℝ v (x + s • y) y =
      ∑ i : Fin d, y i * partialDeriv (Function.update (0 : Fin d → ℕ) i 1) v (x + s • y) := by
    conv_lhs => arg 2; rw [show y = ∑ i : Fin d, (y i) • EuclideanSpace.single i (1 : ℝ) by
      ext j; simp [Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, partialDeriv_single_eq_fderiv i hv]
  rwa [hval] at hcomp

/-- Chain rule for `k`-th directional derivatives along a line `t ↦ u (x + t • y)`. -/
theorem iteratedDeriv_line_eq_sum_partialDeriv {d : ℕ} :
    ∀ (k : ℕ) {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (k : ℕ) u →
      ∀ (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ),
        iteratedDeriv k (fun t : ℝ ↦ u (x + t • y)) s =
          ∑ α ∈ multiIndexSphere d k,
            ((k.factorial : ℝ) / (multiIndexFact α : ℝ)) *
              multiIndexPow y α * partialDeriv α u (x + s • y) := by
  classical
  intro k; induction k with
  | zero =>
    intro u _ x y s
    have hsph0 : multiIndexSphere d 0 = {0} := by
      ext α
      simp only [mem_multiIndexSphere_iff, Finset.mem_singleton]
      exact ⟨eq_zero_of_multiIndexLen_zero, fun h ↦ by simp [h]⟩
    simp [hsph0]
  | succ k ih =>
    intro u hu x y s
    rw [iteratedDeriv_succ,
      show iteratedDeriv k (fun t : ℝ ↦ u (x + t • y)) = fun t : ℝ ↦ ∑ α ∈ multiIndexSphere d k,
          ((k.factorial : ℝ) / (multiIndexFact α : ℝ)) *
            multiIndexPow y α * partialDeriv α u (x + t • y) from
        funext fun t ↦ ih (hu.of_le (by exact_mod_cast Nat.le_succ k)) x y t,
      (HasDerivAt.fun_sum fun α hα ↦ (hasDerivAt_line_eq_sum_partialDeriv
        (contDiff_partialDeriv α (by simpa [mem_multiIndexSphere_iff.mp hα, Nat.add_comm] using hu)
          le_rfl) x y s).const_mul _).deriv]
    let T : (Fin d → ℕ) → ℝ := fun γ ↦ multiIndexPow y γ * partialDeriv γ u (x + s • y)
    have hstep1 : ∑ α ∈ multiIndexSphere d k, ((k.factorial : ℝ) / (multiIndexFact α : ℝ)) *
        multiIndexPow y α * ∑ i : Fin d, y i * partialDeriv (Function.update (0 : Fin d → ℕ) i 1)
          (partialDeriv α u) (x + s • y) =
        ∑ α ∈ multiIndexSphere d k, ∑ i : Fin d, ((k.factorial : ℝ) / (multiIndexFact α : ℝ)) *
          T (Function.update (0 : Fin d → ℕ) i 1 + α) :=
      Finset.sum_congr rfl fun α hα ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcd : ContDiff ℝ ((multiIndexLen (Function.update (0 : Fin d → ℕ) i 1) +
            multiIndexLen α : ℕ) : WithTop ℕ∞) u := by
          simpa [multiIndexLen_single, mem_multiIndexSphere_iff.mp hα, Nat.add_comm] using hu
        simp only [T]; rw [← partialDeriv_add_index _ α hcd (x + s • y),
          multiIndexPow_add_index, multiIndexPow_single]; ring
    have hrhs : ∑ γ ∈ multiIndexSphere d (k + 1),
        (((k + 1).factorial : ℝ) / (multiIndexFact γ : ℝ)) * T γ =
        ∑ γ ∈ multiIndexSphere d (k + 1), ∑ i : Fin d,
          (((k.factorial : ℝ) * (γ i : ℝ)) / (multiIndexFact γ : ℝ)) * T γ :=
      Finset.sum_congr rfl fun γ hγ ↦ by
        have hlen : ∑ i : Fin d, (γ i : ℝ) = (k + 1 : ℝ) := by
          have h := mem_multiIndexSphere_iff.mp hγ; rw [multiIndexLen_def] at h; exact_mod_cast h
        have hfact : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * (k + 1 : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hlen, ← hfact]
    rw [hstep1]
    conv_rhs =>
      rw [show (∑ α ∈ multiIndexSphere d (k + 1),
          (((k + 1).factorial : ℝ) / (multiIndexFact α : ℝ)) *
            multiIndexPow y α * partialDeriv α u (x + s • y)) =
          ∑ γ ∈ multiIndexSphere d (k + 1),
            (((k + 1).factorial : ℝ) / (multiIndexFact γ : ℝ)) * T γ from
        Finset.sum_congr rfl fun γ _ ↦ by simp only [T, mul_assoc], hrhs]
    rw [← Finset.sum_product', ← Finset.sum_product']
    conv_rhs =>
      rw [(Finset.sum_filter_of_ne (p := fun p : (Fin d → ℕ) × Fin d ↦ p.1 p.2 ≠ 0)
        fun p _ hne h0 ↦ hne (by simp [h0])).symm]
    refine Finset.sum_bij (fun p _ ↦ (Function.update (0 : Fin d → ℕ) p.2 1 + p.1, p.2))
      ?_ ?_ ?_ ?_
    · rintro ⟨α, i⟩ hp
      simp only [Finset.mem_product, mem_multiIndexSphere_iff, Finset.mem_univ, and_true] at hp
      simp [multiIndexLen_add, multiIndexLen_single, hp, Nat.add_comm]
    · rintro ⟨_, i₁⟩ _ ⟨_, i₂⟩ _ h
      obtain rfl : i₁ = i₂ := congrArg Prod.snd h
      exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) rfl
    · rintro ⟨γ, i⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_multiIndexSphere_iff,
        Finset.mem_univ, and_true] at hp
      let α : Fin d → ℕ := Function.update γ i (γ i - 1)
      have hγ_eq : Function.update (0 : Fin d → ℕ) i 1 + α = γ := funext fun j ↦ by
        by_cases hji : j = i <;> simp [α, hji]; omega
      have hlen_α : multiIndexLen α = k := by
        have h := multiIndexLen_add (Function.update (0 : Fin d → ℕ) i 1) α
        rw [hγ_eq, hp.1, multiIndexLen_single] at h; omega
      exact ⟨(α, i), by simp [hlen_α], by simp [hγ_eq]⟩
    · rintro ⟨α, i⟩ _; dsimp only; congr 1
      have hfact : multiIndexFact (Function.update (0 : Fin d → ℕ) i 1 + α) =
          (α i + 1) * multiIndexFact α := by
        rw [multiIndexFact_def, multiIndexFact_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
        exact congrArg₂ (· * ·) (by simp [Nat.add_comm, Nat.factorial_succ])
          (Finset.prod_congr rfl fun j hj ↦ by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      have hfp : (multiIndexFact α : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiIndexFact_pos α))
      rw [show ((Function.update (0 : Fin d → ℕ) i 1 + α) i : ℝ) = (α i + 1 : ℝ) by simp [add_comm],
        hfact, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hfp]

/-- Multinomial identity for reciprocal multi-index factorials. -/
theorem multinomial_sum_inv_fact {d k : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∑ α ∈ multiIndexSphere d k, (multiIndexFact α : ℝ)⁻¹ * |multiIndexPow y α| =
      (k.factorial : ℝ)⁻¹ * (∑ i : Fin d, |y i|) ^ k := by
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin d ↦ |y i|) k,
    Finset.mul_sum, ← multiIndexSphere_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hlen : ∑ i : Fin d, α i = k := by
    rw [← multiIndexLen_def]; exact mem_multiIndexSphere_iff.mp hα
  have hspec : (multiIndexFact α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) = (k.factorial : ℝ) :=
    by rw [multiIndexFact_def, ← Nat.cast_mul, Nat.multinomial_spec, hlen]
  have hpow : |multiIndexPow y α| = ∏ i : Fin d, |y i| ^ α i := by
    rw [multiIndexPow_def, Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have haf : (multiIndexFact α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiIndexFact_pos α))
  rw [hpow, ← mul_assoc]; congr 1; field_simp [hkf, haf]; linarith

/-- Specialization of `multinomial_sum_inv_fact` at the all-ones vector. -/
theorem multinomial_sum_inv_fact_one (d k : ℕ) :
    ∑ α ∈ multiIndexSphere d k, (multiIndexFact α : ℝ)⁻¹ = (d : ℝ) ^ k / (k.factorial : ℝ) := by
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have h := multinomial_sum_inv_fact (k := k) y
  simp only [show ∀ α : Fin d → ℕ, |multiIndexPow y α| = 1 from fun _ ↦ by
    simp [multiIndexPow_def, y], mul_one, show ∑ i : Fin d, |y i| = (d : ℝ) by simp [y]] at h
  rw [h, div_eq_inv_mul]

private theorem taylorWithinEval_eq_sum_zero_one {g : ℝ → ℝ} (n : ℕ) (s : Set ℝ) :
    taylorWithinEval g n s 0 1 =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taylorWithinEval_succ, Finset.sum_range_succ, ih, smul_eq_mul]
    simp [Nat.factorial_succ, mul_comm]

/-- Multidimensional Taylor theorem with integral remainder on `EuclideanSpace ℝ (Fin d)`. -/
theorem taylor_integral_multidim {d m : ℕ} (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (m : ℕ∞) u)
    (x y : EuclideanSpace ℝ (Fin d)) :
    u (x + y) -
        ∑ k ∈ Finset.range m, ∑ α ∈ multiIndexSphere d k,
          (multiIndexFact α : ℝ)⁻¹ * multiIndexPow y α * partialDeriv α u x =
      ∑ α ∈ multiIndexSphere d m,
        ((m : ℝ) / (multiIndexFact α : ℝ)) * multiIndexPow y α *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * partialDeriv α u (x + t • y) := by
  let n : ℕ := m - 1; have hnm : n + 1 = m := by omega
  let g : ℝ → ℝ := fun t ↦ u (x + t • y)
  have hg_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g :=
    (by simpa [hnm] using hu : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := taylor_integral_remainder (f := g) (x := 1) (x₀ := 0) (n := n) hg_cd.contDiffOn
  have hiter_eq : ∀ k ≤ n + 1, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.uIcc (0 : ℝ) 1) t = iteratedDeriv k g t := fun k hk t ht ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hg_cd.of_le (by exact_mod_cast hk : ((k : ℕ) : WithTop ℕ∞) ≤ _)).contDiffAt ht
  have htaylor : taylorWithinEval g n (Set.uIcc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range m, ∑ α ∈ multiIndexSphere d k,
        (multiIndexFact α : ℝ)⁻¹ * multiIndexPow y α * partialDeriv α u x := by
    rw [taylorWithinEval_eq_sum_zero_one, hnm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [hiter_eq k (by omega) 0 (by simp),
      iteratedDeriv_line_eq_sum_partialDeriv k (hu.of_le (by exact_mod_cast hk_lt.le)) x y 0,
      zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  rw [show g 1 = u (x + y) by simp [g], htaylor] at hrem; rw [hrem]
  have hcongr : ∫ t in (0 : ℝ)..1,
      ((1 - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) g (Set.uIcc (0 : ℝ) 1) t =
      ∫ t in (0 : ℝ)..1, ∑ α ∈ multiIndexSphere d m,
        (((m : ℝ) / (multiIndexFact α : ℝ)) * multiIndexPow y α) *
          ((1 - t) ^ (m - 1) * partialDeriv α u (x + t • y)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [hiter_eq (n + 1) le_rfl t ht, hnm,
        iteratedDeriv_line_eq_sum_partialDeriv m (by simpa using hu) x y t,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hfact_m : (m.factorial : ℝ) = (m : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast (show m.factorial = m * n.factorial by
          conv_lhs => rw [← hnm]; rw [Nat.factorial_succ, hnm])
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have haf : (multiIndexFact α : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiIndexFact_pos α))
      rw [hfact_m]; change _ = ((m : ℝ) / _ * _) * ((1 - t) ^ n * _); field_simp [hnf, haf]
  have hsum_int : ∀ (S : Finset (Fin d → ℕ))
      (F : (Fin d → ℕ) → ℝ → ℝ), (∀ α ∈ S, IntervalIntegrable (F α) volume 0 1) →
      (∫ t in (0 : ℝ)..1, ∑ α ∈ S, F α t) = ∑ α ∈ S, ∫ t in (0 : ℝ)..1, F α t := by
    classical
    intro S F hF
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have hS : IntervalIntegrable (fun t ↦ ∑ α ∈ S, F α t) volume 0 1 := by
        convert IntervalIntegrable.sum S fun α hα ↦ hF α (Finset.mem_insert_of_mem hα) using 1
        ext t; simp
      rw [intervalIntegral.integral_add (hF a (Finset.mem_insert_self a S)) hS,
        ih fun α hα ↦ hF α (Finset.mem_insert_of_mem hα)]
  rw [hcongr, hsum_int]
  · exact Finset.sum_congr rfl fun α _ ↦ intervalIntegral.integral_const_mul _ _
  · intro α hα
    exact (continuous_const.mul (((continuous_const.sub continuous_id).pow (m - 1)).mul
      ((contDiff_partialDeriv (m := 0) α (by simpa [mem_multiIndexSphere_iff.mp hα] using hu)
        le_rfl).continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))))).intervalIntegrable 0 1

/-! ### Lemma 2.2, Remark 2.3, Pointwise Bound (2.6), and Polynomial Growth -/

private theorem partialDeriv_bound_aux {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) (α : Fin d → ℕ) (hα : multiIndexLen α ≤ p)
    (h0 : ∀ β : Fin d → ℕ, multiIndexLen α ≤ multiIndexLen β → multiIndexLen β ≤ p - 1 →
      partialDeriv β u 0 = 0) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv α u x| ≤ (((p - multiIndexLen α).factorial : ℝ)⁻¹) *
      (∑ i : Fin d, |x i|) ^ (p - multiIndexLen α) := by
  rw [hasBoundedPartialDeriv_iff] at hu
  rcases Nat.eq_or_lt_of_le hα with hEq | hlt
  · simpa [hEq] using hu.2 α hEq x
  · let m : ℕ := p - multiIndexLen α; have hm : 1 ≤ m := by omega
    have hu_cd : ContDiff ℝ ((m + multiIndexLen α : ℕ) : WithTop ℕ∞) u := by
      simpa [show m + multiIndexLen α = p by omega] using hu.1
    have htay := taylor_integral_multidim hm
      (by simpa using contDiff_partialDeriv α hu_cd le_rfl) 0 x
    rw [zero_add, Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun β hβ ↦ by
      have := Finset.mem_range.mp hk; have := mem_multiIndexSphere_iff.mp hβ
      rw [← partialDeriv_add_index β α
        (hu.1.of_le (by exact_mod_cast (by omega : multiIndexLen β + multiIndexLen α ≤ p))) 0,
        h0 (β + α) (by rw [multiIndexLen_add]; omega) (by rw [multiIndexLen_add]; omega), mul_zero],
      sub_zero] at htay
    refine ((htay ▸ Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun β hβ ↦ ?_)).trans_eq (multinomial_sum_inv_fact x)
    have hβ_len : multiIndexLen β = m := mem_multiIndexSphere_iff.mp hβ
    have hcd_ba : ContDiff ℝ ((multiIndexLen β + multiIndexLen α : ℕ) : WithTop ℕ∞) u :=
      hu.1.of_le (by exact_mod_cast (by omega : multiIndexLen β + multiIndexLen α ≤ p))
    have hba_len : multiIndexLen (β + α) = p := by rw [multiIndexLen_add]; omega
    have hcont_f : Continuous (fun t : ℝ ↦
        |(1 - t) ^ (m - 1) * partialDeriv β (partialDeriv α u) (0 + t • x)|) := by
      rw [show (fun t : ℝ ↦ |(1 - t) ^ (m - 1) * partialDeriv β (partialDeriv α u) (0 + t • x)|) =
          fun t ↦ |(1 - t) ^ (m - 1) * partialDeriv (β + α) u (0 + t • x)| from
        funext fun t ↦ by rw [← partialDeriv_add_index β α hcd_ba (0 + t • x)]]
      exact (((continuous_const.sub continuous_id).pow (m - 1)).mul
        ((contDiff_partialDeriv (m := 0) (β + α) (by simpa [hba_len] using hu.1)
          le_rfl).continuous.comp (continuous_const.add
            (continuous_id.smul continuous_const)))).abs
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m - 1)) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow (m - 1)).intervalIntegrable 0 1
    have hint_le : |∫ t in (0 : ℝ)..1,
        (1 - t) ^ (m - 1) * partialDeriv β (partialDeriv α u) (0 + t • x)| ≤ (m : ℝ)⁻¹ :=
      ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one (hcont_f.intervalIntegrable 0 1) hpow_int
          fun t ht ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _),
              ← partialDeriv_add_index β α hcd_ba (0 + t • x)]
            exact (mul_le_mul_of_nonneg_left (hu.2 (β + α) hba_len _)
              (pow_nonneg (by linarith [ht.2]) _)).trans_eq (mul_one _))).trans_eq <| by
        rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (m - 1)) 1, sub_self,
          sub_zero, integral_pow, one_pow, zero_pow (by omega), sub_zero,
          show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm, one_div]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)])

/-- **Lemma 2.2** (`Cramer-Wold.for.Zolotarev.distance.4.tex:356-361`): pointwise bound on mixed
partial derivatives `D^α u(x)` for `|α| ≤ p` under `(2.3)` and `(2.4)`. -/
theorem lemma_2_2_partialDeriv_bound {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) (h0 : HasZeroJetAtZero p u) (α : Fin d → ℕ)
    (hα : multiIndexLen α ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv α u x| ≤
      (((p - multiIndexLen α).factorial : ℝ)⁻¹) * (∑ i : Fin d, |x i|) ^ (p - multiIndexLen α) :=
  partialDeriv_bound_aux hu α hα (fun β _ hle ↦ (hasZeroJetAtZero_iff p u).mp h0 β hle) x

/-- **Remark 2.3** (`Cramer-Wold.for.Zolotarev.distance.4.tex:386-388`): dropping `u(0) = 0`,
the bound `(2.5)` remains valid for partial derivatives of orders `1 ≤ |α| ≤ p`. -/
theorem remark_2_3_partialDeriv_bound_pos {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u)
    (h0 : ∀ β : Fin d → ℕ, 1 ≤ multiIndexLen β → multiIndexLen β ≤ p - 1 →
      partialDeriv β u 0 = 0)
    (α : Fin d → ℕ) (hα_pos : 1 ≤ multiIndexLen α) (hα : multiIndexLen α ≤ p)
    (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv α u x| ≤
      (((p - multiIndexLen α).factorial : ℝ)⁻¹) * (∑ i : Fin d, |x i|) ^ (p - multiIndexLen α) :=
  partialDeriv_bound_aux hu α hα (fun β hge hle ↦ h0 β (le_trans hα_pos hge) hle) x

/-- Pointwise bound `(2.6)`: `|u(x)| ≤ (p!)⁻¹ d^{p/2} ‖x‖^p` under `(2.3)` and `(2.4)`. -/
theorem abs_apply_le_of_zeroJet {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) (h0 : HasZeroJetAtZero p u) (x : EuclideanSpace ℝ (Fin d)) :
    |u x| ≤ ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * ‖x‖ ^ p := by
  have h1 := lemma_2_2_partialDeriv_bound hu h0 0 (by simp) x
  simp only [partialDeriv_zero_index, multiIndexLen_zero, tsub_zero] at h1
  have hcs : (∑ i : Fin d, |x i|) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * ‖x‖ := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i ↦ |x i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
    rw [show ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x), Real.sqrt_eq_rpow] at hsqrt
    simpa [one_div] using hsqrt
  have hpow : (∑ i : Fin d, |x i|) ^ p ≤ (d : ℝ) ^ ((p : ℝ) / 2) * ‖x‖ ^ p :=
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs p).trans_eq <| by
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 2)) p,
        ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
  exact (h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq (by ring)

private noncomputable def taylorPoly {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range p, ∑ α ∈ multiIndexSphere d k,
    (multiIndexFact α : ℝ)⁻¹ * partialDeriv α u 0 * multiIndexPow x α

private theorem contDiff_taylorPoly {d : ℕ} (p : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (taylorPoly p u) :=
  ContDiff.sum fun _ _ ↦ ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_multiIndexPow α)

private theorem partialDeriv_taylorPoly {d p : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv β (taylorPoly p u) x = ∑ k ∈ Finset.range p, ∑ α ∈ multiIndexSphere d k,
      ((multiIndexFact α : ℝ)⁻¹ * partialDeriv α u 0) *
        partialDeriv β (fun y ↦ multiIndexPow y α) x := by
  unfold taylorPoly
  rw [partialDeriv_sum (Finset.range p) β _ (fun _ _ ↦ (ContDiff.sum fun α _ ↦
    contDiff_const.mul (contDiff_multiIndexPow α)).of_le (by simp)) x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_sum (multiIndexSphere d k) β _
    (fun α _ ↦ (contDiff_const.mul (contDiff_multiIndexPow α)).of_le (by simp)) x]
  exact Finset.sum_congr rfl fun α _ ↦
    partialDeriv_const_mul β _ ((contDiff_multiIndexPow α).of_le (by simp)) x

private theorem partialDeriv_taylorPoly_zero {d p : ℕ} (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℕ) (hβ : multiIndexLen β ≤ p - 1) :
    partialDeriv β (taylorPoly p u) 0 = partialDeriv β u 0 := by
  classical
  rw [partialDeriv_taylorPoly, Finset.sum_eq_single (multiIndexLen β)]
  · rw [Finset.sum_eq_single β]
    · rw [partialDeriv_multiIndexPow_zero β β]; simp only [↓reduceIte]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiIndexFact_pos β))]
    · intro α _ hne; rw [partialDeriv_multiIndexPow_zero β α]; simp [Ne.symm hne]
    · exact fun hnot ↦ absurd (mem_multiIndexSphere_iff.mpr rfl) hnot
  · refine fun k _ hkne ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    rw [partialDeriv_multiIndexPow_zero β α]
    simp [show β ≠ α from fun h ↦ hkne (h ▸ mem_multiIndexSphere_iff.mp hα).symm]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

private theorem partialDeriv_taylorPoly_eq_zero_of_len {d p : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℕ) (hβ : multiIndexLen β = p)
    (x : EuclideanSpace ℝ (Fin d)) : partialDeriv β (taylorPoly p u) x = 0 := by
  rw [partialDeriv_taylorPoly]
  exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ by
    rw [partialDeriv_multiIndexPow_of_len_gt
      (by rw [mem_multiIndexSphere_iff.mp hα, hβ]; exact Finset.mem_range.mp hk) x, mul_zero]

private theorem sub_taylorPoly_spec {d p : ℕ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) :
    HasZeroJetAtZero p (fun x ↦ u x - taylorPoly p u x) ∧
      HasBoundedPartialDeriv p (fun x ↦ u x - taylorPoly p u x) := by
  have hu' := (hasBoundedPartialDeriv_iff p u).mp hu
  refine ⟨(hasZeroJetAtZero_iff _ _).mpr fun β hβ ↦ ?_, (hasBoundedPartialDeriv_iff _ _).mpr
    ⟨hu'.1.sub ((contDiff_taylorPoly p u).of_le (by simp)), fun β hβ x ↦ ?_⟩⟩
  · rw [partialDeriv_sub β (hu'.1.of_le (by exact_mod_cast (by omega : multiIndexLen β ≤ p)))
      ((contDiff_taylorPoly p u).of_le (by simp)) 0, partialDeriv_taylorPoly_zero hp u β hβ,
      sub_self]
  · rw [partialDeriv_sub β (by simpa [hβ] using hu'.1)
        ((contDiff_taylorPoly p u).of_le (by simp)) x,
      partialDeriv_taylorPoly_eq_zero_of_len u β hβ x, sub_zero]
    exact hu'.2 β hβ x

private theorem pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {k p : ℕ} (hkp : k ≤ p) :
    r ^ k ≤ 1 + r ^ p := by
  by_cases h1 : r ≤ 1
  · exact ((pow_le_pow_left₀ hr h1 k).trans_eq (one_pow k)).trans (by linarith [pow_nonneg hr p])
  · push Not at h1; exact (pow_le_pow_right₀ h1.le hkp).trans (by linarith)

/-- Any test function satisfying `HasBoundedPartialDeriv p u` has polynomial growth of order `p`. -/
theorem exists_poly_bound_of_hasBoundedPartialDeriv {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), |u x| ≤ C * (1 + ‖x‖ ^ p) := by
  by_cases hp : p = 0
  · subst hp; refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have h1 := ((hasBoundedPartialDeriv_iff 0 u).mp hu).2 0 multiIndexLen_zero x
    rw [partialDeriv_zero_index] at h1; linarith [pow_nonneg (norm_nonneg x) 0]
  · have ⟨hv_zero, hv_bpd⟩ := sub_taylorPoly_spec (Nat.one_le_iff_ne_zero.mpr hp) hu
    let C₀ : ℝ := (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ ((p : ℝ) / 2)
    let C₁ : ℝ := ∑ k ∈ Finset.range p, ∑ α ∈ multiIndexSphere d k,
      (multiIndexFact α : ℝ)⁻¹ * |partialDeriv α u 0|
    refine ⟨1 + C₀ + C₁, by positivity, fun x ↦ ?_⟩
    have hv_le : |u x - taylorPoly p u x| ≤ C₀ * (1 + ‖x‖ ^ p) := by
      have := abs_apply_le_of_zeroJet hv_bpd hv_zero x; have : 0 ≤ C₀ := (by positivity); nlinarith
    have hP_le : |taylorPoly p u x| ≤ C₁ * (1 + ‖x‖ ^ p) := by
      rw [taylorPoly, show C₁ * (1 + ‖x‖ ^ p) = ∑ k ∈ Finset.range p, ∑ α ∈ multiIndexSphere d k,
        (multiIndexFact α : ℝ)⁻¹ * |partialDeriv α u 0| * (1 + ‖x‖ ^ p) by
          simp only [C₁, Finset.sum_mul]]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((abs_multiIndexPow_le_norm_pow x α).trans
        (pow_le_one_add_pow (norm_nonneg x)
          (by rw [mem_multiIndexSphere_iff.mp hα]; exact le_of_lt (Finset.mem_range.mp hk))))
        (by positivity)
    have htri : |u x| ≤ |u x - taylorPoly p u x| + |taylorPoly p u x| := by
      simpa using abs_add_le (u x - taylorPoly p u x) (taylorPoly p u x)
    have : 0 ≤ 1 + ‖x‖ ^ p := by positivity
    nlinarith

private theorem integrable_one_add_norm_pow {d p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ‖x‖ ^ p) μ := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ‖x‖ ^ p) =
      fun x ↦ (1 : ℝ) + ‖x‖ ^ (p : ℝ) from funext fun x ↦ by rw [Real.rpow_natCast]]
  exact (integrable_const (1 : ℝ)).add hμ

/-- Any monomial `x^α` with `|α| ≤ p` is integrable against a finite measure with finite
`p`-th moment. -/
theorem integrable_multiIndexPow_of_measure {d p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ)
    (α : Fin d → ℕ) (hα : multiIndexLen α ≤ p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α) μ :=
  (integrable_one_add_norm_pow hμ).mono' (contDiff_multiIndexPow α).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_multiIndexPow_le_norm_pow x α).trans (pow_le_one_add_pow (norm_nonneg x) hα))

/-- Any monomial `x^α` with `|α| ≤ p` is integrable against `s.totalVariation`. -/
theorem integrable_multiIndexPow_of_hasFiniteMomentSM {d p : ℕ}
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasFiniteMomentSM (p : ℝ) s)
    (α : Fin d → ℕ) (hα : multiIndexLen α ≤ p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α) s.totalVariation :=
  integrable_multiIndexPow_of_measure ((hasFiniteMomentSM_iff (p : ℝ) s).mp hs) α hα

/-- Any test function satisfying `HasBoundedPartialDeriv p u` is integrable against a finite
measure with finite `p`-th moment. -/
theorem integrable_of_hasBoundedPartialDeriv_measure {d p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoundedPartialDeriv p u)
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ) : Integrable u μ := by
  rcases exists_poly_bound_of_hasBoundedPartialDeriv hu with ⟨C, _, hC⟩
  exact ((integrable_one_add_norm_pow hμ).const_mul C).mono'
    ((hasBoundedPartialDeriv_iff p u).mp hu).1.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Any test function satisfying `HasBoundedPartialDeriv p u` is integrable against
`s.totalVariation` under `HasFiniteMomentSM p s`. -/
theorem integrable_of_hasBoundedPartialDeriv {d p : ℕ}
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HasBoundedPartialDeriv p u) (hs : HasFiniteMomentSM (p : ℝ) s) :
    Integrable u s.totalVariation :=
  integrable_of_hasBoundedPartialDeriv_measure hu ((hasFiniteMomentSM_iff (p : ℝ) s).mp hs)

/-! ### Lemma 2.1: Mollification to `C^∞` and Reduction to Zero-Jet Test Functions -/

private noncomputable def mollify {d : ℕ} (ρ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x

private theorem mollify_eq_integral {d : ℕ} (ρ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mollify ρ u x = ∫ y, ρ y * u (x - y) := by
  simp [mollify, MeasureTheory.convolution_def]

private theorem partialDeriv_single_mollify {d : ℕ} {ρ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cs : HasCompactSupport ρ)
    (hv : ContDiff ℝ (1 : ℕ) v) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) (mollify ρ v) x =
      mollify ρ (partialDeriv (Function.update (0 : Fin d → ℕ) i 1) v) x := by
  have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (mollify ρ v) :=
    hρ_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      hρ_cd hv.continuous.locallyIntegrable
  rw [partialDeriv_single_eq_deriv i (hm_cd.of_le (by simp)) x]; simp only [mollify_eq_integral]
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ ρ y * v (x + t • ei - y)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ ρ y * fderiv ℝ v (x + t • ei - y) ei
  obtain ⟨R, hR⟩ := (hρ_cs.isCompact).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (1 + max R 0)).exists_bound_of_continuousOn
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max M 0 * ‖ρ y‖
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun _ ↦
    hρ_cd.continuous.mul (hv.continuous.comp (continuous_const.sub continuous_id))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (μ := volume) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport hρ_cs.mul_right)
    (hρ_cd.continuous.mul (((hv.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun y t ht ↦ by
      by_cases hy : y ∈ tsupport ρ
      · have hyR : ‖y‖ ≤ max R 0 :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy : ‖y‖ ≤ R).trans
            (le_max_left R 0)
        have hmem : x + t • ei - y ∈ Metric.closedBall x (1 + max R 0) := by
          rw [Metric.mem_closedBall, dist_eq_norm, show x + t • ei - y - x = t • ei - y by abel]
          have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, show ‖ei‖ = 1 by simp [ei], mul_one]; linarith
        have hle := hM (x + t • ei - y) hmem; rw [norm_norm] at hle; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left M 0)) (norm_nonneg _)
      · simp [F', bound, image_eq_zero_of_notMem_tsupport hy])
    ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).norm.const_mul (max M 0))
    (ae_of_all _ fun y t _ ↦
      (((hv.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (by simpa using (((hasDerivAt_id t).smul_const ei).const_add x).sub_const y)).const_mul _)
  rw [hd.2.deriv]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [F', zero_smul, add_zero, ei, partialDeriv_single_eq_fderiv i hv])

private theorem partialDeriv_mollify {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cs : HasCompactSupport ρ) :
    ∀ (n : ℕ) (α : Fin d → ℕ), multiIndexLen α = n → ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (n : ℕ) u → ∀ x : EuclideanSpace ℝ (Fin d),
        partialDeriv α (mollify ρ u) x = mollify ρ (partialDeriv α u) x := by
  intro n; induction n with
  | zero =>
    intro α hα u _ x; obtain rfl := eq_zero_of_multiIndexLen_zero hα
    rw [partialDeriv_zero_index,
      show partialDeriv 0 u = u from funext fun y ↦ partialDeriv_zero_index u y]
  | succ n ih =>
    intro α hα u hu x
    rcases exists_split_of_multiIndexLen_succ hα with ⟨i, β, hα_eq, hlenβ⟩
    let ei : Fin d → ℕ := Function.update 0 i 1
    have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (mollify ρ u) :=
      hρ_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        hρ_cd hu.continuous.locallyIntegrable
    rw [hα_eq, partialDeriv_add_index ei β (hm_cd.of_le (by simp)) x,
      show partialDeriv β (mollify ρ u) = mollify ρ (partialDeriv β u) from
        funext fun y ↦ ih β hlenβ (hu.of_le (by exact_mod_cast Nat.le_succ n)) y,
      partialDeriv_single_mollify hρ_cd hρ_cs
        (contDiff_partialDeriv β (by simpa [hlenβ, Nat.add_comm] using hu) le_rfl) i x]
    simp only [mollify_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change ρ y * partialDeriv ei (partialDeriv β u) (x - y) = ρ y * partialDeriv (ei + β) u (x - y)
    rw [← partialDeriv_add_index ei β (by simpa [ei, multiIndexLen_single, hlenβ, Nat.add_comm]
      using hu : ContDiff ℝ ((multiIndexLen ei + multiIndexLen β : ℕ) : WithTop ℕ∞) u) (x - y)]

/-- The Zolotarev semi-norm may be computed over `C^∞`-smooth test functions with bounded
`p`-th partial derivatives. -/
theorem zolotarevESeminorm_eq_iSup_smooth {d p : ℕ}
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasFiniteMomentSM (p : ℝ) s) :
    zolotarevESeminorm p s = ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasBoundedPartialDeriv p u),
      ENNReal.ofReal |signedIntegral s u| := by
  rw [zolotarevESeminorm_def]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_)
    (iSup₂_le fun u ⟨_, hu⟩ ↦ le_iSup₂_of_le u hu le_rfl)
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1)), rOut := 1 / ((n : ℝ) + 1), rIn_pos := by positivity
      rIn_lt_rOut := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith }
  let uSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ mollify ((φ n).normed volume) u
  have hu' := (hasBoundedPartialDeriv_iff p u).mp hu
  have huSeq_mem : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (uSeq n) ∧ HasBoundedPartialDeriv p (uSeq n) :=
    fun n ↦ by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (uSeq n) :=
        (φ n).hasCompactSupport_normed.contDiff_convolution_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
          (φ n).contDiff_normed hu'.1.continuous.locallyIntegrable
      refine ⟨hcd, (hasBoundedPartialDeriv_iff p (uSeq n)).mpr ⟨hcd.of_le (by simp),
        fun α hα x ↦ ?_⟩⟩
      rw [partialDeriv_mollify (φ n).contDiff_normed (φ n).hasCompactSupport_normed p α hα
        (by simpa using hu'.1) x, mollify_eq_integral]
      exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) (φ n).integrable_normed (ae_of_all _ fun y ↦ by
          dsimp only; rw [abs_mul, abs_of_nonneg ((φ n).nonneg_normed y)]
          exact (mul_le_mul_of_nonneg_left (hu'.2 α hα (x - y))
            ((φ n).nonneg_normed y)).trans_eq (mul_one _)))).trans_eq (φ n).integral_normed
  have hpt : ∀ x, Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (u x)) := fun x ↦
    ContDiffBump.convolution_tendsto_right_of_continuous
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0))
      hu'.1.continuous x
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_bound_of_hasBoundedPartialDeriv hu
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ C * (1 + (2 : ℝ) ^ p) * (1 + ‖x‖ ^ p)
  have hbound_le : ∀ n x, ‖uSeq n x‖ ≤ bound x := fun n x ↦ by
    rw [Real.norm_eq_abs]; change |mollify ((φ n).normed volume) u x| ≤ bound x
    rw [mollify_eq_integral]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) ((φ n).integrable_normed.mul_const (bound x))
      (ae_of_all _ fun y ↦ ?_))).trans_eq
      (by rw [integral_mul_const, (φ n).integral_normed, one_mul])
    dsimp only
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (φ n).rOut
    · rw [Metric.mem_ball, dist_zero_right] at hy
      have hy1 : ‖y‖ ≤ 1 := hy.le.trans (div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have hnorm_sub : ‖x - y‖ ^ p ≤ (2 : ℝ) ^ p * (1 + ‖x‖ ^ p) := by
        have h1 : ‖x - y‖ ≤ 2 * max ‖x‖ 1 := by
          have := norm_sub_le x y; have := le_max_left ‖x‖ 1; have := le_max_right ‖x‖ 1; linarith
        refine ((pow_le_pow_left₀ (norm_nonneg _) h1 p).trans_eq (mul_pow _ _ p)).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rcases le_total ‖x‖ 1 with hx | hx
        · rw [max_eq_right hx, one_pow]; linarith [pow_nonneg (norm_nonneg x) p]
        · rw [max_eq_left hx]; linarith
      have hu_le : |u (x - y)| ≤ bound x := by
        have := hC (x - y); have : (0 : ℝ) ≤ ‖x‖ ^ p := pow_nonneg (norm_nonneg x) p
        have : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
        nlinarith [hC_pos]
      rw [abs_mul, abs_of_nonneg ((φ n).nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left hu_le ((φ n).nonneg_normed y)
    · simp [show (φ n).normed volume y = 0 by
        rw [← Function.notMem_support, (φ n).support_normed_eq]; exact hy]
  have hbound_int :
      Integrable bound (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart) :=
    (integrable_one_add_norm_pow ((hasFiniteMomentSM_iff (p : ℝ) s).mp hs)).const_mul _
  have htend : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), Integrable bound μ →
      Tendsto (fun n ↦ ∫ x, uSeq n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := fun μ hμ ↦
    tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (huSeq_mem n).1.continuous.aestronglyMeasurable) hμ
      (fun n ↦ ae_of_all _ (hbound_le n)) (ae_of_all _ hpt)
  exact le_of_tendsto ((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
    (by simpa only [signedIntegral_def] using
      (htend _ hbound_int.left_of_add_measure).sub (htend _ hbound_int.right_of_add_measure)))
    (Eventually.of_forall fun n ↦ le_iSup₂_of_le (uSeq n) (huSeq_mem n) le_rfl)

private theorem signedIntegral_sum {α ι : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (S : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) s.totalVariation) :
    signedIntegral s (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, signedIntegral s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using signedIntegral_zero_fun s
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [signedIntegral_add s (hf a (Finset.mem_insert_self a S))
      (integrable_finsetSum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Lemma 2.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:332-342`, extended-real form):
under `HasFiniteMomentSM p s` and `HasZeroMomentsUpTo p s`, the supremum defining `‖s‖_{ζ_p}`
may be restricted to `C^∞`-smooth functions with vanishing jet `(2.3)` at the origin. -/
theorem lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet {d p : ℕ} (hp : 1 ≤ p)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s) :
    zolotarevESeminorm p s = ⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasZeroJetAtZero p u ∧ HasBoundedPartialDeriv p u),
      ENNReal.ofReal |signedIntegral s u| := by
  rw [zolotarevESeminorm_eq_iSup_smooth hs]
  refine le_antisymm (iSup₂_le fun u ⟨hcd, hu⟩ ↦ ?_)
    (iSup₂_le fun u ⟨hcd, _, hu⟩ ↦ le_iSup₂_of_le u ⟨hcd, hu⟩ le_rfl)
  let uTilde : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - taylorPoly p u x
  have ⟨hzero_tilde, hbpd_tilde⟩ := sub_taylorPoly_spec hp hu
  have hterm_int : ∀ k ∈ Finset.range p, ∀ α ∈ multiIndexSphere d k,
      Integrable (fun x ↦ (multiIndexFact α : ℝ)⁻¹ * partialDeriv α u 0 * multiIndexPow x α)
        s.totalVariation := fun k hk α hα ↦
    (integrable_multiIndexPow_of_hasFiniteMomentSM hs α
      (by rw [mem_multiIndexSphere_iff.mp hα]; exact le_of_lt (Finset.mem_range.mp hk))).const_mul _
  have hP_int : Integrable (taylorPoly p u) s.totalVariation :=
    integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ (hterm_int k hk)
  have hP_zero : signedIntegral s (taylorPoly p u) = 0 := by
    unfold taylorPoly
    rw [signedIntegral_sum s _ _ fun k hk ↦ integrable_finsetSum _ (hterm_int k hk)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [signedIntegral_sum s _ _ (hterm_int k hk)]
    exact Finset.sum_eq_zero fun α hα ↦ by
      rw [signedIntegral_const_mul, (hasZeroMomentsUpTo_iff p s).mp hzm α
        (by rw [mem_multiIndexSphere_iff.mp hα]; have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [← show signedIntegral s uTilde = signedIntegral s u by
    rw [signedIntegral_sub s (integrable_of_hasBoundedPartialDeriv hu hs) hP_int, hP_zero,
      sub_zero]]
  exact le_iSup₂_of_le uTilde ⟨hcd.sub (contDiff_taylorPoly p u), hzero_tilde, hbpd_tilde⟩ le_rfl

/-- **Lemma 2.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:332-342`, real-valued form). -/
theorem lemma_2_1_zolotarevSeminorm_eq_iSup_smooth_zeroJet {d p : ℕ} (hp : 1 ≤ p)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s) :
    zolotarevSeminorm p s = (⨆ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasZeroJetAtZero p u ∧ HasBoundedPartialDeriv p u),
      ENNReal.ofReal |signedIntegral s u|).toReal := by
  rw [zolotarevSeminorm_def, lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet hp hs hzm]

/-! ### Corollary 2.4 and Triangle Inequality -/

/-- **Corollary 2.4** (`Cramer-Wold.for.Zolotarev.distance.4.tex:392-397`, extended-real form):
`‖s‖_{ζ_p} ≤ (p!)⁻¹ d^{p/2} ∫ ‖x‖^p d|s|(x)`. -/
theorem corollary_2_4_zolotarevESeminorm_le {d p : ℕ} (hp : 1 ≤ p)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s) :
    zolotarevESeminorm p s ≤ ENNReal.ofReal
      (((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * ∫ x, ‖x‖ ^ p ∂s.totalVariation) := by
  rw [lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet hp hs hzm]
  refine iSup₂_le fun u ⟨_, h0, hu⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hint_u : Integrable u s.totalVariation := integrable_of_hasBoundedPartialDeriv hu hs
  have hint_pow : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) s.totalVariation := by
    simpa only [Real.rpow_natCast] using (hasFiniteMomentSM_iff (p : ℝ) s).mp hs
  exact ((abs_signedIntegral_le s hint_u).trans (integral_mono hint_u.abs (hint_pow.const_mul _)
    fun x ↦ abs_apply_le_of_zeroJet hu h0 x)).trans_eq (integral_const_mul _ _)

/-- Under `HasFiniteMomentSM p s` and `HasZeroMomentsUpTo p s`, `zolotarevESeminorm p s ≠ ⊤`. -/
theorem zolotarevESeminorm_ne_top {d p : ℕ} (hp : 1 ≤ p)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s) :
    zolotarevESeminorm p s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (corollary_2_4_zolotarevESeminorm_le hp hs hzm)

/-- **Corollary 2.4** (`Cramer-Wold.for.Zolotarev.distance.4.tex:392-397`, real-valued form). -/
theorem corollary_2_4_zolotarevSeminorm_le {d p : ℕ} (hp : 1 ≤ p)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s) :
    zolotarevSeminorm p s ≤
      ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * ∫ x, ‖x‖ ^ p ∂s.totalVariation := by
  rw [zolotarevSeminorm_def]
  have : 0 ≤ ∫ x, ‖x‖ ^ p ∂s.totalVariation := integral_nonneg fun x ↦ pow_nonneg (norm_nonneg x) p
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (corollary_2_4_zolotarevESeminorm_le hp hs hzm)

/-- Additivity of `signedIntegral` in the signed measure argument. -/
theorem signedIntegral_add_measure {α : Type*} [MeasurableSpace α] (s t : SignedMeasure α)
    {u : α → ℝ} (hus : Integrable u s.totalVariation) (hut : Integrable u t.totalVariation) :
    signedIntegral (s + t) u = signedIntegral s u + signedIntegral t u := by
  have heq : s + t =
      (s.toJordanDecomposition.posPart + t.toJordanDecomposition.posPart).toSignedMeasure -
        (s.toJordanDecomposition.negPart + t.toJordanDecomposition.negPart).toSignedMeasure := by
    ext A hA
    simp only [add_apply, sub_apply, Measure.toSignedMeasure_apply, hA, ↓reduceIte, Measure.real,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real s hA,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real t hA]; simp only [Measure.real]; ring
  change Integrable u (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart) at hus
  change Integrable u (t.toJordanDecomposition.posPart + t.toJordanDecomposition.negPart) at hut
  rw [heq, signedIntegral_toSignedMeasure_sub _ _
      (hus.left_of_add_measure.add_measure hut.left_of_add_measure)
      (hus.right_of_add_measure.add_measure hut.right_of_add_measure),
    integral_add_measure hus.left_of_add_measure hut.left_of_add_measure,
    integral_add_measure hus.right_of_add_measure hut.right_of_add_measure,
    signedIntegral_def, signedIntegral_def]; ring

/-- Triangle inequality for the extended-real Zolotarev semi-norm. -/
theorem zolotarevESeminorm_add_le {d p : ℕ} {s t : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (ht : HasFiniteMomentSM (p : ℝ) t) :
    zolotarevESeminorm p (s + t) ≤ zolotarevESeminorm p s + zolotarevESeminorm p t := by
  rw [zolotarevESeminorm_def]; refine iSup₂_le fun u hu ↦ ?_
  rw [signedIntegral_add_measure s t (integrable_of_hasBoundedPartialDeriv hu hs)
    (integrable_of_hasBoundedPartialDeriv hu ht)]
  refine ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))).trans ?_
  rw [zolotarevESeminorm_def p s, zolotarevESeminorm_def p t]
  exact add_le_add (le_iSup₂_of_le u hu le_rfl) (le_iSup₂_of_le u hu le_rfl)

/-- Triangle inequality for the real-valued Zolotarev semi-norm (assuming finiteness of each
summand). -/
theorem zolotarevSeminorm_add_le {d p : ℕ} {s t : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (ht : HasFiniteMomentSM (p : ℝ) t)
    (hs_fin : zolotarevESeminorm p s ≠ ⊤) (ht_fin : zolotarevESeminorm p t ≠ ⊤) :
    zolotarevSeminorm p (s + t) ≤ zolotarevSeminorm p s + zolotarevSeminorm p t := by
  rw [zolotarevSeminorm_def, zolotarevSeminorm_def, zolotarevSeminorm_def,
    ← ENNReal.toReal_add hs_fin ht_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs_fin, ht_fin⟩)
    (zolotarevESeminorm_add_le hs ht)

/-! ### Section 1: Max-Sliced Lower Bound and Dilation Homogeneity -/

private theorem partialDeriv_comp_inner {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    {v : ℝ → ℝ} (hv : ContDiff ℝ (multiIndexLen α) v) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv α (fun y ↦ v (inner ℝ y θ)) x =
      multiIndexPow θ α * iteratedDeriv (multiIndexLen α) v (inner ℝ x θ) := by
  classical
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ θ
  have h1 := congrArg (fun M ↦ M (basisTuple α)) (L.iteratedFDeriv_comp_right hv x (by simp))
  rw [partialDeriv_def, show (fun y ↦ v (inner ℝ y θ)) = v ∘ L from
      funext fun y ↦ by simp [L, real_inner_comm], h1,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    show (fun k ↦ L (basisTuple α k)) = fun k ↦ (θ ((multiIndexList α).get
        (k.cast (multiIndexList_length α).symm))) • (1 : ℝ) from
      funext fun k ↦ by simp [L, basisTuple_def, EuclideanSpace.inner_single_right],
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv,
    show L x = inner ℝ x θ by simp [L, real_inner_comm]]; congr 1
  let g : Fin (multiIndexLen α) → Fin d :=
    fun k ↦ (multiIndexList α).get (k.cast (multiIndexList_length α).symm)
  rw [multiIndexPow_def, ← Finset.prod_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_congr rfl fun k hk ↦ by
    change θ (g k) = θ i; rw [(Finset.mem_filter.mp hk).2]).trans
    (by rw [Finset.prod_const, count_multiIndexList_get α i])

/-- Section 1 lower bound (`Cramer-Wold.for.Zolotarev.distance.4.tex:217-222`, extended-real form):
`sup_{|θ| = 1} ζ_p(μ_θ, ν_θ) ≤ ζ_p(μ, ν)`. -/
theorem maxSlicedZolotarevEDist_le_zolotarevEDist {d p : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ)
    (hν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) ν) :
    maxSlicedZolotarevEDist p μ ν ≤ zolotarevEDist p μ ν := by
  rw [maxSlicedZolotarevEDist_def, zolotarevEDist_def, zolotarevESeminorm_def]
  refine iSup₂_le fun θ hθ ↦ ?_; rw [zolotarevEDist1D_def]; refine iSup₂_le fun v hv ↦ ?_
  have hv' := (hasBoundedDeriv1D_iff p v).mp hv
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v (inner ℝ x θ)
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y θ) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y θ) = innerSL ℝ θ from
      funext fun y ↦ real_inner_comm θ y]
    exact (innerSL ℝ θ).contDiff
  have hu : HasBoundedPartialDeriv p u := (hasBoundedPartialDeriv_iff p u).mpr
    ⟨hv'.1.comp (hlin.of_le (by simp)), fun α hα x ↦ by
      rw [partialDeriv_comp_inner θ α (by simpa [hα] using hv'.1) x, hα, abs_mul]
      exact (mul_le_mul (abs_multiIndexPow_le_one_of_norm_le_one hθ.le α) (hv'.2 _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)⟩
  have hmap : ∀ η : Measure (EuclideanSpace ℝ (Fin d)),
      ∫ t, v t ∂(η.directionalMarginal θ) = ∫ x, u x ∂η := fun η ↦ by
    rw [Measure.directionalMarginal_def]
    exact integral_map hlin.continuous.measurable.aemeasurable hv'.1.continuous.aestronglyMeasurable
  rw [hmap μ, hmap ν, ← signedIntegral_toSignedMeasure_sub μ ν
    (integrable_of_hasBoundedPartialDeriv_measure hu hμ)
    (integrable_of_hasBoundedPartialDeriv_measure hu hν)]
  exact le_iSup₂_of_le u hu le_rfl

/-- Section 1 lower bound (`Cramer-Wold.for.Zolotarev.distance.4.tex:217-222`, real-valued form). -/
theorem maxSlicedZolotarevDist_le_zolotarevDist {d p : ℕ} (hp : 1 ≤ p)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ)
    (hν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) ν)
    (heq : HasEqualMomentsUpTo p μ ν) :
    maxSlicedZolotarevDist p μ ν ≤ zolotarevDist p μ ν := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  have hs_mom : HasFiniteMomentSM (p : ℝ) s := (hasFiniteMomentSM_iff (p : ℝ) s).mpr
    ((hμ.add_measure hν).mono_measure (totalVariation_toSignedMeasure_sub_le μ ν))
  have hs_zm : HasZeroMomentsUpTo p s := (hasZeroMomentsUpTo_iff p s).mpr fun α hα ↦ by
    rw [signedIntegral_toSignedMeasure_sub μ ν
      (integrable_multiIndexPow_of_measure hμ α (by omega))
      (integrable_multiIndexPow_of_measure hν α (by omega)),
      (hasEqualMomentsUpTo_iff p μ ν).mp heq α hα, sub_self]
  rw [maxSlicedZolotarevDist_def, zolotarevDist_def]
  exact ENNReal.toReal_mono
    (by rw [zolotarevEDist_def]; exact zolotarevESeminorm_ne_top hp hs_mom hs_zm)
    (maxSlicedZolotarevEDist_le_zolotarevEDist hμ hν)

private theorem signedIntegral_map_smul {d : ℕ} {b : ℝ} (hb : 0 < b)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) :
    signedIntegral ((μ.map (b • ·)).toSignedMeasure - (ν.map (b • ·)).toSignedMeasure) u =
      signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) (fun x ↦ u (b • x)) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ b • x
  have hf_meas : Measurable f := (continuous_const_smul b).measurable
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  have hmut : (s.toJordanDecomposition.posPart.map f) ⟂ₘ
      (s.toJordanDecomposition.negPart.map f) := by
    obtain ⟨A, hA, hA_pos, hA_neg⟩ := s.toJordanDecomposition.mutuallySingular
    let B : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ b⁻¹ • x) ⁻¹' A
    have hB : MeasurableSet B := (continuous_const_smul b⁻¹).measurable hA
    have hpre : f ⁻¹' B = A := by ext x; simp [B, f, inv_smul_smul₀ hb.ne']
    exact ⟨B, hB, by rw [Measure.map_apply hf_meas hB, hpre]; exact hA_pos,
      by rw [Measure.map_apply hf_meas hB.compl, Set.preimage_compl, hpre]; exact hA_neg⟩
  let j : JordanDecomposition (EuclideanSpace ℝ (Fin d)) :=
    { posPart := s.toJordanDecomposition.posPart.map f
      negPart := s.toJordanDecomposition.negPart.map f
      posPart_finite := inferInstance, negPart_finite := inferInstance, mutuallySingular := hmut }
  have hs_b_eq : (μ.map f).toSignedMeasure - (ν.map f).toSignedMeasure = j.toSignedMeasure := by
    ext A hA
    simp only [j, JordanDecomposition.toSignedMeasure, sub_apply, Measure.toSignedMeasure_apply,
      hA, ↓reduceIte, Measure.real, Measure.map_apply hf_meas hA]
    simpa only [s, sub_apply, Measure.toSignedMeasure_apply, hf_meas hA, ↓reduceIte, Measure.real]
      using SignedMeasure.apply_eq_posPart_real_sub_negPart_real s (hf_meas hA)
  rw [signedIntegral_def, signedIntegral_def, SignedMeasure.toJordanDecomposition_eq hs_b_eq]
  simp only [j, integral_map hf_meas.aemeasurable hu.aestronglyMeasurable, f, s]

private theorem zolotarevEDist_map_smul_le {d p : ℕ} {b : ℝ} (hb : 0 < b)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    zolotarevEDist p (μ.map (b • ·)) (ν.map (b • ·)) ≤
      ENNReal.ofReal (b ^ p) * zolotarevEDist p μ ν := by
  rw [zolotarevEDist_def, zolotarevESeminorm_def, zolotarevEDist_def, zolotarevESeminorm_def]
  refine iSup₂_le fun u hu ↦ ?_
  have hu' := (hasBoundedPartialDeriv_iff p u).mp hu
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (b ^ p)⁻¹ * u (b • x)
  have hw : HasBoundedPartialDeriv p w := (hasBoundedPartialDeriv_iff p w).mpr
    ⟨contDiff_const.mul (hu'.1.comp (contDiff_id.const_smul b)), fun α hα x ↦ by
      have hu_α : ContDiff ℝ (multiIndexLen α) u := by simpa [hα] using hu'.1
      have hcomp : ContDiff ℝ (multiIndexLen α) (fun y ↦ u (b • y)) :=
        hu_α.comp (contDiff_id.const_smul b)
      change |partialDeriv α (fun y ↦ (b ^ p)⁻¹ * u (b • y)) x| ≤ 1
      rw [partialDeriv_const_mul α _ hcomp x,
        partialDeriv_comp_smul α b hu_α x, hα, ← mul_assoc,
        inv_mul_cancel₀ (pow_pos hb p).ne', one_mul]
      exact hu'.2 α hα (b • x)⟩
  rw [signedIntegral_map_smul hb μ ν hu'.1.continuous,
    show (fun x ↦ u (b • x)) = fun x ↦ b ^ p * w x from
      funext fun x ↦ by simp [w, ← mul_assoc, mul_inv_cancel₀ (pow_pos hb p).ne'],
    signedIntegral_const_mul, abs_mul, abs_of_pos (pow_pos hb p),
    ENNReal.ofReal_mul (pow_pos hb p).le]
  gcongr; exact le_iSup₂_of_le w hw le_rfl

private theorem ennreal_mul_pow_eq {p : ℕ} {b : ℝ} (hb : 0 < b) {x y : ℝ≥0∞}
    (h1 : x ≤ ENNReal.ofReal (b ^ p) * y) (h2 : y ≤ ENNReal.ofReal (b⁻¹ ^ p) * x) :
    x = ENNReal.ofReal (b ^ p) * y :=
  le_antisymm h1 <| (show ENNReal.ofReal (b ^ p) * y ≤
      ENNReal.ofReal (b ^ p) * (ENNReal.ofReal (b⁻¹ ^ p) * x) by gcongr).trans_eq <| by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hb p).le, inv_pow,
      mul_inv_cancel₀ (pow_pos hb p).ne', ENNReal.ofReal_one, one_mul]

/-- Dilation homogeneity of the multivariate Zolotarev distance:
`ζ_p(μ^(b), ν^(b)) = b^p ζ_p(μ, ν)` for `b > 0`. -/
theorem zolotarevEDist_map_smul {d p : ℕ} {b : ℝ} (hb : 0 < b)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    zolotarevEDist p (μ.map (b • ·)) (ν.map (b • ·)) =
      ENNReal.ofReal (b ^ p) * zolotarevEDist p μ ν := by
  have hback : ∀ η : Measure (EuclideanSpace ℝ (Fin d)), (η.map (b • ·)).map (b⁻¹ • ·) = η :=
    fun η ↦ by
      rw [Measure.map_map (continuous_const_smul b⁻¹).measurable
          (continuous_const_smul b).measurable,
        show ((b⁻¹ • ·) ∘ (b • ·) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id from
          funext fun x ↦ by simp [inv_smul_smul₀ hb.ne'], Measure.map_id]
  have hinv := zolotarevEDist_map_smul_le (p := p) (inv_pos.mpr hb) (μ.map (b • ·)) (ν.map (b • ·))
  simp only [hback] at hinv; exact ennreal_mul_pow_eq hb (zolotarevEDist_map_smul_le hb μ ν) hinv

private theorem zolotarevEDist1D_map_mul_le (p : ℕ) {b : ℝ} (hb : 0 < b) (μ ν : Measure ℝ) :
    zolotarevEDist1D p (μ.map (b * ·)) (ν.map (b * ·)) ≤
      ENNReal.ofReal (b ^ p) * zolotarevEDist1D p μ ν := by
  have hm : Measurable (fun t : ℝ ↦ b * t) := measurable_const_mul b
  rw [zolotarevEDist1D_def, zolotarevEDist1D_def]; refine iSup₂_le fun v hv ↦ ?_
  have hv' := (hasBoundedDeriv1D_iff p v).mp hv
  let w : ℝ → ℝ := fun t ↦ (b ^ p)⁻¹ * v (b * t)
  have hw : HasBoundedDeriv1D p w := (hasBoundedDeriv1D_iff p w).mpr
    ⟨contDiff_const.mul (hv'.1.comp (contDiff_const.mul contDiff_id)), fun t ↦ by
      rw [show iteratedDeriv p w t = (b ^ p)⁻¹ * iteratedDeriv p (fun s ↦ v (b * s)) t from
          iteratedDeriv_const_mul_field (b ^ p)⁻¹ (fun s ↦ v (b * s)),
        iteratedDeriv_comp_const_mul (by simpa using hv'.1) b,
        ← mul_assoc, inv_mul_cancel₀ (pow_pos hb p).ne', one_mul]
      exact hv'.2 (b * t)⟩
  rw [integral_map hm.aemeasurable hv'.1.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable hv'.1.continuous.aestronglyMeasurable]
  have hfun : ∀ η : Measure ℝ, ∫ t, v (b * t) ∂η = b ^ p * ∫ t, w t ∂η := fun η ↦ by
    rw [show (fun t ↦ v (b * t)) = fun t ↦ b ^ p * w t from
      funext fun t ↦ by simp [w, ← mul_assoc, mul_inv_cancel₀ (pow_pos hb p).ne'],
      integral_const_mul]
  rw [hfun μ, hfun ν, ← mul_sub, abs_mul, abs_of_pos (pow_pos hb p),
    ENNReal.ofReal_mul (pow_pos hb p).le]
  gcongr; exact le_iSup₂_of_le w hw le_rfl

private theorem zolotarevEDist1D_map_mul (p : ℕ) {b : ℝ} (hb : 0 < b) (μ ν : Measure ℝ) :
    zolotarevEDist1D p (μ.map (b * ·)) (ν.map (b * ·)) =
      ENNReal.ofReal (b ^ p) * zolotarevEDist1D p μ ν := by
  have hback : ∀ η : Measure ℝ, (η.map (b * ·)).map (b⁻¹ * ·) = η := fun η ↦ by
    rw [Measure.map_map (measurable_const_mul b⁻¹) (measurable_const_mul b),
      show ((b⁻¹ * ·) ∘ (b * ·) : ℝ → ℝ) = id from
        funext fun t ↦ by simp [← mul_assoc, inv_mul_cancel₀ hb.ne'], Measure.map_id]
  have hinv := zolotarevEDist1D_map_mul_le p (inv_pos.mpr hb) (μ.map (b * ·)) (ν.map (b * ·))
  rw [hback μ, hback ν] at hinv
  exact ennreal_mul_pow_eq hb (zolotarevEDist1D_map_mul_le p hb μ ν) hinv

/-- Dilation homogeneity of the max-sliced Zolotarev distance:
`sup_{|θ|=1} ζ_p((μ^(b))_θ, (ν^(b))_θ) = b^p sup_{|θ|=1} ζ_p(μ_θ, ν_θ)` for `b > 0`. -/
theorem maxSlicedZolotarevEDist_map_smul {d p : ℕ} {b : ℝ} (hb : 0 < b)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    maxSlicedZolotarevEDist p (μ.map (b • ·)) (ν.map (b • ·)) =
      ENNReal.ofReal (b ^ p) * maxSlicedZolotarevEDist p μ ν := by
  have hmarg : ∀ (η : Measure (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)),
      (η.map (b • ·)).directionalMarginal θ = (η.directionalMarginal θ).map (b * ·) := fun η θ ↦ by
    have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x θ) :=
      (continuous_id.inner continuous_const).measurable
    rw [Measure.directionalMarginal_def, Measure.directionalMarginal_def,
      Measure.map_map hinner (continuous_const_smul b).measurable,
      Measure.map_map (measurable_const_mul b) hinner]
    congr 1; funext x; simp [inner_smul_left]
  rw [maxSlicedZolotarevEDist_def, maxSlicedZolotarevEDist_def, ENNReal.mul_iSup]
  refine iSup_congr fun θ ↦ ?_; rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by rw [hmarg μ θ, hmarg ν θ, zolotarevEDist1D_map_mul p hb]

end Papers.arxiv_2506_17745
