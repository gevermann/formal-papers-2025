module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22486.Defs
public import Papers.arxiv_2507_22486.PatienceLIS
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Warm-up Algorithm: Greedy LDS Peeling (`alg:warmup`, Section 3)

Formalizes Section 3 (`sec:Warm-up`, `main.tex:314-560`) of Boneh, Golan, and Kraus,
*Deterministic Longest Common Subsequence Approximation in Near-Linear Time*
(`arXiv:2507.22486`).

## Main definitions

* `IsTwoApproxLDS`: specification of any deterministic `2`-approximation subroutine
  `ALDS_π(x)` for `LDS_π(x)`.
* `peelState`, `peelSeq`, `peelD`, `peelLoop`, `peelTrace`: Greedy LDS peeling loop
  (`main.tex:363-367`) and its iteration states `x^i`, peeled sequences `π^i`, and surviving
  decreasing subsequences `D_i`.
* `approxLCSWith`, `approxLCS`: Algorithm 1 (`Approx-LCS(x, y)`, `alg:warmup`), parameterized
  over any `2`-approx LDS subroutine and instantiated unconditionally with `patienceLDSBy`.

## Main results

* `isTwoApproxLDS_patienceLDSBy`: `patienceLDSBy` unconditionally satisfies `IsTwoApproxLDS`.
* `approxLCSWith_sublist_left`, `approxLCSWith_sublist_right`: correctness of `Approx-LCS`.
* `peelTrace_pairwise_disjoint`, `sum_project_peelTrace_left`, `sum_project_peelTrace_right`:
  disjoint-symbol invariants underlying the `Õ(n)` running-time analysis (`main.tex:405-406`).
* `exists_good_iteration_warmup`: Claim `lem:notbadexists` (`main.tex:531-560`), proved with
  exact arithmetic-progression summation.
* `approxLCSWith_approx`, `approxLCS_approx`: `4 n^{4/5}`-approximation guarantee of
  Algorithm 1 (`main.tex:482-529`).
-/

public section

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean.EditDistance
open scoped List

section PickLonger

variable {α : Type*}

/-- Pick the longer of two candidate sequences (`L ←_max L'`, `main.tex:338`). -/
@[expose] def pickLonger (a b : List α) : List α :=
  if a.length < b.length then b else a

theorem pickLonger_sublist {a b x : List α} (ha : a <+ x) (hb : b <+ x) :
    pickLonger a b <+ x := by
  unfold pickLonger
  split_ifs <;> assumption

theorem le_length_pickLonger_left (a b : List α) : a.length ≤ (pickLonger a b).length := by
  unfold pickLonger
  split_ifs <;> omega

theorem le_length_pickLonger_right (a b : List α) : b.length ≤ (pickLonger a b).length := by
  unfold pickLonger
  split_ifs <;> omega

/-- Length of `pickLonger a b` equals `max a.length b.length`. -/
theorem length_pickLonger (a b : List α) : (pickLonger a b).length = max a.length b.length := by
  unfold pickLonger
  split_ifs <;> omega

end PickLonger

section Peeling

variable {α : Type*} [DecidableEq α]

/-- Specification of a `2`-approximation subroutine `ALDS_π` (`main.tex:339`): on every
sequence `x`, `alds x` is a `<_π`-decreasing subsequence of `x` (over symbols of `π`)
satisfying `2 * |alds x| ≥ |LDS_π(x)|`. -/
@[expose] def IsTwoApproxLDS (π : List α) (alds : List α → List α) : Prop :=
  ∀ x : List α,
    alds x <+ x ∧
    (∀ a ∈ alds x, a ∈ π) ∧
    (alds x).Pairwise (fun a b => orderBy π b a) ∧
    ldsLengthBy π x ≤ 2 * (alds x).length

/-- Exact patience-sorting `LDS_π` is unconditionally a `2`-approximation of `LDS_π`. -/
theorem isTwoApproxLDS_patienceLDSBy (π : List α) : IsTwoApproxLDS π (patienceLDSBy π) := by
  intro x
  obtain ⟨hsub, hpw, hlen⟩ := patienceLDSBy_spec π x
  refine ⟨hsub.trans (project_sublist x π.toFinset), fun a ha => ?_, hpw, by omega⟩
  exact List.mem_toFinset.mp (mem_project.mp (hsub.subset ha)).2

/-- Sequence `x^i` at the beginning of iteration `i` of the Greedy LDS peeling loop
(`main.tex:525`). -/
def peelState (alds : List α → List α) (x : List α) : ℕ → List α
  | 0 => x
  | i + 1 => exclude (peelState alds x i) (alds (peelState alds x i)).toFinset

/-- Peeled `<_π`-decreasing sequence `π^i` chosen in iteration `i` (`main.tex:525`). -/
def peelSeq (alds : List α → List α) (x : List α) (i : ℕ) : List α :=
  alds (peelState alds x i)

/-- Surviving decreasing subsequence `D_i = Exclude(D, ⋃_{j < i} π^j)` (`main.tex:537`). -/
def peelD (alds : List α → List α) (x D : List α) : ℕ → List α
  | 0 => D
  | i + 1 => exclude (peelD alds x D i) (peelSeq alds x i).toFinset

@[simp] theorem peelState_zero (alds : List α → List α) (x : List α) :
    peelState alds x 0 = x := by rfl

@[simp] theorem peelState_succ (alds : List α → List α) (x : List α) (i : ℕ) :
    peelState alds x (i + 1) =
      exclude (peelState alds x i) (peelSeq alds x i).toFinset := by rfl

@[simp] theorem peelD_zero (alds : List α → List α) (x D : List α) :
    peelD alds x D 0 = D := by rfl

@[simp] theorem peelD_succ (alds : List α → List α) (x D : List α) (i : ℕ) :
    peelD alds x D (i + 1) =
      exclude (peelD alds x D i) (peelSeq alds x i).toFinset := by rfl

theorem peelState_sublist (alds : List α → List α) (x : List α) (i : ℕ) :
    peelState alds x i <+ x := by
  induction i with
  | zero => exact List.Sublist.refl x
  | succ i ih => exact (exclude_sublist _ _).trans ih

theorem peelD_sublist_base (alds : List α → List α) (x D : List α) (i : ℕ) :
    peelD alds x D i <+ D := by
  induction i with
  | zero => exact List.Sublist.refl D
  | succ i ih => exact (exclude_sublist _ _).trans ih

theorem peelD_sublist_peelState (alds : List α → List α) {x D : List α}
    (hDx : D <+ x) (i : ℕ) : peelD alds x D i <+ peelState alds x i := by
  induction i with
  | zero => exact hDx
  | succ i ih => exact exclude_sublist_of_sublist ih _

/-- If every symbol occurring in `x` occurs at least `f` times in `x`, the same invariant
persists across all peeling iterations `x^i`. -/
theorem forall_le_count_peelState (alds : List α → List α) {x : List α} {f : ℕ}
    (hcnt : ∀ σ ∈ x, f ≤ x.count σ) (i : ℕ) :
    ∀ σ ∈ peelState alds x i, f ≤ (peelState alds x i).count σ := by
  induction i with
  | zero => exact hcnt
  | succ i ih =>
    intro σ hσ
    obtain ⟨hmem, hnot⟩ := mem_exclude.mp hσ
    simp only [peelState_succ, count_exclude, peelSeq, hnot, ↓reduceIte]
    exact ih σ hmem

/-- Key single-step bound on `|D_i| - |D_{i+1}|` (`main.tex:542-547, 687-692`):
removing `π^i` removes at most `ℓ_i = |LIS_{π^i}(y)|` elements from `D_i`. -/
theorem peelD_length_step {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x y D : List α}
    (hDy : D <+ y) (hDdec : D.Pairwise (fun a b => orderBy π b a)) (i : ℕ) :
    (peelD alds x D i).length ≤
      (peelD alds x D (i + 1)).length + lisLengthBy (peelSeq alds x i) y := by
  set Di := peelD alds x D i
  set πi := peelSeq alds x i
  set τi := project Di πi.toFinset
  have hlen : τi.length + (peelD alds x D (i + 1)).length = Di.length :=
    length_project_add_length_exclude Di πi.toFinset
  have hτ_sub_y : τi <+ project y πi.toFinset :=
    project_sublist_of_sublist ((peelD_sublist_base alds x D i).trans hDy) πi.toFinset
  have hπi_dec : πi.Pairwise (fun a b => orderBy π b a) := (halds (peelState alds x i)).2.2.1
  have hτ_dec : τi.Pairwise (fun a b => orderBy π b a) :=
    hDdec.sublist ((project_sublist Di πi.toFinset).trans (peelD_sublist_base alds x D i))
  have hτ_inc : τi.Pairwise (orderBy πi) :=
    hτ_dec.imp_of_mem fun {a b} ha hb hord =>
      (orderBy_subseq_rev_iff hπi_dec
        (List.mem_toFinset.mp (mem_project.mp ha).2)
        (List.mem_toFinset.mp (mem_project.mp hb).2)).mpr hord
  have hτ_le : τi.length ≤ lisLengthBy πi y := by
    rw [lisLengthBy_eq]
    exact length_le_lisLength hτ_sub_y hτ_inc
  omega

/-- Inductive lower bound on `|D_k|` when the first `k` iterations are all bad
(`ℓ_j < B` for `j < k`). -/
theorem peelD_length_lower {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x y D : List α}
    (hDy : D <+ y) (hDdec : D.Pairwise (fun a b => orderBy π b a))
    {B : ℝ} (k : ℕ) (hbad : ∀ j < k, (lisLengthBy (peelSeq alds x j) y : ℝ) < B) :
    (D.length : ℝ) - (k : ℝ) * B ≤ ((peelD alds x D k).length : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih fun j hj => hbad j (Nat.lt_succ_of_lt hj)
    have hstep : ((peelD alds x D k).length : ℝ) ≤
        ((peelD alds x D (k + 1)).length : ℝ) +
          (lisLengthBy (peelSeq alds x k) y : ℝ) := by
      exact_mod_cast peelD_length_step halds hDy hDdec k
    have hkbad := hbad k (Nat.lt_succ_self k)
    push_cast
    linarith

/-- Single-step shrinkage of `|x^i|` (`main.tex:552, 697`): if every symbol in `x` occurs at
least `f` times, then `2 |x^{i+1}| + f |D_i| ≤ 2 |x^i|`. -/
theorem peelState_length_step {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x D : List α} {f : ℕ}
    (hDx : D <+ x) (hDmem : ∀ a ∈ D, a ∈ π)
    (hDdec : D.Pairwise (fun a b => orderBy π b a))
    (hcnt : ∀ σ ∈ x, f ≤ x.count σ) (i : ℕ) :
    2 * (peelState alds x (i + 1)).length + (peelD alds x D i).length * f ≤
      2 * (peelState alds x i).length := by
  set xi := peelState alds x i
  set πi := peelSeq alds x i
  set Di := peelD alds x D i
  have hspec := halds xi
  have hπi_sub : πi <+ xi := hspec.1
  have hπi_nodup : πi.Nodup := nodup_of_pairwise_rev_orderBy hspec.2.2.1
  have hDi_sub_proj : Di <+ project xi π.toFinset := by
    have h1 := project_sublist_of_sublist (peelD_sublist_peelState alds hDx i) π.toFinset
    have h2 : project Di π.toFinset = Di := project_eq_self_of_subset fun a ha =>
      List.mem_toFinset.mpr (hDmem a ((peelD_sublist_base alds x D i).subset ha))
    rwa [h2] at h1
  have hDi_dec : Di.Pairwise (fun a b => orderBy π b a) :=
    hDdec.sublist (peelD_sublist_base alds x D i)
  have hDi_le_lds : Di.length ≤ ldsLengthBy π xi := by
    rw [ldsLengthBy_eq]
    exact length_le_ldsLength hDi_sub_proj hDi_dec
  have hDi_le_2π : Di.length ≤ 2 * πi.length := hDi_le_lds.trans hspec.2.2.2
  have hcnt_i := forall_le_count_peelState alds hcnt i
  have hproj_ge : πi.length * f ≤ (project xi πi.toFinset).length :=
    mul_le_length_project_of_forall_le_count hπi_nodup fun σ hσ => hcnt_i σ (hπi_sub.subset hσ)
  have hsum := length_project_add_length_exclude xi πi.toFinset
  have hmul : Di.length * f ≤ 2 * (πi.length * f) := by
    calc
      Di.length * f ≤ (2 * πi.length) * f := Nat.mul_le_mul_right f hDi_le_2π
      _ = 2 * (πi.length * f) := Nat.mul_assoc 2 πi.length f
  change 2 * (exclude xi πi.toFinset).length + Di.length * f ≤ 2 * xi.length
  omega

/-- Telescoping bound on `|x^k|` over `k` peeling iterations. -/
theorem peelState_length_sum_bound {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x D : List α} {f : ℕ}
    (hDx : D <+ x) (hDmem : ∀ a ∈ D, a ∈ π)
    (hDdec : D.Pairwise (fun a b => orderBy π b a))
    (hcnt : ∀ σ ∈ x, f ≤ x.count σ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((peelD alds x D j).length : ℝ)) * (f : ℝ) / 2 +
      ((peelState alds x k).length : ℝ) ≤ (x.length : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, add_div]
    have hstep : 2 * ((peelState alds x (k + 1)).length : ℝ) +
        ((peelD alds x D k).length : ℝ) * (f : ℝ) ≤
        2 * ((peelState alds x k).length : ℝ) := by
      exact_mod_cast peelState_length_step halds hDx hDmem hDdec hcnt k
    linarith

/-! ### Executable Greedy LDS peeling loop and trace -/

/-- Part 3 of Algorithm 1 (`main.tex:363-367`): iteratively peel `π' ← alds x`, update
`best ←_max LIS_{π'}(y)`, and exclude all occurrences of `π'` from `x`. -/
def peelLoop (alds : List α → List α) (y : List α) : List α → List α → List α
  | x, best =>
    let π' := alds x
    let xNext := exclude x π'.toFinset
    if _h : xNext.length < x.length then
      let best' := pickLonger best (patienceLISBy π' y)
      peelLoop alds y xNext best'
    else
      best
termination_by x => x.length

/-- Record the finite list `[π^0, π^1, ...]` of peeled sequences produced by the while loop. -/
def peelTrace (alds : List α → List α) : List α → List (List α)
  | x =>
    let π' := alds x
    let xNext := exclude x π'.toFinset
    if _h : xNext.length < x.length then
      π' :: peelTrace alds xNext
    else
      []
termination_by x => x.length

private theorem exclude_length_lt_of_twoApprox {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x : List α}
    (hsub : ∀ a ∈ x, a ∈ π) (hne : x ≠ []) :
    (exclude x (alds x).toFinset).length < x.length := by
  cases hx : x with
  | nil => exact absurd hx hne
  | cons a rest =>
    have hlds := one_le_ldsLengthBy_of_mem (x := a :: rest) (a := a) List.mem_cons_self
      (hsub a (hx ▸ List.mem_cons_self))
    have hspec := halds (a :: rest)
    have hlen_pos : 0 < (alds (a :: rest)).length := by omega
    cases hp : alds (a :: rest) with
    | nil => rw [hp, List.length_nil] at hlen_pos; omega
    | cons b bs =>
      have hb_x : b ∈ a :: rest := hspec.1.subset (hp ▸ List.mem_cons_self)
      have hb_proj : b ∈ project (a :: rest) (b :: bs).toFinset :=
        mem_project.mpr ⟨hb_x, List.mem_toFinset.mpr List.mem_cons_self⟩
      have hproj_pos : 0 < (project (a :: rest) (b :: bs).toFinset).length :=
        List.length_pos_of_mem hb_proj
      have hsum := length_project_add_length_exclude (a :: rest) (b :: bs).toFinset
      omega

private theorem peelLoop_sublist_of_sublist {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) {x₀ y : List α} :
    ∀ x best, x <+ x₀ → best <+ x₀ → best <+ y →
      peelLoop alds y x best <+ x₀ ∧ peelLoop alds y x best <+ y := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro best hx hbx hby
    unfold peelLoop
    dsimp only
    split_ifs with hlt
    · set π' := alds x
      set xNext := exclude x π'.toFinset
      have hπ'_sub : π' <+ x₀ := (halds x).1.trans hx
      have hπ'_nd : π'.Nodup := nodup_of_pairwise_rev_orderBy (halds x).2.2.1
      obtain ⟨hlis_sub, hlis_pw, _⟩ := patienceLISBy_spec π' y
      have hlis_mem : ∀ a ∈ patienceLISBy π' y, a ∈ π' := fun a ha =>
        List.mem_toFinset.mp (mem_project.mp (hlis_sub.subset ha)).2
      have hlis_sub_x₀ : patienceLISBy π' y <+ x₀ :=
        (sublist_of_pairwise_orderBy hπ'_nd hlis_mem hlis_pw).trans hπ'_sub
      have hlis_sub_y : patienceLISBy π' y <+ y :=
        hlis_sub.trans (project_sublist y π'.toFinset)
      exact ih xNext.length (hn ▸ hlt) xNext rfl (pickLonger best (patienceLISBy π' y))
        ((exclude_sublist x π'.toFinset).trans hx)
        (pickLonger_sublist hbx hlis_sub_x₀)
        (pickLonger_sublist hby hlis_sub_y)
    · exact ⟨hbx, hby⟩

/-- `peelLoop` terminates immediately on the empty sequence. -/
theorem peelLoop_nil (alds : List α → List α) (y best : List α) :
    peelLoop alds y [] best = best := by
  unfold peelLoop
  simp

/-- Single unfolding step of `peelLoop` when excluding `alds x` strictly shortens `x`. -/
theorem peelLoop_step (alds : List α → List α) {y x best : List α}
    (hlt : (exclude x (alds x).toFinset).length < x.length) :
    peelLoop alds y x best =
      peelLoop alds y (exclude x (alds x).toFinset)
        (pickLonger best (patienceLISBy (alds x) y)) := by
  conv_lhs => unfold peelLoop
  dsimp only
  simp [hlt]

/-- Monotonicity of `(peelLoop alds y x best).length` in the initial accumulator length. -/
theorem peelLoop_length_mono_best (alds : List α → List α) (y : List α) :
    ∀ (x b₁ b₂ : List α), b₁.length ≤ b₂.length →
      (peelLoop alds y x b₁).length ≤ (peelLoop alds y x b₂).length := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro b₁ b₂ hle
    unfold peelLoop
    dsimp only
    split_ifs with hlt
    · refine ih _ (hn ▸ hlt) _ rfl _ _ ?_
      unfold pickLonger
      split_ifs <;> omega
    · exact hle

/-- Congruence of `peelLoop` when two LDS subroutines agree on all lists of length `≤ |x|`. -/
theorem peelLoop_congr_alds_of_le {alds₁ alds₂ : List α → List α} (y : List α) :
    ∀ (x best : List α), (∀ z : List α, z.length ≤ x.length → alds₁ z = alds₂ z) →
      peelLoop alds₁ y x best = peelLoop alds₂ y x best := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro best hcongr
    have heq : alds₁ x = alds₂ x := hcongr x (hn ▸ le_rfl)
    unfold peelLoop
    dsimp only
    rw [heq]
    split_ifs with hlt
    · refine ih _ (hn ▸ hlt) _ rfl _ fun z hz => hcongr z (hz.trans (le_of_lt (hn ▸ hlt)))
    · rfl

/-- `peelLoop` never returns a subsequence shorter than its initial accumulator `best`. -/
theorem le_length_peelLoop_init (alds : List α → List α) (y : List α) :
    ∀ x best, best.length ≤ (peelLoop alds y x best).length := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro best
    unfold peelLoop
    dsimp only
    split_ifs with hlt
    · exact (le_length_pickLonger_left best _).trans
        (ih _ (hn ▸ hlt) _ rfl _)
    · exact le_rfl

/-- Every iteration `i` where `x^i ≠ []` contributes its candidate `|LIS_{π^i}(y)|` to the
maximum returned by `peelLoop`. -/
theorem lisLengthBy_peelSeq_le_peelLoop {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) (y : List α) :
    ∀ i x best, (∀ a ∈ x, a ∈ π) → peelState alds x i ≠ [] →
      lisLengthBy (peelSeq alds x i) y ≤ (peelLoop alds y x best).length := by
  intro i
  induction i with
  | zero =>
    intro x best hsub hne
    have hlt := exclude_length_lt_of_twoApprox halds hsub hne
    unfold peelLoop
    simp only [hlt, ↓reduceDIte]
    have hlen := (patienceLISBy_spec (alds x) y).2.2
    calc
      lisLengthBy (peelSeq alds x 0) y = (patienceLISBy (alds x) y).length := hlen.symm
      _ ≤ (pickLonger best (patienceLISBy (alds x) y)).length := le_length_pickLonger_right _ _
      _ ≤ (peelLoop alds y (exclude x (alds x).toFinset)
            (pickLonger best (patienceLISBy (alds x) y))).length :=
          le_length_peelLoop_init alds y _ _
  | succ i ih =>
    intro x best hsub hne
    have hx_ne : x ≠ [] := by
      rintro rfl
      have h0 : peelState alds [] (i + 1) = [] := by
        have hsub0 := peelState_sublist alds [] (i + 1)
        exact List.sublist_nil.mp hsub0
      exact hne h0
    have hlt := exclude_length_lt_of_twoApprox halds hsub hx_ne
    unfold peelLoop
    simp only [hlt, ↓reduceDIte]
    have hsub' : ∀ a ∈ exclude x (alds x).toFinset, a ∈ π := fun a ha =>
      hsub a ((exclude_sublist x _).subset ha)
    have hst : peelState alds (exclude x (alds x).toFinset) i = peelState alds x (i + 1) := by
      clear hne ih hlt hsub'
      induction i with
      | zero => rfl
      | succ j ihj => simp [peelState, ihj]
    have hseq : peelSeq alds (exclude x (alds x).toFinset) i = peelSeq alds x (i + 1) := by
      unfold peelSeq; rw [hst]
    rw [← hseq]
    exact ih (exclude x (alds x).toFinset) (pickLonger best (patienceLISBy (alds x) y))
      hsub' (hst.symm ▸ hne)

/-- Disjointness and total-size invariants of `peelTrace` (`main.tex:405-406`):
the symbols peeled in distinct iterations are pairwise disjoint, every peeled sequence is
nonempty and repetition-free, and the total projected symbol occurrences in `x` and `y`
across all iterations are bounded by `|x|` and `|y|` respectively. -/
theorem peelTrace_disjoint_and_bounds {π : List α} {alds : List α → List α}
    (halds : IsTwoApproxLDS π alds) :
    ∀ x : List α,
      (∀ a ∈ x, a ∈ π) →
      (peelTrace alds x).Pairwise (fun a b => Disjoint a.toFinset b.toFinset) ∧
      (∀ τ ∈ peelTrace alds x, τ.Nodup ∧ 1 ≤ τ.length ∧ τ.toFinset ⊆ x.toFinset) ∧
      ((peelTrace alds x).map fun τ => (project x τ.toFinset).length).sum = x.length ∧
      ∀ y : List α,
        ((peelTrace alds x).map fun τ => (project y τ.toFinset).length).sum ≤ y.length := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hsub
    unfold peelTrace
    dsimp only
    split_ifs with hlt
    · set π' := alds x
      set xNext := exclude x π'.toFinset
      have hsub' : ∀ a ∈ xNext, a ∈ π := fun a ha => hsub a ((exclude_sublist x _).subset ha)
      obtain ⟨hpw, hprops, hsumx, hsumy⟩ := ih xNext.length (hn ▸ hlt) xNext rfl hsub'
      have hπ'_sub : π' <+ x := (halds x).1
      have hπ'_nd : π'.Nodup := nodup_of_pairwise_rev_orderBy (halds x).2.2.1
      have hπ'_pos : 1 ≤ π'.length := by
        cases hπ' : π' with
        | nil =>
          have hxeq : xNext = x := by simp [xNext, hπ', exclude_empty]
          rw [hxeq] at hlt
          exact absurd hlt (lt_irrefl _)
        | cons _ _ => simp
      have hdisj_head : ∀ τ ∈ peelTrace alds xNext, Disjoint π'.toFinset τ.toFinset := by
        intro τ hτ
        have hτ_sub : τ.toFinset ⊆ xNext.toFinset := (hprops τ hτ).2.2
        rw [Finset.disjoint_left]
        intro a ha haτ
        have haNext : a ∈ xNext := List.mem_toFinset.mp (hτ_sub haτ)
        exact (mem_exclude.mp haNext).2 ha
      have hproj_eq_x : ∀ τ ∈ peelTrace alds xNext,
          (project x τ.toFinset).length = (project xNext τ.toFinset).length := by
        intro τ hτ
        rw [project_exclude_of_disjoint x (hdisj_head τ hτ)]
      refine ⟨List.pairwise_cons.mpr ⟨hdisj_head, hpw⟩, ?_, ?_, ?_⟩
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact ⟨hπ'_nd, hπ'_pos, fun a ha =>
            List.mem_toFinset.mpr (hπ'_sub.subset (List.mem_toFinset.mp ha))⟩
        · obtain ⟨h1, h2, h3⟩ := hprops τ hτ
          exact ⟨h1, h2, h3.trans fun a ha =>
            List.mem_toFinset.mpr ((exclude_sublist x _).subset (List.mem_toFinset.mp ha))⟩
      · simp only [List.map_cons, List.sum_cons]
        have hmap_eq : ((peelTrace alds xNext).map fun τ => (project x τ.toFinset).length) =
            (peelTrace alds xNext).map fun τ => (project xNext τ.toFinset).length :=
          List.map_congr_left hproj_eq_x
        rw [hmap_eq, hsumx, ← hn]
        exact length_project_add_length_exclude x π'.toFinset
      · intro y
        simp only [List.map_cons, List.sum_cons]
        have hmap_eq : ((peelTrace alds xNext).map fun τ => (project y τ.toFinset).length) =
            (peelTrace alds xNext).map fun τ =>
              (project (exclude y π'.toFinset) τ.toFinset).length := by
          refine List.map_congr_left fun τ hτ => ?_
          rw [project_exclude_of_disjoint y (hdisj_head τ hτ)]
        rw [hmap_eq]
        have hy_rest := hsumy (exclude y π'.toFinset)
        have hysum := length_project_add_length_exclude y π'.toFinset
        omega
    · have hx_nil : x = [] := by
        by_contra hne
        exact hlt (exclude_length_lt_of_twoApprox halds hsub hne)
      subst hx_nil
      exact ⟨List.Pairwise.nil, (fun _ h => nomatch h), by rw [← hn]; rfl,
        fun _ => Nat.zero_le _⟩

/-! ### Algorithm 1 (`alg:warmup`: `Approx-LCS(x, y)`) -/

/-- Algorithm 1 (`Approx-LCS(x, y)`, `alg:warmup`, `main.tex:350-370`) parameterized by any
`2`-approximation LDS subroutine `alds π`. -/
def approxLCSWith (alds : List α → List α → List α) (x y : List α) : List α :=
  let c1 := bestMatch x y
  let π := rf x
  let c2 := pickLonger c1 (patienceLISBy π y)
  peelLoop (alds π) y x c2

/-- Concrete unconditional Algorithm 1 (`Approx-LCS(x, y)`) instantiated with exact
patience-sorting `LDS`. -/
def approxLCS (x y : List α) : List α :=
  approxLCSWith patienceLDSBy x y

/-- Correctness of `approxLCSWith` (`main.tex:409-414`): the output is a common subsequence
of `x` and `y`. -/
theorem approxLCSWith_correct {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) (x y : List α) :
    approxLCSWith alds x y <+ x ∧ approxLCSWith alds x y <+ y := by
  unfold approxLCSWith
  set π := rf x
  obtain ⟨hlis_sub, hlis_pw, _⟩ := patienceLISBy_spec π y
  have hlis_mem : ∀ a ∈ patienceLISBy π y, a ∈ π := fun a ha =>
    List.mem_toFinset.mp (mem_project.mp (hlis_sub.subset ha)).2
  have hlis_x : patienceLISBy π y <+ x :=
    (sublist_of_pairwise_orderBy (nodup_rf x) hlis_mem hlis_pw).trans (rf_sublist x)
  have hlis_y : patienceLISBy π y <+ y :=
    hlis_sub.trans (project_sublist y π.toFinset)
  exact peelLoop_sublist_of_sublist (halds π) x
    (pickLonger (bestMatch x y) (patienceLISBy π y))
    (List.Sublist.refl x)
    (pickLonger_sublist (bestMatch_sublist_left x y) hlis_x)
    (pickLonger_sublist (bestMatch_sublist_right x y) hlis_y)

/-- Correctness of the concrete unconditional `approxLCS` algorithm. -/
theorem approxLCS_correct (x y : List α) :
    approxLCS x y <+ x ∧ approxLCS x y <+ y :=
  approxLCSWith_correct isTwoApproxLDS_patienceLDSBy x y

/-- Characterization of `approxLCSWith` as `peelLoop` seeded with `bestMatch` and `LIS_{RF(x)}`. -/
theorem approxLCSWith_eq_peelLoop (alds : List α → List α → List α) (x y : List α) :
    approxLCSWith alds x y =
      peelLoop (alds (rf x)) y x (pickLonger (bestMatch x y) (patienceLISBy (rf x) y)) := by rfl

/-- `approxLCSWith` returns a subsequence at least as long as `bestMatch x y`. -/
theorem length_bestMatch_le_approxLCSWith (alds : List α → List α → List α) (x y : List α) :
    (bestMatch x y).length ≤ (approxLCSWith alds x y).length := by
  unfold approxLCSWith
  exact (le_length_pickLonger_left _ _).trans (le_length_peelLoop_init _ _ _ _)

/-- `approxLCSWith` returns a subsequence at least as long as `|LIS_{RF(x)}(y)|`. -/
theorem lisLengthBy_le_approxLCSWith (alds : List α → List α → List α) (x y : List α) :
    lisLengthBy (rf x) y ≤ (approxLCSWith alds x y).length := by
  unfold approxLCSWith
  rw [← (patienceLISBy_spec (rf x) y).2.2]
  exact (le_length_pickLonger_right _ _).trans (le_length_peelLoop_init _ _ _ _)

/-- Every nonempty peeling iteration `i` contributes its `|LIS_{π^i}(y)|` to `approxLCSWith`. -/
theorem lisLengthBy_peelSeq_le_approxLCSWith {alds : List α → List α → List α} {x : List α}
    (halds : IsTwoApproxLDS (rf x) (alds (rf x))) (y : List α) {i : ℕ}
    (hne : peelState (alds (rf x)) x i ≠ []) :
    lisLengthBy (peelSeq (alds (rf x)) x i) y ≤ (approxLCSWith alds x y).length := by
  unfold approxLCSWith
  exact lisLengthBy_peelSeq_le_peelLoop halds y i x _ (fun _ ha => mem_rf.mpr ha) hne

/-! ### Claim `lem:notbadexists` and Warm-up `4 n^{4/5}`-Approximation Ratio -/

/-- **Claim `lem:notbadexists` (`main.tex:531-560`)**: under the standing assumptions of
Section 3 (`|L| = n^{4/5 + t}` with `0 < t ≤ 1/5`, `|BestMatch(x, y)| < n^t`, and
`|LIS_π(RF(L))| < n^t`), there exists an iteration `i` of the peeling loop with `x^i ≠ []`
and `|LIS_{π^i}(y)| ≥ n^t / 4`. -/
theorem exists_good_iteration_warmup {alds : List α → List α}
    {x y : List α} (halds : IsTwoApproxLDS (rf x) alds)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 5)
    (hL_eq : (lcsLength x y : ℝ) = ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5 + t))
    (hbm : ((bestMatch x y).length : ℝ) < ((x.length + y.length : ℕ) : ℝ) ^ t)
    (hlis : (lisLengthBy (rf x) (rf (lcs x y)) : ℝ) <
      ((x.length + y.length : ℕ) : ℝ) ^ t) :
    ∃ i : ℕ, peelState alds x i ≠ [] ∧
      ((x.length + y.length : ℕ) : ℝ) ^ t / 4 ≤
        (lisLengthBy (peelSeq alds x i) y : ℝ) := by
  set n : ℕ := x.length + y.length
  set L := lcs x y
  obtain ⟨hLx, hLy, hLlen⟩ := lcs_spec x y
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hbm_nonneg : (0 : ℝ) ≤ ((bestMatch x y).length : ℝ) := Nat.cast_nonneg _
    have hzero : ((n : ℝ) ^ t) = 0 := by
      rw [hn0, Nat.cast_zero, Real.zero_rpow (ne_of_gt ht_pos)]
    linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hnt_pos : (0 : ℝ) < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn_real_pos t
  have hL_pos : 0 < L.length := by
    rw [hLlen]
    have hpos : (0 : ℝ) < (lcsLength x y : ℝ) :=
      hL_eq ▸ Real.rpow_pos_of_pos hn_real_pos _
    exact_mod_cast hpos
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos hL_pos
  -- Step 1: `|RF(L)| > n^{4/5}`
  have hrfL_gt : (n : ℝ) ^ ((4 : ℝ) / 5) < ((rf L).length : ℝ) := by
    have hcnt : ∀ σ ∈ L, (L.count σ : ℝ) < (n : ℝ) ^ t := fun σ _ =>
      lt_of_le_of_lt (by exact_mod_cast count_le_length_bestMatch_of_sublist hLx hLy σ) hbm
    have hlt := length_lt_mul_rf_of_forall_count_lt hL_ne hcnt
    rw [hLlen, hL_eq, Real.rpow_add hn_real_pos] at hlt
    exact lt_of_mul_lt_mul_right hlt (le_of_lt hnt_pos)
  -- Step 2: By Erdős–Szekeres, `|LDS_π(RF(L))| > n^{4/5 - t}`
  have hrfL_sub_π : ∀ a ∈ rf L, a ∈ rf x := fun a ha =>
    mem_rf.mpr (hLx.subset (mem_rf.mp ha))
  have hes : ((rf L).length : ℝ) ≤
      (lisLengthBy (rf x) (rf L) : ℝ) * (ldsLengthBy (rf x) (rf L) : ℝ) := by
    exact_mod_cast erdos_szekeres_orderBy (nodup_rf L) hrfL_sub_π
  have hlds_pos : (0 : ℝ) < (ldsLengthBy (rf x) (rf L) : ℝ) := by
    have hrfL_pos : (0 : ℝ) < ((rf L).length : ℝ) :=
      lt_trans (Real.rpow_pos_of_pos hn_real_pos _) hrfL_gt
    by_contra hle
    push Not at hle
    have h0 : (ldsLengthBy (rf x) (rf L) : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hes
    linarith
  have hD_gt : (n : ℝ) ^ ((4 : ℝ) / 5 - t) < (ldsLengthBy (rf x) (rf L) : ℝ) := by
    have hmul_lt : (n : ℝ) ^ ((4 : ℝ) / 5) < (n : ℝ) ^ t * (ldsLengthBy (rf x) (rf L) : ℝ) :=
      lt_of_lt_of_le hrfL_gt (hes.trans (le_of_lt (mul_lt_mul_of_pos_right hlis hlds_pos)))
    have hpow : (n : ℝ) ^ ((4 : ℝ) / 5) = (n : ℝ) ^ t * (n : ℝ) ^ ((4 : ℝ) / 5 - t) := by
      rw [← Real.rpow_add hn_real_pos]
      ring_nf
    rw [hpow] at hmul_lt
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hnt_pos)
  -- Step 3: Let `D = LDS_π(RF(L))` and assume by contradiction all active iterations are bad
  obtain ⟨D, hD_sub_proj, hD_dec, hD_len⟩ :=
    exists_lds (orderBy (rf x)) (project (rf L) (rf x).toFinset)
  rw [← ldsLengthBy_eq] at hD_len
  have hD_sub_rfL : D <+ rf L := hD_sub_proj.trans (project_sublist _ _)
  have hDx : D <+ x := hD_sub_rfL.trans ((rf_sublist L).trans hLx)
  have hDy : D <+ y := hD_sub_rfL.trans ((rf_sublist L).trans hLy)
  have hD_mem_π : ∀ a ∈ D, a ∈ rf x := fun a ha => hrfL_sub_π a (hD_sub_rfL.subset ha)
  have hD_real_gt : (n : ℝ) ^ ((4 : ℝ) / 5 - t) < (D.length : ℝ) := hD_len.symm ▸ hD_gt
  by_contra hall_bad
  push Not at hall_bad
  -- Take `z = ⌈4 * n^{1/5 + t}⌉₊`
  let z : ℕ := Nat.ceil (4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t))
  have hz_ge : 4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_pos : 0 < z := by
    have hpos : (0 : ℝ) < 4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_real_pos _)
    exact_mod_cast lt_of_lt_of_le hpos hz_ge
  have hz_pred_lt : ((z : ℝ) - 1) < 4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t) := by
    have hle := Nat.ceil_lt_add_one (a := 4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t))
      (le_of_lt (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_real_pos _)))
    linarith
  have hexp_le : (n : ℝ) ^ ((1 : ℝ) / 5 + 2 * t) ≤ (n : ℝ) ^ ((4 : ℝ) / 5 - t) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith)
  -- Show by induction on `k ≤ z` that for all `j < k`, `peelState alds x j ≠ []` and
  -- `|D_j| > n^{4/5 - t} - j * (n^t / 4) > 0`.
  have hactive : ∀ k ≤ z,
      (∀ j < k, (lisLengthBy (peelSeq alds x j) y : ℝ) < (n : ℝ) ^ t / 4) ∧
      (∀ j < k, (n : ℝ) ^ ((4 : ℝ) / 5 - t) - (j : ℝ) * ((n : ℝ) ^ t / 4) <
        ((peelD alds x D j).length : ℝ)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hbad_k, hDj_k⟩ := ih (Nat.le_of_succ_le hk)
      have hDk_gt : (n : ℝ) ^ ((4 : ℝ) / 5 - t) - (k : ℝ) * ((n : ℝ) ^ t / 4) <
          ((peelD alds x D k).length : ℝ) := by
        have hlow := peelD_length_lower halds hDy hD_dec k hbad_k
        linarith
      have hk_lt : (k : ℝ) < 4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t) := by
        have hk_le : (k : ℝ) ≤ (z : ℝ) - 1 := by
          have : k + 1 ≤ z := hk
          have : (k : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hprod_lt : (k : ℝ) * ((n : ℝ) ^ t / 4) < (n : ℝ) ^ ((1 : ℝ) / 5 + 2 * t) := by
        calc
          (k : ℝ) * ((n : ℝ) ^ t / 4)
            < (4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t)) * ((n : ℝ) ^ t / 4) :=
              mul_lt_mul_of_pos_right hk_lt (div_pos hnt_pos (by norm_num))
          _ = (n : ℝ) ^ ((1 : ℝ) / 5 + t) * (n : ℝ) ^ t := by ring
          _ = (n : ℝ) ^ ((1 : ℝ) / 5 + 2 * t) := by
              rw [← Real.rpow_add hn_real_pos]; ring_nf
      have hDk_pos : (0 : ℝ) < ((peelD alds x D k).length : ℝ) := by linarith
      have hDk_ne : peelD alds x D k ≠ [] :=
        List.ne_nil_of_length_pos (by exact_mod_cast hDk_pos)
      have hxk_ne : peelState alds x k ≠ [] := by
        intro hnil
        have hsub := peelD_sublist_peelState alds hDx k
        rw [hnil] at hsub
        exact hDk_ne (List.sublist_nil.mp hsub)
      have hbad_here : (lisLengthBy (peelSeq alds x k) y : ℝ) < (n : ℝ) ^ t / 4 :=
        hall_bad k hxk_ne
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hbad_k j hj'
        · exact hbad_here
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hDj_k j hj'
        · exact hDk_gt
  obtain ⟨_, hDj_all⟩ := hactive z le_rfl
  -- Step 4: Telescoping sum gives `|x^z| < |x| - n ≤ 0`, contradiction!
  have hcnt1 : ∀ σ ∈ x, 1 ≤ x.count σ := fun σ hσ => List.count_pos_iff.mpr hσ
  have htele := peelState_length_sum_bound halds hDx hD_mem_π hD_dec hcnt1 z
  simp only [Nat.cast_one, mul_one] at htele
  have hsum_gt :
      (∑ j ∈ Finset.range z,
        ((n : ℝ) ^ ((4 : ℝ) / 5 - t) - (j : ℝ) * ((n : ℝ) ^ t / 4))) <
      ∑ j ∈ Finset.range z, ((peelD alds x D j).length : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hz_pos))
      fun j hj => hDj_all j (Finset.mem_range.mp hj)
  have hsum_range_nat :
      (∑ j ∈ Finset.range z, (j : ℝ)) = (z : ℝ) * ((z : ℝ) - 1) / 2 := by
    have hnat : 2 * (∑ j ∈ Finset.range z, j) = z * (z - 1) := by
      have := Finset.sum_range_id_mul_two z
      linarith
    have hreal : (2 : ℝ) * (∑ j ∈ Finset.range z, (j : ℝ)) = (z : ℝ) * ((z : ℝ) - 1) := by
      have h1 : (2 : ℝ) * ((∑ j ∈ Finset.range z, j : ℕ) : ℝ) = ((z * (z - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum] at h1
      rw [Nat.cast_mul, Nat.cast_sub hz_pos, Nat.cast_one] at h1
      exact h1
    linarith
  have hsum_eval :
      (∑ j ∈ Finset.range z,
        ((n : ℝ) ^ ((4 : ℝ) / 5 - t) - (j : ℝ) * ((n : ℝ) ^ t / 4))) =
      (z : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 5 - t) - ((z : ℝ) - 1) * ((n : ℝ) ^ t / 8)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, hsum_range_nat]
    ring
  have hinner_gt : (n : ℝ) ^ ((4 : ℝ) / 5 - t) / 2 <
      (n : ℝ) ^ ((4 : ℝ) / 5 - t) - ((z : ℝ) - 1) * ((n : ℝ) ^ t / 8) := by
    have h1 : ((z : ℝ) - 1) * ((n : ℝ) ^ t / 8) < (n : ℝ) ^ ((1 : ℝ) / 5 + 2 * t) / 2 := by
      calc
        ((z : ℝ) - 1) * ((n : ℝ) ^ t / 8)
          < (4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t)) * ((n : ℝ) ^ t / 8) :=
            mul_lt_mul_of_pos_right hz_pred_lt (div_pos hnt_pos (by norm_num))
        _ = (n : ℝ) ^ ((1 : ℝ) / 5 + t) * (n : ℝ) ^ t / 2 := by ring
        _ = (n : ℝ) ^ ((1 : ℝ) / 5 + 2 * t) / 2 := by
            rw [← Real.rpow_add hn_real_pos]; ring_nf
    linarith
  have hz_real_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos
  have hlower_n : (n : ℝ) <
      (∑ j ∈ Finset.range z, ((peelD alds x D j).length : ℝ)) / 2 := by
    have hmul1 : (z : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 5 - t) / 2) <
        ∑ j ∈ Finset.range z, ((peelD alds x D j).length : ℝ) :=
      lt_trans (by rw [hsum_eval]; exact mul_lt_mul_of_pos_left hinner_gt hz_real_pos) hsum_gt
    have hmul2 : (n : ℝ) ≤ (z : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 5 - t) / 2) / 2 := by
      calc
        (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 5 + t) * (n : ℝ) ^ ((4 : ℝ) / 5 - t) := by
            rw [← Real.rpow_add hn_real_pos]; norm_num
        _ = (4 * (n : ℝ) ^ ((1 : ℝ) / 5 + t)) * ((n : ℝ) ^ ((4 : ℝ) / 5 - t) / 2) / 2 := by ring
        _ ≤ (z : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 5 - t) / 2) / 2 := by
            gcongr
    linarith
  have hx_le_n : (x.length : ℝ) ≤ (n : ℝ) := by
    have : x.length ≤ n := Nat.le_add_right x.length y.length
    exact_mod_cast this
  have hxz_nonneg : (0 : ℝ) ≤ ((peelState alds x z).length : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Warm-up `4 n^{4/5}`-approximation theorem (`main.tex:482-529`)**: for any deterministic
`2`-approx LDS subroutine `alds`, Algorithm 1 (`approxLCSWith alds x y`) satisfies
`|LCS(x, y)| ≤ 4 * n^{4/5} * |Approx-LCS(x, y)|`. -/
theorem approxLCSWith_approx {alds : List α → List α → List α}
    (halds : ∀ π, IsTwoApproxLDS π (alds π)) (x y : List α) :
    (lcsLength x y : ℝ) ≤
      4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) *
        ((approxLCSWith alds x y).length : ℝ) := by
  set n : ℕ := x.length + y.length
  set out := approxLCSWith alds x y
  have hout_ge_bm : (bestMatch x y).length ≤ out.length := by
    unfold out approxLCSWith
    exact (le_length_pickLonger_left _ _).trans (le_length_peelLoop_init _ _ _ _)
  have hout_ge_lis : lisLengthBy (rf x) y ≤ out.length := by
    unfold out approxLCSWith
    rw [← (patienceLISBy_spec (rf x) y).2.2]
    exact (le_length_pickLonger_right _ _).trans (le_length_peelLoop_init _ _ _ _)
  by_cases h0 : lcsLength x y = 0
  · rw [h0, Nat.cast_zero]
    positivity
  · have hpos : 0 < lcsLength x y := Nat.pos_of_ne_zero h0
    have hbm1 : 1 ≤ (bestMatch x y).length := one_le_length_bestMatch_of_pos_lcsLength hpos
    by_cases hsmall : (lcsLength x y : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 5)
    · have hout1 : (1 : ℝ) ≤ (out.length : ℝ) := by exact_mod_cast hbm1.trans hout_ge_bm
      have hpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 5) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) _
      nlinarith
    · push Not at hsmall
      have hn_ge_two : 2 ≤ n := by
        have h1 : lcsLength x y ≤ x.length := lcsLength_le_left x y
        have h2 : lcsLength x y ≤ y.length := lcsLength_le_right x y
        omega
      have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
      have hlcs_pos : (0 : ℝ) < (lcsLength x y : ℝ) := Nat.cast_pos.mpr hpos
      have hlcs_le_n : (lcsLength x y : ℝ) ≤ (n : ℝ) := by
        have : lcsLength x y ≤ n := (lcsLength_le_left x y).trans (Nat.le_add_right _ _)
        exact_mod_cast this
      let t : ℝ := Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) - 4 / 5
      have hpow_eq : (lcsLength x y : ℝ) = (n : ℝ) ^ ((4 : ℝ) / 5 + t) := by
        have hexp : (4 : ℝ) / 5 + t = Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) := by
          simp only [t]; ring
        rw [hexp, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ (ne_of_gt hlogn_pos),
          Real.exp_log hlcs_pos]
      have ht_pos : 0 < t := by
        have hlt : Real.log ((n : ℝ) ^ ((4 : ℝ) / 5)) < Real.log (lcsLength x y : ℝ) :=
          Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hsmall
        rw [Real.log_rpow hn_pos] at hlt
        have hdiv : (4 : ℝ) / 5 < Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) :=
          (lt_div_iff₀ hlogn_pos).mpr hlt
        simp only [t]; linarith
      have ht_le : t ≤ 1 / 5 := by
        have hle : Real.log (lcsLength x y : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hlcs_pos hlcs_le_n
        have hdiv : Real.log (lcsLength x y : ℝ) / Real.log (n : ℝ) ≤ 1 :=
          (div_le_one hlogn_pos).mpr hle
        simp only [t]; linarith
      have hprod : (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ t = (lcsLength x y : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← hpow_eq]
      have hpow45_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 5) :=
        Real.rpow_nonneg (le_of_lt hn_pos) _
      by_cases hbm_ge : (n : ℝ) ^ t ≤ ((bestMatch x y).length : ℝ)
      · have hout_ge : (n : ℝ) ^ t ≤ (out.length : ℝ) :=
          hbm_ge.trans (by exact_mod_cast hout_ge_bm)
        nlinarith
      · push Not at hbm_ge
        by_cases hlis_ge : (n : ℝ) ^ t ≤ (lisLengthBy (rf x) (rf (lcs x y)) : ℝ)
        · have hsub_y : rf (lcs x y) <+ y := (rf_sublist _).trans (lcs_spec x y).2.1
          have hmono : lisLengthBy (rf x) (rf (lcs x y)) ≤ lisLengthBy (rf x) y :=
            lisLengthBy_mono_sublist hsub_y
          have hout_ge : (n : ℝ) ^ t ≤ (out.length : ℝ) :=
            hlis_ge.trans (by exact_mod_cast hmono.trans hout_ge_lis)
          nlinarith
        · push Not at hlis_ge
          obtain ⟨i, hi_ne, hi_good⟩ :=
            exists_good_iteration_warmup (halds (rf x)) ht_pos ht_le hpow_eq hbm_ge hlis_ge
          have hpeel_le : lisLengthBy (peelSeq (alds (rf x)) x i) y ≤ out.length := by
            unfold out approxLCSWith
            exact lisLengthBy_peelSeq_le_peelLoop (halds (rf x)) y i x _
              (fun a ha => mem_rf.mpr ha) hi_ne
          have hout_ge : (n : ℝ) ^ t / 4 ≤ (out.length : ℝ) :=
            hi_good.trans (by exact_mod_cast hpeel_le)
          nlinarith

/-- Unconditional `4 n^{4/5}`-approximation theorem for `approxLCS`. -/
theorem approxLCS_approx (x y : List α) :
    (lcsLength x y : ℝ) ≤
      4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) *
        ((approxLCS x y).length : ℝ) :=
  approxLCSWith_approx isTwoApproxLDS_patienceLDSBy x y

/-- Division form of the `4 n^{4/5}`-approximation guarantee for `approxLCS`. -/
theorem approxLCS_approx_div (x y : List α) :
    (lcsLength x y : ℝ) / (4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5)) ≤
      ((approxLCS x y).length : ℝ) := by
  by_cases hn : x.length + y.length = 0
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hx0]
  · have hpos : (0 : ℝ) < 4 * ((x.length + y.length : ℕ) : ℝ) ^ ((4 : ℝ) / 5) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)
    exact (div_le_iff₀ hpos).mpr (by linarith [approxLCS_approx x y])

end Peeling

end Papers.arxiv_2507_22486
