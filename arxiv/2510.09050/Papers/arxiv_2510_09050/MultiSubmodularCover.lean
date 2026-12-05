module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Rajibul Islam, Suman Banerjee,
   "Multi-product Influence Maximization in Billboard Advertisement", arXiv:2510.09050,
   https://arxiv.org/abs/2510.09050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_09050.ContinuousGreedy
public import Papers.arxiv_2510_09050.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Criteria Approximation for Multi-Submodular Cover and Common Slot Selection

Formalizes the bi-criteria approximation framework for the `r`-sparse Multi-Submodular Cover
Problem (`Th:1`, `main.tex:211-213`) and the Common Multi-Product Slot Selection Problem
(Algorithm 2 `Algo:2` and Theorem at `main.tex:292-294`, citing Chekuri et al. 2022) of
Dildar Ali, Rajibul Islam, and Suman Banerjee, *Multi-product Influence Maximization in
Billboard Advertisement* (`arXiv:2510.09050`).

## Formalization notes

* Theorem `Th:1` (`main.tex:212`) writes `E[w(S)] ≥ O((1/ε) ln r)` (reversing the cost-minimization
  inequality and omitting `OPT`), whereas the restated theorem at `main.tex:293` writes the intended
  upper bound `E[w(S)] = O((1/ε) log r) · OPT`. We prove the repaired upper bound with explicit
  constant `((2 / ε) * Real.log r + 3) * OPT` and include `counterexample_theorem1_literal_ge`.
* Algorithm 2 (`Algo:2`, `main.tex:283`) performs unweighted greedy repair ignoring costs `w(u)`.
  We formalize the standard cost-effective ratio-greedy repair (`costEffectiveGreedyRepair`,
  achieving cost `≤ 2 · OPT_j`) and prove `counterexample_algo2_unweighted_repair` demonstrating
  that unweighted greedy repair can violate any constant-multiple `C · OPT` cost bound.

## Main definitions

* `truncNorm`: truncated normalized objective `min (f S / k) 1`.
* `unionRoundingPMF`: independent union of `L` Bernoulli-rounded subsets `S_1 ∪ … ∪ S_L`.
* `costEffectiveGreedyRepair`: ratio-greedy single-objective repair stopping at `1 - e^{-1}`.
* `biCriteriaMultiCoverPMF`: full randomized bi-criteria rounding-and-repair distribution.

## Main results

* `costEffectiveGreedyRepair_spec`: deterministic `1 - e^{-1}` coverage and `≤ 2 · OPT_j` cost
  bound for single-objective ratio-greedy repair (Wolsey 1982).
* `biCriteriaMultiCover_approx`, `exists_biCriteriaMultiCover_approx`: unconditional proof under
  standard Lean axioms of the repaired Theorem `Th:1` (`main.tex:211-213`) and Theorem at
  `main.tex:292-294`: probability-1 coverage `f_j(S) ≥ (1 - e^{-1} - ε) k_j` for all `j` and
  expected cost `≤ ((2 / ε) * Real.log r + 3) * w(S*)`.
* `commonSlotSelection_bicriteria_approx`: instantiation to `BillboardAdvertisement`.
* `counterexample_theorem1_literal_ge`, `counterexample_algo2_unweighted_repair`: witnesses for
  the Case-1 repairs documented in `README.md`.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2510_09050

/-! ## Truncation and Normalization -/

section TruncNorm

variable {α : Type*}

/-- Truncated and normalized set function `min (f S / k) 1` (repaired normalization for
Algorithm 2 Line 1, `main.tex:271`). -/
noncomputable def truncNorm (f : Finset α → ℝ) (k : ℝ) (S : Finset α) : ℝ :=
  min (f S / k) 1

theorem truncNorm_empty {f : Finset α → ℝ} (hf0 : f ∅ = 0) (k : ℝ) :
    truncNorm f k ∅ = 0 := by
  simp [truncNorm, hf0]

theorem truncNorm_le_one (f : Finset α → ℝ) (k : ℝ) (S : Finset α) :
    truncNorm f k S ≤ 1 :=
  min_le_right _ _

theorem truncNorm_nonneg {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅) (hmono : Monotone f)
    {k : ℝ} (hk : 0 < k) (S : Finset α) :
    0 ≤ truncNorm f k S := by
  unfold truncNorm
  exact le_min (div_nonneg (nonneg_of_empty_nonneg_of_monotone hf0 hmono S) hk.le) zero_le_one

theorem monotone_truncNorm {f : Finset α → ℝ} (hmono : Monotone f) {k : ℝ} (hk : 0 < k) :
    Monotone (truncNorm f k) := by
  have hdiv : Monotone (fun S => f S / k) := fun _ _ hAB =>
    div_le_div_of_nonneg_right (hmono hAB) hk.le
  exact monotone_min_const hdiv 1

theorem isSubmodular_truncNorm [DecidableEq α] {f : Finset α → ℝ}
    (hsub : IsSubmodular f) (hmono : Monotone f) {k : ℝ} (hk : 0 < k) :
    IsSubmodular (truncNorm f k) := by
  have hdiv_sub : IsSubmodular (fun S => f S / k) := fun A B => by
    have h := hsub A B
    have hle := div_le_div_of_nonneg_right h hk.le
    simpa [add_div] using hle
  have hdiv_mono : Monotone (fun S => f S / k) := fun _ _ hAB =>
    div_le_div_of_nonneg_right (hmono hAB) hk.le
  exact hdiv_sub.min_const hdiv_mono 1

theorem truncNorm_eq_one_of_le {f : Finset α → ℝ} {k : ℝ} (hk : 0 < k) {S : Finset α}
    (hS : k ≤ f S) :
    truncNorm f k S = 1 := by
  unfold truncNorm
  exact min_eq_right ((one_le_div hk).mpr hS)

theorem mul_le_of_le_truncNorm {f : Finset α → ℝ} {k c : ℝ} (hk : 0 < k) {S : Finset α}
    (h : c ≤ truncNorm f k S) :
    c * k ≤ f S := by
  have h1 : c ≤ f S / k := h.trans (min_le_left _ _)
  exact (le_div_iff₀ hk).mp h1

theorem affects_truncNorm_imp [DecidableEq α] {f : Finset α → ℝ} {k : ℝ} {x : α}
    (h : Affects (truncNorm f k) x) : Affects f x := by
  rw [affects_iff] at h ⊢
  obtain ⟨S, hne⟩ := h
  refine ⟨S, fun heq => hne ?_⟩
  simp [truncNorm, heq]

theorem isRSparse_truncNorm [DecidableEq α] {ι : Type*} {f : ι → Finset α → ℝ} {r : ℕ}
    (hsparse : IsRSparse f r) (k : ι → ℝ) :
    IsRSparse (fun j => truncNorm (f j) (k j)) r := by
  rw [isRSparse_iff] at hsparse ⊢
  intro x
  obtain ⟨J, hJcard, hJmem⟩ := hsparse x
  exact ⟨J, hJcard, fun j hj => hJmem j (affects_truncNorm_imp hj)⟩

end TruncNorm

/-! ## Multi-Constraint Fractional LP Trace -/

section FractionalTrace

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Valid `K`-step LP direction sequence for multi-constraint continuous greedy at budget `B`. -/
def IsMultiCoverLPTrace (g : ι → Finset α → ℝ) (w : α → ℝ) (B : ℝ) (K : ℕ)
    (dirs : ℕ → α → ℝ) : Prop :=
  ∀ k < K,
    dirs k ∈ unitCube α ∧
      (∑ e : α, w e * dirs k e ≤ B) ∧
      ∀ j : ι,
        1 - multilinearExt (g j) (continuousGreedyLoop (1 / (K : ℝ)) dirs k) ≤
          ∑ e : α, dirs k e * marginalVec (g j) (continuousGreedyLoop (1 / (K : ℝ)) dirs k) e

/-- Whenever a feasible integer solution `S_opt` with `w(S_opt) ≤ B` and `∀ j, g j S_opt = 1`
exists, the step-by-step LP feasibility polytope is nonempty at every step. -/
theorem exists_multiCoverLPTrace {g : ι → Finset α → ℝ}
    (hmono : ∀ j, Monotone (g j)) (hsub : ∀ j, IsSubmodular (g j))
    {w : α → ℝ} {B : ℝ} {S_opt : Finset α}
    (hcost : modularSum w S_opt ≤ B) (hcov : ∀ j, g j S_opt = 1)
    {K : ℕ} (hK : 0 < K) :
    ∃ dirs : ℕ → α → ℝ, IsMultiCoverLPTrace g w B K dirs := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hδ0 : 0 ≤ (1 : ℝ) / (K : ℝ) := by positivity
  have hδ1 : (1 : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hKge1
  refine ⟨fun _ => indicatorVec S_opt, ?_⟩
  intro k hk
  have hcube : indicatorVec S_opt ∈ unitCube α := indicatorVec_mem_unitCube S_opt
  have hsum : ∑ e : α, w e * indicatorVec S_opt e = modularSum w S_opt := by
    unfold modularSum
    have hite :
        (∑ e : α, w e * indicatorVec S_opt e) =
          ∑ e : α, if e ∈ S_opt then w e else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [indicatorVec_apply]
      split_ifs <;> ring
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
  refine ⟨hcube, hsum.le.trans hcost, fun j => ?_⟩
  have hyk : continuousGreedyLoop (1 / (K : ℝ)) (fun _ => indicatorVec S_opt) k ∈ unitCube α :=
    continuousGreedyLoop_mem_unitCube hδ0 hδ1 (fun _ _ => hcube) k hk.le
  have hlin := multilinearExt_linear_progress (hmono j) (hsub j) hyk hcube
  rwa [multilinearExt_indicatorVec, hcov j] at hlin

/-- Choosing `K = max 1 ⌈n^2 / (2 η)⌉` yields a fractional vector `y_K ∈ [0, 1]^α` with
`w · y_K ≤ B` and `∀ j, G_j(y_K) ≥ 1 - e^{-1} - η`. -/
theorem multiCoverFractional_approx {g : ι → Finset α → ℝ}
    (hg0 : ∀ j, g j ∅ = 0) (hmono : ∀ j, Monotone (g j))
    (hsub : ∀ j, IsSubmodular (g j)) (hg1 : ∀ j S, g j S ≤ 1)
    {w : α → ℝ} (hw : ∀ e, 0 ≤ w e) {B η : ℝ} (hη : 0 < η)
    {dirs : ℕ → α → ℝ}
    (htrace : IsMultiCoverLPTrace g w B (max 1 (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * η))))
      dirs) :
    let K := max 1 (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * η)))
    let yK := continuousGreedyLoop (1 / (K : ℝ)) dirs K
    yK ∈ unitCube α ∧
      (∑ e : α, w e * yK e ≤ B) ∧
      ∀ j : ι, 1 - Real.exp (-1) - η ≤ multilinearExt (g j) yK := by
  intro K yK
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have happrox := multiConstraintContinuousGreedy_approx hg0 hmono hsub hg1 hw hKpos
    (fun k hk => (htrace k hk).1)
    (fun k hk => (htrace k hk).2.1)
    (fun k hk j => (htrace k hk).2.2 j)
  refine ⟨happrox.1, happrox.2.1, fun j => ?_⟩
  have hK_ge : (Fintype.card α : ℝ) ^ 2 / (2 * η) ≤ (K : ℝ) := by
    have h1 : (Fintype.card α : ℝ) ^ 2 / (2 * η) ≤
        (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * η)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * η)) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    exact h1.trans h2
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have herr : (Fintype.card α : ℝ) ^ 2 / (2 * (K : ℝ)) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hK_ge
    linarith
  linarith [happrox.2.2 j]

end FractionalTrace

/-! ## Independent Union Randomized Rounding -/

section UnionRounding

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Expected linear cost of a single Bernoulli-rounded subset `S ~ x` equals `∑ e, w e * x e`. -/
theorem expected_cost_bernoulliSubsetPMF (x : α → ℝ) (hx : x ∈ unitCube α) (w : α → ℝ) :
    ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal * modularSum w S =
      ∑ e : α, w e * x e := by
  unfold modularSum
  calc
    ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal * ∑ e ∈ S, w e
        = ∑ S : Finset α, ∑ e : α,
            if e ∈ S then (bernoulliSubsetPMF x hx S).toReal * w e else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
    _ = ∑ e : α, ∑ S : Finset α,
            if e ∈ S then (bernoulliSubsetPMF x hx S).toReal * w e else 0 := Finset.sum_comm
    _ = ∑ e : α, w e * ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S),
            (bernoulliSubsetPMF x hx S).toReal := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ => ?_
              split_ifs <;> ring
    _ = ∑ e : α, w e * x e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [bernoulliSubsetPMF_prob_mem x hx e]

/-- Independent union of `L` Bernoulli-rounded subsets (`Algo:2`, Lines 5–7, `main.tex:275-278`). -/
noncomputable def unionRoundingPMF (x : α → ℝ) (hx : x ∈ unitCube α) (L : ℕ) : PMF (Finset α) :=
  (Cslib.Probability.PMF.pi fun _ : Fin L => bernoulliSubsetPMF x hx).map
    fun tuple => Finset.univ.biUnion tuple

/-- Subadditivity of a nonnegative sum over a finite union `biUnion`. -/
private theorem sum_biUnion_le_sum {ι β : Type*} [DecidableEq β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) (s : Finset ι) (t : ι → Finset β) :
    ∑ b ∈ s.biUnion t, w b ≤ ∑ i ∈ s, ∑ b ∈ t i, w b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := w)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, w b := Finset.sum_nonneg fun b _ => hw b
    linarith

/-- Expected cost of `unionRoundingPMF x hx L` is at most `L * ∑ e, w e * x e`. -/
theorem expected_cost_unionRoundingPMF_le (x : α → ℝ) (hx : x ∈ unitCube α) (L : ℕ)
    {w : α → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∑ S : Finset α, (unionRoundingPMF x hx L S).toReal * modularSum w S ≤
      (L : ℝ) * ∑ e : α, w e * x e := by
  unfold unionRoundingPMF
  rw [Cslib.Probability.PMF.sum_map_mul]
  have hle :
      ∑ tuple : Fin L → Finset α,
          (Cslib.Probability.PMF.pi (fun _ : Fin L => bernoulliSubsetPMF x hx) tuple).toReal *
            modularSum w (Finset.univ.biUnion tuple) ≤
        ∑ tuple : Fin L → Finset α,
          (Cslib.Probability.PMF.pi (fun _ : Fin L => bernoulliSubsetPMF x hx) tuple).toReal *
            ∑ t : Fin L, modularSum w (tuple t) := by
    refine Finset.sum_le_sum fun tuple _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold modularSum
    exact sum_biUnion_le_sum hw Finset.univ tuple
  refine hle.trans_eq ?_
  rw [Cslib.Probability.PMF.sum_pi_mul_sum]
  simp only [expected_cost_bernoulliSubsetPMF x hx w, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Single-draw Markov failure bound: if `g ≤ 1`, `G(x) ≥ 1 - e^{-1} - η`, and `0 < η ≤ 1 / 4`,
then `Pr_{S ~ x}[g(S) < 1 - e^{-1} - 2 η] ≤ 1 - η`. -/
theorem bernoulliSubsetPMF_fail_prob_le {g : Finset α → ℝ} (hg1 : ∀ S, g S ≤ 1)
    {x : α → ℝ} (hx : x ∈ unitCube α) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hG : 1 - Real.exp (-1) - η ≤ multilinearExt g x) :
    ((bernoulliSubsetPMF x hx).toOuterMeasure
      {S | g S < 1 - Real.exp (-1) - 2 * η}).toReal ≤ 1 - η := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hdenom_pos : 0 < Real.exp (-1) + 2 * η := by positivity
  have hmarkov :
      (Real.exp (-1) + 2 * η) *
          (∑ S : Finset α, if g S < 1 - Real.exp (-1) - 2 * η then
            (bernoulliSubsetPMF x hx S).toReal else 0) ≤
        Real.exp (-1) + η := by
    calc
      (Real.exp (-1) + 2 * η) *
            (∑ S : Finset α, if g S < 1 - Real.exp (-1) - 2 * η then
              (bernoulliSubsetPMF x hx S).toReal else 0)
          = ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal *
              (if g S < 1 - Real.exp (-1) - 2 * η then Real.exp (-1) + 2 * η else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun S _ => ?_
                split_ifs <;> ring
      _ ≤ ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal * (1 - g S) := by
                refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg
                split_ifs with hlt
                · linarith
                · linarith [hg1 S]
      _ = (∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal) -
            ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal * g S := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun S _ => by ring
      _ = 1 - multilinearExt g x := by
                rw [sum_bernoulliSubsetPMF_mul_eq_multilinearExt g x hx]
                have hsum1 : ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal = 1 := by
                  simpa [toReal_bernoulliSubsetPMF x hx] using sum_multilinearWeight x
                rw [hsum1]
      _ ≤ Real.exp (-1) + η := by linarith
  have hdiv :
      (∑ S : Finset α, if g S < 1 - Real.exp (-1) - 2 * η then
        (bernoulliSubsetPMF x hx S).toReal else 0) ≤
      (Real.exp (-1) + η) / (Real.exp (-1) + 2 * η) :=
    (le_div_iff₀' hdenom_pos).mpr hmarkov
  have hfrac : (Real.exp (-1) + η) / (Real.exp (-1) + 2 * η) ≤ 1 - η := by
    rw [div_le_iff₀ hdenom_pos]
    nlinarith
  simpa only [Set.mem_ofPred_eq] using hdiv.trans hfrac

/-- Product-event probability identity under `pi`: the probability that every coordinate satisfies
`P` equals `(Pr[P]) ^ L`. -/
private theorem pi_forall_prob_eq_pow {β : Type*} [Fintype β] (p : PMF β) (L : ℕ)
    (P : β → Prop) [DecidablePred P] :
    ∑ tuple : Fin L → β,
        (if ∀ t : Fin L, P (tuple t) then
          (Cslib.Probability.PMF.pi (fun _ : Fin L => p) tuple).toReal
        else 0) =
      (∑ b : β, if P b then (p b).toReal else 0) ^ L := by
  have hprod :
      (∑ b : β, if P b then (p b).toReal else 0) ^ L =
        ∏ _t : Fin L, ∑ b : β, if P b then (p b).toReal else 0 := by
    simp [Finset.prod_const]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun tuple _ => ?_
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  by_cases hall : ∀ t : Fin L, P (tuple t)
  · rw [ite_eq_left hall]
    symm
    refine Finset.prod_congr rfl fun t _ => ite_eq_left (hall t)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)

/-- Independent union failure probability bound: for monotone `g ≤ 1` with `G(x) ≥ 1 - e^{-1} - η`
and `0 < η ≤ 1 / 4`, the union of `L` independent draws fails to reach `1 - e^{-1} - 2 η` with
probability at most `(1 - η) ^ L`. -/
theorem unionRoundingPMF_fail_prob_le {g : Finset α → ℝ} (hmono : Monotone g)
    (hg1 : ∀ S, g S ≤ 1) {x : α → ℝ} (hx : x ∈ unitCube α)
    {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hG : 1 - Real.exp (-1) - η ≤ multilinearExt g x) (L : ℕ) :
    ((unionRoundingPMF x hx L).toOuterMeasure
      {S | g S < 1 - Real.exp (-1) - 2 * η}).toReal ≤ (1 - η) ^ L := by
  classical
  have hsingle := bernoulliSubsetPMF_fail_prob_le hg1 hx hη0 hη4 hG
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hsingle ⊢
  have hmap_sum :
      (∑ S : Finset α, if S ∈ {S | g S < 1 - Real.exp (-1) - 2 * η} then
          (unionRoundingPMF x hx L S).toReal else 0) =
        ∑ tuple : Fin L → Finset α,
          if g (Finset.univ.biUnion tuple) < 1 - Real.exp (-1) - 2 * η then
            (Cslib.Probability.PMF.pi (fun _ : Fin L => bernoulliSubsetPMF x hx) tuple).toReal
          else 0 := by
    have h1 :
        (∑ S : Finset α, if S ∈ {S | g S < 1 - Real.exp (-1) - 2 * η} then
            (unionRoundingPMF x hx L S).toReal else 0) =
          ∑ S : Finset α, (unionRoundingPMF x hx L S).toReal *
            (if g S < 1 - Real.exp (-1) - 2 * η then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> ring
    rw [h1]
    unfold unionRoundingPMF
    rw [Cslib.Probability.PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun tuple _ => ?_
    split_ifs <;> ring
  rw [hmap_sum]
  have hle :
      (∑ tuple : Fin L → Finset α,
          if g (Finset.univ.biUnion tuple) < 1 - Real.exp (-1) - 2 * η then
            (Cslib.Probability.PMF.pi (fun _ : Fin L => bernoulliSubsetPMF x hx) tuple).toReal
          else 0) ≤
        ∑ tuple : Fin L → Finset α,
          if ∀ t : Fin L, g (tuple t) < 1 - Real.exp (-1) - 2 * η then
            (Cslib.Probability.PMF.pi (fun _ : Fin L => bernoulliSubsetPMF x hx) tuple).toReal
          else 0 := by
    refine Finset.sum_le_sum fun tuple _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 fun t => lt_of_le_of_lt ?_ h1
      exact hmono (Finset.subset_biUnion_of_mem tuple (Finset.mem_univ t))
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  refine hle.trans ?_
  rw [pi_forall_prob_eq_pow (bernoulliSubsetPMF x hx) L
    (fun S => g S < 1 - Real.exp (-1) - 2 * η)]
  have hnonneg :
      0 ≤ ∑ S : Finset α, if g S < 1 - Real.exp (-1) - 2 * η then
        (bernoulliSubsetPMF x hx S).toReal else 0 :=
    Finset.sum_nonneg fun S _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  exact pow_le_pow_left₀ hnonneg (by simpa only [Set.mem_ofPred_eq] using hsingle) L

/-- Number of rounding rounds `L = ⌈log_{1/(1 - η)} r⌉` (`Algo:2`, Line 4, `main.tex:274`). -/
noncomputable def roundingRounds (r : ℕ) (η : ℝ) : ℕ :=
  Nat.ceil (Real.log (r : ℝ) / Real.log (1 / (1 - η)))

/-- Quantitative bounds on `roundingRounds r η`: `(1 - η)^L ≤ 1 / r` and `L ≤ (log r) / η + 1`. -/
theorem roundingRounds_bounds {r : ℕ} (hr : 1 ≤ r) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (1 - η) ^ roundingRounds r η ≤ 1 / (r : ℝ) ∧
      (roundingRounds r η : ℝ) ≤ Real.log (r : ℝ) / η + 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hlog_inv_ge : η ≤ Real.log (1 / (1 - η)) := by
    have hlog_le : Real.log (1 - η) ≤ (1 - η) - 1 := Real.log_le_sub_one_of_pos h1m_pos
    rw [one_div, Real.log_inv]
    linarith
  have hlog_inv_pos : 0 < Real.log (1 / (1 - η)) := lt_of_lt_of_le hη0 hlog_inv_ge
  have hlog_r_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge1
  constructor
  · have hL_ge : Real.log (r : ℝ) / Real.log (1 / (1 - η)) ≤ (roundingRounds r η : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log (r : ℝ) ≤ (roundingRounds r η : ℝ) * Real.log (1 / (1 - η)) :=
      (div_le_iff₀ hlog_inv_pos).mp hL_ge
    have hlog_pow : Real.log ((1 - η) ^ roundingRounds r η) ≤ Real.log (1 / (r : ℝ)) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      rw [one_div, Real.log_inv] at hmul
      linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_pow
    rwa [Real.exp_log (pow_pos h1m_pos _), Real.exp_log (one_div_pos.mpr hr_pos)] at hexp_le
  · have hceil_lt : (roundingRounds r η : ℝ) <
        Real.log (r : ℝ) / Real.log (1 / (1 - η)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_r_nonneg hlog_inv_pos.le)
    have hdiv_le : Real.log (r : ℝ) / Real.log (1 / (1 - η)) ≤ Real.log (r : ℝ) / η :=
      div_le_div_of_nonneg_left hlog_r_nonneg hη0 hlog_inv_ge
    linarith

end UnionRounding

/-! ## Cost-Effective Single-Objective Greedy Repair (Wolsey 1982) -/

section GreedyRepair

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One step of cost-effective ratio-greedy repair: while `g M < 1 - e^{-1}` and some element
remains outside `M`, inserts an element `u ∉ M` maximizing `marginalGain g M u / w u`. -/
noncomputable def costEffectiveGreedyStep (g : Finset α → ℝ) (w : α → ℝ) (M : Finset α) :
    Finset α :=
  if h : g M < 1 - Real.exp (-1) ∧ (Finset.univ \ M).Nonempty then
    let uStar := (Finset.exists_max_image (Finset.univ \ M)
      (fun u => marginalGain g M u / w u) h.2).choose
    insert uStar M
  else
    M

/-- `k`-step iteration of `costEffectiveGreedyStep` starting from `∅`. -/
noncomputable def costEffectiveGreedyLoop (g : Finset α → ℝ) (w : α → ℝ) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => costEffectiveGreedyStep g w (costEffectiveGreedyLoop g w k)

/-- Cost-effective single-objective greedy repair (`Fintype.card α` iterations from `∅`). -/
noncomputable def costEffectiveGreedyRepair (g : Finset α → ℝ) (w : α → ℝ) : Finset α :=
  costEffectiveGreedyLoop g w (Fintype.card α)

/-- **Wolsey (1982) Single-Objective Cost-Effective Greedy Guarantee**: for any normalized
monotone submodular `g : Finset α → [0, 1]`, positive costs `w`, and `S_opt` with `g S_opt = 1`,
`costEffectiveGreedyRepair g w` achieves coverage `≥ 1 - e^{-1}` at cost `≤ 2 · w(S_opt)`. -/
theorem costEffectiveGreedyRepair_spec {g : Finset α → ℝ} (hg0 : g ∅ = 0)
    (hmono : Monotone g) (hsub : IsSubmodular g) (hg1 : ∀ S, g S ≤ 1)
    {w : α → ℝ} (hw : ∀ u, 0 < w u) {S_opt : Finset α} (hopt : g S_opt = 1) :
    1 - Real.exp (-1) ≤ g (costEffectiveGreedyRepair g w) ∧
      modularSum w (costEffectiveGreedyRepair g w) ≤ 2 * modularSum w S_opt := by
  let M := costEffectiveGreedyLoop g w
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u => (hw u).le
  have hopt_cost_nonneg : 0 ≤ modularSum w S_opt :=
    Finset.sum_nonneg fun u _ => hw_nonneg u
  have hinv : ∀ k,
      (1 - Real.exp (-1) ≤ g (M k) ∧ modularSum w (M k) ≤ 2 * modularSum w S_opt) ∨
      (g (M k) < 1 - Real.exp (-1) ∧
        modularSum w (M k) ≤ modularSum w S_opt * (-Real.log (1 - g (M k))) ∧
        (M k).card = k) := by
    intro k
    induction k with
    | zero =>
      right
      have hexp : 0 < 1 - Real.exp (-1) := by
        have h1 : Real.exp (-1) < 1 := by simp [Real.exp_lt_one_iff]
        linarith
      simp [M, costEffectiveGreedyLoop, hg0, hexp]
    | succ t ih =>
      rcases ih with ⟨hdone, hcost⟩ | ⟨hlt, hlog, hcard⟩
      · left
        have hstep : M (t + 1) = M t := by
          change costEffectiveGreedyStep g w (M t) = M t
          unfold costEffectiveGreedyStep
          exact dite_eq_right fun h => not_lt_of_ge hdone h.1
        rw [hstep]
        exact ⟨hdone, hcost⟩
      · have hne : (Finset.univ \ M t).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have h1 : g S_opt ≤ g (M t) := hmono ((Finset.subset_univ S_opt).trans hempty)
          have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
          linarith
        have hcond : g (M t) < 1 - Real.exp (-1) ∧ (Finset.univ \ M t).Nonempty := ⟨hlt, hne⟩
        set hmax := Finset.exists_max_image (Finset.univ \ M t)
          (fun u => marginalGain g (M t) u / w u) hne
        set uStar := hmax.choose
        have huStar_mem : uStar ∈ Finset.univ \ M t := hmax.choose_spec.1
        have huStar_notMem : uStar ∉ M t := (Finset.mem_sdiff.mp huStar_mem).2
        have huStar_max : ∀ u ∈ Finset.univ \ M t,
            marginalGain g (M t) u / w u ≤ marginalGain g (M t) uStar / w uStar :=
          hmax.choose_spec.2
        have hnext : M (t + 1) = insert uStar (M t) := by
          change costEffectiveGreedyStep g w (M t) = insert uStar (M t)
          unfold costEffectiveGreedyStep
          rw [dite_eq_left hcond]
        have hR_pos : 0 < 1 - g (M t) := by
          have := Real.exp_pos (-1)
          linarith
        have hmg_opt : 1 - g (M t) ≤
            modularSum w S_opt * (marginalGain g (M t) uStar / w uStar) := by
          have h1 := hsub.sub_le_sum_marginalGain_of_monotone hmono (M t) S_opt
          rw [hopt] at h1
          refine h1.trans ?_
          calc
            ∑ u ∈ S_opt \ M t, marginalGain g (M t) u
                = ∑ u ∈ S_opt \ M t, w u * (marginalGain g (M t) u / w u) := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    field_simp [(hw u).ne']
            _ ≤ ∑ u ∈ S_opt \ M t, w u * (marginalGain g (M t) uStar / w uStar) := by
                    refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw_nonneg u)
                    exact huStar_max u (Finset.mem_sdiff.mpr
                      ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩)
            _ = (∑ u ∈ S_opt \ M t, w u) * (marginalGain g (M t) uStar / w uStar) := by
                    rw [← Finset.sum_mul]
            _ ≤ modularSum w S_opt * (marginalGain g (M t) uStar / w uStar) := by
                    have hrat_nonneg : 0 ≤ marginalGain g (M t) uStar / w uStar :=
                      div_nonneg (marginalGain_nonneg_of_monotone hmono (M t) uStar) (hw_nonneg _)
                    exact mul_le_mul_of_nonneg_right
                      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun u _ _ =>
                        hw_nonneg u) hrat_nonneg
        have hwu_le : w uStar ≤ modularSum w S_opt * (marginalGain g (M t) uStar / (1 - g (M t))) :=
          by
            have hmul := mul_le_mul_of_nonneg_left hmg_opt (hw_nonneg uStar)
            have hsimp : w uStar * (modularSum w S_opt * (marginalGain g (M t) uStar / w uStar)) =
                modularSum w S_opt * marginalGain g (M t) uStar := by
              field_simp [(hw uStar).ne']
            rw [hsimp] at hmul
            rw [mul_div_assoc', le_div_iff₀ hR_pos]
            linarith
        have hcost_next : modularSum w (M (t + 1)) = modularSum w (M t) + w uStar := by
          rw [hnext]
          unfold modularSum
          rw [Finset.sum_insert huStar_notMem, add_comm]
        by_cases hcross : 1 - Real.exp (-1) ≤ g (M (t + 1))
        · left
          refine ⟨hcross, ?_⟩
          have hlog_le_one : -Real.log (1 - g (M t)) ≤ 1 := by
            have hgt : Real.exp (-1) < 1 - g (M t) := by linarith
            have hl := Real.log_le_log (Real.exp_pos (-1)) hgt.le
            rw [Real.log_exp] at hl
            linarith
          have hprior : modularSum w (M t) ≤ modularSum w S_opt := by
            calc
              modularSum w (M t) ≤ modularSum w S_opt * (-Real.log (1 - g (M t))) := hlog
              _ ≤ modularSum w S_opt * 1 := mul_le_mul_of_nonneg_left hlog_le_one hopt_cost_nonneg
              _ = modularSum w S_opt := mul_one _
          have hlast_frac : marginalGain g (M t) uStar / (1 - g (M t)) ≤ 1 := by
            rw [div_le_one hR_pos]
            unfold marginalGain
            linarith [hg1 (insert uStar (M t))]
          have hlast : w uStar ≤ modularSum w S_opt := by
            calc
              w uStar ≤ modularSum w S_opt * (marginalGain g (M t) uStar / (1 - g (M t))) := hwu_le
              _ ≤ modularSum w S_opt * 1 := mul_le_mul_of_nonneg_left hlast_frac hopt_cost_nonneg
              _ = modularSum w S_opt := mul_one _
          linarith
        · right
          push Not at hcross
          have hR_next_pos : 0 < 1 - g (M (t + 1)) := by
            have := Real.exp_pos (-1)
            linarith
          have hratio_pos : 0 < (1 - g (M (t + 1))) / (1 - g (M t)) :=
            div_pos hR_next_pos hR_pos
          have hlog_step :
              marginalGain g (M t) uStar / (1 - g (M t)) ≤
                (-Real.log (1 - g (M (t + 1)))) - (-Real.log (1 - g (M t))) := by
            have hle_sub := Real.log_le_sub_one_of_pos hratio_pos
            rw [Real.log_div hR_next_pos.ne' hR_pos.ne'] at hle_sub
            have hmg_eq : marginalGain g (M t) uStar / (1 - g (M t)) =
                1 - (1 - g (M (t + 1))) / (1 - g (M t)) := by
              rw [hnext]
              unfold marginalGain
              field_simp [hR_pos.ne']
              ring
            linarith
          refine ⟨hcross, ?_, ?_⟩
          · have hmul := mul_le_mul_of_nonneg_left hlog_step hopt_cost_nonneg
            linarith
          · rw [hnext, Finset.card_insert_of_notMem huStar_notMem, hcard]
  rcases hinv (Fintype.card α) with ⟨hdone, hcost⟩ | ⟨hlt, _, hcard⟩
  · exact ⟨hdone, hcost⟩
  · exfalso
    have heq : M (Fintype.card α) = Finset.univ := Finset.eq_univ_of_card _ hcard
    have h1 : g S_opt ≤ g (M (Fintype.card α)) := by
      rw [heq]
      exact hmono (Finset.subset_univ S_opt)
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith

end GreedyRepair

/-! ## Full Bi-Criteria Multi-Submodular Cover Algorithm and Theorems (`Th:1`, L292–294) -/

section BiCriteriaAlgorithm

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Deterministic post-rounding repair step: for every objective `j` with
`g j S < 1 - e^{-1} - ε`, adds the cost-effective greedy repair set `M_j` (`Algo:2` Lines 8–14,
repaired to use ratio-greedy). -/
noncomputable def repairUncovered (g : ι → Finset α → ℝ) (w : α → ℝ) (ε : ℝ)
    (S : Finset α) : Finset α :=
  S ∪ (@Finset.filter ι (fun j : ι => g j S < 1 - Real.exp (-1) - ε)
    (Classical.decPred _) Finset.univ).biUnion
      fun j => costEffectiveGreedyRepair (g j) w

/-- Full randomized bi-criteria Multi-Submodular Cover algorithm (`Algo:2` repaired):
independent union rounding of a fractional solution `y` for `L` rounds followed by
cost-effective greedy repair of any uncovered objective. -/
noncomputable def biCriteriaMultiCoverPMF (g : ι → Finset α → ℝ) (w : α → ℝ)
    (y : α → ℝ) (hy : y ∈ unitCube α) (L : ℕ) (ε : ℝ) : PMF (Finset α) :=
  (unionRoundingPMF y hy L).map (repairUncovered g w ε)

/-- **Bi-Criteria Approximation Theorem for `r`-Sparse Multi-Submodular Cover** (repaired
**Theorem `Th:1`**, `main.tex:211-213`, and **Theorem at `main.tex:292-294`**, citing Chekuri
et al. 2022): given an `r`-sparse (`r ≥ 1`) instance of Multi-Submodular Cover with normalized
monotone submodular objectives `f_j`, positive thresholds `k_j`, positive costs `w`, feasible
optimal solution `S_opt`, `ε ∈ (0, 1 / 2]`, and any valid multi-constraint continuous greedy LP
trace at budget `B = w(S_opt)`, `biCriteriaMultiCoverPMF` returns a random set `S_out` such that:
1. Every `S_out` in the support satisfies `f_j(S_out) ≥ (1 - e^{-1} - ε) k_j` for all `j`
   (probability `1`, hence with high probability).
2. `E[w(S_out)] ≤ ((2 / ε) * Real.log r + 3) * w(S_opt)`. -/
theorem biCriteriaMultiCover_approx
    {f : ι → Finset α → ℝ}
    (hf0 : ∀ j, f j ∅ = 0)
    (hmono : ∀ j, Monotone (f j))
    (hsub : ∀ j, IsSubmodular (f j))
    {k : ι → ℝ} (hk : ∀ j, 0 < k j)
    {w : α → ℝ} (hw : ∀ e, 0 < w e)
    {r : ℕ} (hr : 1 ≤ r) (hsparse : IsRSparse f r)
    {S_opt : Finset α} (hopt : ∀ j, k j ≤ f j S_opt)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {dirs : ℕ → α → ℝ}
    (htrace : IsMultiCoverLPTrace (fun j => truncNorm (f j) (k j)) w (modularSum w S_opt)
      (max 1 (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * (ε / 2))))) dirs) :
    let g := fun j => truncNorm (f j) (k j)
    let K := max 1 (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * (ε / 2))))
    let yK := continuousGreedyLoop (1 / (K : ℝ)) dirs K
    let L := roundingRounds r (ε / 2)
    ∃ hyK : yK ∈ unitCube α,
      let μ := biCriteriaMultiCoverPMF g w yK hyK L ε
      (∀ S_out ∈ μ.support, ∀ j : ι, (1 - Real.exp (-1) - ε) * k j ≤ f j S_out) ∧
      ∑ S_out : Finset α, (μ S_out).toReal * modularSum w S_out ≤
        ((2 / ε) * Real.log (r : ℝ) + 3) * modularSum w S_opt := by
  classical
  intro g K yK L
  have hη0 : 0 < ε / 2 := by linarith
  have hη4 : ε / 2 ≤ 1 / 4 := by linarith
  have hη1 : ε / 2 < 1 := by linarith
  have hw_nonneg : ∀ e, 0 ≤ w e := fun e => (hw e).le
  have hg0 : ∀ j, g j ∅ = 0 := fun j => truncNorm_empty (hf0 j) (k j)
  have hg_mono : ∀ j, Monotone (g j) := fun j => monotone_truncNorm (hmono j) (hk j)
  have hg_sub : ∀ j, IsSubmodular (g j) := fun j => isSubmodular_truncNorm (hsub j) (hmono j) (hk j)
  have hg1 : ∀ j S, g j S ≤ 1 := fun j S => truncNorm_le_one (f j) (k j) S
  have hfrac := multiCoverFractional_approx hg0 hg_mono hg_sub hg1 hw_nonneg hη0 htrace
  refine ⟨hfrac.1, ?_, ?_⟩
  · -- Part 1: Every set in the support covers every objective to factor (1 - e^{-1} - ε).
    intro S_out hsupp j
    unfold biCriteriaMultiCoverPMF at hsupp
    rw [PMF.mem_support_map_iff] at hsupp
    obtain ⟨S, _, rfl⟩ := hsupp
    refine mul_le_of_le_truncNorm (hk j) ?_
    by_cases hcov : g j S < 1 - Real.exp (-1) - ε
    · have hopt_j : g j S_opt = 1 := truncNorm_eq_one_of_le (hk j) (hopt j)
      have hrep := (costEffectiveGreedyRepair_spec (hg0 j) (hg_mono j) (hg_sub j) (hg1 j) hw
        hopt_j).1
      have hsub_rep : costEffectiveGreedyRepair (g j) w ⊆ repairUncovered g w ε S := by
        unfold repairUncovered
        have hjmem : j ∈ @Finset.filter ι (fun j : ι => g j S < 1 - Real.exp (-1) - ε)
            (Classical.decPred _) Finset.univ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcov⟩
        exact (Finset.subset_biUnion_of_mem (fun j => costEffectiveGreedyRepair (g j) w)
          hjmem).trans Finset.subset_union_right
      have hle := hg_mono j hsub_rep
      linarith
    · push Not at hcov
      have hsub_S : S ⊆ repairUncovered g w ε S := Finset.subset_union_left
      exact hcov.trans (hg_mono j hsub_S)
  · -- Part 2: Expected cost bound via union rounding + r-sparsity repair projection.
    unfold biCriteriaMultiCoverPMF
    rw [Cslib.Probability.PMF.sum_map_mul]
    obtain ⟨proj, _, hproj_eq, hproj_cost⟩ :=
      sum_cost_activeSupport_le_mul (isRSparse_truncNorm hsparse k) hw_nonneg S_opt
    have hrep_cost : ∀ j : ι,
        modularSum w (costEffectiveGreedyRepair (g j) w) ≤ 2 * modularSum w (proj j) := by
      intro j
      have hopt_proj : g j (proj j) = 1 := by
        change truncNorm (f j) (k j) (proj j) = 1
        rw [hproj_eq j]
        exact truncNorm_eq_one_of_le (hk j) (hopt j)
      exact (costEffectiveGreedyRepair_spec (hg0 j) (hg_mono j) (hg_sub j) (hg1 j) hw
        hopt_proj).2
    have hpointwise : ∀ S : Finset α,
        modularSum w (repairUncovered g w ε S) ≤
          modularSum w S +
            ∑ j : ι, if g j S < 1 - Real.exp (-1) - ε then
              2 * modularSum w (proj j) else 0 := by
      intro S
      unfold repairUncovered
      set bad : Finset ι :=
        @Finset.filter ι (fun j : ι => g j S < 1 - Real.exp (-1) - ε)
          (Classical.decPred _) Finset.univ
      have h1 : modularSum w (S ∪ bad.biUnion fun j => costEffectiveGreedyRepair (g j) w) ≤
          modularSum w S +
            modularSum w (bad.biUnion fun j => costEffectiveGreedyRepair (g j) w) := by
        unfold modularSum
        have hu := Finset.sum_union_inter (s₁ := S)
          (s₂ := bad.biUnion fun j => costEffectiveGreedyRepair (g j) w) (f := w)
        have hinter : 0 ≤ ∑ x ∈ S ∩ (bad.biUnion fun j => costEffectiveGreedyRepair (g j) w),
            w x :=
          Finset.sum_nonneg fun x _ => hw_nonneg x
        linarith
      refine h1.trans (add_le_add_right ?_ _)
      have h2 :
          modularSum w (bad.biUnion fun j => costEffectiveGreedyRepair (g j) w) ≤
            ∑ j ∈ bad, modularSum w (costEffectiveGreedyRepair (g j) w) := by
        unfold modularSum
        exact sum_biUnion_le_sum hw_nonneg _ _
      refine h2.trans ?_
      dsimp only [bad]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : g j S < 1 - Real.exp (-1) - ε
      · simp only [hj, ↓reduceIte]
        exact hrep_cost j
      · simp only [hj, ↓reduceIte]
        exact le_rfl
    have hexp_le :
        ∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal *
            modularSum w (repairUncovered g w ε S) ≤
          (∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal * modularSum w S) +
            ∑ j : ι, (2 * modularSum w (proj j)) *
              ((unionRoundingPMF yK hfrac.1 L).toOuterMeasure
                {S | g j S < 1 - Real.exp (-1) - ε}).toReal := by
      calc
        ∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal *
              modularSum w (repairUncovered g w ε S)
            ≤ ∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal *
                (modularSum w S + ∑ j : ι, if g j S < 1 - Real.exp (-1) - ε then
                  2 * modularSum w (proj j) else 0) :=
              Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpointwise S)
                ENNReal.toReal_nonneg
        _ = (∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal * modularSum w S) +
              ∑ S : Finset α, ∑ j : ι,
                if g j S < 1 - Real.exp (-1) - ε then
                  (unionRoundingPMF yK hfrac.1 L S).toReal * (2 * modularSum w (proj j))
                else 0 := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
        _ = (∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal * modularSum w S) +
              ∑ j : ι, (2 * modularSum w (proj j)) *
                ((unionRoundingPMF yK hfrac.1 L).toOuterMeasure
                  {S | g j S < 1 - Real.exp (-1) - ε}).toReal := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              simp only [Set.mem_ofPred_eq]
              split_ifs <;> ring
    have hround_bounds := roundingRounds_bounds hr hη0 hη1
    have hround_cost :
        ∑ S : Finset α, (unionRoundingPMF yK hfrac.1 L S).toReal * modularSum w S ≤
          (L : ℝ) * modularSum w S_opt := by
      refine (expected_cost_unionRoundingPMF_le yK hfrac.1 L hw_nonneg).trans ?_
      exact mul_le_mul_of_nonneg_left hfrac.2.1 (Nat.cast_nonneg L)
    have hrepair_cost :
        ∑ j : ι, (2 * modularSum w (proj j)) *
            ((unionRoundingPMF yK hfrac.1 L).toOuterMeasure
              {S | g j S < 1 - Real.exp (-1) - ε}).toReal ≤
          2 * modularSum w S_opt := by
      have hfail_j : ∀ j : ι,
          ((unionRoundingPMF yK hfrac.1 L).toOuterMeasure
            {S | g j S < 1 - Real.exp (-1) - ε}).toReal ≤ 1 / (r : ℝ) := by
        intro j
        have h1 := unionRoundingPMF_fail_prob_le (hg_mono j) (hg1 j) hfrac.1 hη0 hη4
          (hfrac.2.2 j) L
        have hev : {S : Finset α | g j S < 1 - Real.exp (-1) - 2 * (ε / 2)} =
            {S : Finset α | g j S < 1 - Real.exp (-1) - ε} := by
          ext S
          simp only [Set.mem_ofPred_eq]
          ring_nf
        rw [hev] at h1
        exact h1.trans hround_bounds.1
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      calc
        ∑ j : ι, (2 * modularSum w (proj j)) *
              ((unionRoundingPMF yK hfrac.1 L).toOuterMeasure
                {S | g j S < 1 - Real.exp (-1) - ε}).toReal
            ≤ ∑ j : ι, (2 * modularSum w (proj j)) * (1 / (r : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfail_j j) ?_
              have : 0 ≤ modularSum w (proj j) := Finset.sum_nonneg fun e _ => hw_nonneg e
              linarith
        _ = (2 / (r : ℝ)) * ∑ j : ι, modularSum w (proj j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (2 / (r : ℝ)) * ((r : ℝ) * modularSum w S_opt) :=
              mul_le_mul_of_nonneg_left hproj_cost (by positivity)
        _ = 2 * modularSum w S_opt := by field_simp
    have hL_le : (L : ℝ) ≤ (2 / ε) * Real.log (r : ℝ) + 1 := by
      have h2 := hround_bounds.2
      have heq : Real.log (r : ℝ) / (ε / 2) = (2 / ε) * Real.log (r : ℝ) := by
        field_simp
      linarith
    have hopt_nonneg : 0 ≤ modularSum w S_opt := Finset.sum_nonneg fun e _ => hw_nonneg e
    have hL_mul : (L : ℝ) * modularSum w S_opt ≤
        ((2 / ε) * Real.log (r : ℝ) + 1) * modularSum w S_opt :=
      mul_le_mul_of_nonneg_right hL_le hopt_nonneg
    linarith

omit [Fintype ι] in
/-- Existential form of the repaired **Theorem `Th:1`** (`main.tex:211-213`) and **Theorem at
`main.tex:292-294`**: for any `r`-sparse (`r ≥ 1`) Multi-Submodular Cover instance with a feasible
solution `S_opt` and `ε ∈ (0, 1 / 2]`, there exists a randomized algorithm (`PMF (Finset α)`)
achieving `(1 - e^{-1} - ε) k_j` coverage for every `j` with probability `1` and expected cost at
most `((2 / ε) * Real.log r + 3) * w(S_opt)`. -/
theorem exists_biCriteriaMultiCover_approx [Finite ι]
    {f : ι → Finset α → ℝ}
    (hf0 : ∀ j, f j ∅ = 0)
    (hmono : ∀ j, Monotone (f j))
    (hsub : ∀ j, IsSubmodular (f j))
    {k : ι → ℝ} (hk : ∀ j, 0 < k j)
    {w : α → ℝ} (hw : ∀ e, 0 < w e)
    {r : ℕ} (hr : 1 ≤ r) (hsparse : IsRSparse f r)
    {S_opt : Finset α} (hopt : ∀ j, k j ≤ f j S_opt)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ μ : PMF (Finset α),
      (∀ S_out ∈ μ.support, ∀ j : ι, (1 - Real.exp (-1) - ε) * k j ≤ f j S_out) ∧
      ∑ S_out : Finset α, (μ S_out).toReal * modularSum w S_out ≤
        ((2 / ε) * Real.log (r : ℝ) + 3) * modularSum w S_opt := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let g := fun j => truncNorm (f j) (k j)
  let K := max 1 (Nat.ceil ((Fintype.card α : ℝ) ^ 2 / (2 * (ε / 2))))
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨dirs, htrace⟩ := exists_multiCoverLPTrace
    (fun j => monotone_truncNorm (hmono j) (hk j))
    (fun j => isSubmodular_truncNorm (hsub j) (hmono j) (hk j))
    le_rfl (fun j => truncNorm_eq_one_of_le (hk j) (hopt j)) hKpos
  obtain ⟨hyK, hcov, hcost⟩ :=
    biCriteriaMultiCover_approx hf0 hmono hsub hk hw hr hsparse hopt hε0 hε2 htrace
  exact ⟨biCriteriaMultiCoverPMF g w (continuousGreedyLoop (1 / (K : ℝ)) dirs K) hyK
    (roundingRounds r (ε / 2)) ε, hcov, hcost⟩

/-- **Common Multi-Product Billboard Slot Selection Bi-Criteria Guarantee** (`main.tex:292-294`):
instantiation of `exists_biCriteriaMultiCover_approx` to `BillboardAdvertisement`. -/
theorem commonSlotSelection_bicriteria_approx
    {Slot User Prod Loc : Type*} [Fintype Slot] [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc)
    (hslots : ba.slots = Finset.univ)
    {k : Prod → ℝ} (hk : ∀ j ∈ ba.products, 0 < k j)
    {r : ℕ} (hr : 1 ≤ r)
    (hsparse : IsRSparse (fun j : {p // p ∈ ba.products} => productInfluence ba j.1) r)
    {S_opt : Finset Slot} (hopt : IsCommonFeasible ba k S_opt)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ μ : PMF (Finset Slot),
      (∀ S_out ∈ μ.support, ∀ j ∈ ba.products,
        (1 - Real.exp (-1) - ε) * k j ≤ productInfluence ba j S_out) ∧
      ∑ S_out : Finset Slot, (μ S_out).toReal * modularSum ba.cost S_out ≤
        ((2 / ε) * Real.log (r : ℝ) + 3) * modularSum ba.cost S_opt := by
  have hw : ∀ s : Slot, 0 < ba.cost s := fun s => ba.cost_pos s (hslots ▸ Finset.mem_univ s)
  have hopt_cov : ∀ j ∈ ba.products, k j ≤ productInfluence ba j S_opt :=
    ((isCommonFeasible_iff ba k S_opt).mp hopt).2
  obtain ⟨μ, hcov, hcost⟩ := exists_biCriteriaMultiCover_approx
    (f := fun j : {p // p ∈ ba.products} => productInfluence ba j.1)
    (fun j => productInfluence_empty ba j.1)
    (fun j => monotone_productInfluence ba j.1)
    (fun j => isSubmodular_productInfluence ba j.1)
    (fun j => hk j.1 j.2)
    hw hr hsparse
    (fun j => hopt_cov j.1 j.2)
    hε0 hε2
  exact ⟨μ, fun S hS j hj => hcov S hS ⟨j, hj⟩, hcost⟩

end BiCriteriaAlgorithm

/-! ## Case-1 Repair Witnesses (`main.tex:212` and `Algo:2` Line 11, `main.tex:283`) -/

section RepairWitnesses

/-- **Formalization Note Witness for `Th:1` (`main.tex:212`)**: the literal clause
`E[w(S)] ≥ C * (1 / ε) * ln r` without the multiplicative factor `OPT` fails for any positive
constant `C > 0` on a valid `2`-sparse Multi-Submodular Cover instance with scaled costs. -/
theorem counterexample_theorem1_literal_ge {C : ℝ} (hC : 0 < C) :
    ∃ (w : Fin 2 → ℝ) (f : Fin 2 → Finset (Fin 2) → ℝ) (k : Fin 2 → ℝ) (S_opt : Finset (Fin 2)),
      (∀ e, 0 < w e) ∧
      (∀ j, f j ∅ = 0 ∧ Monotone (f j) ∧ IsSubmodular (f j)) ∧
      (∀ j, 0 < k j) ∧
      IsRSparse f 2 ∧
      (∀ j, k j ≤ f j S_opt) ∧
      ∀ S : Finset (Fin 2), modularSum w S < C * ((1 / (1 / 4 : ℝ)) * Real.log (2 : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c : ℝ := C * ((1 / (1 / 4 : ℝ)) * Real.log (2 : ℝ)) / 4
  have hc_pos : 0 < c := by positivity
  refine ⟨fun _ => c, fun _ S => (S.card : ℝ), fun _ => 1, Finset.univ,
    fun _ => hc_pos, ?_, fun _ => zero_lt_one, ?_, ?_, ?_⟩
  · intro _
    refine ⟨by simp, fun A B hAB => Nat.cast_le.mpr (Finset.card_le_card hAB), fun A B => ?_⟩
    dsimp only
    exact_mod_cast (Finset.card_union_add_card_inter A B).le
  · rw [isRSparse_iff]
    intro _
    exact ⟨Finset.univ, by simp, fun j _ => Finset.mem_univ j⟩
  · intro _
    simp
  · intro S
    have hcard : (S.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_univ S).trans (by simp)
    unfold modularSum
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hle : (S.card : ℝ) * c ≤ 2 * c := mul_le_mul_of_nonneg_right hcard hc_pos.le
    have h4c : 4 * c = C * ((1 / (1 / 4 : ℝ)) * Real.log (2 : ℝ)) := by
      dsimp only [c]; ring
    linarith

/-- One step of literal unweighted greedy repair from `Algo:2` Line 11 (`main.tex:283`), picking
the slot maximizing `I_j(M ∪ {u}) - I_j(M)` without dividing by cost `w(u)`. -/
noncomputable def unweightedFirstSlot {Slot User Prod Loc : Type*}
    [DecidableEq Slot] [DecidableEq Loc]
    (ba : BillboardAdvertisement Slot User Prod Loc) (j : Prod) (s₀ s₁ : Slot) : Slot :=
  if productInfluence ba j {s₁} ≤ productInfluence ba j {s₀} then s₀ else s₁

/-- **Formalization Note Witness for `Algo:2` Line 11 (`main.tex:283`)**: for every target factor
`C > 0`, there is a non-degenerate `1`-sparse `BillboardAdvertisement` with two slots `s₀, s₁`
(positive sizes and positive costs), one product, and one user, where:
- the optimal solution `{s₁}` achieves influence `3/4 > 1 - e^{-1}` at cost `OPT = 1`;
- unweighted marginal-gain greedy (`Algo:2` Line 11) strictly prefers `s₀` (influence `1 > 3/4`),
  incurring cost `C + 2 > C · OPT`. -/
theorem counterexample_algo2_unweighted_repair {C : ℝ} (hC : 0 < C) :
    ∃ ba : BillboardAdvertisement (Fin 2) (Fin 1) (Fin 1) (Fin 1),
      ba.slots = Finset.univ ∧
      ba.products = Finset.univ ∧
      IsRSparse (fun j : {p // p ∈ ba.products} => productInfluence ba j.1) 1 ∧
      (1 - Real.exp (-1) ≤ productInfluence ba 0 {1}) ∧
      (modularSum ba.cost {1} = 1) ∧
      (productInfluence ba 0 {1} < productInfluence ba 0 {0}) ∧
      C * modularSum ba.cost {1} < modularSum ba.cost {unweightedFirstSlot ba 0 0 1} := by
  let ba : BillboardAdvertisement (Fin 2) (Fin 1) (Fin 1) (Fin 1) :=
    { slots := Finset.univ
      users := Finset.univ
      products := Finset.univ
      slotLoc := fun _ => 0
      slotSize := fun s => if s = 0 then 4 else 3
      userLocAt := fun _ _ => 0
      relevantUsers := fun _ => Finset.univ
      relevantUsers_subset := fun _ => Finset.Subset.refl _
      slotSize_nonneg := fun s _ => by fin_cases s <;> norm_num
      cost := fun s => if s = 0 then C + 2 else 1
      cost_pos := fun s _ => by
        fin_cases s
        · simp only [Fin.zero_eta, ↓reduceIte]; linarith
        · simp }
  have hmax : maxSlotSize ba = 4 := by
    rw [maxSlotSize_eq_sup' ba Finset.univ_nonempty]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun s _ => ?_
      fin_cases s <;> norm_num [ba]
    · have h0 : ba.slotSize 0 ≤ Finset.univ.sup' Finset.univ_nonempty ba.slotSize :=
        Finset.le_sup' ba.slotSize (Finset.mem_univ (0 : Fin 2))
      have hval : (4 : ℝ) = ba.slotSize 0 := by simp [ba]
      exact hval.le.trans h0
  have hp0 : influenceProb ba 0 0 = 1 := by
    rw [influenceProb_of_loc_eq ba (Finset.mem_univ 0) rfl, hmax]
    norm_num [ba]
  have hp1 : influenceProb ba 1 0 = 3 / 4 := by
    rw [influenceProb_of_loc_eq ba (Finset.mem_univ 1) rfl, hmax]
    norm_num [ba]
  have hrel : ba.relevantUsers 0 = {0} := by
    ext u
    fin_cases u
    simp [ba]
  have hI0 : productInfluence ba 0 {0} = 1 := by
    rw [productInfluence_singleton, hrel, Finset.sum_singleton, hp0]
  have hI1 : productInfluence ba 0 {1} = 3 / 4 := by
    rw [productInfluence_singleton, hrel, Finset.sum_singleton, hp1]
  have hexp_ge : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
    have hle := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2
    rw [← Real.exp_nat_mul] at hsq
    have hmul : ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [hmul] at hsq
    linarith
  refine ⟨ba, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isRSparse_iff]
    intro _
    exact ⟨Finset.univ, by simp [ba], fun j _ => Finset.mem_univ j⟩
  · rw [hI1]; linarith
  · simp [modularSum, ba]
  · rw [hI0, hI1]; norm_num
  · have hunw : unweightedFirstSlot ba 0 0 1 = 0 := by
      unfold unweightedFirstSlot
      rw [hI0, hI1]
      exact ite_eq_left (by norm_num)
    rw [hunw]
    simp [modularSum, ba]

end RepairWitnesses

end Papers.arxiv_2510_09050
