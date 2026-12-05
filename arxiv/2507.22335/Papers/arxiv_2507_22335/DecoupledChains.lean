module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2507_22335.TeamVariance

/-!
# Separately Controlled Stochastic Games and Local-Policy Marginal Decoupling

$n$-player stochastic game formulation, separately controlled chain and local-observation
assumptions, and exact trajectory/marginal decoupling theorems (`arXiv:2507.22335v1`):

1. **Separately controlled chains**: `IsSeparatelyControlled`, `isSeparatelyControlled_iff_exists`,
   `exists_not_isSeparatelyControlled`, `jointTransitionKernel`, and `separatelyControlledKernel`.
2. **Local observations**: `projLocalHistory`, `jointLocalHistoryEquiv`, and `jointHistoryPolicy`.
3. **Exact trajectory factorization and marginalization**: `productStateDist`, `marginalStateDist`,
   `historyDist_productStateDist`, `sum_historyDist_jointHistoryPolicy_proj`,
   `sum_stateActionDist_jointHistoryPolicy`, `historyStageCost_jointHistoryPolicy_sum`, and
   `historyCesaroAvg_jointHistoryPolicy_sum` for arbitrary (possibly correlated) initial laws `ν`.
4. **Joint-game team mean, pseudo variance, and variance decoupling**: `jointTeamHistoryMean`,
   `jointTeamHistoryPseudoVar`, `jointTeamHistoryVar`, their Cesàro convergence and equality with
   `teamHistoryMean`, `teamHistoryPseudoVar`, `teamHistoryVar`, and
   `jointTeamHistoryVar_eq_sum_var_add_between`, proved under standard Lean axioms.

## Main declarations

* `IsSeparatelyControlled`, `isSeparatelyControlled_iff_exists`,
  `exists_not_isSeparatelyControlled`, `jointTransitionKernel`,
  `separatelyControlledKernel`, `projLocalHistory`, `jointLocalHistoryEquiv`,
  `jointHistoryPolicy`.
* `productStateDist`, `marginalStateDist`, `historyDist_productStateDist`,
  `sum_historyDist_jointHistoryPolicy_proj`, `sum_stateActionDist_jointHistoryPolicy`,
  `historyStageCost_jointHistoryPolicy_sum`, `historyCesaroAvg_jointHistoryPolicy_sum`.
* `jointTeamHistoryMean`, `jointTeamHistoryPseudoVar`, `jointTeamHistoryVar`,
  `jointTeamHistoryMean_eq_teamHistoryMean`, `jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar`,
  `jointTeamHistoryVar_eq_teamHistoryVar`, `jointTeamHistoryVar_eq_sum_var_add_between`,
  `jointTeamHistoryVar_eq_jointTeamHistoryPseudoVar_sub`,
  `jointTeamHistoryVar_eq_sum_pseudoVar_sub`, `jointTeamHistoryMean_productStateDist`,
  `jointTeamHistoryPseudoVar_productStateDist`, `jointTeamHistoryVar_productStateDist`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* `\label{section_model}`: `IsSeparatelyControlled`,
  `jointTransitionKernel`, `separatelyControlledKernel`, `projLocalHistory`, `jointHistoryPolicy`.
* `\label{section_model}`
  and `\label{section_result}`:
  `jointTeamHistoryMean`, `jointTeamHistoryPseudoVar`, `jointTeamHistoryVar`,
  `sum_historyDist_jointHistoryPolicy_proj`, `sum_stateActionDist_jointHistoryPolicy`,
  `jointTeamHistoryMean_eq_teamHistoryMean`, `jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar`,
  `jointTeamHistoryVar_eq_teamHistoryVar`, `jointTeamHistoryVar_eq_sum_var_add_between`,
  `jointTeamHistoryVar_eq_jointTeamHistoryPseudoVar_sub`,
  `jointTeamHistoryVar_eq_sum_pseudoVar_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

private lemma ite_mul_zero (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then a * b else 0) = a * if p then b else 0 := by split_ifs <;> ring

private lemma ite_mul_three (p : Prop) [Decidable p] (a b c : ℝ) :
    (if p then a * b * c else 0) = a * (if p then b else 0) * c := by split_ifs <;> ring

private lemma ite_sum {α : Type*} (s : Finset α) (p : Prop) [Decidable p] (f : α → ℝ) :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by split_ifs <;> simp

private lemma sum_ite_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (i : ι) [DecidableEq (α i)] (f : ∀ j, α j → ℝ)
    (hf : ∀ j, j ≠ i → ∑ x : α j, f j x = 1) (x_i : α i) :
    (∑ x : ∀ j, α j, if x i = x_i then ∏ j : ι, f j (x j) else 0) = f i x_i := by
  classical
  let g : ∀ j, α j → ℝ := fun j y ↦
    if h : j = i then (if y = h ▸ x_i then f j y else 0) else f j y
  have hpoint (x : ∀ j, α j) :
      (if x i = x_i then ∏ j : ι, f j (x j) else 0) = ∏ j : ι, g j (x j) := by
    by_cases hx : x i = x_i
    · rw [ite_eq_left hx]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      by_cases hj : j = i
      · subst hj; simp [hx]
      · simp [hj]
    · rw [ite_eq_right hx]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hx])
  simp_rw [hpoint]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ y : α i, g i y = f i x_i := by
    rw [Finset.sum_eq_single x_i (fun y _ hy ↦ by simp [g, hy])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp [g]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ y : α j, g j y = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hjne := Finset.ne_of_mem_erase hj; simpa [g, hjne] using hf j hjne
  rw [hi, hrest, mul_one]

/-! ### 1. Separately Controlled Chains and Joint Transition Kernels -/

section SeparatelyControlled

variable {ι : Type*} {S A : ι → Type*}

/-- **Separately controlled chains**: per-player transition probabilities `p` and rewards `R`
depend on the joint state and joint action only through player `i`'s coordinate `(s i, a i)`. -/
def IsSeparatelyControlled (p : ∀ i, S i → (∀ j, A j) → S i → ℝ)
    (R : ι → (∀ j, S j) → (∀ j, A j) → ℝ) : Prop :=
  (∀ (i : ι) (s_i s'_i : S i) (a b : ∀ j, A j), a i = b i → p i s_i a s'_i = p i s_i b s'_i) ∧
    (∀ (i : ι) (s t : ∀ j, S j) (a b : ∀ j, A j), s i = t i → a i = b i → R i s a = R i t b)

lemma isSeparatelyControlled_def (p : ∀ i, S i → (∀ j, A j) → S i → ℝ)
    (R : ι → (∀ j, S j) → (∀ j, A j) → ℝ) :
    IsSeparatelyControlled p R =
      ((∀ (i : ι) (s_i s'_i : S i) (a b : ∀ j, A j),
          a i = b i → p i s_i a s'_i = p i s_i b s'_i) ∧
        (∀ (i : ι) (s t : ∀ j, S j) (a b : ∀ j, A j),
          s i = t i → a i = b i → R i s a = R i t b)) := rfl
@[simp, grind =]
lemma isSeparatelyControlled_iff (p : ∀ i, S i → (∀ j, A j) → S i → ℝ)
    (R : ι → (∀ j, S j) → (∀ j, A j) → ℝ) :
    IsSeparatelyControlled p R ↔
      (∀ (i : ι) (s_i s'_i : S i) (a b : ∀ j, A j),
          a i = b i → p i s_i a s'_i = p i s_i b s'_i) ∧
        (∀ (i : ι) (s t : ∀ j, S j) (a b : ∀ j, A j),
          s i = t i → a i = b i → R i s a = R i t b) := Iff.rfl

/-- On nonempty state and action spaces, `IsSeparatelyControlled p R` holds iff `p` and `R` factor
through local transition kernels `P` and local reward functions `r`. -/
theorem isSeparatelyControlled_iff_exists [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (p : ∀ i, S i → (∀ j, A j) → S i → ℝ) (R : ι → (∀ j, S j) → (∀ j, A j) → ℝ) :
    IsSeparatelyControlled p R ↔
      ∃ (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ),
        (∀ i s_i a s'_i, p i s_i a s'_i = P i s_i (a i) s'_i) ∧
          (∀ i s a, R i s a = r i (s i) (a i)) := by
  classical
  refine ⟨fun ⟨hp, hR⟩ ↦ ?_, fun ⟨P, r, hP, hr⟩ ↦
    ⟨fun i s_i s'_i a b hab ↦ by rw [hP, hP, hab],
      fun i s t a b hst hab ↦ by rw [hr, hr, hst, hab]⟩⟩
  let s₀ : ∀ j, S j := fun j ↦ Classical.arbitrary (S j)
  let a₀ : ∀ j, A j := fun j ↦ Classical.arbitrary (A j)
  exact ⟨fun i s_i a_i s'_i ↦ p i s_i (Function.update a₀ i a_i) s'_i,
    fun i s_i a_i ↦ R i (Function.update s₀ i s_i) (Function.update a₀ i a_i),
    fun i s_i a s'_i ↦ hp i s_i s'_i a _ (by simp),
    fun i s a ↦ hR i s _ a _ (by simp) (by simp)⟩

/-- Product joint transition kernel `∏ i, p i (s i) a (s' i)` of an `ι`-player stochastic game. -/
def jointTransitionKernel [Fintype ι] (p : ∀ i, S i → (∀ j, A j) → S i → ℝ)
    (s : ∀ i, S i) (a : ∀ i, A i) (s' : ∀ i, S i) : ℝ := ∏ i : ι, p i (s i) a (s' i)

lemma jointTransitionKernel_def [Fintype ι] (p : ∀ i, S i → (∀ j, A j) → S i → ℝ) :
    jointTransitionKernel p = fun s a s' ↦ ∏ i : ι, p i (s i) a (s' i) := rfl
@[simp, grind =]
lemma jointTransitionKernel_apply [Fintype ι] (p : ∀ i, S i → (∀ j, A j) → S i → ℝ)
    (s : ∀ i, S i) (a : ∀ i, A i) (s' : ∀ i, S i) :
    jointTransitionKernel p s a s' = ∏ i : ι, p i (s i) a (s' i) := rfl

/-- If each `p i` is an MDP transition kernel, then `jointTransitionKernel p` is an MDP transition
kernel on `∀ i, S i`. -/
theorem isMDPTransitionKernel_jointTransitionKernel [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] {p : ∀ i, S i → (∀ j, A j) → S i → ℝ}
    (hp : ∀ i, IsMDPTransitionKernel (p i)) :
    IsMDPTransitionKernel (jointTransitionKernel p) := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ Finset.prod_nonneg fun i _ ↦ (hp i).nonneg (s i) a (s' i), fun s ↦ ?_⟩
  simp_rw [jointTransitionKernel_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hp i).sum_eq_one (s i) a

/-- Factorized joint transition kernel `∏ i, P i (s i) (a i) (s' i)` of separately controlled MDPs.
-/
def separatelyControlledKernel [Fintype ι] (P : ∀ i, S i → A i → S i → ℝ)
    (s : ∀ i, S i) (a : ∀ i, A i) (s' : ∀ i, S i) : ℝ := ∏ i : ι, P i (s i) (a i) (s' i)

lemma separatelyControlledKernel_def [Fintype ι] (P : ∀ i, S i → A i → S i → ℝ) :
    separatelyControlledKernel P = fun s a s' ↦ ∏ i : ι, P i (s i) (a i) (s' i) := rfl
@[simp, grind =]
lemma separatelyControlledKernel_apply [Fintype ι] (P : ∀ i, S i → A i → S i → ℝ)
    (s : ∀ i, S i) (a : ∀ i, A i) (s' : ∀ i, S i) :
    separatelyControlledKernel P s a s' = ∏ i : ι, P i (s i) (a i) (s' i) := rfl

/-- If every local kernel `P i` is an MDP transition kernel, then `separatelyControlledKernel P` is
an MDP transition kernel on `∀ i, S i`. -/
theorem isMDPTransitionKernel_separatelyControlledKernel [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] {P : ∀ i, S i → A i → S i → ℝ} (hP : ∀ i, IsMDPTransitionKernel (P i)) :
    IsMDPTransitionKernel (separatelyControlledKernel P) :=
  isMDPTransitionKernel_jointTransitionKernel fun i ↦ isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s_i s'_i ↦ (hP i).nonneg s_i (a i) s'_i, fun s_i ↦ (hP i).sum_eq_one s_i (a i)⟩

/-- Identification of `jointTransitionKernel` with `separatelyControlledKernel` under local action
dependence. -/
theorem jointTransitionKernel_eq_separatelyControlledKernel [Fintype ι]
    {p : ∀ i, S i → (∀ j, A j) → S i → ℝ} {P : ∀ i, S i → A i → S i → ℝ}
    (hp : ∀ i s_i a s'_i, p i s_i a s'_i = P i s_i (a i) s'_i) :
    jointTransitionKernel p = separatelyControlledKernel P := by
  ext s a s'; simp_rw [jointTransitionKernel_apply, separatelyControlledKernel_apply, hp]

end SeparatelyControlled

/-- Negative `[Nontrivial]` witness: valid two-player MDP kernels and rewards violating
`IsSeparatelyControlled`. -/
theorem exists_not_isSeparatelyControlled :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      ∃ (p : Fin 2 → Fin 2 → (Fin 2 → Bool) → Fin 2 → ℝ)
        (R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Bool) → ℝ),
        (∀ i, IsMDPTransitionKernel (p i)) ∧ ¬ IsSeparatelyControlled p R := by
  refine ⟨inferInstance, inferInstance,
    fun _ s a s' ↦ if a 1 then (if s' = s then 1 else 0) else (if s' = s then 0 else 1),
    fun _ _ a ↦ if a 1 then 1 else 0,
    fun _ ↦ isMDPTransitionKernel_iff.mpr fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩, fun hSC ↦ ?_⟩
  · by_cases h1 : a 1 <;> fin_cases s <;> fin_cases s' <;> simp [h1]
  · by_cases h1 : a 1 <;> fin_cases s <;> simp [h1, Fin.sum_univ_two]
  · have hbad := hSC.1 0 0 0 (fun _ ↦ true) (fun j ↦ j == 0) rfl; norm_num at hbad

/-! ### 2. Local Observations and Decentralized Joint History Policies -/

section LocalObservations

variable {ι : Type*} {S A : ι → Type*}

/-- Coordinate projection extracting player `i`'s local history from a joint history. -/
def projLocalHistory {t : ℕ} (h : LocalHistory (∀ i, S i) (∀ i, A i) t) (i : ι) :
    LocalHistory (S i) (A i) t := (fun k ↦ ((h.1 k).1 i, (h.1 k).2 i), h.2 i)

lemma projLocalHistory_def {t : ℕ} (h : LocalHistory (∀ i, S i) (∀ i, A i) t) :
    projLocalHistory h = fun i ↦ (fun k ↦ ((h.1 k).1 i, (h.1 k).2 i), h.2 i) := rfl
@[simp, grind =]
lemma projLocalHistory_apply {t : ℕ} (h : LocalHistory (∀ i, S i) (∀ i, A i) t) (i : ι) :
    projLocalHistory h i = (fun k ↦ ((h.1 k).1 i, (h.1 k).2 i), h.2 i) := rfl

private lemma localHistorySuccEquiv_proj_symm (t : ℕ)
    (x : LocalHistory (∀ j, S j) (∀ j, A j) t × (∀ j, A j) × (∀ j, S j)) (i : ι) :
    localHistorySuccEquiv (S i) (A i) t
        (projLocalHistory ((localHistorySuccEquiv (∀ j, S j) (∀ j, A j) t).symm x) i) =
      (projLocalHistory x.1 i, x.2.1 i, x.2.2 i) := by
  rcases x with ⟨⟨seq, s⟩, a, s'⟩
  simp [localHistorySuccEquiv_symm_apply, localHistorySuccEquiv_apply]

/-- Equivalence between joint histories and profiles of player-wise local histories. -/
def jointLocalHistoryEquiv (S A : ι → Type*) (t : ℕ) :
    LocalHistory (∀ i, S i) (∀ i, A i) t ≃ ∀ i, LocalHistory (S i) (A i) t where
  toFun h i := projLocalHistory h i
  invFun f := (fun k ↦ (fun i ↦ ((f i).1 k).1, fun i ↦ ((f i).1 k).2), fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma jointLocalHistoryEquiv_apply (t : ℕ) (h : LocalHistory (∀ i, S i) (∀ i, A i) t) (i : ι) :
    jointLocalHistoryEquiv S A t h i = (fun k ↦ ((h.1 k).1 i, (h.1 k).2 i), h.2 i) := rfl
@[simp, grind =]
lemma jointLocalHistoryEquiv_symm_apply (t : ℕ) (f : ∀ i, LocalHistory (S i) (A i) t) :
    (jointLocalHistoryEquiv S A t).symm f =
      (fun k ↦ (fun i ↦ ((f i).1 k).1, fun i ↦ ((f i).1 k).2), fun i ↦ (f i).2) := rfl

/-- Decentralized joint history-dependent policy `∏ i, u i t (projLocalHistory h i) (a i)`. -/
def jointHistoryPolicy [Fintype ι] (u : ∀ i, HistoryPolicy (S i) (A i)) :
    HistoryPolicy (∀ i, S i) (∀ i, A i) := fun t h a ↦ ∏ i : ι, u i t (projLocalHistory h i) (a i)

lemma jointHistoryPolicy_def [Fintype ι] (u : ∀ i, HistoryPolicy (S i) (A i)) :
    jointHistoryPolicy u = fun t h a ↦ ∏ i : ι, u i t (projLocalHistory h i) (a i) := rfl
@[simp, grind =]
lemma jointHistoryPolicy_apply [Fintype ι] (u : ∀ i, HistoryPolicy (S i) (A i)) (t : ℕ)
    (h : LocalHistory (∀ i, S i) (∀ i, A i) t) (a : ∀ i, A i) :
    jointHistoryPolicy u t h a = ∏ i : ι, u i t (projLocalHistory h i) (a i) := rfl

/-- If every player's local policy `u i` is valid, then `jointHistoryPolicy u` is valid. -/
theorem isHistoryPolicy_jointHistoryPolicy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {u : ∀ i, HistoryPolicy (S i) (A i)} (hu : ∀ i, IsHistoryPolicy (u i)) :
    IsHistoryPolicy (jointHistoryPolicy u) := fun t h ↦ by
  rw [isProbDist_iff]
  refine ⟨fun a ↦ Finset.prod_nonneg fun i _ ↦ (hu i t _).nonneg (a i), ?_⟩
  simp_rw [jointHistoryPolicy_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hu i t _).sum_eq_one

end LocalObservations

/-! ### 3. Initial Distributions, Trajectory Factorization, and Exact Marginalization -/

section ProductDistribution

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}

/-- Product initial state distribution `∏ i, ν₀ i (s i)` across players. -/
def productStateDist (ν₀ : ∀ i, S i → ℝ) (s : ∀ i, S i) : ℝ := ∏ i : ι, ν₀ i (s i)

lemma productStateDist_def (ν₀ : ∀ i, S i → ℝ) :
    productStateDist ν₀ = fun s ↦ ∏ i : ι, ν₀ i (s i) := rfl
@[simp, grind =]
lemma productStateDist_apply (ν₀ : ∀ i, S i → ℝ) (s : ∀ i, S i) :
    productStateDist ν₀ s = ∏ i : ι, ν₀ i (s i) := rfl

/-- A product of per-player probability distributions is a joint probability distribution. -/
theorem isProbDist_productStateDist [DecidableEq ι] [∀ i, Fintype (S i)] {ν₀ : ∀ i, S i → ℝ}
    (hν₀ : ∀ i, IsProbDist (ν₀ i)) : IsProbDist (productStateDist ν₀) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ Finset.prod_nonneg fun i _ ↦ (hν₀ i).nonneg (s i), ?_⟩
  simp_rw [productStateDist_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hν₀ i).sum_eq_one

/-- **Exact trajectory product factorization** under `productStateDist ν₀`,
`separatelyControlledKernel P`, and `jointHistoryPolicy u`. -/
theorem historyDist_productStateDist (P : ∀ i, S i → A i → S i → ℝ) (ν₀ : ∀ i, S i → ℝ)
    (u : ∀ i, HistoryPolicy (S i) (A i)) :
    ∀ (t : ℕ) (h : LocalHistory (∀ i, S i) (∀ i, A i) t),
      historyDist (separatelyControlledKernel P) (productStateDist ν₀) (jointHistoryPolicy u) t h =
        ∏ i : ι, historyDist (P i) (ν₀ i) (u i) t (projLocalHistory h i)
  | 0, h => by simp [historyDist_zero]
  | t + 1, h => by
      rw [historyDist_succ, historyDist_productStateDist P ν₀ u t _, jointHistoryPolicy_apply,
        separatelyControlledKernel_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rfl

end ProductDistribution

section MarginalDecoupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S A : ι → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (A j)]

/-- Player `i`'s state marginal distribution extracted from a joint state distribution `ν`. -/
def marginalStateDist (ν : (∀ j, S j) → ℝ) (i : ι) (s_i : S i) : ℝ :=
  ∑ s : ∀ j, S j, if s i = s_i then ν s else 0

lemma marginalStateDist_def (ν : (∀ j, S j) → ℝ) (i : ι) :
    marginalStateDist ν i = fun s_i ↦ ∑ s : ∀ j, S j, if s i = s_i then ν s else 0 := rfl
lemma marginalStateDist_apply (ν : (∀ j, S j) → ℝ) (i : ι) (s_i : S i) :
    marginalStateDist ν i s_i = ∑ s : ∀ j, S j, if s i = s_i then ν s else 0 := rfl

/-- Every coordinate marginal of a joint probability distribution is a probability distribution. -/
theorem isProbDist_marginalStateDist {ν : (∀ j, S j) → ℝ} (hν : IsProbDist ν) (i : ι) :
    IsProbDist (marginalStateDist ν i) := by
  rw [isProbDist_iff]
  refine ⟨fun s_i ↦ Finset.sum_nonneg fun s _ ↦ by split_ifs; exacts [hν.nonneg s, le_rfl], ?_⟩
  simp_rw [marginalStateDist_apply]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact hν.sum_eq_one

/-- Marginalizing `productStateDist ν₀` onto coordinate `i` recovers `ν₀ i`. -/
theorem marginalStateDist_productStateDist {ν₀ : ∀ j, S j → ℝ} (hν₀ : ∀ j, IsProbDist (ν₀ j))
    (i : ι) (s_i : S i) :
    marginalStateDist (productStateDist ν₀) i s_i = ν₀ i s_i :=
  sum_ite_eq_prod i ν₀ (fun j _ ↦ (hν₀ j).sum_eq_one) s_i

private lemma marginalStateDist_productStateDist_eq {ν₀ : ∀ j, S j → ℝ}
    (hν₀ : ∀ j, IsProbDist (ν₀ j)) : marginalStateDist (productStateDist ν₀) = ν₀ :=
  funext fun i ↦ funext fun s_i ↦ marginalStateDist_productStateDist hν₀ i s_i

/-- **Exact trajectory marginalization theorem:** for **every** (possibly correlated) joint initial
state distribution `ν`, marginalizing the joint trajectory law onto player `i`'s local history `h_i`
recovers player `i`'s standalone local trajectory law started from `marginalStateDist ν i`. -/
theorem sum_historyDist_jointHistoryPolicy_proj {P : ∀ j, S j → A j → S j → ℝ}
    (hP : ∀ j, IsMDPTransitionKernel (P j)) (ν : (∀ j, S j) → ℝ)
    {u : ∀ j, HistoryPolicy (S j) (A j)} (hu : ∀ j, IsHistoryPolicy (u j))
    (i : ι) [DecidableEq (A i)] :
    ∀ (t : ℕ) (h_i : LocalHistory (S i) (A i) t),
      (∑ h : LocalHistory (∀ j, S j) (∀ j, A j) t,
        if projLocalHistory h i = h_i then
          historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h
        else 0) =
      historyDist (P i) (marginalStateDist ν i) (u i) t h_i
  | 0, h_i => by
      rw [Fintype.sum_prod_type, Fintype.sum_unique, historyDist_zero, marginalStateDist_apply]
      refine Finset.sum_congr rfl fun s _ ↦ if_congr ?_ (historyDist_zero _ _ _ _) rfl
      rcases h_i with ⟨seq_i, s_i⟩; simp [projLocalHistory_apply, Subsingleton.elim _ seq_i]
  | t + 1, h_i => by
      set x_i := localHistorySuccEquiv (S i) (A i) t h_i
      let e := localHistorySuccEquiv (∀ j, S j) (∀ j, A j) t
      have hx_symm : (localHistorySuccEquiv (S i) (A i) t).symm x_i = h_i :=
        (localHistorySuccEquiv (S i) (A i) t).symm_apply_apply h_i
      rw [Fintype.sum_equiv e
        (fun h ↦ if projLocalHistory h i = h_i then
          historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) (t + 1) h else 0)
        (fun x ↦ if projLocalHistory x.1 i = x_i.1 ∧ x.2.1 i = x_i.2.1 ∧ x.2.2 i = x_i.2.2 then
          historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t x.1 *
            jointHistoryPolicy u t x.1 x.2.1 * separatelyControlledKernel P x.1.2 x.2.1 x.2.2
          else 0) (fun h ↦ by
          have hcond : (projLocalHistory h i = h_i) ↔ projLocalHistory (e h).1 i = x_i.1 ∧
              (e h).2.1 i = x_i.2.1 ∧ (e h).2.2 i = x_i.2.2 := by
            rw [← (localHistorySuccEquiv (S i) (A i) t).injective.eq_iff]
            have hproj := localHistorySuccEquiv_proj_symm (S := S) (A := A) t (e h) i
            rw [e.symm_apply_apply] at hproj
            rw [hproj, Prod.ext_iff, and_congr_right_iff]; intro _; exact Prod.ext_iff
          exact if_congr hcond (historyDist_succ _ _ _ t h) rfl), Fintype.sum_prod_type]
      have hstep (h_prev : LocalHistory (∀ j, S j) (∀ j, A j) t) :
          (∑ y : (∀ j, A j) × (∀ j, S j),
            if projLocalHistory h_prev i = x_i.1 ∧ y.1 i = x_i.2.1 ∧ y.2 i = x_i.2.2 then
              historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h_prev *
                jointHistoryPolicy u t h_prev y.1 * separatelyControlledKernel P h_prev.2 y.1 y.2
            else 0) =
          (if projLocalHistory h_prev i = x_i.1 then
            historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h_prev
          else 0) * (u i t x_i.1 x_i.2.1 * P i x_i.1.2 x_i.2.1 x_i.2.2) := by
        rw [Fintype.sum_prod_type]
        by_cases hpr : projLocalHistory h_prev i = x_i.1
        · have hs2 : h_prev.2 i = x_i.1.2 := by
            simpa [projLocalHistory_apply] using congrArg Prod.snd hpr
          have hinner (a : ∀ j, A j) :
              (∑ s' : ∀ j, S j, if projLocalHistory h_prev i = x_i.1 ∧
                  a i = x_i.2.1 ∧ s' i = x_i.2.2 then
                historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h_prev *
                  jointHistoryPolicy u t h_prev a * separatelyControlledKernel P h_prev.2 a s'
              else 0) =
              if a i = x_i.2.1 then
                historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h_prev *
                  jointHistoryPolicy u t h_prev a * P i x_i.1.2 x_i.2.1 x_i.2.2
              else 0 := by
            by_cases ha : a i = x_i.2.1
            · simp only [hpr, ha, true_and, ↓reduceIte, separatelyControlledKernel_apply]
              simp_rw [ite_mul_zero, ← Finset.mul_sum]
              rw [sum_ite_eq_prod i (fun j s'_j ↦ P j (h_prev.2 j) (a j) s'_j)
                (fun j _ ↦ (hP j).sum_eq_one (h_prev.2 j) (a j)) x_i.2.2, hs2, ha]
            · simp only [ha, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hinner, jointHistoryPolicy_apply, ite_mul_three, ← Finset.sum_mul,
            ← Finset.mul_sum]
          rw [ite_eq_left hpr, sum_ite_eq_prod i (fun j a_j ↦ u j t (projLocalHistory h_prev j) a_j)
            (fun j _ ↦ (hu j t _).sum_eq_one) x_i.2.1, hpr, mul_assoc]
        · simp only [hpr, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
      simp_rw [hstep, ← Finset.sum_mul]
      rw [sum_historyDist_jointHistoryPolicy_proj hP ν hu i t x_i.1, ← hx_symm, historyDist_succ]
      simp [localHistorySuccEquiv_symm_apply, mul_assoc]

/-- **Exact state–action marginalization theorem:** player `i`'s `(s_i, a_i)` marginal of the joint
`stateActionDist` equals player `i`'s standalone `stateActionDist` from `marginalStateDist ν i`. -/
theorem sum_stateActionDist_jointHistoryPolicy {P : ∀ j, S j → A j → S j → ℝ}
    (hP : ∀ j, IsMDPTransitionKernel (P j)) (ν : (∀ j, S j) → ℝ)
    {u : ∀ j, HistoryPolicy (S j) (A j)} (hu : ∀ j, IsHistoryPolicy (u j))
    (i : ι) [DecidableEq (A i)] (t : ℕ) (s_i : S i) (a_i : A i) :
    (∑ s : ∀ j, S j, ∑ a : ∀ j, A j,
      if s i = s_i ∧ a i = a_i then
        stateActionDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t s a
      else 0) =
    stateActionDist (P i) (marginalStateDist ν i) (u i) t s_i a_i := by
  trans ∑ h : LocalHistory (∀ j, S j) (∀ j, A j) t,
      if h.2 i = s_i then
        historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h *
          u i t (projLocalHistory h i) a_i
      else 0
  · simp_rw [stateActionDist_apply, ite_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun (a : ∀ j, A j) _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hs_col (a : ∀ j, A j) :
        (∑ s : ∀ j, S j, if s i = s_i ∧ a i = a_i then
          if h.2 = s then historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h *
            jointHistoryPolicy u t h a else 0 else 0) =
        if h.2 i = s_i ∧ a i = a_i then
          historyDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t h *
            jointHistoryPolicy u t h a else 0 := by
      rw [Finset.sum_eq_single h.2]
      · exact ite_congr rfl (fun _ ↦ ite_eq_left rfl) fun _ ↦ rfl
      · intro s _ hs; exact ite_eq_right_iff.mpr fun _ ↦ ite_eq_right hs.symm
      · intro hm; exact (hm (Finset.mem_univ h.2)).elim
    simp_rw [hs_col]
    by_cases hs : h.2 i = s_i
    · simp only [hs, true_and, ↓reduceIte]
      simp_rw [jointHistoryPolicy_apply, ite_mul_zero, ← Finset.mul_sum]
      rw [sum_ite_eq_prod i (fun j a_j ↦ u j t (projLocalHistory h j) a_j)
        (fun j _ ↦ (hu j t _).sum_eq_one) a_i]
    · simp only [hs, false_and, ↓reduceIte, Finset.sum_const_zero]
  · symm; rw [stateActionDist_apply]
    simp_rw [← sum_historyDist_jointHistoryPolicy_proj hP ν hu i t, Finset.sum_mul, ite_mul,
      zero_mul, ite_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_eq_single (projLocalHistory h i)]
    · rw [ite_congr rfl (fun _ ↦ ite_eq_left rfl) fun _ ↦ rfl]; rfl
    · intro h_i _ hne; exact ite_eq_right_iff.mpr fun _ ↦ ite_eq_right fun h1 ↦ hne h1.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Additive stage-cost decoupling theorem:** the joint expected stage cost of
`∑ i, f i (s i) (a i)` equals the sum of standalone per-player stage costs. -/
theorem historyStageCost_jointHistoryPolicy_sum {P : ∀ j, S j → A j → S j → ℝ}
    (hP : ∀ j, IsMDPTransitionKernel (P j)) (ν : (∀ j, S j) → ℝ)
    {u : ∀ j, HistoryPolicy (S j) (A j)} (hu : ∀ j, IsHistoryPolicy (u j))
    (f : ∀ i, S i → A i → ℝ) (t : ℕ) :
    historyStageCost (separatelyControlledKernel P) ν
        (fun s a ↦ ∑ i : ι, f i (s i) (a i)) (jointHistoryPolicy u) t =
      ∑ i : ι, historyStageCost (P i) (marginalStateDist ν i) (f i) (u i) t := by
  classical
  rw [historyStageCost_apply]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun (a : ∀ j, A j) _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, historyStageCost_apply]
  trans ∑ sa_i : S i × A i, (∑ sa : (∀ j, S j) × (∀ j, A j),
      if sa.1 i = sa_i.1 ∧ sa.2 i = sa_i.2 then
        stateActionDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t sa.1 sa.2
      else 0) * f i sa_i.1 sa_i.2
  · rw [← Fintype.sum_prod_type (f := fun sa : (∀ j, S j) × (∀ j, A j) ↦
      stateActionDist (separatelyControlledKernel P) ν (jointHistoryPolicy u) t sa.1 sa.2 *
        f i (sa.1 i) (sa.2 i))]
    symm; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (sa.1 i)]
    · simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · intro _ _ hs; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h1 ↦ hs h1.1.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s_i _ ↦ Finset.sum_congr rfl fun a_i _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_stateActionDist_jointHistoryPolicy hP ν hu i t s_i a_i]

/-- **Finite-horizon Cesàro decoupling theorem** for additive local stage functions. -/
theorem historyCesaroAvg_jointHistoryPolicy_sum {P : ∀ j, S j → A j → S j → ℝ}
    (hP : ∀ j, IsMDPTransitionKernel (P j)) (ν : (∀ j, S j) → ℝ)
    {u : ∀ j, HistoryPolicy (S j) (A j)} (hu : ∀ j, IsHistoryPolicy (u j))
    (f : ∀ i, S i → A i → ℝ) (T : ℕ) :
    historyCesaroAvg (separatelyControlledKernel P) ν
        (fun s a ↦ ∑ i : ι, f i (s i) (a i)) (jointHistoryPolicy u) T =
      ∑ i : ι, historyCesaroAvg (P i) (marginalStateDist ν i) (f i) (u i) T := by
  simp_rw [historyCesaroAvg_apply, historyStageCost_jointHistoryPolicy_sum hP ν hu f]
  rw [Finset.sum_comm, Finset.mul_sum]

end MarginalDecoupling

/-! ### 4. Joint Stochastic Game Team Mean, Pseudo Variance, and Variance Decoupling -/

section JointTeamVarianceDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]
  (P : ∀ i, S i → A i → S i → ℝ) (r : ∀ i, S i → A i → ℝ)
  (ν : (∀ i, S i) → ℝ) (u : ∀ i, HistoryPolicy (S i) (A i))

/-- Long-run team mean reward defined directly via joint-chain Cesàro expectations. -/
noncomputable def jointTeamHistoryMean : ℝ :=
  limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
    (fun s a ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i (s i) (a i)) (jointHistoryPolicy u))

lemma jointTeamHistoryMean_def :
    jointTeamHistoryMean P r ν u =
      limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
        (fun s a ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i (s i) (a i)) (jointHistoryPolicy u)) :=
  rfl

/-- Long-run pseudo team variance at scalar `y`, defined via joint-chain Cesàro expectations. -/
noncomputable def jointTeamHistoryPseudoVar (y : ℝ) : ℝ :=
  limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
    (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - y) ^ 2) (jointHistoryPolicy u))

lemma jointTeamHistoryPseudoVar_def :
    jointTeamHistoryPseudoVar P r ν u = fun y ↦
      limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
        (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - y) ^ 2) (jointHistoryPolicy u)) := rfl
lemma jointTeamHistoryPseudoVar_apply (y : ℝ) :
    jointTeamHistoryPseudoVar P r ν u y =
      limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
        (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - y) ^ 2) (jointHistoryPolicy u)) := rfl

/-- Long-run team variance defined directly via joint-chain Cesàro expectations around
`jointTeamHistoryMean P r ν u`. -/
noncomputable def jointTeamHistoryVar : ℝ :=
  limUnder atTop (historyCesaroAvg (separatelyControlledKernel P) ν
    (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - jointTeamHistoryMean P r ν u) ^ 2)
    (jointHistoryPolicy u))

lemma jointTeamHistoryVar_def :
    jointTeamHistoryVar P r ν u =
      jointTeamHistoryPseudoVar P r ν u (jointTeamHistoryMean P r ν u) := rfl
@[simp, grind =]
lemma jointTeamHistoryPseudoVar_jointTeamHistoryMean :
    jointTeamHistoryPseudoVar P r ν u (jointTeamHistoryMean P r ν u) =
      jointTeamHistoryVar P r ν u := rfl

end JointTeamVarianceDefs

section JointTeamVarianceTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]
  {P : ∀ i, S i → A i → S i → ℝ} {r : ∀ i, S i → A i → ℝ}

/-- Convergence of the joint-chain Cesàro team-mean reward to `teamHistoryMean`. -/
theorem tendsto_jointHistoryCesaroAvg_mean (hP : ∀ i, IsMDPTransitionKernel (P i))
    (ν : (∀ i, S i) → ℝ) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) :
    Tendsto (historyCesaroAvg (separatelyControlledKernel P) ν
      (fun s a ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i (s i) (a i)) (jointHistoryPolicy u))
      atTop (𝓝 (teamHistoryMean P r (marginalStateDist ν) u)) := by
  have hc : (fun (s : ∀ i, S i) (a : ∀ i, A i) ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i (s i) (a i))
      = (Fintype.card ι : ℝ)⁻¹ • fun (s : ∀ i, S i) (a : ∀ i, A i) ↦ ∑ i : ι, r i (s i) (a i) :=
    rfl
  rw [teamHistoryMean_def]
  refine (((tendsto_const_nhds (x := (Fintype.card ι : ℝ)⁻¹)).mul
    (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_historyCesaroAvg_playerHistoryMean (hu i))).congr fun T ↦ ?_)
  rw [hc, historyCesaroAvg_smul,
    historyCesaroAvg_jointHistoryPolicy_sum hP ν (fun i ↦ (hu i).1) r T]

/-- **Joint-to-decoupled team mean theorem:** `jointTeamHistoryMean` equals `teamHistoryMean`. -/
theorem jointTeamHistoryMean_eq_teamHistoryMean (hP : ∀ i, IsMDPTransitionKernel (P i))
    (ν : (∀ i, S i) → ℝ) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) :
    jointTeamHistoryMean P r ν u = teamHistoryMean P r (marginalStateDist ν) u :=
  (tendsto_jointHistoryCesaroAvg_mean hP ν hu).limUnder_eq

/-- Convergence of the joint-chain Cesàro pseudo team variance to `teamHistoryPseudoVar`. -/
theorem tendsto_jointHistoryCesaroAvg_pseudoVar (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) (y : ℝ) :
    Tendsto (historyCesaroAvg (separatelyControlledKernel P) ν
      (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - y) ^ 2) (jointHistoryPolicy u))
      atTop (𝓝 (teamHistoryPseudoVar P r (marginalStateDist ν) u y)) :=
  (tendsto_sum_historyCesaroAvg_teamHistoryPseudoVar hP
    (fun i ↦ isProbDist_marginalStateDist hν i) hu y).congr fun T ↦
    (historyCesaroAvg_jointHistoryPolicy_sum hP ν (fun i ↦ (hu i).1)
      (fun i s_i a_i ↦ (r i s_i a_i - y) ^ 2) T).symm

/-- **Pseudo team variance decoupling theorem:** `jointTeamHistoryPseudoVar` equals
`teamHistoryPseudoVar`. -/
theorem jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) (y : ℝ) :
    jointTeamHistoryPseudoVar P r ν u y = teamHistoryPseudoVar P r (marginalStateDist ν) u y :=
  (tendsto_jointHistoryCesaroAvg_pseudoVar hP hν hu y).limUnder_eq

/-- Convergence of the joint-chain Cesàro team variance to `teamHistoryVar`. -/
theorem tendsto_jointHistoryCesaroAvg_var (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) :
    Tendsto (historyCesaroAvg (separatelyControlledKernel P) ν
      (fun s a ↦ ∑ i : ι, (r i (s i) (a i) - jointTeamHistoryMean P r ν u) ^ 2)
      (jointHistoryPolicy u)) atTop (𝓝 (teamHistoryVar P r (marginalStateDist ν) u)) := by
  rw [jointTeamHistoryMean_eq_teamHistoryMean hP ν hu, ← teamHistoryPseudoVar_teamHistoryMean]
  exact tendsto_jointHistoryCesaroAvg_pseudoVar hP hν hu _

/-- **Team variance decoupling theorem:** `jointTeamHistoryVar` equals `teamHistoryVar`. -/
theorem jointTeamHistoryVar_eq_teamHistoryVar (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) :
    jointTeamHistoryVar P r ν u = teamHistoryVar P r (marginalStateDist ν) u :=
  (tendsto_jointHistoryCesaroAvg_var hP hν hu).limUnder_eq

/-- **Within- and between-player ANOVA decomposition of `jointTeamHistoryVar`.** -/
theorem jointTeamHistoryVar_eq_sum_var_add_between (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) :
    jointTeamHistoryVar P r ν u =
      ∑ i : ι, playerHistoryVar (P i) (r i) (marginalStateDist ν i) (u i) +
        ∑ i : ι, (playerHistoryMean (P i) (r i) (marginalStateDist ν i) (u i) -
          jointTeamHistoryMean P r ν u) ^ 2 := by
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hu,
    jointTeamHistoryMean_eq_teamHistoryMean hP ν hu]
  exact teamHistoryVar_eq_sum_var_add_between hP (fun i ↦ isProbDist_marginalStateDist hν i) hu

/-- Specialization of `jointTeamHistoryMean_eq_teamHistoryMean` to `productStateDist ν₀`. -/
theorem jointTeamHistoryMean_productStateDist (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    jointTeamHistoryMean P r (productStateDist ν₀) u = teamHistoryMean P r ν₀ u := by
  rw [jointTeamHistoryMean_eq_teamHistoryMean hP _
    ((marginalStateDist_productStateDist_eq hν₀).symm ▸ hu),
    marginalStateDist_productStateDist_eq hν₀]

/-- Specialization of `jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar` to
`productStateDist ν₀`. -/
theorem jointTeamHistoryPseudoVar_productStateDist (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) (y : ℝ) :
    jointTeamHistoryPseudoVar P r (productStateDist ν₀) u y = teamHistoryPseudoVar P r ν₀ u y := by
  rw [jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar hP (isProbDist_productStateDist hν₀)
    ((marginalStateDist_productStateDist_eq hν₀).symm ▸ hu) y,
    marginalStateDist_productStateDist_eq hν₀]

/-- **Joint-chain difference relation:**
$J^u_\sigma = J^u_\sigma(y) - n(y - \mu^u)^2$ directly on `jointTeamHistoryVar`. -/
theorem jointTeamHistoryVar_eq_jointTeamHistoryPseudoVar_sub [Nonempty ι]
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν)
    {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) (y : ℝ) :
    jointTeamHistoryVar P r ν u =
      jointTeamHistoryPseudoVar P r ν u y -
        (Fintype.card ι : ℝ) * (y - jointTeamHistoryMean P r ν u) ^ 2 := by
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hu,
    jointTeamHistoryPseudoVar_eq_teamHistoryPseudoVar hP hν hu y,
    jointTeamHistoryMean_eq_teamHistoryMean hP ν hu]
  exact teamHistoryVar_eq_teamHistoryPseudoVar_sub hP (fun i ↦ isProbDist_marginalStateDist hν i)
    hu y

/-- **Joint-chain decoupled Lemma 2 identity:**
$J^u_\sigma = \sum_i [J^{u_i}_{\sigma, i}(y) - (y - \mu^u)^2]$ directly on `jointTeamHistoryVar`. -/
theorem jointTeamHistoryVar_eq_sum_pseudoVar_sub [Nonempty ι]
    (hP : ∀ i, IsMDPTransitionKernel (P i)) {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν)
    {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i) (u i)) (y : ℝ) :
    jointTeamHistoryVar P r ν u =
      ∑ i : ι, (playerHistoryPseudoVar (P i) (r i) (marginalStateDist ν i) (u i) y -
        (y - jointTeamHistoryMean P r ν u) ^ 2) := by
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hu,
    jointTeamHistoryMean_eq_teamHistoryMean hP ν hu]
  exact teamHistoryVar_eq_sum_pseudoVar_sub hP (fun i ↦ isProbDist_marginalStateDist hν i) hu y

/-- Specialization of `jointTeamHistoryVar_eq_teamHistoryVar` to `productStateDist ν₀`. -/
theorem jointTeamHistoryVar_productStateDist (hP : ∀ i, IsMDPTransitionKernel (P i))
    {ν₀ : ∀ i, S i → ℝ} (hν₀ : ∀ i, IsProbDist (ν₀ i)) {u : ∀ i, HistoryPolicy (S i) (A i)}
    (hu : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (ν₀ i) (u i)) :
    jointTeamHistoryVar P r (productStateDist ν₀) u = teamHistoryVar P r ν₀ u := by
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP (isProbDist_productStateDist hν₀)
    ((marginalStateDist_productStateDist_eq hν₀).symm ▸ hu),
    marginalStateDist_productStateDist_eq hν₀]

end JointTeamVarianceTheorems

end Papers.arxiv_2507_22335
