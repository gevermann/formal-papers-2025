module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Foundational Stochastic Bandit, Global Differential Privacy, and Behavioral Policy Definitions

This module formalizes the stochastic bandit interaction model, regret decomposition, Bernoulli
$\mathrm{KL}_{\mathrm{inf}}$ identity, Table DP and View DP batch mechanisms and their equivalence,
and the behavioral-policy (Kuhn) and reward-stack bridges for `arXiv:2505.05613v1`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_05613.BanditPolicy`, `Papers.arxiv_2505_05613.trajectoryProd`,
  `Papers.arxiv_2505_05613.interactionDensity`, `Papers.arxiv_2505_05613.BernoulliBandit`,
  `Papers.arxiv_2505_05613.bernoulliInteractionDist`, `Papers.arxiv_2505_05613.pullCount`,
  `Papers.arxiv_2505_05613.pullCountBefore`, `Papers.arxiv_2505_05613.expectedPulls`,
  `Papers.arxiv_2505_05613.regret`, `Papers.arxiv_2505_05613.IsConsistentPolicySeq`,
  `Papers.arxiv_2505_05613.klInf`, `Papers.arxiv_2505_05613.bernoulliKLInf_eq_binaryKLDiv`.
- `Papers.arxiv_2505_05613.viewMechanism`, `Papers.arxiv_2505_05613.tableMechanism`,
  `Papers.arxiv_2505_05613.IsTableDP`, `Papers.arxiv_2505_05613.IsViewDP`,
  `Papers.arxiv_2505_05613.isTableDPOn_iff_isViewDPOn`,
  `Papers.arxiv_2505_05613.isTableDP_iff_isViewDP`.
- `Papers.arxiv_2505_05613.DeterministicPolicy`,
  `Papers.arxiv_2505_05613.BanditPolicy.ofRandomized`,
  `Papers.arxiv_2505_05613.viewMechanism_ofRandomized`,
  `Papers.arxiv_2505_05613.DeterministicPolicy.runStack`,
  `Papers.arxiv_2505_05613.sum_filter_runStack_snd_eq`,
  `Papers.arxiv_2505_05613.sum_bernoulliInteractionDist_ofRandomized_mul`.

## Source correspondence

From `sections/background.tex`:
- Definition 1: `BanditPolicy`, `uniformPolicy`, `BanditPolicy.init`,
  `trajectoryProd`, `trajectoryProd_snoc`, `sum_trajectoryProd_eq_one`, `isProbDist_trajectoryProd`.
- Equation (1) (`sections/background.tex`, lines 16–43): `interactionDensity`, `BernoulliBandit`,
  `boolToReal`, `bernoulliPMF`, `bernoulliInteractionDist`, `bernoulliInteractionDist_snoc`,
  `sum_bernoulliInteractionDist_init`, `sum_bernoulliInteractionDist_eq_one`,
  `isProbDist_bernoulliInteractionDist`, `sum_bernoulliInteractionDist_mul_boolToReal`.
- Equations `\eqref{eq:DefReg}`, `\eqref{eq:prb_dep_low}`: `pullCount`, `pullCountBefore`,
  `pullCountBefore_lt`, `injective_arm_pullCountBefore`, `expectedPulls`, `sum_expectedPulls`,
  `optimalMean`, `suboptimalityGap`, `regret`, `regret_eq_sum_suboptimalityGap_mul_expectedPulls`,
  `regret_nonneg`, `IsConsistentPolicySeq`, `klInf`, `bernoulliKLInf`,
  `bernoulliKLInf_eq_binaryKLDiv`, `bernoulliKLInf_arm_eq_binaryKLDiv`.
- Definitions 2–3 & Proposition 4: `viewMechanism`, `tableMechanism`,
  `tableMechanism_eq_viewMechanism`,
  `IsTableDP`, `IsViewDP`, `AdjacentTablesOn`, `AdjacentListsOn`, `IsTableDPOn`, `IsViewDPOn`,
  `isTableDPOn_iff_isViewDPOn`, `isTableDP_iff_isViewDP`.
- Behavioral realization and reward-stack coupling supporting Algorithm 1,
  Proposition 8, Theorem 5, and Theorem 9: `DeterministicPolicy`, `DeterministicPolicy.run`,
  `matchesPrefix`,
  `BanditPolicy.ofRandomized`, `viewMechanism_ofRandomized`, `DeterministicPolicy.runStack`,
  `sum_filter_runStack_snd_eq`, `sum_bernoulliInteractionDist_ofRandomized_mul`,
  `expectedPulls_ofRandomized_eq_sum_stack`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05613

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

variable {K T : ℕ}

private def finSnocEquiv (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
  (Equiv.prodComm (Fin n → α) α).trans (Fin.snocEquiv fun _ : Fin (n + 1) ↦ α)
@[simp] private lemma finSnocEquiv_apply {n : ℕ} {α : Type*} (a₀ : Fin n → α) (x : α) :
    finSnocEquiv n α (a₀, x) = Fin.snoc a₀ x := rfl
private lemma snoc_apply_of_lt {n : ℕ} {α : Type*} (a₀ : Fin n → α) (x : α) {u : Fin (n + 1)}
    (hu : u.1 < n) : Fin.snoc (α := fun _ ↦ α) a₀ x u = a₀ ⟨u.1, hu⟩ := by
  conv_lhs => rw [show u = Fin.castSucc ⟨u.1, hu⟩ from Fin.ext rfl, Fin.snoc_castSucc]

/-- A $T$-round bandit policy over $K$ arms is a family of strict-prefix-adapted probability
kernels $(\pi_t)_{t \in \mathrm{Fin}\,T}$ over $\mathrm{Fin}\,K$. -/
structure BanditPolicy (K T : ℕ) where
  /-- Conditional probability distribution over $\mathrm{Fin}\,K$ at round $t$. -/
  kernel : (t : Fin T) → (Fin T → Fin K) → (Fin T → ℝ) → Fin K → ℝ
  /-- Strict prefix locality: `kernel t a r` depends only on $(a_s, r_s)$ for $s < t$. -/
  congr_prefix : ∀ (t : Fin T) {a a' : Fin T → Fin K} {r r' : Fin T → ℝ},
    (∀ s : Fin T, s < t → a s = a' s ∧ r s = r' s) → kernel t a r = kernel t a' r'
  /-- Nonnegativity of all action selection probabilities. -/
  nonneg : ∀ (t : Fin T) (a : Fin T → Fin K) (r : Fin T → ℝ) (act : Fin K), 0 ≤ kernel t a r act
  /-- Normalization of the conditional action distribution at every round $t$. -/
  sum_eq_one : ∀ (t : Fin T) (a : Fin T → Fin K) (r : Fin T → ℝ),
    ∑ act : Fin K, kernel t a r act = 1

/-- At every round $t$ and history $(a, r)$, `π.kernel t a r` is a probability distribution. -/
theorem BanditPolicy.isProbDist_kernel (π : BanditPolicy K T) (t : Fin T) (a : Fin T → Fin K)
    (r : Fin T → ℝ) : IsProbDist (π.kernel t a r) :=
  isProbDist_iff.mpr ⟨π.nonneg t a r, π.sum_eq_one t a r⟩
/-- Each transition probability of a `BanditPolicy` is at most $1$. -/
theorem BanditPolicy.kernel_le_one (π : BanditPolicy K T) (t : Fin T) (a : Fin T → Fin K)
    (r : Fin T → ℝ) (act : Fin K) : π.kernel t a r act ≤ 1 :=
  (π.isProbDist_kernel t a r).le_one act

/-- Uniform bandit policy selecting every arm in $\mathrm{Fin}\,K$ with probability $1 / K$. -/
noncomputable def uniformPolicy (K T : ℕ) [NeZero K] : BanditPolicy K T where
  kernel _ _ _ _ := (K : ℝ)⁻¹
  congr_prefix _ _ _ _ _ _ := rfl
  nonneg _ _ _ _ := inv_nonneg.mpr (Nat.cast_nonneg K)
  sum_eq_one _ _ _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))

/-- Truncation of an $(n + 1)$-round bandit policy to the first $n$ rounds. -/
noncomputable def BanditPolicy.init [NeZero K] {n : ℕ} (π : BanditPolicy K (n + 1)) :
    BanditPolicy K n where
  kernel s a₀ r₀ := π.kernel (Fin.castSucc s) (Fin.snoc a₀ 0) (Fin.snoc r₀ 0)
  congr_prefix s a₀ a₀' r₀ r₀' h := π.congr_prefix (Fin.castSucc s) fun u hu ↦ by
    have hun : u.1 < n := lt_trans hu s.2
    simp only [snoc_apply_of_lt _ _ hun]; exact h ⟨u.1, hun⟩ hu
  nonneg s a₀ r₀ act := π.nonneg (Fin.castSucc s) (Fin.snoc a₀ 0) (Fin.snoc r₀ 0) act
  sum_eq_one s a₀ r₀ := π.sum_eq_one (Fin.castSucc s) (Fin.snoc a₀ 0) (Fin.snoc r₀ 0)

/-- Trajectory product probability $\prod_{t \in \mathrm{Fin}\,T} \pi_t(a_t \mid a, f(a))$. -/
noncomputable def trajectoryProd (π : BanditPolicy K T) (f : (Fin T → Fin K) → Fin T → ℝ)
    (a : Fin T → Fin K) : ℝ := ∏ t : Fin T, π.kernel t a (f a) (a t)
/-- Nonnegativity of `trajectoryProd`. -/
theorem trajectoryProd_nonneg (π : BanditPolicy K T) (f : (Fin T → Fin K) → Fin T → ℝ)
    (a : Fin T → Fin K) : 0 ≤ trajectoryProd π f a :=
  Finset.prod_nonneg fun t _ ↦ π.nonneg t a (f a) (a t)

/-- Recursive factorization of `trajectoryProd` on `Fin.snoc a₀ act` when $f$ is prefix-local. -/
theorem trajectoryProd_snoc [NeZero K] {n : ℕ} (π : BanditPolicy K (n + 1))
    (f : (Fin (n + 1) → Fin K) → Fin (n + 1) → ℝ)
    (hf : ∀ (s : Fin (n + 1)) {a a' : Fin (n + 1) → Fin K},
      (∀ u ≤ s, a u = a' u) → f a s = f a' s)
    (a₀ : Fin n → Fin K) (act : Fin K) :
    trajectoryProd π f (Fin.snoc a₀ act) =
      trajectoryProd π.init (fun a' s ↦ f (Fin.snoc a' 0) (Fin.castSucc s)) a₀ *
        π.kernel (Fin.last n) (Fin.snoc a₀ 0) (f (Fin.snoc a₀ 0)) act := by
  have hsnoc : ∀ t : Fin (n + 1), π.kernel t (Fin.snoc a₀ act) (f (Fin.snoc a₀ act)) =
      π.kernel t (Fin.snoc a₀ 0) (f (Fin.snoc a₀ 0)) := fun t ↦
    π.congr_prefix t fun u hu ↦ by
      have hun : u.1 < n := Nat.lt_of_lt_of_le hu (Nat.le_of_lt_succ t.2)
      refine ⟨by simp [snoc_apply_of_lt _ _ hun], hf u fun v hv ↦ ?_⟩
      simp [snoc_apply_of_lt _ _ (Nat.lt_of_le_of_lt hv hun)]
  rw [trajectoryProd, Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Fin.snoc_castSucc, hsnoc]
    refine congrFun (π.congr_prefix (Fin.castSucc s) fun u hu ↦ ⟨rfl, ?_⟩) (a₀ s)
    rw [snoc_apply_of_lt _ _ (lt_trans hu s.2)]; rfl
  · rw [Fin.snoc_last, hsnoc]

/-- For any prefix-adapted reward mapping $f$, `trajectoryProd π f` sums to $1$. -/
theorem sum_trajectoryProd_eq_one [NeZero K] :
    ∀ {T : ℕ} (π : BanditPolicy K T) (f : (Fin T → Fin K) → Fin T → ℝ),
      (∀ (s : Fin T) {a a' : Fin T → Fin K}, (∀ u ≤ s, a u = a' u) → f a s = f a' s) →
      ∑ a : Fin T → Fin K, trajectoryProd π f a = 1
  | 0, _, _, _ => by rw [Fintype.sum_unique]; simp [trajectoryProd]
  | n + 1, π, f, hf => by
    rw [← Equiv.sum_comp (finSnocEquiv n (Fin K)), Fintype.sum_prod_type]
    simp_rw [finSnocEquiv_apply, trajectoryProd_snoc π f hf, ← Finset.mul_sum, π.sum_eq_one,
      mul_one]
    refine sum_trajectoryProd_eq_one π.init (fun a' s ↦ f (Fin.snoc a' 0) (Fin.castSucc s))
      fun s a a' ha ↦ hf (Fin.castSucc s) fun u hu ↦ ?_
    have hun : u.1 < n := lt_of_le_of_lt hu s.2
    simp only [snoc_apply_of_lt _ _ hun]; exact ha ⟨u.1, hun⟩ hu
/-- For a prefix-adapted reward mapping $f$, `trajectoryProd π f` is a probability distribution. -/
theorem isProbDist_trajectoryProd [NeZero K] (π : BanditPolicy K T)
    (f : (Fin T → Fin K) → Fin T → ℝ)
    (hf : ∀ (s : Fin T) {a a' : Fin T → Fin K}, (∀ u ≤ s, a u = a' u) → f a s = f a' s) :
    IsProbDist (trajectoryProd π f) :=
  isProbDist_iff.mpr ⟨trajectoryProd_nonneg π f, sum_trajectoryProd_eq_one π f hf⟩

/-- Joint interaction density $\prod_t \pi_t(a_t \mid a_{<t}, r_{<t}) p_{a_t}(r_t)$. -/
noncomputable def interactionDensity (π : BanditPolicy K T) (p : Fin K → ℝ → ℝ)
    (a : Fin T → Fin K) (r : Fin T → ℝ) : ℝ := ∏ t : Fin T, π.kernel t a r (a t) * p (a t) (r t)

/-- A $K$-armed Bernoulli bandit environment with arm means $\mu \in [0, 1]^K$. -/
structure BernoulliBandit (K : ℕ) where
  /-- Mean reward $\mu_a \in [0, 1]$ of arm $a \in \mathrm{Fin}\,K$. -/
  μ : Fin K → ℝ
  /-- Each arm mean lies in $[0, 1]$. -/
  μ_mem_Icc : ∀ a : Fin K, μ a ∈ Set.Icc 0 1
/-- Nonnegativity of arm means in a `BernoulliBandit`. -/
theorem BernoulliBandit.μ_nonneg (ν : BernoulliBandit K) (a : Fin K) : 0 ≤ ν.μ a :=
  (ν.μ_mem_Icc a).1
/-- Upper bound $\mu_a \le 1$ on arm means in a `BernoulliBandit`. -/
theorem BernoulliBandit.μ_le_one (ν : BernoulliBandit K) (a : Fin K) : ν.μ a ≤ 1 :=
  (ν.μ_mem_Icc a).2

/-- Real reward encoding of a Boolean outcome (`1` for `true`, `0` for `false`). -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0
@[simp, grind =] theorem boolToReal_true : boolToReal true = 1 := rfl
@[simp, grind =] theorem boolToReal_false : boolToReal false = 0 := rfl
/-- `boolToReal b` lies in $[0, 1]$. -/
theorem boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Set.Icc 0 1 := by
  cases b <;> constructor <;> norm_num

/-- Bernoulli probability mass function (`p` on `true`, `1 - p` on `false`). -/
def bernoulliPMF (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
@[simp, grind =] theorem bernoulliPMF_true (p : ℝ) : bernoulliPMF p true = p := rfl
@[simp, grind =] theorem bernoulliPMF_false (p : ℝ) : bernoulliPMF p false = 1 - p := rfl
/-- Nonnegativity of `bernoulliPMF p b` for $p \in [0, 1]$. -/
theorem bernoulliPMF_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : Bool) : 0 ≤ bernoulliPMF p b :=
  Bool.rec (sub_nonneg.mpr hp.2) hp.1 b
/-- Normalization $\sum_{b \in \mathrm{Bool}} \mathrm{Ber}(p)(b) = 1$. -/
@[grind =] theorem sum_bernoulliPMF (p : ℝ) : ∑ b : Bool, bernoulliPMF p b = 1 := by
  rw [Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_false]; ring
/-- For $p \in [0, 1]$, `bernoulliPMF p` is a probability distribution on `Bool`. -/
theorem isProbDist_bernoulliPMF {p : ℝ} (hp : p ∈ Set.Icc 0 1) : IsProbDist (bernoulliPMF p) :=
  isProbDist_iff.mpr ⟨bernoulliPMF_nonneg hp, sum_bernoulliPMF p⟩
/-- Mean of `bernoulliPMF p` under `boolToReal`. -/
theorem sum_bernoulliPMF_mul_boolToReal (p : ℝ) :
    ∑ b : Bool, bernoulliPMF p b * boolToReal b = p := by rw [Fintype.sum_bool]; simp

/-- Probability mass function $\mathbb{P}_{\nu \pi}(a, b)$ over $T$-round Bernoulli histories. -/
noncomputable def bernoulliInteractionDist (π : BanditPolicy K T) (ν : BernoulliBandit K)
    (h : (Fin T → Fin K) × (Fin T → Bool)) : ℝ :=
  ∏ t : Fin T, π.kernel t h.1 (boolToReal ∘ h.2) (h.1 t) * bernoulliPMF (ν.μ (h.1 t)) (h.2 t)
/-- Nonnegativity of `bernoulliInteractionDist`. -/
theorem bernoulliInteractionDist_nonneg (π : BanditPolicy K T) (ν : BernoulliBandit K)
    (h : (Fin T → Fin K) × (Fin T → Bool)) : 0 ≤ bernoulliInteractionDist π ν h :=
  Finset.prod_nonneg fun t _ ↦
    mul_nonneg (π.nonneg t h.1 _ (h.1 t)) (bernoulliPMF_nonneg (ν.μ_mem_Icc (h.1 t)) (h.2 t))

/-- Recursive last-round factorization of `bernoulliInteractionDist` on `Fin.snoc`. -/
theorem bernoulliInteractionDist_snoc [NeZero K] {n : ℕ} (π : BanditPolicy K (n + 1))
    (ν : BernoulliBandit K) (a₀ : Fin n → Fin K) (act : Fin K) (b₀ : Fin n → Bool) (b : Bool) :
    bernoulliInteractionDist π ν (Fin.snoc a₀ act, Fin.snoc b₀ b) =
      bernoulliInteractionDist π.init ν (a₀, b₀) *
        π.kernel (Fin.last n) (Fin.snoc a₀ 0) (Fin.snoc (boolToReal ∘ b₀) 0) act *
        bernoulliPMF (ν.μ act) b := by
  have hsnoc : ∀ t : Fin (n + 1),
      π.kernel t (Fin.snoc a₀ act) (boolToReal ∘ Fin.snoc (α := fun _ ↦ Bool) b₀ b) =
        π.kernel t (Fin.snoc a₀ 0) (Fin.snoc (boolToReal ∘ b₀) 0) := fun t ↦
    π.congr_prefix t fun u hu ↦ by
      have hun : u.1 < n := Nat.lt_of_lt_of_le hu (Nat.le_of_lt_succ t.2)
      simp [Function.comp_apply, snoc_apply_of_lt _ _ hun]
  rw [bernoulliInteractionDist, bernoulliInteractionDist, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ ↦ ?_; simp only [Fin.snoc_castSucc, hsnoc]; rfl
  · simp only [Fin.snoc_last, hsnoc]

private lemma sum_bernoulliInteractionDist_succ [NeZero K] {n : ℕ} (π : BanditPolicy K (n + 1))
    (ν : BernoulliBandit K) (F : ((Fin n → Fin K) × (Fin n → Bool)) → Fin K → Bool → ℝ) :
    (∑ h : (Fin (n + 1) → Fin K) × (Fin (n + 1) → Bool),
      bernoulliInteractionDist π ν h *
        F (Fin.init h.1, Fin.init h.2) (h.1 (Fin.last n)) (h.2 (Fin.last n))) =
    ∑ h₀ : (Fin n → Fin K) × (Fin n → Bool), bernoulliInteractionDist π.init ν h₀ *
      ∑ act : Fin K, π.kernel (Fin.last n) (Fin.snoc h₀.1 0) (Fin.snoc (boolToReal ∘ h₀.2) 0) act *
        ∑ b : Bool, bernoulliPMF (ν.μ act) b * F h₀ act b := by
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (finSnocEquiv n (Fin K)), Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (finSnocEquiv n Bool), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun act _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last, bernoulliInteractionDist_snoc]; ring

/-- Marginalization of the final round $(a_n, b_n)$ in `bernoulliInteractionDist`. -/
theorem sum_bernoulliInteractionDist_init [NeZero K] {n : ℕ} (π : BanditPolicy K (n + 1))
    (ν : BernoulliBandit K) (g : (Fin n → Fin K) × (Fin n → Bool) → ℝ) :
    (∑ h : (Fin (n + 1) → Fin K) × (Fin (n + 1) → Bool),
      bernoulliInteractionDist π ν h * g (Fin.init h.1, Fin.init h.2)) =
    ∑ h₀ : (Fin n → Fin K) × (Fin n → Bool), bernoulliInteractionDist π.init ν h₀ * g h₀ := by
  rw [sum_bernoulliInteractionDist_succ π ν (fun h₀ _ _ ↦ g h₀)]
  simp_rw [← Finset.sum_mul, sum_bernoulliPMF, one_mul, ← Finset.sum_mul, π.sum_eq_one, one_mul]
/-- Total probability mass of `bernoulliInteractionDist π ν` over all $T$-round histories is $1$. -/
theorem sum_bernoulliInteractionDist_eq_one [NeZero K] :
    ∀ {T : ℕ} (π : BanditPolicy K T) (ν : BernoulliBandit K),
      ∑ h : (Fin T → Fin K) × (Fin T → Bool), bernoulliInteractionDist π ν h = 1
  | 0, _, _ => by
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    simp [bernoulliInteractionDist]
  | n + 1, π, ν => by
    simpa using (sum_bernoulliInteractionDist_init π ν (fun _ ↦ 1)).trans
      (by simpa using sum_bernoulliInteractionDist_eq_one π.init ν)
/-- `bernoulliInteractionDist π ν` is a probability distribution on $T$-round histories. -/
theorem isProbDist_bernoulliInteractionDist [NeZero K] (π : BanditPolicy K T)
    (ν : BernoulliBandit K) : IsProbDist (bernoulliInteractionDist π ν) :=
  isProbDist_iff.mpr ⟨bernoulliInteractionDist_nonneg π ν, sum_bernoulliInteractionDist_eq_one π ν⟩

/-- Tower-property identity $\mathbb{E}_{\nu \pi}[r_t] = \mathbb{E}_{\nu \pi}[\mu_{a_t}]$. -/
theorem sum_bernoulliInteractionDist_mul_boolToReal [NeZero K] :
    ∀ {T : ℕ} (π : BanditPolicy K T) (ν : BernoulliBandit K) (t : Fin T),
      (∑ h : (Fin T → Fin K) × (Fin T → Bool),
        bernoulliInteractionDist π ν h * boolToReal (h.2 t)) =
      ∑ h : (Fin T → Fin K) × (Fin T → Bool), bernoulliInteractionDist π ν h * ν.μ (h.1 t)
  | 0, _, _, t => Fin.elim0 t
  | n + 1, π, ν, t => by
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · rw [sum_bernoulliInteractionDist_succ π ν (fun _ _ b ↦ boolToReal b),
        sum_bernoulliInteractionDist_succ π ν (fun _ act _ ↦ ν.μ act)]
      simp_rw [sum_bernoulliPMF_mul_boolToReal, ← Finset.sum_mul, sum_bernoulliPMF, one_mul]
    · simp_rw [show ∀ h : (Fin (n + 1) → Fin K) × (Fin (n + 1) → Bool),
          boolToReal (h.2 (Fin.castSucc s)) = boolToReal ((Fin.init h.2) s) from fun _ ↦ rfl,
        show ∀ h : (Fin (n + 1) → Fin K) × (Fin (n + 1) → Bool),
          ν.μ (h.1 (Fin.castSucc s)) = ν.μ ((Fin.init h.1) s) from fun _ ↦ rfl,
        sum_bernoulliInteractionDist_init π ν (fun h₀ ↦ boolToReal (h₀.2 s)),
        sum_bernoulliInteractionDist_init π ν (fun h₀ ↦ ν.μ (h₀.1 s))]
      exact sum_bernoulliInteractionDist_mul_boolToReal π.init ν s

/-- Number of pulls $N_a(T) = \sum_{t=1}^T \mathbf{1}\{a_t = a\}$ of arm $a \in \mathrm{Fin}\,K$. -/
def pullCount (a : Fin K) (acts : Fin T → Fin K) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ acts t = a).card
/-- Every arm pull count is at most the horizon $T$. -/
theorem pullCount_le (a : Fin K) (acts : Fin T → Fin K) : pullCount a acts ≤ T :=
  (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
/-- Weighted arm sum identity $\sum_a f(a) N_a(T) = \sum_t f(a_t)$. -/
theorem sum_mul_pullCount (f : Fin K → ℝ) (acts : Fin T → Fin K) :
    ∑ a : Fin K, f a * (pullCount a acts : ℝ) = ∑ t : Fin T, f (acts t) := by
  have hcast : ∀ a : Fin K, (pullCount a acts : ℝ) = ∑ t : Fin T, if acts t = a then 1 else 0 :=
    fun a ↦ by rw [pullCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
  simp_rw [hcast, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by simp
/-- The pull counts across all $K$ arms sum to the horizon $T$. -/
@[simp] theorem sum_pullCount (acts : Fin T → Fin K) :
    ∑ a : Fin K, (pullCount a acts : ℝ) = (T : ℝ) := by
  simpa using sum_mul_pullCount (fun _ ↦ (1 : ℝ)) acts

/-- Number of prior pulls $|\{s < t : a_s = a_t\}|$ of the arm $a_t$ strictly before round $t$. -/
def pullCountBefore (a : Fin T → Fin K) (t : Fin T) : ℕ :=
  (Finset.univ.filter fun s : Fin T ↦ s < t ∧ a s = a t).card
/-- Prefix invariance: `pullCountBefore a t` depends only on $(a_s)_{s \le t}$. -/
theorem pullCountBefore_congr {a a' : Fin T → Fin K} {t : Fin T}
    (h : ∀ s ≤ t, a s = a' s) : pullCountBefore a t = pullCountBefore a' t := by
  dsimp only [pullCountBefore]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hst, has⟩ ↦ ⟨hst, (h s hst.le).symm.trans (has.trans (h t le_rfl))⟩,
    fun ⟨hst, has⟩ ↦ ⟨hst, (h s hst.le).trans (has.trans (h t le_rfl).symm)⟩⟩
/-- At every round $t$, `pullCountBefore a t` is strictly less than `pullCount (a t) a`. -/
theorem pullCountBefore_lt_pullCount (a : Fin T → Fin K) (t : Fin T) :
    pullCountBefore a t < pullCount (a t) a := by
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
  · have ht := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩); simp at ht
/-- At every round $t \in \mathrm{Fin}\,T$, `pullCountBefore a t < T`. -/
theorem pullCountBefore_lt (a : Fin T → Fin K) (t : Fin T) : pullCountBefore a t < T :=
  (pullCountBefore_lt_pullCount a t).trans_le (pullCount_le (a t) a)
private lemma pullCountBefore_lt_of_lt {a : Fin T → Fin K} {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) (ha : a t₁ = a t₂) : pullCountBefore a t₁ < pullCountBefore a t₂ := by
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨lt_trans hs.1 hlt, hs.2.trans ha⟩
  · have ht₁ := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, hlt, ha⟩); simp at ht₁
/-- Injectivity of the round-to-stack coordinate map $t \mapsto (a_t, \mathrm{pullCountBefore}(a,
t))$. -/
theorem injective_arm_pullCountBefore (a : Fin T → Fin K) :
    Function.Injective
      (fun t : Fin T ↦ (a t, (⟨pullCountBefore a t, pullCountBefore_lt a t⟩ : Fin T))) := by
  intro t₁ t₂ hEq
  have ha : a t₁ = a t₂ := congrArg Prod.fst hEq
  have hc : pullCountBefore a t₁ = pullCountBefore a t₂ := congrArg (fun p ↦ p.2.1) hEq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact ((pullCountBefore_lt_of_lt hlt ha).ne hc).elim
  · rfl
  · exact ((pullCountBefore_lt_of_lt hgt ha.symm).ne hc.symm).elim

/-- Expected number of pulls $\mathbb{E}_{\nu \pi}[N_a(T)]$ of arm $a \in \mathrm{Fin}\,K$. -/
noncomputable def expectedPulls (π : BanditPolicy K T) (ν : BernoulliBandit K) (a : Fin K) : ℝ :=
  ∑ h : (Fin T → Fin K) × (Fin T → Bool), bernoulliInteractionDist π ν h * (pullCount a h.1 : ℝ)
/-- Nonnegativity of `expectedPulls`. -/
theorem expectedPulls_nonneg (π : BanditPolicy K T) (ν : BernoulliBandit K) (a : Fin K) :
    0 ≤ expectedPulls π ν a :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (bernoulliInteractionDist_nonneg π ν h) (Nat.cast_nonneg _)
/-- The expected pull counts across all arms sum to the horizon $T$. -/
@[simp, grind =] theorem sum_expectedPulls [NeZero K] (π : BanditPolicy K T)
    (ν : BernoulliBandit K) : ∑ a : Fin K, expectedPulls π ν a = (T : ℝ) := by
  dsimp only [expectedPulls]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pullCount, ← Finset.sum_mul,
    sum_bernoulliInteractionDist_eq_one, one_mul]

/-- Optimal arm mean $\mu^\star(\nu) = \max_{a \in \mathrm{Fin}\,K} \mu_a(\nu)$. -/
noncomputable def optimalMean [NeZero K] (ν : BernoulliBandit K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty ν.μ
/-- Every arm mean $\mu_a(\nu)$ is bounded above by `optimalMean ν`. -/
theorem le_optimalMean [NeZero K] (ν : BernoulliBandit K) (a : Fin K) : ν.μ a ≤ optimalMean ν :=
  Finset.le_sup' ν.μ (Finset.mem_univ a)
/-- `optimalMean ν` lies in $[0, 1]$. -/
theorem optimalMean_mem_Icc [NeZero K] (ν : BernoulliBandit K) : optimalMean ν ∈ Set.Icc 0 1 :=
  ⟨le_trans (ν.μ_nonneg 0) (le_optimalMean ν 0),
    Finset.sup'_le Finset.univ_nonempty ν.μ fun a _ ↦ ν.μ_le_one a⟩
/-- Suboptimality gap $\Delta_a(\nu) = \mu^\star(\nu) - \mu_a(\nu)$ of arm $a$. -/
noncomputable def suboptimalityGap [NeZero K] (ν : BernoulliBandit K) (a : Fin K) : ℝ :=
  optimalMean ν - ν.μ a
theorem suboptimalityGap_def [NeZero K] (ν : BernoulliBandit K) (a : Fin K) :
    suboptimalityGap ν a = optimalMean ν - ν.μ a := rfl
/-- Every suboptimality gap $\Delta_a(\nu)$ is nonnegative. -/
theorem suboptimalityGap_nonneg [NeZero K] (ν : BernoulliBandit K) (a : Fin K) :
    0 ≤ suboptimalityGap ν a := sub_nonneg.mpr (le_optimalMean ν a)

/-- Cumulative expected regret $\mathrm{Reg}_T(\pi, \nu) = T \mu^\star(\nu) -
\mathbb{E}_{\nu \pi}[\sum_{t=1}^T r_t]$. -/
noncomputable def regret [NeZero K] (π : BanditPolicy K T) (ν : BernoulliBandit K) : ℝ :=
  (T : ℝ) * optimalMean ν -
    ∑ h, bernoulliInteractionDist π ν h * ∑ t : Fin T, boolToReal (h.2 t)
/-- Wald-type regret decomposition $\mathrm{Reg}_T(\pi, \nu) =
\sum_a \Delta_a(\nu)\,\mathbb{E}_{\nu \pi}[N_a(T)]$. -/
theorem regret_eq_sum_suboptimalityGap_mul_expectedPulls [NeZero K] (π : BanditPolicy K T)
    (ν : BernoulliBandit K) :
    regret π ν = ∑ a : Fin K, suboptimalityGap ν a * expectedPulls π ν a := by
  have hexp : (∑ h, bernoulliInteractionDist π ν h * ∑ t, boolToReal (h.2 t)) =
      ∑ h, bernoulliInteractionDist π ν h * ∑ t, ν.μ (h.1 t) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ sum_bernoulliInteractionDist_mul_boolToReal π ν t
  have hRHS : ∑ a, suboptimalityGap ν a * expectedPulls π ν a =
      ∑ h, ∑ a, suboptimalityGap ν a *
        (bernoulliInteractionDist π ν h * (pullCount a h.1 : ℝ)) := by
    simp_rw [expectedPulls, Finset.mul_sum]; rw [Finset.sum_comm]
  have hT : (T : ℝ) * optimalMean ν =
      ∑ h, bernoulliInteractionDist π ν h * ((T : ℝ) * optimalMean ν) := by
    rw [← Finset.sum_mul, sum_bernoulliInteractionDist_eq_one, one_mul]
  rw [regret, hexp, hRHS, hT, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hpath : (T : ℝ) * optimalMean ν - ∑ t, ν.μ (h.1 t) =
      ∑ a, suboptimalityGap ν a * (pullCount a h.1 : ℝ) := by
    rw [sum_mul_pullCount (suboptimalityGap ν) h.1]
    simp [suboptimalityGap, Finset.sum_sub_distrib]
  rw [← mul_sub, hpath, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonnegativity of cumulative regret $\mathrm{Reg}_T(\pi, \nu) \ge 0$. -/
theorem regret_nonneg [NeZero K] (π : BanditPolicy K T) (ν : BernoulliBandit K) :
    0 ≤ regret π ν := by
  rw [regret_eq_sum_suboptimalityGap_mul_expectedPulls]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (suboptimalityGap_nonneg ν a) (expectedPulls_nonneg π ν a)

/-- Consistency of a policy sequence $(\pi_T)_{T \in \mathbb{N}}$ over $\mathcal{E}$:
$\lim_{T \to \infty} \mathrm{Reg}_T(\pi_T, \nu) / T^p = 0$ for $\nu \in \mathcal{E}$, $p > 0$. -/
def IsConsistentPolicySeq [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T)
    (ℰ : Set (BernoulliBandit K)) : Prop :=
  ∀ ν ∈ ℰ, ∀ p : ℝ, 0 < p → Tendsto (fun T : ℕ ↦ regret (π T) ν / (T : ℝ) ^ p) atTop (𝓝 0)
/-- Infimal Kullback--Leibler divergence $\inf\{\mathrm{KL}(P, P') : P' \in \mathcal{M},\,
\mathrm{mean}(P') > \mu^\star\}$. -/
noncomputable def klInf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μStar : ℝ)
    (M : Set (Measure Ω)) (mean : Measure Ω → ℝ) : ℝ≥0∞ :=
  sInf (InformationTheory.klDiv P '' {P' ∈ M | μStar < mean P'})
/-- Infimal binary Kullback--Leibler divergence $\inf_{q \in (\mu^\star, 1)} \mathrm{kl}(p, q)$. -/
noncomputable def bernoulliKLInf (p μStar : ℝ) : ℝ :=
  sInf (InformationTheory.binaryKLDiv p '' Set.Ioo μStar 1)

/-- Right-monotonicity of `binaryKLDiv p` on $[p, 1)$ for $p \in [0, 1]$ and
$0 < \mu^\star \le q < 1$ with $p \le \mu^\star$. -/
theorem binaryKLDiv_mono_right_of_le {p μStar q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hμ_pos : 0 < μStar) (hpμ : p ≤ μStar) (hμq : μStar ≤ q) (hq1 : q < 1) :
    InformationTheory.binaryKLDiv p μStar ≤ InformationTheory.binaryKLDiv p q := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [InformationTheory.binaryKLDiv_zero_left, InformationTheory.binaryKLDiv_zero_left,
      neg_le_neg_iff]
    exact Real.log_le_log (sub_pos.mpr hq1) (by linarith)
  · have hmax := InformationTheory.binaryKLDiv_le_max_right hp hp_pos hpμ hμq hq1
    rw [InformationTheory.binaryKLDiv_self] at hmax
    rwa [max_eq_right (InformationTheory.binaryKLDiv_nonneg hp ⟨lt_of_lt_of_le hμ_pos hμq, hq1⟩)]
      at hmax
/-- Evaluation `bernoulliKLInf p μStar = binaryKLDiv p μStar` for $p \in [0, 1]$,
$\mu^\star \in (0, 1)$, and $p \le \mu^\star$. -/
theorem bernoulliKLInf_eq_binaryKLDiv {p μStar : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hμStar : μStar ∈ Set.Ioo 0 1) (hpμ : p ≤ μStar) :
    bernoulliKLInf p μStar = InformationTheory.binaryKLDiv p μStar := by
  have hne : (InformationTheory.binaryKLDiv p '' Set.Ioo μStar 1).Nonempty :=
    ⟨_, (μStar + 1) / 2, ⟨by linarith [hμStar.2], by linarith [hμStar.2]⟩, rfl⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne
    (fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ binaryKLDiv_mono_right_of_le hp hμStar.1 hpμ hq.1.le hq.2)
    fun c hc ↦ ?_
  let qseq : ℕ → ℝ := fun n ↦ μStar + (1 - μStar) / ((n : ℝ) + 2)
  have hq_mem : ∀ n : ℕ, qseq n ∈ Set.Ioo μStar 1 := fun n ↦ by
    have hlt : (1 - μStar) / ((n : ℝ) + 2) < 1 - μStar :=
      div_lt_self (sub_pos.mpr hμStar.2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hμStar.2) (by positivity)),
      by dsimp [qseq]; linarith⟩
  have hq_tendsto : Tendsto qseq atTop (𝓝 μStar) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  obtain ⟨n, hn⟩ := ((InformationTheory.tendsto_binaryKLDiv
    (tendsto_const_nhds (x := p)) hq_tendsto hμStar).eventually (gt_mem_nhds hc)).exists
  exact ⟨InformationTheory.binaryKLDiv p (qseq n), ⟨qseq n, hq_mem n, rfl⟩, hn⟩
/-- Arm-level identity `bernoulliKLInf (ν.μ a) (optimalMean ν) = binaryKLDiv (ν.μ a) (optimalMean
ν)` when $\mu_a(\nu) < \mu^\star(\nu) < 1$. -/
theorem bernoulliKLInf_arm_eq_binaryKLDiv [NeZero K] (ν : BernoulliBandit K) (a : Fin K)
    (ha : ν.μ a < optimalMean ν) (hopt : optimalMean ν < 1) :
    bernoulliKLInf (ν.μ a) (optimalMean ν) =
      InformationTheory.binaryKLDiv (ν.μ a) (optimalMean ν) :=
  bernoulliKLInf_eq_binaryKLDiv (ν.μ_mem_Icc a) ⟨lt_of_le_of_lt (ν.μ_nonneg a) ha, hopt⟩ ha.le

/-- View batch mechanism $\mathcal{V}^\pi_r(a) = \prod_t \pi_t(a_t \mid a_{<t}, r_{<t})$. -/
noncomputable def viewMechanism (π : BanditPolicy K T) (r : Fin T → ℝ) (a : Fin T → Fin K) : ℝ :=
  ∏ t : Fin T, π.kernel t a r (a t)
/-- Nonnegativity of `viewMechanism`. -/
theorem viewMechanism_nonneg (π : BanditPolicy K T) (r : Fin T → ℝ) (a : Fin T → Fin K) :
    0 ≤ viewMechanism π r a := trajectoryProd_nonneg π (fun _ ↦ r) a
/-- Normalization $\sum_{a \in [K]^T} \mathcal{V}^\pi_r(a) = 1$. -/
@[simp, grind =] theorem sum_viewMechanism_eq_one [NeZero K] (π : BanditPolicy K T)
    (r : Fin T → ℝ) : ∑ a : Fin T → Fin K, viewMechanism π r a = 1 :=
  sum_trajectoryProd_eq_one π (fun _ ↦ r) (fun _ _ _ _ ↦ rfl)
/-- For every reward sequence $r$, `viewMechanism π r` is a probability distribution. -/
theorem isProbDist_viewMechanism [NeZero K] (π : BanditPolicy K T) (r : Fin T → ℝ) :
    IsProbDist (viewMechanism π r) := isProbDist_trajectoryProd π (fun _ ↦ r) (fun _ _ _ _ ↦ rfl)
/-- `viewMechanism π` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_viewMechanism [NeZero K] (π : BanditPolicy K T) :
    InformationTheory.IsDiscreteMarkovKernel (viewMechanism π) := isProbDist_viewMechanism π
/-- Factorization of `bernoulliInteractionDist` into `viewMechanism` times the Bernoulli product. -/
theorem bernoulliInteractionDist_eq_viewMechanism_mul (π : BanditPolicy K T)
    (ν : BernoulliBandit K) (h : (Fin T → Fin K) × (Fin T → Bool)) :
    bernoulliInteractionDist π ν h =
      viewMechanism π (boolToReal ∘ h.2) h.1 * ∏ t, bernoulliPMF (ν.μ (h.1 t)) (h.2 t) :=
  Finset.prod_mul_distrib

/-- Table batch mechanism
$\mathcal{M}^\pi_x(a) = \prod_t \pi_t(a_t \mid (a_s, x_{s, a_s})_{s < t})$. -/
noncomputable def tableMechanism (π : BanditPolicy K T) (x : Fin T → Fin K → ℝ)
    (a : Fin T → Fin K) : ℝ := ∏ t : Fin T, π.kernel t a (fun s ↦ x s (a s)) (a t)
/-- Pointwise bridge expressing `tableMechanism` in terms of `viewMechanism`. -/
theorem tableMechanism_eq_viewMechanism (π : BanditPolicy K T) (x : Fin T → Fin K → ℝ)
    (a : Fin T → Fin K) : tableMechanism π x a = viewMechanism π (fun s ↦ x s (a s)) a := rfl
/-- Nonnegativity of `tableMechanism`. -/
theorem tableMechanism_nonneg (π : BanditPolicy K T) (x : Fin T → Fin K → ℝ)
    (a : Fin T → Fin K) : 0 ≤ tableMechanism π x a :=
  trajectoryProd_nonneg π (fun a s ↦ x s (a s)) a
/-- Normalization $\sum_{a \in [K]^T} \mathcal{M}^\pi_x(a) = 1$. -/
@[simp, grind =] theorem sum_tableMechanism_eq_one [NeZero K] (π : BanditPolicy K T)
    (x : Fin T → Fin K → ℝ) : ∑ a : Fin T → Fin K, tableMechanism π x a = 1 :=
  sum_trajectoryProd_eq_one π (fun a s ↦ x s (a s)) (fun s _ _ h ↦ by rw [h s le_rfl])
/-- For every reward table $x$, `tableMechanism π x` is a probability distribution. -/
theorem isProbDist_tableMechanism [NeZero K] (π : BanditPolicy K T) (x : Fin T → Fin K → ℝ) :
    IsProbDist (tableMechanism π x) :=
  isProbDist_trajectoryProd π (fun a s ↦ x s (a s)) (fun s _ _ h ↦ by rw [h s le_rfl])
/-- `tableMechanism π` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_tableMechanism [NeZero K] (π : BanditPolicy K T) :
    InformationTheory.IsDiscreteMarkovKernel (tableMechanism π) := isProbDist_tableMechanism π

/-- Pure $\epsilon$-Table differential privacy of a bandit policy $\pi$. -/
def IsTableDP (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP InformationTheory.AdjacentDatasets (tableMechanism π) ε
/-- Pure $\epsilon$-View differential privacy of a bandit policy $\pi$. -/
def IsViewDP (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP InformationTheory.AdjacentDatasets (viewMechanism π) ε
/-- Domain-restricted adjacency on reward tables with entries in $S \subseteq \mathbb{R}$. -/
def AdjacentTablesOn (S : Set ℝ) (x x' : Fin T → Fin K → ℝ) : Prop :=
  (∀ t a, x t a ∈ S) ∧ (∀ t a, x' t a ∈ S) ∧ InformationTheory.AdjacentDatasets x x'
/-- Domain-restricted adjacency on reward lists with entries in $S \subseteq \mathbb{R}$. -/
def AdjacentListsOn (S : Set ℝ) (r r' : Fin T → ℝ) : Prop :=
  (∀ t, r t ∈ S) ∧ (∀ t, r' t ∈ S) ∧ InformationTheory.AdjacentDatasets r r'
/-- Domain-restricted $\epsilon$-Table differential privacy on $S \subseteq \mathbb{R}$. -/
def IsTableDPOn (S : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP (AdjacentTablesOn S) (tableMechanism π) ε
/-- Domain-restricted $\epsilon$-View differential privacy on $S \subseteq \mathbb{R}$. -/
def IsViewDPOn (S : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP (AdjacentListsOn S) (viewMechanism π) ε
@[simp, grind =] theorem isTableDPOn_univ_iff (π : BanditPolicy K T) (ε : ℝ) :
    IsTableDPOn Set.univ π ε ↔ IsTableDP π ε := by simp [IsTableDPOn, IsTableDP, AdjacentTablesOn]
@[simp, grind =] theorem isViewDPOn_univ_iff (π : BanditPolicy K T) (ε : ℝ) :
    IsViewDPOn Set.univ π ε ↔ IsViewDP π ε := by simp [IsViewDPOn, IsViewDP, AdjacentListsOn]
/-- Domain-restricted equivalence of $\epsilon$-Table DP and $\epsilon$-View DP on $S$. -/
theorem isTableDPOn_iff_isViewDPOn (S : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) :
    IsTableDPOn S π ε ↔ IsViewDPOn S π ε := by
  simp only [IsTableDPOn, IsViewDPOn, InformationTheory.isPureDP_iff_pointwise, AdjacentTablesOn,
    AdjacentListsOn, InformationTheory.adjacentDatasets_iff]
  refine ⟨fun hTab r r' ⟨hr, hr', t₀, hAdj⟩ a ↦ ?_, fun hView x x' ⟨hx, hx', t₀, hAdj⟩ a ↦ ?_⟩
  · exact hTab ⟨fun t _ ↦ hr t, fun t _ ↦ hr' t, t₀, fun t ht ↦ funext fun _ ↦ hAdj t ht⟩ a
  · exact hView ⟨fun t ↦ hx t (a t), fun t ↦ hx' t (a t), t₀,
      fun t ht ↦ congrFun (hAdj t ht) (a t)⟩ a
/-- Equivalence of pure $\epsilon$-Table DP and pure $\epsilon$-View DP for every policy $\pi$. -/
theorem isTableDP_iff_isViewDP (π : BanditPolicy K T) (ε : ℝ) :
    IsTableDP π ε ↔ IsViewDP π ε := by
  rw [← isTableDPOn_univ_iff, ← isViewDPOn_univ_iff, isTableDPOn_iff_isViewDPOn]

/-- A deterministic $T$-round bandit policy over $K$ arms chooses an arm `step t a r` at each
round $t \in \mathrm{Fin}\,T$ depending only on the strict prefix $(a_s, r_s)_{s < t}$. -/
structure DeterministicPolicy (K T : ℕ) where
  /-- Deterministic arm selection rule at round $t$. -/
  step : (t : Fin T) → (Fin T → Fin K) → (Fin T → ℝ) → Fin K
  /-- Strict prefix locality: `step t a r` depends only on $(a_s, r_s)$ for $s < t$. -/
  congr_prefix : ∀ (t : Fin T) {a a' : Fin T → Fin K} {r r' : Fin T → ℝ},
    (∀ s : Fin T, s < t → a s = a' s ∧ r s = r' s) → step t a r = step t a' r'

/-- Recursive execution trajectory of a deterministic policy $\pi$ on $r : \mathrm{Fin}\,T \to
\mathbb{R}$. -/
def DeterministicPolicy.run [NeZero K] (π : DeterministicPolicy K T) (r : Fin T → ℝ) :
    Fin T → Fin K :=
  WellFounded.fix (C := fun _ ↦ Fin K) (WellFoundedRelation.wf (α := Fin T)) fun t ih ↦
    π.step t (fun s ↦ if h : s < t then ih s h else 0) r
/-- Fixed-point equation at round $t$ for `DeterministicPolicy.run`. -/
theorem DeterministicPolicy.run_apply [NeZero K] (π : DeterministicPolicy K T) (r : Fin T → ℝ)
    (t : Fin T) : π.run r t = π.step t (π.run r) r := by
  change WellFounded.fix (C := fun _ ↦ Fin K) (WellFoundedRelation.wf (α := Fin T)) _ t = _
  rw [WellFounded.fix_eq]; exact π.congr_prefix t fun s hs ↦ ⟨dite_eq_left hs, rfl⟩
/-- Fixed-point characterization `π.run r = a ↔ ∀ t, π.step t a r = a t`. -/
theorem DeterministicPolicy.run_eq_iff [NeZero K] (π : DeterministicPolicy K T) (r : Fin T → ℝ)
    (a : Fin T → Fin K) : π.run r = a ↔ ∀ t : Fin T, π.step t a r = a t := by
  refine ⟨fun hEq t ↦ hEq ▸ (π.run_apply r t).symm, fun ha ↦ funext fun t ↦ ?_⟩
  induction t using WellFounded.induction (WellFoundedRelation.wf (α := Fin T)) with
  | h t ih => rw [π.run_apply, ← ha t]; exact π.congr_prefix t fun s hs ↦ ⟨ih s hs, rfl⟩
/-- Prefix locality of `DeterministicPolicy.run`: agreement of $r, r'$ on $s < m$ implies
agreement of `π.run r` and `π.run r'` on $t \le m$. -/
theorem DeterministicPolicy.run_congr_prefix [NeZero K] (π : DeterministicPolicy K T)
    {r r' : Fin T → ℝ} {m : ℕ} (hr : ∀ s : Fin T, s.1 < m → r s = r' s) {t : Fin T}
    (ht : t.1 ≤ m) : π.run r t = π.run r' t := by
  induction t using WellFounded.induction (WellFoundedRelation.wf (α := Fin T)) with
  | h t ih =>
    rw [π.run_apply, π.run_apply]
    exact π.congr_prefix t fun s hs ↦ ⟨ih s hs (le_trans hs.le ht), hr s (lt_of_lt_of_le hs ht)⟩
/-- Strict-prefix locality of `DeterministicPolicy.run` at round $t$. -/
theorem DeterministicPolicy.run_congr_lt [NeZero K] (π : DeterministicPolicy K T)
    {r r' : Fin T → ℝ} {t : Fin T} (hr : ∀ s < t, r s = r' s) : π.run r t = π.run r' t :=
  π.run_congr_prefix (m := t.1) hr le_rfl

/-- Event of seeds $\xi \in \Omega$ whose deterministic policy $f(\xi)$ matches $(a_s)_{s < m}$ on
reward sequence $r$. -/
def matchesPrefix {Ω : Type*} (f : Ω → DeterministicPolicy K T) (a : Fin T → Fin K)
    (r : Fin T → ℝ) (m : ℕ) : Set Ω := {ξ : Ω | ∀ s : Fin T, s.1 < m → (f ξ).step s a r = a s}
private lemma matchesPrefix_succ {Ω : Type*} (f : Ω → DeterministicPolicy K T) (a : Fin T → Fin K)
    (r : Fin T → ℝ) {m : ℕ} (hm : m < T) : matchesPrefix f a r (m + 1) =
      matchesPrefix f a r m ∩ {ξ : Ω | (f ξ).step ⟨m, hm⟩ a r = a ⟨m, hm⟩} := by
  ext ξ; simp only [matchesPrefix, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩,
    fun ⟨h1, h2⟩ s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (h1 s) fun heq ↦
      (Fin.ext heq : s = ⟨m, hm⟩) ▸ h2⟩
private lemma matchesPrefix_horizon [NeZero K] {Ω : Type*} (f : Ω → DeterministicPolicy K T)
    (a : Fin T → Fin K) (r : Fin T → ℝ) : matchesPrefix f a r T = {ξ : Ω | (f ξ).run r = a} := by
  ext ξ; simp only [matchesPrefix, Set.mem_ofPred_eq, (f ξ).run_eq_iff r a]
  exact ⟨fun h s ↦ h s s.2, fun h s _ ↦ h s⟩
/-- Measurability of `matchesPrefix f a r m` whenever each `ξ ↦ (f ξ).step s a r` is measurable. -/
theorem measurableSet_matchesPrefix {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (a : Fin T → Fin K) (r : Fin T → ℝ) (m : ℕ) : MeasurableSet (matchesPrefix f a r m) := by
  have hEq : matchesPrefix f a r m =
      ⋂ s : Fin T, ⋂ (_ : s.1 < m), (fun ξ ↦ (f ξ).step s a r) ⁻¹' {a s} := by
    ext; simp [matchesPrefix]
  rw [hEq]
  exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
    (hf s a r) (measurableSet_singleton (a s))
/-- Measurability of `{ξ : Ω | (f ξ).run r = a}`. -/
theorem measurableSet_run_eq [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (r : Fin T → ℝ) (a : Fin T → Fin K) : MeasurableSet {ξ : Ω | (f ξ).run r = a} :=
  matchesPrefix_horizon f a r ▸ measurableSet_matchesPrefix f hf a r T
private lemma matchesPrefix_congr {Ω : Type*} (f : Ω → DeterministicPolicy K T) {t : Fin T}
    {a a' : Fin T → Fin K} {r r' : Fin T → ℝ} (h : ∀ s < t, a s = a' s ∧ r s = r' s) :
    matchesPrefix f a r t.1 = matchesPrefix f a' r' t.1 := by
  ext ξ; refine forall₂_congr fun s (hs : s < t) ↦ ?_
  rw [(f ξ).congr_prefix s fun u hu ↦ h u (lt_trans hu hs), (h s hs).1]

/-- Behavioral `BanditPolicy` (Kuhn's realization) induced by drawing $\xi \sim P$ and executing
the deterministic policy $f(\xi)$, falling back to uniform arm selection on null prefixes. -/
noncomputable def BanditPolicy.ofRandomized [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r) : BanditPolicy K T where
  kernel t a r act :=
    if P.real (matchesPrefix f a r t.1) = 0 then (K : ℝ)⁻¹
    else P.real (matchesPrefix f a r t.1 ∩ {ξ : Ω | (f ξ).step t a r = act}) /
      P.real (matchesPrefix f a r t.1)
  congr_prefix t {a a' r r'} h := by
    funext act
    have hact : {ξ : Ω | (f ξ).step t a r = act} = {ξ : Ω | (f ξ).step t a' r' = act} := by
      ext ξ; simp only [Set.mem_ofPred_eq, (f ξ).congr_prefix t h]
    simp only [matchesPrefix_congr f h, hact]
  nonneg _ _ _ _ := by
    split_ifs; · exact inv_nonneg.mpr (Nat.cast_nonneg K)
    · exact div_nonneg measureReal_nonneg measureReal_nonneg
  sum_eq_one t a r := by
    split_ifs with h0
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))
    · simp_rw [← Finset.sum_div]
      have hd : PairwiseDisjoint (Finset.univ : Finset (Fin K))
          (fun act : Fin K ↦ matchesPrefix f a r t.1 ∩ {ξ : Ω | (f ξ).step t a r = act}) :=
        fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2)
      have hm : ∀ act ∈ (Finset.univ : Finset (Fin K)),
          MeasurableSet (matchesPrefix f a r t.1 ∩ {ξ : Ω | (f ξ).step t a r = act}) :=
        fun act _ ↦ (measurableSet_matchesPrefix f hf a r t.1).inter
          ((hf t a r) (measurableSet_singleton act))
      rw [← measureReal_biUnion_finset hd hm (fun _ _ ↦ measure_ne_top P _),
        show (⋃ act ∈ (Finset.univ : Finset (Fin K)),
          matchesPrefix f a r t.1 ∩ {ξ : Ω | (f ξ).step t a r = act}) =
            matchesPrefix f a r t.1 by ext; simp, div_self h0]

private lemma prod_ofRandomized_lt_eq_measureReal [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r) (r : Fin T → ℝ) (a : Fin T → Fin K) :
    ∀ {m : ℕ}, m ≤ T →
      (∏ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < m),
        (BanditPolicy.ofRandomized P f hf).kernel t a r (a t)) = P.real (matchesPrefix f a r m)
  | 0, _ => by
    rw [show Finset.univ.filter (fun t : Fin T ↦ t.1 < 0) = ∅ by ext; simp, Finset.prod_empty,
      show matchesPrefix f a r 0 = Set.univ by ext; simp [matchesPrefix], probReal_univ]
  | m + 1, hm => by
    let tm : Fin T := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < m + 1) =
        insert tm (Finset.univ.filter (fun t : Fin T ↦ t.1 < m)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun hEq ↦ Or.inl (Fin.ext hEq)),
        fun h ↦ h.elim (fun hEq ↦ hEq ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
    rw [hfilt, Finset.prod_insert (by simp [tm]), mul_comm,
      prod_ofRandomized_lt_eq_measureReal P f hf r a (Nat.le_of_lt hm)]
    change P.real (matchesPrefix f a r m) *
      (if P.real (matchesPrefix f a r m) = 0 then (K : ℝ)⁻¹
        else P.real (matchesPrefix f a r m ∩ {ξ : Ω | (f ξ).step tm a r = a tm}) /
          P.real (matchesPrefix f a r m)) = P.real (matchesPrefix f a r (m + 1))
    rw [matchesPrefix_succ f a r hm]; split_ifs with h0
    · rw [h0, zero_mul]
      exact le_antisymm measureReal_nonneg (h0 ▸ measureReal_mono Set.inter_subset_left)
    · exact mul_div_cancel₀ _ h0
/-- Telescoping behavioral realization identity:
`viewMechanism (BanditPolicy.ofRandomized P f hf) r a = P.real {ξ | (f ξ).run r = a}`. -/
theorem viewMechanism_ofRandomized [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r) (r : Fin T → ℝ) (a : Fin T → Fin K) :
    viewMechanism (BanditPolicy.ofRandomized P f hf) r a = P.real {ξ : Ω | (f ξ).run r = a} := by
  have hT := prod_ofRandomized_lt_eq_measureReal P f hf r a le_rfl
  rwa [show Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ by ext; simp,
    matchesPrefix_horizon] at hT

/-- Stack-based execution `(a, b)` of a deterministic policy $\pi$ on an arm-indexed reward stack
`stack : Fin K → Fin T → Bool`, reading `stack (a_t)` at index `pullCountBefore a t`. -/
def DeterministicPolicy.runStack [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) : (Fin T → Fin K) × (Fin T → Bool) :=
  let b : Fin T → Bool :=
    WellFounded.fix (C := fun _ ↦ Bool) (WellFoundedRelation.wf (α := Fin T)) fun t ih ↦
      let aPad := π.run fun s ↦ if h : s < t then boolToReal (ih s h) else 0
      stack (aPad t) ⟨pullCountBefore aPad t, pullCountBefore_lt aPad t⟩
  (π.run (boolToReal ∘ b), b)
/-- The action sequence `(π.runStack stack).1` equals `π.run` applied to the realized rewards. -/
theorem DeterministicPolicy.runStack_fst [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) :
    (π.runStack stack).1 = π.run (boolToReal ∘ (π.runStack stack).2) := rfl
/-- Action step equation at round $t$ for `DeterministicPolicy.runStack`. -/
theorem DeterministicPolicy.runStack_fst_apply [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) (t : Fin T) :
    (π.runStack stack).1 t = π.step t (π.runStack stack).1 (boolToReal ∘ (π.runStack stack).2) :=
  π.run_apply (boolToReal ∘ (π.runStack stack).2) t
/-- Reward step equation at round $t$ for `DeterministicPolicy.runStack`. -/
theorem DeterministicPolicy.runStack_snd_apply [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) (t : Fin T) :
    (π.runStack stack).2 t = stack ((π.runStack stack).1 t)
      ⟨pullCountBefore (π.runStack stack).1 t, pullCountBefore_lt (π.runStack stack).1 t⟩ := by
  let F : (u : Fin T) → ((s : Fin T) → s < u → Bool) → Bool := fun u ih ↦
    let aPad := π.run fun s ↦ if h : s < u then boolToReal (ih s h) else 0
    stack (aPad u) ⟨pullCountBefore aPad u, pullCountBefore_lt aPad u⟩
  change WellFounded.fix (C := fun _ ↦ Bool) (WellFoundedRelation.wf (α := Fin T)) F t = _
  rw [WellFounded.fix_eq]
  have hpre : ∀ u ≤ t,
      π.run (fun s ↦ if h : s < t then boolToReal ((π.runStack stack).2 s) else 0) u =
        (π.runStack stack).1 u :=
    fun u hu ↦ π.run_congr_prefix (m := t.1) (fun s hs ↦ (dite_eq_left hs :
      (if h : s < t then boolToReal ((π.runStack stack).2 s) else 0) =
        boolToReal ((π.runStack stack).2 s))) hu
  exact congrArg₂ stack (hpre t le_rfl) (Fin.ext (pullCountBefore_congr hpre))
/-- Characterization of `(π.runStack stack).2 = b₀` via stack entries along
`π.run (boolToReal ∘ b₀)`. -/
theorem DeterministicPolicy.runStack_snd_eq_iff [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) (b₀ : Fin T → Bool) :
    (π.runStack stack).2 = b₀ ↔ ∀ t : Fin T, stack (π.run (boolToReal ∘ b₀) t)
      ⟨pullCountBefore (π.run (boolToReal ∘ b₀)) t,
        pullCountBefore_lt (π.run (boolToReal ∘ b₀)) t⟩ = b₀ t := by
  refine ⟨fun hb t ↦ ?_, fun hst ↦ funext fun t ↦ ?_⟩
  · simpa [DeterministicPolicy.runStack_fst, hb] using (π.runStack_snd_apply stack t).symm
  · induction t using WellFounded.induction (WellFoundedRelation.wf (α := Fin T)) with
    | h t ih =>
      have hpre : ∀ u ≤ t, (π.runStack stack).1 u = π.run (boolToReal ∘ b₀) u :=
        fun u hu ↦ π.run_congr_prefix (m := t.1) (fun s hs ↦ congrArg boolToReal (ih s hs)) hu
      exact (π.runStack_snd_apply stack t).trans
        ((congrArg₂ stack (hpre t le_rfl) (Fin.ext (pullCountBefore_congr hpre))).trans (hst t))
/-- Joint trajectory characterization of `π.runStack stack = h`. -/
theorem DeterministicPolicy.runStack_eq_iff [NeZero K] (π : DeterministicPolicy K T)
    (stack : Fin K → Fin T → Bool) (h : (Fin T → Fin K) × (Fin T → Bool)) :
    π.runStack stack = h ↔ π.run (boolToReal ∘ h.2) = h.1 ∧
      ∀ t : Fin T, stack (h.1 t) ⟨pullCountBefore h.1 t, pullCountBefore_lt h.1 t⟩ = h.2 t := by
  rw [Prod.ext_iff, π.runStack_fst]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [h2] at h1; have hsnd := (π.runStack_snd_eq_iff stack h.2).mp h2
    rw [h1] at hsnd; exact ⟨h1, hsnd⟩
  · have hsnd : (π.runStack stack).2 = h.2 := (π.runStack_snd_eq_iff stack h.2).mpr (h1.symm ▸ h2)
    exact ⟨hsnd ▸ h1, hsnd⟩

private lemma sum_filter_prod_of_injective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (w : ι → α → ℝ) (hw : ∀ j : ι, ∑ x : α, w j x = 1)
    {φ : Fin T → ι} (hφ : Function.Injective φ) (v : Fin T → α) :
    (∑ f ∈ Finset.univ.filter (fun f : ι → α ↦ ∀ t : Fin T, f (φ t) = v t), ∏ j : ι, w j (f j)) =
      ∏ t : Fin T, w (φ t) (v t) := by
  classical
  let s : ι → Finset α := fun j ↦ if h : ∃ t : Fin T, φ t = j then {v h.choose} else Finset.univ
  have hs_phi : ∀ t : Fin T, s (φ t) = {v t} := fun t ↦ by
    have hex : ∃ t' : Fin T, φ t' = φ t := ⟨t, rfl⟩
    rw [show s (φ t) = {v hex.choose} from dite_eq_left hex, hφ hex.choose_spec]
  have hpi : Fintype.piFinset s =
      Finset.univ.filter (fun f : ι → α ↦ ∀ t : Fin T, f (φ t) = v t) := by
    ext f; simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hf t ↦ Finset.mem_singleton.mp (hs_phi t ▸ hf (φ t)), fun hf j ↦ ?_⟩
    by_cases hex : ∃ t : Fin T, φ t = j
    · rw [show s j = {v hex.choose} from dite_eq_left hex, Finset.mem_singleton]
      exact (congrArg f hex.choose_spec).symm.trans (hf hex.choose)
    · rw [show s j = Finset.univ from dite_eq_right hex]; exact Finset.mem_univ (f j)
  rw [← hpi, ← Finset.prod_univ_sum]
  have hsub : (∏ j ∈ Finset.univ.image φ, ∑ x ∈ s j, w j x) = ∏ j : ι, ∑ x ∈ s j, w j x := by
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : ¬ ∃ t : Fin T, φ t = j := by simpa [Finset.mem_image] using hj
    rw [show s j = Finset.univ from dite_eq_right hnot]; exact hw j
  rw [← hsub, Finset.prod_image (fun _ _ _ _ h ↦ hφ h)]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [hs_phi t, Finset.sum_singleton]
private lemma sum_filter_bernoulli_stack_of_trajectory (ν : BernoulliBandit K)
    (a : Fin T → Fin K) (b : Fin T → Bool) :
    (∑ st ∈ Finset.univ.filter (fun st : Fin K → Fin T → Bool ↦
        ∀ t : Fin T, st (a t) ⟨pullCountBefore a t, pullCountBefore_lt a t⟩ = b t),
      ∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) =
    ∏ t : Fin T, bernoulliPMF (ν.μ (a t)) (b t) := by
  let φ : Fin T → Fin K × Fin T := fun t ↦ (a t, ⟨pullCountBefore a t, pullCountBefore_lt a t⟩)
  refine (?_ : _ = ∑ f ∈ Finset.univ.filter (fun f : Fin K × Fin T → Bool ↦ ∀ t, f (φ t) = b t),
      ∏ p : Fin K × Fin T, bernoulliPMF (ν.μ p.1) (f p)).trans
    (sum_filter_prod_of_injective (fun p x ↦ bernoulliPMF (ν.μ p.1) x)
      (fun p ↦ sum_bernoulliPMF (ν.μ p.1)) (injective_arm_pullCountBefore a) b)
  simp_rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.curry (Fin K) (Fin T) Bool)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hprod := (Fintype.prod_prod_type (fun p : Fin K × Fin T ↦ bernoulliPMF (ν.μ p.1) (f p))).symm
  split_ifs <;> first | exact hprod | rfl | contradiction

/-- Cylinder marginalization identity for reward stacks: under independent Bernoulli stack entries
$\mathrm{st}_{i, n} \sim \mathrm{Ber}(\mu_i)$, the probability of stacks whose execution under $\pi$
yields $b_0$ equals $\prod_t \mathrm{Ber}(\mu_{(\pi.\mathrm{run}\,r_0)_t})(b_{0,t})$. -/
theorem sum_filter_runStack_snd_eq [NeZero K] (π : DeterministicPolicy K T)
    (ν : BernoulliBandit K) (b₀ : Fin T → Bool) :
    (∑ st ∈ Finset.univ.filter (fun st : Fin K → Fin T → Bool ↦ (π.runStack st).2 = b₀),
      ∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) =
      ∏ t : Fin T, bernoulliPMF (ν.μ (π.run (boolToReal ∘ b₀) t)) (b₀ t) := by
  have hfilt : Finset.univ.filter (fun st : Fin K → Fin T → Bool ↦ (π.runStack st).2 = b₀) =
      Finset.univ.filter (fun st : Fin K → Fin T → Bool ↦ ∀ t : Fin T,
        st (π.run (boolToReal ∘ b₀) t) ⟨pullCountBefore (π.run (boolToReal ∘ b₀)) t,
          pullCountBefore_lt (π.run (boolToReal ∘ b₀)) t⟩ = b₀ t) := by
    ext st; simp [π.runStack_snd_eq_iff]
  rw [hfilt]; exact sum_filter_bernoulli_stack_of_trajectory ν (π.run (boolToReal ∘ b₀)) b₀

private lemma runStack_eq_set [NeZero K] {Ω : Type*} (f : Ω → DeterministicPolicy K T)
    (st : Fin K → Fin T → Bool) (h : (Fin T → Fin K) × (Fin T → Bool))
    [Decidable (∀ t : Fin T,
      st (h.1 t) ⟨pullCountBefore h.1 t, pullCountBefore_lt h.1 t⟩ = h.2 t)] :
    {ξ : Ω | (f ξ).runStack st = h} =
      if (∀ t : Fin T, st (h.1 t) ⟨pullCountBefore h.1 t, pullCountBefore_lt h.1 t⟩ = h.2 t) then
        {ξ : Ω | (f ξ).run (boolToReal ∘ h.2) = h.1} else ∅ := by
  ext ξ; split_ifs with hst <;> simp [(f ξ).runStack_eq_iff, hst]
/-- Measurability of the stack-execution fiber `{ξ : Ω | (f ξ).runStack st = h}`. -/
theorem measurableSet_runStack_eq [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (st : Fin K → Fin T → Bool) (h : (Fin T → Fin K) × (Fin T → Bool)) :
    MeasurableSet {ξ : Ω | (f ξ).runStack st = h} := by
  classical
  rw [runStack_eq_set f st h]; split_ifs
  exacts [measurableSet_run_eq f hf (boolToReal ∘ h.2) h.1, MeasurableSet.empty]
private lemma integral_fintype_comp {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    (P : Measure Ω) [IsFiniteMeasure P] {Φ : Ω → H}
    (hΦ : ∀ h : H, MeasurableSet {ξ : Ω | Φ ξ = h}) (g : H → ℝ) :
    ∫ ξ, g (Φ ξ) ∂P = ∑ h : H, P.real {ξ : Ω | Φ ξ = h} * g h := by
  classical
  have hpt : (fun ξ : Ω ↦ g (Φ ξ)) =
      fun ξ : Ω ↦ ∑ h : H, ({ξ' : Ω | Φ ξ' = h}).indicator (fun _ ↦ g h) ξ := by
    ext ξ; rw [show (∑ h : H, ({ξ' : Ω | Φ ξ' = h}).indicator (fun _ ↦ g h) ξ) =
      ∑ h : H, if Φ ξ = h then g h else 0 from Finset.sum_congr rfl fun h _ ↦ by
        by_cases hxh : Φ ξ = h <;> simp [hxh], Finset.sum_ite_eq Finset.univ (Φ ξ) g]; simp
  rw [hpt, integral_finsetSum Finset.univ (fun h _ ↦ (integrable_const (g h)).indicator (hΦ h))]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [integral_indicator_const (g h) (hΦ h), smul_eq_mul]

/-- Exact reward-stack expectation coupling for `BanditPolicy.ofRandomized P f hf` over independent
Bernoulli reward stacks and internal randomness $\xi \sim P$. -/
theorem sum_bernoulliInteractionDist_ofRandomized_mul [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (ν : BernoulliBandit K) (g : (Fin T → Fin K) × (Fin T → Bool) → ℝ) :
    (∑ h : (Fin T → Fin K) × (Fin T → Bool),
      bernoulliInteractionDist (BanditPolicy.ofRandomized P f hf) ν h * g h) =
      ∑ st : Fin K → Fin T → Bool,
        (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
          ∫ ξ, g ((f ξ).runStack st) ∂P := by
  classical
  simp_rw [integral_fintype_comp P (measurableSet_runStack_eq f hf _) g, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hfiber : ∀ st : Fin K → Fin T → Bool,
      (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
        (P.real {ξ : Ω | (f ξ).runStack st = h} * g h) =
      (if ∀ t : Fin T, st (h.1 t) ⟨pullCountBefore h.1 t, pullCountBefore_lt h.1 t⟩ = h.2 t then
        ∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n) else 0) *
      (P.real {ξ : Ω | (f ξ).run (boolToReal ∘ h.2) = h.1} * g h) := fun st ↦ by
    rw [runStack_eq_set f st h]; split_ifs <;> simp
  simp_rw [hfiber, ← Finset.sum_mul, ← Finset.sum_filter,
    sum_filter_bernoulli_stack_of_trajectory ν h.1 h.2,
    bernoulliInteractionDist_eq_viewMechanism_mul,
    viewMechanism_ofRandomized P f hf (boolToReal ∘ h.2) h.1]; ring
/-- Expected pulls of arm $a$ under `BanditPolicy.ofRandomized P f hf` expressed via independent
Bernoulli reward stacks. -/
theorem expectedPulls_ofRandomized_eq_sum_stack [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → DeterministicPolicy K T)
    (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r) (ν : BernoulliBandit K) (a : Fin K) :
    expectedPulls (BanditPolicy.ofRandomized P f hf) ν a =
      ∑ st : Fin K → Fin T → Bool,
        (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
          ∫ ξ, (pullCount a ((f ξ).runStack st).1 : ℝ) ∂P :=
  sum_bernoulliInteractionDist_ofRandomized_mul P f hf ν (fun h ↦ (pullCount a h.1 : ℝ))

end Papers.arxiv_2505_05613
