module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.WeightedBellman

/-!
# Finite-Support `PMF` Expectations and Online Markov Rollouts

Constructive `PMF` expectation infrastructure (`expVal`) and finite-horizon Markov rollout kernels
(`expectedRollout`, `approxRollout`) for *Policy Mirror Descent with Temporal Difference Learning:
Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`):

- **Finite-support `PMF` expectation (`expVal`)**: linearity, monotonicity, tower property under
  `PMF.bind`, pushforward under `PMF.map`, uniform expectation, and Cauchy–Schwarz / Jensen.
- **Expected TD-PMD rollout (`expectedRollout`)**: state marginal identity
  (`expVal_expectedRollout_state_ind`), conditional TD-error expectation, and prefix–suffix
  trajectory splitting
  (`expVal_expectedRollout_split`).
- **Approximate TD-PMD mixed-policy rollout (`approxRollout`)**: state marginal identity,
  conditional TD-error expectation, and prefix–suffix trajectory splitting
  (`expVal_approxRollout_split`).

## Source correspondence

- `manuscript.tex`:
  - Eq. `\label{eq:Expected-TD-AC-PMD:delta-expectation}`: `expVal_expectedRollout_tdError`.
  - Eq. `\label{eq:Approximated-TD-AC-PMD:MDP-ergodicity}`: `expVal_approxRollout_state_ind`.
  - Eq. `\label{eq:Approximated-TD-AC-PMD:delta-expectation}`: `expVal_approxRollout_tdError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Expectation on Finite-Support `PMF`s -/

section PMFExpectation

lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (x : α) : (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

lemma abs_entry_le_tvDistVec {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (heq : ∑ x : S, μ x = ∑ x : S, ν x) (s : S) :
    |μ s - ν s| ≤ tvDistVec μ ν := by
  simpa using abs_sum_sub_le_tvDistVec heq {s}

/-- Expectation $\mathbb{E}_{x \sim p}[f(x)] = \sum'_x p(x) f(x)$ of a real-valued observable on a
`PMF`. -/
noncomputable def expVal {α : Type*} (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x : α, (p x).toReal * f x

lemma expVal_def {α : Type*} (p : PMF α) (f : α → ℝ) :
    expVal p f = ∑' x : α, (p x).toReal * f x := rfl

lemma expVal_eq_sum {α : Type*} {p : PMF α} (hp : p.support.Finite) (f : α → ℝ) :
    expVal p f = ∑ x ∈ hp.toFinset, (p x).toReal * f x := by
  rw [expVal_def]
  refine tsum_eq_sum fun x hx ↦ ?_
  have h0 : p x = 0 := by
    by_contra hne
    exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
  rw [h0, ENNReal.toReal_zero, zero_mul]

lemma expVal_eq_fintype_sum {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    expVal p f = ∑ x : α, (p x).toReal * f x := by
  rw [expVal_def, tsum_fintype]

lemma finite_support_pure {α : Type*} (a : α) : (PMF.pure a).support.Finite := by
  rw [PMF.support_pure]
  exact Set.finite_singleton a

lemma finite_support_bind {α β : Type*} {p : PMF α} {g : α → PMF β}
    (hp : p.support.Finite) (hg : ∀ a ∈ p.support, (g a).support.Finite) :
    (p.bind g).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion hg

lemma finite_support_of_finite {α : Type*} [Finite α] (p : PMF α) : p.support.Finite :=
  Set.toFinite p.support

lemma sum_toReal_mem_support {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  have hts : ∑' x, p x = ∑ x ∈ hp.toFinset, p x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    by_contra hne
    exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
  have h1 : (∑ x ∈ hp.toFinset, p x) = 1 := by
    rw [← hts]
    exact p.tsum_coe
  have hne : ∀ x ∈ hp.toFinset, p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  calc ∑ x ∈ hp.toFinset, (p x).toReal
      = (∑ x ∈ hp.toFinset, p x).toReal := (ENNReal.toReal_sum hne).symm
    _ = (1 : ENNReal).toReal := by rw [h1]
    _ = 1 := ENNReal.toReal_one

@[simp]
lemma expVal_pure {α : Type*} (a : α) (f : α → ℝ) :
    expVal (PMF.pure a) f = f a := by
  rw [expVal_eq_sum (finite_support_pure a)]
  have hsub : (finite_support_pure a).toFinset = {a} := by
    ext x
    simp
  rw [hsub, Finset.sum_singleton, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toReal_one, one_mul]

@[simp]
lemma expVal_const {α : Type*} {p : PMF α} (hp : p.support.Finite) (c : ℝ) :
    expVal p (fun _ ↦ c) = c := by
  rw [expVal_eq_sum hp, ← Finset.sum_mul, sum_toReal_mem_support hp, one_mul]

lemma expVal_add {α : Type*} {p : PMF α} (hp : p.support.Finite) (f g : α → ℝ) :
    expVal p (fun x ↦ f x + g x) = expVal p f + expVal p g := by
  simp only [expVal_eq_sum hp, mul_add, Finset.sum_add_distrib]

lemma expVal_sub {α : Type*} {p : PMF α} (hp : p.support.Finite) (f g : α → ℝ) :
    expVal p (fun x ↦ f x - g x) = expVal p f - expVal p g := by
  simp only [expVal_eq_sum hp, mul_sub, Finset.sum_sub_distrib]

lemma expVal_mul_left {α : Type*} {p : PMF α} (hp : p.support.Finite) (c : ℝ) (f : α → ℝ) :
    expVal p (fun x ↦ c * f x) = c * expVal p f := by
  simp only [expVal_eq_sum hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma expVal_mul_right {α : Type*} {p : PMF α} (hp : p.support.Finite) (f : α → ℝ) (c : ℝ) :
    expVal p (fun x ↦ f x * c) = expVal p f * c := by
  simp only [expVal_eq_sum hp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma expVal_sum {α ι : Type*} {p : PMF α} (hp : p.support.Finite) (s : Finset ι)
    (f : ι → α → ℝ) :
    expVal p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, expVal p (f i) := by
  simp only [expVal_eq_sum hp, Finset.mul_sum]
  exact Finset.sum_comm

lemma expVal_nonneg {α : Type*} {p : PMF α} (hp : p.support.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ p.support, 0 ≤ f x) : 0 ≤ expVal p f := by
  rw [expVal_eq_sum hp]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (hf x (hp.mem_toFinset.mp hx))

lemma expVal_mono {α : Type*} {p : PMF α} (hp : p.support.Finite) {f g : α → ℝ}
    (hfg : ∀ x ∈ p.support, f x ≤ g x) : expVal p f ≤ expVal p g := by
  rw [← sub_nonneg, ← expVal_sub hp]
  exact expVal_nonneg hp fun x hx ↦ sub_nonneg.mpr (hfg x hx)

lemma expVal_mono_of_le {α : Type*} {p : PMF α} (hp : p.support.Finite) {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : expVal p f ≤ expVal p g :=
  expVal_mono hp fun x _ ↦ hfg x

lemma abs_expVal_le {α : Type*} {p : PMF α} (hp : p.support.Finite) (f : α → ℝ) :
    |expVal p f| ≤ expVal p (fun x ↦ |f x|) := by
  rw [expVal_eq_sum hp, expVal_eq_sum hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

lemma expVal_congr {α : Type*} {p : PMF α} (hp : p.support.Finite) {f g : α → ℝ}
    (hfg : ∀ x ∈ p.support, f x = g x) : expVal p f = expVal p g := by
  rw [expVal_eq_sum hp, expVal_eq_sum hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfg x (hp.mem_toFinset.mp hx)]

lemma sq_expVal_le_expVal_sq {α : Type*} {p : PMF α} (hp : p.support.Finite) (f : α → ℝ) :
    expVal p f ^ 2 ≤ expVal p (fun x ↦ f x ^ 2) := by
  let m : ℝ := expVal p f
  have hexp : 0 ≤ expVal p (fun x ↦ (f x - m) ^ 2) :=
    expVal_nonneg hp fun x _ ↦ sq_nonneg _
  have hid : expVal p (fun x ↦ (f x - m) ^ 2) = expVal p (fun x ↦ f x ^ 2) - m ^ 2 := by
    have h1 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x ↦ by ring
    simp only [h1]
    rw [expVal_add hp, expVal_sub hp, expVal_mul_left hp, expVal_const hp]
    ring
  linarith

lemma expVal_bind {α β : Type*} {p : PMF α} {g : α → PMF β}
    (hp : p.support.Finite) (hg : ∀ a ∈ p.support, (g a).support.Finite) (f : β → ℝ) :
    expVal (p.bind g) f = expVal p (fun a ↦ expVal (g a) f) := by
  have hpb : (p.bind g).support.Finite := finite_support_bind hp hg
  rw [expVal_eq_sum hpb, expVal_eq_sum hp]
  have hsup : ∀ a ∈ hp.toFinset,
      (p a).toReal * expVal (g a) f =
        ∑ b ∈ hpb.toFinset, (p a).toReal * (g a b).toReal * f b := by
    intro a ha
    have ha_sup : a ∈ p.support := hp.mem_toFinset.mp ha
    rw [expVal_eq_sum (hg a ha_sup), Finset.mul_sum]
    simp_rw [← mul_assoc]
    refine Finset.sum_subset ?_ ?_
    · intro b hb
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, PMF.bind_apply]
      have hga : g a b ≠ 0 := (PMF.mem_support_iff (g a) b).mp ((hg a ha_sup).mem_toFinset.mp hb)
      have hpa : p a ≠ 0 := (PMF.mem_support_iff p a).mp ha_sup
      have hmul_ne : p a * g a b ≠ 0 := mul_ne_zero hpa hga
      intro hzero
      have hle : p a * g a b ≤ ∑' x, p x * g x b :=
        le_tsum (fun x ↦ p x * g x b) a
      exact hmul_ne (le_antisymm (hzero ▸ hle) bot_le)
    · intro b _ hb
      have h0 : g a b = 0 := by
        by_contra hne
        exact hb ((hg a ha_sup).mem_toFinset.mpr ((PMF.mem_support_iff (g a) b).mpr hne))
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_mul]
  calc ∑ b ∈ hpb.toFinset, ((p.bind g) b).toReal * f b
      = ∑ b ∈ hpb.toFinset, (∑ a ∈ hp.toFinset, (p a).toReal * (g a b).toReal) * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        rw [PMF.bind_apply]
        have hts : (∑' a, p a * g a b) = ∑ a ∈ hp.toFinset, p a * g a b := by
          refine tsum_eq_sum fun a ha ↦ ?_
          have h0 : p a = 0 := by
            by_contra hne
            exact ha (hp.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne))
          rw [h0, zero_mul]
        rw [hts, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a)
          ((g a).apply_ne_top b))]
        refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    _ = ∑ b ∈ hpb.toFinset, ∑ a ∈ hp.toFinset, (p a).toReal * (g a b).toReal * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _
    _ = ∑ a ∈ hp.toFinset, ∑ b ∈ hpb.toFinset, (p a).toReal * (g a b).toReal * f b :=
        Finset.sum_comm
    _ = ∑ a ∈ hp.toFinset, (p a).toReal * expVal (g a) f :=
        Finset.sum_congr rfl fun a ha ↦ (hsup a ha).symm

lemma expVal_map {α β : Type*} {p : PMF α} (hp : p.support.Finite) (m : α → β) (f : β → ℝ) :
    expVal (p.map m) f = expVal p (fun a ↦ f (m a)) := by
  change expVal (p.bind (fun a ↦ PMF.pure (m a))) f = _
  rw [expVal_bind hp (fun a _ ↦ finite_support_pure (m a))]
  simp only [expVal_pure]

/-- Uniform probability mass function on a nonempty finite type. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

lemma expVal_uniformPMF {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expVal (uniformPMF α) f = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x := by
  rw [expVal_eq_fintype_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [uniformPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end PMFExpectation

/-! ### 2. Online Markov Rollouts (`expectedRollout`, `approxRollout`) -/

section MarkovRollouts

variable {S A : Type*}

/-- Online off-policy rollout of length $B$ under behavior policy $\pi_b$ starting from $s_0$,
returning the trajectory $\{(s_t, a_t, s_{t+1})\}_{t=0}^{B-1}$ and terminal state $s_B$. -/
noncomputable def expectedRollout (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) :
    (B : ℕ) → PMF ((Fin B → S × A × S) × S)
  | 0 => PMF.pure (Fin.elim0, s₀)
  | B + 1 =>
    (πb s₀).bind fun a ↦
      (M.P s₀ a).bind fun s' ↦
        (expectedRollout M πb s' B).bind fun r ↦
          PMF.pure (Fin.cons (s₀, a, s') r.1, r.2)

lemma expectedRollout_zero (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) :
    expectedRollout M πb s₀ 0 = PMF.pure (Fin.elim0, s₀) := rfl

lemma expectedRollout_succ (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) (B : ℕ) :
    expectedRollout M πb s₀ (B + 1) =
      (πb s₀).bind fun a ↦
        (M.P s₀ a).bind fun s' ↦
          (expectedRollout M πb s' B).bind fun r ↦
            PMF.pure (Fin.cons (s₀, a, s') r.1, r.2) := rfl

/-- Online mixed-policy rollout of length $B$ under behavior policy $\pi_b$ and target policy $\pi$
starting from $s_0$, returning $\{(s_t, a_t, s'_t, a'_t, s_{t+1})\}_{t=0}^{B-1}$ and $s_B$. -/
noncomputable def approxRollout (M : FiniteMDP S A) (πb π : S → PMF A) (s₀ : S) :
    (B : ℕ) → PMF ((Fin B → S × A × S × A × S) × S)
  | 0 => PMF.pure (Fin.elim0, s₀)
  | B + 1 =>
    (πb s₀).bind fun a ↦
      (M.P s₀ a).bind fun s' ↦
        (π s').bind fun a' ↦
          (M.P s' a').bind fun s_next ↦
            (approxRollout M πb π s_next B).bind fun r ↦
              PMF.pure (Fin.cons (s₀, a, s', a', s_next) r.1, r.2)

lemma approxRollout_succ (M : FiniteMDP S A) (πb π : S → PMF A) (s₀ : S) (B : ℕ) :
    approxRollout M πb π s₀ (B + 1) =
      (πb s₀).bind fun a ↦
        (M.P s₀ a).bind fun s' ↦
          (π s').bind fun a' ↦
            (M.P s' a').bind fun s_next ↦
              (approxRollout M πb π s_next B).bind fun r ↦
                PMF.pure (Fin.cons (s₀, a, s', a', s_next) r.1, r.2) := rfl

lemma expVal_expectedRollout_succ [Finite S] [Finite A] (M : FiniteMDP S A) (πb : S → PMF A)
    (s₀ : S) (B : ℕ) (f : (Fin (B + 1) → S × A × S) × S → ℝ) :
    expVal (expectedRollout M πb s₀ (B + 1)) f =
      expVal (πb s₀) fun a ↦
        expVal (M.P s₀ a) fun s' ↦
          expVal (expectedRollout M πb s' B) fun r ↦
            f (Fin.cons (s₀, a, s') r.1, r.2) := by
  rw [expectedRollout_succ]
  rw [expVal_bind (finite_support_of_finite _) (fun a _ ↦
    finite_support_bind (finite_support_of_finite _) (fun s' _ ↦
      finite_support_bind (finite_support_of_finite _) (fun r _ ↦ finite_support_pure _)))]
  refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun s' _ ↦
    finite_support_bind (finite_support_of_finite _) (fun r _ ↦ finite_support_pure _))]
  refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun r _ ↦ finite_support_pure _)]
  simp only [expVal_pure]

/-- State marginal identity for `expectedRollout`:
$\mathbb{P}(s_t = s \mid s_0) = ((P^{\pi_b}_{\mathcal{S}})^t)_{s_0, s}$. -/
lemma expVal_expectedRollout_state_ind [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (πb : S → PMF A) (s₀ s : S) : ∀ (B : ℕ) (t : Fin B),
    expVal (expectedRollout M πb s₀ B) (fun r ↦ if (r.1 t).1 = s then 1 else 0) =
      ((stateTransitionMatrix M πb) ^ t.1) s₀ s := by
  intro B t
  induction B generalizing s₀ with
  | zero => exact Fin.elim0 t
  | succ B ih =>
    cases t using Fin.cases with
    | zero =>
      rw [expVal_expectedRollout_succ]
      simp only [Fin.val_zero, pow_zero, Matrix.one_apply, Fin.cons_zero]
      simp only [expVal_const (finite_support_of_finite _)]
    | succ t' =>
      rw [expVal_expectedRollout_succ]
      simp only [Fin.val_succ, Fin.cons_succ]
      have hinner : ∀ (s' : S),
          expVal (expectedRollout M πb s' B) (fun r ↦ if (r.1 t').1 = s then 1 else 0) =
            ((stateTransitionMatrix M πb) ^ t'.1) s' s :=
        fun s' ↦ ih s' t'
      simp_rw [hinner]
      rw [pow_succ', Matrix.mul_apply]
      simp only [expVal_eq_fintype_sum, stateTransitionMatrix_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Conditional expectation of the step-$t$ expected TD error:
$\mathbb{E}[\delta_t(s, a) \mid s_0] = ((P^{\pi_b}_{\mathcal{S}})^t)_{s_0, s} \pi_b(a \mid s)
[\mathcal{F}^\pi Q - Q](s, a)$. -/
lemma expVal_expectedRollout_tdError [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (πb π : S → PMF A) (Q : S × A → ℝ) (s₀ : S) (sa : S × A) :
    ∀ (B : ℕ) (t : Fin B),
    expVal (expectedRollout M πb s₀ B) (fun r ↦
      if (r.1 t).1 = sa.1 ∧ (r.1 t).2.1 = sa.2 then
        M.r (r.1 t).1 (r.1 t).2.1 +
          M.γ * (∑ a' : A, (π (r.1 t).2.2 a').toReal * Q ((r.1 t).2.2, a')) -
          Q ((r.1 t).1, (r.1 t).2.1)
      else 0) =
      ((stateTransitionMatrix M πb) ^ t.1) s₀ sa.1 * (πb sa.1 sa.2).toReal *
        (bellmanQOp M π Q sa - Q sa) := by
  intro B t
  induction B generalizing s₀ with
  | zero => exact Fin.elim0 t
  | succ B ih =>
    cases t using Fin.cases with
    | zero =>
      rw [expVal_expectedRollout_succ]
      simp only [Fin.val_zero, pow_zero, Matrix.one_apply, Fin.cons_zero]
      simp only [expVal_const (finite_support_of_finite _)]
      by_cases hs : s₀ = sa.1
      · simp only [hs, true_and, ↓reduceIte, one_mul]
        rw [expVal_eq_fintype_sum, Finset.sum_eq_single sa.2]
        · simp only [↓reduceIte]
          rw [expVal_eq_fintype_sum, bellmanQOp_apply]
          have hsum : ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
              (M.r sa.1 sa.2 + M.γ * ∑ a' : A, (π s' a').toReal * Q (s', a') -
                Q (sa.1, sa.2)) =
              M.r sa.1 sa.2 +
                M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
                  ∑ a' : A, (π s' a').toReal * Q (s', a') - Q (sa.1, sa.2) := by
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, mul_left_comm _ M.γ,
              ← Finset.mul_sum]
          rw [hsum]
        · intro a _ ha
          simp only [ha, ↓reduceIte, expVal_const (finite_support_of_finite _), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ sa.2) hmem
      · simp only [hs, false_and, ↓reduceIte, expVal_const (finite_support_of_finite _),
          zero_mul]
    | succ t' =>
      rw [expVal_expectedRollout_succ]
      simp only [Fin.val_succ, Fin.cons_succ]
      have hinner : ∀ (s' : S),
          expVal (expectedRollout M πb s' B) (fun r ↦
            if (r.1 t').1 = sa.1 ∧ (r.1 t').2.1 = sa.2 then
              M.r (r.1 t').1 (r.1 t').2.1 +
                M.γ * (∑ a' : A, (π (r.1 t').2.2 a').toReal * Q ((r.1 t').2.2, a')) -
                Q ((r.1 t').1, (r.1 t').2.1)
            else 0) =
            ((stateTransitionMatrix M πb) ^ t'.1) s' sa.1 * (πb sa.1 sa.2).toReal *
              (bellmanQOp M π Q sa - Q sa) :=
        fun s' ↦ ih s' t'
      simp_rw [hinner]
      rw [pow_succ', Matrix.mul_apply]
      simp only [expVal_eq_fintype_sum, stateTransitionMatrix_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma expVal_expectedRollout_split_aux [Finite S] [Finite A]
    (M : FiniteMDP S A) (πb : S → PMF A) :
    ∀ (i d : ℕ) (s₀ : S)
      (g : (Fin (i + 1) → S × A × S) → ℝ)
      (h : (Fin d → S × A × S) × S → ℝ),
      expVal (expectedRollout M πb s₀ (d + (i + 1))) (fun r ↦
        g (fun p ↦ r.1 ⟨p.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i + 1 + q.1, by omega⟩, r.2)) =
      expVal (expectedRollout M πb s₀ (i + 1)) (fun pref ↦
        g pref.1 * expVal (expectedRollout M πb pref.2 d) h) := by
  intro i
  induction i with
  | zero =>
    intro d s₀ g h
    change expVal (expectedRollout M πb s₀ (d + 1)) _ = _
    rw [expVal_expectedRollout_succ, expectedRollout_succ]
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)))]
    refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _))]
    refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
    simp only [expVal_pure, expectedRollout_zero]
    have hconst : ∀ r : (Fin d → S × A × S) × S,
        g (fun p ↦ (Fin.cons (s₀, a, s') r.1 : Fin (d + 1) → S × A × S) ⟨p.1, by omega⟩) =
          g (Fin.cons (s₀, a, s') Fin.elim0) := by
      intro r
      congr 1
      funext p
      have hpz : p = 0 := Fin.ext (by omega)
      subst hpz
      rfl
    have htail : ∀ r : (Fin d → S × A × S) × S,
        h (fun q ↦ (Fin.cons (s₀, a, s') r.1 : Fin (d + 1) → S × A × S)
          ⟨0 + 1 + q.1, by omega⟩, r.2) = h r := by
      intro r
      have hfst : (fun q : Fin d ↦
          (Fin.cons (s₀, a, s') r.1 : Fin (d + 1) → S × A × S) ⟨0 + 1 + q.1, by omega⟩) =
          r.1 := by
        funext q
        have hid : (⟨0 + 1 + q.1, by omega⟩ : Fin (d + 1)) = q.succ := by
          ext; dsimp; omega
        rw [hid, Fin.cons_succ]
      rw [hfst]
    simp_rw [hconst, htail, expVal_mul_left (finite_support_of_finite _)]
  | succ i' ih =>
    intro d s₀ g h
    change expVal (expectedRollout M πb s₀ (d + (i' + 1) + 1)) _ = _
    rw [expVal_expectedRollout_succ]
    conv_rhs => rw [expVal_expectedRollout_succ]
    refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
    refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
    have ihs := ih d s' (fun u ↦ g (Fin.cons (s₀, a, s') u)) h
    have hlhs : expVal (expectedRollout M πb s' (d + (i' + 1))) (fun r ↦
        g (fun p ↦ (Fin.cons (s₀, a, s') r.1 : Fin (d + (i' + 1) + 1) → S × A × S)
          ⟨p.1, by omega⟩) *
        h (fun q ↦ (Fin.cons (s₀, a, s') r.1 : Fin (d + (i' + 1) + 1) → S × A × S)
          ⟨i' + 1 + 1 + q.1, by omega⟩, r.2)) =
        expVal (expectedRollout M πb s' (d + (i' + 1))) (fun r ↦
          g (Fin.cons (s₀, a, s') (fun p ↦ r.1 ⟨p.1, by omega⟩)) *
          h (fun q ↦ r.1 ⟨i' + 1 + q.1, by omega⟩, r.2)) := by
      refine expVal_congr (finite_support_of_finite _) fun r _ ↦ ?_
      have hg : (fun p : Fin (i' + 1 + 1) ↦
          (Fin.cons (s₀, a, s') r.1 : Fin (d + (i' + 1) + 1) → S × A × S) ⟨p.1, by omega⟩) =
          Fin.cons (s₀, a, s') (fun p ↦ r.1 ⟨p.1, by omega⟩) := by
        funext p
        cases p using Fin.cases with
        | zero => rfl
        | succ p' =>
          have hid : (⟨(p'.succ : Fin (i' + 1 + 1)).1, by omega⟩ : Fin (d + (i' + 1) + 1)) =
              Fin.succ ⟨p'.1, by omega⟩ := rfl
          rw [hid, Fin.cons_succ, Fin.cons_succ]
      have hh : (fun q : Fin d ↦
          (Fin.cons (s₀, a, s') r.1 : Fin (d + (i' + 1) + 1) → S × A × S)
            ⟨i' + 1 + 1 + q.1, by omega⟩) =
          (fun q : Fin d ↦ r.1 ⟨i' + 1 + q.1, by omega⟩) := by
        funext q
        have hid : (⟨i' + 1 + 1 + q.1, by omega⟩ : Fin (d + (i' + 1) + 1)) =
            Fin.succ ⟨i' + 1 + q.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hid, Fin.cons_succ]
      rw [hg, hh]
    rw [hlhs, ihs]

private lemma expVal_expectedRollout_cast
    (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) {B₁ B₂ : ℕ} (hB : B₁ = B₂)
    (f : (Fin B₁ → S × A × S) × S → ℝ) :
    expVal (expectedRollout M πb s₀ B₁) f =
      expVal (expectedRollout M πb s₀ B₂) (fun r ↦ f (fun q ↦ r.1 (q.cast hB), r.2)) := by
  subst hB
  rfl

/-- Splitting `expectedRollout` at step `i < B`: the suffix starting after step `i` is distributed
as `expectedRollout M πb s_{i+1} (B - (i + 1))`. -/
lemma expVal_expectedRollout_split [Finite S] [Finite A] (M : FiniteMDP S A) (πb : S → PMF A) :
    ∀ (B : ℕ) (s₀ : S) (i : ℕ) (hi : i < B)
      (g : (Fin (i + 1) → S × A × S) → ℝ)
      (h : (Fin (B - (i + 1)) → S × A × S) × S → ℝ),
      expVal (expectedRollout M πb s₀ B) (fun r ↦
        g (fun p ↦ r.1 ⟨p.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i + 1 + q.1, by omega⟩, r.2)) =
      expVal (expectedRollout M πb s₀ (i + 1)) (fun pref ↦
        g pref.1 * expVal (expectedRollout M πb pref.2 (B - (i + 1))) h) := by
  intro B s₀ i hi g h
  have hB : B = (B - (i + 1)) + (i + 1) := by omega
  rw [expVal_expectedRollout_cast M πb s₀ hB]
  exact expVal_expectedRollout_split_aux M πb i (B - (i + 1)) s₀ g h

lemma expVal_approxRollout_succ [Finite S] [Finite A] (M : FiniteMDP S A) (πb π : S → PMF A)
    (s₀ : S) (B : ℕ) (f : (Fin (B + 1) → S × A × S × A × S) × S → ℝ) :
    expVal (approxRollout M πb π s₀ (B + 1)) f =
      expVal (πb s₀) fun a ↦
        expVal (M.P s₀ a) fun s' ↦
          expVal (π s') fun a' ↦
            expVal (M.P s' a') fun s_next ↦
              expVal (approxRollout M πb π s_next B) fun r ↦
                f (Fin.cons (s₀, a, s', a', s_next) r.1, r.2) := by
  rw [approxRollout_succ]
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
    finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
          finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)))))]
  refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
    finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _))))]
  refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
    finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)))]
  refine expVal_congr (finite_support_of_finite _) fun a' _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
    finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _))]
  refine expVal_congr (finite_support_of_finite _) fun s_next _ ↦ ?_
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
  simp only [expVal_pure]

/-- State marginal identity for `approxRollout`:
$\mathbb{P}(s_t = s \mid s_0, \pi) = ((P^{\pi_b \circ \pi}_{\mathcal{S}})^t)_{s_0, s}$. -/
lemma expVal_approxRollout_state_ind [Fintype S] [Fintype A] [DecidableEq S]
    (M : FiniteMDP S A) (πb π : S → PMF A) (s₀ s : S) : ∀ (B : ℕ) (t : Fin B),
    expVal (approxRollout M πb π s₀ B) (fun r ↦ if (r.1 t).1 = s then 1 else 0) =
      ((compStateTransitionMatrix M πb π) ^ t.1) s₀ s := by
  intro B t
  induction B generalizing s₀ with
  | zero => exact Fin.elim0 t
  | succ B ih =>
    cases t using Fin.cases with
    | zero =>
      rw [expVal_approxRollout_succ]
      simp only [Fin.val_zero, pow_zero, Matrix.one_apply, Fin.cons_zero]
      simp only [expVal_const (finite_support_of_finite _)]
    | succ t' =>
      rw [expVal_approxRollout_succ]
      simp only [Fin.val_succ, Fin.cons_succ]
      have hinner : ∀ (s_next : S),
          expVal (approxRollout M πb π s_next B) (fun r ↦ if (r.1 t').1 = s then 1 else 0) =
            ((compStateTransitionMatrix M πb π) ^ t'.1) s_next s :=
        fun s_next ↦ ih s_next t'
      simp_rw [hinner]
      rw [pow_succ', Matrix.mul_apply]
      simp only [expVal_eq_fintype_sum, compStateTransitionMatrix_def, Matrix.mul_apply,
        stateTransitionMatrix_apply]
      calc ∑ a : A, (πb s₀ a).toReal * ∑ s' : S, (M.P s₀ a s').toReal *
            ∑ a' : A, (π s' a').toReal * ∑ s_next : S, (M.P s' a' s_next).toReal *
              ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s
          = ∑ a : A, ∑ s' : S, ∑ a' : A, ∑ s_next : S,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun s' _ ↦
                Finset.sum_congr rfl fun a' _ ↦
                  Finset.sum_congr rfl fun s_next _ ↦ by ring
        _ = ∑ s' : S, ∑ a : A, ∑ s_next : S, ∑ a' : A,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_comm
        _ = ∑ s_next : S, ∑ s' : S, ∑ a : A, ∑ a' : A,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s := by
            have h1 : ∑ s' : S, ∑ a : A, ∑ s_next : S, ∑ a' : A,
                  (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                    ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                    ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s =
                ∑ s' : S, ∑ s_next : S, ∑ a : A, ∑ a' : A,
                  (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                    ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                    ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              exact Finset.sum_comm
            rw [h1]
            exact Finset.sum_comm
        _ = ∑ s_next : S, (∑ s' : S,
              (∑ a : A, (πb s₀ a).toReal * (M.P s₀ a s').toReal) *
                (∑ a' : A, (π s' a').toReal * (M.P s' a' s_next).toReal)) *
              ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next s := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

/-- Conditional expectation of the step-$t$ approximate TD error:
$\mathbb{E}[\delta_t(s, a) \mid s_0, \pi] = ((P^{\pi_b \circ \pi}_{\mathcal{S}})^t)_{s_0, s}
\pi_b(a \mid s) [\mathcal{F}^\pi Q - Q](s, a)$. -/
lemma expVal_approxRollout_tdError [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (πb π : S → PMF A) (Q : S × A → ℝ) (s₀ : S) (sa : S × A) :
    ∀ (B : ℕ) (t : Fin B),
    expVal (approxRollout M πb π s₀ B) (fun r ↦
      if (r.1 t).1 = sa.1 ∧ (r.1 t).2.1 = sa.2 then
        M.r (r.1 t).1 (r.1 t).2.1 +
          M.γ * Q ((r.1 t).2.2.1, (r.1 t).2.2.2.1) - Q ((r.1 t).1, (r.1 t).2.1)
      else 0) =
      ((compStateTransitionMatrix M πb π) ^ t.1) s₀ sa.1 * (πb sa.1 sa.2).toReal *
        (bellmanQOp M π Q sa - Q sa) := by
  intro B t
  induction B generalizing s₀ with
  | zero => exact Fin.elim0 t
  | succ B ih =>
    cases t using Fin.cases with
    | zero =>
      rw [expVal_approxRollout_succ]
      simp only [Fin.val_zero, pow_zero, Matrix.one_apply, Fin.cons_zero]
      by_cases hs : s₀ = sa.1
      · simp only [hs, true_and, ↓reduceIte, one_mul]
        rw [expVal_eq_fintype_sum, Finset.sum_eq_single sa.2]
        · simp only [↓reduceIte]
          simp_rw [expVal_const (finite_support_of_finite _)]
          rw [bellmanQOp_apply, expVal_eq_fintype_sum]
          have hinner : ∀ s' : S,
              expVal (π s') (fun a' ↦
                M.r sa.1 sa.2 + M.γ * Q (s', a') - Q (sa.1, sa.2)) =
                M.r sa.1 sa.2 + M.γ * (∑ a' : A, (π s' a').toReal * Q (s', a')) -
                  Q (sa.1, sa.2) := by
            intro s'
            rw [expVal_eq_fintype_sum]
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, mul_left_comm _ M.γ,
              ← Finset.mul_sum]
          simp_rw [hinner]
          have houter : ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
              (M.r sa.1 sa.2 + M.γ * (∑ a' : A, (π s' a').toReal * Q (s', a')) -
                Q (sa.1, sa.2)) =
              M.r sa.1 sa.2 + M.γ * ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
                ∑ a' : A, (π s' a').toReal * Q (s', a') - Q (sa.1, sa.2) := by
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, mul_left_comm _ M.γ,
              ← Finset.mul_sum]
          rw [houter]
        · intro a _ ha
          simp only [ha, ↓reduceIte, expVal_const (finite_support_of_finite _), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ sa.2) hmem
      · simp only [hs, false_and, ↓reduceIte, expVal_const (finite_support_of_finite _),
          zero_mul]
    | succ t' =>
      rw [expVal_approxRollout_succ]
      simp only [Fin.val_succ, Fin.cons_succ]
      have hinner : ∀ (s_next : S),
          expVal (approxRollout M πb π s_next B) (fun r ↦
            if (r.1 t').1 = sa.1 ∧ (r.1 t').2.1 = sa.2 then
              M.r (r.1 t').1 (r.1 t').2.1 +
                M.γ * Q ((r.1 t').2.2.1, (r.1 t').2.2.2.1) - Q ((r.1 t').1, (r.1 t').2.1)
            else 0) =
            ((compStateTransitionMatrix M πb π) ^ t'.1) s_next sa.1 * (πb sa.1 sa.2).toReal *
              (bellmanQOp M π Q sa - Q sa) :=
        fun s_next ↦ ih s_next t'
      simp_rw [hinner]
      rw [pow_succ', Matrix.mul_apply]
      simp only [expVal_eq_fintype_sum, compStateTransitionMatrix_def, Matrix.mul_apply,
        stateTransitionMatrix_apply]
      calc ∑ a : A, (πb s₀ a).toReal * ∑ s' : S, (M.P s₀ a s').toReal *
            ∑ a' : A, (π s' a').toReal * ∑ s_next : S, (M.P s' a' s_next).toReal *
              (((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next sa.1 *
                (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa))
          = ∑ a : A, ∑ s' : S, ∑ a' : A, ∑ s_next : S,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next sa.1 *
                (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun s' _ ↦
                Finset.sum_congr rfl fun a' _ ↦
                  Finset.sum_congr rfl fun s_next _ ↦ by ring
        _ = ∑ s' : S, ∑ a : A, ∑ s_next : S, ∑ a' : A,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next sa.1 *
                (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_comm
        _ = ∑ s_next : S, ∑ s' : S, ∑ a : A, ∑ a' : A,
              (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next sa.1 *
                (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) := by
            have h1 : ∑ s' : S, ∑ a : A, ∑ s_next : S, ∑ a' : A,
                  (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                    ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                    ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1)
                      s_next sa.1 *
                    (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) =
                ∑ s' : S, ∑ s_next : S, ∑ a : A, ∑ a' : A,
                  (πb s₀ a).toReal * (M.P s₀ a s').toReal *
                    ((π s' a').toReal * (M.P s' a' s_next).toReal) *
                    ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1)
                      s_next sa.1 *
                    (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              exact Finset.sum_comm
            rw [h1]
            exact Finset.sum_comm
        _ = (∑ s_next : S, (∑ s' : S,
              (∑ a : A, (πb s₀ a).toReal * (M.P s₀ a s').toReal) *
                (∑ a' : A, (π s' a').toReal * (M.P s' a' s_next).toReal)) *
              ((stateTransitionMatrix M πb * stateTransitionMatrix M π) ^ t'.1) s_next sa.1) *
              (πb sa.1 sa.2).toReal * (bellmanQOp M π Q sa - Q sa) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

private lemma expVal_approxRollout_split_aux [Finite S] [Finite A]
    (M : FiniteMDP S A) (πb π : S → PMF A) :
    ∀ (i d : ℕ) (s₀ : S)
      (g : (Fin (i + 1) → S × A × S × A × S) → ℝ)
      (h : (Fin d → S × A × S × A × S) × S → ℝ),
      expVal (approxRollout M πb π s₀ (d + (i + 1))) (fun r ↦
        g (fun p ↦ r.1 ⟨p.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i + 1 + q.1, by omega⟩, r.2)) =
      expVal (approxRollout M πb π s₀ (i + 1)) (fun pref ↦
        g pref.1 * expVal (approxRollout M πb π pref.2 d) h) := by
  intro i
  induction i with
  | zero =>
    intro d s₀ g h
    change expVal (approxRollout M πb π s₀ (d + 1)) _ = _
    rw [expVal_approxRollout_succ, approxRollout_succ]
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
          finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
            finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)))))]
    refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
          finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _))))]
    refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦
        finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)))]
    refine expVal_congr (finite_support_of_finite _) fun a' _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _))]
    refine expVal_congr (finite_support_of_finite _) fun s_next _ ↦ ?_
    rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
    have hzero : approxRollout M πb π s_next 0 = PMF.pure (Fin.elim0, s_next) := rfl
    simp only [expVal_pure, hzero]
    have hconst : ∀ r : (Fin d → S × A × S × A × S) × S,
        g (fun p ↦ (Fin.cons (s₀, a, s', a', s_next) r.1 :
          Fin (d + 1) → S × A × S × A × S) ⟨p.1, by omega⟩) =
          g (Fin.cons (s₀, a, s', a', s_next) Fin.elim0) := by
      intro r
      congr 1
      funext p
      have hpz : p = 0 := Fin.ext (by omega)
      subst hpz
      rfl
    have htail : ∀ r : (Fin d → S × A × S × A × S) × S,
        h (fun q ↦ (Fin.cons (s₀, a, s', a', s_next) r.1 :
          Fin (d + 1) → S × A × S × A × S) ⟨0 + 1 + q.1, by omega⟩, r.2) = h r := by
      intro r
      have hfst : (fun q : Fin d ↦
          (Fin.cons (s₀, a, s', a', s_next) r.1 :
            Fin (d + 1) → S × A × S × A × S) ⟨0 + 1 + q.1, by omega⟩) = r.1 := by
        funext q
        have hid : (⟨0 + 1 + q.1, by omega⟩ : Fin (d + 1)) = q.succ := by
          ext; dsimp; omega
        rw [hid, Fin.cons_succ]
      rw [hfst]
    simp_rw [hconst, htail, expVal_mul_left (finite_support_of_finite _)]
  | succ i' ih =>
    intro d s₀ g h
    change expVal (approxRollout M πb π s₀ (d + (i' + 1) + 1)) _ = _
    rw [expVal_approxRollout_succ]
    conv_rhs => rw [expVal_approxRollout_succ]
    refine expVal_congr (finite_support_of_finite _) fun a _ ↦ ?_
    refine expVal_congr (finite_support_of_finite _) fun s' _ ↦ ?_
    refine expVal_congr (finite_support_of_finite _) fun a' _ ↦ ?_
    refine expVal_congr (finite_support_of_finite _) fun s_next _ ↦ ?_
    have ihs := ih d s_next (fun u ↦ g (Fin.cons (s₀, a, s', a', s_next) u)) h
    have hlhs : expVal (approxRollout M πb π s_next (d + (i' + 1))) (fun r ↦
        g (fun p ↦ (Fin.cons (s₀, a, s', a', s_next) r.1 :
          Fin (d + (i' + 1) + 1) → S × A × S × A × S) ⟨p.1, by omega⟩) *
        h (fun q ↦ (Fin.cons (s₀, a, s', a', s_next) r.1 :
          Fin (d + (i' + 1) + 1) → S × A × S × A × S) ⟨i' + 1 + 1 + q.1, by omega⟩, r.2)) =
        expVal (approxRollout M πb π s_next (d + (i' + 1))) (fun r ↦
          g (Fin.cons (s₀, a, s', a', s_next) (fun p ↦ r.1 ⟨p.1, by omega⟩)) *
          h (fun q ↦ r.1 ⟨i' + 1 + q.1, by omega⟩, r.2)) := by
      refine expVal_congr (finite_support_of_finite _) fun r _ ↦ ?_
      have hg : (fun p : Fin (i' + 1 + 1) ↦
          (Fin.cons (s₀, a, s', a', s_next) r.1 :
            Fin (d + (i' + 1) + 1) → S × A × S × A × S) ⟨p.1, by omega⟩) =
          Fin.cons (s₀, a, s', a', s_next) (fun p ↦ r.1 ⟨p.1, by omega⟩) := by
        funext p
        cases p using Fin.cases with
        | zero => rfl
        | succ p' =>
          have hid : (⟨(p'.succ : Fin (i' + 1 + 1)).1, by omega⟩ : Fin (d + (i' + 1) + 1)) =
              Fin.succ ⟨p'.1, by omega⟩ := rfl
          rw [hid, Fin.cons_succ, Fin.cons_succ]
      have hh : (fun q : Fin d ↦
          (Fin.cons (s₀, a, s', a', s_next) r.1 :
            Fin (d + (i' + 1) + 1) → S × A × S × A × S) ⟨i' + 1 + 1 + q.1, by omega⟩) =
          (fun q : Fin d ↦ r.1 ⟨i' + 1 + q.1, by omega⟩) := by
        funext q
        have hid : (⟨i' + 1 + 1 + q.1, by omega⟩ : Fin (d + (i' + 1) + 1)) =
            Fin.succ ⟨i' + 1 + q.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hid, Fin.cons_succ]
      rw [hg, hh]
    rw [hlhs, ihs]

private lemma expVal_approxRollout_cast
    (M : FiniteMDP S A) (πb π : S → PMF A) (s₀ : S) {B₁ B₂ : ℕ} (hB : B₁ = B₂)
    (f : (Fin B₁ → S × A × S × A × S) × S → ℝ) :
    expVal (approxRollout M πb π s₀ B₁) f =
      expVal (approxRollout M πb π s₀ B₂) (fun r ↦ f (fun q ↦ r.1 (q.cast hB), r.2)) := by
  subst hB
  rfl

/-- Splitting `approxRollout` at step `i < B`: the suffix starting after step `i` is distributed
as `approxRollout M πb π s_{i+1} (B - (i + 1))`. -/
lemma expVal_approxRollout_split [Finite S] [Finite A] (M : FiniteMDP S A) (πb π : S → PMF A) :
    ∀ (B : ℕ) (s₀ : S) (i : ℕ) (hi : i < B)
      (g : (Fin (i + 1) → S × A × S × A × S) → ℝ)
      (h : (Fin (B - (i + 1)) → S × A × S × A × S) × S → ℝ),
      expVal (approxRollout M πb π s₀ B) (fun r ↦
        g (fun p ↦ r.1 ⟨p.1, by omega⟩) *
        h (fun q ↦ r.1 ⟨i + 1 + q.1, by omega⟩, r.2)) =
      expVal (approxRollout M πb π s₀ (i + 1)) (fun pref ↦
        g pref.1 * expVal (approxRollout M πb π pref.2 (B - (i + 1))) h) := by
  intro B s₀ i hi g h
  have hB : B = (B - (i + 1)) + (i + 1) := by omega
  rw [expVal_approxRollout_cast M πb π s₀ hB]
  exact expVal_approxRollout_split_aux M πb π i (B - (i + 1)) s₀ g h

end MarkovRollouts

end Papers.arxiv_2512_24056
