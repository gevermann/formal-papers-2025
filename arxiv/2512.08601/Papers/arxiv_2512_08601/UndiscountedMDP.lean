module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Control.WeightedSupSpace
public import PaperLib.Probability.Control.BellmanDuality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Undiscounted MDPs, Weighted Supremum Norms, and Bellman Contraction

Formalization of Sections 3.1.3 and 3.1.4 (and Proposition `prop:contraction` in Appendix A.1)
of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), built directly on
`ProbabilityTheory.bellmanActionVal`, `ProbabilityTheory.optBellmanOp`, and
`ProbabilityTheory.WeightedSupFun`:

- Finite MDP Bellman operators `B` (`undiscountedBellman`) and `BQ` (`qBellmanOp`).
- Assumption 1 (`IsAbsorbingState`, `assum:absorbing`) and Assumption 2 (`IsProperPolicy`,
  `AllPoliciesProper`, `assum:proper`), with policy transition matrices `policyTransMatrix`.
- Layered transient-absorbing state partitions `LayeredStructure`, positive nonincreasing weights
  `IsValidWeightSeq`, contraction modulus `modulusTau` (`γ^τ`), weighted norm `τNorm` bridged to
  `ProbabilityTheory.WeightedSupFun`, and restricted zero-at-`s_∞` space `V0Space`.
- Proof that `LayeredStructure` + `IsAbsorbingState` yields `d + 1`-step absorption
  (`AllPoliciesProper`), and proof of Proposition `prop:contraction`: `B : V_S^0 → V_S^0` is a
  contraction of modulus `γ^τ < 1` w.r.t. `‖·‖_{τ,∞}`, yielding a unique fixed point `V* ∈ V_S^0`
  via `ProbabilityTheory.closedContractingFixedPoint` and convergent value iteration.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. Finite MDPs and Bellman Operators (§3.1.3) -/

section MDPDefs

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Finite-MDP Q-function Bellman operator `BQ(s, a)` with discount `δ ∈ (0, 1]` (`eq:BQ`, L355). -/
@[expose] noncomputable def qBellmanOp (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + δ * ∑ s' : S, (P s a s').toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')

@[simp, grind =]
theorem qBellmanOp_apply (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (Q : S → A → ℝ) (s : S) (a : A) :
    qBellmanOp P r δ Q s a = r s a + δ * ∑ s' : S, (P s a s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') := rfl

/-- Undiscounted (`δ = 1`) state-value Bellman operator `B` (`eq:B`, L350), reusing
`ProbabilityTheory.optBellmanOp`. -/
@[expose] noncomputable def undiscBellman (P : S → A → PMF S) (r : S → A → ℝ) :
    (S → ℝ) → (S → ℝ) :=
  ProbabilityTheory.optBellmanOp P r 1

theorem undiscBellman_apply (P : S → A → PMF S) (r : S → A → ℝ) (V : S → ℝ) (s : S) :
    undiscBellman P r V s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ r s a + ∑ s' : S, (P s a s').toReal * V s') := by
  simp [undiscBellman, ProbabilityTheory.optBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def]

/-- Monotonicity of `undiscBellman P r`. -/
theorem undiscBellman_mono (P : S → A → PMF S) (r : S → A → ℝ) :
    Monotone (undiscBellman P r) :=
  ProbabilityTheory.optBellmanOp_mono P r zero_le_one

/-- `Q`-Bellman operator `BQ` is a `δ`-contraction in sup-norm when `0 ≤ δ < 1`
(`eq:contraction`). -/
theorem norm_qBellmanOp_sub_le (P : S → A → PMF S) (r : S → A → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (Q₁ Q₂ : S → A → ℝ) :
    ‖qBellmanOp P r δ Q₁ - qBellmanOp P r δ Q₂‖ ≤ δ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (norm_nonneg (Q₁ - Q₂)))).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (norm_nonneg (Q₁ - Q₂)))).mpr fun a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, qBellmanOp_apply, qBellmanOp_apply, Real.norm_eq_abs]
  have hmax : ∀ s' : S,
      |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') -
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a')| ≤ ‖Q₁ - Q₂‖ := fun s' ↦ by
    have hbnd : ∀ a' : A, |Q₁ s' a' - Q₂ s' a'| ≤ ‖Q₁ - Q₂‖ := fun a' ↦ by
      have h1 := norm_le_pi_norm (Q₁ - Q₂) s'
      have h2 := norm_le_pi_norm ((Q₁ - Q₂) s') a'
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at h2
      exact h2.trans h1
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_)
      have hle := Finset.le_sup' (fun b ↦ Q₂ s' b) (Finset.mem_univ a')
      linarith [(abs_le.mp (hbnd a')).2]
    · refine sub_le_iff_le_add.mpr (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_)
      have hle := Finset.le_sup' (fun b ↦ Q₁ s' b) (Finset.mem_univ a')
      linarith [(abs_le.mp (hbnd a')).1]
  have hsum : |∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') -
         Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))| ≤ ‖Q₁ - Q₂‖ := by
    calc
      |∑ s' : S, (P s a s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') -
           Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))|
        ≤ ∑ s' : S, |(P s a s').toReal *
            (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') -
             Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (P s a s').toReal * ‖Q₁ - Q₂‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hmax s') ENNReal.toReal_nonneg
      _ = ‖Q₁ - Q₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have heq : (r s a + δ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a')) -
      (r s a + δ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a')) =
      δ * ∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ s' a') -
         Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ s' a')) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [heq, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left hsum hδ

end MDPDefs

/-! ### 2. Absorbing States, Proper Policies, and Layered Partitions (§3.1.4) -/

section AssumptionsAndLayers

variable {S A : Type*}

/-- **Assumption 1 (`assum:absorbing`, L385–388)**: `s_∞` is an absorbing zero-reward state:
`p(s_∞ | s_∞, a) = 1` and `r(s_∞, a) = 0` for all `a ∈ A`. -/
@[expose] def IsAbsorbingState (P : S → A → PMF S) (r : S → A → ℝ) (s_infty : S) : Prop :=
  ∀ a : A, P s_infty a = PMF.pure s_infty ∧ r s_infty a = 0

/-- One-step Markov transition matrix `(p^π)_{s, s'} = p(s' | s, π(s))` induced by policy `π`. -/
@[expose] noncomputable def policyTransMatrix (P : S → A → PMF S) (π : S → A) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (P s (π s) s').toReal

theorem policyTransMatrix_apply (P : S → A → PMF S) (π : S → A) (s s' : S) :
    policyTransMatrix P π s s' = (P s (π s) s').toReal :=
  rfl

/-- A deterministic policy `π : S → A` is *proper* if `(p^π)^t(s_∞ | s) → 1` as `t → ∞` for
every state `s ∈ S` (L390). -/
@[expose] def IsProperPolicy [Fintype S] [DecidableEq S] (P : S → A → PMF S) (s_infty : S)
    (π : S → A) : Prop :=
  ∀ s : S, Tendsto (fun t : ℕ ↦ (policyTransMatrix P π ^ t) s s_infty) atTop (𝓝 1)

/-- **Assumption 2 (`assum:proper`, L392–395)**: every deterministic policy `π : S → A` is
proper. -/
@[expose] def AllPoliciesProper [Fintype S] [DecidableEq S] (P : S → A → PMF S)
    (s_infty : S) : Prop :=
  ∀ π : S → A, IsProperPolicy P s_infty π

/-- Acyclic layered state-space partition `S = S_0 ⊔ ... ⊔ S_d ⊔ {s_∞}` (`eq:partition`,
L398–403), encoded via a layer index `layer : S → Fin (d + 2)` sending `s_∞` to `Fin.last (d + 1)`
and strictly advancing along every positive-probability transition from `s ≠ s_∞`. -/
structure LayeredStructure (P : S → A → PMF S) (s_infty : S) (d : ℕ) where
  /-- Layer index of each state: `0, ..., d` for transient layers `S_l`, `d + 1` for `s_∞`. -/
  layer : S → Fin (d + 2)
  /-- `layer s = Fin.last (d + 1)` holds iff `s = s_∞`. -/
  layer_eq_last_iff : ∀ s : S, layer s = Fin.last (d + 1) ↔ s = s_infty
  /-- Every positive-probability transition from `s ≠ s_∞` strictly increases the layer index. -/
  step_strict_layer : ∀ s a s', s ≠ s_infty → 0 < (P s a s').toReal → layer s < layer s'

private lemma policyTransMatrix_nonneg (P : S → A → PMF S) (π : S → A)
    (s s' : S) : 0 ≤ policyTransMatrix P π s s' :=
  ENNReal.toReal_nonneg

private lemma policyTransMatrix_row_sum [Fintype S] (P : S → A → PMF S) (π : S → A) (s : S) :
    ∑ s' : S, policyTransMatrix P π s s' = 1 := by
  simp [policyTransMatrix, PMF.sum_toReal_eq_one]

private lemma policyTransMatrix_pow_nonneg [Fintype S] [DecidableEq S] (P : S → A → PMF S)
    (π : S → A) (t : ℕ) (s s' : S) : 0 ≤ (policyTransMatrix P π ^ t) s s' := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (policyTransMatrix_nonneg P π s u) (ih u)

private lemma policyTransMatrix_pow_row_sum [Fintype S] [DecidableEq S] (P : S → A → PMF S)
    (π : S → A) (t : ℕ) (s : S) : ∑ s' : S, (policyTransMatrix P π ^ t) s s' = 1 := by
  induction t generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply]
    calc
      ∑ s' : S, ∑ u : S, policyTransMatrix P π s u * (policyTransMatrix P π ^ t) u s'
        = ∑ u : S, policyTransMatrix P π s u * ∑ s' : S, (policyTransMatrix P π ^ t) u s' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ u : S, policyTransMatrix P π s u := by
          refine Finset.sum_congr rfl fun u _ ↦ by rw [ih u, mul_one]
      _ = 1 := policyTransMatrix_row_sum P π s

private lemma policyTransMatrix_pow_absorbing_self [Fintype S] [DecidableEq S] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} (habs : IsAbsorbingState P r s_infty) (π : S → A) (t : ℕ) :
    (policyTransMatrix P π ^ t) s_infty s_infty = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hrow : ∀ u : S, policyTransMatrix P π s_infty u = if u = s_infty then 1 else 0 := by
      intro u
      rw [policyTransMatrix, Matrix.of_apply, (habs (π s_infty)).1, PMF.pure_apply]
      by_cases hu : u = s_infty <;> simp [hu]
    simp [hrow, ite_mul, ih]

/-- In any layered absorbing MDP, every policy reaches `s_∞` with probability `1` whenever
`d + 1 ≤ layer s + t`, and hence within `t ≥ d + 1` steps from every state. -/
theorem layeredStructure_pow_absorbing [Fintype S] [DecidableEq S] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) (π : S → A) :
    ∀ t s, d + 1 ≤ (L.layer s : ℕ) + t → (policyTransMatrix P π ^ t) s s_infty = 1 := by
  intro t
  induction t with
  | zero =>
    intro s hle
    have hlast : L.layer s = Fin.last (d + 1) := by
      ext; have := (L.layer s).2; simp only [Fin.val_last]; omega
    have hs : s = s_infty := (L.layer_eq_last_iff s).mp hlast
    subst hs
    simp
  | succ t ih =>
    intro s hle
    by_cases hs : s = s_infty
    · subst hs
      exact policyTransMatrix_pow_absorbing_self habs π (t + 1)
    · rw [pow_succ', Matrix.mul_apply]
      have hterm : ∀ u : S, policyTransMatrix P π s u * (policyTransMatrix P π ^ t) u s_infty =
          policyTransMatrix P π s u := by
        intro u
        rcases eq_or_lt_of_le (policyTransMatrix_nonneg P π s u) with h0 | hpos
        · rw [← h0, zero_mul]
        · have hlt := L.step_strict_layer s (π s) u hs hpos
          have hu_le : d + 1 ≤ (L.layer u : ℕ) + t := by
            have : (L.layer s : ℕ) < (L.layer u : ℕ) := hlt
            omega
          rw [ih u hu_le, mul_one]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, policyTransMatrix_row_sum P π s]

/-- Any layered absorbing MDP satisfies Assumption 2 (`AllPoliciesProper`). -/
theorem allPoliciesProper_of_layeredStructure [Fintype S] [DecidableEq S] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) : AllPoliciesProper P s_infty := by
  intro π s
  have hev : ∀ᶠ t : ℕ in atTop, (policyTransMatrix P π ^ t) s s_infty = 1 := by
    refine Filter.eventually_atTop.mpr ⟨d + 1, fun t _ht ↦ ?_⟩
    exact layeredStructure_pow_absorbing habs L π t s (by omega)
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end AssumptionsAndLayers

/-! ### 3. Weighted Sup-Norm Space, `γ^τ`, and Contraction of `B`
(Proposition `prop:contraction`) -/

section WeightedContraction

variable {S A : Type*}

/-- Decreasing positive weight sequence `τ₀ ≥ τ₁ ≥ ... ≥ τ_d ≥ τ_∞ > 0` (`eq:taus`, L407). -/
@[expose] def IsValidWeightSeq {d : ℕ} (τ_seq : Fin (d + 2) → ℝ) : Prop :=
  0 < τ_seq (Fin.last (d + 1)) ∧ Antitone τ_seq

theorem IsValidWeightSeq.pos {d : ℕ} {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) (l : Fin (d + 2)) : 0 < τ_seq l :=
  lt_of_lt_of_le hτ.1 (hτ.2 (Fin.le_last l))

/-- Contraction modulus `γ^τ = max_{l=0,...,d} τ_{l+1} / τ_l` (`eq:delta_tau`, L412). -/
@[expose] noncomputable def modulusTau {d : ℕ} (τ_seq : Fin (d + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun l : Fin (d + 1) ↦ τ_seq l.succ / τ_seq l.castSucc)

theorem modulusTau_def {d : ℕ} (τ_seq : Fin (d + 2) → ℝ) :
    modulusTau τ_seq =
      Finset.univ.sup' Finset.univ_nonempty
        (fun l : Fin (d + 1) ↦ τ_seq l.succ / τ_seq l.castSucc) :=
  rfl

theorem modulusTau_pos {d : ℕ} {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) :
    0 < modulusTau τ_seq := by
  let l0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  have hdiv : 0 < τ_seq l0.succ / τ_seq l0.castSucc :=
    div_pos (hτ.pos _) (hτ.pos _)
  exact hdiv.trans_le
    (Finset.le_sup' (fun l : Fin (d + 1) ↦ τ_seq l.succ / τ_seq l.castSucc) (Finset.mem_univ l0))

theorem modulusTau_le_one {d : ℕ} {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) :
    modulusTau τ_seq ≤ 1 := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
  exact (div_le_one (hτ.pos l.castSucc)).mpr (hτ.2 (Nat.le_succ l.1))

theorem div_le_modulusTau_of_lt {d : ℕ} {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    {l₁ l₂ : Fin (d + 2)} (hlt : l₁ < l₂) :
    τ_seq l₂ / τ_seq l₁ ≤ modulusTau τ_seq := by
  have hl1_lt : (l₁ : ℕ) < d + 1 := lt_of_lt_of_le hlt (Nat.le_of_lt_succ l₂.2)
  let j : Fin (d + 1) := ⟨l₁.1, hl1_lt⟩
  have hj_succ : j.succ ≤ l₂ := by
    change (l₁ : ℕ) + 1 ≤ (l₂ : ℕ); omega
  have hmono : τ_seq l₂ ≤ τ_seq j.succ := hτ.2 hj_succ
  have h1 : τ_seq l₂ / τ_seq l₁ ≤ τ_seq j.succ / τ_seq j.castSucc :=
    div_le_div_of_nonneg_right hmono (hτ.pos l₁).le
  exact h1.trans (Finset.le_sup' (fun m : Fin (d + 1) ↦ τ_seq m.succ / τ_seq m.castSucc)
    (Finset.mem_univ j))

/-- Equivalence `γ^τ < 1 ↔ StrictAnti τ_seq` (L415). -/
theorem modulusTau_lt_one_iff_strictAnti {d : ℕ} {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) :
    modulusTau τ_seq < 1 ↔ StrictAnti τ_seq := by
  constructor
  · intro hlt i j hij
    have hdiv := div_le_modulusTau_of_lt hτ hij
    have hlt_div : τ_seq j / τ_seq i < 1 := hdiv.trans_lt hlt
    exact (div_lt_one (hτ.pos i)).mp hlt_div
  · intro hanti
    rw [modulusTau]
    have hex := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin (d + 1) ↦ τ_seq l.succ / τ_seq l.castSucc)
    obtain ⟨l, -, hl⟩ := hex
    rw [hl]
    exact (div_lt_one (hτ.pos l.castSucc)).mpr (hanti Fin.castSucc_lt_succ)

/-- State-dependent positive weight function `τ : S → (0, ∞)` (`eq:tau_fn`, L419–420). -/
@[expose] def tauFn {d : ℕ} (layer : S → Fin (d + 2)) (τ_seq : Fin (d + 2) → ℝ) (s : S) : ℝ :=
  τ_seq (layer s)

theorem tauFn_apply {d : ℕ} (layer : S → Fin (d + 2)) (τ_seq : Fin (d + 2) → ℝ) (s : S) :
    tauFn layer τ_seq s = τ_seq (layer s) :=
  rfl

theorem tauFn_pos {d : ℕ} (layer : S → Fin (d + 2)) {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) (s : S) : 0 < tauFn layer τ_seq s :=
  hτ.pos (layer s)

theorem tauFn_le_tau0 {d : ℕ} (layer : S → Fin (d + 2)) {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) (s : S) : tauFn layer τ_seq s ≤ τ_seq 0 :=
  hτ.2 (Fin.zero_le (layer s))

theorem tauLast_le_tauFn {d : ℕ} (layer : S → Fin (d + 2)) {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) (s : S) : τ_seq (Fin.last (d + 1)) ≤ tauFn layer τ_seq s :=
  hτ.2 (Fin.le_last (layer s))

/-- Weighted `ℓ_∞` norm `‖V‖_{τ, ∞} = max_{s ∈ S} |V(s)| / τ(s)` (`eq:tau_norm`, L425). -/
@[expose] noncomputable def tauNorm [Fintype S] (τ : S → ℝ) (V : S → ℝ) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then
    Finset.univ.sup' h (fun s ↦ |V s| / τ s)
  else 0

theorem tauNorm_eq_sup' [Fintype S] [Nonempty S] (τ : S → ℝ) (V : S → ℝ) :
    tauNorm τ V = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |V s| / τ s) := by
  simp [tauNorm, Finset.univ_nonempty]

theorem tauNorm_nonneg [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s) (V : S → ℝ) :
    0 ≤ tauNorm τ V := by
  by_cases hne : (Finset.univ : Finset S).Nonempty
  · rcases hne with ⟨s₀, hs₀⟩
    have hne' : (Finset.univ : Finset S).Nonempty := ⟨s₀, hs₀⟩
    simp only [tauNorm, hne', ↓reduceDIte]
    exact (div_nonneg (abs_nonneg _) (hτ s₀).le).trans
      (Finset.le_sup' (fun s ↦ |V s| / τ s) hs₀)
  · simp [tauNorm, hne]

theorem abs_div_tau_le_tauNorm [Fintype S] (τ : S → ℝ) (V : S → ℝ) (s : S) :
    |V s| / τ s ≤ tauNorm τ V := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  simp only [tauNorm, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun s' ↦ |V s'| / τ s') (Finset.mem_univ s)

theorem abs_apply_le_tauNorm_mul [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s)
    (V : S → ℝ) (s : S) : |V s| ≤ tauNorm τ V * τ s :=
  (div_le_iff₀ (hτ s)).mp (abs_div_tau_le_tauNorm τ V s)

theorem tauNorm_le_iff [Fintype S] (τ : S → ℝ) (V : S → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    tauNorm τ V ≤ C ↔ ∀ s, |V s| / τ s ≤ C := by
  refine ⟨fun h s ↦ (abs_div_tau_le_tauNorm τ V s).trans h, fun h ↦ ?_⟩
  by_cases hne : (Finset.univ : Finset S).Nonempty
  · simp only [tauNorm, hne, ↓reduceDIte]
    exact Finset.sup'_le hne _ fun s _ ↦ h s
  · simpa [tauNorm, hne] using hC

theorem tauNorm_sub_comm [Fintype S] (τ : S → ℝ) (V₁ V₂ : S → ℝ) :
    tauNorm τ (V₁ - V₂) = tauNorm τ (V₂ - V₁) := by
  simp only [tauNorm, Pi.sub_apply, abs_sub_comm]

theorem tauNorm_add_le [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s) (V₁ V₂ : S → ℝ) :
    tauNorm τ (V₁ + V₂) ≤ tauNorm τ V₁ + tauNorm τ V₂ := by
  refine (tauNorm_le_iff τ _ (add_nonneg (tauNorm_nonneg hτ V₁) (tauNorm_nonneg hτ V₂))).mpr
    fun s ↦ ?_
  rw [Pi.add_apply, div_le_iff₀ (hτ s), add_mul]
  exact (abs_add_le (V₁ s) (V₂ s)).trans
    (add_le_add (abs_apply_le_tauNorm_mul hτ V₁ s) (abs_apply_le_tauNorm_mul hτ V₂ s))

theorem tauNorm_smul [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s) (a : ℝ) (V : S → ℝ) :
    tauNorm τ (a • V) = |a| * tauNorm τ V := by
  by_cases hne : (Finset.univ : Finset S).Nonempty
  · apply le_antisymm
    · refine (tauNorm_le_iff τ _ (mul_nonneg (abs_nonneg a) (tauNorm_nonneg hτ V))).mpr fun s ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (abs_div_tau_le_tauNorm τ V s) (abs_nonneg a)
    · obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' hne (fun s' ↦ |V s'| / τ s')
      simp only [tauNorm, hne, ↓reduceDIte]
      rw [hs, ← mul_div_assoc, ← abs_mul]
      simpa [tauNorm, hne] using abs_div_tau_le_tauNorm τ (a • V) s
  · simp [tauNorm, hne]

theorem tauNorm_eq_zero_iff [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s) (V : S → ℝ) :
    tauNorm τ V = 0 ↔ V = 0 := by
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ ?_⟩
  · have h1 := abs_apply_le_tauNorm_mul hτ V s
    rw [h, zero_mul, abs_nonpos_iff] at h1
    exact h1
  · subst h
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · simp [tauNorm, hne, Finset.sup'_const]
    · simp [tauNorm, hne]

/-- Bridge to canonical `ProbabilityTheory.WeightedSupFun S τ` on finite `S`: every `V : S → ℝ`
belongs to `WeightedSupFun S τ` with exact norm equality `‖ofFunτ V‖ = tauNorm τ V`. -/
@[expose] noncomputable def toWeightedSupFun [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s)
    (V : S → ℝ) : WeightedSupFun S τ :=
  WeightedSupFun.ofFun V (tauNorm_nonneg hτ V) fun s ↦ abs_apply_le_tauNorm_mul hτ V s

@[simp, grind =]
theorem toWeightedSupFun_apply [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s)
    (V : S → ℝ) (s : S) : toWeightedSupFun hτ V s = V s := rfl

theorem norm_toWeightedSupFun [Fintype S] {τ : S → ℝ} (hτ : ∀ s, 0 < τ s)
    (V : S → ℝ) : ‖toWeightedSupFun hτ V‖ = tauNorm τ V := by
  have instPos : IsPosWeight τ := ⟨hτ⟩
  apply le_antisymm
  · refine (WeightedSupFun.norm_le_iff (tauNorm_nonneg hτ V)).mpr fun s ↦ ?_
    exact abs_apply_le_tauNorm_mul hτ V s
  · refine (tauNorm_le_iff τ V (@WeightedSupFun.norm_nonneg' _ _ instPos _)).mpr fun s ↦ ?_
    exact (div_le_iff₀ (hτ s)).mpr (WeightedSupFun.abs_apply_le_norm_mul (toWeightedSupFun hτ V) s)

/-- Restricted subspace `V_S^0 = {V : S → ℝ | V s_∞ = 0}` (`eq:VS0`, L434). -/
@[expose] def V0Space (S : Type*) (s_infty : S) : Set (S → ℝ) :=
  {V : S → ℝ | V s_infty = 0}

@[simp, grind =]
theorem mem_V0Space_iff (s_infty : S) (V : S → ℝ) : V ∈ V0Space S s_infty ↔ V s_infty = 0 :=
  Iff.rfl

/-- `V_S^0` as a closed subset inside `WeightedSupFun S τ`. -/
@[expose] def V0WeightedSet (S : Type*) (s_infty : S) (τ : S → ℝ) : Set (WeightedSupFun S τ) :=
  {V : WeightedSupFun S τ | V s_infty = 0}

/-- Closedness of `V0WeightedSet S s_infty τ` inside `WeightedSupFun S τ`. -/
theorem isClosed_V0WeightedSet (s_infty : S) (τ : S → ℝ) [IsPosWeight τ] :
    IsClosed (V0WeightedSet S s_infty τ) :=
  isClosed_eq (WeightedSupFun.continuous_apply s_infty) continuous_const

theorem zero_mem_V0WeightedSet (s_infty : S) (τ : S → ℝ) :
    (0 : WeightedSupFun S τ) ∈ V0WeightedSet S s_infty τ := rfl

/-- Under Assumption 1 (`IsAbsorbingState`), `undiscBellman P r` maps `V_S^0` to `V_S^0`
(`BV(s_∞) = V(s_∞)`, L431). -/
theorem undiscBellman_apply_absorbing [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} (habs : IsAbsorbingState P r s_infty) (V : S → ℝ) :
    undiscBellman P r V s_infty = V s_infty := by
  rw [undiscBellman_apply]
  have hconst : ∀ a : A, r s_infty a + ∑ s' : S, (P s_infty a s').toReal * V s' = V s_infty := by
    intro a
    rw [(habs a).2, zero_add, (habs a).1]
    simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single s_infty (fun _ _ hx ↦ by simp [hx])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hconst]
  exact Finset.sup'_const Finset.univ_nonempty (V s_infty)

theorem mapsTo_undiscBellman_V0Space [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} (habs : IsAbsorbingState P r s_infty) :
    MapsTo (undiscBellman P r) (V0Space S s_infty) (V0Space S s_infty) := by
  intro V hV
  rw [mem_V0Space_iff, undiscBellman_apply_absorbing habs, (mem_V0Space_iff s_infty V).mp hV]

/-- **Proposition `prop:contraction` (L438–442, Appendix A.1 L1422–1450)**:
For an undiscounted MDP satisfying Assumption 1 (`IsAbsorbingState`) and layered partition
`L` (`LayeredStructure`) with strictly decreasing weights `τ_seq` (`modulusTau τ_seq < 1`),
`B : V_S^0 → V_S^0` is a contraction of modulus `γ^τ` w.r.t. `‖·‖_{τ,∞}`. -/
theorem prop_contraction [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ}
    {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) {V₁ V₂ : S → ℝ}
    (hV₁ : V₁ ∈ V0Space S s_infty) (hV₂ : V₂ ∈ V0Space S s_infty) :
    tauNorm (tauFn L.layer τ_seq) (undiscBellman P r V₁ - undiscBellman P r V₂) ≤
      modulusTau τ_seq * tauNorm (tauFn L.layer τ_seq) (V₁ - V₂) := by
  let τ := tauFn L.layer τ_seq
  have hτ_pos : ∀ s, 0 < τ s := tauFn_pos L.layer hτ
  have hγ_pos : 0 < modulusTau τ_seq := modulusTau_pos hτ
  refine (tauNorm_le_iff τ _ (mul_nonneg hγ_pos.le (tauNorm_nonneg hτ_pos _))).mpr fun s ↦ ?_
  rw [div_le_iff₀ (hτ_pos s), Pi.sub_apply]
  by_cases hs : s = s_infty
  · rw [hs, undiscBellman_apply_absorbing habs, undiscBellman_apply_absorbing habs,
      (mem_V0Space_iff s_infty V₁).mp hV₁, (mem_V0Space_iff s_infty V₂).mp hV₂, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hγ_pos.le (tauNorm_nonneg hτ_pos _)) (hτ_pos s_infty).le
  · have h_one_side : ∀ U W : S → ℝ,
        undiscBellman P r U s - undiscBellman P r W s ≤
          modulusTau τ_seq * tauNorm τ (U - W) * τ s := by
      intro U W
      rw [undiscBellman_apply]
      obtain ⟨a_star, -, ha_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ r s a + ∑ s' : S, (P s a s').toReal * U s')
      rw [ha_star]
      have hW_le : r s a_star + ∑ s' : S, (P s a_star s').toReal * W s' ≤
          undiscBellman P r W s := by
        rw [undiscBellman_apply]
        exact Finset.le_sup' (fun a ↦ r s a + ∑ s' : S, (P s a s').toReal * W s')
          (Finset.mem_univ a_star)
      have hdiff : (r s a_star + ∑ s' : S, (P s a_star s').toReal * U s') -
            undiscBellman P r W s ≤
          ∑ s' : S, (P s a_star s').toReal * (U s' - W s') := by
        linarith [show ∑ s' : S, (P s a_star s').toReal * (U s' - W s') =
          (∑ s' : S, (P s a_star s').toReal * U s') -
            ∑ s' : S, (P s a_star s').toReal * W s' by
          simp_rw [mul_sub, Finset.sum_sub_distrib]]
      have hsum_le : ∑ s' : S, (P s a_star s').toReal * (U s' - W s') ≤
          ∑ s' : S, (P s a_star s').toReal * (modulusTau τ_seq * τ s * tauNorm τ (U - W)) := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (P s a_star s').toReal) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have hlt : L.layer s < L.layer s' := L.step_strict_layer s a_star s' hs hpos
          have hratio : τ s' / τ s ≤ modulusTau τ_seq := div_le_modulusTau_of_lt hτ hlt
          have hτs' : τ s' ≤ modulusTau τ_seq * τ s := (div_le_iff₀ (hτ_pos s)).mp hratio
          have huw : U s' - W s' ≤ tauNorm τ (U - W) * τ s' :=
            (le_abs_self _).trans (abs_apply_le_tauNorm_mul hτ_pos (U - W) s')
          have hbound : U s' - W s' ≤ modulusTau τ_seq * τ s * tauNorm τ (U - W) :=
            huw.trans (by
              rw [mul_comm (modulusTau τ_seq * τ s)]
              exact mul_le_mul_of_nonneg_left hτs' (tauNorm_nonneg hτ_pos _))
          exact mul_le_mul_of_nonneg_left hbound ENNReal.toReal_nonneg
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum_le
      exact hdiff.trans (hsum_le.trans_eq (by ring))
    rw [abs_le]
    refine ⟨?_, h_one_side V₁ V₂⟩
    have h2 := h_one_side V₂ V₁
    rw [tauNorm_sub_comm] at h2
    linarith

/-- Lifted Bellman operator on `WeightedSupFun S τ`, enabling Banach fixed-point theorems from
`PaperLib.Probability.Control.WeightedSupSpace`. -/
@[expose] noncomputable def undiscBellmanWeighted [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} (r : S → A → ℝ) {s_infty : S} {d : ℕ}
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) :
    WeightedSupFun S (tauFn L.layer τ_seq) → WeightedSupFun S (tauFn L.layer τ_seq) :=
  fun V ↦ toWeightedSupFun (tauFn_pos L.layer hτ) (undiscBellman P r V)

private noncomputable def undiscOptValueWeighted [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {s_infty : S} {d : ℕ}
    (habs : IsAbsorbingState P r s_infty) (L : LayeredStructure P s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) :
    WeightedSupFun S (tauFn L.layer τ_seq) :=
  have instPos : IsPosWeight (tauFn L.layer τ_seq) := ⟨tauFn_pos L.layer hτ⟩
  closedContractingFixedPoint (S := V0WeightedSet S s_infty (tauFn L.layer τ_seq))
    (F := undiscBellmanWeighted r L hτ)
    ⟨0, zero_mem_V0WeightedSet s_infty _⟩
    (isClosed_V0WeightedSet s_infty _)
    (fun _ hV ↦ mapsTo_undiscBellman_V0Space habs hV)
    (modulusTau_pos hτ).le
    ((modulusTau_lt_one_iff_strictAnti hτ).mpr hanti)
    (fun V₁ hV₁ V₂ hV₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hW1 : undiscBellmanWeighted r L hτ V₁ - undiscBellmanWeighted r L hτ V₂ =
          toWeightedSupFun (tauFn_pos L.layer hτ)
            (undiscBellman P r V₁ - undiscBellman P r V₂) := by
        ext s; rfl
      have hW2 : V₁ - V₂ = toWeightedSupFun (tauFn_pos L.layer hτ)
          ((V₁ : S → ℝ) - (V₂ : S → ℝ)) := by
        ext s; rfl
      rw [hW1, hW2, norm_toWeightedSupFun, norm_toWeightedSupFun]
      exact prop_contraction habs L hτ hV₁ hV₂)

/-- Unique fixed point `V* ∈ V_S^0` of the undiscounted Bellman operator `B` obtained via
`ProbabilityTheory.closedContractingFixedPoint` on `WeightedSupFun S τ` (L444). -/
noncomputable def undiscOptValue [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) : S → ℝ :=
  undiscOptValueWeighted habs L hτ hanti

private lemma undiscOptValue_props [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) :
    undiscOptValue habs L hτ hanti ∈ V0Space S s_infty ∧
      undiscBellman P r (undiscOptValue habs L hτ hanti) = undiscOptValue habs L hτ hanti ∧
      (∀ V ∈ V0Space S s_infty, undiscBellman P r V = V →
        V = undiscOptValue habs L hτ hanti) ∧
      (∀ V0 ∈ V0Space S s_infty, ∀ n : ℕ,
        tauNorm (tauFn L.layer τ_seq)
          ((undiscBellman P r)^[n] V0 - undiscOptValue habs L hτ hanti) ≤
          (modulusTau τ_seq) ^ n *
            tauNorm (tauFn L.layer τ_seq) (V0 - undiscOptValue habs L hτ hanti)) := by
  have instPos : IsPosWeight (tauFn L.layer τ_seq) := ⟨tauFn_pos L.layer hτ⟩
  let S0 := V0WeightedSet S s_infty (tauFn L.layer τ_seq)
  let T := undiscBellmanWeighted r L hτ
  have hmaps : MapsTo T S0 S0 := fun _ hV ↦ mapsTo_undiscBellman_V0Space habs hV
  have hγ_lt : modulusTau τ_seq < 1 := (modulusTau_lt_one_iff_strictAnti hτ).mpr hanti
  have hcontr : ∀ V₁ ∈ S0, ∀ V₂ ∈ S0,
      dist (T V₁) (T V₂) ≤ modulusTau τ_seq * dist V₁ V₂ := by
    intro V₁ hV₁ V₂ hV₂
    rw [dist_eq_norm, dist_eq_norm]
    have hW1 : T V₁ - T V₂ =
        toWeightedSupFun (tauFn_pos L.layer hτ)
          (undiscBellman P r V₁ - undiscBellman P r V₂) := by
      ext s; rfl
    have hW2 : V₁ - V₂ = toWeightedSupFun (tauFn_pos L.layer hτ)
        ((V₁ : S → ℝ) - (V₂ : S → ℝ)) := by
      ext s; rfl
    rw [hW1, hW2, norm_toWeightedSupFun, norm_toWeightedSupFun]
    exact prop_contraction habs L hτ hV₁ hV₂
  obtain ⟨zStar, hmem, hfix, huniq, -, -, -, -⟩ := existsUnique_fixedPoint_of_contractingOn_closed
    ⟨0, zero_mem_V0WeightedSet s_infty _⟩
    (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr
  have hz_eq : (zStar : S → ℝ) = undiscOptValue habs L hτ hanti := by
    ext s
    have hu := huniq (undiscOptValueWeighted habs L hτ hanti)
      (closedContractingFixedPoint_mem ⟨0, zero_mem_V0WeightedSet s_infty _⟩
        (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr)
      (closedContractingFixedPoint_isFixedPt ⟨0, zero_mem_V0WeightedSet s_infty _⟩
        (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr)
    exact congrArg (fun f : WeightedSupFun S _ ↦ f s) hu.symm
  refine ⟨hz_eq ▸ hmem, ?_, ?_, ?_⟩
  · rw [← hz_eq]
    ext s
    exact congrArg (fun f : WeightedSupFun S _ ↦ f s) hfix
  · intro V hV hBV
    let Vw := toWeightedSupFun (tauFn_pos L.layer hτ) V
    have hVw_mem : Vw ∈ S0 := hV
    have hVw_fix : T Vw = Vw := by ext s; exact congrFun hBV s
    rw [← hz_eq]
    exact funext fun s ↦ congrArg (fun f : WeightedSupFun S _ ↦ f s) (huniq Vw hVw_mem hVw_fix)
  · intro V0 hV0 n
    let V0w := toWeightedSupFun (tauFn_pos L.layer hτ) V0
    have hV0w : V0w ∈ S0 := hV0
    have hiter : ∀ k : ℕ, (T^[k] V0w : S → ℝ) = (undiscBellman P r)^[k] V0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        ext s; change undiscBellman P r (T^[k] V0w) s = _; rw [ih]
    have hdist := dist_iterate_closedContractingFixedPoint_le
      ⟨0, zero_mem_V0WeightedSet s_infty _⟩
      (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr hV0w n
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hsub1 : T^[n] V0w - closedContractingFixedPoint
          ⟨0, zero_mem_V0WeightedSet s_infty _⟩
          (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr =
        toWeightedSupFun (tauFn_pos L.layer hτ)
          ((undiscBellman P r)^[n] V0 - undiscOptValue habs L hτ hanti) := by
      ext s; simp only [WeightedSupFun.coe_sub, toWeightedSupFun_apply, Pi.sub_apply]
      rw [← hiter n]; rfl
    have hsub2 : V0w - closedContractingFixedPoint
          ⟨0, zero_mem_V0WeightedSet s_infty _⟩
          (isClosed_V0WeightedSet s_infty _) hmaps (modulusTau_pos hτ).le hγ_lt hcontr =
        toWeightedSupFun (tauFn_pos L.layer hτ)
          (V0 - undiscOptValue habs L hτ hanti) := by
      ext s; rfl
    rw [hsub1, hsub2, norm_toWeightedSupFun, norm_toWeightedSupFun] at hdist
    exact hdist

theorem undiscOptValue_mem_V0Space [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) :
    undiscOptValue habs L hτ hanti ∈ V0Space S s_infty :=
  (undiscOptValue_props habs L hτ hanti).1

theorem undiscBellman_undiscOptValue [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) :
    undiscBellman P r (undiscOptValue habs L hτ hanti) = undiscOptValue habs L hτ hanti :=
  (undiscOptValue_props habs L hτ hanti).2.1

theorem undiscOptValue_unique [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) {V : S → ℝ} (hV : V ∈ V0Space S s_infty)
    (hfix : undiscBellman P r V = V) : V = undiscOptValue habs L hτ hanti :=
  (undiscOptValue_props habs L hτ hanti).2.2.1 V hV hfix

theorem tauNorm_iterate_undiscBellman_sub_le [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {s_infty : S} {d : ℕ}
    (habs : IsAbsorbingState P r s_infty) (L : LayeredStructure P s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq)
    {V0 : S → ℝ} (hV0 : V0 ∈ V0Space S s_infty) (n : ℕ) :
    tauNorm (tauFn L.layer τ_seq) ((undiscBellman P r)^[n] V0 - undiscOptValue habs L hτ hanti) ≤
      (modulusTau τ_seq) ^ n *
        tauNorm (tauFn L.layer τ_seq) (V0 - undiscOptValue habs L hτ hanti) :=
  (undiscOptValue_props habs L hτ hanti).2.2.2 V0 hV0 n

/-- Convergence of undiscounted value iteration `B^t V_0 → V*` in `‖·‖_{τ, ∞}` (`eq:VI`, L444). -/
theorem tendsto_undiscVI [Fintype S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) {V0 : S → ℝ} (hV0 : V0 ∈ V0Space S s_infty) :
    Tendsto (fun n : ℕ ↦ tauNorm (tauFn L.layer τ_seq)
      ((undiscBellman P r)^[n] V0 - undiscOptValue habs L hτ hanti)) atTop (𝓝 0) := by
  have hγ0 : 0 ≤ modulusTau τ_seq := (modulusTau_pos hτ).le
  have hγ1 : modulusTau τ_seq < 1 := (modulusTau_lt_one_iff_strictAnti hτ).mpr hanti
  have hpow : Tendsto (fun n : ℕ ↦ (modulusTau τ_seq) ^ n *
      tauNorm (tauFn L.layer τ_seq) (V0 - undiscOptValue habs L hτ hanti)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ tauNorm_nonneg (tauFn_pos L.layer hτ) _)
    (fun n ↦ tauNorm_iterate_undiscBellman_sub_le habs L hτ hanti hV0 n)

end WeightedContraction

end Papers.arxiv_2512_08601
