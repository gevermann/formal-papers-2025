module

public import Papers.arxiv_2512_08601.UndiscountedMDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
# Value Bounds, Optimal Transition Matrices, and Weighted Norm Equivalence

Formalization of Section 4.1 and Appendix A.2 (`prop:V*_equation`, `prop:V^*_bound`, and
`lem:sigma_l2_tau_inf`) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Optimal policy transition matrix `P_*` and reward vector `r_*`, exact block-triangular nilpotency
  `(P_* ^ (d + 1)) *ᵥ V = 0` for `V ∈ V_S^0`, and Neumann finite-series representation
  `V* = ∑ k < d + 1, P_*^k r_*` (`prop:V*_equation`, L1647–1682).
- Level-stepped transition sparsity (`eq:co_mdp_transition_matrix`, L1689–1702).
- Repaired Proposition `prop:V^*_bound` (`L831–834`, `L1704–1758`): using `R_abs = max |r s a|`
  (handling negative rewards such as TSP/SPP, where raw `max r` fails) and the row-stochastic
  `ℓ_∞` bound `‖P_*^k‖_∞ = 1` (avoiding the false `‖P_*^k‖_2 = 1` claim), establishing both
  the sharper `W`-free bound and the paper's `√W` bound.
- Weighted `ℓ₂` norm `‖V‖_σ` (`eq:sigma_norm`), equivalence constant `c(σ, τ)`, and Lemma
  `lem:sigma_l2_tau_inf` (`L1760–1791`): `c(σ, τ) ‖V‖_{τ, ∞} ≤ ‖V‖_σ ≤ τ₀ ‖V‖_{τ, ∞}` for
  vectors supported on `supp(σ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. Finite-Series Formula for `V*` (`prop:V*_equation`, App. A.2 L1624–1682) -/

section VStarSeries

variable {S A : Type*} [Fintype S]

/-- Existence of a greedy optimal policy `π_*` attaining `B V = r_* + P_* *ᵥ V`
(`eq:optimal_policy`). -/
theorem exists_greedy_opt_policy [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) (V : S → ℝ) :
    ∃ π : S → A, ∀ s : S,
      undiscBellman P r V s = r s (π s) + ∑ s' : S, (P s (π s) s').toReal * V s' := by
  have h_s : ∀ s : S, ∃ a : A,
      undiscBellman P r V s = r s a + ∑ s' : S, (P s a s').toReal * V s' := fun s ↦ by
    rw [undiscBellman_apply]
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a' ↦ r s a' + ∑ s' : S, (P s a' s').toReal * V s')
    exact ⟨a, ha⟩
  exact ⟨fun s ↦ Classical.choose (h_s s), fun s ↦ Classical.choose_spec (h_s s)⟩

omit [Fintype S] in
private theorem policyTransMatrix_entry (P : S → A → PMF S) (π : S → A) (s s' : S) :
    policyTransMatrix P π s s' = (P s (π s) s').toReal := rfl

private theorem policyTransMatrix_pow_nonneg_aux [DecidableEq S] (P : S → A → PMF S)
    (π : S → A) (k : ℕ) (s s' : S) : 0 ≤ (policyTransMatrix P π ^ k) s s' := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih u)

private theorem policyTransMatrix_pow_row_sum_aux [DecidableEq S] (P : S → A → PMF S)
    (π : S → A) (k : ℕ) (s : S) : ∑ s' : S, (policyTransMatrix P π ^ k) s s' = 1 := by
  induction k generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply]
    calc
      ∑ s' : S, ∑ u : S, policyTransMatrix P π s u * (policyTransMatrix P π ^ k) u s'
        = ∑ u : S, policyTransMatrix P π s u * ∑ s' : S, (policyTransMatrix P π ^ k) u s' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ by rw [Finset.mul_sum]
      _ = ∑ u : S, policyTransMatrix P π s u := by
          refine Finset.sum_congr rfl fun u _ ↦ by rw [ih u, mul_one]
      _ = 1 := by simp [policyTransMatrix_entry, PMF.sum_toReal_eq_one]

theorem policyTransMatrix_pow_eq_zero_of_absorbing [DecidableEq S] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) (π : S → A) {k : ℕ} {s s' : S}
    (hle : d + 1 ≤ (L.layer s : ℕ) + k) (hs' : s' ≠ s_infty) :
    (policyTransMatrix P π ^ k) s s' = 0 := by
  have h1 := layeredStructure_pow_absorbing habs L π k s hle
  have hsum := policyTransMatrix_pow_row_sum_aux P π k s
  have hrest : ∑ u ∈ Finset.univ.erase s_infty, (policyTransMatrix P π ^ k) s u = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun u ↦ (policyTransMatrix P π ^ k) s u)
      (Finset.mem_univ s_infty)
    linarith
  exact Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ policyTransMatrix_pow_nonneg_aux P π k s u)
    |>.mp hrest s' (Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩)

theorem policyTransMatrix_pow_mulVec_eq_zero_of_absorbing [DecidableEq S] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) (π : S → A) {k : ℕ} {V : S → ℝ}
    (hV : V ∈ V0Space S s_infty) (hk : d + 1 ≤ k) :
    (policyTransMatrix P π ^ k).mulVec V = 0 := by
  ext s
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun s' _ ↦ ?_
  by_cases hs' : s' = s_infty
  · rw [hs', (mem_V0Space_iff s_infty V).mp hV, mul_zero]
  · rw [policyTransMatrix_pow_eq_zero_of_absorbing habs L π (by omega) hs', zero_mul]

/-- **Proposition `prop:V*_equation` (L1647–1682)**:
For an optimal policy `π_*` satisfying `B V* = r_* + P_* *ᵥ V*`, the optimal value function equals
`V* = ∑ k ∈ Finset.range (d + 1), (P_* ^ k) *ᵥ r_*`. -/
theorem prop_VStar_equation [DecidableEq S] [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) (π_star : S → A)
    (hopt : ∀ s : S,
      undiscBellman P r (undiscOptValue habs L hτ hanti) s =
        r s (π_star s) +
          ∑ s' : S, (P s (π_star s) s').toReal * undiscOptValue habs L hτ hanti s') :
    undiscOptValue habs L hτ hanti =
      ∑ k ∈ Finset.range (d + 1),
        (policyTransMatrix P π_star ^ k).mulVec (fun s ↦ r s (π_star s)) := by
  let VStar := undiscOptValue habs L hτ hanti
  let P_star := policyTransMatrix P π_star
  let r_star : S → ℝ := fun s ↦ r s (π_star s)
  have hfix : ∀ s, VStar s = r_star s + P_star.mulVec VStar s := fun s ↦ by
    have hB := congrFun (undiscBellman_undiscOptValue habs L hτ hanti) s
    have hs := hopt s
    rw [hB] at hs
    simpa [VStar, P_star, r_star, policyTransMatrix_entry, Matrix.mulVec, dotProduct] using hs
  have hrec : ∀ n : ℕ,
      VStar = (∑ k ∈ Finset.range n, (P_star ^ k).mulVec r_star) + (P_star ^ n).mulVec VStar := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Matrix.one_mulVec, zero_add]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hV_step : (P_star ^ n).mulVec VStar =
          (P_star ^ n).mulVec r_star + (P_star ^ (n + 1)).mulVec VStar := by
        have hVeq : VStar = r_star + P_star.mulVec VStar := funext hfix
        conv_lhs => rw [hVeq]
        rw [Matrix.mulVec_add, pow_succ, Matrix.mulVec_mulVec]
      rw [← hV_step]
      exact ih
  have hterm := hrec (d + 1)
  have hzero : (P_star ^ (d + 1)).mulVec VStar = 0 :=
    policyTransMatrix_pow_mulVec_eq_zero_of_absorbing habs L π_star
      (undiscOptValue_mem_V0Space habs L hτ hanti) le_rfl
  rw [hzero, add_zero] at hterm
  exact hterm

end VStarSeries

/-! ### 2. Level-Stepped Transitions and Repaired `prop:V^*_bound` (§4.1, App. A.2) -/

section ValueBounds

variable {S A : Type*} [Fintype S]

/-- Absolute reward bound `R_abs = max_{s, a} |r s a|` (repaired from `eq:RW` L826, which omits
`|·|` and fails on negative-reward problems such as TSP/SPP). -/
@[expose] noncomputable def maxAbsReward [Fintype A] (r : S → A → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (S × A)).Nonempty then
    Finset.univ.sup' h (fun p ↦ |r p.1 p.2|)
  else 0

theorem maxAbsReward_def [Fintype A] (r : S → A → ℝ) :
    maxAbsReward r =
      if h : (Finset.univ : Finset (S × A)).Nonempty then
        Finset.univ.sup' h (fun p ↦ |r p.1 p.2|)
      else 0 :=
  rfl

theorem maxAbsReward_nonneg [Fintype A] (r : S → A → ℝ) : 0 ≤ maxAbsReward r := by
  by_cases hne : (Finset.univ : Finset (S × A)).Nonempty
  · rcases hne with ⟨⟨s₀, a₀⟩, hmem⟩
    have hne' : (Finset.univ : Finset (S × A)).Nonempty := ⟨(s₀, a₀), hmem⟩
    simp only [maxAbsReward, hne', ↓reduceDIte]
    exact (abs_nonneg (r s₀ a₀)).trans (Finset.le_sup' (fun p : S × A ↦ |r p.1 p.2|) hmem)
  · simp [maxAbsReward, hne]

theorem abs_reward_le_maxAbsReward [Fintype A] (r : S → A → ℝ) (s : S) (a : A) :
    |r s a| ≤ maxAbsReward r := by
  have hne : (Finset.univ : Finset (S × A)).Nonempty := ⟨(s, a), Finset.mem_univ _⟩
  simp only [maxAbsReward, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : S × A ↦ |r p.1 p.2|) (Finset.mem_univ (s, a))

/-- Layer girth `W = max_{l = 0..d} |{s ∈ S | layer s = l}|` (`eq:RW`, L827). -/
@[expose] noncomputable def layerGirth {d : ℕ} (layer : S → Fin (d + 2)) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun l : Fin (d + 1) ↦
    (Finset.univ.filter fun s : S ↦ layer s = l.castSucc).card

theorem layerGirth_def {d : ℕ} (layer : S → Fin (d + 2)) :
    layerGirth layer =
      Finset.univ.sup' Finset.univ_nonempty fun l : Fin (d + 1) ↦
        (Finset.univ.filter fun s : S ↦ layer s = l.castSucc).card :=
  rfl

theorem one_le_layerGirth_of_exists_layer_lt {d : ℕ} (layer : S → Fin (d + 2)) {s₀ : S}
    (hs₀ : (layer s₀ : ℕ) < d + 1) : 1 ≤ layerGirth layer := by
  let l0 : Fin (d + 1) := ⟨layer s₀, hs₀⟩
  have hmem : s₀ ∈ Finset.univ.filter fun s : S ↦ layer s = l0.castSucc :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, Fin.ext rfl⟩
  have hcard : 1 ≤ (Finset.univ.filter fun s : S ↦ layer s = l0.castSucc).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  exact hcard.trans (Finset.le_sup'
    (fun l : Fin (d + 1) ↦ (Finset.univ.filter fun s : S ↦ layer s = l.castSucc).card)
    (Finset.mem_univ l0))

/-- Level-stepped transition property (`eq:co_mdp_transition_matrix`, L823, L1689):
every positive-probability transition from `s ≠ s_∞` goes either to `layer s + 1` or to `s_∞`. -/
@[expose] def IsLevelStepped {P : S → A → PMF S} {s_infty : S} {d : ℕ}
    (L : LayeredStructure P s_infty d) : Prop :=
  ∀ s a s', s ≠ s_infty → 0 < (P s a s').toReal →
    (L.layer s' : ℕ) = (L.layer s : ℕ) + 1 ∨ s' = s_infty

theorem policyTransMatrix_pow_layer_support [DecidableEq S] {P : S → A → PMF S} {r : S → A → ℝ}
    {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) (π : S → A) (k : ℕ) (s s' : S)
    (hpos : 0 < (policyTransMatrix P π ^ k) s s') (hs' : s' ≠ s_infty) :
    (L.layer s : ℕ) + k ≤ (L.layer s' : ℕ) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : s = s'
    · subst heq; simp
    · simp [heq] at hpos
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at hpos
    have hex : ∃ u ∈ (Finset.univ : Finset S),
        0 < policyTransMatrix P π s u * (policyTransMatrix P π ^ k) u s' := by
      by_contra hnone
      push Not at hnone
      have hle0 := Finset.sum_nonpos fun u hu ↦ hnone u hu
      linarith
    obtain ⟨u, -, hu⟩ := hex
    have hu1 : 0 < policyTransMatrix P π s u := by
      by_contra hle
      have h0 : policyTransMatrix P π s u = 0 :=
        le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
      rw [h0, zero_mul] at hu
      exact lt_irrefl 0 hu
    have hu2 : 0 < (policyTransMatrix P π ^ k) u s' := by
      by_contra hle
      have h0 : (policyTransMatrix P π ^ k) u s' = 0 :=
        le_antisymm (le_of_not_gt hle) (policyTransMatrix_pow_nonneg_aux P π k u s')
      rw [h0, mul_zero] at hu
      exact lt_irrefl 0 hu
    have hs_ne : s ≠ s_infty := by
      intro hs
      have hu_eq : u = s_infty := by
        by_contra hune
        have hp : policyTransMatrix P π s_infty u = 0 := by
          rw [policyTransMatrix_entry, (habs (π s_infty)).1, PMF.pure_apply]
          simp [hune]
        rw [hs, hp] at hu1
        exact lt_irrefl 0 hu1
      have hpow0 : (policyTransMatrix P π ^ k) s_infty s' = 0 := by
        have h1 := policyTransMatrix_pow_absorbing_self_aux habs π k
        have hsum := policyTransMatrix_pow_row_sum_aux P π k s_infty
        have hrest :
            ∑ v ∈ Finset.univ.erase s_infty, (policyTransMatrix P π ^ k) s_infty v = 0 := by
          linarith [Finset.add_sum_erase Finset.univ
            (fun v ↦ (policyTransMatrix P π ^ k) s_infty v) (Finset.mem_univ s_infty)]
        exact Finset.sum_eq_zero_iff_of_nonneg
          (fun v _ ↦ policyTransMatrix_pow_nonneg_aux P π k s_infty v)
          |>.mp hrest s' (Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩)
      rw [hu_eq, hpow0] at hu2
      exact lt_irrefl 0 hu2
    have hlt := L.step_strict_layer s (π s) u hs_ne hu1
    have ihu := ih u hu2
    omega
where
  policyTransMatrix_pow_absorbing_self_aux (habs : IsAbsorbingState P r s_infty)
      (π : S → A) (m : ℕ) : (policyTransMatrix P π ^ m) s_infty s_infty = 1 := by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', Matrix.mul_apply]
      have hrow : ∀ v : S, policyTransMatrix P π s_infty v = if v = s_infty then 1 else 0 := by
        intro v
        rw [policyTransMatrix_entry, (habs (π s_infty)).1, PMF.pure_apply]
        by_cases hv : v = s_infty <;> simp [hv]
      simp [hrow, ite_mul, ihm]

theorem policyTransMatrix_pow_exact_layer [DecidableEq S] {P : S → A → PMF S} {r : S → A → ℝ}
    {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) (hstep : IsLevelStepped L) (π : S → A)
    (k : ℕ) (s s' : S) (hpos : 0 < (policyTransMatrix P π ^ k) s s') (hs' : s' ≠ s_infty) :
    (L.layer s' : ℕ) = (L.layer s : ℕ) + k := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : s = s'
    · subst heq; simp
    · simp [heq] at hpos
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at hpos
    have hex : ∃ u ∈ (Finset.univ : Finset S),
        0 < policyTransMatrix P π s u * (policyTransMatrix P π ^ k) u s' := by
      by_contra hnone
      push Not at hnone
      have hle0 := Finset.sum_nonpos fun u hu ↦ hnone u hu
      linarith
    obtain ⟨u, -, hu⟩ := hex
    have hu1 : 0 < policyTransMatrix P π s u := by
      by_contra hle
      have h0 : policyTransMatrix P π s u = 0 :=
        le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
      rw [h0, zero_mul] at hu
      exact lt_irrefl 0 hu
    have hu2 : 0 < (policyTransMatrix P π ^ k) u s' := by
      by_contra hle
      have h0 : (policyTransMatrix P π ^ k) u s' = 0 :=
        le_antisymm (le_of_not_gt hle) (policyTransMatrix_pow_nonneg_aux P π k u s')
      rw [h0, mul_zero] at hu
      exact lt_irrefl 0 hu
    have hs_ne : s ≠ s_infty := by
      intro hs
      have hu_eq : u = s_infty := by
        by_contra hune
        have hp : policyTransMatrix P π s_infty u = 0 := by
          rw [policyTransMatrix_entry, (habs (π s_infty)).1, PMF.pure_apply]
          simp [hune]
        rw [hs, hp] at hu1
        exact lt_irrefl 0 hu1
      have hge := policyTransMatrix_pow_layer_support habs L π k s_infty s'
        (hu_eq ▸ hu2) hs'
      have hlast : (L.layer s_infty : ℕ) = d + 1 := by
        rw [(L.layer_eq_last_iff s_infty).mpr rfl]; simp
      have hs'_last : L.layer s' ≠ Fin.last (d + 1) := fun h ↦ hs' ((L.layer_eq_last_iff _).mp h)
      have hlt : (L.layer s' : ℕ) < d + 1 := by
        have := lt_of_le_of_ne (Fin.le_last _) hs'_last
        simpa [Fin.lt_def, Fin.val_last] using this
      omega
    have hu_ne : u ≠ s_infty := by
      intro huinf
      have hge := policyTransMatrix_pow_layer_support habs L π k s_infty s'
        (huinf ▸ hu2) hs'
      have hlast : (L.layer s_infty : ℕ) = d + 1 := by
        rw [(L.layer_eq_last_iff s_infty).mpr rfl]; simp
      have hs'_last : L.layer s' ≠ Fin.last (d + 1) := fun h ↦ hs' ((L.layer_eq_last_iff _).mp h)
      have hlt : (L.layer s' : ℕ) < d + 1 := by
        have := lt_of_le_of_ne (Fin.le_last _) hs'_last
        simpa [Fin.lt_def, Fin.val_last] using this
      omega
    have hsucc : (L.layer u : ℕ) = (L.layer s : ℕ) + 1 := by
      rcases hstep s (π s) u hs_ne hu1 with h1 | h2
      · exact h1
      · exact False.elim (hu_ne h2)
    rw [ih u hu2, hsucc, Nat.add_assoc, Nat.add_comm 1 k]

private theorem sum_inv_tau_le {d : ℕ} {τ_seq : Fin (d + 2) → ℝ}
    (hτ : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq) :
    ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.castSucc ≤
      (modulusTau τ_seq / (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by
  let Δ : ℝ := ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.castSucc
  have hΔ : Δ ≤ modulusTau τ_seq *
      (Δ + (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0)) := by
    have hstep : ∀ l : Fin (d + 1),
        1 / τ_seq l.castSucc ≤ modulusTau τ_seq * (1 / τ_seq l.succ) := fun l ↦ by
      have hratio : τ_seq l.succ / τ_seq l.castSucc ≤ modulusTau τ_seq :=
        div_le_modulusTau_of_lt hτ Fin.castSucc_lt_succ
      have hl0 : 0 < τ_seq l.castSucc := hτ.pos _
      have hl1 : 0 < τ_seq l.succ := hτ.pos _
      rw [mul_one_div, le_div_iff₀ hl1]
      have hmul := (div_le_iff₀ hl0).mp hratio
      rw [one_div, inv_mul_le_iff₀ hl0]
      linarith
    have hsum1 : Δ ≤ modulusTau τ_seq * ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ hstep l
    have hshift : ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.succ =
        Δ + (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by
      have h0 : ∑ j : Fin (d + 2), (1 : ℝ) / τ_seq j =
          (1 / τ_seq 0) + ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.succ :=
        Fin.sum_univ_succ (fun j ↦ (1 : ℝ) / τ_seq j)
      have h1 : ∑ j : Fin (d + 2), (1 : ℝ) / τ_seq j =
          Δ + (1 / τ_seq (Fin.last (d + 1))) :=
        Fin.sum_univ_castSucc (fun j ↦ (1 : ℝ) / τ_seq j)
      linarith
    rw [hshift] at hsum1
    exact hsum1
  have h1γ : 0 < 1 - modulusTau τ_seq :=
    sub_pos.mpr ((modulusTau_lt_one_iff_strictAnti hτ).mpr hanti)
  have hsolve : (1 - modulusTau τ_seq) * Δ ≤
      modulusTau τ_seq * (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by linarith
  rw [← le_div_iff₀' h1γ] at hsolve
  have hsolve' : Δ ≤ (modulusTau τ_seq / (1 - modulusTau τ_seq)) *
      (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by
    simpa [div_mul_eq_mul_div, mul_div_assoc] using hsolve
  exact hsolve'

/-- **Tight `ℓ_∞`-based bound on `‖V*‖_{τ, ∞}` (sharper form of `prop:V^*_bound`,
valid without `√W`, using `R_abs = max_{s, a} |r s a|` and `‖P_*^k‖_∞ = 1`)**. -/
theorem norm_undiscOptValue_le_tight [Fintype A] [Nonempty A] {P : S → A → PMF S}
    {r : S → A → ℝ} {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) :
    tauNorm (tauFn L.layer τ_seq) (undiscOptValue habs L hτ hanti) ≤
      (maxAbsReward r * modulusTau τ_seq / (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by
  classical
  let VStar := undiscOptValue habs L hτ hanti
  let τ := tauFn L.layer τ_seq
  have hτ_pos : ∀ s, 0 < τ s := tauFn_pos L.layer hτ
  obtain ⟨π_star, hopt⟩ := exists_greedy_opt_policy P r VStar
  have hV_eq := prop_VStar_equation habs L hτ hanti π_star hopt
  let P_star := policyTransMatrix P π_star
  let r_star : S → ℝ := fun s ↦ r s (π_star s)
  have hr_inf : r_star s_infty = 0 := (habs (π_star s_infty)).2
  have hterm : ∀ k ∈ Finset.range (d + 1),
      tauNorm τ ((P_star ^ k).mulVec r_star) ≤ maxAbsReward r / τ_seq ⟨d - k, by omega⟩ := by
    intro k hk
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (tauNorm_le_iff τ _ (div_nonneg (maxAbsReward_nonneg r) (hτ.pos _).le)).mpr fun s ↦ ?_
    rw [Matrix.mulVec, dotProduct]
    by_cases hs : (L.layer s : ℕ) + k ≤ d
    · have hrow_abs : |∑ s' : S, (P_star ^ k) s s' * r_star s'| ≤ maxAbsReward r := by
        calc
          |∑ s' : S, (P_star ^ k) s s' * r_star s'|
            ≤ ∑ s' : S, |(P_star ^ k) s s' * r_star s'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s' : S, (P_star ^ k) s s' * maxAbsReward r := by
              refine Finset.sum_le_sum fun s' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (policyTransMatrix_pow_nonneg_aux P π_star k s s')]
              exact mul_le_mul_of_nonneg_left (abs_reward_le_maxAbsReward r s' (π_star s'))
                (policyTransMatrix_pow_nonneg_aux P π_star k s s')
          _ = maxAbsReward r := by
              rw [← Finset.sum_mul, policyTransMatrix_pow_row_sum_aux, one_mul]
      have hτ_ge : τ_seq ⟨d - k, by omega⟩ ≤ τ s := by
        refine hτ.2 ?_
        change (L.layer s : ℕ) ≤ d - k
        omega
      have hdiv1 : |∑ s' : S, (P_star ^ k) s s' * r_star s'| / τ s ≤ maxAbsReward r / τ s :=
        div_le_div_of_nonneg_right hrow_abs (hτ_pos s).le
      have hdiv2 : maxAbsReward r / τ s ≤ maxAbsReward r / τ_seq ⟨d - k, by omega⟩ :=
        div_le_div_of_nonneg_left (maxAbsReward_nonneg r) (hτ.pos _) hτ_ge
      exact hdiv1.trans hdiv2
    · have hsum_zero : ∑ s' : S, (P_star ^ k) s s' * r_star s' = 0 := by
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        by_cases hs' : s' = s_infty
        · rw [hs', hr_inf, mul_zero]
        · have hne : (P_star ^ k) s s' = 0 := by
            by_contra hne0
            have hpos : 0 < (P_star ^ k) s s' :=
              lt_of_le_of_ne (policyTransMatrix_pow_nonneg_aux P π_star k s s') (Ne.symm hne0)
            have hge := policyTransMatrix_pow_layer_support habs L π_star k s s' hpos hs'
            have hs'_last : L.layer s' ≠ Fin.last (d + 1) :=
              fun h ↦ hs' ((L.layer_eq_last_iff _).mp h)
            have hlt : (L.layer s' : ℕ) < d + 1 := by
              have := lt_of_le_of_ne (Fin.le_last _) hs'_last
              simpa [Fin.lt_def, Fin.val_last] using this
            omega
          rw [hne, zero_mul]
      rw [hsum_zero, abs_zero, zero_div]
      exact div_nonneg (maxAbsReward_nonneg r) (hτ.pos _).le
  have hsum_norm : tauNorm τ VStar ≤
      ∑ k ∈ Finset.range (d + 1), tauNorm τ ((P_star ^ k).mulVec r_star) := by
    change tauNorm τ (undiscOptValue habs L hτ hanti) ≤ _
    rw [hV_eq]
    clear hV_eq hterm
    induction Finset.range (d + 1) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [(tauNorm_eq_zero_iff hτ_pos 0).mpr rfl]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (tauNorm_add_le hτ_pos _ _).trans
        (add_le_add (le_refl (tauNorm τ ((P_star ^ a).mulVec r_star))) ih)
  have hsum_le : ∑ k ∈ Finset.range (d + 1), tauNorm τ ((P_star ^ k).mulVec r_star) ≤
      maxAbsReward r * ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.castSucc := by
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ k ∈ Finset.range (d + 1), maxAbsReward r / τ_seq ⟨d - k, by omega⟩ =
        maxAbsReward r * ∑ k ∈ Finset.range (d + 1), (1 : ℝ) / τ_seq ⟨d - k, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_one_div]
    have h3 : ∑ k ∈ Finset.range (d + 1), (1 : ℝ) / τ_seq ⟨d - k, by omega⟩ =
        ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.castSucc := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / τ_seq ⟨d - k, by omega⟩)]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
      simp only [Fin.revPerm_apply]
      congr 2
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_rev]
      omega
    rw [h2, h3] at h1
    exact h1
  have hΔ := sum_inv_tau_le hτ hanti
  have hmul : maxAbsReward r * ∑ l : Fin (d + 1), (1 : ℝ) / τ_seq l.castSucc ≤
      maxAbsReward r * ((modulusTau τ_seq / (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0)) :=
    mul_le_mul_of_nonneg_left hΔ (maxAbsReward_nonneg r)
  exact hsum_norm.trans (hsum_le.trans (hmul.trans_eq (by ring)))

/-- **Repaired Proposition `prop:V^*_bound` (L831–834, Appendix A.2 L1704–1758)**:
with `R_abs = max_{s, a} |r s a|` and `W = layerGirth L.layer ≥ 1`,
`‖V*‖_{τ, ∞} ≤ (R_abs √W γ^τ / (1 - γ^τ)) (1/τ_∞ - 1/τ_0)`. -/
theorem prop_VStar_bound [Fintype A] [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ}
    {s_infty : S} {d : ℕ} (habs : IsAbsorbingState P r s_infty)
    (L : LayeredStructure P s_infty d) {τ_seq : Fin (d + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) {s₀ : S} (hs₀ : s₀ ≠ s_infty) :
    tauNorm (tauFn L.layer τ_seq) (undiscOptValue habs L hτ hanti) ≤
      (maxAbsReward r * Real.sqrt (layerGirth L.layer) * modulusTau τ_seq /
          (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) := by
  have hs₀_lt : (L.layer s₀ : ℕ) < d + 1 := by
    have hne : L.layer s₀ ≠ Fin.last (d + 1) := fun h ↦ hs₀ ((L.layer_eq_last_iff _).mp h)
    have hlt := lt_of_le_of_ne (Fin.le_last _) hne
    simpa [Fin.lt_def, Fin.val_last] using hlt
  have hW1 : (1 : ℝ) ≤ (layerGirth L.layer : ℝ) := by
    exact_mod_cast one_le_layerGirth_of_exists_layer_lt L.layer hs₀_lt
  have hsqrt1 : 1 ≤ Real.sqrt (layerGirth L.layer) := by
    simpa using Real.sqrt_le_sqrt hW1
  have h1γ_pos : 0 < 1 - modulusTau τ_seq :=
    sub_pos.mpr ((modulusTau_lt_one_iff_strictAnti hτ).mpr hanti)
  have hdiff_nonneg : 0 ≤ 1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0 := by
    have hle : τ_seq (Fin.last (d + 1)) ≤ τ_seq 0 := hτ.2 (Fin.zero_le _)
    have h1 := one_div_le_one_div_of_le (hτ.pos (Fin.last (d + 1))) hle
    linarith
  have hC_nonneg : 0 ≤ (maxAbsReward r * modulusTau τ_seq / (1 - modulusTau τ_seq)) *
      (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) :=
    mul_nonneg (div_nonneg (mul_nonneg (maxAbsReward_nonneg r) (modulusTau_pos hτ).le)
      h1γ_pos.le) hdiff_nonneg
  have htight := norm_undiscOptValue_le_tight habs L hτ hanti
  have hmul : (maxAbsReward r * modulusTau τ_seq / (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) * 1 ≤
      (maxAbsReward r * modulusTau τ_seq / (1 - modulusTau τ_seq)) *
        (1 / τ_seq (Fin.last (d + 1)) - 1 / τ_seq 0) * Real.sqrt (layerGirth L.layer) :=
    mul_le_mul_of_nonneg_left hsqrt1 hC_nonneg
  rw [mul_one] at hmul
  exact htight.trans (hmul.trans_eq (by ring))

end ValueBounds

/-! ### 3. `σ`-Weighted `ℓ₂` Norm and Equivalence Lemma (`lem:sigma_l2_tau_inf`) -/

section WeightedL2Norm

variable {S : Type*} [Fintype S]

/-- Probability distribution predicate on a finite state space `S`. -/
@[expose] def IsProbDist (σ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ σ s) ∧ ∑ s : S, σ s = 1

/-- `σ`-weighted `ℓ₂` inner product `∑ s, σ s * U s * V s` (`eq:sigma_norm`). -/
@[expose] def sigmaInner (σ : S → ℝ) (U V : S → ℝ) : ℝ :=
  ∑ s : S, σ s * U s * V s

/-- `σ`-weighted `ℓ₂` norm `‖V‖_σ = √(∑ s, σ s * V(s)^2)` (`eq:sigma_norm`, L918). -/
@[expose] noncomputable def sigmaNorm (σ : S → ℝ) (V : S → ℝ) : ℝ :=
  Real.sqrt (∑ s : S, σ s * (V s) ^ 2)

theorem sigmaNorm_def (σ : S → ℝ) (V : S → ℝ) :
    sigmaNorm σ V = Real.sqrt (∑ s : S, σ s * (V s) ^ 2) :=
  rfl

theorem sigmaNorm_sq {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (V : S → ℝ) :
    sigmaNorm σ V ^ 2 = ∑ s : S, σ s * (V s) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hσ s) (sq_nonneg _))

theorem sigmaNorm_nonneg (σ : S → ℝ) (V : S → ℝ) : 0 ≤ sigmaNorm σ V :=
  Real.sqrt_nonneg _

theorem sigmaInner_self {σ : S → ℝ} (hσ : ∀ s, 0 ≤ σ s) (V : S → ℝ) :
    sigmaInner σ V V = sigmaNorm σ V ^ 2 := by
  rw [sigmaNorm_sq hσ]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

theorem sigmaNorm_sub_sq_eq (σ : S → ℝ) (hσ : ∀ s, 0 ≤ σ s) (U V : S → ℝ) :
    sigmaNorm σ (U - V) ^ 2 =
      sigmaNorm σ U ^ 2 - 2 * sigmaInner σ U V + sigmaNorm σ V ^ 2 := by
  rw [sigmaNorm_sq hσ, sigmaNorm_sq hσ, sigmaNorm_sq hσ, sigmaInner, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.sub_apply]; ring

/-- Equivalence constant `c(σ, τ) = min_{s ∈ supp(σ)} (τ s * √(σ s))` (`lem:sigma_l2_tau_inf`,
L1768), totalized to `0` if `supp(σ)` is empty. -/
@[expose] noncomputable def cSigmaTau (σ τ : S → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun s : S ↦ 0 < σ s).Nonempty then
    (Finset.univ.filter fun s : S ↦ 0 < σ s).inf' h (fun s ↦ τ s * Real.sqrt (σ s))
  else 0

theorem cSigmaTau_def (σ τ : S → ℝ) :
    cSigmaTau σ τ = by
      classical
      exact if h : (Finset.univ.filter fun s : S ↦ 0 < σ s).Nonempty then
        (Finset.univ.filter fun s : S ↦ 0 < σ s).inf' h (fun s ↦ τ s * Real.sqrt (σ s))
      else 0 :=
  rfl

theorem cSigmaTau_pos {σ τ : S → ℝ} (hσ_prob : IsProbDist σ) (hτ_pos : ∀ s, 0 < τ s) :
    0 < cSigmaTau σ τ := by
  classical
  have hne : (Finset.univ.filter fun s : S ↦ 0 < σ s).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ s : S, σ s = 0 := fun s ↦ by
      have hnot : s ∉ Finset.univ.filter fun u : S ↦ 0 < σ u := by rw [hemp]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hσ_prob.1 s)
    have hsum : ∑ s : S, σ s = 0 := Finset.sum_eq_zero fun s _ ↦ hall s
    linarith [hσ_prob.2]
  simp only [cSigmaTau, hne, ↓reduceDIte]
  rw [Finset.lt_inf'_iff]
  intro s hs
  have hσs : 0 < σ s := (Finset.mem_filter.mp hs).2
  exact mul_pos (hτ_pos s) (Real.sqrt_pos.mpr hσs)

theorem cSigmaTau_le {σ τ : S → ℝ} {s : S} (hs : 0 < σ s) :
    cSigmaTau σ τ ≤ τ s * Real.sqrt (σ s) := by
  classical
  have hmem : s ∈ Finset.univ.filter fun u : S ↦ 0 < σ u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
  have hne : (Finset.univ.filter fun u : S ↦ 0 < σ u).Nonempty := ⟨s, hmem⟩
  simp only [cSigmaTau, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun u ↦ τ u * Real.sqrt (σ u)) hmem

/-- **Lemma `lem:sigma_l2_tau_inf` (Appendix A.2, L1760–1791)**:
For any `V : S → ℝ` vanishing outside `supp(σ)` (`σ s = 0 → V s = 0`), positive weights
`0 < τ s ≤ τ₀`, and probability distribution `σ`,
`c(σ, τ) ‖V‖_{τ, ∞} ≤ ‖V‖_σ ≤ τ₀ ‖V‖_{τ, ∞}`. -/
theorem lem_sigma_l2_tau_inf {σ τ : S → ℝ} {τ₀ : ℝ} (hσ : IsProbDist σ)
    (hτ_pos : ∀ s, 0 < τ s) (hτ_le : ∀ s, τ s ≤ τ₀)
    {V : S → ℝ} (hsupp : ∀ s, σ s = 0 → V s = 0) :
    cSigmaTau σ τ * tauNorm τ V ≤ sigmaNorm σ V ∧
      sigmaNorm σ V ≤ τ₀ * tauNorm τ V := by
  have hτ0_nonneg : 0 ≤ τ₀ := by
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      exact (hτ_pos s).le.trans (hτ_le s)
    · -- Wait: `hσ.2` (`∑ s, σ s = 1`) forces `Nonempty S`!
      have h0 : ∑ s : S, σ s = 0 := Finset.sum_eq_zero fun s _ ↦ False.elim (hne ⟨s⟩)
      linarith [hσ.2]
  have hc_pos : 0 < cSigmaTau σ τ := cSigmaTau_pos hσ hτ_pos
  constructor
  · have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsum0 : ∑ s : S, σ s = 0 := by rw [← Finset.sum_empty (f := σ), ← hemp]
      linarith [hσ.2]
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' hne (fun u ↦ |V u| / τ u)
    have hnorm : tauNorm τ V = |V s| / τ s := by
      refine le_antisymm ?_ (abs_div_tau_le_tauNorm τ V s)
      refine (tauNorm_le_iff τ V (div_nonneg (abs_nonneg _) (hτ_pos s).le)).mpr fun u ↦ ?_
      exact (Finset.le_sup' (fun w ↦ |V w| / τ w) (Finset.mem_univ u)).trans_eq hs
    by_cases hσs : 0 < σ s
    · have hc_le : cSigmaTau σ τ ≤ τ s * Real.sqrt (σ s) := cSigmaTau_le hσs
      have hsqrt_le : (cSigmaTau σ τ / τ s) * |V s| ≤ Real.sqrt (σ s) * |V s| := by
        have hdiv : cSigmaTau σ τ / τ s ≤ Real.sqrt (σ s) := (div_le_iff₀' (hτ_pos s)).mpr hc_le
        exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      have hsq1 : ((cSigmaTau σ τ / τ s) * |V s|) ^ 2 ≤ (Real.sqrt (σ s) * |V s|) ^ 2 := by
        refine sq_le_sq' ?_ hsqrt_le
        have h1 : 0 ≤ (cSigmaTau σ τ / τ s) * |V s| :=
          mul_nonneg (div_nonneg hc_pos.le (hτ_pos s).le) (abs_nonneg _)
        have h2 : 0 ≤ Real.sqrt (σ s) * |V s| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        linarith
      have hsq2 : (Real.sqrt (σ s) * |V s|) ^ 2 = σ s * (V s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hσs.le, sq_abs]
      have hterm : σ s * (V s) ^ 2 ≤ sigmaNorm σ V ^ 2 := by
        rw [sigmaNorm_sq hσ.1]
        exact Finset.single_le_sum (fun u _ ↦ mul_nonneg (hσ.1 u) (sq_nonneg _))
          (Finset.mem_univ s)
      have hprod_eq : (cSigmaTau σ τ / τ s) * |V s| = cSigmaTau σ τ * tauNorm τ V := by
        rw [hnorm]; ring
      rw [hprod_eq] at hsq1
      have hfinal_sq : (cSigmaTau σ τ * tauNorm τ V) ^ 2 ≤ sigmaNorm σ V ^ 2 :=
        hsq1.trans (hsq2.symm ▸ hterm)
      have h1_nn : 0 ≤ cSigmaTau σ τ * tauNorm τ V :=
        mul_nonneg hc_pos.le (tauNorm_nonneg hτ_pos V)
      nlinarith [sigmaNorm_nonneg σ V]
    · have hσ0 : σ s = 0 := le_antisymm (le_of_not_gt hσs) (hσ.1 s)
      have hV0 : V s = 0 := hsupp s hσ0
      rw [hnorm, hV0, abs_zero, zero_div, mul_zero]
      exact sigmaNorm_nonneg σ V
  · have hsum_le : sigmaNorm σ V ^ 2 ≤ (τ₀ * tauNorm τ V) ^ 2 := by
      rw [sigmaNorm_sq hσ.1]
      calc
        ∑ s : S, σ s * (V s) ^ 2
          ≤ ∑ s : S, σ s * (tauNorm τ V * τ s) ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hσ.1 s)
            have h1 := abs_apply_le_tauNorm_mul hτ_pos V s
            rw [← sq_abs (V s)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ ∑ s : S, σ s * (τ₀ * tauNorm τ V) ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hσ.1 s)
            have hmul : tauNorm τ V * τ s ≤ τ₀ * tauNorm τ V := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hτ_le s) (tauNorm_nonneg hτ_pos V)
            exact pow_le_pow_left₀ (mul_nonneg (tauNorm_nonneg hτ_pos V) (hτ_pos s).le) hmul 2
        _ = (τ₀ * tauNorm τ V) ^ 2 := by rw [← Finset.sum_mul, hσ.2, one_mul]
    have hnn : 0 ≤ τ₀ * tauNorm τ V := mul_nonneg hτ0_nonneg (tauNorm_nonneg hτ_pos V)
    nlinarith [sigmaNorm_nonneg σ V]

end WeightedL2Norm

end Papers.arxiv_2512_08601
