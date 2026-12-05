module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Papers.arxiv_2512_08601.COToMDP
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
# Softmax Decoding and Greedy ε-Approximation Extraction

Formalization of Section 2 (`thm:informal`, `eq:softmax`) and Section 3.3 / Appendix A.1
(`def:epsilon_approx`, `assum:partial_to_feasible`, and `thm:approximation`) of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Softmax decoder transition distribution `softmaxDecoder` (`eq:softmax`, L144–148) via
  `ProbabilityTheory.gibbsPMF`, together with action-probability monotonicity in `Q*(s, a; c)`.
- Weighted-supremum `ε`-approximation `IsTauApprox` (`def:epsilon_approx`, L599–602).
- Assumption 5 (`HasPartialToFeasible`, `assum:partial_to_feasible`, L606–609): every non-dead-end
  word extends to a final equivalence class.
- Greedy policy rollout `policyPath`, `policyActions`, first hitting step `firstHitStep`, and
  Theorem `thm_approximation` (`thm:approximation`, L618–625, App. A.1 L1577–1616).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. Softmax Sequence Generation (`thm:informal`, §2) -/

section SoftmaxDecoder

variable {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)

/-- Softmax decoder transition distribution `h*(a | s; c)` (`eq:softmax`, L144–148) via
`ProbabilityTheory.gibbsPMF` at positive temperature `τ_temp > 0`. -/
@[expose] noncomputable def softmaxDecoder [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M τ_temp : ℝ) (c : C) (s : Quot r) : PMF A :=
  @gibbsPMF A P.fintypeA _ τ_temp (fun a ↦ modifiedReward P r hfin hKH M s a c +
    coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c)

theorem softmaxDecoder_le_iff [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (M : ℝ) {τ_temp : ℝ} (hτ : 0 < τ_temp) (c : C) (s : Quot r) (a b : A) :
    (softmaxDecoder P r hfin hKH M τ_temp c s a).toReal ≤
      (softmaxDecoder P r hfin hKH M τ_temp c s b).toReal ↔
      modifiedReward P r hfin hKH M s a c +
          coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c ≤
        modifiedReward P r hfin hKH M s b c +
          coOptValue P r hfin hKH M ((khSDP P r hKH).step s b) c := by
  let q : A → ℝ := fun x ↦ modifiedReward P r hfin hKH M s x c +
    coOptValue P r hfin hKH M ((khSDP P r hKH).step s x) c
  change (@gibbsPMF A P.fintypeA _ τ_temp q a).toReal ≤
      (@gibbsPMF A P.fintypeA _ τ_temp q b).toReal ↔ q a ≤ q b
  rw [@toReal_gibbsPMF_apply A P.fintypeA _, @toReal_gibbsPMF_apply A P.fintypeA _,
    @gibbsWeight_def A P.fintypeA, @gibbsWeight_def A P.fintypeA]
  have hZ : 0 < ∑ x ∈ @Finset.univ A P.fintypeA, Real.exp (q x / τ_temp) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (@Finset.univ_nonempty A P.fintypeA _)
  rw [div_le_div_iff_of_pos_right hZ, Real.exp_le_exp, div_le_div_iff_of_pos_right hτ]

end SoftmaxDecoder

/-! ### 2. ε-Approximation of `V*` and Greedy Solution Extraction (§3.3, `thm:approximation`) -/

section EpsilonApproximation

/-- `ε`-approximation of `V*` w.r.t. `‖·‖_{τ, ∞}` (`def:epsilon_approx`, L599–602). -/
@[expose] def IsTauApprox {S : Type*} [Fintype S] (τ : S → ℝ) (V VStar : S → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ tauNorm τ (V - VStar) < ε

/-- **Assumption 5 (`assum:partial_to_feasible`, L606–609)**: every string `x ∉ s_∞` extends by
some `u : List A` to a final equivalence class `[x ++ u] ∈ F`. -/
@[expose] def HasPartialToFeasible {C A : Type*} (P : DDP C A) (r : List A → List A → Prop) :
    Prop :=
  ∀ x : List A, x ∉ P.stateInfty → ∃ u : List A, ∃ y ∈ P.feasible, r (x ++ u) y

/-- Policy-induced state trajectory `s_0, s_1, ...` along `π : S → A`. -/
@[expose] def policyPath {S A : Type*} (step : S → A → S) (s0 : S) (π : S → A) : ℕ → S
  | 0 => s0
  | k + 1 => step (policyPath step s0 π k) (π (policyPath step s0 π k))

/-- Policy-induced action prefix `a_1 ⋯ a_k` along `π : S → A`. -/
@[expose] def policyActions {S A : Type*} (step : S → A → S) (s0 : S) (π : S → A) :
    ℕ → List A
  | 0 => []
  | k + 1 => policyActions step s0 π k ++ [π (policyPath step s0 π k)]

theorem policyPath_eq_transStar {C A S : Type*} (M : SDP C A S) (π : S → A) (k : ℕ) :
    policyPath M.step M.s0 π k = M.transStar M.s0 (policyActions M.step M.s0 π k) := by
  induction k with
  | zero => rw [policyPath, policyActions, SDP.transStar_nil]
  | succ k ih =>
    rw [policyPath, policyActions, SDP.transStar_append, SDP.transStar_singleton, ← ih]

theorem policyPath_hits_stateInfty {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)
    [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (π : Quot r → A) :
    ∃ k : ℕ, k ≤ P.depth hfin ∧
      (khSDP P r hKH).step (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π k)
        (π (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π k)) = khStateInfty P r hfin := by
  by_contra hnone
  push Not at hnone
  have hne : ∀ k ≤ P.depth hfin + 1,
      policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π k ≠ khStateInfty P r hfin := by
    intro k hk
    cases k with
    | zero =>
      change Quot.mk r [] ≠ khStateInfty P r hfin
      rw [ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
      exact P.nil_not_mem_stateInfty
    | succ m =>
      exact hnone m (by omega)
  have hlayer : ∀ k ≤ P.depth hfin + 1,
      (khLayer P r hfin hKH hext
          (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π k) : ℕ) = k := by
    intro k hk
    induction k with
    | zero =>
      have h0 : ([] : List A) ∉ P.stateInfty := P.nil_not_mem_stateInfty
      change (khLayer P r hfin hKH hext (Quot.mk r []) : ℕ) = 0
      rw [khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext h0, List.length_nil]
    | succ m ih =>
      have hm_ne := hne m (by omega)
      have hm1_ne := hne (m + 1) hk
      rcases khStep_layer_eq_succ_or_stateInfty P r hfin hKH hext hs_inf hm_ne
          (π (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π m)) with h1 | h2
      · change (khLayer P r hfin hKH hext ((khSDP P r hKH).step
            (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π m)
            (π (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π m))) : ℕ) = m + 1
        rw [h1, ih (by omega)]
      · exact False.elim (hm1_ne h2)
  have hcontra := hlayer (P.depth hfin + 1) le_rfl
  have hlast : khLayer P r hfin hKH hext
      (policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π (P.depth hfin + 1)) =
      Fin.last (P.depth hfin + 1) :=
    Fin.ext (by simp [hcontra])
  exact hne (P.depth hfin + 1) le_rfl
    (((khLayeredStructure P r hfin hKH hext hs_inf).layer_eq_last_iff _).mp hlast)

/-- First index `k` where the greedy sequence `eq:approx_solution` enters `s_∞`:
`λ(s_k, a_{k+1}) = s_∞` (L616). -/
@[expose] noncomputable def firstHitStep {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)
    [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (π : Quot r → A) : ℕ := by
  classical
  exact Nat.find (policyPath_hits_stateInfty P r hfin hKH hs_inf hext π)

private theorem firstHitStep_spec {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)
    [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (π : Quot r → A) :
    let k := firstHitStep P r hfin hKH hs_inf hext π
    let s := policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π
    k ≤ P.depth hfin ∧ (khSDP P r hKH).step (s k) (π (s k)) = khStateInfty P r hfin ∧
      ∀ i ≤ k, s i ≠ khStateInfty P r hfin := by
  classical
  dsimp only [firstHitStep]
  have hspec := Nat.find_spec (policyPath_hits_stateInfty P r hfin hKH hs_inf hext π)
  refine ⟨hspec.1, hspec.2, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    change Quot.mk r [] ≠ khStateInfty P r hfin
    rw [ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
    exact P.nil_not_mem_stateInfty
  | succ m =>
    intro hm
    have hlt : m < Nat.find (policyPath_hits_stateInfty P r hfin hKH hs_inf hext π) := by omega
    have hmin := Nat.find_min (policyPath_hits_stateInfty P r hfin hKH hs_inf hext π) hlt
    push Not at hmin
    exact hmin (by omega) hm

/-- **Theorem `thm:approximation` (L618–625, Appendix A.1 L1577–1616)**:
For `M` large enough that feasible completion beats `-M` and `ε > 0` sufficiently small, any
greedy policy `π` with respect to an `ε`-approximation `V ∈ V_S^0` of `V*` extracts a feasible
solution `y = a_1 ⋯ a_k ∈ Π` satisfying `max_{x ∈ Π} g(x; c) ≤ 2 ε τ₀ (d_Π + 1) + g(y; c)`. -/
theorem thm_approximation {C A : Type*} (P : DDP C A) (r : List A → List A → Prop) [Nonempty A]
    (hfin : P.IsFinite) (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (hpart : HasPartialToFeasible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (M : ℝ) (c : C)
    (hM_co : ∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c)
    (hM_feas : ∀ s ≠ khStateInfty P r hfin, s ∉ (khSDP P r hKH).final → ∀ a' : A,
      (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
      0 < M + modifiedReward P r hfin hKH M s a' c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c)
    {τ_seq : Fin (P.depth hfin + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq) :
    ∃ eps0 > (0 : ℝ), ∀ (V : Quot r → ℝ) (ε : ℝ) (π : Quot r → A),
      V (khStateInfty P r hfin) = 0 →
      @IsTauApprox (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
        (tauFn (khLayer P r hfin hKH hext) τ_seq) V (fun s ↦ coOptValue P r hfin hKH M s c) ε →
      ε ≤ eps0 →
      @IsGreedyPolicy (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
        (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V π →
      let k := firstHitStep P r hfin hKH hs_inf hext π
      let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
      y ∈ P.feasible ∧ P.optVal hfin c ≤ 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c := by
  classical
  let τ : Quot r → ℝ := tauFn (khLayer P r hfin hKH hext) τ_seq
  have hτ_pos : ∀ s, 0 < τ s := tauFn_pos (khLayer P r hfin hKH hext) hτ
  let univSA : Finset (Quot r × A) :=
    @Finset.univ (Quot r × A) (@instFintypeProd _ _ (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA)
  let goodPairs := univSA.filter fun p : Quot r × A ↦
    p.1 ≠ khStateInfty P r hfin ∧ p.1 ∉ (khSDP P r hKH).final ∧
      (khSDP P r hKH).step p.1 p.2 ≠ khStateInfty P r hfin
  let margin : Quot r × A → ℝ := fun p ↦
    (M + modifiedReward P r hfin hKH M p.1 p.2 c +
      coOptValue P r hfin hKH M ((khSDP P r hKH).step p.1 p.2) c) /
        τ ((khSDP P r hKH).step p.1 p.2)
  let eps0 : ℝ := if hgp : goodPairs.Nonempty then
    (goodPairs.inf' hgp margin) / 2 else 1
  have heps0_pos : 0 < eps0 := by
    by_cases hgp : goodPairs.Nonempty
    · simp only [eps0, hgp, ↓reduceDIte]
      have hpos : 0 < goodPairs.inf' hgp margin := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        simp only [goodPairs, Finset.mem_filter] at hp
        exact div_pos (hM_feas p.1 hp.2.1 hp.2.2.1 p.2 hp.2.2.2) (hτ_pos _)
      linarith
    · simp [eps0, hgp]
  refine ⟨eps0, heps0_pos, fun V ε π hV0 ⟨hε_pos, happrox⟩ _hε_le hgreedy ↦ ?_⟩
  dsimp only
  set k := firstHitStep P r hfin hKH hs_inf hext π
  set s := policyPath (khSDP P r hKH).step (khSDP P r hKH).s0 π
  set y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
  obtain ⟨hk_le, hhit, hne_le⟩ := firstHitStep_spec P r hfin hKH hs_inf hext π
  have hsk_ne : s k ≠ khStateInfty P r hfin := hne_le k le_rfl
  have hsk_final : s k ∈ (khSDP P r hKH).final := by
    by_contra hnf
    obtain ⟨x, hx_eq⟩ := Quot.exists_rep (s k)
    have hx_ni : x ∉ P.stateInfty := by
      intro hx
      apply hsk_ne
      rw [← hx_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
      exact hx
    obtain ⟨u, z, hz_fea, hrel⟩ := hpart x hx_ni
    cases hu : u with
    | nil =>
      rw [hu, List.append_nil] at hrel
      apply hnf
      rw [← hx_eq, Quot.sound hrel, ← khSDP_transStar_s0]
      exact ((khSDP_represents P r hKH h_nil).1 z).mp hz_fea
    | cons a' u' =>
      rw [hu] at hrel
      have hs'_ne : (khSDP P r hKH).step (s k) a' ≠ khStateInfty P r hfin := by
        rw [← hx_eq, khSDP_step_mk, ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
        intro hinf
        have hinf2 : (x ++ [a']) ++ u' ∈ P.stateInfty := P.append_mem_stateInfty hinf u'
        have hrel2 : P.simPi (x ++ (a' :: u')) z := hKH.1.2.2 _ _ hrel
        have hz_inf : z ∈ P.stateInfty :=
          (P.simPi_mem_stateInfty_iff hrel2).mp (by simpa [List.append_assoc] using hinf2)
        exact P.not_mem_stateInfty_of_mem hz_fea hz_inf
      have hmax := (@isGreedyPolicy_iff_forall (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1)
          P.fintypeA _ (detTrans (khSDP P r hKH).step)
          (fun st a ↦ modifiedReward P r hfin hKH M st a c) 1 V π).mp hgreedy (s k) a'
      rw [@detBellmanActionVal_eq (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1),
        @detBellmanActionVal_eq (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1)] at hmax
      rw [modifiedReward_of_not_final_hit P r hfin hKH M hnf hsk_ne hhit c,
        hhit, hV0, add_zero] at hmax
      have hs'_err : |V ((khSDP P r hKH).step (s k) a') -
            coOptValue P r hfin hKH M ((khSDP P r hKH).step (s k) a') c| <
          ε * τ ((khSDP P r hKH).step (s k) a') := by
        have hb := @abs_apply_le_tauNorm_mul (Quot r) (@Fintype.ofFinite _ hKH.1.2.1) τ hτ_pos
          (V - fun st ↦ coOptValue P r hfin hKH M st c) ((khSDP P r hKH).step (s k) a')
        rw [Pi.sub_apply] at hb
        exact hb.trans_lt (mul_lt_mul_of_pos_right happrox (hτ_pos _))
      have hV_gt : coOptValue P r hfin hKH M ((khSDP P r hKH).step (s k) a') c -
            ε * τ ((khSDP P r hKH).step (s k) a') < V ((khSDP P r hKH).step (s k) a') := by
        linarith [(abs_sub_lt_iff.mp hs'_err).2]
      have hmem_gp : (s k, a') ∈ goodPairs := by
        refine Finset.mem_filter.mpr ⟨?_, hsk_ne, hnf, hs'_ne⟩
        exact @Finset.mem_univ (Quot r × A)
          (@instFintypeProd _ _ (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA) (s k, a')
      have hgp_ne : goodPairs.Nonempty := ⟨(s k, a'), hmem_gp⟩
      have hle_margin : 2 * eps0 ≤ margin (s k, a') := by
        simp only [eps0, hgp_ne, ↓reduceDIte]
        have hinf_le := Finset.inf'_le margin hmem_gp
        linarith
      have hε_lt_margin : ε < margin (s k, a') := by linarith
      dsimp only [margin] at hε_lt_margin
      rw [lt_div_iff₀ (hτ_pos _)] at hε_lt_margin
      linarith
  have hy_fea : y ∈ P.feasible := by
    rw [(khSDP_represents P r hKH h_nil).1]
    have htrans : (khSDP P r hKH).transStar (khSDP P r hKH).s0 y = s k :=
      (policyPath_eq_transStar (khSDP P r hKH) π k).symm
    rw [htrans]
    exact hsk_final
  refine ⟨hy_fea, ?_⟩
  have hstep_gap : ∀ i ≤ k,
      coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c -
          modifiedReward P r hfin hKH M (s i) (π (s i)) c ≤
        2 * ε * τ_seq 0 := by
    intro i hi
    have hsi_ne : s i ≠ khStateInfty P r hfin := hne_le i hi
    have hfe := prop_VStar_functional_equations P r hfin hKH hs_inf hext M c (s i)
    rw [ite_eq_right hsi_ne] at hfe
    obtain ⟨a_star, -, ha_star⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty A P.fintypeA _)
      (fun a ↦ modifiedReward P r hfin hKH M (s i) a c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step (s i) a) c)
    have hVStar_si : coOptValue P r hfin hKH M (s i) c =
        modifiedReward P r hfin hKH M (s i) a_star c +
          coOptValue P r hfin hKH M ((khSDP P r hKH).step (s i) a_star) c := by
      rw [hfe, ha_star]
    have hgreedy_i := (@isGreedyPolicy_iff_forall (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1)
        P.fintypeA _ (detTrans (khSDP P r hKH).step)
        (fun st a ↦ modifiedReward P r hfin hKH M st a c) 1 V π).mp hgreedy (s i) a_star
    rw [@detBellmanActionVal_eq (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1),
      @detBellmanActionVal_eq (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1)] at hgreedy_i
    have herr : ∀ u : Quot r,
        |V u - coOptValue P r hfin hKH M u c| ≤ ε * τ_seq 0 := fun u ↦ by
      have hb := @abs_apply_le_tauNorm_mul (Quot r) (@Fintype.ofFinite _ hKH.1.2.1) τ hτ_pos
        (V - fun st ↦ coOptValue P r hfin hKH M st c) u
      rw [Pi.sub_apply] at hb
      have h1 : @tauNorm (Quot r) (@Fintype.ofFinite _ hKH.1.2.1) τ
          (V - fun st ↦ coOptValue P r hfin hKH M st c) * τ u ≤ ε * τ u :=
        mul_le_mul_of_nonneg_right happrox.le (hτ_pos u).le
      have h2 : ε * τ u ≤ ε * τ_seq 0 :=
        mul_le_mul_of_nonneg_left (tauFn_le_tau0 (khLayer P r hfin hKH hext) hτ u) hε_pos.le
      exact hb.trans (h1.trans h2)
    have h1 := (abs_le.mp (herr (s (i + 1)))).2
    have h2 := (abs_le.mp (herr ((khSDP P r hKH).step (s i) a_star))).1
    have hs_succ : s (i + 1) = (khSDP P r hKH).step (s i) (π (s i)) := rfl
    rw [hs_succ] at h1 ⊢
    linarith
  have hsum_le : ∑ i ∈ Finset.range (k + 1),
      (coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c -
        modifiedReward P r hfin hKH M (s i) (π (s i)) c) ≤
      (k + 1 : ℝ) * (2 * ε * τ_seq 0) := by
    calc
      ∑ i ∈ Finset.range (k + 1),
          (coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c -
            modifiedReward P r hfin hKH M (s i) (π (s i)) c)
        ≤ ∑ _i ∈ Finset.range (k + 1), (2 * ε * τ_seq 0) :=
          Finset.sum_le_sum fun i hi ↦ hstep_gap i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (k + 1 : ℝ) * (2 * ε * τ_seq 0) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have htel : ∑ i ∈ Finset.range (k + 1),
      (coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c) =
      coOptValue P r hfin hKH M (s 0) c - coOptValue P r hfin hKH M (s (k + 1)) c := by
    induction k + 1 with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]; ring
  have hrew_sum : ∑ i ∈ Finset.range (k + 1), modifiedReward P r hfin hKH M (s i) (π (s i)) c =
      P.obj y c := by
    have hprefix : ∀ m ≤ k,
        ∑ i ∈ Finset.range m, modifiedReward P r hfin hKH M (s i) (π (s i)) c =
          (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0
            (policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π m) c := by
      intro m hm
      induction m with
      | zero => simp [policyActions]
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm (by omega)]
        simp only [policyActions]
        rw [SDP.rewardStar_append_singleton, ← policyPath_eq_transStar (khSDP P r hKH) π m]
        have hstep_ne : (khSDP P r hKH).step (s m) (π (s m)) ≠ khStateInfty P r hfin :=
          hne_le (m + 1) hm
        rw [modifiedReward_eq_khIncrReward_of_step_ne P r hfin hKH M hstep_ne c]
        rfl
    rw [Finset.sum_range_succ, hprefix k le_rfl]
    change (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 y c +
        modifiedReward P r hfin hKH M (s k) (π (s k)) c = P.obj y c
    rw [modifiedReward_eq_khIncrReward_of_final P r hfin hKH M hsk_final (π (s k)) c]
    have htrans_y : (khSDP P r hKH).transStar (khSDP P r hKH).s0 y = s k :=
      (policyPath_eq_transStar (khSDP P r hKH) π k).symm
    have hy_inf : y ++ [π (s k)] ∈ P.stateInfty := by
      rw [← eq_khStateInfty_iff P r hfin hKH hs_inf, ← khSDP_transStar_s0, SDP.transStar_append,
        SDP.transStar_singleton, htrans_y]
      exact hhit
    have hsk_eq : s k = Quot.mk r y := by rw [← htrans_y, khSDP_transStar_s0]
    have hzero : khIncrReward P r hKH (s k) (π (s k)) c = 0 := by
      calc
        khIncrReward P r hKH (s k) (π (s k)) c = khIncrReward P r hKH (Quot.mk r y) (π (s k)) c :=
          by congr 1
        _ = 0 := khIncrReward_eq_zero_of_mem_stateInfty P r hKH (π (s k)) hy_inf c
    rw [hzero, add_zero, ← (khSDP_represents P r hKH h_nil).2 y hy_fea c]
  have hsplit : ∑ i ∈ Finset.range (k + 1),
      (coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c -
        modifiedReward P r hfin hKH M (s i) (π (s i)) c) =
      (∑ i ∈ Finset.range (k + 1),
        (coOptValue P r hfin hKH M (s i) c - coOptValue P r hfin hKH M (s (i + 1)) c)) -
      ∑ i ∈ Finset.range (k + 1), modifiedReward P r hfin hKH M (s i) (π (s i)) c := by
    simp only [Finset.sum_sub_distrib]
  have hsk1 : s (k + 1) = khStateInfty P r hfin := hhit
  have hs0_co : coOptValue P r hfin hKH M (s 0) c = P.optVal hfin c :=
    prop_VStar_co_problem P r hfin hKH hs_inf hext h_nil M c hM_co
  have hsk1_co : coOptValue P r hfin hKH M (s (k + 1)) c = 0 := by
    rw [hsk1]; exact coOptValue_stateInfty P r hfin hKH hs_inf hext M c
  have hk_cast : (k + 1 : ℝ) ≤ (P.depth hfin + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk_le
  have hmul_le : (k + 1 : ℝ) * (2 * ε * τ_seq 0) ≤
      2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) := by
    have hnonneg : 0 ≤ 2 * ε * τ_seq 0 := mul_nonneg (mul_nonneg zero_le_two hε_pos.le)
      (hτ.pos 0).le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hk_cast hnonneg
  rw [hsplit, htel, hrew_sum, hs0_co, hsk1_co, sub_zero] at hsum_le
  linarith

/-- Existence of a maximum-likelihood greedy policy maximizing `softmaxDecoder` at each state. -/
theorem exists_greedy_softmaxDecoder_policy {C A : Type*} (P : DDP C A)
    (r : List A → List A → Prop) [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (M τ_temp : ℝ) (c : C) :
    ∃ π : Quot r → A, ∀ s : Quot r, ∀ a : A,
      (softmaxDecoder P r hfin hKH M τ_temp c s a).toReal ≤
        (softmaxDecoder P r hfin hKH M τ_temp c s (π s)).toReal := by
  have hne : (@Finset.univ A P.fintypeA).Nonempty := @Finset.univ_nonempty A P.fintypeA _
  have hs : ∀ s : Quot r, ∃ a_star : A, ∀ a : A,
      (softmaxDecoder P r hfin hKH M τ_temp c s a).toReal ≤
        (softmaxDecoder P r hfin hKH M τ_temp c s a_star).toReal := fun s ↦ by
    obtain ⟨a_star, _, ha⟩ := Finset.exists_mem_eq_sup' hne
      (fun a ↦ (softmaxDecoder P r hfin hKH M τ_temp c s a).toReal)
    exact ⟨a_star, fun a ↦
      (Finset.le_sup' (fun b ↦ (softmaxDecoder P r hfin hKH M τ_temp c s b).toReal)
        (@Finset.mem_univ A P.fintypeA a)).trans_eq ha⟩
  exact ⟨fun s ↦ Classical.choose (hs s), fun s ↦ Classical.choose_spec (hs s)⟩

/-- **Theorem `thm:informal` (§2, L136–152)**: there exist an optimal state-value function
`V* = coOptValue ... c` and immediate reward `r* = modifiedReward ... c` factoring through
`A* / ~` such that width-1 Beam Search (maximum-likelihood decoding of `softmaxDecoder` at any
temperature `τ_temp > 0`) produces a feasible solution `y ∈ Π` achieving the exact global
optimum `g(y; c) = max_{x ∈ Π} g(x; c)`. -/
theorem thm_informal_beam_search_optimal {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)
    [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (hpart : HasPartialToFeasible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) (M : ℝ) (c : C)
    (hM_co : ∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c)
    (hM_feas : ∀ s ≠ khStateInfty P r hfin, s ∉ (khSDP P r hKH).final → ∀ a' : A,
      (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
      0 < M + modifiedReward P r hfin hKH M s a' c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c)
    {τ_temp : ℝ} (hτ_temp : 0 < τ_temp) :
    ∃ (VStar : Quot r → ℝ) (rStar : Quot r → A → ℝ),
      VStar = (fun s ↦ coOptValue P r hfin hKH M s c) ∧
      rStar = (fun s a ↦ modifiedReward P r hfin hKH M s a c) ∧
      ∀ π : Quot r → A,
        (∀ s : Quot r, ∀ a : A,
          (softmaxDecoder P r hfin hKH M τ_temp c s a).toReal ≤
            (softmaxDecoder P r hfin hKH M τ_temp c s (π s)).toReal) →
        let k := firstHitStep P r hfin hKH hs_inf hext π
        let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
        y ∈ P.feasible ∧ P.obj y c = P.optVal hfin c := by
  refine ⟨fun s ↦ coOptValue P r hfin hKH M s c, fun s a ↦ modifiedReward P r hfin hKH M s a c,
    rfl, rfl, fun π hml ↦ ?_⟩
  let VStar : Quot r → ℝ := fun s ↦ coOptValue P r hfin hKH M s c
  let τ_seq : Fin (P.depth hfin + 2) → ℝ := fun _ ↦ 1
  have hτ_seq : IsValidWeightSeq τ_seq := ⟨by norm_num [τ_seq], fun _ _ _ ↦ le_rfl⟩
  let _ : Fintype (Quot r) := @Fintype.ofFinite _ hKH.1.2.1
  let _ : Fintype A := P.fintypeA
  have hV0 : VStar (khStateInfty P r hfin) = 0 := coOptValue_stateInfty P r hfin hKH hs_inf hext M c
  have hgreedy : IsGreedyPolicy (detTrans (khSDP P r hKH).step)
      (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 VStar π := by
    rw [isGreedyPolicy_iff_forall]
    intro s a'
    rw [detBellmanActionVal_eq, detBellmanActionVal_eq]
    exact (softmaxDecoder_le_iff P r hfin hKH M hτ_temp c s a' (π s)).mp (hml s a')
  obtain ⟨eps0, heps0, happrox⟩ := thm_approximation P r hfin hKH hs_inf hext hpart h_nil M c
    hM_co hM_feas hτ_seq
  have hzero_norm : tauNorm (tauFn (khLayer P r hfin hKH hext) τ_seq) (VStar - VStar) = 0 := by
    rw [sub_self]
    exact (tauNorm_eq_zero_iff (tauFn_pos (khLayer P r hfin hKH hext) hτ_seq) 0).mpr rfl
  have hmain := happrox VStar eps0 π hV0
    ⟨heps0, by change tauNorm _ (VStar - VStar) < eps0; rw [hzero_norm]; exact heps0⟩
    le_rfl hgreedy
  refine ⟨hmain.1, le_antisymm (P.obj_le_optVal hfin hmain.1 c) ?_⟩
  by_contra hlt
  push Not at hlt
  have hgap : 0 < P.optVal hfin c - P.obj
      (policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π
        (firstHitStep P r hfin hKH hs_inf hext π)) c := sub_pos.mpr hlt
  let D : ℝ := 2 * (P.depth hfin + 1 : ℝ)
  have hD : 0 < D := by positivity
  let ε : ℝ := min eps0 ((P.optVal hfin c - P.obj
      (policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π
        (firstHitStep P r hfin hKH hs_inf hext π)) c) / (2 * D))
  have hε_pos : 0 < ε := lt_min heps0 (div_pos hgap (by positivity))
  have hε_bound := (happrox VStar ε π hV0
    ⟨hε_pos, by change tauNorm _ (VStar - VStar) < ε; rw [hzero_norm]; exact hε_pos⟩
    (min_le_left _ _) hgreedy).2
  have hε_small : 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) <
      P.optVal hfin c - P.obj (policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π
        (firstHitStep P r hfin hKH hs_inf hext π)) c := by
    have h1 : ε ≤ (P.optVal hfin c - P.obj (policyActions (khSDP P r hKH).step
        (khSDP P r hKH).s0 π (firstHitStep P r hfin hKH hs_inf hext π)) c) / (2 * D) :=
      min_le_right _ _
    have hτ1 : τ_seq 0 = 1 := rfl
    rw [hτ1, mul_one]
    have hmul : 2 * ε * (P.depth hfin + 1 : ℝ) = D * ε := by dsimp only [D]; ring
    rw [hmul]
    calc
      D * ε ≤ D * ((P.optVal hfin c - P.obj (policyActions (khSDP P r hKH).step
          (khSDP P r hKH).s0 π (firstHitStep P r hfin hKH hs_inf hext π)) c) / (2 * D)) :=
            mul_le_mul_of_nonneg_left h1 hD.le
      _ = (P.optVal hfin c - P.obj (policyActions (khSDP P r hKH).step
          (khSDP P r hKH).s0 π (firstHitStep P r hfin hKH hs_inf hext π)) c) / 2 := by
            field_simp [hD.ne']
      _ < P.optVal hfin c - P.obj (policyActions (khSDP P r hKH).step
          (khSDP P r hKH).s0 π (firstHitStep P r hfin hKH hs_inf hext π)) c := half_lt_self hgap
  linarith

end EpsilonApproximation

end Papers.arxiv_2512_08601
