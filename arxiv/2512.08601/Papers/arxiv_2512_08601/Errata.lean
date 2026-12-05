module

public import Papers.arxiv_2512_08601.SAACoveringBound
public import Papers.arxiv_2512_08601.SPPExample
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
# Concrete Counterexamples for Source Discrepancies 1–6 (`arXiv:2512.08601v1`)

Explicit counterexamples on genuine carriers satisfying all standing and local assumptions of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`, `ArXivMain.tex`), formalized under
standard Lean axioms and paired with repaired results in earlier modules:

1. **Erratum 1 (`thm:KH` & `prop:V^*_co_problem`, `L231, L248–258, L274`)**: missing empty-word
   normalization `[] ∈ Π → ∀ c, g [] c = 0` under `k ≡ 0` (`ddpNilOne`).
2. **Erratum 2 (`sec:SPP`, `L738`)**: guard `l < d - 1` omits `l = d - 1` (`s_{(1,1)} → s_{(2,1)}`).
3. **Erratum 3 (`prop:V^*_bound`, `L826, L1731`)**: (3a) missing `|·|` in `R = max_{s, a} r(s, a)`;
   (3b) false operator `ℓ₂`-norm equality `‖P_*^k‖_2 = ‖P_*‖_2^k = 1`.
4. **Erratum 4 (`sec:pvi_experiments`, `L1009–1013`)**: unconstrained `Φ†_σ V` fails `θ 0 = 1`.
5. **Erratum 5 (`lem:Vtheta_state_bound`, `rem:fvi_consts`, `L1328, L1333, L2121`)**: missing `+ 1`
   on `γ / (1 - γ)` in `‖Ṽ* - V*‖_{τ, ∞}` and state bounds.
6. **Erratum 6 (`thm:fvi`, `coro:fvi`, `L1295–1300, L1349`)**: (6a) PGD stepsize `1 / κ_t^*` vs
   `1 / L_∇`; (6b) initial error radius `ρ` vs `2 ρ`; (6c) odd-`T` off-by-one in `coro:fvi`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2512_08601

private lemma sup'_unit (f : Unit → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = f () :=
  le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by cases a; rfl) (Finset.le_sup' f (Finset.mem_univ ()))

private lemma sup'_fin1 {α : Type*} [LinearOrder α] (f : Fin 1 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = f 0 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; rfl)
    (Finset.le_sup' f (Finset.mem_univ 0))

/-! ### Erratum 1: Empty-Word Normalization in `thm:KH` and `prop:V^*_co_problem` -/

section Erratum1

/-- Valid finite DDP with `feasible = {[]}` and nonzero empty-word objective `obj [] () = 1`. -/
def ddpNilOne : DDP Unit Unit where
  fintypeA := inferInstance
  feasible := {[]}
  feasible_nonempty := ⟨[], rfl⟩
  obj _ _ := 1

theorem ddpNilOne_isFinite : ddpNilOne.IsFinite := by
  rw [DDP.isFinite_def]; exact Set.finite_singleton []

theorem ddpNilOne_optVal : ddpNilOne.optVal ddpNilOne_isFinite () = 1 :=
  le_antisymm (let ⟨_, _, hx⟩ := ddpNilOne.exists_optVal_mem ddpNilOne_isFinite (); hx ▸ le_rfl)
    (ddpNilOne.obj_le_optVal ddpNilOne_isFinite (rfl : [] ∈ ddpNilOne.feasible) ())

theorem ddpNilOne_isKHCompatible : IsKHCompatible ddpNilOne ddpNilOne.simPi :=
  ⟨⟨ddpNilOne.isRightCongruence_simPi, ddpNilOne.hasFiniteRank_simPi ddpNilOne_isFinite,
    fun _ _ h ↦ h⟩, fun _ _ _ _ _ _ _ _ ↦ by simp [ddpNilOne]⟩

theorem ddpNilOne_preservesStateInfty : PreservesStateInfty ddpNilOne ddpNilOne.simPi := by
  intro x hx y hy; rw [DDP.mem_stateInfty_iff] at hx hy; rw [DDP.simPi_iff_forall]
  exact fun w ↦ iff_of_false (fun hw ↦ hx ⟨w, hw⟩) (fun hw ↦ hy ⟨w, hw⟩)

theorem ddpNilOne_hasBoundedObjectiveExtension :
    HasBoundedObjectiveExtension ddpNilOne ddpNilOne_isFinite := by
  intro x hx; have hx0 : x = [] := hx; subst hx0
  have hdep : ddpNilOne.depth ddpNilOne_isFinite = 0 := le_antisymm (by
    obtain ⟨y, hy, hly⟩ := ddpNilOne.exists_mem_length_eq_depth ddpNilOne_isFinite
    have hy0 : y = [] := hy; subst hy0; simpa using hly.symm) (Nat.zero_le _)
  exact ⟨[], hx, by simp [hdep], fun _ ↦ le_rfl⟩

theorem ddpNilOne_hasPartialToFeasible : HasPartialToFeasible ddpNilOne ddpNilOne.simPi := by
  intro x hx; rw [DDP.mem_stateInfty_iff, not_not] at hx; obtain ⟨w, hw⟩ := hx
  exact ⟨w, x ++ w, hw, (ddpNilOne.isRightCongruence_simPi.1.1 (x ++ w))⟩

/-- **Erratum 1 Counterexample (`thm:KH` & `prop:V^*_co_problem`, `L231, L248–258, L274`)**:
`ddpNilOne` satisfies all structural Karp–Held hypotheses, yet `[] ∈ feasible` with
`obj [] () = 1 ≠ 0` implies: (a) no additive SDP represents `ddpNilOne`, (b) `khSDP` fails
`Represents`, and (c) `coOptValue` at `s0` is `0 ≠ 1 = optVal` for every penalty `M : ℝ`. -/
theorem erratum1_kh_and_coOptValue_counterexample :
    let P := ddpNilOne; let r := ddpNilOne.simPi
    let hfin := ddpNilOne_isFinite; let hKH := ddpNilOne_isKHCompatible
    IsKHCompatible P r ∧ PreservesStateInfty P r ∧ HasBoundedObjectiveExtension P hfin ∧
      HasPartialToFeasible P r ∧
      (¬ ∃ (S : Type) (M : SDP Unit Unit S) (ι : S → Unit → Unit → ℝ),
        M.IsAdditive ι ∧ M.Represents P) ∧ ¬ (khSDP P r hKH).Represents P ∧
      ∀ M : ℝ, coOptValue P r hfin hKH M (khSDP P r hKH).s0 () = 0 ∧
        P.optVal hfin () = 1 ∧
        coOptValue P r hfin hKH M (khSDP P r hKH).s0 () ≠ P.optVal hfin () := by
  intro P r hfin hKH
  refine ⟨hKH, ddpNilOne_preservesStateInfty, ddpNilOne_hasBoundedObjectiveExtension,
    ddpNilOne_hasPartialToFeasible, ?_, ?_, fun M ↦ ?_⟩
  · rintro ⟨S, M, ι, hadd, hrep⟩
    have hnil := (kh_conditions_of_represents M hadd hrep).2 (rfl : [] ∈ P.feasible) ()
    change (1 : ℝ) = 0 at hnil; norm_num at hnil
  · intro hrep
    have hobj := hrep.2 [] (rfl : [] ∈ P.feasible) ()
    rw [SDP.rewardStar_nil] at hobj; change (1 : ℝ) = 0 at hobj; norm_num at hobj
  · have hinf1 : [()] ∈ P.stateInfty := by rw [DDP.mem_stateInfty_iff]; rintro ⟨w, hw⟩; cases hw
    have hs0_ne : (khSDP P r hKH).s0 ≠ khStateInfty P r hfin := by
      change Quot.mk r [] ≠ khStateInfty P r hfin
      rw [ne_eq, eq_khStateInfty_iff P r hfin hKH ddpNilOne_preservesStateInfty]
      exact P.nil_not_mem_stateInfty
    have hs0_fin : (khSDP P r hKH).s0 ∈ (khSDP P r hKH).final := ⟨[], (rfl : [] ∈ P.feasible), rfl⟩
    have hstep_inf : (khSDP P r hKH).step (khSDP P r hKH).s0 () = khStateInfty P r hfin := by
      change (khSDP P r hKH).step (Quot.mk r []) () = khStateInfty P r hfin
      rw [khSDP_step_mk, eq_khStateInfty_iff P r hfin hKH ddpNilOne_preservesStateInfty]
      simpa using hinf1
    have hmod0 : modifiedReward P r hfin hKH M (khSDP P r hKH).s0 () () = 0 := by
      rw [modifiedReward_eq_khIncrReward_of_final P r hfin hKH M hs0_fin () ()]
      exact khIncrReward_eq_zero_of_mem_stateInfty P r hKH () (by simpa using hinf1) ()
    have hfe := prop_VStar_functional_equations P r hfin hKH ddpNilOne_preservesStateInfty
      ddpNilOne_hasBoundedObjectiveExtension M () (khSDP P r hKH).s0
    rw [ite_eq_right hs0_ne] at hfe
    have hco : coOptValue P r hfin hKH M (khSDP P r hKH).s0 () = 0 := by
      rw [hfe]
      refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_)
        ((Finset.le_sup' _ (Finset.mem_univ ())).trans_eq' ?_)
      · cases a
        rw [hmod0, hstep_inf, coOptValue_stateInfty P r hfin hKH ddpNilOne_preservesStateInfty
          ddpNilOne_hasBoundedObjectiveExtension M (), add_zero]
      · rw [hmod0, hstep_inf, coOptValue_stateInfty P r hfin hKH ddpNilOne_preservesStateInfty
          ddpNilOne_hasBoundedObjectiveExtension M (), add_zero]
    exact ⟨hco, ddpNilOne_optVal, by rw [hco, ddpNilOne_optVal]; norm_num⟩

end Erratum1

/-! ### Erratum 2: SPP Transition Side Condition `l < d - 1` vs `l < d` (`sec:SPP`, `L738`) -/

section Erratum2

/-- **Erratum 2 Counterexample (`sec:SPP`, `L738`)**: on `sppDDP (Fin 4) 0 3 hv` (`d = 3`, Fig. 4
`L767`), at `x = [1]` (`s_{(1, 1)}`, so `l = 2 = d - 1`), the paper's `l < d - 1` guard fails while
the true Karp–Held transition reaches `Quot.mk _ [0, 1] = s_{(2, 1)} ≠ s_∞`. -/
theorem erratum2_spp_transition_guard_counterexample :
    let hv : (0 : Fin 4) ≠ 3 := by decide
    let P := sppDDP (Fin 4) 0 3 hv; let r := sppRel (3 : Fin 4) 3
    let hfin := sppDDP_isFinite (Fin 4) 0 3 hv; let hKH := sppRel_isKHCompatible (0 : Fin 4) 3 hv
    let x : List (Fin 4) := [1]; let l : ℕ := x.length + 1
    P.depth hfin = 3 ∧ l = 2 ∧ ¬ (l < P.depth hfin - 1) ∧ l < P.depth hfin ∧
      (khSDP P r hKH).step (Quot.mk r x) 1 = Quot.mk r [(0 : Fin 4), 1] ∧
      (khSDP P r hKH).step (Quot.mk r x) 1 ≠ khStateInfty P r hfin := by
  intro hv P r hfin hKH x l
  have hdep : P.depth hfin = 3 := by simpa [P, hfin] using sppDDP_depth (Fin 4) 0 3 hv
  have hstep : (khSDP P r hKH).step (Quot.mk r x) 1 = Quot.mk r [(0 : Fin 4), 1] :=
    spp_khStep_lt (0 : Fin 4) 3 hv (by decide) 1 (by decide) (by decide)
  have hne : (khSDP P r hKH).step (Quot.mk r x) 1 ≠ khStateInfty P r hfin := by
    rw [hstep, ne_eq,
      eq_khStateInfty_iff P r hfin hKH (sppRel_preservesStateInfty (0 : Fin 4) 3 hv),
      sppDDP_mem_stateInfty_iff]; decide
  exact ⟨hdep, by decide, by rw [hdep]; decide, by rw [hdep]; decide, hstep, hne⟩

end Erratum2

/-! ### Erratum 3: Un-Absoluted `R` and False Operator `ℓ₂`-Norm in `prop:V^*_bound` -/

section Erratum3

/-- Deterministic 2-state transition kernel `0 ↦ 1, 1 ↦ 1` on `Fin 2`. -/
noncomputable def twoStateDetTrans : Fin 2 → Unit → PMF (Fin 2) := fun _ _ ↦ PMF.pure 1

/-- Negative transient reward `r(0, ()) = -2`, absorbing reward `r(1, ()) = 0`. -/
def negRewardFn : Fin 2 → Unit → ℝ := ![fun _ ↦ -2, fun _ ↦ 0]

/-- Layered structure on `Fin 2` with `d = 0`, `layer 0 = 0`, `layer 1 = 1 = s_∞`. -/
def twoStateLayer : LayeredStructure twoStateDetTrans (1 : Fin 2) 0 where
  layer := ![0, 1]
  layer_eq_last_iff s := by fin_cases s <;> decide
  step_strict_layer s a s' hs hpos := by
    have hs0 : s = 0 := by fin_cases s <;> simp_all
    have hs'1 : s' = 1 := by
      by_contra hne
      have h0 : (twoStateDetTrans s a s').toReal = 0 := by
        rw [twoStateDetTrans, PMF.pure_apply]; split_ifs with h
        · exact False.elim (hne h)
        · simp
      linarith
    subst hs0 hs'1; decide

/-- Decreasing weight sequence `τ_seq = ![2, 1]` on `Fin 2`. -/
def twoStateTauSeq : Fin 2 → ℝ := ![2, 1]

theorem negReward_isAbsorbingState :
    IsAbsorbingState twoStateDetTrans negRewardFn (1 : Fin 2) := fun _ ↦
  ⟨rfl, by simp [negRewardFn]⟩

theorem twoStateLayer_isLevelStepped : IsLevelStepped twoStateLayer := by
  intro s a s' _ hpos; refine Or.inr ?_; by_contra hne
  have h0 : (twoStateDetTrans s a s').toReal = 0 := by
    rw [twoStateDetTrans, PMF.pure_apply]; split_ifs with h
    · exact False.elim (hne h)
    · simp
  linarith

private lemma fin2_tauSeq_valid {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    IsValidWeightSeq ![a, b] :=
  ⟨by simpa [Fin.last] using hb, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma fin2_tauSeq_strictAnti {a b : ℝ} (hab : b < a) : StrictAnti ![a, b] :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

theorem twoStateTauSeq_isValid : IsValidWeightSeq twoStateTauSeq :=
  fin2_tauSeq_valid (by norm_num) (by norm_num)

theorem twoStateTauSeq_strictAnti : StrictAnti twoStateTauSeq :=
  fin2_tauSeq_strictAnti (by norm_num)

private lemma twoState_modulusTau : modulusTau twoStateTauSeq = 1 / 2 := by
  rw [modulusTau_def, sup'_fin1]; norm_num [twoStateTauSeq]

private lemma twoState_layerGirth : layerGirth twoStateLayer.layer = 1 := by
  rw [layerGirth_def, sup'_fin1, Fin.castSucc_zero]
  have hf : (Finset.univ.filter fun s : Fin 2 ↦ twoStateLayer.layer s = 0) = {0} := by
    ext s; fin_cases s <;> decide
  rw [hf, Finset.card_singleton]

private lemma twoState_bellman_eq (r : Fin 2 → Unit → ℝ) (V : Fin 2 → ℝ) :
    undiscBellman twoStateDetTrans r V = ![r 0 () + V 1, r 1 () + V 1] := by
  ext s; rw [undiscBellman_apply, sup'_unit, Fin.sum_univ_two]
  fin_cases s <;> simp [twoStateDetTrans, PMF.pure_apply]

private lemma fin2_tauNorm_eq {τ V : Fin 2 → ℝ} (hτ : ∀ s, 0 < τ s) (hV1 : V 1 = 0) :
    tauNorm τ V = |V 0| / τ 0 := by
  rw [tauNorm_eq_sup']
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s hmem ↦ ?_)
    (Finset.le_sup' (fun s : Fin 2 ↦ |V s| / τ s) (Finset.mem_univ (0 : Fin 2)))
  clear hmem; revert s
  exact Fin.forall_fin_two.mpr ⟨le_rfl,
    by rw [hV1, abs_zero, zero_div]; exact div_nonneg (abs_nonneg _) (hτ 0).le⟩

private lemma fin2_maxAbsReward (r : Fin 2 → Unit → ℝ) (hr1 : r 1 () = 0) :
    maxAbsReward r = |r 0 ()| := by
  have hne : (Finset.univ : Finset (Fin 2 × Unit)).Nonempty := Finset.univ_nonempty
  rw [maxAbsReward_def]
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le hne _ fun ⟨s, a⟩ hmem ↦ by
      clear hmem; cases a; revert s; exact Fin.forall_fin_two.mpr ⟨le_rfl, by simp [hr1]⟩)
    (Finset.le_sup' (fun p : Fin 2 × Unit ↦ |r p.1 p.2|) (Finset.mem_univ ((0 : Fin 2), ())))

private lemma negReward_optValue_eq :
    undiscOptValue negReward_isAbsorbingState twoStateLayer twoStateTauSeq_isValid
      twoStateTauSeq_strictAnti = ![(-2 : ℝ), 0] := by
  symm; refine undiscOptValue_unique negReward_isAbsorbingState twoStateLayer
    twoStateTauSeq_isValid twoStateTauSeq_strictAnti (by simp [mem_V0Space_iff]) ?_
  rw [twoState_bellman_eq]; ext s; fin_cases s <;> simp [negRewardFn]

/-- **Erratum 3a Counterexample (`prop:V^*_bound` & `eq:RW`, `L826–834`)**: on the absorbing
level-stepped MDP `(twoStateDetTrans, negRewardFn)`, the raw un-absoluted maximum reward
`R_raw = max_{s, a} r(s, a) = 0` yields bound `0 < 1 = ‖V*‖_{τ, ∞}`, whereas the repaired
`prop_VStar_bound` using `maxAbsReward r = 2` yields `1 ≤ 1`. -/
theorem erratum3a_prop_VStar_bound_raw_max_counterexample :
    let habs := negReward_isAbsorbingState; let L := twoStateLayer
    let hτ := twoStateTauSeq_isValid; let hanti := twoStateTauSeq_strictAnti
    let R_raw : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 2 × Unit ↦ negRewardFn p.1 p.2)
    let VStar := undiscOptValue habs L hτ hanti
    IsLevelStepped L ∧ R_raw = 0 ∧
      (R_raw * Real.sqrt (layerGirth L.layer) * modulusTau twoStateTauSeq /
          (1 - modulusTau twoStateTauSeq)) *
        (1 / twoStateTauSeq (Fin.last 1) - 1 / twoStateTauSeq 0) = 0 ∧
      tauNorm (tauFn L.layer twoStateTauSeq) VStar = 1 ∧
      (R_raw * Real.sqrt (layerGirth L.layer) * modulusTau twoStateTauSeq /
          (1 - modulusTau twoStateTauSeq)) *
        (1 / twoStateTauSeq (Fin.last 1) - 1 / twoStateTauSeq 0) <
          tauNorm (tauFn L.layer twoStateTauSeq) VStar ∧
      maxAbsReward negRewardFn = 2 ∧
      tauNorm (tauFn L.layer twoStateTauSeq) VStar ≤
        (maxAbsReward negRewardFn * Real.sqrt (layerGirth L.layer) * modulusTau twoStateTauSeq /
            (1 - modulusTau twoStateTauSeq)) *
          (1 / twoStateTauSeq (Fin.last 1) - 1 / twoStateTauSeq 0) := by
  intro habs L hτ hanti R_raw VStar
  have hR_raw : R_raw = 0 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun ⟨s, _⟩ _ ↦ by fin_cases s <;> norm_num [negRewardFn])
    (Finset.le_sup' (fun p : Fin 2 × Unit ↦ negRewardFn p.1 p.2) (Finset.mem_univ (1, ())))
  have hnorm : tauNorm (tauFn L.layer twoStateTauSeq) VStar = 1 := by
    dsimp only [VStar]
    rw [negReward_optValue_eq, fin2_tauNorm_eq (tauFn_pos L.layer hτ) (by simp)]
    norm_num [tauFn_apply, L, twoStateLayer, twoStateTauSeq]
  have hR_abs : maxAbsReward negRewardFn = 2 := by
    rw [fin2_maxAbsReward negRewardFn (by simp [negRewardFn])]; norm_num [negRewardFn]
  exact ⟨twoStateLayer_isLevelStepped, hR_raw, by simp [hR_raw], hnorm, by simp [hR_raw, hnorm],
    hR_abs, prop_VStar_bound habs L hτ hanti (s₀ := 0) (by decide)⟩

/-- **Erratum 3b Counterexample (proof of `prop:V^*_bound`, `L1731`)**: for the optimal policy
`π_star := fun _ ↦ ()` of `twoStateDetTrans`, `P_* = !![0, 1; 0, 1]` satisfies `P_* ^ k = P_*`
for all `1 ≤ k`, yet `‖(P_* ^ k) *ᵥ v‖_2 = √2 > 1 = ‖v‖_2` on `v = ![0, 1]` (and
`‖(P_* ^ k)ᵀ *ᵥ w‖_2 = 2 > √2 = ‖w‖_2` on `w = ![1, 1]`), refuting `‖P_*^k‖_2 = ‖P_*‖_2^k = 1`. -/
theorem erratum3b_op_two_norm_counterexample :
    let π_star : Fin 2 → Unit := fun _ ↦ ()
    let P_star : Matrix (Fin 2) (Fin 2) ℝ := policyTransMatrix twoStateDetTrans π_star
    let VStar := undiscOptValue negReward_isAbsorbingState twoStateLayer
      twoStateTauSeq_isValid twoStateTauSeq_strictAnti
    let v : Fin 2 → ℝ := ![0, 1]; let w : Fin 2 → ℝ := ![1, 1]
    (∀ s : Fin 2, undiscBellman twoStateDetTrans negRewardFn VStar s =
      negRewardFn s (π_star s) +
        ∑ s' : Fin 2, (twoStateDetTrans s (π_star s) s').toReal * VStar s') ∧
      P_star = !![(0 : ℝ), 1; 0, 1] ∧ (∀ k : ℕ, 1 ≤ k → P_star ^ k = P_star) ∧
      (∀ u : Fin 2 → ℝ,
        ‖WithLp.toLp 2 (P_star.mulVec u)‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 u‖) ∧
      (∀ k : ℕ, 1 ≤ k → ‖WithLp.toLp 2 v‖ = 1 ∧
        ‖WithLp.toLp 2 ((P_star ^ k).mulVec v)‖ = Real.sqrt 2 ∧
        1 < ‖WithLp.toLp 2 ((P_star ^ k).mulVec v)‖ ∧
        ‖WithLp.toLp 2 w‖ < ‖WithLp.toLp 2 ((P_star ^ k).vecMul w)‖) ∧
      ‖WithLp.toLp 2 ((P_star ^ 2).mulVec v)‖ < (Real.sqrt 2) ^ 2 * ‖WithLp.toLp 2 v‖ := by
  intro π_star P_star VStar v w
  have hP_eq : P_star = !![(0 : ℝ), 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_star, policyTransMatrix_apply, twoStateDetTrans, PMF.pure_apply]
  have hP_idem : P_star * P_star = P_star := by
    rw [hP_eq]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, 1 ≤ k → P_star ^ k = P_star := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · rw [pow_succ, ih (Nat.pos_of_ne_zero hm), hP_idem]
  have hopt : ∀ s : Fin 2, undiscBellman twoStateDetTrans negRewardFn VStar s =
      negRewardFn s (π_star s) +
        ∑ s' : Fin 2, (twoStateDetTrans s (π_star s) s').toReal * VStar s' :=
    fun s ↦ by rw [undiscBellman_apply, sup'_unit]
  have hnorm_le : ∀ u : Fin 2 → ℝ,
      ‖WithLp.toLp 2 (P_star.mulVec u)‖ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 u‖ := fun u ↦ by
    have hsq : ‖WithLp.toLp 2 (P_star.mulVec u)‖ ^ 2 ≤ (Real.sqrt 2 * ‖WithLp.toLp 2 u‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hP_eq, Matrix.mulVec, dotProduct]
      change (0 * u 0 + 1 * u 1) ^ 2 + (0 * u 0 + 1 * u 1) ^ 2 ≤ 2 * (u 0 ^ 2 + u 1 ^ 2)
      nlinarith [sq_nonneg (u 0)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (P_star.mulVec u)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (WithLp.toLp 2 u))]
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [v]
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hPv_norm : ‖WithLp.toLp 2 (P_star.mulVec v)‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (P_star.mulVec v)‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hP_eq]; norm_num [Matrix.mulVec, dotProduct, v]
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (P_star.mulVec v))), hsq]
  have hw_lt : ‖WithLp.toLp 2 w‖ < ‖WithLp.toLp 2 (P_star.vecMul w)‖ := by
    have h1 : ‖WithLp.toLp 2 w‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [w]
    have h2 : ‖WithLp.toLp 2 (P_star.vecMul w)‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hP_eq]; norm_num [Matrix.vecMul, dotProduct, w]
    nlinarith [norm_nonneg (WithLp.toLp 2 w), norm_nonneg (WithLp.toLp 2 (P_star.vecMul w))]
  have hsqrt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hopt, hP_eq, hpow, hnorm_le, fun k hk ↦ ?_, ?_⟩
  · rw [hpow k hk]; exact ⟨hv_norm, hPv_norm, hPv_norm ▸ hsqrt1, hw_lt⟩
  · rw [hpow 2 (by omega), hPv_norm, hv_norm, mul_one, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end Erratum3

/-! ### Erratum 4: Bias-1 Constraint vs Unconstrained Pseudoinverse (`sec:pvi_experiments`) -/

section Erratum4

/-- Full column-rank feature matrix `Φ = !![1, 0; 1, 1; 0, 0]` on `Fin 3` with `Φ s_∞ = 0`. -/
def affErrataPhi : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 0, 0]

/-- Probability distribution `σ = ![1/2, 1/2, 0]` supported on `S \ {s_∞} = {0, 1}`. -/
noncomputable def affErrataSigma : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- Target value function `V = ![0, 1, 0] ∈ V_S^0` (`V 2 = 0`). -/
def affErrataV : Fin 3 → ℝ := ![0, 1, 0]

/-- **Erratum 4 Counterexample (`sec:pvi_experiments`, `L1009–1013`)**: on full column-rank `Φ`
with `Φ 2 = 0` and `supp(σ) = {0, 1} = S \ {s_∞}`, unconstrained `θ_raw = Φ†_σ V = ![0, 1]` fails
`θ 0 = 1` (`θ_raw ∉ biasOneSet 1`), achieving `‖Φ θ_raw - V‖_σ = 0 < 1 / √2 = ‖Φ θ_bias - V‖_σ`
for the true bias-1 minimizer `θ_bias = ![1, 0]` from `isMinOn_biasOne_affine_weightedPseudoInv`. -/
theorem erratum4_affine_pseudoinv_biasOne_counterexample :
    let Φ := affErrataPhi; let σ := affErrataSigma; let V := affErrataV
    let θ_raw : Fin 2 → ℝ := (weightedPseudoInv σ Φ).mulVec V
    let θ_bias : Fin 2 → ℝ := ![1, 0]
    IsProbDist σ ∧ (∀ s ≠ (2 : Fin 3), 0 < σ s) ∧ σ 2 = 0 ∧
      (∀ i : Fin 2, Φ 2 i = 0) ∧ Function.Injective Φ.mulVec ∧
      (Φᵀ * Matrix.diagonal σ * Φ).PosDef ∧ V ∈ V0Space (Fin 3) 2 ∧
      θ_raw = ![0, 1] ∧ θ_raw 0 ≠ 1 ∧ θ_raw ∉ biasOneSet 1 ∧
      affineVal Φ θ_raw ∉ affineVal Φ '' biasOneSet 1 ∧ θ_bias ∈ biasOneSet 1 ∧
      IsMinOn (fun η ↦ sigmaNorm σ (affineVal Φ η - V)) (biasOneSet 1) θ_bias ∧
      sigmaNorm σ (affineVal Φ θ_raw - V) = 0 ∧
      sigmaNorm σ (affineVal Φ θ_bias - V) = 1 / Real.sqrt 2 ∧
      sigmaNorm σ (affineVal Φ θ_raw - V) < sigmaNorm σ (affineVal Φ θ_bias - V) := by
  intro Φ σ V θ_raw θ_bias
  have hσ_nn : ∀ s : Fin 3, 0 ≤ σ s := fun s ↦ by fin_cases s <;> norm_num [σ, affErrataSigma]
  have hσ_sum : ∑ s : Fin 3, σ s = 1 := by rw [Fin.sum_univ_three]; norm_num [σ, affErrataSigma]
  have hσ_pos : ∀ s ≠ (2 : Fin 3), 0 < σ s := fun s hs ↦ by
    fin_cases s <;> simp_all [σ, affErrataSigma]
  have hrow : ∀ i : Fin 2, Φ 2 i = 0 := fun i ↦ by fin_cases i <;> simp [Φ, affErrataPhi]
  have hinj : Function.Injective Φ.mulVec := fun θ₁ θ₂ h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, affErrataPhi] at h0 h1
    norm_num at h0 h1; ext i; revert i; exact Fin.forall_fin_two.mpr ⟨h0, by linarith⟩
  have hpos : (Φᵀ * Matrix.diagonal σ * Φ).PosDef :=
    posDef_gram_of_injective_mulVec hσ_nn hσ_pos hrow hinj
  have hraw_val : affineVal Φ ![0, 1] = V := by
    ext s; fin_cases s <;> norm_num [affineVal_apply, Φ, affErrataPhi, V, affErrataV,
      Fin.sum_univ_two]
  have hraw_eq : θ_raw = ![0, 1] := by
    symm; refine (isMinOn_univ_affine_weightedPseudoInv hσ_nn hpos V ![0, 1]).mp fun η _ ↦ ?_
    change sigmaNorm σ (affineVal Φ ![0, 1] - V) ≤ sigmaNorm σ (affineVal Φ η - V)
    rw [hraw_val, sub_self, show sigmaNorm σ 0 = 0 by rw [sigmaNorm_def]; simp]
    exact sigmaNorm_nonneg σ _
  have hnot_img : affineVal Φ θ_raw ∉ affineVal Φ '' biasOneSet 1 := by
    rintro ⟨η, hη, heq⟩; rw [affineVal_eq_mulVec, affineVal_eq_mulVec] at heq
    have heq' := hinj heq; rw [heq', hraw_eq] at hη; simp [mem_biasOneSet_iff] at hη
  let Φ_tail : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun s (i : Fin 1) ↦ Φ s i.succ
  have htail_pos : (Φ_tailᵀ * Matrix.diagonal σ * Φ_tail).PosDef :=
    posDef_gram_of_injective_mulVec hσ_nn hσ_pos (fun i ↦ by
      fin_cases i; simp [Φ_tail, Φ, affErrataPhi]) fun ξ₁ ξ₂ h ↦ by
        have h1 := congrFun h 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Φ_tail, Matrix.of_apply,
          Φ, affErrataPhi] at h1
        norm_num at h1; ext i; fin_cases i; exact h1
  let V_res : Fin 3 → ℝ := V - fun s ↦ Φ s 0
  have htail_min : (![0] : Fin 1 → ℝ) = (weightedPseudoInv σ Φ_tail).mulVec V_res := by
    refine (isMinOn_univ_affine_weightedPseudoInv hσ_nn htail_pos V_res ![0]).mp fun ξ _ ↦ ?_
    refine (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp ?_
    rw [sigmaNorm_sq hσ_nn, sigmaNorm_sq hσ_nn, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Pi.sub_apply, affineVal_apply, Fin.sum_univ_one, Φ_tail, Matrix.of_apply,
      V_res, V, affErrataV, Φ, affErrataPhi, σ, affErrataSigma]
    norm_num; nlinarith [sq_nonneg (ξ 0)]
  have hbias_mem : θ_bias ∈ biasOneSet 1 := by simp [mem_biasOneSet_iff, θ_bias]
  have hbias_min : IsMinOn (fun η ↦ sigmaNorm σ (affineVal Φ η - V)) (biasOneSet 1) θ_bias :=
    (isMinOn_biasOne_affine_weightedPseudoInv hσ_nn Φ htail_pos V hbias_mem).mpr (by
      rw [← htail_min]; ext i; fin_cases i <;> rfl)
  have hnorm_raw : sigmaNorm σ (affineVal Φ θ_raw - V) = 0 := by
    rw [hraw_eq, hraw_val, sub_self, sigmaNorm_def]; simp
  have hnorm_bias : sigmaNorm σ (affineVal Φ θ_bias - V) = 1 / Real.sqrt 2 := by
    rw [sigmaNorm_def, Fin.sum_univ_three]
    simp only [Pi.sub_apply, affineVal_apply, Fin.sum_univ_two, θ_bias, Φ, affErrataPhi,
      V, affErrataV, σ, affErrataSigma]
    norm_num
  refine ⟨⟨hσ_nn, hσ_sum⟩, hσ_pos, by norm_num [σ, affErrataSigma], hrow, hinj, hpos,
    by simp [mem_V0Space_iff, V, affErrataV], hraw_eq, by rw [hraw_eq]; norm_num,
    by rw [hraw_eq]; simp [mem_biasOneSet_iff], hnot_img, hbias_mem, hbias_min, hnorm_raw,
    hnorm_bias, by rw [hnorm_raw, hnorm_bias]; positivity⟩

end Erratum4

/-! ### Erratum 5: Missing `+ 1` in `lem:Vtheta_state_bound` and `rem:fvi_consts` -/

section Erratum5

/-- Reward function `r(0, ()) = 4, r(1, ()) = 0` on `Fin 2`. -/
def erratum5Reward : Fin 2 → Unit → ℝ := ![fun _ ↦ 4, fun _ ↦ 0]

/-- Strictly decreasing weights `τ_seq = ![4, 1]` on `Fin 2` (`γ^τ = 1 / 4`). -/
def erratum5TauSeq : Fin 2 → ℝ := ![4, 1]

/-- Sampling PMF `σ = PMF.pure 0` supported on `S \ {s_∞} = {0}`. -/
noncomputable def erratum5Sigma : PMF (Fin 2) := PMF.pure 0

/-- Continuous 1D coordinate evaluator `p.1 0 * p.2 0` for `ApproxScheme`. -/
lemma cont_eval1 :
    Continuous (fun p : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0 * p.2 0) :=
  ((continuous_apply 0).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)

/-- Singleton zero approximation scheme `V_Θ = {0}` on `Fin 2`. -/
def erratum5Scheme : ApproxScheme (Fin 2) 1 (EuclideanSpace ℝ (Fin 1)) 1 where
  features _ _ := 0
  paramSet := {0}
  paramSet_nonempty := ⟨0, rfl⟩
  isCompact_paramSet := isCompact_singleton
  eval _ _ := 0
  continuous_eval := continuous_const

theorem erratum5_isAbsorbingState :
    IsAbsorbingState twoStateDetTrans erratum5Reward (1 : Fin 2) := fun _ ↦
  ⟨rfl, by simp [erratum5Reward]⟩

theorem erratum5TauSeq_isValid : IsValidWeightSeq erratum5TauSeq :=
  fin2_tauSeq_valid (by norm_num) (by norm_num)

theorem erratum5TauSeq_strictAnti : StrictAnti erratum5TauSeq :=
  fin2_tauSeq_strictAnti (by norm_num)

private lemma erratum5_modulusTau : modulusTau erratum5TauSeq = 1 / 4 := by
  rw [modulusTau_def, sup'_fin1]; norm_num [erratum5TauSeq]

private lemma erratum5_optValue_eq :
    undiscOptValue erratum5_isAbsorbingState twoStateLayer erratum5TauSeq_isValid
      erratum5TauSeq_strictAnti = ![4, 0] := by
  symm; refine undiscOptValue_unique erratum5_isAbsorbingState twoStateLayer
    erratum5TauSeq_isValid erratum5TauSeq_strictAnti (by simp [mem_V0Space_iff]) ?_
  rw [twoState_bellman_eq]; ext s; fin_cases s <;> simp [erratum5Reward]

/-- Contraction helper for 2-state deterministic schemes with constant Bellman image on
`V0Space`. -/
lemma isContractivePVI_fin2_const {r : Fin 2 → Unit → ℝ} {σ τ : Fin 2 → ℝ}
    {C : Set (Fin 2 → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hC_sub : C ⊆ V0Space (Fin 2) 1) (hτ_pos : ∀ s, 0 < τ s)
    (hB : ∀ V ∈ V0Space (Fin 2) 1, undiscBellman twoStateDetTrans r V = ![r 0 (), r 1 ()])
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsContractivePVI σ C twoStateDetTrans r 1 τ γ :=
  IsContractivePVI.of_subset_V0Space hC_ne hC_comp hC_sub hτ_pos hγ0 hγ1 fun V₁ hV₁ V₂ hV₂ ↦ by
    rw [pviOp_apply, pviOp_apply, hB V₁ hV₁, hB V₂ hV₂, sub_self,
      (tauNorm_eq_zero_iff hτ_pos 0).mpr rfl]
    exact mul_nonneg hγ0 (tauNorm_nonneg hτ_pos _)

/-- **Erratum 5 Counterexample (`lem:Vtheta_state_bound`, `rem:fvi_consts`,
`L1328, L1333, L2121`)**:
with `γ = γ^τ = 1 / 4`, `supp(σ) = {0} = S \ {s_∞}`, and `V_Θ = {0}`, we have
`‖Ṽ* - V*‖_{τ, ∞} = 1 > 1 / 3 = (γ / (1 - γ)) ‖V* - Π^σ_Θ V*‖_{τ, ∞}` (falsifying `L2121`), and
`|V_0(0) - B 0(0)| = 4 > 5 / 3` (falsifying `L1328` and `L1333`), whereas repaired
`fviStateBoundConst = 20 / 3 ≥ 4`. -/
theorem erratum5_Vtheta_state_bound_counterexample :
    let habs := erratum5_isAbsorbingState; let L_layer := twoStateLayer
    let hτ := erratum5TauSeq_isValid; let hanti := erratum5TauSeq_strictAnti
    let σR : Fin 2 → ℝ := fun s ↦ (erratum5Sigma s).toReal
    let τ : Fin 2 → ℝ := tauFn L_layer.layer erratum5TauSeq; let L : Fin 2 → ℝ := 0
    have hcontr : IsContractivePVI σR erratum5Scheme.valSet twoStateDetTrans erratum5Reward
        1 τ (1 / 4) := isContractivePVI_fin2_const erratum5Scheme.valSet_nonempty
      erratum5Scheme.isCompact_valSet erratum5Scheme.valSet_subset_V0Space
      (tauFn_pos L_layer.layer hτ) (fun V hV ↦ by
        rw [twoState_bellman_eq, show V 1 = 0 from hV]; ext s; fin_cases s <;> simp)
      (by norm_num) (by norm_num)
    let VStar := undiscOptValue habs L_layer hτ hanti
    let VtildeStar := pviLimit hcontr; let Vproj := sigmaProj σR erratum5Scheme.valSet VStar
    modulusTau erratum5TauSeq = 1 / 4 ∧ Convex ℝ erratum5Scheme.valSet ∧
      erratum5Scheme.isSufficientlyExpressive L_layer erratum5TauSeq erratum5Reward ∧
      (∀ s ≠ (1 : Fin 2), 0 < σR s) ∧ σR 1 = 0 ∧
      VStar = ![4, 0] ∧ VtildeStar = 0 ∧ Vproj = 0 ∧
      tauNorm τ (VStar - Vproj) = 1 ∧ tauNorm τ (VtildeStar - VStar) = 1 ∧
      ((1 / 4 : ℝ) / (1 - 1 / 4)) * tauNorm τ (VStar - Vproj) < tauNorm τ (VtildeStar - VStar) ∧
      |erratum5Scheme.val 0 0 - undiscBellman twoStateDetTrans erratum5Reward 0 0| = 4 ∧
      (1 + erratum5TauSeq 0 * modulusTau erratum5TauSeq / erratum5TauSeq (Fin.last 0).castSucc) *
          ‖L‖ * Metric.diam erratum5Scheme.paramSet +
        (erratum5TauSeq 0 * (1 / 4) * (1 + modulusTau erratum5TauSeq) / (1 - 1 / 4)) *
          tauNorm τ (VStar - Vproj) <
        |erratum5Scheme.val 0 0 - undiscBellman twoStateDetTrans erratum5Reward 0 0| ∧
      fviStateBoundConst habs L_layer hτ hanti erratum5Sigma erratum5Scheme L (1 / 4) = 20 / 3 ∧
      |erratum5Scheme.val 0 0 - undiscBellman twoStateDetTrans erratum5Reward 0 0| ≤
        fviStateBoundConst habs L_layer hτ hanti erratum5Sigma erratum5Scheme L (1 / 4) := by
  intro habs L_layer hτ hanti σR τ L hcontr VStar VtildeStar Vproj
  have hval_zero : ∀ V ∈ erratum5Scheme.valSet, V = 0 := by
    rintro _ ⟨θ, _, rfl⟩; ext s; simp [erratum5Scheme, ApproxScheme.val_def]
  have hconv : Convex ℝ erratum5Scheme.valSet := by
    rw [show erratum5Scheme.valSet = {0} from by
      ext V; exact ⟨fun hV ↦ hval_zero V hV, fun h ↦ h ▸ ⟨0, rfl, by
        ext s; simp [erratum5Scheme, ApproxScheme.val_def]⟩⟩]
    exact convex_singleton 0
  have hsuff : erratum5Scheme.isSufficientlyExpressive L_layer erratum5TauSeq erratum5Reward := by
    refine ⟨0, ?_, ⟨0, rfl, by ext s; simp [erratum5Scheme, ApproxScheme.val_def]⟩⟩
    rw [mem_tauClosedBall_iff, sub_zero,
      (tauNorm_eq_zero_iff (tauFn_pos L_layer.layer hτ) 0).mpr rfl]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (maxAbsReward_nonneg _)
      (Real.sqrt_nonneg _)) (modulusTau_pos hτ).le)
      (sub_pos.mpr ((modulusTau_lt_one_iff_strictAnti hτ).mpr hanti)).le)
      (by norm_num [erratum5TauSeq, Fin.last])
  have hσ_supp : (∀ s ≠ (1 : Fin 2), 0 < σR s) ∧ σR 1 = 0 :=
    ⟨fun s hs ↦ by fin_cases s <;> simp_all [σR, erratum5Sigma], by simp [σR, erratum5Sigma]⟩
  have hVStar : VStar = ![4, 0] := erratum5_optValue_eq
  have hVtildeStar : VtildeStar = 0 :=
    hval_zero _ (pviLimit_mem erratum5Scheme.valSet_nonempty erratum5Scheme.isCompact_valSet hcontr)
  have hVproj : Vproj = 0 :=
    hval_zero _ (sigmaProj_mem erratum5Scheme.valSet_nonempty erratum5Scheme.isCompact_valSet _ _)
  have hnorm_proj : tauNorm τ (VStar - Vproj) = 1 := by
    rw [hVStar, hVproj, sub_zero, fin2_tauNorm_eq (tauFn_pos L_layer.layer hτ) (by simp)]
    norm_num [τ, tauFn_apply, L_layer, twoStateLayer, erratum5TauSeq]
  have hnorm_diff : tauNorm τ (VtildeStar - VStar) = 1 := by
    rw [hVtildeStar, zero_sub, ← neg_one_smul ℝ VStar, tauNorm_smul (tauFn_pos L_layer.layer hτ),
      abs_neg, abs_one, one_mul, ← hnorm_proj, hVproj, sub_zero]
  have hBell :
      |erratum5Scheme.val 0 0 - undiscBellman twoStateDetTrans erratum5Reward 0 0| = 4 := by
    rw [twoState_bellman_eq]; simp [erratum5Scheme, ApproxScheme.val_def, erratum5Reward]
  have hconst : fviStateBoundConst habs L_layer hτ hanti erratum5Sigma erratum5Scheme L (1 / 4) =
      20 / 3 := by
    rw [fviStateBoundConst_def]
    change (1 + erratum5TauSeq 0 * modulusTau erratum5TauSeq / erratum5TauSeq 0) * ‖L‖ *
        Metric.diam erratum5Scheme.paramSet +
      (erratum5TauSeq 0 * (1 + modulusTau erratum5TauSeq) / (1 - 1 / 4)) *
        tauNorm τ (VStar - Vproj) = 20 / 3
    rw [show ‖L‖ = 0 by simp [L], mul_zero, zero_mul, zero_add, hnorm_proj, erratum5_modulusTau]
    norm_num [erratum5TauSeq]
  refine ⟨erratum5_modulusTau, hconv, hsuff, hσ_supp.1, hσ_supp.2, hVStar, hVtildeStar, hVproj,
    hnorm_proj, hnorm_diff, by rw [hnorm_proj, hnorm_diff]; norm_num, hBell, ?_, hconst, ?_⟩
  · rw [hBell, show ‖L‖ = 0 by simp [L], hnorm_proj, erratum5_modulusTau]; norm_num [erratum5TauSeq]
  · rw [hBell, hconst]; norm_num

end Erratum5

/-! ### Erratum 6: Stepsize `1 / κ_t^*`, Radius `ρ`, and Odd-`T` (`thm:fvi`, `coro:fvi`) -/

section Erratum6

/-- Compactness of a 1D coordinate box `[a, b]` inside `EuclideanSpace ℝ (Fin 1)`. -/
lemma isCompact_Icc_eucl1 (a b : ℝ) :
    IsCompact {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc a b} := by
  have heq : {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Set.Icc a b := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨θ 0, h, by ext i; fin_cases i; rfl⟩, by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
  rw [heq]
  exact isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id))

private lemma norm_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma dist_eucl1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_eucl1, PiLp.sub_apply]

private lemma inner_eucl1 (x y : EuclideanSpace ℝ (Fin 1)) : inner ℝ x y = x 0 * y 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; ring

private lemma convexOn_quad_eucl1 (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (a - b * θ 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have htu' : u = 1 - t := by linarith
  have hid : t * (a - b * x 0) ^ 2 + u * (a - b * y 0) ^ 2 -
      (a - b * (t * x 0 + u * y 0)) ^ 2 = t * u * (b * (x 0 - y 0)) ^ 2 := by
    calc t * (a - b * x 0) ^ 2 + u * (a - b * y 0) ^ 2 - (a - b * (t * x 0 + u * y 0)) ^ 2
        = t * (a - b * x 0) ^ 2 + u * (a - b * y 0) ^ 2 -
            ((t + u) * a - b * (t * x 0 + u * y 0)) ^ 2 := by rw [htu, one_mul]
      _ = t * u * (b * (x 0 - y 0)) ^ 2 := by rw [htu']; ring
  nlinarith [sq_nonneg (b * (x 0 - y 0)), mul_nonneg ht hu]

/-- Compact convex interval box `[0, 1/10]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def pgdBox : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (0 : ℝ) (1 / 10)}

/-- Linear-in-`θ` approximation scheme `V_θ(0) = 4 θ_0`, `V_θ(1) = 0` on `pgdBox`. -/
def pgdScheme : ApproxScheme (Fin 2) 1 (EuclideanSpace ℝ (Fin 1)) 1 where
  features s _ := if s = 0 then 4 else 0
  paramSet := pgdBox
  paramSet_nonempty := ⟨0, by simp [pgdBox]⟩
  isCompact_paramSet := isCompact_Icc_eucl1 0 (1 / 10)
  eval x θ := x 0 * θ 0
  continuous_eval := cont_eval1

/-- One-step PGD recursion `θ_{k+1} = Π_Ω(θ_k - η g(θ_k))` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def pgdIter (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (fun θ ↦ Optimization.metricProj Ω (θ - η • g θ))^[k] θ₀

private lemma pgdIter_succ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    pgdIter Ω g η θ₀ (k + 1) =
      Optimization.metricProj Ω (pgdIter Ω g η θ₀ k - η • g (pgdIter Ω g η θ₀ k)) :=
  Function.iterate_succ_apply' _ k θ₀

/-- **Erratum 6a Counterexample (`thm:fvi`, `L1295`, `L2058–2061`)**: `pgdScheme` satisfies
all convexity and statewise Lipschitz hypotheses (`shapiroKappaStar = 2`), yet stepsize
`η = 1 / 2 ∈ (0, 1 / κ_t^*]` violates `HasLipschitzGrad 2` (since `L_∇ = 32 > 2`) and causes
PGD from `0` to oscillate `0 ↦ 1/10 ↦ 0 ↦ ...`, keeping suboptimality `≥ 9 / 400 > (1 / 100) / 2`
for all `k ≥ 2 = D_Θ^2 / (η (1/100))`. -/
theorem erratum6a_pgd_stepsize_counterexample :
    let Vtarget : Fin 2 → ℝ := ![1 / 4, 0]; let L : Fin 2 → ℝ := ![4, 0]
    let samples : Fin 1 → Fin 2 := fun _ ↦ 0
    let f_emp := fviLossEmp pgdScheme Vtarget samples
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun θ ↦ WithLp.toLp 2 ![32 * θ 0 - 2]
    let θStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 16]; let η : ℝ := 1 / 2
    pgdBox.Nonempty ∧ IsCompact pgdBox ∧ Convex ℝ pgdBox ∧ Metric.diam pgdBox = 1 / 10 ∧
      Convex ℝ pgdScheme.valSet ∧ IsStateLipschitz pgdScheme L ∧
      (∀ s : Fin 2, ConvexOn ℝ Set.univ (fun θ ↦ fviLossSample pgdScheme Vtarget θ s)) ∧
      shapiroKappaStar pgdScheme L Vtarget = 2 ∧
      0 < η ∧ η ≤ 1 / shapiroKappaStar pgdScheme L Vtarget ∧
      (∀ θ, HasFDerivAt f_emp (innerSL ℝ (g θ)) θ) ∧ ConvexOn ℝ Set.univ f_emp ∧
      ¬ TauCeti.HasLipschitzGrad 2 f_emp g ∧
      (∀ L0 < 32, ¬ TauCeti.HasLipschitzGrad L0 f_emp g) ∧
      θStar ∈ pgdBox ∧ IsMinOn f_emp pgdBox θStar ∧ f_emp θStar = 0 ∧
      (∀ k : ℕ, pgdIter pgdBox g η 0 k = if Even k then 0 else WithLp.toLp 2 ![1 / 10]) ∧
      ∀ k : ℕ, 2 ≤ k → (Metric.diam pgdBox) ^ 2 / (η * (1 / 100)) ≤ (k : ℝ) ∧
        9 / 400 ≤ f_emp (pgdIter pgdBox g η 0 k) - f_emp θStar ∧
        (1 / 100 : ℝ) / 2 < f_emp (pgdIter pgdBox g η 0 k) - f_emp θStar := by
  intro Vtarget L samples f_emp g θStar η
  have hconv_box : Convex ℝ pgdBox := fun x hx y hy a b ha hb hab ↦ by
    simp only [pgdBox, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hclosed_box : IsClosed pgdBox := pgdScheme.isCompact_paramSet.isClosed
  have hdiam : Metric.diam pgdBox = 1 / 10 := le_antisymm
    (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ by
      rw [dist_eucl1, abs_le]
      simp only [pgdBox, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy; constructor <;> linarith)
    (by
      have hle : dist (WithLp.toLp 2 ![(1 / 10 : ℝ)]) 0 ≤ Metric.diam pgdBox :=
        Metric.dist_le_diam_of_mem pgdScheme.isCompact_paramSet.isBounded
          (by simp [pgdBox]) (by simp [pgdBox])
      rw [dist_eucl1] at hle; norm_num at hle; exact hle)
  have hconv_val : Convex ℝ pgdScheme.valSet := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ a b ha hb hab
    refine ⟨a • θ₁ + b • θ₂, hconv_box hθ₁ hθ₂ ha hb hab, ?_⟩
    ext s; fin_cases s <;> simp [pgdScheme, ApproxScheme.val_def]; ring
  have hLip : IsStateLipschitz pgdScheme L := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num [L], by norm_num [L],
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro θ _ θ' _
      rw [dist_eucl1, pgdScheme.val_apply_ne _ (by decide), pgdScheme.val_apply_ne _ (by decide)]
      simp only [pgdScheme, L, ↓reduceIte, Matrix.cons_val_zero]
      rw [show (4 : ℝ) * θ 0 - 4 * θ' 0 = 4 * (θ 0 - θ' 0) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
    · intro θ _ θ' _; simp [L]
  have hconv_sample : ∀ s : Fin 2,
      ConvexOn ℝ Set.univ (fun θ ↦ fviLossSample pgdScheme Vtarget θ s) :=
    Fin.forall_fin_two.mpr
      ⟨by simpa [fviLossSample_apply, pgdScheme, ApproxScheme.val_def, Vtarget] using
        convexOn_quad_eucl1 (1 / 4) 4,
       by simpa [fviLossSample_apply, pgdScheme, ApproxScheme.val_def, Vtarget] using
        convexOn_quad_eucl1 0 0⟩
  have hkappa0 : shapiroKappa pgdScheme L Vtarget 0 = 2 := by
    rw [shapiroKappa_def]
    have hsup : sSup ((fun η0 : EuclideanSpace ℝ (Fin 1) ↦
        |pgdScheme.val η0 0 - Vtarget 0|) '' pgdBox) = 1 / 4 := by
      apply le_antisymm
      · refine csSup_le (pgdScheme.paramSet_nonempty.image _) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        simp only [pgdBox, Set.mem_ofPred_eq, Set.mem_Icc] at hθ
        dsimp only; rw [pgdScheme.val_apply_ne θ (by decide), abs_le]
        simp only [pgdScheme, Vtarget, ↓reduceIte, Matrix.cons_val_zero]
        constructor <;> linarith [hθ.1, hθ.2]
      · have hcont : Continuous (fun η0 : EuclideanSpace ℝ (Fin 1) ↦
            |pgdScheme.val η0 0 - Vtarget 0|) :=
          (((continuous_apply 0).comp pgdScheme.continuous_val).sub continuous_const).abs
        have hle : |pgdScheme.val 0 0 - Vtarget 0| ≤
            sSup ((fun η0 : EuclideanSpace ℝ (Fin 1) ↦
              |pgdScheme.val η0 0 - Vtarget 0|) '' pgdBox) :=
          le_csSup (pgdScheme.isCompact_paramSet.image hcont).bddAbove
            ⟨0, by simp [pgdBox], rfl⟩
        rw [pgdScheme.val_apply_ne 0 (by decide)] at hle
        simp only [pgdScheme, Vtarget, ↓reduceIte, Matrix.cons_val_zero, PiLp.zero_apply] at hle
        norm_num at hle; exact hle
    change 2 * sSup ((fun η0 : EuclideanSpace ℝ (Fin 1) ↦
        |pgdScheme.val η0 0 - Vtarget 0|) '' pgdBox) * L 0 = 2
    rw [hsup]; norm_num [L]
  have hkappaStar : shapiroKappaStar pgdScheme L Vtarget = 2 := by
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    rw [shapiroKappaStar_def]
    simp only [hne, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le hne _ fun s hmem ↦ ?_)
      (hkappa0.symm.le.trans (Finset.le_sup' (shapiroKappa pgdScheme L Vtarget)
        (Finset.mem_univ (0 : Fin 2))))
    clear hmem; revert s
    exact Fin.forall_fin_two.mpr ⟨by rw [hkappa0],
      by rw [shapiroKappa_at_infty hLip Vtarget]; norm_num⟩
  have hf_eq : f_emp = fun θ ↦ (1 / 4 - 4 * θ 0) ^ 2 := by
    ext θ; simp [f_emp, fviLossSample_apply, samples, ApproxScheme.val_def, Vtarget, pgdScheme]
  have hf_deriv : ∀ θ, HasFDerivAt f_emp (innerSL ℝ (g θ)) θ := by
    intro θ; rw [hf_eq, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hlin : ∀ h : EuclideanSpace ℝ (Fin 1),
        (1 / 4 - 4 * (θ + h) 0) ^ 2 - (1 / 4 - 4 * θ 0) ^ 2 - (innerSL ℝ (g θ)) h =
          16 * ‖h‖ ^ 2 := fun h ↦ by
      rw [innerSL_apply_apply, inner_eucl1, norm_eucl1, sq_abs]
      simp only [PiLp.add_apply, g, Matrix.cons_val_zero]; ring
    simp_rw [hlin]; rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c / 16, div_pos hc (by norm_num), fun h hh ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh' : ‖h‖ < c / 16 := by simpa [dist_zero_right] using hh
    nlinarith [norm_nonneg h]
  have hf_conv : ConvexOn ℝ Set.univ f_emp := by rw [hf_eq]; exact convexOn_quad_eucl1 (1 / 4) 4
  have hnot_lip : ∀ L0 < 32, ¬ TauCeti.HasLipschitzGrad L0 f_emp g := fun L0 hL0 hsm ↦ by
    have hl := hsm.lipschitz (WithLp.toLp 2 ![1 / 10]) 0
    have h1 : ‖g (WithLp.toLp 2 ![1 / 10]) - g 0‖ = 16 / 5 := by
      rw [norm_eucl1, PiLp.sub_apply]; norm_num [g]
    have h2 : ‖(WithLp.toLp 2 ![(1 / 10 : ℝ)]) - 0‖ = 1 / 10 := by
      rw [norm_eucl1, PiLp.sub_apply]; norm_num
    rw [h1, h2] at hl; linarith
  have hθStar_mem : θStar ∈ pgdBox := by simp [pgdBox, θStar]; norm_num
  have hθStar_val : f_emp θStar = 0 := by rw [hf_eq]; norm_num [θStar]
  have hθStar_min : IsMinOn f_emp pgdBox θStar := fun θ _ ↦ by
    rw [hθStar_val, hf_eq]; exact sq_nonneg _
  have hstep_even : Optimization.metricProj pgdBox ((0 : EuclideanSpace ℝ (Fin 1)) - η • g 0) =
      WithLp.toLp 2 ![1 / 10] := by
    symm; rw [eq_metricProj_iff (Ω := pgdBox) pgdScheme.paramSet_nonempty hclosed_box hconv_box]
    refine ⟨by simp [pgdBox], fun y hy ↦ ?_⟩
    simp only [pgdBox, Set.mem_ofPred_eq, Set.mem_Icc] at hy; rw [inner_eucl1]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, g, η]
    change (0 - (1 / 2 : ℝ) * (32 * 0 - 2) - 1 / 10) * (y 0 - 1 / 10) ≤ 0; nlinarith [hy.2]
  have hstep_odd : Optimization.metricProj pgdBox
      (WithLp.toLp 2 ![1 / 10] - η • g (WithLp.toLp 2 ![1 / 10])) = 0 := by
    symm; rw [eq_metricProj_iff (Ω := pgdBox) pgdScheme.paramSet_nonempty hclosed_box hconv_box]
    refine ⟨by simp [pgdBox], fun y hy ↦ ?_⟩
    simp only [pgdBox, Set.mem_ofPred_eq, Set.mem_Icc] at hy; rw [inner_eucl1]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, g, η]
    change (1 / 10 - (1 / 2 : ℝ) * (32 * (1 / 10) - 2) - 0) * (y 0 - 0) ≤ 0; nlinarith [hy.1]
  have hiter : ∀ k : ℕ, pgdIter pgdBox g η 0 k = if Even k then 0 else WithLp.toLp 2 ![1 / 10] := by
    intro k; induction k with
    | zero => simp [pgdIter]
    | succ k ih =>
      rw [pgdIter_succ, ih]; by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
        simp only [hk, ↓reduceIte, hk1, hstep_even]
      · have hk1 : Even (k + 1) := by rwa [Nat.even_add_one]
        simp only [hk, ↓reduceIte, hk1, hstep_odd]
  refine ⟨pgdScheme.paramSet_nonempty, pgdScheme.isCompact_paramSet, hconv_box, hdiam,
    hconv_val, hLip, hconv_sample, hkappaStar, by norm_num [η], by rw [hkappaStar],
    hf_deriv, hf_conv, hnot_lip 2 (by norm_num), hnot_lip, hθStar_mem, hθStar_min, hθStar_val,
    hiter, fun k hk ↦ ⟨?_, ?_, ?_⟩⟩
  · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hdiam]; norm_num [η]; linarith
  · rw [hiter k, hθStar_val, sub_zero, hf_eq]; by_cases he : Even k <;> simp [he] <;> norm_num
  · rw [hiter k, hθStar_val, sub_zero, hf_eq]; by_cases he : Even k <;> simp [he] <;> norm_num

/-- Deterministic 3-state chain `0 ↦ 1 ↦ 2` on `Fin 3` (`s_∞ = 2`, `d = 1`). -/
noncomputable def threeStateChainTrans : Fin 3 → Unit → PMF (Fin 3) :=
  fun s _ ↦ if s = 0 then PMF.pure 1 else PMF.pure 2

/-- Rewards `r(0) = 0, r(1) = 4, r(2) = 0` on `Fin 3` (`V* = ![4, 4, 0]`). -/
def threeStateChainReward : Fin 3 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ 0]

/-- Layered partition `![0, 1, 2]` on `Fin 3` (`d = 1`, `s_∞ = 2`). -/
def threeStateChainLayer : LayeredStructure threeStateChainTrans (2 : Fin 3) 1 where
  layer := ![0, 1, 2]
  layer_eq_last_iff s := by fin_cases s <;> decide
  step_strict_layer s a s' hs hpos := by
    have hcase : (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 2) := by
      fin_cases s <;> fin_cases s' <;> simp_all [threeStateChainTrans, PMF.pure_apply]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Strictly decreasing weight sequence `τ_seq = ![4, 2, 1]` on `Fin 3` (`γ^τ = 1 / 2`). -/
def threeStateTauSeq : Fin 3 → ℝ := ![4, 2, 1]

/-- Sampling PMF `σ = ![1/2, 1/2, 0]` supported on `S \ {s_∞} = {0, 1}`. -/
noncomputable def threeStateSigma : PMF (Fin 3) :=
  PMF.ofFintype ![((2⁻¹ : ℝ≥0∞)), (2⁻¹ : ℝ≥0∞), 0] (by
    rw [Fin.sum_univ_three]; simp [ENNReal.inv_two_add_inv_two])

/-- Box parameter set `[-12, 12] × [-6, 6]` inside `EuclideanSpace ℝ (Fin 2)`. -/
def threeStateBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Set.Icc (-12 : ℝ) 12 ∧ θ 1 ∈ Set.Icc (-6 : ℝ) 6}

/-- Coordinatewise approximation scheme `V_θ = ![θ 0, θ 1, 0]` on `threeStateBox`. -/
def threeStateScheme : ApproxScheme (Fin 3) 2 (EuclideanSpace ℝ (Fin 2)) 2 where
  features s := if s = 0 then ![1, 0] else if s = 1 then ![0, 1] else 0
  paramSet := threeStateBox
  paramSet_nonempty := ⟨0, by simp [threeStateBox]⟩
  isCompact_paramSet := by
    have heq : threeStateBox = (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc (-12 : ℝ) 12 ×ˢ Set.Icc (-6 : ℝ) 6) := by
      ext θ; simp only [threeStateBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨(θ 0, θ 1), h, by ext i; fin_cases i <;> rfl⟩,
        by rintro ⟨p, hp, rfl⟩; simpa using hp⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_fst, continuous_snd⟩)))
  eval x θ := x 0 * θ 0 + x 1 * θ 1
  continuous_eval := (((continuous_apply 0).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd)).add
    (((continuous_apply 1).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd))

theorem threeState_isAbsorbingState :
    IsAbsorbingState threeStateChainTrans threeStateChainReward (2 : Fin 3) := fun _ ↦
  ⟨by simp [threeStateChainTrans], by simp [threeStateChainReward]⟩

theorem threeStateTauSeq_isValid : IsValidWeightSeq threeStateTauSeq :=
  ⟨by norm_num [threeStateTauSeq, Fin.last], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [threeStateTauSeq]; norm_num⟩

theorem threeStateTauSeq_strictAnti : StrictAnti threeStateTauSeq :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [threeStateTauSeq]; norm_num

private lemma threeState_modulusTau : modulusTau threeStateTauSeq = 1 / 2 := by
  rw [modulusTau_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ by
      fin_cases l <;> norm_num [threeStateTauSeq])
    ((Finset.le_sup' (fun l : Fin 2 ↦ threeStateTauSeq l.succ / threeStateTauSeq l.castSucc)
      (Finset.mem_univ (0 : Fin 2))).trans_eq' (by norm_num [threeStateTauSeq]))

private lemma threeState_layerGirth : layerGirth threeStateChainLayer.layer = 1 := by
  rw [layerGirth_def]
  have hf0 : (Finset.univ.filter fun s : Fin 3 ↦ threeStateChainLayer.layer s = 0) = {0} := by
    ext s; fin_cases s <;> decide
  have hf1 : (Finset.univ.filter fun s : Fin 3 ↦ threeStateChainLayer.layer s = 1) = {1} := by
    ext s; fin_cases s <;> decide
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l hmem ↦ ?_)
    ((Finset.le_sup' (fun l : Fin 2 ↦ (Finset.univ.filter fun s : Fin 3 ↦
        threeStateChainLayer.layer s = l.castSucc).card) (Finset.mem_univ (0 : Fin 2))).trans_eq'
      (by change (Finset.univ.filter fun s : Fin 3 ↦
          threeStateChainLayer.layer s = 0).card = 1; rw [hf0, Finset.card_singleton]))
  clear hmem; revert l
  exact Fin.forall_fin_two.mpr
    ⟨by change (Finset.univ.filter fun s : Fin 3 ↦
        threeStateChainLayer.layer s = 0).card ≤ 1; rw [hf0, Finset.card_singleton],
     by change (Finset.univ.filter fun s : Fin 3 ↦
        threeStateChainLayer.layer s = 1).card ≤ 1; rw [hf1, Finset.card_singleton]⟩

private lemma threeState_optValue_eq :
    undiscOptValue threeState_isAbsorbingState threeStateChainLayer threeStateTauSeq_isValid
      threeStateTauSeq_strictAnti = ![4, 4, 0] := by
  symm; refine undiscOptValue_unique threeState_isAbsorbingState threeStateChainLayer
    threeStateTauSeq_isValid threeStateTauSeq_strictAnti (by simp [mem_V0Space_iff]) ?_
  ext s; rw [undiscBellman_apply, sup'_unit, Fin.sum_univ_three]
  fin_cases s <;> simp [threeStateChainTrans, threeStateChainReward, PMF.pure_apply]

private lemma clamp_lipschitz (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmax : ∀ c u v : ℝ, max c u - max c v ≤ |u - v| := fun c u v ↦ by
    have h1 : max c u ≤ max c v + |u - v| := max_le
      (by linarith [le_max_left c v, abs_nonneg (u - v)])
      (by linarith [le_max_right c v, le_abs_self (u - v)])
    linarith
  have hmin : ∀ c u v : ℝ, min c u - min c v ≤ |u - v| := fun c u v ↦ by
    rcases le_total c v with h | h
    · rw [min_eq_left h]; linarith [min_le_left c u, abs_nonneg (u - v)]
    · rw [min_eq_right h]; linarith [min_le_right c u, le_abs_self (u - v)]
  have h1 := hmax a (min b x) (min b y)
  have h2 := hmax a (min b y) (min b x)
  have h3 : |min b x - min b y| ≤ |x - y| :=
    abs_sub_le_iff.mpr ⟨hmin b x y, by rw [abs_sub_comm]; exact hmin b y x⟩
  have h3' : |min b y - min b x| ≤ |y - x| := by
    rw [abs_sub_comm y x, abs_sub_comm (min b y)]; exact h3
  exact abs_sub_le_iff.mpr ⟨h1.trans h3, by rw [abs_sub_comm]; exact h2.trans h3'⟩

private lemma sq_clamp_le {a b : ℝ} (x θ : ℝ) (hθ : θ ∈ Set.Icc a b) :
    (max a (min b x) - x) ^ 2 ≤ (θ - x) ^ 2 := by
  have hdist : |max a (min b x) - x| ≤ |θ - x| := by
    rcases le_total x a with hxa | hxa
    · rw [min_eq_right (hxa.trans (hθ.1.trans hθ.2)), max_eq_left hxa,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
    · rcases le_total x b with hxb | hxb
      · rw [min_eq_right hxb, max_eq_right hxa, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hxb, max_eq_right (hθ.1.trans hθ.2), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
  nlinarith [sq_abs (max a (min b x) - x), sq_abs (θ - x),
    abs_nonneg (max a (min b x) - x), abs_nonneg (θ - x)]

private lemma threeState_sigmaProj_eq (U : Fin 3 → ℝ) :
    sigmaProj (fun s ↦ (threeStateSigma s).toReal) threeStateScheme.valSet U =
      ![max (-12) (min 12 (U 0)), max (-6) (min 6 (U 1)), 0] := by
  let σR : Fin 3 → ℝ := fun s ↦ (threeStateSigma s).toReal
  have hσ_nn : ∀ s, 0 ≤ σR s := fun _ ↦ ENNReal.toReal_nonneg
  have hσ_pos : ∀ s ≠ (2 : Fin 3), 0 < σR s := fun s hs ↦ by
    fin_cases s <;> simp_all [σR, threeStateSigma]
  have hconv_val : Convex ℝ threeStateScheme.valSet := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ a b ha hb hab
    refine ⟨a • θ₁ + b • θ₂, ?_, ?_⟩
    · simp only [threeStateScheme, threeStateBox, Set.mem_ofPred_eq, Set.mem_Icc,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hθ₁ hθ₂ ⊢
      exact ⟨⟨by nlinarith [hθ₁.1.1, hθ₂.1.1], by nlinarith [hθ₁.1.2, hθ₂.1.2]⟩,
        ⟨by nlinarith [hθ₁.2.1, hθ₂.2.1], by nlinarith [hθ₁.2.2, hθ₂.2.2]⟩⟩
    · ext s; fin_cases s <;> simp [threeStateScheme, ApproxScheme.val_def]
  let p : Fin 3 → ℝ := ![max (-12) (min 12 (U 0)), max (-6) (min 6 (U 1)), 0]
  have hp_mem : p ∈ threeStateScheme.valSet := by
    refine ⟨WithLp.toLp 2 ![p 0, p 1],
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
       ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, ?_⟩
    ext s; fin_cases s
    · rw [threeStateScheme.val_apply_ne _ (by decide)]; simp [threeStateScheme, p]
    · rw [threeStateScheme.val_apply_ne _ (by decide)]; simp [threeStateScheme, p]
    · simp [threeStateScheme, p]
  have hp_min : IsMinOn (fun V ↦ sigmaNorm σR (V - U)) threeStateScheme.valSet p := by
    rintro V ⟨θ, hθ, rfl⟩
    refine (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp ?_
    rw [sigmaNorm_sq hσ_nn, sigmaNorm_sq hσ_nn, Fin.sum_univ_three, Fin.sum_univ_three]
    have hv0 : threeStateScheme.val θ 0 = θ 0 := by
      rw [threeStateScheme.val_apply_ne θ (by decide)]; simp [threeStateScheme]
    have hv1 : threeStateScheme.val θ 1 = θ 1 := by
      rw [threeStateScheme.val_apply_ne θ (by decide)]; simp [threeStateScheme]
    have h0 := sq_clamp_le (U 0) (θ 0) hθ.1
    have h1 := sq_clamp_le (U 1) (θ 1) hθ.2
    have hσ0 : σR 0 = 1 / 2 := by simp [σR, threeStateSigma]
    have hσ1 : σR 1 = 1 / 2 := by simp [σR, threeStateSigma]
    have hσ2 : σR 2 = 0 := by simp [σR, threeStateSigma]
    simp only [Pi.sub_apply, p, hv0, hv1, Matrix.cons_val_zero, Matrix.cons_val_one,
      hσ0, hσ1, hσ2]
    linarith
  exact (eq_sigmaProj_of_isMinOn hσ_nn hσ_pos threeStateScheme.valSet_nonempty
    threeStateScheme.isCompact_valSet hconv_val threeStateScheme.valSet_subset_V0Space
    hp_mem hp_min).symm

/-- **Erratum 6b Counterexample (`thm:fvi`, `L1276, L1300, L2096–2101`)**: on the 3-state chain
`0 ↦ 1 ↦ 2` (`γ = γ^τ = 1 / 2`, `ρ = 3`), initialization `θ₀ = (0, -6)` satisfies
`V_{θ₀} ∈ B_ρ^τ(0)` (`‖V_{θ₀}‖_{τ, ∞} = 3 = ρ`), yet `‖V_{θ₀} - Ṽ*‖_{τ, ∞} = 5 > 3 = ρ` and
after `T = 1` exact PVI step, `‖V₁ - Ṽ*‖_{τ, ∞} = 5 / 2 > 3 / 2 = γ^{1 - 0} ρ`. -/
theorem erratum6b_init_error_bound_counterexample :
    let L_layer := threeStateChainLayer
    let σR : Fin 3 → ℝ := fun s ↦ (threeStateSigma s).toReal
    let τ : Fin 3 → ℝ := tauFn L_layer.layer threeStateTauSeq
    let ρ : ℝ := vStarBoundRadius threeStateChainReward L_layer threeStateTauSeq
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -6]
    let V₀ := threeStateScheme.val θ₀
    let V₁ := pviIter σR threeStateScheme.valSet threeStateChainTrans threeStateChainReward V₀ 1
    ∃ hcontr : IsContractivePVI σR threeStateScheme.valSet threeStateChainTrans
        threeStateChainReward 2 τ (1 / 2),
      let VtildeStar := pviLimit hcontr
      (∀ s ≠ (2 : Fin 3), 0 < σR s) ∧ σR 2 = 0 ∧ ρ = 3 ∧ VtildeStar = ![4, 4, 0] ∧
        θ₀ ∈ threeStateBox ∧ V₀ ∈ tauClosedBall τ 0 ρ ∧
        tauNorm τ (V₀ - VtildeStar) = 5 ∧ ρ < tauNorm τ (V₀ - VtildeStar) ∧
        V₁ = ![-6, 4, 0] ∧ tauNorm τ (V₁ - VtildeStar) = 5 / 2 ∧
        (1 / 2 : ℝ) ^ (1 - 0) * ρ < tauNorm τ (V₁ - VtildeStar) ∧
        tauNorm τ (V₁ - VtildeStar) ≤ (1 / 2 : ℝ) ^ (1 - 0) * (2 * ρ) := by
  intro L_layer σR τ ρ θ₀ V₀ V₁
  have habs := threeState_isAbsorbingState
  have hτ := threeStateTauSeq_isValid
  have hcontr : IsContractivePVI σR threeStateScheme.valSet threeStateChainTrans
      threeStateChainReward 2 τ (1 / 2) := by
    refine IsContractivePVI.of_subset_V0Space threeStateScheme.valSet_nonempty
      threeStateScheme.isCompact_valSet threeStateScheme.valSet_subset_V0Space
      (tauFn_pos L_layer.layer hτ) (by norm_num) (by norm_num) fun V₁ hV₁ V₂ hV₂ ↦ ?_
    rw [pviOp_apply, pviOp_apply, threeState_sigmaProj_eq, threeState_sigmaProj_eq]
    have hB := (prop_contraction habs L_layer hτ hV₁ hV₂).trans_eq (by rw [threeState_modulusTau])
    refine (tauNorm_le_iff τ _ (mul_nonneg (by norm_num)
      (tauNorm_nonneg (tauFn_pos L_layer.layer hτ) _))).mpr fun s ↦ ?_
    have hB_s := (abs_div_tau_le_tauNorm τ (undiscBellman threeStateChainTrans
      threeStateChainReward V₁ - undiscBellman threeStateChainTrans threeStateChainReward V₂)
      s).trans hB
    fin_cases s
    · exact (div_le_div_of_nonneg_right (clamp_lipschitz (-12) 12 _ _)
        (tauFn_pos L_layer.layer hτ 0).le).trans hB_s
    · exact (div_le_div_of_nonneg_right (clamp_lipschitz (-6) 6 _ _)
        (tauFn_pos L_layer.layer hτ 1).le).trans hB_s
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (tauNorm_nonneg (tauFn_pos L_layer.layer hτ) (V₁ - V₂))
  let VtildeStar := pviLimit hcontr
  refine ⟨hcontr, ?_⟩
  have hσ_supp : (∀ s ≠ (2 : Fin 3), 0 < σR s) ∧ σR 2 = 0 :=
    ⟨fun s hs ↦ by fin_cases s <;> simp_all [σR, threeStateSigma], by simp [σR, threeStateSigma]⟩
  have hR : maxAbsReward threeStateChainReward = 4 := by
    have hne : (Finset.univ : Finset (Fin 3 × Unit)).Nonempty := Finset.univ_nonempty
    rw [maxAbsReward_def]
    simp only [hne, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le hne _ fun ⟨s, _⟩ _ ↦ by
        fin_cases s <;> norm_num [threeStateChainReward])
      ((Finset.le_sup' (fun p : Fin 3 × Unit ↦ |threeStateChainReward p.1 p.2|)
        (Finset.mem_univ ((1 : Fin 3), ()))).trans_eq' (by norm_num [threeStateChainReward]))
  have hρ : ρ = 3 := by
    dsimp only [ρ]; rw [vStarBoundRadius_def, hR, threeState_layerGirth, threeState_modulusTau]
    norm_num [threeStateTauSeq, Fin.last]
  have hVStar_mem : (![4, 4, 0] : Fin 3 → ℝ) ∈ threeStateScheme.valSet := by
    refine ⟨WithLp.toLp 2 ![4, 4], ?_, ?_⟩
    · simp only [threeStateScheme, threeStateBox, Set.mem_ofPred_eq, Set.mem_Icc,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · ext s; fin_cases s <;> simp [threeStateScheme, ApproxScheme.val_def]
  have hVtildeStar : VtildeStar = ![4, 4, 0] := by
    symm; refine pviLimit_unique hcontr (by simp [mem_V0Space_iff]) ?_
    rw [pviOp_apply, ← threeState_optValue_eq, undiscBellman_undiscOptValue, threeState_optValue_eq]
    exact sigmaProj_eq_self σR hVStar_mem
  have hθ₀_mem : θ₀ ∈ threeStateBox := by simp [threeStateBox, θ₀]
  have hV₀_eq : V₀ = ![0, -6, 0] := by
    ext s; fin_cases s <;> simp [V₀, threeStateScheme, ApproxScheme.val_def, θ₀]
  have hV₀_ball : V₀ ∈ tauClosedBall τ 0 ρ := by
    rw [mem_tauClosedBall_iff, sub_zero, hρ, tauNorm_le_iff _ _ (by norm_num)]
    intro s; fin_cases s <;> norm_num [hV₀_eq, τ, tauFn_apply, L_layer, threeStateChainLayer,
      threeStateTauSeq]
  have hnorm_diff0 : tauNorm τ (V₀ - VtildeStar) = 5 := by
    rw [tauNorm_eq_sup']
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ by
        fin_cases s <;> norm_num [hV₀_eq, hVtildeStar, τ, tauFn_apply, L_layer,
          threeStateChainLayer, threeStateTauSeq])
      ((Finset.le_sup' (fun s : Fin 3 ↦ |(V₀ - VtildeStar) s| / τ s)
        (Finset.mem_univ (1 : Fin 3))).trans_eq' (by norm_num [hV₀_eq, hVtildeStar, τ, tauFn_apply,
          L_layer, threeStateChainLayer, threeStateTauSeq]))
  have hB0 : undiscBellman threeStateChainTrans threeStateChainReward V₀ = ![-6, 4, 0] := by
    ext s; rw [undiscBellman_apply, sup'_unit, Fin.sum_univ_three]
    fin_cases s <;> simp [threeStateChainTrans, threeStateChainReward, PMF.pure_apply, hV₀_eq]
  have hV₁_eq : V₁ = ![-6, 4, 0] := by
    dsimp only [V₁]; rw [pviIter_succ, pviIter_zero, pviOp_apply, hB0, threeState_sigmaProj_eq]
    ext s; fin_cases s <;> norm_num
  have hnorm_diff1 : tauNorm τ (V₁ - VtildeStar) = 5 / 2 := by
    rw [tauNorm_eq_sup']
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ by
        fin_cases s <;> norm_num [hV₁_eq, hVtildeStar, τ, tauFn_apply, L_layer,
          threeStateChainLayer, threeStateTauSeq])
      ((Finset.le_sup' (fun s : Fin 3 ↦ |(V₁ - VtildeStar) s| / τ s)
        (Finset.mem_univ (0 : Fin 3))).trans_eq' (by norm_num [hV₁_eq, hVtildeStar, τ, tauFn_apply,
          L_layer, threeStateChainLayer, threeStateTauSeq]))
  refine ⟨hσ_supp.1, hσ_supp.2, hρ, hVtildeStar, hθ₀_mem, hV₀_ball, hnorm_diff0,
    by rw [hρ, hnorm_diff0]; norm_num, hV₁_eq, hnorm_diff1,
    by rw [hρ, hnorm_diff1]; norm_num, by rw [hρ, hnorm_diff1]; norm_num⟩

/-- Box `[-1, 1]` inside `EuclideanSpace ℝ (Fin 1)` for Erratum 6c. -/
def erratum6cBox : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Linear scheme `V_θ(0) = 2 θ_0, V_θ(1) = 0` on `erratum6cBox`. -/
def erratum6cScheme : ApproxScheme (Fin 2) 1 (EuclideanSpace ℝ (Fin 1)) 1 where
  features s _ := if s = 0 then 2 else 0
  paramSet := erratum6cBox
  paramSet_nonempty := ⟨0, by simp [erratum6cBox]⟩
  isCompact_paramSet := isCompact_Icc_eucl1 (-1) 1
  eval x θ := x 0 * θ 0
  continuous_eval := cont_eval1

/-- **Erratum 6c Counterexample (`coro:fvi`, `L1349, L2181–2185`)**: on the 2-state MDP with
`r(0, ()) = 2`, `τ_seq = ![2, 1]` (`γ = 1/2`), `σ = PMF.pure 0`, `erratum6cScheme` (`L = ![2, 0]`,
`D_Θ = 2`, `c(σ, τ) = 2`), `ε₀ = 1 / 81 < 1 / 4`, `δ = 3`, and `ε = 29 / 20`, we have `ρ = 1`,
`ρ' = 1`, `a₀ = 4`, and `0 < 4 log_4(40/29) < 1`, so `T = ⌈a₀ log_{1+δ}((ρ + ρ')/ε)⌉ = 1` (odd),
violating both `(ρ + ρ') (γ^*)^{(T-1)/2} ≤ ε` (`2 > 29/20`) and `γ^T ρ + (γ')^0 ρ' ≤ ε`
(`3/2 > 29/20`). -/
theorem erratum6c_coro_fvi_odd_T_counterexample :
    let r : Fin 2 → Unit → ℝ := ![fun _ ↦ 2, fun _ ↦ 0]
    let L_layer := twoStateLayer
    let σ : PMF (Fin 2) := PMF.pure 0; let σR : Fin 2 → ℝ := fun s ↦ (σ s).toReal
    let τ : Fin 2 → ℝ := tauFn L_layer.layer twoStateTauSeq; let L : Fin 2 → ℝ := ![2, 0]
    let ε₀ : ℝ := 1 / 81; let δ : ℝ := 3; let ε : ℝ := 29 / 20
    let ρ : ℝ := vStarBoundRadius r L_layer twoStateTauSeq
    let ρ' : ℝ := (Real.sqrt ε₀ / (1 - (1 / 2 : ℝ))) *
      (2 * tauNorm τ L * Metric.diam erratum6cScheme.paramSet + 1 / cSigmaTau σR τ)
    let γ' : ℝ := 1 / Real.sqrt (1 + δ); let γStar : ℝ := max (1 / 2 : ℝ) γ'
    let log1δ : ℝ → ℝ := fun x ↦ Real.log x / Real.log (1 + δ)
    let a₀ : ℝ := -(2 / log1δ γStar)
    let T : ℕ := Int.toNat ⌈a₀ * log1δ ((ρ + ρ') / ε)⌉
    IsStateLipschitz erratum6cScheme L ∧
      IsContractivePVI σR erratum6cScheme.valSet twoStateDetTrans r 1 τ (1 / 2) ∧
      (0 < ε₀ ∧ ε₀ < 1 / 4) ∧ 0 < δ ∧ 0 < ε ∧
      ρ = 1 ∧ ρ' = 1 ∧ γ' = 1 / 2 ∧ γStar = 1 / 2 ∧ a₀ = 4 ∧
      0 < a₀ * log1δ ((ρ + ρ') / ε) ∧ a₀ * log1δ ((ρ + ρ') / ε) < 1 ∧
      T = 1 ∧ Odd T ∧
      ε < (ρ + ρ') * γStar ^ (((T : ℝ) - 1) / 2) ∧
      ε < (1 / 2 : ℝ) ^ (T - 0) * ρ + γ' ^ 0 * ρ' := by
  intro r L_layer σ σR τ L ε₀ δ ε ρ ρ' γ' γStar log1δ a₀ T
  have hτ := twoStateTauSeq_isValid
  have hLip : IsStateLipschitz erratum6cScheme L := by
    refine ⟨fun s ↦ by fin_cases s <;> norm_num [L], by norm_num [L],
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro θ _ θ' _
      rw [dist_eucl1, erratum6cScheme.val_apply_ne _ (by decide),
        erratum6cScheme.val_apply_ne _ (by decide)]
      simp only [erratum6cScheme, L, ↓reduceIte, Matrix.cons_val_zero]
      rw [show (2 : ℝ) * θ 0 - 2 * θ' 0 = 2 * (θ 0 - θ' 0) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
    · intro θ _ θ' _; simp [L]
  have hcontr : IsContractivePVI σR erratum6cScheme.valSet twoStateDetTrans r 1 τ (1 / 2) :=
    isContractivePVI_fin2_const erratum6cScheme.valSet_nonempty erratum6cScheme.isCompact_valSet
      erratum6cScheme.valSet_subset_V0Space (tauFn_pos L_layer.layer hτ) (fun V hV ↦ by
        rw [twoState_bellman_eq, show V 1 = 0 from hV]; ext s; fin_cases s <;> simp)
      (by norm_num) (by norm_num)
  have hR : maxAbsReward r = 2 := by rw [fin2_maxAbsReward r (by simp [r])]; norm_num [r]
  have hρ : ρ = 1 := by
    dsimp only [ρ]; rw [vStarBoundRadius_def, hR, twoState_layerGirth, twoState_modulusTau]
    norm_num [twoStateTauSeq, Fin.last]
  have hdiam : Metric.diam erratum6cScheme.paramSet = 2 := by
    change Metric.diam erratum6cBox = 2
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ by
        rw [dist_eucl1, abs_le]
        simp only [erratum6cBox, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy; constructor <;> linarith)
      (by
        have hle := Metric.dist_le_diam_of_mem erratum6cScheme.isCompact_paramSet.isBounded
          (by simp [erratum6cBox] : WithLp.toLp 2 ![(1 : ℝ)] ∈ erratum6cBox)
          (by simp [erratum6cBox] : WithLp.toLp 2 ![(-1 : ℝ)] ∈ erratum6cBox)
        rw [dist_eucl1] at hle; norm_num at hle; exact hle)
  have hLnorm : tauNorm τ L = 1 := by
    rw [fin2_tauNorm_eq (tauFn_pos L_layer.layer hτ) (by norm_num [L])]
    norm_num [L, τ, tauFn_apply, L_layer, twoStateLayer, twoStateTauSeq]
  have hc : cSigmaTau σR τ = 2 := by
    have hflt : (Finset.univ.filter fun s : Fin 2 ↦ 0 < σR s) = {0} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases s <;> simp [σR, σ, PMF.pure_apply]
    have hne : (Finset.univ.filter fun s : Fin 2 ↦ 0 < σR s).Nonempty := ⟨0, by rw [hflt]; simp⟩
    rw [cSigmaTau_def]
    simp only [hne, ↓reduceDIte]
    have hs : (Finset.univ.filter fun s : Fin 2 ↦ 0 < σR s).inf' hne
        (fun s ↦ τ s * Real.sqrt (σR s)) = τ 0 * Real.sqrt (σR 0) :=
      le_antisymm (Finset.inf'_le _ (by rw [hflt]; simp))
        (Finset.le_inf' hne _ fun s hs ↦ by rw [hflt, Finset.mem_singleton] at hs; subst hs; rfl)
    rw [hs, show σR 0 = 1 by simp [σR, σ], show τ 0 = 2 by
      norm_num [τ, tauFn_apply, L_layer, twoStateLayer, twoStateTauSeq], Real.sqrt_one, mul_one]
  have hsqrt_eps : Real.sqrt ε₀ = 1 / 9 := by
    dsimp only [ε₀]; rw [one_div, Real.sqrt_inv, show (81 : ℝ) = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hρ' : ρ' = 1 := by dsimp only [ρ']; rw [hsqrt_eps, hLnorm, hdiam, hc]; norm_num
  have hγ' : γ' = 1 / 2 := by
    dsimp only [γ', δ]; rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγStar : γStar = 1 / 2 := by dsimp only [γStar]; rw [hγ', max_self]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (1 + δ) = 2 * Real.log 2 := by
    rw [show (1 + δ : ℝ) = 2 ^ 2 by norm_num [δ], Real.log_pow]; norm_num
  have hlog_half : log1δ γStar = -(1 / 2) := by
    dsimp only [log1δ]; rw [hγStar, one_div, Real.log_inv, hlog4]
    have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'; field_simp
  have ha₀ : a₀ = 4 := by dsimp only [a₀]; rw [hlog_half]; norm_num
  have hlog_pos : 0 < log1δ ((ρ + ρ') / ε) := by
    dsimp only [log1δ]; rw [hlog4, hρ, hρ', show (1 + 1) / ε = 40 / 29 by norm_num [ε]]
    exact div_pos (Real.log_pos (by norm_num)) (by linarith)
  have harg_pos : 0 < a₀ * log1δ ((ρ + ρ') / ε) := by rw [ha₀]; positivity
  have harg_lt : a₀ * log1δ ((ρ + ρ') / ε) < 1 := by
    dsimp only [log1δ]; rw [ha₀, hlog4, hρ, hρ', show (1 + 1) / ε = 40 / 29 by norm_num [ε]]
    have hlog4_pos : 0 < 2 * Real.log 2 := by linarith
    have hL : 4 * Real.log (40 / 29) = Real.log ((40 / 29 : ℝ) ^ 4) := by
      rw [Real.log_pow]; norm_num
    have hR : 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    rw [mul_div_assoc', div_lt_one hlog4_pos, hL, hR]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hceil : ⌈a₀ * log1δ ((ρ + ρ') / ε)⌉ = 1 :=
    Int.ceil_eq_iff.mpr ⟨by simpa using harg_pos, by simpa using harg_lt.le⟩
  have hT : T = 1 := by dsimp only [T]; rw [hceil]; rfl
  refine ⟨hLip, hcontr, ⟨by norm_num [ε₀], by norm_num [ε₀]⟩, by norm_num [δ], by norm_num [ε],
    hρ, hρ', hγ', hγStar, ha₀, harg_pos, harg_lt, hT, by rw [hT]; exact ⟨0, rfl⟩,
    by rw [hT, hρ, hρ', hγStar]; norm_num [ε], by rw [hT, hρ, hρ', hγ']; norm_num [ε]⟩

end Erratum6

end Papers.arxiv_2512_08601

end
