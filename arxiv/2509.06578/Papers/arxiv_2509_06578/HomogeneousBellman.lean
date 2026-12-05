module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import TauCeti.Probability.MarkovChain.Occupation
public import Papers.arxiv_2509_06578.HomogeneousDrift

/-!
# Poisson Evaluation and Multi-Step Drift Criterion for Homogeneous Networks

Stationary-policy expectation operator `policyOp`, multi-step Foster–Lyapunov hitting-cost bounds,
and the average-cost Poisson equation criterion `stable_and_infinite_visits_of_multiStep_drift` for
`arXiv:2509.06578` (Theorem 3.5 and Appendix E).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.policyOp`: stationary-policy expectation operator.
* `Papers.arxiv_2509_06578.SchedulingNetwork.stable_and_infinite_visits_of_multiStep_drift`:
  multi-step Lyapunov and reachability criterion for almost-sure infinite visits and stability.

## Source correspondence

* Theorem 3.5 and Appendix E.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2509_06578
open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology

section StationaryPoisson
variable {V : Type*} [Fintype V]

/-- One-step real expectation operator $(P_\theta g)(\mathbf{x})$ under a stationary policy. -/
noncomputable def SchedulingNetwork.policyOp (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (g : State P → ℝ) (x : State P) : ℝ := P.stepExpect x (θ x) g
lemma SchedulingNetwork.policyOp_def (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (g : State P → ℝ) (x : State P) : P.policyOp θ g x = P.stepExpect x (θ x) g := by rfl
@[simp] lemma SchedulingNetwork.policyOp_const (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (c : ℝ) : P.policyOp θ (fun _ ↦ c) = fun _ ↦ c := funext fun x ↦ P.stepExpect_const x (θ x) c
lemma SchedulingNetwork.policyOp_add (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (g₁ g₂ : State P → ℝ) :
    P.policyOp θ (fun y ↦ g₁ y + g₂ y) = fun x ↦ P.policyOp θ g₁ x + P.policyOp θ g₂ x :=
  funext fun x ↦ P.stepExpect_add x (θ x) g₁ g₂
lemma SchedulingNetwork.policyOp_smul (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (c : ℝ) (g : State P → ℝ) : P.policyOp θ (fun y ↦ c * g y) = fun x ↦ c * P.policyOp θ g x :=
  funext fun x ↦ P.stepExpect_smul x (θ x) c g
lemma SchedulingNetwork.policyOp_iterate_nonneg (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {g : State P → ℝ} (hg : ∀ x, 0 ≤ g x) (t : ℕ) (x : State P) : 0 ≤ (P.policyOp θ)^[t] g x := by
  induction t generalizing x with
  | zero => exact hg x
  | succ t ih =>
    rw [Function.iterate_succ_apply', P.policyOp_def, ← P.stepExpect_const x (θ x) 0]
    exact P.stepExpect_mono x (θ x) ih
lemma SchedulingNetwork.policyOp_iterate_add (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (g₁ g₂ : State P → ℝ) (t : ℕ) : (P.policyOp θ)^[t] (fun y ↦ g₁ y + g₂ y) =
      fun x ↦ (P.policyOp θ)^[t] g₁ x + (P.policyOp θ)^[t] g₂ x := by
  induction t with
  | zero => rfl
  | succ t ih => funext x; simp only [Function.iterate_succ_apply', ih, P.policyOp_add]
lemma SchedulingNetwork.policyOp_iterate_add_const (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (g : State P → ℝ) (c : ℝ) (t : ℕ) :
    (P.policyOp θ)^[t] (fun y ↦ g y + c) = fun x ↦ (P.policyOp θ)^[t] g x + c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x; simp only [Function.iterate_succ_apply', ih, P.policyOp_add, P.policyOp_const]
lemma SchedulingNetwork.lintegral_policyKernel_eq_sum (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (F : State P → ℝ≥0∞) : ∫⁻ y, F y ∂(P.policyKernel θ x) =
      ∑ y ∈ P.stepSupport x (θ x), ENNReal.ofReal (P.stepProb x (θ x) y) * F y := by
  rw [lintegral_countable', tsum_eq_sum (s := P.stepSupport x (θ x))]
  · exact Finset.sum_congr rfl fun y _ ↦ by rw [P.policyKernel_apply_singleton, mul_comm]
  · intro y hy; rw [P.policyKernel_apply_singleton, P.stepProb_eq_zero_of_notMem_stepSupport hy,
      ENNReal.ofReal_zero, mul_zero]
lemma SchedulingNetwork.transitionOp_iterate_ofReal (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) {g : State P → ℝ} (hg : ∀ x, 0 ≤ g x) (t : ℕ) (x : State P) :
    ((P.policyKernel θ).transitionOp)^[t] (fun y ↦ ENNReal.ofReal (g y)) x =
      ENNReal.ofReal ((P.policyOp θ)^[t] g x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', funext ih, Kernel.transitionOp_apply,
      P.lintegral_policyKernel_eq_sum, Function.iterate_succ_apply', P.policyOp_def,
      P.stepExpect_def, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        mul_nonneg (P.stepProb_nonneg x (θ x) y) (P.policyOp_iterate_nonneg θ hg t y)]
    exact Finset.sum_congr rfl fun y _ ↦ (ENNReal.ofReal_mul (P.stepProb_nonneg x (θ x) y)).symm
lemma SchedulingNetwork.finiteHorizonCost_stationary_eq (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (T : ℕ) (x : State P) : P.finiteHorizonCost θ.toAdmissible T x =
      ∑ t ∈ Finset.range T, ENNReal.ofReal ((P.policyOp θ)^[t] P.holdingCostFn x) := by
  rw [P.finiteHorizonCost_def, P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    have hm : Measurable fun y : State P ↦ ENNReal.ofReal (P.holdingCostFn y) :=
      measurable_of_countable _
    rw [lintegral_add_left (by fun_prop), ih, ← MeasureTheory.lintegral_map hm
      (measurable_pi_apply T), Measure.markovChainLaw_map_eval,
      Measure.dirac_bind ((P.policyKernel θ) ^ T).measurable,
      ← Kernel.transitionOp_iterate_eq_lintegral_pow _ hm,
      P.transitionOp_iterate_ofReal θ P.holdingCostFn_nonneg]
private lemma transitionOp_add_apply {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (u v : State P → ℝ≥0∞) (x : State P) :
    κ.transitionOp (fun z ↦ u z + v z) x = κ.transitionOp u x + κ.transitionOp v x := by
  simp only [Kernel.transitionOp_apply, lintegral_add_left (measurable_of_countable _)]
private lemma transitionOp_iterate_add_apply {P : SchedulingNetwork V}
    (κ : Kernel (State P) (State P)) (u v : State P → ℝ≥0∞) (r : ℕ) (x : State P) :
    κ.transitionOp^[r] (fun z ↦ u z + v z) x = κ.transitionOp^[r] u x + κ.transitionOp^[r] v x := by
  rw [Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _),
    lintegral_add_left (measurable_of_countable _),
    Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _),
    Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _)]
private noncomputable def preHitTrunc {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (A : Set (State P)) (cost : State P → ℝ≥0∞) : ℕ → State P → ℝ≥0∞
  | 0, _ => 0
  | N + 1, x => Aᶜ.indicator (fun z ↦ cost z + κ.transitionOp (preHitTrunc κ A cost N) z) x
private noncomputable def preHitCost {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (A : Set (State P)) (cost : State P → ℝ≥0∞) (x : State P) : ℝ≥0∞ :=
  ⨆ N : ℕ, preHitTrunc κ A cost N x
private lemma preHitTrunc_mono {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (A : Set (State P)) (cost : State P → ℝ≥0∞) :
    ∀ {N : ℕ}, preHitTrunc κ A cost N ≤ preHitTrunc κ A cost (N + 1)
  | 0 => fun _ ↦ by simp [preHitTrunc]
  | N + 1 => fun x ↦ Set.indicator_le_indicator
      (add_le_add le_rfl (κ.transitionOp_mono (preHitTrunc_mono κ A cost (N := N)) x))
private lemma preHitCost_eq_zero_of_mem {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    {A : Set (State P)} (cost : State P → ℝ≥0∞) {x : State P} (hx : x ∈ A) :
    preHitCost κ A cost x = 0 :=
  nonpos_iff_eq_zero.mp (iSup_le fun N ↦ by cases N <;> simp [preHitTrunc, hx])
private lemma preHitCost_eq_add_of_notMem {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    {A : Set (State P)} (cost : State P → ℝ≥0∞) {x : State P} (hx : x ∉ A) :
    preHitCost κ A cost x = cost x + κ.transitionOp (preHitCost κ A cost) x := by
  have hmono : Monotone (preHitTrunc κ A cost) :=
    monotone_nat_of_le_succ fun _ ↦ preHitTrunc_mono κ A cost
  have hsup : preHitCost κ A cost x = ⨆ N : ℕ, preHitTrunc κ A cost (N + 1) x :=
    le_antisymm (iSup_le fun N ↦ le_iSup_of_le N (hmono (Nat.le_succ N) x))
      (iSup_le fun N ↦ le_iSup (fun M ↦ preHitTrunc κ A cost M x) (N + 1))
  rw [hsup]; simp only [preHitTrunc, Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
  rw [← ENNReal.add_iSup, Kernel.transitionOp_apply]; congr 1; symm
  exact lintegral_iSup (fun _ ↦ measurable_of_countable _) fun i j hij y ↦ hmono hij y
private lemma preHitTrunc_add_le {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (A : Set (State P)) (cost : State P → ℝ≥0∞) (k : ℕ) : ∀ (r : ℕ) (x : State P),
      preHitTrunc κ A cost (k + r) x ≤
        (∑ t ∈ Finset.range r, κ.transitionOp^[t] (Aᶜ.indicator cost) x) +
          κ.transitionOp^[r] (preHitTrunc κ A cost k) x
  | 0, _ => by simp
  | r + 1, x => by
    rw [← Nat.add_assoc, Finset.sum_range_succ', Function.iterate_zero, id_eq]
    by_cases hx : x ∈ A
    · simp [preHitTrunc, hx]
    · simp only [preHitTrunc, Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
      have hsum_op : ∀ m : ℕ, κ.transitionOp
          (fun z ↦ ∑ t ∈ Finset.range m, κ.transitionOp^[t] (Aᶜ.indicator cost) z) x =
          ∑ t ∈ Finset.range m, κ.transitionOp^[t + 1] (Aᶜ.indicator cost) x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          simp_rw [Finset.sum_range_succ]; rw [transitionOp_add_apply, ihm,
            ← congrFun (Function.iterate_succ_apply' κ.transitionOp m _) x]
      have hih := κ.transitionOp_mono (preHitTrunc_add_le κ A cost k r) x
      rw [transitionOp_add_apply, hsum_op r,
        ← congrFun (Function.iterate_succ_apply' κ.transitionOp r _) x] at hih
      exact (add_le_add le_rfl hih).trans (le_of_eq (by ac_rfl))
private lemma preHitCost_le_of_multiStep {P : SchedulingNetwork V} (κ : Kernel (State P) (State P))
    (A : Set (State P)) (cost U : State P → ℝ≥0∞) (hstep : ∀ x ∉ A, ∃ m : ℕ, 1 ≤ m ∧
      (∑ t ∈ Finset.range m, κ.transitionOp^[t] cost x) + κ.transitionOp^[m] U x ≤ U x)
    (x : State P) : preHitCost κ A cost x ≤ U x := iSup_le fun N ↦ by
  suffices ∀ z, preHitTrunc κ A cost N z ≤ U z from this x
  induction N using Nat.strong_induction_on with | ind N ih =>
    intro z; rcases eq_or_ne N 0 with rfl | hN0
    · simp [preHitTrunc]
    · by_cases hz : z ∈ A
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0; simp [preHitTrunc, hz]
      · obtain ⟨m, _, hm⟩ := hstep z hz
        have hind : ∀ t, κ.transitionOp^[t] (Aᶜ.indicator cost) z ≤ κ.transitionOp^[t] cost z :=
          fun t ↦ κ.transitionOp_iterate_mono t (fun y ↦ Set.indicator_le_self _ _ y) z
        by_cases hNm : N ≤ m
        · have h1 := preHitTrunc_add_le κ A cost 0 N z
          rw [zero_add, show preHitTrunc κ A cost 0 = 0 from rfl,
            κ.isHarmonic_zero.transitionOp_iterate_eq N z, Pi.zero_apply, add_zero] at h1
          exact h1.trans (((Finset.sum_le_sum fun t _ ↦ hind t).trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono hNm))).trans (le_self_add.trans hm))
        · have h1 := preHitTrunc_add_le κ A cost (N - m) m z
          rw [Nat.sub_add_cancel (not_le.mp hNm).le] at h1
          exact h1.trans ((add_le_add (Finset.sum_le_sum fun t _ ↦ hind t)
            (κ.transitionOp_iterate_mono m (ih (N - m) (by omega)) z)).trans hm)
private lemma finite_setOf_homWorkload_lt (P : SchedulingNetwork V) (B : ℝ) :
    {x : State P | P.homWorkload x < B}.Finite := by
  set M := Nat.ceil (max B 0 * P.homMu) + 1
  have hq : ∀ x : State P, P.homWorkload x < B → ∀ i : P.DemandPoint, x.queue i < M :=
    fun x hx i ↦ by
      have hle := Finset.single_le_sum (f := fun j : P.DemandPoint ↦ (x.queue j : ℝ) / P.homMu)
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) P.homMu_pos.le) (Finset.mem_univ i)
      rw [← P.homWorkload_def] at hle; exact Nat.lt_succ_of_le (Nat.cast_le.mp (((div_lt_iff₀
        P.homMu_pos).mp (hle.trans_lt (hx.trans_le (le_max_left B 0)))).le.trans (Nat.le_ceil _)))
  exact Finite.of_injective (fun x : {x : State P | P.homWorkload x < B} ↦
      (x.1.loc, fun i : P.DemandPoint ↦ (⟨x.1.queue i, hq x.1 x.2 i⟩ : Fin M))) fun _ _ h ↦
    Subtype.ext (State.ext (congrArg Prod.fst h)
      (funext fun i ↦ congrArg Fin.val (congrFun (congrArg Prod.snd h) i)))
private abbrev HasHomMultiStepDrift (P : SchedulingNetwork V) (θ : StationaryPolicy P) : Prop :=
  ∃ (BStar K_U : ℝ), 0 < BStar ∧ 0 < K_U ∧ ∀ x₀ : State P, BStar ≤ P.homWorkload x₀ →
    ∃ T : ℕ, 1 ≤ T ∧ (∑ t ∈ Finset.range T, (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀) +
      (P.policyOp θ)^[T] (fun y ↦ K_U * P.homWorkload y ^ 2) x₀ ≤ K_U * P.homWorkload x₀ ^ 2
private lemma preHitCost_singleton_lt_top_of_reaches (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (hdrift : HasHomMultiStepDrift P θ) {y₀ : State P}
    (hreach_F : ∀ x : State P, (P.policyKernel θ).Reaches x y₀) (x : State P) :
    preHitCost (P.policyKernel θ) {y₀} (fun y ↦ 1 + ENNReal.ofReal (P.holdingCostFn y)) x < ⊤ := by
  classical
  set κ := P.policyKernel θ; set cost₁ := fun y : State P ↦ 1 + ENNReal.ofReal (P.holdingCostFn y)
  rcases hdrift with ⟨BStar, K_U, _, hKU, hdr⟩; set F := {x | P.homWorkload x < BStar} ∪ {y₀}
  set U₀ : State P → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (K_U * P.homWorkload z ^ 2)
  have hcost₁_eq : ∀ y, cost₁ y = ENNReal.ofReal (1 + P.holdingCostFn y) := fun y ↦ by
    simp [cost₁, ENNReal.ofReal_add zero_le_one (P.holdingCostFn_nonneg y)]
  have hc_nn : ∀ y, 0 ≤ 1 + P.holdingCostFn y := fun y ↦ by linarith [P.holdingCostFn_nonneg y]
  have hU_nn : ∀ y, 0 ≤ K_U * P.homWorkload y ^ 2 := fun _ ↦ mul_nonneg hKU.le (sq_nonneg _)
  have hJ_F_le : ∀ z, preHitCost κ F cost₁ z ≤ U₀ z := preHitCost_le_of_multiStep κ F cost₁ U₀
    fun z hz ↦ by
      obtain ⟨T, hT1, hT⟩ := hdr z (not_lt.mp fun hlt ↦ hz (Or.inl hlt)); refine ⟨T, hT1, ?_⟩
      have h1 : (∑ t ∈ Finset.range T, κ.transitionOp^[t] cost₁ z) + κ.transitionOp^[T] U₀ z =
          ENNReal.ofReal ((∑ t ∈ Finset.range T,
            (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) z) +
            (P.policyOp θ)^[T] (fun y ↦ K_U * P.homWorkload y ^ 2) z) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun t _ ↦ P.policyOp_iterate_nonneg θ hc_nn t z)
            (P.policyOp_iterate_nonneg θ hU_nn T z),
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦ P.policyOp_iterate_nonneg θ hc_nn t z]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ by
          rw [funext hcost₁_eq]; exact P.transitionOp_iterate_ofReal θ hc_nn t z)
          (P.transitionOp_iterate_ofReal θ hU_nn T z)
      rw [h1]; exact ENNReal.ofReal_le_ofReal hT
  have hsmul_iter : ∀ (B : ℝ≥0∞) (r : ℕ) (z : State P),
      κ.transitionOp^[r] (fun w ↦ B * ({y₀}ᶜ : Set (State P)).indicator 1 w) z =
        B * κ.transitionOp^[r] (({y₀}ᶜ : Set (State P)).indicator 1) z := fun B r z ↦ by
    rw [Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _),
      lintegral_const_mul _ (measurable_of_countable _),
      Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _)]
  have hstep_r : ∀ z ∈ F \ {y₀}, ∃ (r : ℕ) (B_z : ℝ≥0∞), 1 ≤ r ∧ B_z < ⊤ ∧
      ∀ B ≥ B_z, (∑ t ∈ Finset.range r, κ.transitionOp^[t] cost₁ z) +
        κ.transitionOp^[r] (fun w ↦ preHitCost κ F cost₁ w +
          B * ({y₀}ᶜ : Set (State P)).indicator 1 w) z ≤ B := fun z hz ↦ by
    obtain ⟨r, hr⟩ := (Kernel.reaches_def z y₀).mp (hreach_F z)
    have hr1 : 1 ≤ r := by
      by_contra hr0; rw [Nat.lt_one_iff.mp (not_le.mp hr0), pow_zero, Kernel.one_def,
        Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y₀),
        Set.indicator_of_notMem hz.2] at hr; exact lt_irrefl 0 hr
    set C_z := (∑ t ∈ Finset.range r, κ.transitionOp^[t] cost₁ z) +
      κ.transitionOp^[r] (preHitCost κ F cost₁) z
    have hCz_lt : C_z < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun t _ ↦ by
        rw [funext hcost₁_eq, P.transitionOp_iterate_ofReal θ hc_nn t z]
        exact ENNReal.ofReal_lt_top, lt_of_le_of_lt (κ.transitionOp_iterate_mono r hJ_F_le z) (by
        dsimp [κ, U₀]; rw [P.transitionOp_iterate_ofReal θ hU_nn r z]; exact ENNReal.ofReal_lt_top)⟩
    set p_z := (κ ^ r) z {y₀}; have hpz_le1 : p_z ≤ 1 := prob_le_one
    have hcompl : κ.transitionOp^[r] (({y₀}ᶜ : Set (State P)).indicator 1) z = 1 - p_z := by
      rw [Kernel.transitionOp_iterate_eq_lintegral_pow _ (measurable_of_countable _),
        lintegral_indicator_one (measurableSet_singleton y₀).compl,
        prob_compl_eq_one_sub (measurableSet_singleton y₀)]
    refine ⟨r, C_z / p_z, hr1, ENNReal.div_lt_top hCz_lt.ne hr.ne', fun B hB ↦ ?_⟩
    rw [transitionOp_iterate_add_apply, hsmul_iter B r z, hcompl, ← add_assoc]
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hr.ne')
      (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top hpz_le1))).mp hB
    rcases eq_or_ne B ⊤ with rfl | _
    · by_cases h1 : 1 - p_z = 0 <;> simp [h1]
    · exact (add_le_add hmul le_rfl).trans (by rw [← mul_add, add_tsub_cancel_of_le hpz_le1,
        mul_one])
  choose r_fn B_fn hr1 hB_lt hB_step using fun z : ↥(F \ {y₀}) ↦ hstep_r z.1 z.2
  let _ : Fintype ↥(F \ {y₀}) := (((finite_setOf_homWorkload_lt P BStar).union
    (Set.finite_singleton y₀)).sdiff).fintype
  set B₁ : ℝ≥0∞ := Finset.univ.sup B_fn
  have hB₁_lt : B₁ < ⊤ := (Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun z _ ↦ hB_lt z
  set V_fn := fun z : State P ↦ preHitCost κ F cost₁ z + B₁ * ({y₀}ᶜ : Set (State P)).indicator 1 z
  have hle_V : preHitCost κ {y₀} cost₁ x ≤ V_fn x := preHitCost_le_of_multiStep κ {y₀} cost₁ V_fn
    (fun z hz ↦ by
      by_cases hzF : z ∈ F
      · let z' : ↥(F \ {y₀}) := ⟨z, hzF, hz⟩
        have hVz : V_fn z = B₁ := by
          simp [V_fn, preHitCost_eq_zero_of_mem κ cost₁ hzF, Set.mem_singleton_iff.not.mp hz]
        exact ⟨r_fn z', hr1 z', hVz ▸ hB_step z' B₁ (Finset.le_sup (Finset.mem_univ z'))⟩
      · refine ⟨1, le_rfl, ?_⟩
        simp only [Finset.sum_range_one, Function.iterate_zero, id_eq]; dsimp only [V_fn]
        rw [transitionOp_iterate_add_apply, hsmul_iter B₁ 1 z, Function.iterate_one, ← add_assoc,
          ← preHitCost_eq_add_of_notMem κ cost₁ hzF,
          Set.indicator_of_mem (s := {y₀}ᶜ) hz (1 : State P → ℝ≥0∞), Pi.one_apply, mul_one]
        exact add_le_add le_rfl (mul_le_of_le_one_right bot_le
          ((κ.transitionOp_mono (fun y ↦ Set.indicator_le_self _ _ y) z).trans (by simp)))) x
  refine lt_of_le_of_lt hle_V (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top hB₁_lt ?_⟩)
  · exact lt_of_le_of_lt (hJ_F_le x) ENNReal.ofReal_lt_top
  · exact lt_of_le_of_lt (Set.indicator_le_self _ _ x) ENNReal.one_lt_top
private lemma iSup_add_of_mono {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ M : ℕ, a M + b M) = (⨆ M : ℕ, a M) + ⨆ M : ℕ, b M :=
  le_antisymm (iSup_le fun M ↦ add_le_add (le_iSup a M) (le_iSup b M)) (by
    rw [ENNReal.iSup_add]; refine iSup_le fun i ↦ ?_; rw [ENNReal.add_iSup]
    exact iSup_le fun j ↦ le_iSup_of_le (max i j)
      (add_le_add (ha (le_max_left i j)) (hb (le_max_right i j))))
private lemma excursion_cost_ge_oneStep {P : SchedulingNetwork V}
    {κ : Kernel (State P) (State P)} [IsMarkovKernel κ]
    {zStar : State P} (hpr : κ.IsPositiveRecurrent zStar) (cost_f : State P → ℝ≥0∞) :
    cost_f zStar + κ.transitionOp (preHitCost κ {zStar} cost_f) zStar ≤
      ∫⁻ x, cost_f x ∂κ.excursionMeasure zStar := by
  set ν := κ.excursionMeasure zStar
  have : IsFiniteMeasure ν := hpr.isFiniteMeasure_excursionMeasure
  have hinv := hpr.isRecurrent.invariant_excursionMeasure
  have hself : ν {zStar} = 1 := Kernel.excursionMeasure_singleton_self κ zStar
  have hbdd : ∀ M N : ℕ, min (cost_f zStar) M +
      κ.transitionOp (preHitTrunc κ {zStar} (fun x ↦ min (cost_f x) M) N) zStar ≤
      ∫⁻ x, cost_f x ∂ν := fun M N ↦ by
    set c := fun x : State P ↦ min (cost_f x) M
    set J_N := preHitTrunc κ {zStar} c N; set J_N1 := preHitTrunc κ {zStar} c (N + 1)
    have hJN_le : ∀ k x, preHitTrunc κ {zStar} c k x ≤ (k : ℝ≥0∞) * M := fun k ↦ by
      induction k with
      | zero => simp [preHitTrunc]
      | succ k ih =>
        intro x; refine (Set.indicator_le_self _ _ x).trans ?_
        rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℝ≥0∞) 1, add_mul, one_mul]
        exact add_le_add (min_le_right _ _)
          ((κ.transitionOp_mono ih x).trans (by rw [Kernel.transitionOp_const]))
    have hIN_lt : ∫⁻ x, J_N x ∂ν < ⊤ := lt_of_le_of_lt (lintegral_mono (hJN_le N)) (by
      rw [MeasureTheory.lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.natCast_ne_top N).lt_top (ENNReal.natCast_ne_top M).lt_top) (measure_lt_top ν _))
    have hsplit : ∀ u : State P → ℝ≥0∞,
        ∫⁻ x, u x ∂ν = u zStar + ∫⁻ x in ({zStar}ᶜ : Set (State P)), u x ∂ν := fun u ↦ by
      rw [← lintegral_add_compl u (measurableSet_singleton zStar),
        lintegral_singleton, hself, mul_one]
    have hbind : ∫⁻ x, J_N x ∂ν = ∫⁻ x, κ.transitionOp J_N x ∂ν := by
      dsimp only [ν]; conv_lhs => rw [← hinv.def, Measure.lintegral_bind
        κ.measurable.aemeasurable (measurable_of_countable _).aemeasurable]
      rfl
    have hIN_inv := hbind.trans (hsplit _)
    have hcompl_eq : ∫⁻ x in ({zStar}ᶜ : Set (State P)), J_N1 x ∂ν =
        ∫⁻ x in ({zStar}ᶜ : Set (State P)), (c x + κ.transitionOp J_N x) ∂ν :=
      setLIntegral_congr_fun (measurableSet_singleton zStar).compl fun x hx ↦ by
        dsimp only [J_N1, preHitTrunc]; rw [Set.indicator_of_mem hx]
    have hIN1_eq : ∫⁻ x, J_N1 x ∂ν = (∫⁻ x in ({zStar}ᶜ : Set (State P)), c x ∂ν) +
        ∫⁻ x in ({zStar}ᶜ : Set (State P)), κ.transitionOp J_N x ∂ν := by
      rw [hsplit J_N1, show J_N1 zStar = 0 by simp [J_N1, preHitTrunc], zero_add, hcompl_eq,
        lintegral_add_left (measurable_of_countable _)]
    have hRN_lt := lt_of_le_of_lt (le_add_self.trans hIN_inv.symm.le) hIN_lt
    have hle_I := lintegral_mono (μ := ν) (preHitTrunc_mono κ {zStar} c (N := N))
    rw [hIN_inv, hIN1_eq] at hle_I
    have hc_le : min (cost_f zStar) M + κ.transitionOp J_N zStar ≤ ∫⁻ x, c x ∂ν := by
      rw [hsplit c]; exact add_le_add le_rfl ((ENNReal.add_le_add_iff_right hRN_lt.ne).mp hle_I)
    exact hc_le.trans (lintegral_mono fun _ ↦ min_le_left _ _)
  have hsup_min : ∀ a : ℝ≥0∞, (⨆ M : ℕ, min a (M : ℝ≥0∞)) = a := fun a ↦ by
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_; rcases eq_or_ne a ⊤ with rfl | ha
    · rw [top_le_iff, iSup_eq_top]; intro b hb
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨M, by rwa [min_eq_right le_top]⟩
    · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt ha; exact le_iSup_of_le M (min_eq_left hM.le).ge
  have hmono_M : ∀ k, Monotone fun M : ℕ ↦
      preHitTrunc κ {zStar} (fun y ↦ min (cost_f y) M) k := fun k ↦ by
    induction k with
    | zero => intro _ _ _ _; exact le_rfl
    | succ k ihk =>
      intro _ _ hij z; exact Set.indicator_le_indicator
        (add_le_add (min_le_min_left _ (Nat.cast_le.mpr hij)) (κ.transitionOp_mono (ihk hij) z))
  have htrunc_sup : ∀ N x, (⨆ M : ℕ, preHitTrunc κ {zStar} (fun y ↦ min (cost_f y) M) N x) =
      preHitTrunc κ {zStar} cost_f N x := fun N ↦ by
    induction N with
    | zero => simp [preHitTrunc]
    | succ N ih =>
      intro x; unfold preHitTrunc; by_cases hx : x = zStar
      · subst hx; simp
      · have hxc : x ∈ ({zStar}ᶜ : Set (State P)) := hx; simp only [Set.indicator_of_mem hxc]
        rw [iSup_add_of_mono (fun _ _ hij ↦ min_le_min_left _ (Nat.cast_le.mpr hij))
          (fun _ _ hij ↦ κ.transitionOp_mono (hmono_M N hij) x), hsup_min]; congr 1
        simp_rw [Kernel.transitionOp_apply]
        rw [← lintegral_iSup (fun _ ↦ measurable_of_countable _) fun _ _ hij y ↦ hmono_M N hij y]
        simp_rw [ih]
  have hmono_N : Monotone (preHitTrunc κ {zStar} cost_f) :=
    monotone_nat_of_le_succ fun _ ↦ preHitTrunc_mono κ {zStar} cost_f
  have hcost_sup : κ.transitionOp (preHitCost κ {zStar} cost_f) zStar =
      ⨆ N : ℕ, κ.transitionOp (preHitTrunc κ {zStar} cost_f N) zStar := by
    simp_rw [Kernel.transitionOp_apply]
    exact lintegral_iSup (fun _ ↦ measurable_of_countable _) fun _ _ hij y ↦ hmono_N hij y
  rw [hcost_sup, ENNReal.add_iSup]; refine iSup_le fun N ↦ ?_
  have htr_sup : (⨆ M : ℕ,
        κ.transitionOp (preHitTrunc κ {zStar} (fun y ↦ min (cost_f y) M) N) zStar) =
      κ.transitionOp (preHitTrunc κ {zStar} cost_f N) zStar := by
    simp_rw [Kernel.transitionOp_apply]
    rw [← lintegral_iSup (fun _ ↦ measurable_of_countable _) fun _ _ hij y ↦ hmono_M N hij y]
    simp_rw [htrunc_sup]
  rw [← hsup_min (cost_f zStar), ← htr_sup, ← iSup_add_of_mono
    (fun _ _ hij ↦ min_le_min_left _ (Nat.cast_le.mpr hij))
    (fun _ _ hij ↦ κ.transitionOp_mono (hmono_M N hij) zStar)]
  exact iSup_le fun M ↦ hbdd M N
private lemma stationaryAvgCost_le_of_poisson (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {g : ℝ} (hg_nn : 0 ≤ g) {hPos : State P → ℝ} (hhPos_nn : ∀ x, 0 ≤ hPos x)
    (hpoisson : ∀ x, g + hPos x = P.holdingCostFn x + P.policyOp θ hPos x) (x : State P) :
    P.stationaryAvgCost θ x ≤ ENNReal.ofReal g := by
  have hT_eq : ∀ T : ℕ, (T : ℝ) * g + hPos x =
      (∑ t ∈ Finset.range T, (P.policyOp θ)^[t] P.holdingCostFn x) +
        (P.policyOp θ)^[T] hPos x := fun T ↦ by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Function.iterate_succ_apply]
      have hL : (P.policyOp θ)^[T] (fun y ↦ g + hPos y) x = g + (P.policyOp θ)^[T] hPos x := by
        simpa [add_comm] using congrFun (P.policyOp_iterate_add_const θ hPos g T) x
      linarith [congrFun (congrArg (P.policyOp θ)^[T] (funext hpoisson)) x,
        congrFun (P.policyOp_iterate_add θ P.holdingCostFn (P.policyOp θ hPos) T) x]
  have htend : Tendsto (fun T : ℕ ↦ ENNReal.ofReal g + ENNReal.ofReal (hPos x / T)) atTop
      (𝓝 (ENNReal.ofReal g)) := by
    simpa using tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_const_nhds (x := hPos x)).div_atTop tendsto_natCast_atTop_atTop))
  rw [P.stationaryAvgCost_def, P.avgCost_def, ← htend.liminf_eq]; refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  rw [P.finiteHorizonCost_stationary_eq, ← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
      P.policyOp_iterate_nonneg θ P.holdingCostFn_nonneg t x, ← ENNReal.ofReal_natCast T,
    ← ENNReal.ofReal_div_of_pos hT_pos,
    ← ENNReal.ofReal_add hg_nn (div_nonneg (hhPos_nn x) hT_pos.le)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hT_pos).mpr (by
    linarith [hT_eq T, P.policyOp_iterate_nonneg θ hhPos_nn T x,
      show (g + hPos x / T) * T = (T : ℝ) * g + hPos x by field_simp [ne_of_gt hT_pos]]))
private lemma lintegral_excursionProb_le_stationaryAvgCost (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) {zStar : State P}
    (hpr_z : (P.policyKernel θ).IsPositiveRecurrent zStar)
    (hae_hit : ∀ y : State P, (P.policyKernel θ).Reaches zStar y →
      ∀ x : State P, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (P.policyKernel θ),
        hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤) (x : State P) :
    ∫⁻ y, ENNReal.ofReal (P.holdingCostFn y) ∂(P.policyKernel θ).excursionProbMeasure zStar ≤
      P.stationaryAvgCost θ x := by
  classical
  set κ := P.policyKernel θ; set π := κ.excursionProbMeasure zStar
  have : IsProbabilityMeasure π := hpr_z.isProbabilityMeasure_excursionProbMeasure
  have hπ_inv := hpr_z.invariant_excursionProbMeasure
  set cost_f : State P → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (P.holdingCostFn y)
  rw [lintegral_countable', tsum_eq_iSup_sum]; refine iSup_le fun S₀ ↦ ?_
  set L_fn : State P → ℝ := fun y ↦ (markovChainLaw (Measure.dirac x) κ).real
    {ω | hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤} * (κ.meanReturnTime y)⁻¹.toReal
  have hπ_dom : ∀ y : State P, π {y} ≤ ENNReal.ofReal (L_fn y) := fun y ↦ by
    by_cases hry : κ.Reaches zStar y
    · set s := {ω : ℕ → State P | hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤}
      have h0c : markovChainLaw (Measure.dirac x) κ sᶜ = 0 := ae_iff.mp (hae_hit y hry x)
      have h1 : markovChainLaw (Measure.dirac x) κ s = 1 := le_antisymm prob_le_one (by
        have hu := measure_union_le (μ := markovChainLaw (Measure.dirac x) κ) s sᶜ
        rwa [Set.union_compl_self, measure_univ, h0c, add_zero] at hu)
      dsimp only [L_fn]; rw [show (markovChainLaw (Measure.dirac x) κ).real s = 1 by
        simp [Measure.real, h1], one_mul, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr
        (ne_zero_of_lt (lt_of_lt_of_le zero_lt_one Kernel.one_le_meanReturnTime)))]
      exact ENNReal.le_inv_iff_mul_le.mpr (by
        simpa only [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, measure_univ] using
          Kernel.smul_excursionMeasure_le_of_invariant hπ_inv y Set.univ)
    · simp [π, Kernel.excursionProbMeasure_apply, nonpos_iff_eq_zero.mp (not_lt.mp
        (mt (Kernel.excursionMeasure_singleton_pos_iff_reaches zStar y).mp hry))]
  let termFn (y : State P) (T : ℕ) : ℝ≥0∞ := cost_f y * ENNReal.ofReal
    ((∫ ω, (TauCeti.visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / (T : ℝ)
        ∂markovChainLaw (Measure.dirac x) κ) * ((T : ℝ) / ((T + 1 : ℕ) : ℝ)))
  set v_seq : ℕ → ℝ≥0∞ := fun N ↦ if N = 0 then 0 else ∑ y ∈ S₀, termFn y (N - 1)
  have hv_le : ∀ N ≥ 2, v_seq N ≤ P.finiteHorizonCost θ.toAdmissible N x / (N : ℝ≥0∞) :=
    fun N hN2 ↦ by
      obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩; have hT1 : 1 ≤ T := by omega
      have hN0 : T + 1 ≠ 0 := by omega
      dsimp only [v_seq, termFn]; rw [ite_eq_right hN0, Nat.add_sub_cancel]
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      have hN_pos : (0 : ℝ) < (T + 1 : ℕ) := by positivity
      have hsum_int : ∀ m : ℕ, ∫⁻ ω, ∑ t ∈ Finset.range m, cost_f (ω t)
          ∂markovChainLaw (Measure.dirac x) κ =
          ∑ t ∈ Finset.range m, ∫⁻ ω, cost_f (ω t) ∂markovChainLaw (Measure.dirac x) κ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm => simp_rw [Finset.sum_range_succ]; rw [lintegral_add_left (by fun_prop), ihm]
      have hstep_sum : ∑ y ∈ S₀, cost_f y * (∑ t ∈ Finset.range T, ((κ ^ (t + 1)) x) {y}) ≤
          P.finiteHorizonCost θ.toAdmissible (T + 1) x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine (Finset.sum_le_sum fun t _ ↦ ?_).trans (by
          rw [P.finiteHorizonCost_def, P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
            hsum_int (T + 1), Finset.sum_range_succ']; exact le_self_add)
        rw [← MeasureTheory.lintegral_map (measurable_of_countable _) (measurable_pi_apply (t + 1)),
          Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ (t + 1)).measurable,
          lintegral_countable']
        exact Summable.sum_le_tsum S₀ (fun _ _ ↦ bot_le) CompleteLattice.summable
      rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hN0))
        (Or.inl (ENNReal.natCast_ne_top (T + 1))), Finset.sum_mul]
      refine (Finset.sum_le_sum fun y _ ↦ ?_).trans hstep_sum
      rw [mul_assoc]; refine mul_le_mul_right ?_ (cost_f y)
      have hint := κ.integral_visitCount_succ_markovChainLaw_dirac x y T
      have hdiv_eq : (∫ ω, (TauCeti.visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / (T : ℝ)
            ∂markovChainLaw (Measure.dirac x) κ) * ((T : ℝ) / ((T + 1 : ℕ) : ℝ)) *
          ((T + 1 : ℕ) : ℝ) = ∑ t ∈ Finset.range T, ((κ ^ (t + 1)) x).real {y} := by
        rw [MeasureTheory.integral_div, ← hint]; field_simp [ne_of_gt hT_pos, ne_of_gt hN_pos]
      have hnn_int := mul_nonneg (integral_nonneg (μ := markovChainLaw (Measure.dirac x) κ)
        fun ω ↦ div_nonneg (Nat.cast_nonneg (TauCeti.visitCount (fun k ↦ ω (k + 1)) y T))
          hT_pos.le) (div_nonneg hT_pos.le hN_pos.le)
      rw [← ENNReal.ofReal_natCast (T + 1), ← ENNReal.ofReal_mul hnn_int, hdiv_eq,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by dsimp [Measure.real]; exact ENNReal.toReal_nonneg]
      exact Finset.sum_le_sum fun _ _ ↦ le_of_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hterm_tend : ∀ y : State P,
      Tendsto (termFn y) atTop (𝓝 (cost_f y * ENNReal.ofReal (L_fn y))) := fun y ↦ by
    have ht1 := Measure.tendsto_integral_visitCount_div_markovChainLaw (Measure.dirac x) κ y
    have ht2 : Tendsto (fun T : ℕ ↦ (T : ℝ) / ((T + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      refine Tendsto.congr' (f₁ := fun T : ℕ ↦ 1 - 1 / ((T : ℝ) + 1)) ?_ (by
        simpa using tendsto_const_nhds (x := (1 : ℝ)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
      filter_upwards [eventually_ge_atTop 1] with T _
      rw [Nat.cast_add, Nat.cast_one]; field_simp [show (T : ℝ) + 1 ≠ 0 by positivity]; ring
    exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto (L_fn y)).comp
      (by simpa [L_fn] using ht1.mul ht2)) (Or.inr ENNReal.ofReal_ne_top)
  have hsum_tend : ∀ S : Finset (State P), Tendsto (fun T ↦ ∑ y ∈ S, termFn y T) atTop
      (𝓝 (∑ y ∈ S, cost_f y * ENNReal.ofReal (L_fn y))) := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp
    | insert y S hy ih => simp_rw [Finset.sum_insert hy]; exact (hterm_tend y).add ih
  have htend_v : Tendsto v_seq atTop (𝓝 (∑ y ∈ S₀, cost_f y * ENNReal.ofReal (L_fn y))) := by
    rw [← tendsto_add_atTop_iff_nat 1, show (fun T : ℕ ↦ v_seq (T + 1)) =
      fun T ↦ ∑ y ∈ S₀, termFn y T by funext T; simp [v_seq]]; exact hsum_tend S₀
  refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_right (hπ_dom y) (cost_f y)).trans
    (htend_v.liminf_eq.symm.le.trans ?_)
  rw [P.stationaryAvgCost_def, P.avgCost_def]; refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2 using hv_le N hN2
private lemma preHitCost_and_posRec_of_reaches (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (hdrift : HasHomMultiStepDrift P θ) {y₀ : State P}
    (hy₀ : ∀ x : State P, (P.policyKernel θ).Reaches x y₀) :
    (∀ x, preHitCost (P.policyKernel θ) {y₀}
        (fun y ↦ 1 + ENNReal.ofReal (P.holdingCostFn y)) x < ⊤) ∧
      (P.policyKernel θ).IsPositiveRecurrent y₀ ∧
      ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (P.policyKernel θ),
        hittingAfter (fun n ω ↦ ω n) {y₀} 0 ω ≠ ⊤ := by
  set κ := P.policyKernel θ; set cost₁ := fun y : State P ↦ 1 + ENNReal.ofReal (P.holdingCostFn y)
  have hpre := preHitCost_singleton_lt_top_of_reaches P θ hdrift hy₀
  have hm_lt : ∀ x, κ.meanHittingTime x y₀ < ⊤ := fun x ↦ by
    rw [Kernel.meanHittingTime_def]
    refine lt_of_le_of_lt (κ.meanSetHittingTime_le_of_superharmonic (measurableSet_singleton y₀)
      (g := preHitCost κ {y₀} cost₁) (measurable_of_countable _) (fun z hz ↦ ?_) x) (hpre x)
    rw [preHitCost_eq_add_of_notMem κ cost₁ hz, Kernel.transitionOp_apply]
    exact add_le_add le_self_add le_rfl
  have hpos_rec : κ.IsPositiveRecurrent y₀ := by
    rw [Kernel.isPositiveRecurrent_iff, κ.meanReturnTime_eq_one_add_lintegral_meanHittingTime,
      P.lintegral_policyKernel_eq_sum]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun y _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm_lt y)⟩
  refine ⟨hpre, hpos_rec, fun x ↦ ?_⟩
  have hlt : ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {y₀} 0 ω)
      ∂markovChainLaw (Measure.dirac x) κ < ⊤ := by
    rw [← κ.meanSetHittingTime_def {y₀} x, ← Kernel.meanHittingTime_def]; exact hm_lt x
  have hfn : Measurable fun ω : ℕ → State P ↦
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {y₀} 0 ω) :=
    (measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton y₀)).measurable'
  filter_upwards [ae_lt_top hfn hlt.ne] with ω hω htop
  exact lt_irrefl ⊤ ((show ENat.toENNReal (hittingAfter (fun n (w : ℕ → State P) ↦ w n) {y₀} 0 ω) =
    ⊤ by rw [htop]; rfl) ▸ hω)

/-- **Foster–Lyapunov and reachability stability criterion**: if a stationary policy $\theta$ on a
homogeneous network reaches every empty demand-point state $(i, \mathbf{0})$ from every state and
admits a multi-step quadratic drift bound outside a bounded-workload ball, then $\theta$ visits
every demand point infinitely often almost surely and achieves a finite state-independent average
holding cost. -/
theorem SchedulingNetwork.stable_and_infinite_visits_of_multiStep_drift
    (P : SchedulingNetwork V) (hhom : P.IsHomogeneous) (θ : StationaryPolicy P)
    (hreach : ∀ (x : State P) (i : P.DemandPoint), (P.policyKernel θ).Reaches x ⟨(i : V), 0⟩)
    (hdrift : ∃ (BStar K_U : ℝ), 0 < BStar ∧ 0 < K_U ∧ ∀ x₀ : State P, BStar ≤ P.homWorkload x₀ →
      ∃ T : ℕ, 1 ≤ T ∧ (∑ t ∈ Finset.range T, (P.policyOp θ)^[t] (fun y ↦ 1 + P.holdingCostFn y) x₀)
        + (P.policyOp θ)^[T] (fun y ↦ K_U * P.homWorkload y ^ 2) x₀ ≤ K_U * P.homWorkload x₀ ^ 2) :
    (∀ (x : State P) (i : P.DemandPoint),
      ∀ᵐ ω ∂P.policyTrajMeasure θ.toAdmissible x, {t : ℕ | (ω t).loc = (i : V)}.Infinite) ∧
      P.IsStablePolicy θ := by
  classical
  set κ := P.policyKernel θ; refine ⟨fun x i ↦ ?_, ?_⟩
  · rcases preHitCost_and_posRec_of_reaches P θ hdrift (fun y ↦ hreach y i) with ⟨_, hpr_i, hae_i⟩
    rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
    filter_upwards [Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top (Measure.dirac x) κ
      (Kernel.isRecurrent_iff.mp hpr_i.isRecurrent), hae_i x] with ω hinf hhit
    exact (hinf hhit).mono fun t ht ↦ congrArg State.loc ht
  · set zStar : State P := ⟨(P.defaultDemandPoint : V), 0⟩
    rcases preHitCost_and_posRec_of_reaches P θ hdrift (fun y ↦ hreach y P.defaultDemandPoint) with
      ⟨hpre_z, hpr_z, _⟩
    set cost_f : State P → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (P.holdingCostFn y)
    have htrunc_c (c₁ c₂ : State P → ℝ≥0∞) (hle : ∀ y, c₁ y ≤ c₂ y) :
        ∀ M y, preHitTrunc κ {zStar} c₁ M y ≤ preHitTrunc κ {zStar} c₂ M y := fun M ↦ by
      induction M with
      | zero => intro _; exact le_rfl
      | succ M ih =>
        intro y; exact Set.indicator_le_indicator (add_le_add (hle y) (κ.transitionOp_mono ih y))
    have hpre_f_lt : ∀ x, preHitCost κ {zStar} cost_f x < ⊤ := fun x ↦
      lt_of_le_of_lt (iSup_mono fun N ↦ htrunc_c _ _ (fun _ ↦ le_add_self) N x) (hpre_z x)
    have hm_eq_pre : ∀ x, κ.meanHittingTime x zStar = preHitCost κ {zStar} 1 x := fun x ↦ by
      rw [Kernel.meanHittingTime_def]; refine le_antisymm
        (κ.meanSetHittingTime_le_of_superharmonic (measurableSet_singleton zStar)
          (g := preHitCost κ {zStar} 1) (measurable_of_countable _) (fun z hz ↦ by
            rw [preHitCost_eq_add_of_notMem κ 1 hz, Kernel.transitionOp_apply, Pi.one_apply]) x)
        (iSup_le fun N ↦ ?_)
      suffices ∀ y, preHitTrunc κ {zStar} 1 N y ≤ κ.meanSetHittingTime {zStar} y from this x
      induction N with
      | zero => simp [preHitTrunc]
      | succ N ih =>
        intro y; by_cases hy : y = zStar
        · subst hy; simp [preHitTrunc]
        · have hyc : y ∈ ({zStar}ᶜ : Set (State P)) := hy
          simp only [preHitTrunc, Set.indicator_of_mem hyc, Pi.one_apply]
          rw [κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton zStar) hy]
          exact add_le_add le_rfl (lintegral_mono ih)
    have hm_lt : ∀ x, κ.meanHittingTime x zStar < ⊤ := fun x ↦
      lt_of_le_of_lt (hm_eq_pre x ▸ iSup_mono fun N ↦ htrunc_c _ _ (fun _ ↦ le_self_add) N x)
        (hpre_z x)
    set J := fun x : State P ↦ (preHitCost κ {zStar} cost_f x).toReal
    set m := fun x : State P ↦ (κ.meanHittingTime x zStar).toReal
    have hJ_nn : ∀ x, 0 ≤ J x := fun _ ↦ ENNReal.toReal_nonneg
    have hm_nn : ∀ x, 0 ≤ m x := fun _ ↦ ENNReal.toReal_nonneg
    have htoReal : ∀ {u : State P → ℝ≥0∞}, (∀ y, u y < ⊤) → ∀ x,
        (∫⁻ y, u y ∂(κ x)).toReal = P.policyOp θ (fun y ↦ (u y).toReal) x := fun hu x ↦ by
      rw [P.lintegral_policyKernel_eq_sum, ENNReal.toReal_sum fun y _ ↦
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu y)).ne, P.policyOp_def, P.stepExpect_def]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.stepProb_nonneg x (θ x) y)]
    have hJ_step : ∀ x ≠ zStar, J x = P.holdingCostFn x + P.policyOp θ J x := fun x hx ↦ by
      have heq := preHitCost_eq_add_of_notMem κ cost_f fun h ↦ hx (Set.mem_singleton_iff.mp h)
      have htr := lt_of_le_of_lt (le_add_self.trans heq.symm.le) (hpre_f_lt x)
      dsimp only [J]; rw [heq, ENNReal.toReal_add ENNReal.ofReal_ne_top htr.ne,
        ENNReal.toReal_ofReal (P.holdingCostFn_nonneg x), Kernel.transitionOp_apply,
        htoReal hpre_f_lt]
    have hm_step : ∀ x ≠ zStar, m x = 1 + P.policyOp θ m x := fun x hx ↦ by
      have heq := κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton zStar)
        fun h ↦ hx (Set.mem_singleton_iff.mp h)
      simp_rw [← Kernel.meanHittingTime_def] at heq
      have htr := lt_of_le_of_lt (le_add_self.trans heq.symm.le) (hm_lt x)
      dsimp only [m]; rw [heq, ENNReal.toReal_add ENNReal.one_ne_top htr.ne, ENNReal.toReal_one]
      exact congrArg (1 + ·) (htoReal hm_lt x)
    set MStar : ℝ := (κ.meanReturnTime zStar).toReal
    have hMStar_eq : MStar = 1 + P.policyOp θ m zStar := by
      have heq := κ.meanReturnTime_eq_one_add_lintegral_meanHittingTime zStar
      have htr := lt_of_le_of_lt (le_add_self.trans heq.symm.le)
        hpr_z.meanReturnTime_lt_top
      dsimp only [MStar]; rw [heq, ENNReal.toReal_add ENNReal.one_ne_top htr.ne,
        ENNReal.toReal_one, htoReal hm_lt]
    have hMStar_ge1 : 1 ≤ MStar := by
      have hnn := P.policyOp_iterate_nonneg θ hm_nn 1 zStar; rw [Function.iterate_one] at hnn
      linarith
    set CStar : ℝ := P.holdingCostFn zStar + P.policyOp θ J zStar
    have hCStar_nn : 0 ≤ CStar := by
      have hnn := P.policyOp_iterate_nonneg θ hJ_nn 1 zStar; rw [Function.iterate_one] at hnn
      linarith [P.holdingCostFn_nonneg zStar]
    set g : ℝ := CStar / MStar; have hg_nn : 0 ≤ g := div_nonneg hCStar_nn (by linarith)
    set h : State P → ℝ := fun x ↦ J x - g * m x
    have hpoisson : ∀ x, g + h x = P.holdingCostFn x + P.policyOp θ h x := fun x ↦ by
      have hop : P.policyOp θ h x = P.policyOp θ J x - g * P.policyOp θ m x := by
        rw [show h = fun y ↦ J y + (-g) * m y from funext fun _ ↦ by ring,
          P.policyOp_add, P.policyOp_smul]; ring
      rw [hop]; by_cases hx : x = zStar
      · subst hx; have hz : h zStar = 0 := by
          simp [h, J, m, preHitCost_eq_zero_of_mem κ cost_f (Set.mem_singleton _)]
        have hgm : g * MStar = CStar := div_mul_cancel₀ CStar (by linarith : MStar ≠ 0)
        rw [hz]; rw [hMStar_eq] at hgm; dsimp only [CStar] at hgm; linarith
      · have hex : h x = J x - g * m x := rfl; rw [hex, hJ_step x hx, hm_step x hx]; ring
    set F_g : Set (State P) := {y | P.homWorkload y < g / (P.homCost * P.homMu) + 1} ∪ {zStar}
    let _ : Fintype ↥F_g :=
      ((finite_setOf_homWorkload_lt P _).union (Set.finite_singleton _)).fintype
    set Q : ℝ := Finset.univ.sup' ⟨⟨zStar, Or.inr rfl⟩, Finset.mem_univ _⟩ fun y : ↥F_g ↦ g * m y.1
    have hQ_nn : 0 ≤ Q := le_trans (mul_nonneg hg_nn (hm_nn zStar))
      (Finset.le_sup' (fun y : ↥F_g ↦ g * m y.1) (Finset.mem_univ ⟨zStar, Or.inr rfl⟩))
    have hh_ge : ∀ x, -Q ≤ h x := fun x ↦ by
      have htrunc_le : ∀ (N : ℕ) (z : State P), ENNReal.ofReal g * preHitTrunc κ {zStar} 1 N z ≤
          preHitCost κ {zStar} cost_f z + ENNReal.ofReal Q := fun N ↦ by
        induction N with
        | zero => simp [preHitTrunc]
        | succ N ih =>
          intro z; by_cases hzF : z ∈ F_g
          · have h1 : preHitTrunc κ {zStar} 1 (N + 1) z ≤ κ.meanHittingTime z zStar := by
              rw [hm_eq_pre]; exact le_iSup (fun M ↦ preHitTrunc κ {zStar} 1 M z) (N + 1)
            have h2 : ENNReal.ofReal g * κ.meanHittingTime z zStar ≤ ENNReal.ofReal Q := by
              rw [← ENNReal.ofReal_toReal (hm_lt z).ne, ← ENNReal.ofReal_mul hg_nn]
              exact ENNReal.ofReal_le_ofReal
                (Finset.le_sup' (fun y : ↥F_g ↦ g * m y.1) (Finset.mem_univ ⟨z, hzF⟩))
            exact ((mul_le_mul_right h1 (ENNReal.ofReal g)).trans h2).trans le_add_self
          · have hz_ne : z ∉ ({zStar} : Set (State P)) := fun hz ↦ hzF (Or.inr hz)
            have hgf : g ≤ P.holdingCostFn z := by
              have hw : g / (P.homCost * P.homMu) + 1 ≤ P.homWorkload z :=
                not_lt.mp fun hlt ↦ hzF (Or.inl hlt)
              rw [hhom.holdingCostFn_eq_mul_homWorkload]
              have hcm := mul_pos P.homCost_pos P.homMu_pos
              have := mul_le_mul_of_nonneg_left hw hcm.le
              rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hcm), mul_one] at this; linarith
            simp only [preHitTrunc, Set.mem_compl_iff, hz_ne, not_false_eq_true,
              Set.indicator_of_mem, Pi.one_apply, mul_add, mul_one]
            rw [Kernel.transitionOp_apply,
              ← lintegral_const_mul (ENNReal.ofReal g) (measurable_of_countable _),
              preHitCost_eq_add_of_notMem κ cost_f hz_ne, add_assoc]
            exact add_le_add (ENNReal.ofReal_le_ofReal hgf) ((lintegral_mono ih).trans (by
              rw [lintegral_add_left (measurable_of_countable _), Kernel.transitionOp_apply,
                MeasureTheory.lintegral_const, measure_univ, mul_one]))
      have hsup : ENNReal.ofReal g * κ.meanHittingTime x zStar ≤ ENNReal.ofReal (J x + Q) := by
        rw [hm_eq_pre, preHitCost, ENNReal.mul_iSup, ENNReal.ofReal_add (hJ_nn x) hQ_nn,
          ENNReal.ofReal_toReal (hpre_f_lt x).ne]; exact iSup_le fun N ↦ htrunc_le N x
      rw [← ENNReal.ofReal_toReal (hm_lt x).ne, ← ENNReal.ofReal_mul hg_nn] at hsup
      have := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hJ_nn x) hQ_nn)).mp hsup
      have hex : h x = J x - g * m x := rfl; linarith
    have hpoisson_pos : ∀ x, g + (h x + Q) =
        P.holdingCostFn x + P.policyOp θ (fun y ↦ h y + Q) x := fun x ↦ by
      linarith [hpoisson x, show P.policyOp θ (fun y ↦ h y + Q) x = P.policyOp θ h x + Q by
        simpa using congrFun (P.policyOp_iterate_add_const θ h Q 1) x]
    have hg_le_π : ENNReal.ofReal g ≤ ∫⁻ y, cost_f y ∂κ.excursionProbMeasure zStar := by
      have hJ_op_nn : 0 ≤ P.policyOp θ J zStar := by
        simpa using P.policyOp_iterate_nonneg θ hJ_nn 1 zStar
      have hC_eq : ENNReal.ofReal CStar =
          cost_f zStar + κ.transitionOp (preHitCost κ {zStar} cost_f) zStar := by
        dsimp only [CStar]; rw [ENNReal.ofReal_add (P.holdingCostFn_nonneg _) hJ_op_nn,
          Kernel.transitionOp_apply, P.lintegral_policyKernel_eq_sum]
        congr 1; rw [P.policyOp_def, P.stepExpect_def,
          ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (P.stepProb_nonneg _ _ _) (hJ_nn y)]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [ENNReal.ofReal_mul (P.stepProb_nonneg _ _ _), ENNReal.ofReal_toReal (hpre_f_lt y).ne]
      rw [Kernel.excursionProbMeasure_def, lintegral_smul_measure, smul_eq_mul,
        ← ENNReal.ofReal_toReal hpr_z.meanReturnTime_ne_top,
        ENNReal.ofReal_div_of_pos (by linarith : 0 < MStar), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_right (hC_eq ▸ excursion_cost_ge_oneStep hpr_z cost_f) _
    rw [P.isStablePolicy_iff]; exact ⟨g, hg_nn, fun x ↦ le_antisymm
      (stationaryAvgCost_le_of_poisson P θ hg_nn (fun y ↦ by linarith [hh_ge y]) hpoisson_pos x)
      (hg_le_π.trans (lintegral_excursionProb_le_stationaryAvgCost P θ hpr_z (fun y hry x ↦
        (preHitCost_and_posRec_of_reaches P θ hdrift fun w ↦
          (hreach w P.defaultDemandPoint).trans hry).2.2 x) x))⟩
end StationaryPoisson
end Papers.arxiv_2509_06578
