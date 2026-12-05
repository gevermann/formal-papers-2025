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
public import Papers.arxiv_2505_05613.AdaptivePrivacy
public import Papers.arxiv_2505_05613.Concentration
public import PaperLib.InformationTheory.DifferentialPrivacy.Replicability
public import PaperLib.Probability.Coupling.MaximalCoupling
public import TauCeti.Topology.Instances.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
/-!
# Asymptotic Regret Lower Bound under Global Differential Privacy

Formalizes Section 3 and Appendix C of `arXiv:2505.05613v1`: maximal couplings, the coupled bandit
environment $\gamma$ and reward-stack bridge, the double-change-of-environment and concentration
lemmas, the asymptotic regret lower bound for consistent $\epsilon$-global DP policies, the class
form via `classInfTransportDiv`, and a counterexample showing $\mu^\star(\nu) < 1$ is required.

## Main declarations
- Maximal couplings (Def. 6): `dobrushinCoupling_marginal_and_tvDist`, `bernoulliMaxCoupling`,
  `isDiscreteCoupling_bernoulliMaxCoupling`, `couplingDisagreementProb_bernoulliMaxCoupling`.
- Coupled environment & bridge: `coupledInteractionDist`, `sum_coupledInteractionDist_eq_one`,
  `sum_coupledInteractionDist_action_event`, `coupledStackPMF`,
  `sum_coupledInteractionDist_eq_sum_coupledStackPMF`.
- Appendix C Lemmas 15–17: `bernoulliLLR`, `doubleChange_event_bound`,
  `doubleChange_consistency_bound`, `tendsto_coupled_omega_inter_L_inter_A_compl`,
  `tendsto_coupled_omega_inter_L_compl`.
- Theorem 5 & Implication (c): `eventually_le_expectedPulls_div_log`,
  `le_liminf_expectedPulls_div_log`, `eventually_le_regret_div_log`, `regret_lower_bound_viewDPOn`,
  `regret_lower_bound_viewDP`, `regret_lower_bound_tableDP`,
  `regret_lower_bound_adaptiveContinualPureDP`, `bernoulliClass`,
  `classInfTransportDiv_bernoulliClass_eq`, `regret_lower_bound_classInfTransportDiv`.
- Counterexample ($\mu^\star(\nu) = 1$): `boundaryCounterexamplePolicy`,
  `exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one`.

## Source correspondence & errata
Matches `sections/lower_bound.tex` (Def. 6 `\label{def:max_coup}`, Thm. 5 `\label{thm:low_bound}`,
Implication (c), Step 1) and `appendix/lb_proof.tex` (Appendix C, Lemmas 15–17
`\label{lem:doub_env}`). Theorem 5 of
`arXiv:2505.05613v1` omits $\mu^\star(\nu) < 1$; on $\nu = (1, 0)$, `boundaryCounterexamplePolicy`
satisfies pure $\epsilon$-DP and consistency over all $2$-armed Bernoulli bandits while achieving
$\mathrm{Reg}_T/\log T \to 0$.
-/
@[expose] public section
namespace Papers.arxiv_2505_05613
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval
/-! ### 1. Maximal Couplings -/
section MaximalCouplings
/-- Measure-theoretic maximal coupling properties for `ProbabilityTheory.dobrushinCoupling`. -/
theorem dobrushinCoupling_marginal_and_tvDist {X : Type*} [MeasurableSpace X] [MeasurableEq X] (P Q
    : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : IsMaximalCoupling
    (dobrushinCoupling P Q) P Q ∧ (∀ A : Set X, MeasurableSet A → (dobrushinCoupling P Q) (A ×ˢ
    Set.univ) = P A) ∧ (∀ A : Set X, MeasurableSet A → (dobrushinCoupling P Q) (Set.univ ×ˢ A) = Q
    A) ∧ (dobrushinCoupling P Q).real (Set.diagonal X)ᶜ = tvDist P Q / 2 ∧ (dobrushinCoupling P
    Q).real (Set.diagonal X)ᶜ = ⨅ c : TauCeti.Coupling (⟨P, ‹_›⟩ : ProbabilityMeasure X) ⟨Q, ‹_›⟩,
    (c.1 : Measure (X × X)).real (diagonal X)ᶜ := by
  have hm : P Set.univ = Q Set.univ := by simp
  have hmax := isMaximalCoupling_dobrushinCoupling hm
  have htv := two_mul_dobrushinCoupling_real_compl_diagonal hm
  have hinf := tvDist_eq_two_mul_iInf_coupling (⟨P, ‹_›⟩ : ProbabilityMeasure X) ⟨Q, ‹_›⟩
  change tvDist P Q = _ at hinf; exact ⟨hmax, fun _ hA ↦ hmax.isCoupling.measure_prod_univ hA,
    fun _ hA ↦ hmax.isCoupling.measure_univ_prod hA, by linarith, by linarith⟩
/-- Discrete maximal coupling of `bernoulliPMF p` and `bernoulliPMF q` on `Bool × Bool`. -/
noncomputable def bernoulliMaxCoupling (p q : ℝ) : Bool × Bool → ℝ :=
  InformationTheory.maximalCoupling (bernoulliPMF p) (bernoulliPMF q)
/-- Exact discrete TV distance `finTvDist (bernoulliPMF p) (bernoulliPMF q) = |p - q|`. -/
@[simp] theorem finTvDist_bernoulliPMF (p q : ℝ) :
    finTvDist (bernoulliPMF p) (bernoulliPMF q) = |p - q| := by
  rw [finTvDist_apply, Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_false, bernoulliPMF_true,
    bernoulliPMF_false, show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]; ring
/-- `bernoulliMaxCoupling p q` is a discrete coupling of `bernoulliPMF p` and `bernoulliPMF q`. -/
theorem isDiscreteCoupling_bernoulliMaxCoupling {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    IsDiscreteCoupling (bernoulliMaxCoupling p q) (bernoulliPMF p) (bernoulliPMF q) :=
  isDiscreteCoupling_maximalCoupling (isProbDist_bernoulliPMF hp) (isProbDist_bernoulliPMF hq)
/-- Nonnegativity of `bernoulliMaxCoupling p q` for `p, q ∈ [0, 1]`. -/
theorem bernoulliMaxCoupling_nonneg {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (x : Bool × Bool) : 0 ≤ bernoulliMaxCoupling p q x :=
  (isDiscreteCoupling_bernoulliMaxCoupling hp hq).nonneg x
/-- `bernoulliMaxCoupling p q` is a probability distribution on `Bool × Bool`. -/
theorem isProbDist_bernoulliMaxCoupling {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    IsProbDist (bernoulliMaxCoupling p q) :=
  isProbDist_maximalCoupling (isProbDist_bernoulliPMF hp) (isProbDist_bernoulliPMF hq)
/-- First marginal identity for `bernoulliMaxCoupling p q`. -/
theorem sum_bernoulliMaxCoupling_snd {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) (b : Bool) :
    ∑ b' : Bool, bernoulliMaxCoupling p q (b, b') = bernoulliPMF p b :=
  sum_maximalCoupling_snd (isProbDist_bernoulliPMF hp) (isProbDist_bernoulliPMF hq) b
/-- Second marginal identity for `bernoulliMaxCoupling p q`. -/
theorem sum_bernoulliMaxCoupling_fst {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) (b' : Bool) :
    ∑ b : Bool, bernoulliMaxCoupling p q (b, b') = bernoulliPMF q b' :=
  sum_maximalCoupling_fst (isProbDist_bernoulliPMF hp) (isProbDist_bernoulliPMF hq) b'
/-- Disagreement probability `couplingDisagreementProb (bernoulliMaxCoupling p q) = |p - q|`. -/
theorem couplingDisagreementProb_bernoulliMaxCoupling {p q : ℝ} (hp : p ∈ Icc 0 1)
    (hq : q ∈ Icc 0 1) : couplingDisagreementProb (bernoulliMaxCoupling p q) = |p - q| := by
  rw [bernoulliMaxCoupling, couplingDisagreementProb_maximalCoupling
    (isProbDist_bernoulliPMF hp) (isProbDist_bernoulliPMF hq), finTvDist_bernoulliPMF]
/-- Filtered-sum form of the disagreement probability of `bernoulliMaxCoupling p q`. -/
theorem sum_bernoulliMaxCoupling_ne {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) : ∑ x ∈
    Finset.univ.filter (fun x : Bool × Bool ↦ x.1 ≠ x.2), bernoulliMaxCoupling p q x = |p - q| := by
  rw [← couplingDisagreementProb_eq_sum_filter, couplingDisagreementProb_bernoulliMaxCoupling hp hq]
/-- Off-diagonal vanishing of `bernoulliMaxCoupling p p`. -/
theorem bernoulliMaxCoupling_self_ne (p : ℝ) {b b' : Bool} (hne : b ≠ b') :
    bernoulliMaxCoupling p p (b, b') = 0 := by
  simp [bernoulliMaxCoupling, maximalCoupling_eq_ite, hne]
end MaximalCouplings
/-! ### 2. Coupled Bandit Environment and Reward-Stack Bridge -/
section CoupledEnvironment
variable {K T : ℕ}
/-- Joint distribution `p_{γ π}(a, (r, r'))` of the coupled bandit environment `γ`. -/
noncomputable def coupledInteractionDist (π : BanditPolicy K T) (ν ν' : BernoulliBandit K)
    (h : (Fin T → Fin K) × (Fin T → Bool × Bool)) : ℝ :=
  viewMechanism π (fun s ↦ boolToReal (h.2 s).1) h.1 *
    ∏ t : Fin T, bernoulliMaxCoupling (ν.μ (h.1 t)) (ν'.μ (h.1 t)) (h.2 t)
/-- Nonnegativity of `coupledInteractionDist`. -/
theorem coupledInteractionDist_nonneg (π : BanditPolicy K T) (ν ν' : BernoulliBandit K)
    (h : (Fin T → Fin K) × (Fin T → Bool × Bool)) : 0 ≤ coupledInteractionDist π ν ν' h :=
  mul_nonneg (viewMechanism_nonneg π _ h.1) <| Finset.prod_nonneg fun t _ ↦
    bernoulliMaxCoupling_nonneg (ν.μ_mem_Icc (h.1 t)) (ν'.μ_mem_Icc (h.1 t)) (h.2 t)
private def piProdEquiv (T : ℕ) : (Fin T → Bool × Bool) ≃ (Fin T → Bool) × (Fin T → Bool) :=
  ⟨fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2), fun p t ↦ (p.1 t, p.2 t), fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- First-marginal identity recovering `bernoulliInteractionDist π ν`. -/
theorem sum_coupledInteractionDist_snd (π : BanditPolicy K T) (ν ν' : BernoulliBandit K) (a : Fin T
    → Fin K) (r : Fin T → Bool) : (∑ r' : Fin T → Bool, coupledInteractionDist π ν ν' (a, fun t ↦ (r
    t, r' t))) = bernoulliInteractionDist π ν (a, r) := by
  simp only [coupledInteractionDist, bernoulliInteractionDist_eq_viewMechanism_mul]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun t b' ↦ bernoulliMaxCoupling (ν.μ (a t)) (ν'.μ (a t)) (r t, b'))]
  exact congrArg (_ * ·) <| Finset.prod_congr rfl fun t _ ↦
    sum_bernoulliMaxCoupling_snd (ν.μ_mem_Icc (a t)) (ν'.μ_mem_Icc (a t)) (r t)
/-- Second-marginal identity when the policy evaluates on `r'`. -/
theorem sum_viewMechanism_snd_coupledMax_fst (π : BanditPolicy K T) (ν ν' : BernoulliBandit K)
    (a : Fin T → Fin K) (r' : Fin T → Bool) : (∑ r : Fin T → Bool, viewMechanism π (boolToReal ∘ r')
      a * ∏ t : Fin T, bernoulliMaxCoupling (ν.μ (a t)) (ν'.μ (a t)) (r t, r' t)) =
        bernoulliInteractionDist π ν' (a, r') := by
  rw [bernoulliInteractionDist_eq_viewMechanism_mul, ← Finset.mul_sum, ← Fintype.prod_sum
    (fun t b ↦ bernoulliMaxCoupling (ν.μ (a t)) (ν'.μ (a t)) (b, r' t))]
  exact congrArg (_ * ·) <| Finset.prod_congr rfl fun t _ ↦
    sum_bernoulliMaxCoupling_fst (ν.μ_mem_Icc (a t)) (ν'.μ_mem_Icc (a t)) (r' t)
/-- Marginalization of any `(a, r)`-dependent functional under `coupledInteractionDist`. -/
theorem sum_coupledInteractionDist_mul_fst (π : BanditPolicy K T) (ν ν' : BernoulliBandit K)
    (g : (Fin T → Fin K) × (Fin T → Bool) → ℝ) : (∑ h : (Fin T → Fin K) × (Fin T → Bool × Bool),
      coupledInteractionDist π ν ν' h * g (h.1, fun t ↦ (h.2 t).1)) =
        ∑ h, bernoulliInteractionDist π ν h * g h := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (piProdEquiv T).symm, Fintype.sum_prod_type]; refine Finset.sum_congr rfl
    fun r _ ↦ by change (∑ r' : Fin T → Bool, coupledInteractionDist π ν ν' (a, fun t ↦ (r t, r' t))
      * g (a, r)) = _; rw [← Finset.sum_mul, sum_coupledInteractionDist_snd]
/-- Total probability mass of `coupledInteractionDist π ν ν'` equals `1`. -/
theorem sum_coupledInteractionDist_eq_one [NeZero K] (π : BanditPolicy K T) (ν ν' : BernoulliBandit
    K) : ∑ h : (Fin T → Fin K) × (Fin T → Bool × Bool), coupledInteractionDist π ν ν' h = 1 := by
  simpa using (sum_coupledInteractionDist_mul_fst π ν ν' (fun _ ↦ 1)).trans
    (by simpa using sum_bernoulliInteractionDist_eq_one π ν)
/-- `coupledInteractionDist π ν ν'` is a probability distribution on augmented histories. -/
theorem isProbDist_coupledInteractionDist [NeZero K] (π : BanditPolicy K T)
    (ν ν' : BernoulliBandit K) : IsProbDist (coupledInteractionDist π ν ν') := isProbDist_iff.mpr
  ⟨coupledInteractionDist_nonneg π ν ν', sum_coupledInteractionDist_eq_one π ν ν'⟩
/-- Action-event marginalization of `coupledInteractionDist` to `bernoulliInteractionDist`. -/
theorem sum_coupledInteractionDist_action_event (π : BanditPolicy K T) (ν ν' : BernoulliBandit K) (P
    : (Fin T → Fin K) → Prop) [DecidablePred P] : (∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K)
    × (Fin T → Bool × Bool) ↦ P h.1), coupledInteractionDist π ν ν' h) = ∑ h ∈ Finset.univ.filter
    (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦ P h.1), bernoulliInteractionDist π ν h := by
  simpa [Finset.sum_filter] using sum_coupledInteractionDist_mul_fst π ν ν'
    (fun h ↦ if P h.1 then (1 : ℝ) else 0)
/-- Product PMF of an independent coupled reward stack `st : Fin K → Fin T → Bool × Bool`. -/
noncomputable def coupledStackPMF (ν ν' : BernoulliBandit K) (st : Fin K → Fin T → Bool × Bool) :
    ℝ := ∏ b : Fin K, ∏ s : Fin T, bernoulliMaxCoupling (ν.μ b) (ν'.μ b) (st b s)
/-- Nonnegativity of `coupledStackPMF`. -/
theorem coupledStackPMF_nonneg (ν ν' : BernoulliBandit K) (st : Fin K → Fin T → Bool × Bool) :
    0 ≤ coupledStackPMF ν ν' st := Finset.prod_nonneg fun b _ ↦ Finset.prod_nonneg fun s _ ↦
  bernoulliMaxCoupling_nonneg (ν.μ_mem_Icc b) (ν'.μ_mem_Icc b) (st b s)
/-- Reading a coupled reward stack `st` along trajectory `a` at index `pullCountBefore a t`. -/
def readCoupledStack (st : Fin K → Fin T → Bool × Bool) (a : Fin T → Fin K) : Fin T → Bool × Bool :=
  fun t ↦ st (a t) ⟨pullCountBefore a t, pullCountBefore_lt a t⟩
/-- Cylinder marginalization of `coupledStackPMF` along trajectory `a`. -/
theorem sum_filter_coupledStackPMF_eq (ν ν' : BernoulliBandit K) (a : Fin T → Fin K)
    (rr' : Fin T → Bool × Bool) : (∑ st ∈ Finset.univ.filter
      (fun st : Fin K → Fin T → Bool × Bool ↦ readCoupledStack st a = rr'), coupledStackPMF ν ν' st)
        = ∏ t : Fin T, bernoulliMaxCoupling (ν.μ (a t)) (ν'.μ (a t)) (rr' t) := by classical
  let φ : Fin T → Fin K × Fin T := fun t ↦ (a t, ⟨pullCountBefore a t, pullCountBefore_lt a t⟩)
  have hφ : Function.Injective φ := injective_arm_pullCountBefore a
  let s (p : Fin K × Fin T) : Finset (Bool × Bool) :=
    if h : ∃ t : Fin T, φ t = p then {rr' h.choose} else Finset.univ
  have hs_phi (t : Fin T) : s (φ t) = {rr' t} := by
    have hex : ∃ t', φ t' = φ t := ⟨t, rfl⟩
    rw [show s (φ t) = {rr' hex.choose} from dite_eq_left hex, hφ hex.choose_spec]
  rw [show (∑ st ∈ Finset.univ.filter (fun st : Fin K → Fin T → Bool × Bool ↦ readCoupledStack st a
      = rr'), coupledStackPMF ν ν' st) = ∑ f ∈ Fintype.piFinset s, ∏ p : Fin K × Fin T,
      bernoulliMaxCoupling (ν.μ p.1) (ν'.μ p.1) (f p) by
    rw [show Fintype.piFinset s = Finset.univ.filter (fun f : Fin K × Fin T → Bool × Bool ↦ ∀ t,
        f (φ t) = rr' t) by
      ext f; simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hf t ↦ Finset.mem_singleton.mp (hs_phi t ▸ hf (φ t)), fun hf p ↦ ?_⟩
      by_cases hex : ∃ t, φ t = p
      · obtain ⟨t, rfl⟩ := hex; rw [hs_phi t, Finset.mem_singleton, hf]
      · simp [s, hex], Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp (Equiv.curry (Fin K) (Fin T) _)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; by_cases h1 : ∀ t : Fin T, f (φ t) = rr' t
    · rw [ite_eq_left (funext h1 : readCoupledStack (Equiv.curry _ _ _ f) a = rr'), ite_eq_left h1]
      exact (Fintype.prod_prod_type
        (fun p : Fin K × Fin T ↦ bernoulliMaxCoupling (ν.μ p.1) (ν'.μ p.1) (f p))).symm
    · rw [ite_eq_right (fun h ↦ h1 (congrFun h) : ¬ readCoupledStack (Equiv.curry _ _ _ f) a = rr'),
        ite_eq_right h1], ← Finset.prod_univ_sum, ← Finset.prod_subset
      (Finset.subset_univ (Finset.univ.image φ)) fun p _ hp ↦ by
        rw [show s p = Finset.univ from dite_eq_right (by simpa [Finset.mem_image] using hp)]
        exact (isProbDist_bernoulliMaxCoupling (ν.μ_mem_Icc p.1) (ν'.μ_mem_Icc p.1)).sum_eq_one,
    Finset.prod_image fun _ _ _ _ h ↦ hφ h]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [hs_phi t, Finset.sum_singleton]
/-- Exact reward-stack expectation coupling for any randomized `BanditPolicy`. -/
theorem sum_coupledInteractionDist_eq_sum_coupledStackPMF (π : BanditPolicy K T) (ν ν' :
    BernoulliBandit K) (g : (Fin T → Fin K) × (Fin T → Bool × Bool) → ℝ) : (∑ h : (Fin T → Fin K)
    × (Fin T → Bool × Bool), coupledInteractionDist π ν ν' h * g h) = ∑ st : Fin K → Fin T → Bool ×
    Bool, coupledStackPMF ν ν' st * ∑ a : Fin T → Fin K, trajectoryProd π (fun a' s ↦ boolToReal
    (readCoupledStack st a' s).1) a * g (a, readCoupledStack st a) := by classical
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpart (st : Fin K → Fin T → Bool × Bool) : coupledStackPMF ν ν' st * (trajectoryProd π
      (fun a' s ↦ boolToReal (readCoupledStack st a' s).1) a * g (a, readCoupledStack st a)) =
      ∑ rr' : Fin T → Bool × Bool, if readCoupledStack st a = rr' then coupledStackPMF ν ν' st *
        (viewMechanism π (fun s ↦ boolToReal (rr' s).1) a * g (a, rr')) else 0 := by
    rw [Finset.sum_ite_eq Finset.univ (readCoupledStack st a), ite_eq_left (Finset.mem_univ _)]; rfl
  simp_rw [hpart]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun rr' _ ↦ by
    rw [← Finset.sum_filter, ← Finset.sum_mul, sum_filter_coupledStackPMF_eq,
      coupledInteractionDist]; ring
/-- Policy-elimination inequality reducing coupled-history events to stack-only events. -/
theorem sum_coupledInteractionDist_filter_le_stack [NeZero K] (π : BanditPolicy K T) (ν ν' :
    BernoulliBandit K) (E : (Fin T → Fin K) × (Fin T → Bool × Bool) → Prop) [DecidablePred E] (Q :
    (Fin K → Fin T → Bool × Bool) → Prop) [DecidablePred Q] (hImpl : ∀ st a, coupledStackPMF ν ν' st
    ≠ 0 → E (a, readCoupledStack st a) → Q st) : (∑ h ∈ Finset.univ.filter E, coupledInteractionDist
    π ν ν' h) ≤ ∑ st ∈ Finset.univ.filter Q, coupledStackPMF ν ν' st := by
  have heq := sum_coupledInteractionDist_eq_sum_coupledStackPMF π ν ν' (if E · then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at heq
  rw [← Finset.sum_filter] at heq; rw [heq, Finset.sum_filter]
  refine Finset.sum_le_sum fun st _ ↦ ?_; by_cases h0 : coupledStackPMF ν ν' st = 0
  · simp [h0]
  · split_ifs with hQ
    · let rfn := fun a' s ↦ boolToReal (readCoupledStack st a' s).1
      exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ ↦ by
        split_ifs <;> [exact le_rfl; exact trajectoryProd_nonneg π rfn a]).trans_eq
          (sum_trajectoryProd_eq_one π rfn fun s a a' ha ↦ by
            simp only [rfn, readCoupledStack, ha s le_rfl, Fin.ext (pullCountBefore_congr ha)
              (a := ⟨_, pullCountBefore_lt a s⟩) (b := ⟨_, pullCountBefore_lt a' s⟩)]))
        (coupledStackPMF_nonneg ν ν' st)).trans_eq (mul_one _)
    · simp [show ∀ a, ¬ E (a, readCoupledStack st a) from fun a hE ↦ hQ (hImpl st a h0 hE)]
/-- Marginalizing `coupledStackPMF ν ν'` onto a single arm `arm : Fin K`. -/
theorem sum_coupledStackPMF_arm_event (ν ν' : BernoulliBandit K) (arm : Fin K) (Q : (Fin T → Bool ×
    Bool) → Prop) [DecidablePred Q] : (∑ st ∈ Finset.univ.filter (fun st : Fin K → Fin T → Bool ×
    Bool ↦ Q (st arm)), coupledStackPMF ν ν' st) = ∑ y ∈ Finset.univ.filter Q, ∏ s : Fin T,
    bernoulliMaxCoupling (ν.μ arm) (ν'.μ arm) (y s) := by classical
  let s (b : Fin K) : Finset (Fin T → Bool × Bool) :=
    if b = arm then Finset.univ.filter Q else Finset.univ
  rw [show Finset.univ.filter (fun st : Fin K → Fin T → Bool × Bool ↦ Q (st arm)) =
      Fintype.piFinset s by
    ext st; simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h b ↦ by dsimp [s]; split_ifs with hb <;> [subst hb; skip] <;> simp [h],
      fun h ↦ by simpa [s] using h arm⟩,
    show (∑ st ∈ Fintype.piFinset s, coupledStackPMF ν ν' st) = ∏ b : Fin K, ∑ y ∈ s b, ∏ t : Fin T,
      bernoulliMaxCoupling (ν.μ b) (ν'.μ b) (y t) from (Finset.prod_univ_sum s fun b y ↦
        ∏ t : Fin T, bernoulliMaxCoupling (ν.μ b) (ν'.μ b) (y t)).symm,
    Finset.prod_eq_single arm (fun b _ hb ↦ by
      simp only [s, hb, ↓reduceIte]; rw [← Fintype.prod_sum
        (fun (_ : Fin T) x ↦ bernoulliMaxCoupling (ν.μ b) (ν'.μ b) x)]
      exact Finset.prod_eq_one fun _ _ ↦ (isProbDist_bernoulliMaxCoupling (ν.μ_mem_Icc b)
        (ν'.μ_mem_Icc b)).sum_eq_one) (fun h ↦ absurd (Finset.mem_univ arm) h)]; simp [s]
/-- Bijection of the arm-`arm` pull rounds with `Finset.range (pullCount arm a)`. -/
theorem sum_filter_eq_sum_range_pullCount (a : Fin T → Fin K) (arm : Fin K) {α : Type*}
    (st : Fin K → Fin T → α) (f : α → ℝ) : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ a t = arm),
      f (st (a t) ⟨pullCountBefore a t, pullCountBefore_lt a t⟩)) =
        ∑ s ∈ Finset.range (pullCount arm a), if h : s < T then f (st arm ⟨s, h⟩) else 0 := by
  set S : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ a t = arm)
  have hinj : Set.InjOn (pullCountBefore a) (S : Set (Fin T)) := fun _ ht₁ _ ht₂ hEq ↦
    injective_arm_pullCountBefore a (Prod.ext
      ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) (Fin.ext hEq))
  have himg : S.image (pullCountBefore a) = Finset.range (pullCount arm a) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun t ht ↦ by
      rw [Finset.mem_range, ← (Finset.mem_filter.mp ht).2]; exact pullCountBefore_lt_pullCount a t)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range]; rfl)
  rw [← himg, Finset.sum_image hinj]; exact Finset.sum_congr rfl fun t ht ↦ by
    simp [(Finset.mem_filter.mp ht).2, pullCountBefore_lt a t]
end CoupledEnvironment
/-! ### 3. Double Change of Environment and Maximal Concentration Lemmas -/
section AppendixBLemmas
variable {K T : ℕ}
/-- Log-likelihood ratio `log (bernoulliPMF p b / bernoulliPMF q b)`. -/
noncomputable def bernoulliLLR (p q : ℝ) (b : Bool) : ℝ :=
  Real.log (bernoulliPMF p b / bernoulliPMF q b)
/-- Diagonal vanishing `bernoulliLLR p p b = 0` for `p ∈ (0, 1)`. -/
theorem bernoulliLLR_self {p : ℝ} (hp : p ∈ Ioo 0 1) (b : Bool) : bernoulliLLR p p b = 0 := by
  have hpos : 0 < bernoulliPMF p b := by cases b <;> simp [hp.1, sub_pos.mpr hp.2]
  simp [bernoulliLLR, div_self hpos.ne']
/-- Exact change-of-measure identity for `bernoulliPMF` on `(0, 1)`. -/
theorem bernoulliPMF_eq_exp_bernoulliLLR_mul {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (b : Bool) : bernoulliPMF p b = Real.exp (bernoulliLLR p q b) * bernoulliPMF q b := by
  have hp0 : 0 < bernoulliPMF p b := by cases b <;> simp [hp.1, sub_pos.mpr hp.2]
  have hq0 : 0 < bernoulliPMF q b := by cases b <;> simp [hq.1, sub_pos.mpr hq.2]
  rw [bernoulliLLR, Real.exp_log (div_pos hp0 hq0), div_mul_cancel₀ _ hq0.ne']
/-- Expectation of `bernoulliLLR p q` under `bernoulliPMF p` equals `binaryKLDiv p q`. -/
theorem sum_bernoulliPMF_mul_bernoulliLLR (p q : ℝ) :
    ∑ b : Bool, bernoulliPMF p b * bernoulliLLR p q b = binaryKLDiv p q := by
  rw [Fintype.sum_bool]; simp [bernoulliLLR, binaryKLDiv_def]
/-- Pointwise change-of-measure bound along the double environment shift `ν → ν' → ν''`. -/
theorem doubleChange_event_bound (π : BanditPolicy K T) {ε α : ℝ} (hε : 0 ≤ ε)
    (hDP : IsViewDPOn (Icc 0 1) π ε) (ν ν' ν'' : BernoulliBandit K) (arm : Fin K)
    (hν' : ∀ b, b ≠ arm → ν'.μ b = ν.μ b) (hν'' : ∀ b, b ≠ arm → ν''.μ b = ν.μ b)
    (hμ' : ν'.μ arm ∈ Ioo 0 1) (hμ'' : ν''.μ arm ∈ Ioo 0 1) (n₂ : ℕ) :
    let Ω : (Fin T → Fin K) × (Fin T → Bool × Bool) → Prop := fun h ↦ pullCount arm h.1 ≤ n₂
    let L : (Fin T → Fin K) × (Fin T → Bool × Bool) → Prop := fun h ↦
      (hammingDist (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) : ℝ) ≤
        (1 + α) * (n₂ : ℝ) * |ν'.μ arm - ν.μ arm|
    let A : (Fin T → Fin K) × (Fin T → Bool × Bool) → Prop := fun h ↦
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm), bernoulliLLR (ν'.μ arm) (ν''.μ arm)
        (h.2 t).2) ≤ (1 + α) * (n₂ : ℝ) * binaryKLDiv (ν'.μ arm) (ν''.μ arm)
    (∑ h ∈ Finset.univ.filter (fun h ↦ Ω h ∧ L h ∧ A h), coupledInteractionDist π ν ν' h) ≤
      Real.exp ((1 + α) * (n₂ : ℝ) * (ε * |ν'.μ arm - ν.μ arm| +
        binaryKLDiv (ν'.μ arm) (ν''.μ arm))) * ∑ h ∈ Finset.univ.filter
          (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦ pullCount arm h.1 ≤ n₂),
            bernoulliInteractionDist π ν'' h := by classical
  intro Ω L A; set cTV := (1 + α) * (n₂ : ℝ) * |ν'.μ arm - ν.μ arm|
  set cKL := (1 + α) * (n₂ : ℝ) * binaryKLDiv (ν'.μ arm) (ν''.μ arm)
  let A' (h : (Fin T → Fin K) × (Fin T → Bool)) : Prop :=
    (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm),
      bernoulliLLR (ν'.μ arm) (ν''.μ arm) (h.2 t)) ≤ cKL
  have h1 : (∑ h ∈ Finset.univ.filter (fun h ↦ Ω h ∧ L h ∧ A h), coupledInteractionDist π ν ν' h) ≤
      Real.exp (ε * cTV) * ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
        pullCount arm h.1 ≤ n₂ ∧ A' h), bernoulliInteractionDist π ν' h := by
    refine le_trans (b := Real.exp (ε * cTV) * ∑ h ∈ Finset.univ.filter
        (fun h : (Fin T → Fin K) × (Fin T → Bool × Bool) ↦ pullCount arm h.1 ≤ n₂ ∧
          A' (h.1, fun t ↦ (h.2 t).2)), viewMechanism π (fun t ↦ boolToReal (h.2 t).2) h.1 *
            ∏ t : Fin T, bernoulliMaxCoupling (ν.μ (h.1 t)) (ν'.μ (h.1 t)) (h.2 t)) ?_
      (le_of_eq <| congrArg (Real.exp (ε * cTV) * ·) ?_)
    · rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hpn := Finset.prod_nonneg fun t (_ : t ∈ Finset.univ) ↦
        bernoulliMaxCoupling_nonneg (ν.μ_mem_Icc (h.1 t)) (ν'.μ_mem_Icc (h.1 t)) (h.2 t)
      split_ifs with h1 h2
      · rw [coupledInteractionDist, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
          ((hDP.viewMechanism_boolToReal_le_of_Icc (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) h.1
            ).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left h1.2.1 hε)) (viewMechanism_nonneg π _ h.1))) hpn
      · exact absurd ⟨h1.1, h1.2.2⟩ h2
      · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (viewMechanism_nonneg π _ h.1) hpn)
      · rfl
    · rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Equiv.sum_comp (piProdEquiv T).symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      change (∑ r : Fin T → Bool, if pullCount arm a ≤ n₂ ∧ A' (a, r') then viewMechanism π
        (boolToReal ∘ r') a * ∏ t : Fin T, bernoulliMaxCoupling (ν.μ (a t)) (ν'.μ (a t))
          (r t, r' t) else 0) = _
      split_ifs <;> [exact sum_viewMechanism_snd_coupledMax_fst π ν ν' a r'; simp]
  have h2 : (∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
        pullCount arm h.1 ≤ n₂ ∧ A' h), bernoulliInteractionDist π ν' h) ≤
      Real.exp cKL * ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
        pullCount arm h.1 ≤ n₂), bernoulliInteractionDist π ν'' h := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_le_sum fun h _ ↦ ?_
    split_ifs with ha hb
    · have hp_eq : ∏ t : Fin T, bernoulliPMF (ν'.μ (h.1 t)) (h.2 t) = Real.exp
          (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm), bernoulliLLR (ν'.μ arm)
            (ν''.μ arm) (h.2 t)) * ∏ t : Fin T, bernoulliPMF (ν''.μ (h.1 t)) (h.2 t) := by
        rw [Finset.sum_filter, Real.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ by split_ifs with ht <;>
          [exact ht ▸ bernoulliPMF_eq_exp_bernoulliLLR_mul hμ' hμ'' (h.2 t);
           simp [hν' (h.1 t) ht, hν'' (h.1 t) ht]]
      rw [bernoulliInteractionDist_eq_viewMechanism_mul,
        bernoulliInteractionDist_eq_viewMechanism_mul, hp_eq]
      have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha.2)
        (bernoulliInteractionDist_nonneg π ν'' h)
      rw [bernoulliInteractionDist_eq_viewMechanism_mul] at this; linarith
    · exact absurd ha.1 hb
    · exact mul_nonneg (Real.exp_nonneg _) (bernoulliInteractionDist_nonneg π ν'' h)
    · rfl
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))).trans_eq <| by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [cTV, cKL]; ring
/-- Markov inequality for `{pullCount arm a ≤ n₂}` via expected pulls of arms `b ≠ arm`. -/
theorem prob_pullCount_le_le_div (π : BanditPolicy K T) (ν'' : BernoulliBandit K) (arm :
    Fin K) {n₂ : ℕ} (hn₂ : (n₂ : ℝ) < (T : ℝ)) : (∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K)
    × (Fin T → Bool) ↦ pullCount arm h.1 ≤ n₂), bernoulliInteractionDist π ν'' h) ≤ (∑ b ∈
    Finset.univ.erase arm, expectedPulls π ν'' b) / ((T : ℝ) - (n₂ : ℝ)) := by
  rw [le_div_iff₀ (sub_pos.mpr hn₂), show ∑ b ∈ Finset.univ.erase arm, expectedPulls π ν'' b = ∑ h :
      (Fin T → Fin K) × (Fin T → Bool), bernoulliInteractionDist π ν'' h * ((T : ℝ) -
      (pullCount arm h.1 : ℝ)) by
    change ∑ b ∈ Finset.univ.erase arm, ∑ h, bernoulliInteractionDist π ν'' h *
      (pullCount b h.1 : ℝ) = _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; have hp := Finset.add_sum_erase Finset.univ
      (fun b : Fin K ↦ (pullCount b h.1 : ℝ)) (Finset.mem_univ arm)
    rw [sum_pullCount] at hp; linarith, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun h _ ↦ ?_; have hnn := bernoulliInteractionDist_nonneg π ν'' h
  split_ifs with hle
  · exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_le (α := ℝ).mpr hle]) hnn
  · exact mul_nonneg hnn (sub_nonneg.mpr (Nat.cast_le.mpr (pullCount_le arm h.1)))
/-- Consistency implies expected pulls of suboptimal arms `b ≠ arm` on `ν''` is `o(T^a)`. -/
theorem tendsto_sum_erase_expectedPulls_div_rpow [NeZero K] {π : ∀ T : ℕ, BanditPolicy K T}
    (hCons : IsConsistentPolicySeq π univ) (ν'' : BernoulliBandit K) (arm : Fin K)
    (huniq : ∀ b : Fin K, b ≠ arm → ν''.μ b < ν''.μ arm) {a : ℝ} (ha : 0 < a) : Tendsto (fun T : ℕ ↦
      (∑ b ∈ Finset.univ.erase arm, expectedPulls (π T) ν'' b) / (T : ℝ) ^ a) atTop (𝓝 0) := by
  have hopt : optimalMean ν'' = ν''.μ arm := le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by
    by_cases hb : b = arm <;> [subst hb; exact (huniq b hb).le]; rfl) (le_optimalMean ν'' arm)
  by_cases hempty : (Finset.univ.erase arm : Finset (Fin K)).Nonempty
  · set δ := (Finset.univ.erase arm).inf' hempty (suboptimalityGap ν'')
    have hδ : 0 < δ := (Finset.lt_inf'_iff hempty).mpr fun b hb ↦ by
      change 0 < optimalMean ν'' - ν''.μ b; rw [hopt]
      exact sub_pos.mpr (huniq b (Finset.mem_erase.mp hb).1)
    refine squeeze_zero (fun T ↦ div_nonneg (Finset.sum_nonneg fun b _ ↦
        expectedPulls_nonneg (π T) ν'' b) (by positivity)) (fun T ↦ ?_)
      (by simpa using (hCons ν'' (mem_univ ν'') a ha).mul_const δ⁻¹)
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans_eq
      (show regret (π T) ν'' / δ / (T : ℝ) ^ a = regret (π T) ν'' / (T : ℝ) ^ a * δ⁻¹ by ring)
    rw [le_div_iff₀ hδ, regret_eq_sum_suboptimalityGap_mul_expectedPulls,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ arm), show suboptimalityGap ν'' arm = 0 from
        show optimalMean ν'' - ν''.μ arm = 0 by rw [hopt, sub_self], zero_mul, zero_add,
      Finset.sum_mul]; exact Finset.sum_le_sum fun b hb ↦ mul_comm (expectedPulls _ _ _) δ ▸
      mul_le_mul_of_nonneg_right (Finset.inf'_le (suboptimalityGap ν'') hb)
        (expectedPulls_nonneg (π T) ν'' b)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp
/-- Combined double-change-of-environment and Markov consistency bound. -/
theorem doubleChange_consistency_bound [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε α : ℝ} (hε : 0
    ≤ ε) (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π univ) (ν ν' ν''
    : BernoulliBandit K) (arm : Fin K) (hν' : ∀ b, b ≠ arm → ν'.μ b = ν.μ b) (hν'' : ∀ b, b ≠ arm →
    ν''.μ b = ν.μ b) (hμ' : ν'.μ arm ∈ Ioo 0 1) (hμ'' : ν''.μ arm ∈ Ioo 0 1) (huniq : ∀ b, b ≠ arm →
    ν''.μ b < ν''.μ arm) (n₂ : ℕ → ℕ) (hn₂_lt : ∀ᶠ T in atTop, (n₂ T : ℝ) < (T : ℝ)) {a : ℝ} (ha : 0
    < a) : ∀ᶠ T in atTop, (∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool × Bool)
    ↦ pullCount arm h.1 ≤ n₂ T ∧ (hammingDist (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) : ℝ) ≤ (1 + α)
    * (n₂ T : ℝ) * |ν'.μ arm - ν.μ arm| ∧ (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm),
    bernoulliLLR (ν'.μ arm) (ν''.μ arm) (h.2 t).2) ≤ (1 + α) * (n₂ T : ℝ) * binaryKLDiv (ν'.μ arm)
    (ν''.μ arm)), coupledInteractionDist (π T) ν ν' h) ≤ Real.exp ((1 + α) * (n₂ T : ℝ) * (ε * |ν'.μ
    arm - ν.μ arm| + binaryKLDiv (ν'.μ arm) (ν''.μ arm))) * ((T : ℝ) ^ a / ((T : ℝ) - (n₂ T : ℝ)))
    := by
  filter_upwards [hn₂_lt, (tendsto_sum_erase_expectedPulls_div_rpow hCons ν'' arm huniq
    ha).eventually (eventually_le_nhds one_pos), eventually_ge_atTop 1] with T hTlt hTle hT1
  rw [div_le_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hT1) a)] at hTle
  exact (doubleChange_event_bound (π T) hε (hDP T) ν ν' ν'' arm hν' hν'' hμ' hμ'' (n₂ T)).trans <|
    mul_le_mul_of_nonneg_left ((prob_pullCount_le_le_div (π T) ν'' arm hTlt).trans
      (div_le_div_of_nonneg_right hTle (sub_pos.mpr hTlt).le)) (Real.exp_nonneg _)
private lemma tendsto_coupled_arm_sum_gt_zero [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) (ν ν' :
    BernoulliBandit K) (arm : Fin K) (f : Bool × Bool → ℝ) {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (hmean : ∑ x : Bool × Bool, bernoulliMaxCoupling (ν.μ arm) (ν'.μ arm) x * f x = μ) {n₂ : ℕ → ℕ}
    (hn₂ : Tendsto n₂ atTop atTop) (E : ∀ T : ℕ, (Fin T → Fin K) × (Fin T → Bool × Bool) → Prop) [∀
    T, DecidablePred (E T)] (hImpl : ∀ T st a, coupledStackPMF ν ν' st ≠ 0 → E T (a,
    readCoupledStack st a) → pullCount arm a ≤ n₂ T ∧ (1 + α) * (n₂ T : ℝ) * μ < ∑ t ∈
    Finset.univ.filter (fun t : Fin T ↦ a t = arm), f (st (a t) ⟨pullCountBefore a t,
    pullCountBefore_lt a t⟩)) : Tendsto (fun T : ℕ ↦ ∑ h ∈ Finset.univ.filter (E T),
    coupledInteractionDist (π T) ν ν' h) atTop (𝓝 0) := by classical
  have hp := isProbDist_bernoulliMaxCoupling (ν.μ_mem_Icc arm) (ν'.μ_mem_Icc arm)
  set P₀ := hp.toPMF.toMeasure; set Pinf := Measure.infinitePi (fun _ : ℕ ↦ P₀)
  have hf : Measurable f := measurable_of_finite f
  have hinf := tendsto_measureReal_exists_sum_range_gt_zero
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P₀) (fun _ ↦ hf)) hμ (fun i ↦ by
      rw [show ∫ ω, f (ω i) ∂Pinf = ∫ x, f x ∂P₀ by rw [← Measure.infinitePi_map_eval
          (μ := fun _ : ℕ ↦ P₀) i, integral_map (measurable_pi_apply i).aemeasurable
          hf.aestronglyMeasurable], integral_fintype Integrable.of_finite]
      exact (Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_eq_mul, hp.measureReal_toMeasure_toPMF_singleton]).trans hmean)
    (fun i ↦ hasSubgaussianMGF_of_mem_Icc (a := Finset.univ.inf' Finset.univ_nonempty f)
      (b := Finset.univ.sup' Finset.univ_nonempty f) (hf.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all Pinf fun ω ↦ ⟨Finset.inf'_le f (Finset.mem_univ _),
        Finset.le_sup' f (Finset.mem_univ _)⟩)) hα
  refine squeeze_zero (fun T ↦ Finset.sum_nonneg fun h _ ↦
    coupledInteractionDist_nonneg (π T) ν ν' h) (fun T ↦ ?_) (hinf.comp hn₂)
  set θ := (1 + α) * (n₂ T : ℝ) * μ
  rw [Function.comp_apply, show (1 + α) * μ * (n₂ T : ℝ) = θ by dsimp [θ]; ring]
  let Qarm (y : Fin T → Bool × Bool) : Prop :=
    ∃ m ≤ min (n₂ T) T, θ < ∑ s ∈ Finset.range m, if h : s < T then f (y ⟨s, h⟩) else 0
  refine ((sum_coupledInteractionDist_filter_le_stack (π T) ν ν' (E T) (fun st ↦ Qarm (st arm))
    fun st a h0 hE ↦ let ⟨h1, h2⟩ := hImpl T st a h0 hE
      ⟨pullCount arm a, le_min h1 (pullCount_le arm a),
        by rwa [← sum_filter_eq_sum_range_pullCount a arm st f]⟩).trans_eq
    (sum_coupledStackPMF_arm_event ν ν' arm Qarm)).trans ?_
  let res : (ℕ → Bool × Bool) → (Fin T → Bool × Bool) := fun ω s ↦ ω s.1
  set F := Finset.univ.filter Qarm
  rw [show (∑ y ∈ F, ∏ s : Fin T, bernoulliMaxCoupling (ν.μ arm) (ν'.μ arm) (y s)) =
      Pinf.real (res ⁻¹' (F : Set _)) by
    rw [show res ⁻¹' (F : Set _) = ⋃ y ∈ F, res ⁻¹' {y} by ext; simp,
      measureReal_biUnion_finset (f := fun y ↦ res ⁻¹' {y}) (fun _ _ _ _ hne ↦
        disjoint_left.mpr fun _ h1 h2 ↦ hne ((mem_singleton_iff.mp h1).symm.trans
          (mem_singleton_iff.mp h2))) (fun y _ ↦ (measurable_pi_iff.mpr fun s ↦
            measurable_pi_apply s.1) (measurableSet_singleton y)) (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun y _ ↦ Eq.symm ?_
    rw [show res ⁻¹' {y} = pi (Finset.range T : Set ℕ) (fun k ↦
        if h : k < T then ({y ⟨k, h⟩} : Set (Bool × Bool)) else univ) by
      ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, res, funext_iff]
      exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩], fun h s ↦ by simpa [s.2] using h s.1 s.2⟩,
      measureReal_def]; dsimp only [Pinf]
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ P₀) (fun k _ ↦ by split_ifs <;> simp),
      Finset.prod_range (fun k ↦ P₀ (if h : k < T then {y ⟨k, h⟩} else univ)), ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by
      simp only [s.2, ↓reduceDIte, Fin.eta]
      rw [← measureReal_def]; exact hp.measureReal_toMeasure_toPMF_singleton (y s)]
  refine measureReal_mono fun ω hω ↦ ?_; rcases (Finset.mem_filter.mp hω).2 with ⟨m, hm, hlt⟩
  exact ⟨m, hm.trans (min_le_left _ _), by
    rwa [show (∑ s ∈ Finset.range m, if h : s < T then f (res ω ⟨s, h⟩) else 0) =
      ∑ s ∈ Finset.range m, f (ω s) from Finset.sum_congr rfl fun s hs ↦ by
        simp [lt_of_lt_of_le (Finset.mem_range.mp hs) (hm.trans (min_le_right _ _)), res]] at hlt⟩
/-- Vanishing probability of `Ω ∩ L ∩ Aᶜ` under `coupledInteractionDist (π T) ν ν'`. -/
theorem tendsto_coupled_omega_inter_L_inter_A_compl [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) (ν ν'
    ν'' : BernoulliBandit K) (arm : Fin K) (hμ' : ν'.μ arm ∈ Ioo 0 1) (hμ'' : ν''.μ arm ∈ Ioo 0 1)
    (hne : ν'.μ arm ≠ ν''.μ arm) {α : ℝ} (hα : 0 < α) {n₂ : ℕ → ℕ} (hn₂ : Tendsto n₂ atTop atTop) :
    Tendsto (fun T : ℕ ↦ ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool × Bool) ↦
    pullCount arm h.1 ≤ n₂ T ∧ (hammingDist (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) : ℝ) ≤ (1 + α) *
    (n₂ T : ℝ) * |ν'.μ arm - ν.μ arm| ∧ (1 + α) * (n₂ T : ℝ) * binaryKLDiv (ν'.μ arm) (ν''.μ arm) <
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm), bernoulliLLR (ν'.μ arm) (ν''.μ arm) (h.2
    t).2), coupledInteractionDist (π T) ν ν' h) atTop (𝓝 0) := by classical
  refine tendsto_coupled_arm_sum_gt_zero π ν ν' arm (fun x ↦ bernoulliLLR (ν'.μ arm) (ν''.μ arm)
    x.2) ((binaryKLDiv_pos_iff ⟨hμ'.1.le, hμ'.2.le⟩ hμ'').mpr hne) hα ?_ hn₂ _ fun _ _ _ _ hE ↦
      ⟨hE.1, by simpa [readCoupledStack] using hE.2.2⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only; rw [← Finset.sum_mul, sum_bernoulliMaxCoupling_fst (ν.μ_mem_Icc arm)
      (ν'.μ_mem_Icc arm)]).trans (sum_bernoulliPMF_mul_bernoulliLLR _ _)
/-- Vanishing probability of `Ω ∩ Lᶜ` under `coupledInteractionDist (π T) ν ν'`. -/
theorem tendsto_coupled_omega_inter_L_compl [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) (ν ν' :
    BernoulliBandit K) (arm : Fin K) (hν' : ∀ b, b ≠ arm → ν'.μ b = ν.μ b) {α : ℝ} (hα : 0 < α) {n₂
    : ℕ → ℕ} (hn₂ : Tendsto n₂ atTop atTop) : Tendsto (fun T : ℕ ↦ ∑ h ∈ Finset.univ.filter (fun h :
    (Fin T → Fin K) × (Fin T → Bool × Bool) ↦ pullCount arm h.1 ≤ n₂ T ∧ (1 + α) * (n₂ T : ℝ) *
    |ν'.μ arm - ν.μ arm| < (hammingDist (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) : ℝ)),
    coupledInteractionDist (π T) ν ν' h) atTop (𝓝 0) := by classical
  by_cases heq : ν'.μ arm = ν.μ arm
  · refine tendsto_const_nhds.congr fun T ↦ (Finset.sum_eq_zero fun h hh ↦ ?_).symm
    have hgt := (Finset.mem_filter.mp hh).2.2; rw [heq, sub_self, abs_zero, mul_zero] at hgt
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hgt)
    have hμ : ν'.μ (h.1 t₀) = ν.μ (h.1 t₀) := by
      by_cases hta : h.1 t₀ = arm <;> [rw [hta, heq]; exact hν' (h.1 t₀) hta]
    rw [coupledInteractionDist, Finset.prod_eq_zero (Finset.mem_univ t₀)
      (hμ ▸ bernoulliMaxCoupling_self_ne _ (Finset.mem_filter.mp ht₀).2), mul_zero]
  · let f : Bool × Bool → ℝ := fun x ↦ if x.1 ≠ x.2 then (1 : ℝ) else 0
    refine tendsto_coupled_arm_sum_gt_zero π ν ν' arm f (abs_pos.mpr (sub_ne_zero.mpr heq)) hα ?_
      hn₂ _ fun T st a hst0 hE ↦ ⟨hE.1, ?_⟩
    · rw [show ∑ x : Bool × Bool, bernoulliMaxCoupling (ν.μ arm) (ν'.μ arm) x * f x = ∑ x ∈
          Finset.univ.filter (fun x : Bool × Bool ↦ x.1 ≠ x.2), bernoulliMaxCoupling (ν.μ arm)
          (ν'.μ arm) x by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by
          dsimp [f]; split_ifs <;> simp,
        sum_bernoulliMaxCoupling_ne (ν.μ_mem_Icc arm) (ν'.μ_mem_Icc arm), abs_sub_comm]
    · have hoff (b : Fin K) (hb : b ≠ arm) (s : Fin T) : (st b s).1 = (st b s).2 := by
        by_contra hne; exact hst0 (Finset.prod_eq_zero (Finset.mem_univ b)
          (Finset.prod_eq_zero (Finset.mem_univ s) (hν' b hb ▸ bernoulliMaxCoupling_self_ne _ hne)))
      have heqH : (hammingDist (fun t ↦ (readCoupledStack st a t).1)
          (fun t ↦ (readCoupledStack st a t).2) : ℝ) = ∑ t ∈ Finset.univ.filter
            (fun t : Fin T ↦ a t = arm),
          f (st (a t) ⟨pullCountBefore a t, pullCountBefore_lt a t⟩) := by
        rw [hammingDist, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
          Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases ht : a t = arm
        · simp [ht, f, readCoupledStack]
        · simp [ht, f, readCoupledStack, hoff (a t) ht ⟨_, pullCountBefore_lt a t⟩]
      simpa [← heqH] using hE.2
end AppendixBLemmas
/-! ### 4. Asymptotic Regret Lower Bound under Global Differential Privacy -/
section MainLowerBound
variable {K : ℕ}
private def updateBanditArm (ν : BernoulliBandit K) (arm : Fin K) (q : ℝ) (hq : q ∈ Icc 0 1) :
    BernoulliBandit K := ⟨fun b ↦ if b = arm then q else ν.μ b,
  fun b ↦ by split_ifs <;> [exact hq; exact ν.μ_mem_Icc b]⟩
private lemma step_above_mem_Ioo {μ : ℝ} (hμ : μ ∈ Ioo 0 1) (n : ℕ) :
    μ < μ + (1 - μ) / ((n : ℝ) + 2) ∧ μ + (1 - μ) / ((n : ℝ) + 2) ∈ Ioo 0 1 := by
  have hlt : μ < μ + (1 - μ) / ((n : ℝ) + 2) :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr hμ.2) (by positivity))
  have hlt1 : (1 - μ) / ((n : ℝ) + 2) < 1 - μ :=
    div_lt_self (sub_pos.mpr hμ.2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨hlt, hμ.1.trans hlt, by linarith⟩
private lemma tendsto_step_above (μ : ℝ) : Tendsto (fun n : ℕ ↦ μ + (1 - μ) / ((n : ℝ) + 2))
    atTop (𝓝 μ) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
private lemma tendsto_prob_pullCount_le_zero [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε)
    (hCons : IsConsistentPolicySeq π univ) (ν : BernoulliBandit K) (arm : Fin K) {μ' μ'' α : ℝ}
    (hμ' : μ' ∈ Ioo 0 1) (hμ'' : μ'' ∈ Ioo 0 1) (hμ'_le : μ' ≤ optimalMean ν)
    (hopt_lt : optimalMean ν < μ'') (hα : α ∈ Ioo 0 1) :
    let D : ℝ := ε * |μ' - ν.μ arm| + binaryKLDiv μ' μ''
    let n₂ : ℕ → ℕ := fun T ↦ Nat.floor ((1 - α) * Real.log (T : ℝ) / D)
    Tendsto (fun T : ℕ ↦ ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
      pullCount arm h.1 ≤ n₂ T), bernoulliInteractionDist (π T) ν h) atTop (𝓝 0) := by classical
  intro D n₂; have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg hε.le (abs_nonneg _))
    ((binaryKLDiv_pos_iff ⟨hμ'.1.le, hμ'.2.le⟩ hμ'').mpr (lt_of_le_of_lt hμ'_le hopt_lt).ne)
  set ν' := updateBanditArm ν arm μ' ⟨hμ'.1.le, hμ'.2.le⟩
  set ν'' := updateBanditArm ν arm μ'' ⟨hμ''.1.le, hμ''.2.le⟩
  have hν' : ∀ b, b ≠ arm → ν'.μ b = ν.μ b := fun b hb ↦ by simp [ν', updateBanditArm, hb]
  have hν'' : ∀ b, b ≠ arm → ν''.μ b = ν.μ b := fun b hb ↦ by simp [ν'', updateBanditArm, hb]
  have ha' : ν'.μ arm = μ' := by simp [ν', updateBanditArm]
  have ha'' : ν''.μ arm = μ'' := by simp [ν'', updateBanditArm]
  have hn₂_top : Tendsto n₂ atTop atTop := Filter.tendsto_atTop.mpr fun N ↦ by
    filter_upwards [Filter.tendsto_atTop.mp (((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop h1mα).atTop_mul_const (inv_pos.mpr hD))
      (N : ℝ)] with T hT; exact Nat.le_floor (by simpa [div_eq_mul_inv, mul_assoc] using hT)
  have hfl_le {T : ℕ} (hT : 1 ≤ T) : (n₂ T : ℝ) ≤ (1 - α) * Real.log (T : ℝ) / D :=
    Nat.floor_le (div_nonneg (mul_nonneg h1mα.le (Real.log_nonneg (Nat.one_le_cast.mpr hT))) hD.le)
  have hn₂_half : ∀ᶠ T in atTop, (n₂ T : ℝ) ≤ (T : ℝ) / 2 := by
    have hdiv : Tendsto (fun T : ℕ ↦ (n₂ T : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (by filter_upwards [eventually_ge_atTop 1] with T hT
            exact (div_le_div_of_nonneg_right (hfl_le hT) (Nat.cast_pos.mpr hT).le).trans_eq <| by
              change ((1 - α) * Real.log (T : ℝ) / D) / (T : ℝ) =
                ((1 - α) / D) * (Real.log (T : ℝ) / (T : ℝ) ^ (1 : ℝ))
              rw [Real.rpow_one]; ring) (by simpa [Function.comp_apply] using
          (((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
            tendsto_natCast_atTop_atTop).const_mul ((1 - α) / D)))
    filter_upwards [hdiv.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with T hd hT1; rw [div_le_iff₀ (Nat.cast_pos.mpr hT1)] at hd; linarith
  have hn₂_lt : ∀ᶠ T in atTop, (n₂ T : ℝ) < (T : ℝ) := by
    filter_upwards [hn₂_half, eventually_ge_atTop 1] with T _ hT1
    linarith [Nat.cast_pos (α := ℝ).mpr hT1]
  set a := α ^ 2 / 2; have ha : 0 < a := div_pos (sq_pos_of_pos hα.1) two_pos
  have h1_rhs : Tendsto (fun T : ℕ ↦ Real.exp ((1 + α) * (n₂ T : ℝ) *
      (ε * |ν'.μ arm - ν.μ arm| + binaryKLDiv (ν'.μ arm) (ν''.μ arm))) *
      ((T : ℝ) ^ a / ((T : ℝ) - (n₂ T : ℝ)))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by
      simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul 2)
    · exact hn₂_lt.mono fun _ h ↦
        mul_nonneg (Real.exp_nonneg _) (div_nonneg (by positivity) (sub_pos.mpr h).le)
    · filter_upwards [hn₂_half, eventually_ge_atTop 1] with T hh hT1
      have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
      have harg : (1 + α) * (n₂ T : ℝ) * D ≤ (1 - α ^ 2) * Real.log (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hfl_le hT1)
          (mul_nonneg (show 0 ≤ 1 + α by linarith [hα.1]) hD.le)
        have : (1 + α) * D * ((1 - α) * Real.log (T : ℝ) / D) =
            (1 - α ^ 2) * Real.log (T : ℝ) := by field_simp [hD.ne']; ring
        linarith
      rw [ha', ha'']; have hT2 : (T : ℝ) / 2 ≤ (T : ℝ) - (n₂ T : ℝ) := by linarith
      exact (mul_le_mul ((Real.exp_le_exp.mpr harg).trans_eq
          (show Real.exp ((1 - α ^ 2) * Real.log (T : ℝ)) = (T : ℝ) ^ (1 - α ^ 2) by
            rw [Real.rpow_def_of_pos hT, mul_comm]))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hT2)
        (div_nonneg (by positivity) (by linarith)) (by positivity)).trans_eq <| by
          rw [show (T : ℝ) ^ (1 - α ^ 2) * ((T : ℝ) ^ a / ((T : ℝ) / 2)) =
            2 * ((T : ℝ) ^ (1 - α ^ 2) * (T : ℝ) ^ a / (T : ℝ) ^ (1 : ℝ)) by
              rw [Real.rpow_one]; ring, ← Real.rpow_add hT, ← Real.rpow_sub hT]
          congr 2; dsimp [a]; ring
  have hsum_t := ((squeeze_zero' (Eventually.of_forall fun T ↦ Finset.sum_nonneg fun h _ ↦
      coupledInteractionDist_nonneg (π T) ν ν' h)
    (doubleChange_consistency_bound π (α := α) hε.le hDP hCons ν ν' ν'' arm hν' hν''
      (by rwa [ha']) (by rwa [ha'']) (fun b hb ↦ by
        rw [hν'' b hb, ha'']; exact (le_optimalMean ν b).trans_lt hopt_lt) n₂ hn₂_lt ha) h1_rhs).add
    (tendsto_coupled_omega_inter_L_inter_A_compl π ν ν' ν'' arm (by rwa [ha'])
      (by rwa [ha'']) (by rw [ha', ha'']; exact (hμ'_le.trans_lt hopt_lt).ne) hα.1 hn₂_top)).add
    (tendsto_coupled_omega_inter_L_compl π ν ν' arm hν' hα.1 hn₂_top)
  rw [add_zero, add_zero] at hsum_t; refine hsum_t.congr fun T ↦ ?_
  rw [← sum_coupledInteractionDist_action_event (π T) ν ν' (fun a ↦ pullCount arm a ≤ n₂ T),
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hΩ : pullCount arm h.1 ≤ n₂ T
  · by_cases hL : (hammingDist (fun t ↦ (h.2 t).1) (fun t ↦ (h.2 t).2) : ℝ) ≤
        (1 + α) * (n₂ T : ℝ) * |ν'.μ arm - ν.μ arm|
    · by_cases hA : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ h.1 t = arm),
          bernoulliLLR (ν'.μ arm) (ν''.μ arm) (h.2 t).2) ≤
          (1 + α) * (n₂ T : ℝ) * binaryKLDiv (ν'.μ arm) (ν''.μ arm) <;>
        simp [hΩ, hL, hA, not_lt.mpr hL, not_lt.mpr, lt_of_not_ge]
    · simp [hΩ, hL, lt_of_not_ge hL]
  · simp [hΩ]
/-- Real-valued per-arm asymptotic pull lower bound under `ε`-View DP on `[0, 1]`. -/
theorem eventually_le_expectedPulls_div_log [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ}
    (hε : 0 < ε) (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π univ)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) (arm : Fin K)
    (hgap : 0 < suboptimalityGap ν arm)
    {B : ℝ} (hB : B < (privateTransportDiv ε (ν.μ arm) (optimalMean ν))⁻¹) :
    ∀ᶠ T : ℕ in atTop, B ≤ expectedPulls (π T) ν arm / Real.log (T : ℝ) := by classical
  have hμ_lt : ν.μ arm < optimalMean ν := sub_pos.mp hgap
  have hopt_Ioo : optimalMean ν ∈ Ioo 0 1 := ⟨(ν.μ_nonneg arm).trans_lt hμ_lt, hopt⟩
  by_cases hB0 : B ≤ 0
  · filter_upwards [eventually_ge_atTop 2] with T hT; exact hB0.trans (div_nonneg
      (expectedPulls_nonneg (π T) ν arm) (Real.log_pos (by exact_mod_cast hT)).le)
  · push Not at hB0
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_privateTransportDiv hε.le (ν.μ_mem_Icc arm) hopt_Ioo
    rw [min_eq_left hμ_lt.le, max_eq_right hμ_lt.le] at hz₀
    have hδ_lt : ε * |z₀ - ν.μ arm| + binaryKLDiv z₀ (optimalMean ν) < B⁻¹ :=
      hz₀_eq ▸ (lt_inv_comm₀ hB0 ((privateTransportDiv_pos_iff hε (ν.μ_mem_Icc arm)
        ⟨hopt_Ioo.1.le, hopt_Ioo.2.le⟩).mpr hμ_lt.ne)).mp hB
    have ⟨μ', hμ'_Ioo, hμ'_le, hμ'_lt⟩ : ∃ μ' ∈ Ioo 0 1, μ' ≤ optimalMean ν ∧
        ε * |μ' - ν.μ arm| + binaryKLDiv μ' (optimalMean ν) < B⁻¹ := by
      rcases eq_or_lt_of_le ((ν.μ_nonneg arm).trans hz₀.1) with hz0 | hz0_pos
      · rw [← hz0] at hδ_lt; have h0_seq : Tendsto (fun n : ℕ ↦ optimalMean ν / ((n : ℝ) + 2))
            atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        obtain ⟨n, hn⟩ := (((continuous_privateTransportObjective ε (ν.μ arm) hopt_Ioo).tendsto
          0).comp h0_seq |>.eventually (gt_mem_nhds hδ_lt)).exists
        exact ⟨optimalMean ν / ((n : ℝ) + 2), ⟨div_pos hopt_Ioo.1 (by positivity),
          (div_lt_self hopt_Ioo.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hopt⟩,
          div_le_self hopt_Ioo.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n]), hn⟩
      · exact ⟨z₀, ⟨hz0_pos, hz₀.2.trans_lt hopt⟩, hz₀.2, hδ_lt⟩
    obtain ⟨n, hn⟩ := (((tendsto_const_nhds (x := ε * |μ' - ν.μ arm|)).add
      (tendsto_binaryKLDiv (tendsto_const_nhds (x := μ')) (tendsto_step_above (optimalMean ν))
        hopt_Ioo)).eventually (gt_mem_nhds hμ'_lt)).exists
    have ⟨hopt_lt, hμ''_Ioo⟩ := step_above_mem_Ioo hopt_Ioo n
    set μ'' := optimalMean ν + (1 - optimalMean ν) / ((n : ℝ) + 2)
    set D := ε * |μ' - ν.μ arm| + binaryKLDiv μ' μ''
    have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg hε.le (abs_nonneg _))
      ((binaryKLDiv_pos_iff ⟨hμ'_Ioo.1.le, hμ'_Ioo.2.le⟩ hμ''_Ioo).mpr (hμ'_le.trans_lt hopt_lt).ne)
    have hBD : B * D < 1 :=
      (mul_lt_mul_of_pos_left (hn : D < B⁻¹) hB0).trans_eq (mul_inv_cancel₀ hB0.ne')
    set α := (1 - B * D) / 3; set n₂ : ℕ → ℕ := fun T ↦ Nat.floor ((1 - α) * Real.log (T : ℝ) / D)
    have hα : α ∈ Ioo 0 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; nlinarith [mul_pos hB0 hD]⟩
    have hsq : B * D < (1 - α) ^ 2 := by dsimp [α]; nlinarith [sq_nonneg α]
    filter_upwards [(tendsto_prob_pullCount_le_zero π hε hDP hCons ν arm hμ'_Ioo hμ''_Ioo hμ'_le
      hopt_lt hα).eventually (eventually_lt_nhds hα.1), Filter.tendsto_atTop.mp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) ((1 / ((1 - α) ^ 2 - B * D)) * D),
      eventually_ge_atTop 2] with T hp hl hT2
    have hmarkov : (n₂ T : ℝ) * (1 - ∑ h ∈ Finset.univ.filter
        (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦ pullCount arm h.1 ≤ n₂ T),
        bernoulliInteractionDist (π T) ν h) ≤ expectedPulls (π T) ν arm := by
      have htot := sum_bernoulliInteractionDist_eq_one (π T) ν
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦ pullCount arm h.1 ≤ n₂ T)] at htot
      change _ ≤ ∑ h, bernoulliInteractionDist (π T) ν h * (pullCount arm h.1 : ℝ)
      rw [show 1 - ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
          pullCount arm h.1 ≤ n₂ T), bernoulliInteractionDist (π T) ν h =
          ∑ h ∈ Finset.univ.filter (fun h : (Fin T → Fin K) × (Fin T → Bool) ↦
            ¬ pullCount arm h.1 ≤ n₂ T), bernoulliInteractionDist (π T) ν h by linarith,
        Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_le_sum fun h _ ↦ ?_
      have hnn := bernoulliInteractionDist_nonneg (π T) ν h
      split_ifs with hle <;> [exact mul_nonneg hnn (Nat.cast_nonneg _);
        exact mul_comm (n₂ T : ℝ) _ ▸ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (lt_of_not_ge hle).le) hnn]
    have hexp : ((1 - α) * Real.log (T : ℝ) / D - 1) * (1 - α) ≤ expectedPulls (π T) ν arm :=
      (mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le (sub_nonneg.mpr hα.2.le)).trans
        ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans hmarkov)
    rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hT2))]; have hdiff := sub_pos.mpr hsq
    have hDl : D ≤ ((1 - α) ^ 2 - B * D) * Real.log (T : ℝ) := by
      have := mul_le_mul_of_nonneg_left hl hdiff.le; rwa [← mul_assoc, mul_one_div_cancel hdiff.ne',
        one_mul] at this
    have h2 : ((1 - α) * Real.log (T : ℝ) / D - 1) * (1 - α) * D =
        (1 - α) ^ 2 * Real.log (T : ℝ) - D * (1 - α) := by field_simp [hD.ne']
    exact (show B * Real.log (T : ℝ) ≤ _ by nlinarith [hα.1, hD]).trans hexp
private lemma ofReal_le_liminf_of_eventually {R : ℝ} (hR : 0 ≤ R) {f : ℕ → ℝ}
    (hf : ∀ B < R, ∀ᶠ T : ℕ in atTop, B ≤ f T) :
    ENNReal.ofReal R ≤ Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (f T)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_
  have hcl : c.toReal < R := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc
    rwa [ENNReal.toReal_ofReal hR] at this
  filter_upwards [hf c.toReal hcl] with T hT
  rw [← ENNReal.ofReal_toReal (hc.trans_le le_top).ne]; exact ENNReal.ofReal_le_ofReal hT
/-- Extended-real per-arm asymptotic pull lower bound under `ε`-View DP on `[0, 1]`. -/
theorem le_liminf_expectedPulls_div_log [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ} (hε : 0 <
    ε) (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π univ) (ν :
    BernoulliBandit K) (hopt : optimalMean ν < 1) (arm : Fin K) (hgap : 0 < suboptimalityGap ν arm)
    : ENNReal.ofReal (privateTransportDiv ε (ν.μ arm) (optimalMean ν))⁻¹ ≤ Filter.liminf (fun T : ℕ
    ↦ ENNReal.ofReal (expectedPulls (π T) ν arm / Real.log (T : ℝ))) atTop :=
  ofReal_le_liminf_of_eventually (inv_nonneg.mpr (privateTransportDiv_nonneg _ _ _)) fun _ hB ↦
    eventually_le_expectedPulls_div_log π hε hDP hCons ν hopt arm hgap hB
/-- Real-valued asymptotic regret lower bound under `ε`-View DP on `[0, 1]`. -/
theorem eventually_le_regret_div_log [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ} (hε : 0 < ε)
    (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π univ) (ν :
    BernoulliBandit K) (hopt : optimalMean ν < 1) {B : ℝ} (hB : B < ∑ a ∈ Finset.univ.filter (fun a
    : Fin K ↦ 0 < suboptimalityGap ν a), suboptimalityGap ν a / privateTransportDiv ε (ν.μ a)
    (optimalMean ν)) : ∀ᶠ T : ℕ in atTop, B ≤ regret (π T) ν / Real.log (T : ℝ) := by
  set S := Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a); by_cases hS : S.Nonempty
  · set R := ∑ a ∈ S, suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)
    set δ := (R - B) / (S.card : ℝ); have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hδ : 0 < δ := div_pos (sub_pos.mpr hB) hSc; have hall : ∀ᶠ T : ℕ in atTop, ∀ a ∈ S,
        suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν) - δ ≤
          suboptimalityGap ν a * (expectedPulls (π T) ν a / Real.log (T : ℝ)) :=
      (eventually_all_finset S).mpr fun a ha ↦ by
        have hgap := (Finset.mem_filter.mp ha).2
        filter_upwards [eventually_le_expectedPulls_div_log π hε hDP hCons ν hopt a hgap (by
          linarith [div_pos hδ hgap] : (privateTransportDiv ε (ν.μ a) (optimalMean ν))⁻¹ -
            δ / suboptimalityGap ν a < _)] with T hT
        exact (mul_le_mul_of_nonneg_left hT hgap.le).trans_eq' (by field_simp [hgap.ne'])
    filter_upwards [hall, eventually_ge_atTop 2] with T hT _
    rw [show regret (π T) ν / Real.log (T : ℝ) = ∑ a ∈ S, suboptimalityGap ν a *
        (expectedPulls (π T) ν a / Real.log (T : ℝ)) by
      rw [regret_eq_sum_suboptimalityGap_mul_expectedPulls, Finset.sum_div, ← Finset.sum_subset
        (Finset.subset_univ S) fun a _ ha ↦ by rw [le_antisymm (not_lt.mp (by simpa [S] using ha))
          (suboptimalityGap_nonneg ν a), zero_mul, zero_div]]; exact Finset.sum_congr rfl fun _ _ ↦
        by ring,
      show B = ∑ a ∈ S, (suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν) - δ)
        by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; dsimp [δ, R]
           field_simp [hSc.ne']; ring]; exact Finset.sum_le_sum hT
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty] at hB
    filter_upwards [eventually_ge_atTop 2] with T hT2
    exact hB.le.trans (div_nonneg (regret_nonneg (π T) ν) (Real.log_pos (by exact_mod_cast hT2)).le)
/-- Asymptotic regret lower bound under `ε`-View DP on `[0, 1]` when `optimalMean ν < 1`. -/
theorem regret_lower_bound_viewDPOn [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ} (hε : 0 < ε)
    (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π univ)
    (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) ≤
      Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (regret (π T) ν / Real.log (T : ℝ))) atTop :=
  ofReal_le_liminf_of_eventually (Finset.sum_nonneg fun a _ ↦
    div_nonneg (suboptimalityGap_nonneg ν a) (privateTransportDiv_nonneg _ _ _)) fun _ hB ↦
      eventually_le_regret_div_log π hε hDP hCons ν hopt hB
/-- Asymptotic regret lower bound under full `ε`-View DP (`IsViewDP`). -/
theorem regret_lower_bound_viewDP [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ} (hε : 0 < ε)
    (hDP : ∀ T, IsViewDP (π T) ε) (hCons : IsConsistentPolicySeq π univ) (ν : BernoulliBandit K)
    (hopt : optimalMean ν < 1) : ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 <
    suboptimalityGap ν a), suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) ≤
    Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (regret (π T) ν / Real.log (T : ℝ))) atTop :=
  regret_lower_bound_viewDPOn π hε (fun T ↦ (isPureDP_iff_pointwise _ _ _).mpr fun _ _ hAdj a ↦
    (isPureDP_iff_pointwise _ _ _).mp (hDP T) hAdj.2.2 a) hCons ν hopt
/-- Asymptotic regret lower bound under `ε`-Table DP (`IsTableDP`). -/
theorem regret_lower_bound_tableDP [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T) {ε : ℝ} (hε : 0 < ε)
    (hDP : ∀ T, IsTableDP (π T) ε) (hCons : IsConsistentPolicySeq π univ) (ν : BernoulliBandit K)
    (hopt : optimalMean ν < 1) : ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 <
    suboptimalityGap ν a), suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) ≤
    Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (regret (π T) ν / Real.log (T : ℝ))) atTop :=
  regret_lower_bound_viewDP π hε (fun T ↦ (isTableDP_iff_isViewDP (π T) ε).mp (hDP T)) hCons ν hopt
/-- Asymptotic regret lower bound under adaptive continual pure `ε`-DP. -/
theorem regret_lower_bound_adaptiveContinualPureDP [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ T, IsAdaptiveContinualPureDP (π T) ε)
    (hCons : IsConsistentPolicySeq π univ) (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) :
    ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a),
        suboptimalityGap ν a / privateTransportDiv ε (ν.μ a) (optimalMean ν)) ≤
      Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (regret (π T) ν / Real.log (T : ℝ))) atTop :=
  regret_lower_bound_viewDP π hε
    (fun T ↦ (isAdaptiveContinualPureDP_iff_isViewDP (π T) ε).mp (hDP T)) hCons ν hopt
end MainLowerBound
/-! ### 5. Distribution-Class Specialization (`classInfTransportDiv`) -/
section ClassSpecialization
/-- The class of real-valued Bernoulli probability measures `Ber(1, 0, p)`. -/
noncomputable def bernoulliClass : Set (Measure ℝ) :=
  range (fun p : unitInterval ↦ Ber((1 : ℝ), 0, p))
/-- Normalized TV distance `tvDist Ber(1, 0, p) Ber(1, 0, q) / 2 = |(p : ℝ) - q|`. -/
theorem tvDist_bernoulliMeasure_div_two (p q : unitInterval) :
    tvDist Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) / 2 = |(p : ℝ) - (q : ℝ)| := by
  have hle (a b : unitInterval) (hab : (b : ℝ) ≤ (a : ℝ)) :
      tvDist Ber((1 : ℝ), 0, a) Ber((1 : ℝ), 0, b) / 2 = (a : ℝ) - (b : ℝ) := by
    have hetv : etvDist Ber((1 : ℝ), 0, a) Ber((1 : ℝ), 0, b) =
        2 * ENNReal.ofReal ((a : ℝ) - b) := by
      rw [etvDist_eq_two_mul_iSup_sub (by simp)]; congr 1; apply le_antisymm
      · refine iSup₂_le fun A hA ↦ ?_; by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h0 : (0 : ℝ) ∈ A
        · simp [bernoulliMeasure_apply_of_mem_of_mem _ hA h1 h0]
        · rw [bernoulliMeasure_apply_of_mem_of_notMem _ hA h1 h0,
            bernoulliMeasure_apply_of_mem_of_notMem _ hA h1 h0, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (by exact_mod_cast b.2.1)]; rfl
        · rw [bernoulliMeasure_apply_of_notMem_of_mem _ hA h1 h0,
            bernoulliMeasure_apply_of_notMem_of_mem _ hA h1 h0,
            tsub_eq_zero_of_le (ENNReal.coe_le_coe.mpr
              (by change 1 - (a : ℝ) ≤ 1 - (b : ℝ); linarith))]; exact zero_le
        · simp [bernoulliMeasure_apply_of_notMem_of_notMem _ hA h1 h0]
      · refine le_trans ?_ (le_iSup₂ (f := fun (A : Set ℝ) (_ : MeasurableSet A) ↦
          Ber((1 : ℝ), 0, a) A - Ber((1 : ℝ), 0, b) A) {(1 : ℝ)} (measurableSet_singleton 1))
        have hm1 : MeasurableSet ({(1 : ℝ)} : Set ℝ) := measurableSet_singleton 1
        rw [bernoulliMeasure_apply_of_mem_of_notMem _ hm1 rfl one_ne_zero.symm,
          bernoulliMeasure_apply_of_mem_of_notMem _ hm1 rfl one_ne_zero.symm,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_sub _ (by exact_mod_cast b.2.1)]; rfl
    rw [tvDist, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
  rcases le_total (q : ℝ) (p : ℝ) with hqp | hpq <;>
    [rw [hle p q hqp, abs_of_nonneg (sub_nonneg.mpr hqp)];
     rw [tvDist_comm, hle q p hpq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)]]
/-- Exact KL divergence `klDiv Ber(1, 0, p) Ber(1, 0, q) = bernoulliKL p q`. -/
theorem klDiv_bernoulliMeasure_real (p q : unitInterval) :
    klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) = bernoulliKL (p : ℝ) (q : ℝ) := by
  have hm : Measurable (fun x : ℝ ↦ decide (x = 1)) := measurable_to_countable' fun b ↦ by
    cases b <;> [rw [show _ ⁻¹' {false} = ({(1 : ℝ)} : Set ℝ)ᶜ by ext; simp];
      rw [show _ ⁻¹' {true} = {(1 : ℝ)} by ext; simp]] <;> measurability
  rw [show klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) = binaryKL p q from le_antisymm
    (by rw [binaryKL_def, show Ber((1 : ℝ), 0, p) = (bernoulliMeasure true false p).map boolToReal
          by rw [map_bernoulliMeasure]; rfl, show Ber((1 : ℝ), 0, q) = (bernoulliMeasure true false
          q).map boolToReal by rw [map_bernoulliMeasure]; rfl]
        exact klDiv_map_le _ _ (measurable_of_finite boolToReal))
    (by rw [binaryKL_def, show bernoulliMeasure true false p = Ber((1 : ℝ), 0, p).map (fun x : ℝ ↦
          decide (x = 1)) by rw [map_bernoulliMeasure' (1 : ℝ) 0 hm p]; simp, show bernoulliMeasure
          true false q = Ber((1 : ℝ), 0, q).map (fun x : ℝ ↦ decide (x = 1)) by
          rw [map_bernoulliMeasure' (1 : ℝ) 0 hm q]; simp]; exact klDiv_map_le _ _ hm)]
  by_cases hq0 : (q : ℝ) = 0
  · obtain rfl : q = 0 := Subtype.ext hq0; rw [binaryKL_zero_right,
      show ((0 : unitInterval) : ℝ) = 0 from rfl, bernoulliKL_zero_right ⟨p.2.1, p.2.2⟩]
    by_cases hp0 : p = 0 <;> [subst hp0; skip] <;>
      simp [*, show p ≠ 0 → (p : ℝ) ≠ 0 from fun h he ↦ h (Subtype.ext he)]
  · by_cases hq1 : (q : ℝ) = 1
    · obtain rfl : q = 1 := Subtype.ext hq1; rw [binaryKL_one_right,
        show ((1 : unitInterval) : ℝ) = 1 from rfl, bernoulliKL_one_right ⟨p.2.1, p.2.2⟩]
      by_cases hp1 : p = 1 <;> [subst hp1; skip] <;>
        simp [*, show p ≠ 1 → (p : ℝ) ≠ 1 from fun h he ↦ h (Subtype.ext he)]
    · have hqI : (q : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne q.2.1 (Ne.symm hq0), lt_of_le_of_ne q.2.2 hq1⟩
      rw [binaryKL_of_pos_of_lt_one p hqI.1 hqI.2, bernoulliKL_of_mem_Ioo ⟨p.2.1, p.2.2⟩ hqI,
        binaryKLDiv_def]
/-- `classTransportDiv bernoulliClass ε` coincides with `privateTransportDiv ε` for `p ≤ q`. -/
theorem classTransportDiv_bernoulliClass_eq (ε : ℝ) {p q : unitInterval} (hpq : (p : ℝ) ≤ (q : ℝ)) :
    classTransportDiv bernoulliClass ε Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) =
      privateTransportDiv ε (p : ℝ) (q : ℝ) := by
  rw [classTransportDiv_def, privateTransportDiv_def, min_eq_left hpq, max_eq_right hpq]
  congr 1; apply le_antisymm
  · refine le_iInf₂ fun z hz ↦ ?_; let rz : unitInterval := ⟨z, p.2.1.trans hz.1, hz.2.trans q.2.2⟩
    refine (biInf_le _ (show Ber((1 : ℝ), 0, rz) ∈ {R ∈ bernoulliClass |
        (∫ x : ℝ, x ∂Ber((1 : ℝ), 0, p)) ≤ (∫ x : ℝ, x ∂R) ∧
        (∫ x : ℝ, x ∂R) ≤ (∫ x : ℝ, x ∂Ber((1 : ℝ), 0, q))} from ⟨⟨rz, rfl⟩, by
          simp [TauCeti.Probability.integral_id_bernoulliMeasure, rz, hz.1, hz.2]⟩)).trans_eq ?_
    rw [tvDist_bernoulliMeasure_div_two, klDiv_bernoulliMeasure_real, abs_sub_comm]
  · refine le_iInf₂ fun R ⟨⟨r, hr⟩, hI⟩ ↦ by subst hr; refine (biInf_le _ (by
      simpa [TauCeti.Probability.integral_id_bernoulliMeasure] using hI :
        (r : ℝ) ∈ Icc (p : ℝ) (q : ℝ))).trans_eq ?_; rw [tvDist_bernoulliMeasure_div_two,
          klDiv_bernoulliMeasure_real, abs_sub_comm]
/-- `classInfTransportDiv` over `bernoulliClass` coincides with `privateTransportDiv`. -/
theorem classInfTransportDiv_bernoulliClass_eq {ε : ℝ} (hε : 0 ≤ ε) (p : unitInterval) {μStar : ℝ}
    (hμStar : μStar ∈ Ioo 0 1) (hp : (p : ℝ) ≤ μStar) : classInfTransportDiv Ber((1 : ℝ), 0, p)
    μStar bernoulliClass ε = privateTransportDiv ε (p : ℝ) μStar := by
  rw [classInfTransportDiv_def]; set S := (fun P' : Measure ℝ ↦ classTransportDiv
    bernoulliClass ε Ber((1 : ℝ), 0, p) P') '' {P' ∈ bernoulliClass | μStar < ∫ x : ℝ, x ∂P'}
  have hne : S.Nonempty := let r : unitInterval := ⟨(μStar + 1) / 2, by linarith [hμStar.1],
    by linarith [hμStar.2]⟩; ⟨_, ⟨Ber((1 : ℝ), 0, r), ⟨⟨r, rfl⟩, by
      rw [TauCeti.Probability.integral_id_bernoulliMeasure]; dsimp [r]; linarith [hμStar.2]⟩, rfl⟩⟩
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (le_csInf hne fun _ ⟨_, ⟨⟨q, rfl⟩, hq⟩,
      heq⟩ ↦ heq ▸ by dsimp only; rw [TauCeti.Probability.integral_id_bernoulliMeasure] at hq
                      rw [classTransportDiv_bernoulliClass_eq ε (hp.trans hq.le)]
                      by_cases hq1 : (q : ℝ) = 1
                      · rw [hq1, privateTransportDiv_one_right hε,
                          abs_of_nonneg (sub_nonneg.mpr p.2.2)]
                        exact (privateTransportDiv_le_mul_abs_sub hε (p : ℝ)
                          ⟨hμStar.1.le, hμStar.2.le⟩).trans (mul_le_mul_of_nonneg_left
                            (by rw [abs_of_nonneg (sub_nonneg.mpr hp)]; linarith [hμStar.2]) hε)
                      · have hqI : (q : ℝ) ∈ Ioo 0 1 :=
                          ⟨hμStar.1.trans hq, lt_of_le_of_ne q.2.2 hq1⟩
                        obtain ⟨z, hz, hz_eq⟩ := exists_eq_privateTransportDiv hε ⟨p.2.1, p.2.2⟩ hqI
                        rw [min_eq_left (hp.trans hq.le), max_eq_right (hp.trans hq.le)] at hz
                        rw [hz_eq]; rcases le_total z μStar with hzm | hmz
                        · have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨p.2.1.trans hz.1, hzm.trans hμStar.2.le⟩
                          refine (privateTransportDiv_le_of_mem hε hz01 hμStar
                            ⟨(min_eq_left hp).symm ▸ hz.1, (max_eq_right hp).symm ▸ hzm⟩).trans
                              (add_le_add le_rfl ?_)
                          rcases eq_or_lt_of_le hz01.1 with rfl | hz_pos
                          · rw [binaryKLDiv_zero_left, binaryKLDiv_zero_left]
                            exact neg_le_neg (Real.log_le_log (sub_pos.mpr hqI.2) (by linarith))
                          · have hc := binaryKLDiv_le_max_right hz01 hz_pos hzm hq.le hqI.2
                            rwa [binaryKLDiv_self, max_eq_right (binaryKLDiv_nonneg hz01 hqI)] at hc
                        · exact (privateTransportDiv_le_mul_abs_sub hε (p : ℝ)
                            ⟨hμStar.1.le, hμStar.2.le⟩).trans (le_add_of_le_of_nonneg
                              (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hp),
                                abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith) hε)
                              (binaryKLDiv_nonneg ⟨p.2.1.trans hz.1, hz.2.trans q.2.2⟩ hqI)))
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_eq_privateTransportDiv hε ⟨p.2.1, p.2.2⟩ hμStar
  rw [min_eq_left hp, max_eq_right hp] at hz₀
  obtain ⟨n, hn⟩ := ((tendsto_binaryKLDiv (tendsto_const_nhds (x := z₀)) (tendsto_step_above μStar)
    hμStar).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).exists
  have ⟨hq_gt, hqI⟩ := step_above_mem_Ioo hμStar n
  let q : unitInterval := ⟨μStar + (1 - μStar) / ((n : ℝ) + 2), hqI.1.le, hqI.2.le⟩
  refine (csInf_le (s := S) ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ classTransportDiv_nonneg _ _ _ _⟩
    ⟨Ber((1 : ℝ), 0, q), ⟨⟨q, rfl⟩, by
      simpa [TauCeti.Probability.integral_id_bernoulliMeasure, q] using hq_gt⟩, rfl⟩).trans ?_
  dsimp only; rw [classTransportDiv_bernoulliClass_eq ε (hp.trans hq_gt.le)]
  have := privateTransportDiv_le_of_mem hε ⟨p.2.1.trans hz₀.1, hz₀.2.trans hμStar.2.le⟩ hqI
    ⟨(min_eq_left (hp.trans hq_gt.le)).symm ▸ hz₀.1,
      (max_eq_right (hp.trans hq_gt.le)).symm ▸ (hz₀.2.trans hq_gt.le)⟩; linarith [hz₀_eq, hn]
/-- Distribution-class form of the asymptotic regret lower bound via `classInfTransportDiv`. -/
theorem regret_lower_bound_classInfTransportDiv {K : ℕ} [NeZero K] (π : ∀ T : ℕ, BanditPolicy K T)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ T, IsViewDPOn (Icc 0 1) (π T) ε) (hCons : IsConsistentPolicySeq π
    univ) (ν : BernoulliBandit K) (hopt : optimalMean ν < 1) : ENNReal.ofReal (∑ a ∈
    Finset.univ.filter (fun a : Fin K ↦ 0 < suboptimalityGap ν a), suboptimalityGap ν a /
    classInfTransportDiv Ber((1 : ℝ), 0, ⟨ν.μ a, ν.μ_mem_Icc a⟩) (optimalMean ν) bernoulliClass ε) ≤
    Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal (regret (π T) ν / Real.log (T : ℝ))) atTop := by
  convert regret_lower_bound_viewDPOn π hε hDP hCons ν hopt using 2
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hμ_lt : ν.μ a < optimalMean ν := sub_pos.mp (Finset.mem_filter.mp ha).2
  rw [classInfTransportDiv_bernoulliClass_eq hε.le ⟨ν.μ a, ν.μ_mem_Icc a⟩
    ⟨(ν.μ_nonneg a).trans_lt hμ_lt, hopt⟩ hμ_lt.le]
end ClassSpecialization
/-! ### 6. Counterexample at `optimalMean ν = 1` -/
section BoundaryCounterexample
/-- Deterministic exploration block length `M_T = min (T / 2) ⌈(log T)^2⌉`. -/
noncomputable def ceLen (T : ℕ) : ℕ := min (T / 2) (Nat.ceil ((Real.log (T : ℝ)) ^ 2))
/-- Lock-in threshold slack `(2 / ε) * log T` for the boundary counterexample. -/
noncomputable def ceSlack (ε : ℝ) (T : ℕ) : ℝ := (2 / ε) * Real.log (T : ℝ)
private noncomputable def ceIdx (T : ℕ) : Finset (Fin T) := Finset.univ.filter (·.1 < ceLen T)
private noncomputable def cePMF (ν : BernoulliBandit 2) (T : ℕ) (st : Fin 2 → Fin T → Bool) : ℝ :=
  ∏ i : Fin 2, ∏ s : Fin T, bernoulliPMF (ν.μ i) (st i s)
/-- Clipped exploration-block reward sum plus Laplace noise for arm `j`. -/
noncomputable def ceNoisySum (T : ℕ) (r : Fin T → ℝ) (ξ : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ j.1 * ceLen T ≤ s.1 ∧ s.1 < (j.1 + 1) * ceLen T),
    unitClip (r s)) + ξ j
private noncomputable def ceS (T : ℕ) (st : Fin 2 → Fin T → Bool) (ξ : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  (∑ s ∈ ceIdx T, boolToReal (st j s)) + ξ j
private lemma optimalMean_two_eq {ν : BernoulliBandit 2} {a b : Fin 2} (hab : a ≠ b)
    (h : ν.μ b ≤ ν.μ a) : optimalMean ν = ν.μ a := le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all) (le_optimalMean ν a)
/-- Deterministic arm-selection rule for the counterexample at `optimalMean ν = 1`. -/
noncomputable def boundaryCounterexampleDet (ε : ℝ) (T : ℕ) (ξ : Fin 2 → ℝ) :
    DeterministicPolicy 2 T where
  step t _ r := if t.1 < ceLen T then 0
    else if (ceLen T : ℝ) - ceSlack ε T ≤ ceNoisySum T r ξ 0 then 0 else if t.1 < 2 * ceLen T then 1
    else if ceNoisySum T r ξ 1 ≤ ceNoisySum T r ξ 0 then 0 else 1
  congr_prefix t {_ _ r₁ r₂} h := by
    have hS (j : Fin 2) (ht : ¬ t.1 < (j.1 + 1) * ceLen T) : ceNoisySum T r₁ ξ j =
        ceNoisySum T r₂ ξ j := congrArg (· + ξ j) <| Finset.sum_congr rfl fun s hs ↦
      (h s (Fin.lt_def.mpr ((Finset.mem_filter.mp hs).2.2.trans_le (not_lt.mp ht)))).2 ▸ rfl
    by_cases ht1 : t.1 < ceLen T; · simp [ht1]
    · simp only [ht1, ↓reduceIte, hS 0 (by simpa using ht1)]
      by_cases hl : (ceLen T : ℝ) - ceSlack ε T ≤ ceNoisySum T r₂ ξ 0; · simp [hl]
      · simp only [hl, ↓reduceIte]; by_cases ht2 : t.1 < 2 * ceLen T <;>
          [simp [ht2]; simp [ht2, hS 1 (by simpa using ht2)]]
/-- Measurability of `boundaryCounterexampleDet ε T ξ` in the Laplace noise `ξ`. -/
theorem measurable_boundaryCounterexampleDet (ε : ℝ) (T : ℕ) (t : Fin T) (a : Fin T → Fin 2)
    (r : Fin T → ℝ) : Measurable fun ξ : Fin 2 → ℝ ↦ (boundaryCounterexampleDet ε T ξ).step t a r :=
  Measurable.ite (MeasurableSet.const _) measurable_const <| Measurable.ite (measurableSet_le
    measurable_const (measurable_const.add (measurable_pi_apply 0))) measurable_const <|
    Measurable.ite (MeasurableSet.const _) measurable_const <| Measurable.ite (measurableSet_le
      (measurable_const.add (measurable_pi_apply 1)) (measurable_const.add (measurable_pi_apply 0)))
      measurable_const measurable_const
/-- Randomized `2`-armed policy sequence witnessing failure of the lower bound at `μ*(ν) = 1`. -/
noncomputable def boundaryCounterexamplePolicy (ε : ℝ) (hε : 0 < ε) (T : ℕ) : BanditPolicy 2 T :=
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  BanditPolicy.ofRandomized (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε))
    (boundaryCounterexampleDet ε T) (measurable_boundaryCounterexampleDet ε T)
/-- `boundaryCounterexamplePolicy ε hε T` satisfies full `ε`-View DP (`IsViewDP`). -/
theorem isViewDP_boundaryCounterexamplePolicy {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    IsViewDP (boundaryCounterexamplePolicy ε hε T) ε := by
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  have hOn : IsViewDPOn univ (boundaryCounterexamplePolicy ε hε T) ε :=
    isViewDPOn_ofRandomized_laplacePiMeasure hε _ rfl (boundaryCounterexampleDet ε T)
      (measurable_boundaryCounterexampleDet ε T) fun r r' hA _ ↦ by
      obtain ⟨t₀, ht₀⟩ := (adjacentDatasets_iff r r').mp hA.2.2
      set M := ceLen T; set d := unitClip (r t₀) - unitClip (r' t₀)
      let δ : Fin 2 → ℝ := fun j ↦ if j.1 * M ≤ t₀.1 ∧ t₀.1 < (j.1 + 1) * M then d else 0
      have hd : |d| ≤ 1 := abs_le.mpr
        ⟨by linarith [unitClip_nonneg (r t₀), unitClip_le_one (r' t₀)],
         by linarith [unitClip_le_one (r t₀), unitClip_nonneg (r' t₀)]⟩
      refine ⟨δ, by rw [Fin.sum_univ_two]; dsimp only [δ]; by_cases h1 : t₀.1 < M
                    · simpa [h1, show ¬ (M ≤ t₀.1 ∧ t₀.1 < 2 * M) from fun h ↦
                        not_le.mpr h1 h.1] using hd
                    · by_cases h2 : M ≤ t₀.1 ∧ t₀.1 < 2 * M <;>
                        [simpa [h1, h2] using hd; simp [h1, h2]], fun ξ hrun ↦ ?_⟩
      have hS (j : Fin 2) : ceNoisySum T r' (ξ + δ) j = ceNoisySum T r ξ j := by
        dsimp only [ceNoisySum, Pi.add_apply, δ]
        have hdiff : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ j.1 * M ≤ s.1 ∧
              s.1 < (j.1 + 1) * M), (unitClip (r s) - unitClip (r' s))) =
            if j.1 * M ≤ t₀.1 ∧ t₀.1 < (j.1 + 1) * M then d else 0 := by
          split_ifs with hP <;> [exact Finset.sum_eq_single t₀ (fun s _ hs ↦ by
              rw [ht₀ s hs, sub_self]) fun h ↦ absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_univ t₀, hP⟩) h;
            exact Finset.sum_eq_zero fun s hs ↦ by
              rw [ht₀ s (fun h ↦ hP (h ▸ (Finset.mem_filter.mp hs).2)), sub_self]]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      rw [← hrun]; funext t; rw [DeterministicPolicy.run_apply, DeterministicPolicy.run_apply]
      simp only [boundaryCounterexampleDet, hS]
  exact (isPureDP_iff_pointwise _ _ _).mpr fun _ _ hAdj a ↦
    (isPureDP_iff_pointwise _ _ _).mp hOn ⟨fun _ ↦ trivial, fun _ ↦ trivial, hAdj⟩ a
private lemma cePMF_nonneg (ν : BernoulliBandit 2) (T : ℕ) (st : Fin 2 → Fin T → Bool) :
    0 ≤ cePMF ν T st := Finset.prod_nonneg fun i _ ↦
  Finset.prod_nonneg fun _ _ ↦ bernoulliPMF_nonneg (ν.μ_mem_Icc i) _
private lemma cePMF_sum_one (ν : BernoulliBandit 2) (T : ℕ) : ∑ st, cePMF ν T st = 1 := by
  dsimp [cePMF]; rw [← Fintype.prod_sum (fun i (r : Fin T → Bool) ↦
    ∏ s : Fin T, bernoulliPMF (ν.μ i) (r s))]; exact Finset.prod_eq_one fun i _ ↦
      (Fintype.prod_sum _).symm.trans <| Finset.prod_eq_one fun _ _ ↦ sum_bernoulliPMF (ν.μ i)
private lemma ce_card_range_sub (T m k : ℕ) (hmk : m + k ≤ T) :
    (Finset.univ.filter (fun s : Fin T ↦ m ≤ s.1 ∧ s.1 < m + k)).card = k := by
  rw [Finset.card_nbij Fin.val (fun _ hs ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact ⟨⟨n, by omega⟩, by simp [h1, h2], rfl⟩), Nat.card_Ico]; omega
private lemma ce_card_lt (T : ℕ) : (ceIdx T).card = ceLen T := by
  have : ceLen T ≤ T := (min_le_left _ _).trans (Nat.div_le_self T 2)
  simpa [ceIdx] using ce_card_range_sub T 0 (ceLen T) (by omega)
private lemma ce_runStack_bounds (ε : ℝ) (T : ℕ) (ξ : Fin 2 → ℝ) (st : Fin 2 → Fin T → Bool) :
    let M := ceLen T; let a := ((boundaryCounterexampleDet ε T ξ).runStack st).1
    ((M : ℝ) - ceSlack ε T ≤ ceS T st ξ 0 → pullCount 1 a = 0) ∧
    (pullCount 1 a : ℝ) ≤ (M : ℝ) + (if ceS T st ξ 0 < ceS T st ξ 1 then (T : ℝ) else 0) ∧
    (pullCount 0 a : ℝ) ≤ (M : ℝ) + (if (M : ℝ) - ceSlack ε T ≤ ceS T st ξ 0 ∨
      ceS T st ξ 1 ≤ ceS T st ξ 0 then (T : ℝ) else 0) := by
  intro M a; set h := (boundaryCounterexampleDet ε T ξ).runStack st
  have hM2 : 2 * M ≤ T := by have : M ≤ T / 2 := min_le_left _ _; omega
  have hstep (t : Fin T) : h.1 t = if t.1 < M then 0
      else if (M : ℝ) - ceSlack ε T ≤ ceNoisySum T (boolToReal ∘ h.2) ξ 0 then 0
      else if t.1 < 2 * M then 1 else if ceNoisySum T (boolToReal ∘ h.2) ξ 1 ≤
        ceNoisySum T (boolToReal ∘ h.2) ξ 0 then 0 else 1 :=
    (boundaryCounterexampleDet ε T ξ).runStack_fst_apply st t
  have ha0 (t : Fin T) (ht : t.1 < M) : h.1 t = 0 := by simp only [hstep t, ht, ↓reduceIte]
  have hpc (s : Fin T) (m : ℕ) (hm : m ≤ s.1)
      (hiff : ∀ u : Fin T, (u < s ∧ h.1 u = h.1 s) ↔ (m ≤ u.1 ∧ u.1 < m + (s.1 - m))) :
      (⟨pullCountBefore h.1 s, pullCountBefore_lt h.1 s⟩ : Fin T) = ⟨s.1 - m, by omega⟩ :=
    Fin.ext <| (congrArg Finset.card (Finset.filter_congr fun u _ ↦ hiff u)).trans
      (ce_card_range_sub T m (s.1 - m) (by omega))
  have hS0 : ceNoisySum T (boolToReal ∘ h.2) ξ 0 = ceS T st ξ 0 :=
    congrArg (· + ξ 0) <| Finset.sum_congr (by ext s; simp [ceIdx]) fun s hs ↦ by
      have hlt : s.1 < M := by simpa using (Finset.mem_filter.mp hs).2
      rw [Function.comp_apply, DeterministicPolicy.runStack_snd_apply, ha0 s hlt,
        hpc s 0 (Nat.zero_le _) fun u ↦ ⟨fun hu ↦ by simp [Fin.lt_def.mp hu.1],
          fun hu ↦ ⟨Fin.lt_def.mpr (by omega), by rw [ha0 u (by omega), ha0 s hlt]⟩⟩,
        unitClip_of_mem_Icc (boolToReal_mem_Icc _)]; rfl
  have hS1 (hf : ceS T st ξ 0 < (M : ℝ) - ceSlack ε T) :
      ceNoisySum T (boolToReal ∘ h.2) ξ 1 = ceS T st ξ 1 := by
    have ha1 (t : Fin T) (h1 : M ≤ t.1) (h2 : t.1 < 2 * M) : h.1 t = 1 := by
      simp only [hstep t, not_lt.mpr h1, hS0, not_le.mpr hf, h2, ↓reduceIte]
    refine congrArg (· + ξ 1) <| Finset.sum_nbij (fun s : Fin T ↦ ⟨s.1 - M, by omega⟩)
      (fun _ hs ↦ by simp only [ceIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
      (fun _ hs₁ _ hs₂ hE ↦ Fin.ext <| by have := (Finset.mem_filter.mp hs₁).2.1
                                          have := (Finset.mem_filter.mp hs₂).2.1
                                          have := congrArg Fin.val hE; dsimp at this; omega)
      (fun u hu ↦ ⟨⟨u.1 + M, by have := (Finset.mem_filter.mp hu).2; omega⟩, by
        simp only [ceIdx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        omega, Fin.ext (Nat.add_sub_cancel u.1 M)⟩) fun s hs ↦ by
        have ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs).2; simp only [Fin.val_one, one_mul] at hs1 hs2
        rw [Function.comp_apply, DeterministicPolicy.runStack_snd_apply, ha1 s hs1 (by omega),
          hpc s M hs1 fun u ↦ ⟨fun ⟨hus, heq⟩ ↦ ⟨by
            by_contra hlt; exact absurd (((ha0 u (not_le.mp hlt)).symm.trans heq).trans
              (ha1 s hs1 (by omega))) (by decide), by have := Fin.lt_def.mp hus; omega⟩,
            fun ⟨hge, hus⟩ ↦ ⟨Fin.lt_def.mpr (by omega),
              by rw [ha1 u hge (by omega), ha1 s hs1 (by omega)]⟩⟩,
          unitClip_of_mem_Icc (boolToReal_mem_Icc _)]
  have h1z (hge : (M : ℝ) - ceSlack ε T ≤ ceS T st ξ 0) : pullCount 1 a = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun t _ ↦ by
      change h.1 t ≠ 1; simp only [hstep t, hS0, hge, ↓reduceIte]; split_ifs <;> decide
  refine ⟨h1z, ?_, ?_⟩
  · split_ifs with hlt
    · linarith [Nat.cast_le (α := ℝ).mpr (pullCount_le 1 a), Nat.cast_nonneg (α := ℝ) M]
    · rw [add_zero]; by_cases hge : (M : ℝ) - ceSlack ε T ≤ ceS T st ξ 0
      · rw [h1z hge]; simp
      · exact_mod_cast (Finset.card_le_card (t := Finset.univ.filter
            (fun t : Fin T ↦ M ≤ t.1 ∧ t.1 < M + M)) fun t ht ↦ by
          have hat : h.1 t = 1 := (Finset.mem_filter.mp ht).2
          simp only [hstep t, hS0, hge, hS1 (lt_of_not_ge hge), not_lt.mp hlt, ↓reduceIte] at hat
          by_cases ht1 : t.1 < M
          · simp [ht1] at hat
          · by_cases ht2 : t.1 < 2 * M
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, not_lt.mp ht1, by omega⟩
            · simp [ht1, ht2] at hat).trans_eq (ce_card_range_sub T M M (by omega))
  · split_ifs with hor
    · linarith [Nat.cast_le (α := ℝ).mpr (pullCount_le 0 a), Nat.cast_nonneg (α := ℝ) M]
    · rw [add_zero]; push Not at hor; exact_mod_cast (Finset.card_le_card (t := ceIdx T)
        fun t ht ↦ by
          have hat : h.1 t = 0 := (Finset.mem_filter.mp ht).2
          simp only [hstep t, hS0, not_le.mpr hor.1, hS1 hor.1, not_le.mpr hor.2, ↓reduceIte] at hat
          by_cases ht1 : t.1 < M
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1⟩
          · simp only [ht1, ↓reduceIte] at hat; split_ifs at hat <;> exact absurd hat (by decide)
        ).trans_eq (ce_card_lt T)
private lemma laplacePiMeasure_eval_tail {ε : ℝ} (hε : 0 < ε) (j : Fin 2) {z : ℝ} (hz : 0 ≤ z) :
    (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real {ξ | z ≤ ξ j} ≤ Real.exp (-ε * z / 2) ∧
    (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real {ξ | ξ j ≤ -z} = Real.exp (-ε * z) / 2 := by
  have hb := one_div_pos.mpr hε; have := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin 2 → ℝ)
  have hmap := laplacePiMeasure_map_eval hb (0 : Fin 2 → ℝ) j; refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · simp only [mul_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
    · refine (measureReal_mono (s₁ := {ξ : Fin 2 → ℝ | z ≤ ξ j}) (s₂ := eval j ⁻¹' Ioi (z / 2))
        fun _ (h : z ≤ _) ↦ show z / 2 < _ by linarith).trans ?_
      rw [← map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi, hmap, Pi.zero_apply,
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by linarith),
        show -(z / 2 - 0) / (1 / ε) = -ε * z / 2 by field_simp [hε.ne']; ring]
      linarith [Real.exp_pos (-ε * z / 2)]
  · rw [show {ξ : Fin 2 → ℝ | ξ j ≤ -z} = (Function.eval j) ⁻¹' Iic (-z) from rfl,
      ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic, hmap, Pi.zero_apply,
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith)]
    congr 2; field_simp [hε.ne']; ring
private lemma ce_noisy_tail {ε : ℝ} (hε : 0 < ε) (ν : BernoulliBandit 2) (T : ℕ) (i : Fin 2)
    {sgn δ : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∑ st : Fin 2 → Fin T → Bool, cePMF ν T st * (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real
      {ξ | (ceLen T : ℝ) * δ ≤ sgn * (ceS T st ξ i - (ceLen T : ℝ) * ν.μ i)}) ≤
      2 * Real.exp (-min (δ ^ 2 / 16) (ε * δ / 4) * (ceLen T : ℝ)) := by classical
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  let y (b : Bool) : ℝ := sgn * (boolToReal b - ν.μ i)
  let G (st : Fin 2 → Fin T → Bool) : Prop := (ceLen T : ℝ) * (δ / 2) ≤ ∑ s ∈ ceIdx T, y (st i s)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ G, two_mul]; refine add_le_add ?_ ?_
  · set lam := δ / 4; let w (j : Fin 2) (s : Fin T) (b : Bool) : ℝ :=
      bernoulliPMF (ν.μ j) b * if j = i ∧ s ∈ ceIdx T then Real.exp (lam * y b) else 1
    have hfold (g : Fin 2 → Fin T → ℝ) : (∏ j : Fin 2, ∏ s : Fin T,
        if j = i ∧ s ∈ ceIdx T then g j s else 1) = ∏ s ∈ ceIdx T, g i s := by
      rw [Finset.prod_eq_single i (fun _ _ hj ↦ Finset.prod_eq_one fun _ _ ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), ← Finset.prod_subset
          (Finset.subset_univ (ceIdx T)) fun _ _ hs ↦ by simp [hs]]
      exact Finset.prod_congr rfl fun _ hs ↦ by simp [hs]
    have hmgf : ∑ b : Bool, bernoulliPMF (ν.μ i) b * Real.exp (lam * y b) ≤ Real.exp (lam ^ 2) := by
      refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (show Real.exp (lam * y b) ≤
          1 + lam * y b + lam ^ 2 by
        have hy : |y b| ≤ 1 := by
          have ⟨_, _⟩ := ν.μ_mem_Icc i; dsimp [y]; rcases hsgn with rfl | rfl <;>
            cases b <;> rw [abs_le] <;> constructor <;> simp <;> linarith
        have hx : |lam * y b| ≤ 1 := by rw [abs_mul, abs_of_pos (by positivity : 0 < lam)]; exact
          (mul_le_of_le_one_right (by positivity) hy).trans (by dsimp [lam]; linarith)
        have hb := Real.exp_bound (x := lam * y b) hx two_pos
        rw [abs_sub_le_iff, show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide),
          sq_abs] at hb
        have hsq : (lam * y b) ^ 2 ≤ lam ^ 2 := by
          rw [mul_pow, ← sq_abs (y b)]
          exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [abs_nonneg (y b)])
        have h1 := hb.1; norm_num at h1; linarith) (bernoulliPMF_nonneg (ν.μ_mem_Icc i) b)).trans ?_
      rw [Fintype.sum_bool, show bernoulliPMF (ν.μ i) true * (1 + lam * y true + lam ^ 2) +
        bernoulliPMF (ν.μ i) false * (1 + lam * y false + lam ^ 2) = lam ^ 2 + 1 by simp [y]; ring]
      exact Real.add_one_le_exp _
    have hw_nn (j : Fin 2) (s : Fin T) : 0 ≤ ∑ b : Bool, w j s b := Finset.sum_nonneg fun b _ ↦
      mul_nonneg (bernoulliPMF_nonneg (ν.μ_mem_Icc j) b) (by split_ifs <;> positivity)
    have hpt : (∑ st ∈ Finset.univ.filter G, cePMF ν T st * (laplacePiMeasure (0 : Fin 2 → ℝ)
        (1 / ε)).real {ξ | (ceLen T : ℝ) * δ ≤ sgn * (ceS T st ξ i - (ceLen T : ℝ) * ν.μ i)}) ≤
        Real.exp (-lam * (ceLen T : ℝ) * (δ / 2)) * ∏ j, ∏ s, ∑ b, w j s b := by
      rw [← (Fintype.prod_sum _).symm.trans (Finset.prod_congr rfl fun _ _ ↦
        (Fintype.prod_sum _).symm), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun st _ ↦ ?_; rw [show ∏ j : Fin 2, ∏ s : Fin T, w j s (st j s) =
          cePMF ν T st * Real.exp (lam * ∑ s ∈ ceIdx T, y (st i s)) by simp only [w,
            Finset.prod_mul_distrib, cePMF, Finset.mul_sum, Real.exp_sum]; rw [hfold (fun j s ↦
            Real.exp (lam * y (st j s)))], ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
        ← Real.exp_add]
      split_ifs with h <;> [exact ((mul_le_mul_of_nonneg_left measureReal_le_one
        (cePMF_nonneg ν T st)).trans_eq (mul_one _)).trans (le_mul_of_one_le_right
          (cePMF_nonneg ν T st) (Real.one_le_exp (by dsimp [G, lam] at h ⊢; nlinarith)));
        exact mul_nonneg (cePMF_nonneg ν T st) (Real.exp_nonneg _)]
    refine (hpt.trans <| (mul_le_mul_of_nonneg_left ((show (∏ j : Fin 2, ∏ s : Fin T,
        ∑ b : Bool, w j s b) ≤ ∏ j : Fin 2, ∏ s : Fin T,
          if j = i ∧ s ∈ ceIdx T then Real.exp (lam ^ 2) else 1 by
      gcongr with j _ s _; · exact fun j _ ↦ Finset.prod_nonneg fun s _ ↦ hw_nn j s
      · exact fun s _ ↦ hw_nn j s
      · dsimp [w]; split_ifs with hji <;> [exact hji.1 ▸ hmgf; simp]).trans_eq <| by
      rw [hfold (fun _ _ ↦ Real.exp (lam ^ 2)), Finset.prod_const, ce_card_lt T,
        ← Real.exp_nat_mul]) (Real.exp_nonneg _)).trans_eq (show _ =
          Real.exp (-(δ ^ 2 / 16) * (ceLen T : ℝ)) by
        rw [← Real.exp_add]; congr 1; dsimp [lam]; ring)).trans <| Real.exp_le_exp.mpr <| by
      nlinarith [min_le_left (δ ^ 2 / 16) (ε * δ / 4), Nat.cast_nonneg (α := ℝ) (ceLen T)]
  · refine ((Finset.sum_le_sum (s := Finset.univ.filter (fun st ↦ ¬ G st)) fun st hs ↦
      mul_le_mul_of_nonneg_left (show (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real
          {ξ | (ceLen T : ℝ) * δ ≤ sgn * (ceS T st ξ i - (ceLen T : ℝ) * ν.μ i)} ≤
          Real.exp (-(ε * δ / 4) * (ceLen T : ℝ)) by
        have hlt := lt_of_not_ge (Finset.mem_filter.mp hs).2; dsimp [G, y] at hlt
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ce_card_lt T,
          nsmul_eq_mul] at hlt
        have hlap := laplacePiMeasure_eval_tail hε i (z := (ceLen T : ℝ) * (δ / 2)) (by positivity)
        rcases hsgn with rfl | rfl
        · exact (measureReal_mono (s₂ := {ξ | (ceLen T : ℝ) * (δ / 2) ≤ ξ i}) fun ξ hξ ↦
            show (ceLen T : ℝ) * (δ / 2) ≤ ξ i by
              change (ceLen T : ℝ) * δ ≤ _ at hξ; dsimp [ceS] at hξ; linarith).trans
              (hlap.1.trans_eq (by congr 1; ring))
        · refine (measureReal_mono (s₂ := {ξ | ξ i ≤ -((ceLen T : ℝ) * (δ / 2))}) fun ξ hξ ↦
            show ξ i ≤ -((ceLen T : ℝ) * (δ / 2)) by
              change (ceLen T : ℝ) * δ ≤ _ at hξ; dsimp [ceS] at hξ; linarith).trans
              (hlap.2.le.trans ?_)
          have hexp : Real.exp (-ε * ((ceLen T : ℝ) * (δ / 2))) ≤
              Real.exp (-(ε * δ / 4) * (ceLen T : ℝ)) := Real.exp_le_exp.mpr (by
            nlinarith [mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg (ceLen T)) hδ.le)])
          linarith [Real.exp_pos (-(ε * δ / 4) * (ceLen T : ℝ))]) (cePMF_nonneg ν T st)).trans <| by
      rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg
        (cePMF_nonneg ν T)).trans_eq (cePMF_sum_one ν T)) (Real.exp_nonneg _)).trans_eq
        (one_mul _)).trans <| Real.exp_le_exp.mpr <| by
      nlinarith [min_le_right (δ ^ 2 / 16) (ε * δ / 4), Nat.cast_nonneg (α := ℝ) (ceLen T)]
private lemma ce_comp_tail {ε : ℝ} (hε : 0 < ε) (ν : BernoulliBandit 2) (T : ℕ) (a b : Fin 2)
    (hμ : ν.μ b < ν.μ a) : let δ := (ν.μ a - ν.μ b) / 2; (∑ st : Fin 2 → Fin T → Bool,
      cePMF ν T st * (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real {ξ | ceS T st ξ a ≤
        ceS T st ξ b}) ≤ 4 * Real.exp (-min (δ ^ 2 / 16) (ε * δ / 4) * (ceLen T : ℝ)) := by
  intro δ; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith [ν.μ_le_one a, ν.μ_nonneg b]
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  refine (((Finset.sum_le_sum fun st _ ↦ mul_le_mul_of_nonneg_left
    ((measureReal_mono (s₁ := {ξ : Fin 2 → ℝ | ceS T st ξ a ≤ ceS T st ξ b}) fun ξ (hξ : _ ≤ _) ↦
      show ξ ∈ {ξ | (ceLen T : ℝ) * δ ≤ (-1 : ℝ) * (ceS T st ξ a - (ceLen T : ℝ) * ν.μ a)} ∪
        {ξ | (ceLen T : ℝ) * δ ≤ (1 : ℝ) * (ceS T st ξ b - (ceLen T : ℝ) * ν.μ b)} by
      by_contra hn; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
      dsimp [δ] at hn; nlinarith [Nat.cast_nonneg (α := ℝ) (ceLen T)]).trans
      (measureReal_union_le _ _)) (cePMF_nonneg ν T st)).trans_eq
    (by simp_rw [mul_add, Finset.sum_add_distrib])).trans (add_le_add
      (ce_noisy_tail hε ν T a (Or.inr rfl) hδ hδ1) (ce_noisy_tail hε ν T b (Or.inl rfl) hδ hδ1))
    ).trans_eq (by ring)
private lemma ceLen_eventually_eq :
    ∀ᶠ T : ℕ in atTop, ceLen T = Nat.ceil ((Real.log (T : ℝ)) ^ 2) := by
  have hlim : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ 2 / (T : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' (by filter_upwards [eventually_ge_atTop 1] with T _; simp)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 8] with T hle hT8; rw [div_le_iff₀ (by positivity : (0 : ℝ) < T)] at hle
  have : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
  exact min_eq_right (Nat.cast_le.mp (show (Nat.ceil ((Real.log (T : ℝ)) ^ 2) : ℝ) ≤ (T / 2 : ℕ) by
    linarith [(Nat.ceil_lt_add_one (sq_nonneg (Real.log (T : ℝ)))).le,
      show (8 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT8]))
private lemma tendsto_ce_rate {p c a : ℝ} (hp : 0 < p) (hc : 0 < c) : Tendsto (fun T : ℕ ↦ ((ceLen T
    : ℝ) + (T : ℝ) * (a * Real.exp (-c * (Real.log (T : ℝ)) ^ 2))) / (T : ℝ) ^ p) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-c * (Real.log (T : ℝ)) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (by
      filter_upwards [Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop) (2 / c), eventually_ge_atTop 2] with T hT hT2
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hlog : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT2)
      have h1 : 2 ≤ c * Real.log (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hT hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
        -c * (Real.log (T : ℝ)) ^ 2 ≤ -2 * Real.log (T : ℝ))) hT_pos.le).trans_eq <| by
        change (T : ℝ) * Real.exp (-2 * Real.log (T : ℝ)) = (T : ℝ) ^ (-1 : ℝ)
        rw [Real.rpow_def_of_pos hT_pos]; conv_lhs => arg 1; rw [← Real.exp_log hT_pos]
        rw [← Real.exp_add]; congr 1; ring)
      ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop)
  have hlog2 : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ 2 / (T : ℝ) ^ p) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' (by filter_upwards [eventually_ge_atTop 1] with T _; simp)
  have hinv : Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ p)⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).congr' (by
      filter_upwards [eventually_ge_atTop 1] with T _; exact Real.rpow_neg (Nat.cast_nonneg T) p)
  have hM : Tendsto (fun T : ℕ ↦ (ceLen T : ℝ) / (T : ℝ) ^ p) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (by
      filter_upwards [ceLen_eventually_eq, eventually_ge_atTop 1] with T hM _
      refine (div_le_div_of_nonneg_right (show (ceLen T : ℝ) ≤ (Real.log (T : ℝ)) ^ 2 + 1 by
        rw [hM]; exact (Nat.ceil_lt_add_one (sq_nonneg _)).le) (by positivity)).trans_eq ?_
      rw [add_div, one_div]) (by simpa using hlog2.add hinv)
  have hadd := hM.add ((hexp0.const_mul a).mul hinv); rw [mul_zero, add_zero] at hadd
  exact hadd.congr fun T ↦ by simp only [div_eq_mul_inv, add_mul, mul_assoc, mul_left_comm]
private lemma ce_expectedPulls_le {ε : ℝ} (hε : 0 < ε) (ν : BernoulliBandit 2) (T : ℕ) (a : Fin 2)
    (base : ℝ) (A : (Fin 2 → Fin T → Bool) → Set (Fin 2 → ℝ)) (hAm : ∀ st, MeasurableSet (A st))
    (hbd : ∀ st, cePMF ν T st ≠ 0 → ∀ ξ, (pullCount a ((boundaryCounterexampleDet ε T ξ).runStack
    st).1 : ℝ) ≤ base + (A st).indicator (fun _ ↦ (T : ℝ)) ξ) : expectedPulls
    (boundaryCounterexamplePolicy ε hε T) ν a ≤ base + (T : ℝ) * ∑ st, cePMF ν T st *
    (laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)).real (A st) := by
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  set P := laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε)
  rw [boundaryCounterexamplePolicy, expectedPulls_ofRandomized_eq_sum_stack]
  refine (Finset.sum_le_sum fun st _ ↦ (?_ : cePMF ν T st *
    ∫ ξ, (pullCount a ((boundaryCounterexampleDet ε T ξ).runStack st).1 : ℝ) ∂P ≤
      cePMF ν T st * (base + (T : ℝ) * P.real (A st)))).trans_eq <| by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, cePMF_sum_one ν T,
      one_mul, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  by_cases h0 : cePMF ν T st = 0; · simp [h0]
  · have hint : Integrable (fun ξ : Fin 2 → ℝ ↦
        (pullCount a ((boundaryCounterexampleDet ε T ξ).runStack st).1 : ℝ)) P :=
      Integrable.of_bound ((measurable_from_top.comp (measurable_to_countable' fun n ↦ by
        rw [show (fun ξ ↦ pullCount a ((boundaryCounterexampleDet ε T ξ).runStack st).1) ⁻¹' {n} =
          ⋃ h ∈ Finset.univ.filter (fun h : (Fin T → Fin 2) × (Fin T → Bool) ↦ pullCount a h.1 = n),
            {ξ | (boundaryCounterexampleDet ε T ξ).runStack st = h} by ext; simp]
        exact Finset.measurableSet_biUnion _ fun h _ ↦ measurableSet_runStack_eq _
          (measurable_boundaryCounterexampleDet ε T) st h)).aestronglyMeasurable) (T : ℝ)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast pullCount_le a _)
    refine mul_le_mul_of_nonneg_left ((integral_mono hint ((integrable_const base).add
      ((integrable_const (T : ℝ)).indicator (hAm st))) (hbd st h0)).trans_eq ?_)
      (cePMF_nonneg ν T st)
    change ∫ ξ, (base + (A st).indicator (fun _ ↦ (T : ℝ)) ξ) ∂P = _
    rw [integral_add (integrable_const _) ((integrable_const _).indicator (hAm st)), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ (hAm st), smul_eq_mul, mul_comm]
private lemma ce_regret_two_eq {T : ℕ} (π : BanditPolicy 2 T) (ν : BernoulliBandit 2) (a b : Fin 2)
    (hab : a ≠ b) (hopt : optimalMean ν = ν.μ a) :
    regret π ν = (ν.μ a - ν.μ b) * expectedPulls π ν b := by
  have hga : suboptimalityGap ν a = 0 := show optimalMean ν - ν.μ a = 0 by rw [hopt, sub_self]
  have hgb : suboptimalityGap ν b = ν.μ a - ν.μ b := show optimalMean ν - ν.μ b = _ by rw [hopt]
  rw [regret_eq_sum_suboptimalityGap_mul_expectedPulls, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp_all
/-- `boundaryCounterexamplePolicy ε hε` is consistent over all `2`-armed Bernoulli bandits. -/
theorem isConsistentPolicySeq_boundaryCounterexamplePolicy {ε : ℝ} (hε : 0 < ε) :
    IsConsistentPolicySeq (boundaryCounterexamplePolicy ε hε) univ := by
  have := isProbabilityMeasure_laplacePiMeasure (one_div_pos.mpr hε) (0 : Fin 2 → ℝ)
  set P := laplacePiMeasure (0 : Fin 2 → ℝ) (1 / ε); intro ν _ p hp
  have hsq (a b : Fin 2) (hab : a ≠ b) (hopt : optimalMean ν = ν.μ a) {c k : ℝ} (hc : 0 < c)
      (hbd : ∀ᶠ T : ℕ in atTop, expectedPulls (boundaryCounterexamplePolicy ε hε T) ν b ≤
        (ceLen T : ℝ) + (T : ℝ) * (k * Real.exp (-c * (Real.log (T : ℝ)) ^ 2))) :
      Tendsto (fun T : ℕ ↦ regret (boundaryCounterexamplePolicy ε hε T) ν / (T : ℝ) ^ p)
        atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (regret_nonneg _ ν) (by positivity))
    (by filter_upwards [hbd] with T hT; refine div_le_div_of_nonneg_right (le_trans ?_ hT)
          (by positivity); rw [ce_regret_two_eq _ ν a b hab hopt]; nlinarith [ν.μ_le_one a,
            ν.μ_nonneg b, expectedPulls_nonneg (boundaryCounterexamplePolicy ε hε T) ν b])
    (tendsto_ce_rate (c := c) (a := k) hp hc)
  rcases lt_trichotomy (ν.μ 0) (ν.μ 1) with h01 | heq | h10
  · set δ := (ν.μ 1 - ν.μ 0) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith [ν.μ_le_one 1, ν.μ_nonneg 0]
    set c := min (δ ^ 2 / 16) (ε * δ / 4); have hc := lt_min (by positivity : 0 < δ ^ 2 / 16)
      (by positivity : 0 < ε * δ / 4)
    refine hsq 1 0 (by decide) (optimalMean_two_eq (by decide) h01.le) (c := c) (k := 6) hc ?_
    filter_upwards [ceLen_eventually_eq, Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop) (2 / (ε * δ)), eventually_ge_atTop 2] with T hM hlog hT2
    have hMge : (Real.log (T : ℝ)) ^ 2 ≤ (ceLen T : ℝ) := hM ▸ Nat.le_ceil _
    have hslack : ceSlack ε T ≤ (ceLen T : ℝ) * δ := by
      have hlp := Real.log_pos (by exact_mod_cast hT2 : (1 : ℝ) < T)
      have h1 : 2 ≤ ε * δ * Real.log (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog (mul_pos hε hδ).le
        rwa [mul_div_cancel₀ _ (mul_pos hε hδ).ne'] at this
      exact (show (2 / ε) * Real.log (T : ℝ) ≤ (Real.log (T : ℝ)) ^ 2 * δ by
        have := mul_le_mul_of_nonneg_right h1 hlp.le; field_simp [hε.ne']; nlinarith).trans
        (by gcongr)
    let A1 (st : Fin 2 → Fin T → Bool) := {ξ | (ceLen T : ℝ) - ceSlack ε T ≤ ceS T st ξ 0}
    let A2 (st : Fin 2 → Fin T → Bool) := {ξ | ceS T st ξ 1 ≤ ceS T st ξ 0}
    exact (ce_expectedPulls_le hε ν T 0 (ceLen T : ℝ) (fun st ↦ A1 st ∪ A2 st)
      (fun _ ↦ (measurableSet_le measurable_const (measurable_const.add
        (measurable_pi_apply 0))).union (measurableSet_le (measurable_const.add
          (measurable_pi_apply 1)) (measurable_const.add (measurable_pi_apply 0))))
      (fun st _ ξ ↦ by simpa [indicator, A1, A2] using (ce_runStack_bounds ε T ξ st).2.2)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (((((Finset.sum_le_sum fun st _ ↦ mul_le_mul_of_nonneg_left (measureReal_union_le _ _)
          (cePMF_nonneg ν T st)).trans_eq (by simp_rw [mul_add, Finset.sum_add_distrib]; rfl)).trans
          (add_le_add ((Finset.sum_le_sum fun st _ ↦ mul_le_mul_of_nonneg_left
            (measureReal_mono (s₁ := A1 st) fun _ (hξ : _ ≤ _) ↦ show (ceLen T : ℝ) * δ ≤ (1 : ℝ) *
              (ceS T st _ 0 - (ceLen T : ℝ) * ν.μ 0) by
              have : 2 * δ ≤ 1 - ν.μ 0 := by dsimp [δ]; linarith [ν.μ_le_one 1]
              nlinarith [Nat.cast_nonneg (α := ℝ) (ceLen T)]) (cePMF_nonneg ν T st)).trans
            (ce_noisy_tail hε ν T 0 (Or.inl rfl) hδ hδ1)) (ce_comp_tail hε ν T 1 0 h01))).trans_eq
          (by ring)).trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (by norm_num)) (Nat.cast_nonneg T)))
  · simp [ce_regret_two_eq _ ν 0 1 (by decide) (optimalMean_two_eq (by decide) heq.symm.le), heq]
  · set δ := (ν.μ 0 - ν.μ 1) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
    set c := min (δ ^ 2 / 16) (ε * δ / 4); have hc := lt_min (by positivity : 0 < δ ^ 2 / 16)
      (by positivity : 0 < ε * δ / 4)
    refine hsq 0 1 (by decide) (optimalMean_two_eq (by decide) h10.le) (c := c) (k := 4) hc ?_
    filter_upwards [ceLen_eventually_eq] with T hM
    have hMge : (Real.log (T : ℝ)) ^ 2 ≤ (ceLen T : ℝ) := hM ▸ Nat.le_ceil _
    let A (st : Fin 2 → Fin T → Bool) := {ξ | ceS T st ξ 0 < ceS T st ξ 1}
    exact (ce_expectedPulls_le hε ν T 1 (ceLen T : ℝ) A (fun _ ↦ measurableSet_lt
      (measurable_const.add (measurable_pi_apply 0)) (measurable_const.add (measurable_pi_apply 1)))
      (fun st _ ξ ↦ by simpa [indicator, A] using (ce_runStack_bounds ε T ξ st).2.1)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (((Finset.sum_le_sum fun st _ ↦
        mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := A st) fun _ (h : _ < _) ↦ le_of_lt h)
          (cePMF_nonneg ν T st)).trans (ce_comp_tail hε ν T 0 1 h10)).trans <|
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
        (Nat.cast_nonneg T)))
/-- Sharp boundary counterexample at `optimalMean ν = 1`: on `ν = (1, 0)`,
`boundaryCounterexamplePolicy ε hε` is pure `ε`-DP and consistent (`Reg_T / log T → 0`), while
the asymptotic lower-bound expression evaluates strictly positively to `1 / ε`. -/
theorem exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one {ε : ℝ} (hε : 0 < ε) :
    let ν : BernoulliBandit 2 :=
      ⟨fun a ↦ if a = 0 then 1 else 0, fun a ↦ by fin_cases a <;> norm_num⟩
    optimalMean ν = 1 ∧ ∃ π : ∀ T : ℕ, BanditPolicy 2 T, (∀ T, IsViewDP (π T) ε) ∧
      (∀ T, IsTableDP (π T) ε) ∧ (∀ T, IsAdaptiveContinualPureDP (π T) ε) ∧
      IsConsistentPolicySeq π univ ∧ Tendsto (fun T : ℕ ↦ regret (π T) ν / Real.log (T : ℝ))
        atTop (𝓝 0) ∧ Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal
          (regret (π T) ν / Real.log (T : ℝ))) atTop < ENNReal.ofReal (∑ a ∈ Finset.univ.filter
            (fun a : Fin 2 ↦ 0 < suboptimalityGap ν a), suboptimalityGap ν a /
              privateTransportDiv ε (ν.μ a) (optimalMean ν)) := by
  intro ν; have hopt : optimalMean ν = 1 :=
    (optimalMean_two_eq (a := 0) (b := 1) (by decide) (by norm_num [ν])).trans (by simp [ν])
  have hreg_zero : Tendsto (fun T : ℕ ↦ regret (boundaryCounterexamplePolicy ε hε T) ν /
      Real.log (T : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by
      simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)).mul
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    · filter_upwards [eventually_ge_atTop 2] with T hT
      exact div_nonneg (regret_nonneg _ ν) (Real.log_pos (by exact_mod_cast hT)).le
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by exact_mod_cast hT2)).le
    rw [ce_regret_two_eq _ ν 0 1 (by decide) (by simpa [ν] using hopt),
      show ν.μ 0 - ν.μ 1 = 1 by simp [ν], one_mul]
    refine (ce_expectedPulls_le hε ν T 1 0 (fun _ ↦ {ξ : Fin 2 → ℝ | ξ 0 ≤ -ceSlack ε T})
      (fun _ ↦ measurableSet_le (measurable_pi_apply 0) measurable_const) fun st h0 ξ ↦ by
        have hall1 (s : Fin T) : st 0 s = true := by
          by_contra hf; exact h0 (Finset.prod_eq_zero (Finset.mem_univ 0)
            (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [ν, Bool.eq_false_iff.mpr hf])))
        by_cases hle : -ceSlack ε T ≤ ξ 0
        · rw [(ce_runStack_bounds ε T ξ st).1 (by simp [ceS, hall1, ce_card_lt T]; linarith)]
          simp [indicator_nonneg]
        · rw [zero_add, indicator_of_mem (by linarith : ξ 0 ≤ -ceSlack ε T)]
          exact_mod_cast pullCount_le 1 _).trans_eq ?_
    rw [zero_add, ← Finset.sum_mul, cePMF_sum_one, one_mul, (laplacePiMeasure_eval_tail hε 0
      (z := ceSlack ε T) (by unfold ceSlack; positivity)).2, show Real.exp (-ε * ceSlack ε T) =
        ((T : ℝ) ^ 2)⁻¹ by rw [show -ε * ceSlack ε T = -(2 * Real.log (T : ℝ)) by
          dsimp [ceSlack]; field_simp [hε.ne'], Real.exp_neg, show 2 * Real.log (T : ℝ) =
          Real.log ((T : ℝ) ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log
            (sq_pos_of_pos hT_pos)]]; field_simp
  refine ⟨hopt, boundaryCounterexamplePolicy ε hε, isViewDP_boundaryCounterexamplePolicy hε,
    fun T ↦ (isTableDP_iff_isViewDP _ ε).mpr (isViewDP_boundaryCounterexamplePolicy hε T),
    fun T ↦ (isAdaptiveContinualPureDP_iff_isViewDP _ ε).mpr
      (isViewDP_boundaryCounterexamplePolicy hε T),
    isConsistentPolicySeq_boundaryCounterexamplePolicy hε, hreg_zero, ?_⟩
  have hlim0 : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (regret (boundaryCounterexamplePolicy ε hε T) ν /
      Real.log (T : ℝ))) atTop (𝓝 0) := ((ENNReal.continuous_ofReal.tendsto 0).comp hreg_zero).trans
    (by rw [ENNReal.ofReal_zero])
  have hg0 : suboptimalityGap ν 0 = 0 := show optimalMean ν - ν.μ 0 = 0 by simp [hopt, ν]
  have hg1 : suboptimalityGap ν 1 = 1 := show optimalMean ν - ν.μ 1 = 1 by simp [hopt, ν]
  rw [hlim0.liminf_eq, show Finset.univ.filter (fun a : Fin 2 ↦ 0 < suboptimalityGap ν a) = {1} by
      ext a; fin_cases a <;> simp [hg0, hg1], Finset.sum_singleton, hg1, hopt, show ν.μ 1 = 0 by
      simp [ν], privateTransportDiv_one_right hε.le, sub_zero, abs_one, mul_one]
  exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr hε)
end BoundaryCounterexample
end Papers.arxiv_2505_05613
