module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17285.Defs
public import TauCeti.Probability.ConditionalProbability

/-!
# Harmonic Optional Stopping, Sphere Minima, Path Reversal, and Conditioned Level Bounds

Optional stopping for functions discrete-harmonic off a stopping set, sphere minimum attainment and
radial monotonicity for potentials on recurrent rooted networks, the positive-time level hitting
time `levelHitTime`, excursion path reversal, the last-exit conditioning bound, and the conditioned
dipole-potential tail inequality from Section 3 of Asaf Nachmias and Yuval Peres, *Every recurrent
network has a potential tending to infinity* (`arXiv:2502.17285`).

## Main declarations
- `Papers.«arxiv-2502.17285».martingale_stoppedAt_of_harmonic_off`,
  `Papers.«arxiv-2502.17285».integral_stoppedProcess_hittingAfter_of_harmonic_off`: martingale
  property and expectation conservation on `Filtration.piLE` for functions discrete-harmonic off
  `A`.
- `Papers.«arxiv-2502.17285».ae_hitting_sphere_of_notMem_ball`,
  `Papers.«arxiv-2502.17285».sInf_sphere_le_of_notMem_ball`,
  `Papers.«arxiv-2502.17285».sInf_compl_ball_eq_sInf_sphere`,
  `Papers.«arxiv-2502.17285».exists_mem_sphere_le_of_notMem_ball`,
  `Papers.«arxiv-2502.17285».sInf_sphere_mono`: sphere hitting before the root, minimum attainment
  over `(G.ball o r)ᶜ`, and radial monotonicity.
- `Papers.«arxiv-2502.17285».levelHitTime`, `Papers.«arxiv-2502.17285».levelHitTime_def`,
  `Papers.«arxiv-2502.17285».levelHitTime_lt_iff`,
  `Papers.«arxiv-2502.17285».prob_levelHitTime_lt_hitting_root_le`: positive-time level hitting
  time `T_M` and its bound `ℙ_v(T_M < τ_o) ≤ h(v) / M`.
- `Papers.«arxiv-2502.17285».cond_levelHitTime_lt_eq_symm`,
  `Papers.«arxiv-2502.17285».cond_levelHitTime_lt_root_le_prob`,
  `Papers.«arxiv-2502.17285».cond_prob_potential_ge_le_div`: excursion path-reversal symmetry,
  last-exit inequality, and `ℙ_o(h(X_ℓ) ≥ M | τ_v < τ_o^+) ≤ h(v) / M` for `0 < ℓ < d(o, v)`.

## Source correspondence
`PotentialKernel.tex`:
- `\label{remark:MR}` (lines 411–417): `martingale_stoppedAt_of_harmonic_off`,
  `integral_stoppedProcess_hittingAfter_of_harmonic_off`, `ae_hitting_sphere_of_notMem_ball`,
  `sInf_sphere_le_of_notMem_ball`, `sInf_compl_ball_eq_sInf_sphere`,
  `exists_mem_sphere_le_of_notMem_ball`, `sInf_sphere_mono`.
- `\label{lem:dipolePotential}` and `\label{eq:beforeReversing}`–`\label{eq:DPstep2}`:
  `levelHitTime`, `prob_levelHitTime_lt_hitting_root_le`, `cond_levelHitTime_lt_eq_symm`,
  `cond_levelHitTime_lt_root_le_prob`, `cond_prob_potential_ge_le_div`.
-/

public section

namespace Papers.arxiv_2502_17285

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Graph-distance and path-space hitting helpers -/

section PathHelpers

private lemma dist_le_of_adj_path {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {w : V}
    {ω : ℕ → V} (h0 : ω 0 = w) (hadj : ∀ t : ℕ, G.Adj (ω t) (ω (t + 1))) (t : ℕ) :
    G.dist w (ω t) ≤ t := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hadj t)
    have htri : G.dist w (ω (t + 1)) ≤ G.dist w (ω t) + G.dist (ω t) (ω (t + 1)) :=
      hconn.dist_triangle
    omega

private lemma hittingAfter_union_zero {V : Type*} (s₁ s₂ : Set V) (ω : ℕ → V) :
    hittingAfter (fun t ω ↦ ω t) (s₁ ∪ s₂) 0 ω =
      min (hittingAfter (fun t ω ↦ ω t) s₁ 0 ω) (hittingAfter (fun t ω ↦ ω t) s₂ 0 ω) := by
  apply WithTop.eq_of_forall_le_coe_iff; intro k
  rw [min_le_iff, hittingAfter_le_iff (i := k), hittingAfter_le_iff (i := k),
    hittingAfter_le_iff (i := k)]
  exact ⟨fun ⟨j, hj, hmem⟩ ↦ hmem.imp (fun h1 ↦ ⟨j, hj, h1⟩) (fun h2 ↦ ⟨j, hj, h2⟩),
    fun h ↦ h.elim (fun ⟨j, hj, h1⟩ ↦ ⟨j, hj, Or.inl h1⟩) (fun ⟨j, hj, h2⟩ ↦ ⟨j, hj, Or.inr h2⟩)⟩

private lemma hittingAfter_zero_eq_one_of_notMem {V : Type*} {s : Set V} {ω : ℕ → V}
    (h0 : ω 0 ∉ s) : hittingAfter (fun t ω ↦ ω t) s 0 ω = hittingAfter (fun t ω ↦ ω t) s 1 ω := by
  apply WithTop.eq_of_forall_le_coe_iff; intro k
  rw [hittingAfter_le_iff (i := k), hittingAfter_le_iff (i := k)]
  refine ⟨fun ⟨j, ⟨_, hjk⟩, hjs⟩ ↦ ?_, fun ⟨j, ⟨_, hjk⟩, hjs⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjk⟩, hjs⟩⟩
  exact (Nat.eq_zero_or_pos j).elim (fun hj0 ↦ absurd (hj0 ▸ hjs) h0)
    fun hjpos ↦ ⟨j, ⟨hjpos, hjk⟩, hjs⟩

private lemma cond_real_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) : (cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

private lemma measurable_of_countable_dom {α : Type*} [MeasurableSpace α] (f : V → α) :
    Measurable f := fun s _ ↦ (f ⁻¹' s).to_countable.measurableSet

private lemma measurable_hittingAfter_coord (s : Set V) (n : ℕ) :
    Measurable (hittingAfter (fun t (ω : ℕ → V) ↦ ω t) s n) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := n)
    s.to_countable.measurableSet).measurable'

private lemma ae_adj_succ_of_nontrivial [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (w : V) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac w) (infConductanceKernel c),
      ω 0 = w ∧ ∀ t : ℕ, G.Adj (ω t) (ω (t + 1)) := by
  let κ := infConductanceKernel c
  have hstep : ∀ t : ℕ, ∀ᵐ ω ∂markovChainLaw (Measure.dirac w) κ, G.Adj (ω t) (ω (t + 1)) := by
    intro t
    have hbad : MeasurableSet {p : V × V | ¬ G.Adj p.1 p.2} :=
      {p : V × V | ¬ G.Adj p.1 p.2}.to_countable.measurableSet
    rw [ae_iff]
    change markovChainLaw (Measure.dirac w) κ
      ((fun ω : ℕ → V ↦ (ω t, ω (t + 1))) ⁻¹' {p : V × V | ¬ G.Adj p.1 p.2}) = 0
    rw [← Measure.map_apply ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))) hbad,
      markovChainLaw_map_pair_succ (Measure.dirac w) κ t, Measure.compProd_apply hbad,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
    refine Eventually.of_forall fun x ↦ ?_
    simp only [Pi.zero_apply]; change κ x {y : V | ¬ G.Adj x y} = 0
    rw [← Measure.sum_smul_dirac (κ x), Measure.sum_apply_of_countable]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' y {z : V | ¬ G.Adj x z}.to_countable.measurableSet]
    by_cases hadj : G.Adj x y
    · simp [hadj]
    · rw [infConductanceKernel_apply_singleton_of_pos
        (hc.isLocallyFiniteConductance.finite_support x) (hc.infVertexConductance_pos hconn x),
        hc.eq_zero_iff.mpr hadj]; simp
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ w, ae_all_iff.mpr hstep] with ω h0 hall
  exact ⟨h0, hall⟩

private lemma ae_forall_dist_le (hconn : G.Connected) (hc : IsEdgeConductance G c) (w : V) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac w) (infConductanceKernel c),
      ∀ t : ℕ, G.dist w (ω t) ≤ t := by
  by_cases hnt : Nontrivial V
  · filter_upwards [ae_adj_succ_of_nontrivial hconn hc w] with ω ⟨h0, hadj⟩ t
    exact dist_le_of_adj_path hconn h0 hadj t
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact Eventually.of_forall fun ω t ↦ by
      rw [Subsingleton.elim (ω t) w, SimpleGraph.dist_self]; exact Nat.zero_le t

end PathHelpers

/-! ### Optional stopping for functions harmonic off a set -/

section OptionalStopping

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

private lemma sum_kernel_real_mul_eq_of_discreteLaplacian_eq_zero (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {h : V → ℝ} {x : V} (hlap : discreteLaplacian c h x = 0)
    {S : Finset V} (hnb : G.neighborFinset x ⊆ S) (hxS : x ∈ S) :
    ∑ y ∈ S, (infConductanceKernel c x).real {y} * h y = h x := by
  by_cases hnt : Nontrivial V
  · have hx_pos := hc.infVertexConductance_pos hconn x
    have hx_fin := hc.isLocallyFiniteConductance.finite_support x
    rw [← Finset.sum_subset hnb fun y _ hy ↦ by
      rw [infConductanceKernel_real_singleton_of_pos hx_fin hx_pos,
        hc.eq_zero_iff.mpr (by rwa [SimpleGraph.mem_neighborFinset] at hy)]; simp]
    rw [hc.discreteLaplacian_eq_sum] at hlap
    have hsplit : (∑ y ∈ G.neighborFinset x, (c x y : ℝ) * (h y - h x)) =
        (∑ y ∈ G.neighborFinset x, (c x y : ℝ) * h y) - infVertexConductance c x * h x := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hc.infVertexConductance_eq_sum x]
    have hterms : (∑ y ∈ G.neighborFinset x, (infConductanceKernel c x).real {y} * h y) =
        (infVertexConductance c x)⁻¹ * ∑ y ∈ G.neighborFinset x, (c x y : ℝ) * h y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [infConductanceKernel_real_singleton_of_pos hx_fin hx_pos]; ring
    rw [hterms, show ∑ y ∈ G.neighborFinset x, (c x y : ℝ) * h y =
      infVertexConductance c x * h x by linarith, inv_mul_cancel_left₀ hx_pos.ne']
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ absurd (Subsingleton.elim y x) hyx)
      (fun hxnot ↦ absurd hxS hxnot),
      show ({x} : Set V) = Set.univ from Set.ext fun y ↦ by simp [Subsingleton.elim y x],
      probReal_univ, one_mul]

/-- Stopping a function `h : V → ℝ` discrete-harmonic outside `A : Set V` at the first entrance time
`hittingAfter (fun t ω ↦ ω t) A 0` yields a martingale on `(ℕ → V, Filtration.piLE)` under the
network random walk law started at any vertex `w : V`. -/
theorem martingale_stoppedAt_of_harmonic_off {A : Set V} {h : V → ℝ}
    (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hharm : ∀ x ∉ A, discreteLaplacian c h x = 0) (w : V) :
    Martingale (stoppedProcess (fun t (ω : ℕ → V) ↦ h (ω t)) (hittingAfter (fun t ω ↦ ω t) A 0))
      Filtration.piLE (markovChainLaw (Measure.dirac w) (infConductanceKernel c)) := by
  classical
  let κ := infConductanceKernel c
  let P := markovChainLaw (Measure.dirac w) κ
  let ℱ : Filtration ℕ _ := Filtration.piLE (X := fun _ : ℕ ↦ V)
  let τ : (ℕ → V) → WithTop ℕ := hittingAfter (fun t ω ↦ ω t) A 0
  let u : ℕ → (ℕ → V) → ℝ := fun t ω ↦ h (ω t)
  let Y : ℕ → (ℕ → V) → ℝ := stoppedProcess u τ
  have hτ : IsStoppingTime ℱ τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter A.to_countable.measurableSet
  have hu_adp : StronglyAdapted ℱ u := fun t ↦
    ((measurable_of_countable_dom h).comp (Filtration.adapted_piLE t)).stronglyMeasurable
  have hY_adp : StronglyAdapted ℱ Y :=
    hu_adp.stoppedProcess_of_countable_range hτ (Set.to_countable _)
  have hae_dist := ae_forall_dist_le hconn hc w
  let B : ℕ → Finset V := fun n ↦ (finite_setOf_dist_le hconn w n).toFinset
  have hmem_B : ∀ {n : ℕ} {z : V}, G.dist w z ≤ n → z ∈ B n := fun hz ↦
    (finite_setOf_dist_le hconn w _).mem_toFinset.mpr hz
  have hY_int : ∀ i : ℕ, Integrable (Y i) P := fun i ↦ by
    refine Integrable.of_bound ((hY_adp i).mono (ℱ.le i)).aestronglyMeasurable
      ((B i).sup' ⟨w, hmem_B (by simp)⟩ fun z ↦ ‖h z‖) ?_
    filter_upwards [hae_dist] with ω hω
    exact Finset.le_sup' (fun z ↦ ‖h z‖)
      (hmem_B ((hω _).trans (WithTop.untopA_le (min_le_left (i : WithTop ℕ) (τ ω)))))
  refine martingale_of_setIntegral_eq_succ hY_adp hY_int fun i s hs ↦ ?_
  let s₁ : Set (ℕ → V) := s ∩ {ω | τ ω ≤ i}
  let s₂ : Set (ℕ → V) := s ∩ {ω | (i : WithTop ℕ) < τ ω}
  have hs₂_pi : MeasurableSet[ℱ i] s₂ := hs.inter (hτ.measurableSet_gt i)
  have hs₂_m : MeasurableSet s₂ := ℱ.le i s₂ hs₂_pi
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦
    not_lt_of_ge (show τ ω ≤ (i : WithTop ℕ) from h1.2) (show (i : WithTop ℕ) < τ ω from h2.2)
  have hunion : s₁ ∪ s₂ = s := Set.ext fun ω ↦ ⟨fun h ↦ h.elim And.left And.left,
    fun hω ↦ (le_or_gt (τ ω) (i : WithTop ℕ)).imp (And.intro hω) (And.intro hω)⟩
  have heq₁ : ∫ ω in s₁, Y i ω ∂P = ∫ ω in s₁, Y (i + 1) ω ∂P :=
    setIntegral_congr_fun (ℱ.le i _ (hs.inter (hτ.measurableSet_le i))) fun ω hω ↦ by
      have hle1 : τ ω ≤ WithTop.some i := Nat.cast_withTop i ▸ hω.2
      have hle2 : τ ω ≤ WithTop.some (i + 1) := hle1.trans (WithTop.coe_le_coe.mpr (Nat.le_succ i))
      change stoppedProcess u τ i ω = stoppedProcess u τ (i + 1) ω
      rw [stoppedProcess_eq_of_ge hle1, stoppedProcess_eq_of_ge hle2]
  have heq₂ : ∫ ω in s₂, Y i ω ∂P = ∫ ω in s₂, Y (i + 1) ω ∂P := by
    let F : Finset V := (B i).filter (· ∉ A)
    let Ex : V → Set (ℕ → V) := fun x ↦ s₂ ∩ {ω | ω i = x}
    have hEx_pi : ∀ x, MeasurableSet[ℱ i] (Ex x) := fun x ↦
      hs₂_pi.inter ((measurableSet_singleton x).preimage (Filtration.adapted_piLE i))
    have hEx_m : ∀ x, MeasurableSet (Ex x) := fun x ↦ ℱ.le i _ (hEx_pi x)
    have hEx_disj : Set.PairwiseDisjoint (F : Set V) Ex :=
      fun x _ y _ hxy ↦ Set.disjoint_left.mpr fun ω hx hy ↦ hxy (hx.2.symm.trans hy.2)
    have hs₂_ae : (⋃ x ∈ F, Ex x) =ᵐ[P] s₂ := by
      filter_upwards [hae_dist] with ω hω
      simp only [Ex, F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun hωs₂ ↦
        ⟨ω i, ⟨hmem_B (hω i), notMem_of_lt_hittingAfter hωs₂.2 (Nat.zero_le i)⟩, hωs₂, rfl⟩⟩
    rw [← setIntegral_congr_set hs₂_ae, ← setIntegral_congr_set hs₂_ae,
      integral_biUnion_finset F (fun x _ ↦ hEx_m x) hEx_disj (fun x _ ↦ (hY_int i).integrableOn),
      integral_biUnion_finset F (fun x _ ↦ hEx_m x) hEx_disj
        (fun x _ ↦ (hY_int (i + 1)).integrableOn)]
    refine Finset.sum_congr rfl fun x hxF ↦ ?_
    have hYi : ∫ ω in Ex x, Y i ω ∂P = P.real (Ex x) * h x := by
      rw [setIntegral_congr_fun (hEx_m x) fun ω hω ↦ by
        have hlt : WithTop.some i < τ ω := Nat.cast_withTop i ▸ hω.1.2
        change stoppedProcess u τ i ω = h x
        rw [stoppedProcess_eq_of_le hlt.le]; exact congrArg h hω.2, setIntegral_const, smul_eq_mul]
    let Ey : V → Set (ℕ → V) := fun y ↦ Ex x ∩ (fun ω : ℕ → V ↦ ω (i + 1)) ⁻¹' {y}
    have hEy_m : ∀ y, MeasurableSet (Ey y) := fun y ↦
      (hEx_m x).inter ((measurableSet_singleton y).preimage (measurable_pi_apply (i + 1)))
    have hEy_disj : Set.PairwiseDisjoint (B (i + 1) : Set V) Ey :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hEx_ae : (⋃ y ∈ B (i + 1), Ey y) =ᵐ[P] Ex x := by
      filter_upwards [hae_dist] with ω hω
      simp only [Ey, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun hωE ↦ ⟨ω (i + 1), hmem_B (hω (i + 1)), hωE, rfl⟩⟩
    rw [hYi, ← setIntegral_congr_set hEx_ae,
      integral_biUnion_finset (B (i + 1)) (fun y _ ↦ hEy_m y) hEy_disj
        (fun y _ ↦ (hY_int (i + 1)).integrableOn)]
    have hterm_y : ∀ y ∈ B (i + 1),
        ∫ ω in Ey y, Y (i + 1) ω ∂P = P.real (Ex x) * ((κ x).real {y} * h y) := fun y _ ↦ by
      have hval : ∫ ω in Ey y, Y (i + 1) ω ∂P = ∫ _ in Ey y, h y ∂P :=
        setIntegral_congr_fun (hEy_m y) fun ω hω ↦ by
          have hlt : WithTop.some i < τ ω := Nat.cast_withTop i ▸ hω.1.1.2
          have hle1 : WithTop.some (i + 1) ≤ τ ω := by
            cases hτw : τ ω with
            | top => exact le_top
            | coe m =>
              rw [hτw] at hlt
              exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
          change stoppedProcess u τ (i + 1) ω = h y
          rw [stoppedProcess_eq_of_le hle1]; exact congrArg h hω.2
      have hmeas_Ey : P (Ey y) = P (Ex x) * κ x {y} := by
        dsimp only [Ey]
        rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac w) κ i (hEx_pi x)
            (measurableSet_singleton y),
          setLIntegral_congr_fun (hEx_m x) (fun ω hω ↦ by rw [hω.2]), setLIntegral_const, mul_comm]
      rw [hval, setIntegral_const, smul_eq_mul, Measure.real, hmeas_Ey, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real, mul_assoc]
    rw [Finset.sum_congr rfl hterm_y, ← Finset.mul_sum]
    have hdx : G.dist w x ≤ i :=
      (finite_setOf_dist_le hconn w i).mem_toFinset.mp (Finset.mem_filter.mp hxF).1
    have hnb_sub : G.neighborFinset x ⊆ B (i + 1) := fun y hy ↦ by
      have hadj := (SimpleGraph.mem_neighborFinset G x y).mp hy
      have hdxy := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      exact hmem_B ((hconn.dist_triangle (v := x)).trans (by omega))
    rw [sum_kernel_real_mul_eq_of_discreteLaplacian_eq_zero hconn hc
      (hharm x (Finset.mem_filter.mp hxF).2) hnb_sub (hmem_B (hdx.trans (Nat.le_succ i)))]
  rw [← hunion, setIntegral_union hdisj hs₂_m (hY_int i).integrableOn (hY_int i).integrableOn,
    setIntegral_union hdisj hs₂_m (hY_int (i + 1)).integrableOn (hY_int (i + 1)).integrableOn,
    heq₁, heq₂]

/-- Stopping a function `h : V → ℝ` discrete-harmonic outside `A : Set V` at the first entrance time
`hittingAfter (fun t ω ↦ ω t) A 0` preserves expectation at every deterministic horizon `n : ℕ`. -/
theorem integral_stoppedProcess_hittingAfter_of_harmonic_off {A : Set V} {h : V → ℝ}
    (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hharm : ∀ x ∉ A, discreteLaplacian c h x = 0) (w : V) (n : ℕ) :
    ∫ ω, stoppedProcess (fun t (ω : ℕ → V) ↦ h (ω t)) (hittingAfter (fun t ω ↦ ω t) A 0) n ω
      ∂markovChainLaw (Measure.dirac w) (infConductanceKernel c) = h w := by
  have h0n := (martingale_stoppedAt_of_harmonic_off hconn hc hharm w).setIntegral_eq
    (Nat.zero_le n) MeasurableSet.univ
  rw [Measure.restrict_univ] at h0n; rw [← h0n]
  have hae : (fun ω : ℕ → V ↦ stoppedProcess (fun t ω ↦ h (ω t))
      (hittingAfter (fun t ω ↦ ω t) A 0) 0 ω) =ᵐ[
      markovChainLaw (Measure.dirac w) (infConductanceKernel c)] fun _ ↦ h w := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) w] with ω hω0
    rw [stoppedProcess_eq_of_le (le_hittingAfter ω), hω0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma mul_measureReal_le_of_harmonic_off {A : Set V} {h : V → ℝ}
    (hconn : G.Connected) (hc : IsEdgeConductance G c) (hnn : ∀ x, 0 ≤ h x)
    (hharm : ∀ x ∉ A, discreteLaplacian c h x = 0) (w : V) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {E : Set (ℕ → V)} (hE : MeasurableSet E)
    (hE_hit : ∀ ω ∈ E, hittingAfter (fun t ω ↦ ω t) A 0 ω ≠ ⊤ ∧
      c₀ ≤ h (ω (hittingAfter (fun t ω ↦ ω t) A 0 ω).untopA)) :
    c₀ * (markovChainLaw (Measure.dirac w) (infConductanceKernel c)).real E ≤ h w := by
  let P := markovChainLaw (Measure.dirac w) (infConductanceKernel c)
  let τ := hittingAfter (fun t (ω : ℕ → V) ↦ ω t) A 0
  let f : ℕ → (ℕ → V) → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (stoppedProcess (fun t (ω : ℕ → V) ↦ h (ω t)) τ n ω)
  have hmart := martingale_stoppedAt_of_harmonic_off hconn hc hharm w
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦ ENNReal.measurable_ofReal.comp
    ((hmart.stronglyMeasurable n).measurable.mono (Filtration.piLE.le n) le_rfl)
  have hlint_eq : ∀ n, ∫⁻ ω, f n ω ∂P = ENNReal.ofReal (h w) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n)
        (Eventually.of_forall fun _ ↦ hnn _),
      integral_stoppedProcess_hittingAfter_of_harmonic_off hconn hc hharm w n]
  have hpt : ∀ ω, E.indicator (fun _ ↦ ENNReal.ofReal c₀) ω ≤ liminf (fun n ↦ f n ω) atTop := by
    intro ω; by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE]
      obtain ⟨hne, hge⟩ := hE_hit ω hωE
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : WithTop ℕ) = τ ω := WithTop.ne_top_iff_exists.mp hne
      have hev : ∀ᶠ n in atTop, f n ω = ENNReal.ofReal (h (ω k)) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        dsimp only [f]; rw [stoppedProcess_eq_of_ge (hk ▸ WithTop.coe_le_coe.mpr hn), ← hk]; rfl
      rw [(tendsto_nhds_of_eventually_eq hev).liminf_eq]
      have hge0 : c₀ ≤ h (ω (τ ω).untopA) := hge
      exact ENNReal.ofReal_le_ofReal (by rwa [← hk] at hge0)
    · rw [Set.indicator_of_notMem hωE]; exact zero_le
  have hfatou : ENNReal.ofReal c₀ * P E ≤ ENNReal.ofReal (h w) :=
    (lintegral_indicator_const hE (ENNReal.ofReal c₀)).symm.trans_le <|
      (lintegral_mono hpt).trans <| (lintegral_liminf_le hf_meas).trans_eq <| by
        simp_rw [hlint_eq]; exact tendsto_const_nhds.liminf_eq
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal (hnn w), ← Measure.real]
    at hreal

end OptionalStopping

/-! ### Sphere minimum attainment and radial monotonicity on recurrent networks -/

section SphereMinimum

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- On a recurrent connected locally finite conductance network, almost every random-walk trajectory
started outside `G.ball o r` (`0 < r`) visits `sphere G o r` strictly before hitting `o`. -/
theorem ae_hitting_sphere_of_notMem_ball {o w : V} {r : ℕ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o) (hr : 0 < r)
    (hw : w ∉ G.ball o r) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac w) (infConductanceKernel c),
      hittingAfter (fun t ω ↦ ω t) (sphere G o r) 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω := by
  have hrw : r ≤ G.dist o w := not_lt.mp (mt (mem_ball_nat_iff hconn).mpr hw)
  have hwo : w ≠ o := by rintro rfl; simp only [SimpleGraph.dist_self] at hrw; omega
  have : Nontrivial V := ⟨⟨w, o, hwo⟩⟩
  have _ : Kernel.IsIrreducible Measure.count (infConductanceKernel c) :=
    hc.isIrreducible_infConductanceKernel hconn
  filter_upwards [ae_adj_succ_of_nontrivial hconn hc w,
    hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac w) o] with ω ⟨h0, hadj⟩ hhit
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hhit
  have hωm : ω m = o := by have := hittingAfter_mem_set_of_ne_top hhit; rwa [← hm] at this
  have hstep_iv : ∀ n : ℕ, G.dist o (ω n) < r → ∃ k < n, G.dist o (ω k) = r := fun n ↦ by
    induction n with
    | zero => intro hlt; exfalso; rw [h0] at hlt; omega
    | succ j ih =>
      intro hlt
      rcases lt_or_ge (G.dist o (ω j)) r with hlt_j | hge_j
      · obtain ⟨k, hkj, hkr⟩ := ih hlt_j; exact ⟨k, Nat.lt_succ_of_lt hkj, hkr⟩
      · have htri : G.dist o (ω j) ≤ G.dist o (ω (j + 1)) + G.dist (ω (j + 1)) (ω j) :=
          hconn.dist_triangle
        have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hadj j).symm
        exact ⟨j, Nat.lt_succ_self j, by omega⟩
  obtain ⟨k, hkm, hkr⟩ := hstep_iv m (by rw [hωm, SimpleGraph.dist_self]; exact hr)
  rw [← hm]
  exact lt_of_le_of_lt (hittingAfter_le_of_mem (Nat.zero_le k) (mem_sphere.mpr hkr))
    (WithTop.coe_lt_coe.mpr hkm)

/-- For any potential `ψ` on a recurrent rooted network `(G, c, o)`, positive radius `0 < r`, and
vertex `w ∉ G.ball o r`, `ψ w` is bounded below by the minimum of `ψ` on `sphere G o r`. -/
theorem sInf_sphere_le_of_notMem_ball {o w : V} {ψ : V → ℝ} {r : ℕ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hψ : IsNetworkPotential c o ψ) (hr : 0 < r) (hw : w ∉ G.ball o r) :
    sInf (ψ '' sphere G o r) ≤ ψ w := by
  have : Infinite V := hψ.infinite hc.isConductanceNetwork
  have hne : (ψ '' sphere G o r).Nonempty := (nonempty_sphere hconn o r).image ψ
  have hbdd : BddBelow (ψ '' sphere G o r) := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hψ.nonneg v⟩
  let E : Set (ℕ → V) :=
    {ω | hittingAfter (fun t ω ↦ ω t) (sphere G o r) 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω}
  have hE_meas : MeasurableSet E := measurableSet_lt
    (measurable_hittingAfter_coord (sphere G o r) 0) (measurable_hittingAfter_coord {o} 0)
  have hharm : ∀ x ∉ ({o} : Set V) ∪ sphere G o r, discreteLaplacian c ψ x = 0 := fun x hx ↦
    hψ.discreteLaplacian_of_ne fun hxo ↦ hx (Or.inl hxo)
  have hbound := mul_measureReal_le_of_harmonic_off hconn hc hψ.nonneg hharm w
    (le_csInf hne (by rintro _ ⟨v, -, rfl⟩; exact hψ.nonneg v)) hE_meas fun ω hω ↦ by
      change hittingAfter (fun t ω ↦ ω t) (sphere G o r) 0 ω <
        hittingAfter (fun t ω ↦ ω t) {o} 0 ω at hω
      have hne_sph : hittingAfter (fun t ω ↦ ω t) (sphere G o r) 0 ω ≠ ⊤ := ne_top_of_lt hω
      rw [hittingAfter_union_zero, min_eq_right hω.le]
      exact ⟨hne_sph, csInf_le hbdd ⟨_, hittingAfter_mem_set_of_ne_top hne_sph, rfl⟩⟩
  have hprob1 : markovChainLaw (Measure.dirac w) (infConductanceKernel c) E = 1 :=
    (prob_compl_eq_zero_iff hE_meas).mp (ae_iff.mp
      (ae_hitting_sphere_of_notMem_ball hconn hc hrec hr hw))
  rwa [Measure.real, hprob1, ENNReal.toReal_one, mul_one] at hbound

/-- On a recurrent rooted network, the infimum of a potential `ψ` outside `G.ball o r` (`0 < r`)
coincides with its infimum on the boundary sphere `sphere G o r`. -/
theorem sInf_compl_ball_eq_sInf_sphere {o : V} {ψ : V → ℝ} {r : ℕ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hψ : IsNetworkPotential c o ψ) (hr : 0 < r) :
    sInf (ψ '' (G.ball o r)ᶜ) = sInf (ψ '' sphere G o r) := by
  have : Infinite V := hψ.infinite hc.isConductanceNetwork
  have hsub : sphere G o r ⊆ (G.ball o r)ᶜ := fun v hv hvb ↦ by
    have := mem_sphere.mp hv; have := (mem_ball_nat_iff hconn).mp hvb; omega
  have hne_sph : (ψ '' sphere G o r).Nonempty := (nonempty_sphere hconn o r).image ψ
  refine le_antisymm (csInf_le_csInf ⟨0, by rintro _ ⟨v, -, rfl⟩; exact hψ.nonneg v⟩
    hne_sph (Set.image_mono hsub)) (le_csInf (hne_sph.mono (Set.image_mono hsub)) ?_)
  rintro _ ⟨w, hw, rfl⟩; exact sInf_sphere_le_of_notMem_ball hconn hc hrec hψ hr hw

/-- On a recurrent rooted network, for every `0 < r` and potential `ψ`, there exists a vertex on
`sphere G o r` attaining the minimum of `ψ` over all vertices outside `G.ball o r`. -/
theorem exists_mem_sphere_le_of_notMem_ball {o : V} {ψ : V → ℝ} {r : ℕ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hψ : IsNetworkPotential c o ψ) (hr : 0 < r) :
    ∃ v ∈ sphere G o r, ∀ w ∉ G.ball o r, ψ v ≤ ψ w := by
  classical
  have : Infinite V := hψ.infinite hc.isConductanceNetwork
  let hfin := finite_sphere hconn o r
  obtain ⟨v, hvS, hmin⟩ := hfin.toFinset.exists_min_image ψ
    (hfin.toFinset_nonempty.mpr (nonempty_sphere hconn o r))
  have hle_inf : ψ v ≤ sInf (ψ '' sphere G o r) := le_csInf ((nonempty_sphere hconn o r).image ψ)
    (by rintro _ ⟨u, hu, rfl⟩; exact hmin u (hfin.mem_toFinset.mpr hu))
  exact ⟨v, hfin.mem_toFinset.mp hvS,
    fun w hw ↦ hle_inf.trans (sInf_sphere_le_of_notMem_ball hconn hc hrec hψ hr hw)⟩

/-- For any potential `ψ` on a recurrent rooted network, `r ↦ sInf (ψ '' sphere G o r)` is
nondecreasing for `0 < r₁ ≤ r₂`. -/
theorem sInf_sphere_mono {o : V} {ψ : V → ℝ} {r₁ r₂ : ℕ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hψ : IsNetworkPotential c o ψ) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    sInf (ψ '' sphere G o r₁) ≤ sInf (ψ '' sphere G o r₂) := by
  have : Infinite V := hψ.infinite hc.isConductanceNetwork
  refine le_csInf ((nonempty_sphere hconn o r₂).image ψ) ?_
  rintro _ ⟨v, hv, rfl⟩
  refine sInf_sphere_le_of_notMem_ball hconn hc hrec hψ hr₁ fun hvb ↦ ?_
  have := mem_sphere.mp hv; have := (mem_ball_nat_iff hconn).mp hvb; omega

end SphereMinimum

/-! ### Level-set hitting time, maximal inequality, path reversal, and last-exit bound -/

section LevelHitAndExcursions

/-- First positive time `T_M = inf {t ≥ 1 : M ≤ h(ω t)}` at which a trajectory `ω : ℕ → V` enters
the upper level set `{u : V | M ≤ h u}`. -/
noncomputable def levelHitTime {V : Type*} (h : V → ℝ) (M : ℝ) (ω : ℕ → V) : WithTop ℕ :=
  hittingAfter (fun t ω ↦ ω t) {u : V | M ≤ h u} 1 ω

theorem levelHitTime_def {V : Type*} (h : V → ℝ) (M : ℝ) (ω : ℕ → V) :
    levelHitTime h M ω = hittingAfter (fun t ω ↦ ω t) {u : V | M ≤ h u} 1 ω := by rfl

@[simp, grind =]
theorem levelHitTime_lt_iff {V : Type*} {h : V → ℝ} {M : ℝ} {ω : ℕ → V} {k : ℕ} :
    levelHitTime h M ω < (k : WithTop ℕ) ↔ ∃ t : ℕ, 1 ≤ t ∧ t < k ∧ M ≤ h (ω t) := by
  rw [levelHitTime_def, Nat.cast_withTop, hittingAfter_lt_iff]
  simp only [Set.mem_Ico, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ⟨h1, h2⟩, h3⟩ ↦ ⟨t, h1, h2, h3⟩, fun ⟨t, h1, h2, h3⟩ ↦ ⟨t, ⟨h1, h2⟩, h3⟩⟩

private lemma levelHitTime_lt_withTop_iff {V : Type*} {h : V → ℝ} {M : ℝ} {ω : ℕ → V}
    {z : WithTop ℕ} :
    levelHitTime h M ω < z ↔ ∃ t : ℕ, 1 ≤ t ∧ (t : WithTop ℕ) < z ∧ M ≤ h (ω t) := by
  cases z with
  | coe k =>
    change levelHitTime h M ω < (k : WithTop ℕ) ↔ _; rw [levelHitTime_lt_iff]
    exact ⟨fun ⟨t, h1, h2, h3⟩ ↦ ⟨t, h1, WithTop.coe_lt_coe.mpr h2, h3⟩,
      fun ⟨t, h1, h2, h3⟩ ↦ ⟨t, h1, WithTop.coe_lt_coe.mp h2, h3⟩⟩
  | top =>
    rw [lt_top_iff_ne_top, levelHitTime_def, ne_eq, hittingAfter_eq_top_iff]; push Not
    exact ⟨fun ⟨t, ht1, hMt⟩ ↦ ⟨t, ht1, WithTop.coe_lt_top t, hMt⟩,
      fun ⟨t, ht1, _, hMt⟩ ↦ ⟨t, ht1, hMt⟩⟩

private def excEvent {V : Type*} (a b : V) : Set (ℕ → V) :=
  {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω < hittingAfter (fun t ω ↦ ω t) {a} 1 ω}

private def IsExcursionWord {V : Type*} (a b : V) (k : ℕ) (γ : Fin (k + 2) → V) : Prop :=
  γ 0 = a ∧ γ (Fin.last (k + 1)) = b ∧ ∀ i : Fin (k + 2), 0 < i.1 → i.1 < k + 1 → γ i ≠ a ∧ γ i ≠ b

private def excCyl {V : Type*} {k : ℕ} (γ : Fin (k + 2) → V) : Set (ℕ → V) :=
  (fun ω (i : Fin (k + 2)) ↦ ω i.1) ⁻¹' {γ}

private lemma measurableSet_excCyl {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {k : ℕ} (γ : Fin (k + 2) → V) : MeasurableSet (excCyl γ) :=
  (measurableSet_singleton γ).preimage (by fun_prop)

private lemma isExcursionWord_rev {V : Type*} {a b : V} {k : ℕ} {γ : Fin (k + 2) → V}
    (hγ : IsExcursionWord a b k γ) : IsExcursionWord b a k (γ ∘ Fin.rev) :=
  ⟨by simp [Fin.rev_zero, hγ.2.1], by simp [Fin.rev_last, hγ.1], fun i hi1 hi2 ↦
    (hγ.2.2 (Fin.rev i) (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)).symm⟩

private lemma hittingAfter_eq_and_lt_of_mem_excCyl {V : Type*} {a b : V} (hab : a ≠ b) {k : ℕ}
    {γ : Fin (k + 2) → V} (hγ : IsExcursionWord a b k γ) {ω : ℕ → V} (hω : ω ∈ excCyl γ) :
    hittingAfter (fun t ω ↦ ω t) {b} 0 ω = ((k + 1 : ℕ) : WithTop ℕ) ∧
      ((k + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun t ω ↦ ω t) {a} 1 ω := by
  have hcoord : ∀ i : Fin (k + 2), ω i.1 = γ i := fun i ↦ congrFun hω i
  have hb_end : ω (k + 1) = b := (hcoord (Fin.last (k + 1))).trans hγ.2.1
  have hle_b : hittingAfter (fun t ω ↦ ω t) {b} 0 ω ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le _) hb_end
  have hnot_le_k : ¬ hittingAfter (fun t ω ↦ ω t) {b} 0 ω ≤ (k : WithTop ℕ) := by
    rw [Nat.cast_withTop, hittingAfter_le_iff]; rintro ⟨j, ⟨_, hjk⟩, hjb⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hab (hγ.1.symm.trans ((hcoord 0).symm.trans hjb))
    · let idx : Fin (k + 2) := ⟨j, by omega⟩
      exact (hγ.2.2 idx hjpos (by change j < k + 1; omega)).2 ((hcoord idx).symm.trans hjb)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle_b)
  have hm_eq : m = k + 1 := by
    have h1 : m ≤ k + 1 := WithTop.coe_le_coe.mp (hm.symm ▸ hle_b)
    have h2 : ¬ m ≤ k := fun h ↦ hnot_le_k (hm ▸ WithTop.coe_le_coe.mpr h); omega
  refine ⟨hm.symm.trans (congrArg Nat.cast hm_eq), ?_⟩
  rw [lt_iff_not_ge, Nat.cast_withTop, hittingAfter_le_iff]; rintro ⟨j, ⟨hj1, hjk1⟩, hja⟩
  rcases eq_or_lt_of_le hjk1 with rfl | hjlt
  · exact hab (hja.symm.trans hb_end)
  · let idx : Fin (k + 2) := ⟨j, by omega⟩
    exact (hγ.2.2 idx hj1 hjlt).1 ((hcoord idx).symm.trans hja)

private lemma pairwise_disjoint_excCyl {V : Type*} {a b : V} (hab : a ≠ b)
    (Q : ∀ k : ℕ, (Fin (k + 2) → V) → Prop) :
    Pairwise fun (p₁ p₂ : {p : Σ k : ℕ, Fin (k + 2) → V //
        IsExcursionWord a b p.1 p.2 ∧ Q p.1 p.2}) ↦
      Disjoint (excCyl p₁.1.2) (excCyl p₂.1.2) := fun ⟨⟨k₁, γ₁⟩, h₁⟩ ⟨⟨k₂, γ₂⟩, h₂⟩ hpne ↦
  Set.disjoint_left.mpr fun ω hc₁ hc₂ ↦ hpne <| by
    have hk12 : k₁ + 1 = k₂ + 1 := Nat.cast_injective (R := WithTop ℕ)
      ((hittingAfter_eq_and_lt_of_mem_excCyl hab h₁.1 hc₁).1.symm.trans
        (hittingAfter_eq_and_lt_of_mem_excCyl hab h₂.1 hc₂).1)
    obtain rfl : k₁ = k₂ := by omega
    obtain rfl : γ₁ = γ₂ := (hc₁ : (fun i : Fin (k₁ + 2) ↦ ω i.1) = γ₁).symm.trans hc₂; rfl

private def preRootVisit {V : Type*} (v o : V) (m : ℕ) : Set (ℕ → V) :=
  (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' {u | u (Fin.last m) = v ∧ ∀ i : Fin (m + 1), u i ≠ o}

private lemma mem_preRootVisit_iff {V : Type*} {v o : V} {m : ℕ} {ω : ℕ → V} :
    ω ∈ preRootVisit v o m ↔ ω m = v ∧ ∀ j ≤ m, ω j ≠ o := by
  simp only [preRootVisit, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, Nat.lt_succ_of_le hj⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 i.1 (Nat.le_of_lt_succ i.2)⟩⟩

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

private lemma measurable_levelHitTime (h : V → ℝ) (M : ℝ) : Measurable (levelHitTime h M) :=
  measurable_hittingAfter_coord {u : V | M ≤ h u} 1

private lemma measurableSet_excEvent (a b : V) : MeasurableSet (excEvent a b) :=
  measurableSet_lt (measurable_hittingAfter_coord {b} 0) (measurable_hittingAfter_coord {a} 1)

/-- Optional-stopping maximal bound for a network potential `h`: for every vertex `v` and threshold
`0 < M`, the probability under `ℙ_v` that `h` reaches `M` at a positive time before hitting the root
`o` is at most `h v / M`. -/
theorem prob_levelHitTime_lt_hitting_root_le {o v : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) {M : ℝ} (hM : 0 < M) :
    (markovChainLaw (Measure.dirac v) (infConductanceKernel c)).real
      {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} ≤ h v / M := by
  let P := markovChainLaw (Measure.dirac v) (infConductanceKernel c)
  let S : Set (ℕ → V) := {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω}
  by_cases hvo : v = o
  · subst hvo
    have hsub0 : S ⊆ {ω | ¬ ω 0 = v} := fun ω hω h0 ↦ by
      have hhit0 : hittingAfter (fun t ω ↦ ω t) {v} 0 ω = 0 :=
        le_bot_iff.mp (hittingAfter_le_of_mem (Nat.zero_le 0) h0)
      have hlt0 : levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {v} 0 ω := hω
      rw [hhit0] at hlt0; exact not_lt_bot hlt0
    rw [Measure.real, measure_mono_null hsub0 (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero _ v)),
      ENNReal.toReal_zero, hh.apply_root, zero_div]
  · rcases le_or_gt M (h v) with hge | hlt
    · exact (measureReal_mono (Set.subset_univ S) (measure_ne_top _ _)).trans
        (probReal_univ.trans_le ((one_le_div hM).mpr hge))
    · let E : Set (ℕ → V) := {ω | ω 0 = v} ∩ S
      have hE_meas : MeasurableSet E := ((measurableSet_singleton v).preimage
        (measurable_pi_apply 0)).inter (measurableSet_lt (measurable_levelHitTime h M)
          (measurable_hittingAfter_coord {o} 0))
      have hharm : ∀ x ∉ ({o} : Set V) ∪ {u : V | M ≤ h u}, discreteLaplacian c h x = 0 :=
        fun x hx ↦ hh.discreteLaplacian_of_ne fun hxo ↦ hx (Or.inl hxo)
      have hbound := mul_measureReal_le_of_harmonic_off hconn hc hh.nonneg hharm v hM.le hE_meas
        fun ω ⟨hω0, hωS⟩ ↦ by
          change levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω at hωS
          have hnot : ω 0 ∉ {u : V | M ≤ h u} := by
            rw [Set.mem_ofPred_eq, (hω0 : ω 0 = v)]; exact not_le.mpr hlt
          have hne_lev : levelHitTime h M ω ≠ ⊤ := ne_top_of_lt hωS
          rw [hittingAfter_union_zero, hittingAfter_zero_eq_one_of_notMem hnot,
            show hittingAfter (fun t ω ↦ ω t) {u : V | M ≤ h u} 1 ω = levelHitTime h M ω from rfl,
            min_eq_right hωS.le]
          exact ⟨hne_lev, hittingAfter_mem_set_of_ne_top hne_lev⟩
      have hE_ae : E =ᵐ[P] S := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) v] with ω hω0
        simp [E, hω0]
      rw [measureReal_congr hE_ae] at hbound; exact (le_div_iff₀' hM).mpr hbound

private lemma detailed_balance_path_real [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) : ∀ {n : ℕ} (δ : Fin (n + 1) → V),
      infVertexConductance c (δ 0) *
          ∏ i : Fin n, (infConductanceKernel c (δ i.castSucc)).real {δ i.succ} =
        infVertexConductance c (δ (Fin.last n)) *
          ∏ i : Fin n,
            (infConductanceKernel c ((δ ∘ Fin.rev) i.castSucc)).real {(δ ∘ Fin.rev) i.succ}
  | 0, _ => by simp
  | n + 1, δ => by
    let κ := infConductanceKernel c
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    have ih := detailed_balance_path_real hconn hc (Fin.init δ)
    have hinit_prod : (∏ i : Fin n, (κ (δ i.castSucc.castSucc)).real {δ i.castSucc.succ}) =
        ∏ i : Fin n, (κ ((Fin.init δ) i.castSucc)).real {(Fin.init δ) i.succ} :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Fin.init, Fin.init, Fin.castSucc_succ]
    rw [hinit_prod, show δ 0 = (Fin.init δ) 0 from rfl, ih,
      show (Fin.init δ) (Fin.last n) = δ (Fin.last n).castSucc from rfl, Fin.succ_last,
      mul_right_comm, hc.detailed_balance_infConductanceKernel hconn (δ (Fin.last n).castSucc)
        (δ (Fin.last (n + 1))), Fin.prod_univ_succ]
    have hrev0_cs : (δ ∘ Fin.rev) (0 : Fin (n + 1)).castSucc = δ (Fin.last (n + 1)) := by
      simp [Fin.rev_zero]
    have hrev0_succ : (δ ∘ Fin.rev) (0 : Fin (n + 1)).succ = δ (Fin.last n).castSucc :=
      congrArg δ (Fin.ext (by simp [Fin.val_rev]))
    have hrev_tail : (∏ i : Fin n,
          (κ ((Fin.init δ ∘ Fin.rev) i.castSucc)).real {(Fin.init δ ∘ Fin.rev) i.succ}) =
        ∏ i : Fin n, (κ ((δ ∘ Fin.rev) i.succ.castSucc)).real {(δ ∘ Fin.rev) i.succ.succ} :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [show (Fin.init δ ∘ Fin.rev) i.castSucc = (δ ∘ Fin.rev) i.succ.castSucc from
            congrArg δ (Fin.ext (by simp [Fin.val_rev])),
          show (Fin.init δ ∘ Fin.rev) i.succ = (δ ∘ Fin.rev) i.succ.succ from
            congrArg δ (Fin.ext (by simp [Fin.val_rev]))]
    rw [hrev0_cs, hrev0_succ, hrev_tail]; ring

private lemma excCyl_measure_real {a : V} {k : ℕ} {γ : Fin (k + 2) → V} (hγ0 : γ 0 = a) :
    (markovChainLaw (Measure.dirac a) (infConductanceKernel c)).real (excCyl γ) =
      ∏ i : Fin (k + 1), (infConductanceKernel c (γ i.castSucc)).real {γ i.succ} := by
  let κ := infConductanceKernel c
  have hmap : markovChainLaw (Measure.dirac a) κ (excCyl γ) =
      ((markovChainLaw (Measure.dirac a) κ).map fun ω (i : Fin (k + 2)) ↦ ω i.1) {γ} :=
    (Measure.map_apply (by fun_prop) (measurableSet_singleton γ)).symm
  rw [Measure.real, hmap, markovChainLaw_map_prefix_apply_singleton, hγ0,
    Measure.dirac_apply_of_mem (Set.mem_singleton a), one_mul, ENNReal.toReal_prod]; rfl

private lemma excursion_event_ae_iUnion {a b : V} (hab : a ≠ b)
    (Q : ∀ k : ℕ, (Fin (k + 2) → V) → Prop) (P_path : (ℕ → V) → Prop)
    (hQP : ∀ {k : ℕ} {γ : Fin (k + 2) → V} {ω : ℕ → V},
      IsExcursionWord a b k γ → ω ∈ excCyl γ → (P_path ω ↔ Q k γ)) :
    ({ω : ℕ → V | ω ∈ excEvent a b ∧ P_path ω} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac a) (infConductanceKernel c)]
      ⋃ p : {p : Σ k : ℕ, Fin (k + 2) → V // IsExcursionWord a b p.1 p.2 ∧ Q p.1 p.2},
        excCyl p.1.2 := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) a] with ω hω0
  simp only [Set.mem_iUnion, Subtype.exists]
  refine ⟨?_, fun ⟨⟨k, γ⟩, ⟨hγ_word, hQ⟩, hω_cyl⟩ ↦
    let ⟨heq_b, hlt_a⟩ := hittingAfter_eq_and_lt_of_mem_excCyl hab hγ_word hω_cyl
    ⟨heq_b.trans_lt hlt_a, (hQP hγ_word hω_cyl).mpr hQ⟩⟩
  rintro ⟨hlt, hP⟩
  change hittingAfter (fun t ω ↦ ω t) {b} 0 ω < hittingAfter (fun t ω ↦ ω t) {a} 1 ω at hlt
  have hne : hittingAfter (fun t ω ↦ ω t) {b} 0 ω ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  have hωm : ω m = b := by have := hittingAfter_mem_set_of_ne_top hne; rwa [← hm] at this
  have hm_pos : 0 < m :=
    (Nat.eq_zero_or_pos m).resolve_left fun h0 ↦ hab (hω0.symm.trans (h0 ▸ hωm))
  let k : ℕ := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm_pos
  let γ : Fin (k + 2) → V := fun i ↦ ω i.1
  have hω_cyl : ω ∈ excCyl γ := rfl
  rw [← hm] at hlt
  have hγ_word : IsExcursionWord a b k γ :=
    ⟨hω0, by dsimp only [γ]; rw [Fin.val_last, hmk, hωm], fun i hi1 hi2 ↦
      ⟨notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (by omega : i.1 < m)).trans hlt) hi1,
        notMem_of_lt_hittingAfter (hm ▸ WithTop.coe_lt_coe.mpr (by omega : i.1 < m))
          (Nat.zero_le _)⟩⟩
  exact ⟨⟨k, γ⟩, ⟨hγ_word, (hQP hγ_word hω_cyl).mp hP⟩, hω_cyl⟩

private lemma vertexConductance_mul_excursion_symm [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {a b : V} (hab : a ≠ b)
    (Q : ∀ k : ℕ, (Fin (k + 2) → V) → Prop) (hQ_rev : ∀ k γ, Q k (γ ∘ Fin.rev) ↔ Q k γ)
    (P_path : V → (ℕ → V) → Prop)
    (hQP : ∀ {x y : V}, x ≠ y → ∀ {k : ℕ} {γ : Fin (k + 2) → V} {ω : ℕ → V},
      IsExcursionWord x y k γ → ω ∈ excCyl γ → (P_path y ω ↔ Q k γ)) :
    infVertexConductance c a *
        (markovChainLaw (Measure.dirac a) (infConductanceKernel c)).real
          {ω | ω ∈ excEvent a b ∧ P_path b ω} =
      infVertexConductance c b *
        (markovChainLaw (Measure.dirac b) (infConductanceKernel c)).real
          {ω | ω ∈ excEvent b a ∧ P_path a ω} := by
  let Pa := markovChainLaw (Measure.dirac a) (infConductanceKernel c)
  let Pb := markovChainLaw (Measure.dirac b) (infConductanceKernel c)
  let e : {p : Σ k : ℕ, Fin (k + 2) → V // IsExcursionWord a b p.1 p.2 ∧ Q p.1 p.2} ≃
      {p : Σ k : ℕ, Fin (k + 2) → V // IsExcursionWord b a p.1 p.2 ∧ Q p.1 p.2} :=
    { toFun := fun ⟨⟨k, γ⟩, h1, h2⟩ ↦
        ⟨⟨k, γ ∘ Fin.rev⟩, isExcursionWord_rev h1, (hQ_rev k γ).mpr h2⟩
      invFun := fun ⟨⟨k, γ⟩, h1, h2⟩ ↦
        ⟨⟨k, γ ∘ Fin.rev⟩, isExcursionWord_rev h1, (hQ_rev k γ).mpr h2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦
        Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by simp)))
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦
        Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun _ ↦ by simp))) }
  have hca_nn := infVertexConductance_nonneg c a
  have hcb_nn := infVertexConductance_nonneg c b
  have henn : ENNReal.ofReal (infVertexConductance c a) * Pa {ω | ω ∈ excEvent a b ∧ P_path b ω} =
      ENNReal.ofReal (infVertexConductance c b) * Pb {ω | ω ∈ excEvent b a ∧ P_path a ω} := by
    rw [measure_congr (excursion_event_ae_iUnion hab Q (P_path b) (hQP hab)),
      measure_congr (excursion_event_ae_iUnion hab.symm Q (P_path a) (hQP hab.symm)),
      measure_iUnion (pairwise_disjoint_excCyl hab Q) (fun p ↦ measurableSet_excCyl p.1.2),
      measure_iUnion (pairwise_disjoint_excCyl hab.symm Q) (fun p ↦ measurableSet_excCyl p.1.2),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← e.tsum_eq]
    refine tsum_congr fun ⟨⟨k, γ⟩, hγ_word, _⟩ ↦ ?_
    dsimp only at hγ_word
    change ENNReal.ofReal (infVertexConductance c a) * Pa (excCyl γ) =
      ENNReal.ofReal (infVertexConductance c b) * Pb (excCyl (γ ∘ Fin.rev))
    rw [show ENNReal.ofReal (infVertexConductance c a) * Pa (excCyl γ) =
          ENNReal.ofReal (infVertexConductance c a * Pa.real (excCyl γ)) by
          rw [ENNReal.ofReal_mul hca_nn, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)],
      show ENNReal.ofReal (infVertexConductance c b) * Pb (excCyl (γ ∘ Fin.rev)) =
          ENNReal.ofReal (infVertexConductance c b * Pb.real (excCyl (γ ∘ Fin.rev))) by
          rw [ENNReal.ofReal_mul hcb_nn, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
    congr 1
    rw [excCyl_measure_real hγ_word.1, excCyl_measure_real (isExcursionWord_rev hγ_word).1]
    have hdb := detailed_balance_path_real hconn hc γ; rwa [hγ_word.1, hγ_word.2.1] at hdb
  have htoReal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hca_nn,
    ENNReal.toReal_ofReal hcb_nn] at htoReal
  exact htoReal

/-- Excursion path-reversal symmetry: on a connected locally finite conductance network, for any
distinct vertices `v ≠ o`, function `h : V → ℝ`, and threshold `M : ℝ`, conditioning `ℙ_o` on
`τ_v < τ_o^+` gives `levelHitTime h M < τ_v` the exact same probability as conditioning `ℙ_v` on
`τ_o < τ_v^+` gives `levelHitTime h M < τ_o`. -/
theorem cond_levelHitTime_lt_eq_symm {o v : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hv : v ≠ o) (h : V → ℝ) (M : ℝ) :
    (cond (markovChainLaw (Measure.dirac o) (infConductanceKernel c))
      {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
      {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {v} 0 ω} =
    (cond (markovChainLaw (Measure.dirac v) (infConductanceKernel c))
      {ω | hittingAfter (fun t ω ↦ ω t) {o} 0 ω < hittingAfter (fun t ω ↦ ω t) {v} 1 ω}).real
      {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  let Pv := markovChainLaw (Measure.dirac v) (infConductanceKernel c)
  let E : V → Set (ℕ → V) := fun b ↦ {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {b} 0 ω}
  have hco_pos := hc.infVertexConductance_pos hconn o
  have hcv_pos := hc.infVertexConductance_pos hconn v
  have hden_symm : infVertexConductance c o * Po.real (excEvent o v) =
      infVertexConductance c v * Pv.real (excEvent v o) := by
    simpa only [and_true, Set.ofPred_mem_eq] using vertexConductance_mul_excursion_symm hconn hc
      hv.symm (fun _ _ ↦ True) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ True)
      (fun {_ _} _ {_ _ _} _ _ ↦ Iff.rfl)
  let Q : ∀ k : ℕ, (Fin (k + 2) → V) → Prop := fun k γ ↦
    ∃ i : Fin (k + 2), 0 < i.1 ∧ i.1 < k + 1 ∧ M ≤ h (γ i)
  have hQ_rev : ∀ k γ, Q k (γ ∘ Fin.rev) ↔ Q k γ := fun k γ ↦ by
    refine ⟨fun ⟨i, hi1, hi2, hMi⟩ ↦ ⟨Fin.rev i, ?_, ?_, hMi⟩,
      fun ⟨i, hi1, hi2, hMi⟩ ↦ ⟨Fin.rev i, ?_, ?_, by simpa using hMi⟩⟩ <;>
      · rw [Fin.val_rev]; omega
  have hnum_symm : infVertexConductance c o * Po.real (excEvent o v ∩ E v) =
      infVertexConductance c v * Pv.real (excEvent v o ∩ E o) :=
    vertexConductance_mul_excursion_symm hconn hc hv.symm Q hQ_rev (fun b ω ↦ ω ∈ E b)
      fun {x y} hxy {k γ ω} hγ hω ↦ by
        have hb_eq := (hittingAfter_eq_and_lt_of_mem_excCyl hxy hγ hω).1
        have hcoord : ∀ i : Fin (k + 2), ω i.1 = γ i := fun i ↦ congrFun hω i
        dsimp only [E, Set.mem_ofPred_eq]; rw [hb_eq, levelHitTime_lt_iff]
        exact ⟨fun ⟨t, ht1, htk, hMt⟩ ↦ ⟨⟨t, by omega⟩, ht1, htk, (hcoord ⟨t, by omega⟩) ▸ hMt⟩,
          fun ⟨i, hi1, hi2, hMi⟩ ↦ ⟨i.1, hi1, hi2, (hcoord i).symm ▸ hMi⟩⟩
  have hden_eq : Po.real (excEvent o v) =
      (infVertexConductance c v / infVertexConductance c o) * Pv.real (excEvent v o) := by
    rw [div_mul_eq_mul_div, eq_div_iff hco_pos.ne', mul_comm, hden_symm]
  have hnum_eq : Po.real (excEvent o v ∩ E v) =
      (infVertexConductance c v / infVertexConductance c o) * Pv.real (excEvent v o ∩ E o) := by
    rw [div_mul_eq_mul_div, eq_div_iff hco_pos.ne', mul_comm, hnum_symm]
  change (cond Po (excEvent o v)).real (E v) = (cond Pv (excEvent v o)).real (E o)
  rw [cond_real_eq_div Po (measurableSet_excEvent o v),
    cond_real_eq_div Pv (measurableSet_excEvent v o), hnum_eq, hden_eq,
    mul_div_mul_left _ _ (div_pos hcv_pos hco_pos).ne']

private lemma measurableSet_preRootVisit (v o : V) (m : ℕ) : MeasurableSet (preRootVisit v o m) :=
  {u : Fin (m + 1) → V | u (Fin.last m) = v ∧ ∀ i, u i ≠ o}.to_countable.measurableSet.preimage
    (by fun_prop)

private lemma preRootVisit_inter_shift_measure {v o : V} (m : ℕ) {B : Set (ℕ → V)}
    (hB : MeasurableSet B) :
    markovChainLaw (Measure.dirac v) (infConductanceKernel c)
        (preRootVisit v o m ∩ (shift V)^[m] ⁻¹' B) =
      markovChainLaw (Measure.dirac v) (infConductanceKernel c) (preRootVisit v o m) *
        markovChainLaw (Measure.dirac v) (infConductanceKernel c) B := by
  let κ := infConductanceKernel c
  let Pv := markovChainLaw (Measure.dirac v) κ
  have hlaw := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac v) κ m
    {u : Fin (m + 1) → V | u (Fin.last m) = v ∧ ∀ i, u i ≠ o}.to_countable.measurableSet
  have hmap_v : (Pv.restrict (preRootVisit v o m)).map (fun ω ↦ ω m) =
      Pv (preRootVisit v o m) • Measure.dirac v := by
    rw [Measure.map_congr (ae_restrict_of_forall_mem (measurableSet_preRootVisit v o m)
      fun _ hω ↦ (mem_preRootVisit_iff.mp hω).1), Measure.map_const, Measure.restrict_apply_univ]
  have hsmul : markovChainLaw (Pv (preRootVisit v o m) • Measure.dirac v) κ =
      Pv (preRootVisit v o m) • Pv := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable,
      ← Measure.markovChainLaw_eq_comp]
  rw [show (fun ω : ℕ → V ↦ fun i : Fin (m + 1) ↦ ω i.1) ⁻¹' _ = preRootVisit v o m from rfl,
    hmap_v, hsmul] at hlaw
  have happ := congrArg (fun μ : Measure (ℕ → V) ↦ μ B) hlaw
  rwa [Measure.map_apply (measurable_shift_iterate m) hB,
    Measure.restrict_apply (hB.preimage (measurable_shift_iterate m)),
    Set.inter_comm, smul_apply, smul_eq_mul] at happ

/-- Last-exit conditioning inequality: on a recurrent rooted network `(G, c, o)`, for every
`v ≠ o`, function `h : V → ℝ`, and threshold `M : ℝ`, the probability under `ℙ_v` conditioned on
`τ_o < τ_v^+` that `levelHitTime h M < τ_o` is bounded above by `ℙ_v(levelHitTime h M < τ_o)`. -/
theorem cond_levelHitTime_lt_root_le_prob {o v : V} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o) (hv : v ≠ o)
    (h : V → ℝ) (M : ℝ) :
    (cond (markovChainLaw (Measure.dirac v) (infConductanceKernel c))
      {ω | hittingAfter (fun t ω ↦ ω t) {o} 0 ω < hittingAfter (fun t ω ↦ ω t) {v} 1 ω}).real
      {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} ≤
    (markovChainLaw (Measure.dirac v) (infConductanceKernel c)).real
      {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} := by
  classical
  let κ := infConductanceKernel c
  let Pv := markovChainLaw (Measure.dirac v) κ
  let Sv := excEvent v o
  let Ev : Set (ℕ → V) := {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω}
  have hSv_meas : MeasurableSet Sv := measurableSet_excEvent v o
  have hEv_meas : MeasurableSet Ev :=
    measurableSet_lt (measurable_levelHitTime h M) (measurable_hittingAfter_coord {o} 0)
  have hdisj : ∀ {B : Set (ℕ → V)}, B ⊆ Sv →
      Pairwise fun m₁ m₂ ↦ Disjoint (preRootVisit v o m₁ ∩ (shift V)^[m₁] ⁻¹' B)
        (preRootVisit v o m₂ ∩ (shift V)^[m₂] ⁻¹' B) := fun {B} hBS ↦ by
    have haux : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → Disjoint (preRootVisit v o m₁ ∩ (shift V)^[m₁] ⁻¹' B)
        (preRootVisit v o m₂ ∩ (shift V)^[m₂] ⁻¹' B) := fun {m₁ m₂} hlt ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        obtain ⟨hv₂, hno₂⟩ := mem_preRootVisit_iff.mp h2.1
        have hv_shift : ((shift V)^[m₁] ω) (m₂ - m₁) ∈ ({v} : Set V) := by
          rw [Set.mem_singleton_iff, shift_iterate_apply, Nat.sub_add_cancel hlt.le]; exact hv₂
        have hd_pos : 1 ≤ m₂ - m₁ := by omega
        have hlt_o : hittingAfter (fun t ω ↦ ω t) {o} 0 ((shift V)^[m₁] ω) <
            ((m₂ - m₁ : ℕ) : WithTop ℕ) := lt_of_lt_of_le (hBS h1.2)
          (hittingAfter_le_of_mem (u := fun t (η : ℕ → V) ↦ η t) hd_pos hv_shift)
        rw [Nat.cast_withTop, hittingAfter_lt_iff] at hlt_o; obtain ⟨j, ⟨_, hjm⟩, hjo⟩ := hlt_o
        rw [Set.mem_singleton_iff, shift_iterate_apply] at hjo; exact hno₂ (j + m₁) (by omega) hjo
    exact fun m₁ m₂ hne ↦ (lt_or_gt_of_ne hne).elim haux fun hgt ↦ (haux hgt).symm
  let Gdiag : ℝ≥0∞ := ∑' m : ℕ, Pv (preRootVisit v o m)
  have hsum_eq : ∀ {B : Set (ℕ → V)}, MeasurableSet B → B ⊆ Sv →
      Gdiag * Pv B = Pv (⋃ m : ℕ, preRootVisit v o m ∩ (shift V)^[m] ⁻¹' B) := fun {B} hBm hBS ↦ by
    rw [← ENNReal.tsum_mul_right, tsum_congr fun m ↦ (preRootVisit_inter_shift_measure m hBm).symm,
      measure_iUnion (hdisj hBS) fun m ↦
        (measurableSet_preRootVisit v o m).inter (hBm.preimage (measurable_shift_iterate m))]
  have _ : Kernel.IsIrreducible Measure.count κ := hc.isIrreducible_infConductanceKernel hconn
  have hLm_univ : (⋃ m : ℕ, preRootVisit v o m ∩ (shift V)^[m] ⁻¹' Sv) =ᵐ[Pv] Set.univ := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ v,
      hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac v) o] with ω hω0 hhit
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hhit
    have hωN : ω N = o := by have := hittingAfter_mem_set_of_ne_top hhit; rwa [← hN] at this
    have hN_pos : 0 < N :=
      (Nat.eq_zero_or_pos N).resolve_left fun h0 ↦ hv (hω0.symm.trans (h0 ▸ hωN))
    let Fv : Finset ℕ := (Finset.range N).filter fun t ↦ ω t = v
    have hFv_ne : Fv.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, hω0⟩⟩
    let m : ℕ := Fv.max' hFv_ne
    have hm_mem : m ∈ Fv := Finset.max'_mem Fv hFv_ne
    have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    refine ⟨m, mem_preRootVisit_iff.mpr ⟨(Finset.mem_filter.mp hm_mem).2, fun j hjm ↦
      notMem_of_lt_hittingAfter (hN ▸ WithTop.coe_lt_coe.mpr (by omega : j < N))
        (Nat.zero_le j)⟩, ?_⟩
    change hittingAfter (fun t ω ↦ ω t) {o} 0 ((shift V)^[m] ω) <
      hittingAfter (fun t ω ↦ ω t) {v} 1 ((shift V)^[m] ω)
    have ho_sh : ((shift V)^[m] ω) (N - m) ∈ ({o} : Set V) := by
      rw [Set.mem_singleton_iff, shift_iterate_apply, Nat.sub_add_cancel hm_lt.le, hωN]
    refine lt_of_le_of_lt
      (hittingAfter_le_of_mem (u := fun t (η : ℕ → V) ↦ η t) (Nat.zero_le _) ho_sh) ?_
    rw [lt_iff_not_ge, hittingAfter_le_iff]; rintro ⟨k, ⟨hk1, hk_le⟩, hkv⟩
    rw [Set.mem_singleton_iff, shift_iterate_apply] at hkv
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · rw [Nat.sub_add_cancel hm_lt.le, hωN] at hkv; exact hv hkv.symm
    · have := Finset.le_max' Fv (k + m)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkv⟩); omega
  have hL'm_sub : (⋃ m : ℕ, preRootVisit v o m ∩ (shift V)^[m] ⁻¹' (Sv ∩ Ev)) ⊆ Ev := by
    rintro ω hω; obtain ⟨m, hAm_ω, _, hEv_ω⟩ := Set.mem_iUnion.mp hω
    obtain ⟨_, hno_m⟩ := mem_preRootVisit_iff.mp hAm_ω
    change levelHitTime h M ((shift V)^[m] ω) <
      hittingAfter (fun t ω ↦ ω t) {o} 0 ((shift V)^[m] ω) at hEv_ω
    change levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω
    rw [levelHitTime_lt_withTop_iff] at hEv_ω ⊢; obtain ⟨t, ht1, ht_lt_o, hMt⟩ := hEv_ω
    rw [shift_iterate_apply] at hMt; refine ⟨t + m, by omega, ?_, hMt⟩
    rw [lt_iff_not_ge, Nat.cast_withTop, hittingAfter_le_iff]; rintro ⟨j, ⟨_, hj_le⟩, hjo⟩
    rcases le_or_gt j m with hjm | hmj
    · exact hno_m j hjm hjo
    · have hsh_j : ((shift V)^[m] ω) (j - m) ∈ ({o} : Set V) := by
        rw [Set.mem_singleton_iff, shift_iterate_apply, Nat.sub_add_cancel hmj.le, hjo]
      have hle_sh := hittingAfter_le_of_mem (u := fun t (η : ℕ → V) ↦ η t) (Nat.zero_le _) hsh_j
      have hlt_jm : t < j - m := WithTop.coe_lt_coe.mp (lt_of_lt_of_le ht_lt_o hle_sh); omega
  have h1 : Gdiag * Pv Sv = 1 :=
    (hsum_eq hSv_meas Set.Subset.rfl).trans ((measure_congr hLm_univ).trans measure_univ)
  have h2 : Gdiag * Pv (Sv ∩ Ev) ≤ Pv Ev :=
    (hsum_eq (hSv_meas.inter hEv_meas) Set.inter_subset_left).trans_le (measure_mono hL'm_sub)
  have hSv_ne_zero : Pv Sv ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  refine ENNReal.toReal_mono (measure_ne_top Pv Ev) ?_
  calc (cond Pv Sv) Ev = (Pv Sv)⁻¹ * Pv (Sv ∩ Ev) := cond_apply hSv_meas Pv Ev
    _ = (Gdiag * Pv Sv) * (Pv Sv)⁻¹ * Pv (Sv ∩ Ev) := by rw [h1, one_mul]
    _ = Gdiag * (Pv Sv * (Pv Sv)⁻¹) * Pv (Sv ∩ Ev) := by rw [mul_assoc Gdiag]
    _ = Gdiag * Pv (Sv ∩ Ev) := by
        rw [ENNReal.mul_inv_cancel hSv_ne_zero (measure_ne_top _ _), mul_one]
    _ ≤ Pv Ev := h2

/-- Conditioned dipole-potential tail bound: for any network potential `h` on a recurrent rooted
network `(G, c, o)`, vertex `v ≠ o`, threshold `0 < M`, and step `0 < ℓ < G.dist o v`, the
probability under `ℙ_o` conditioned on `τ_v < τ_o^+` that `M ≤ h(X_ℓ)` is at most `h v / M`. -/
theorem cond_prob_potential_ge_le_div {o v : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hh : IsNetworkPotential c o h) (hv : v ≠ o) {M : ℝ} (hM : 0 < M) {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_lt : ℓ < G.dist o v) :
    (cond (markovChainLaw (Measure.dirac o) (infConductanceKernel c))
      {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω}).real
      {ω | M ≤ h (ω ℓ)} ≤ h v / M := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩
  let Po := markovChainLaw (Measure.dirac o) (infConductanceKernel c)
  let Eo : Set (ℕ → V) := {ω | levelHitTime h M ω < hittingAfter (fun t ω ↦ ω t) {v} 0 ω}
  let Good : Set (ℕ → V) := {ω | ω 0 = o ∧ ∀ t : ℕ, G.Adj (ω t) (ω (t + 1))}
  have hGood_null : Po Goodᶜ = 0 := ae_iff.mp (ae_adj_succ_of_nontrivial hconn hc o)
  have hsub : excEvent o v ∩ {ω | M ≤ h (ω ℓ)} ⊆ (excEvent o v ∩ Eo) ∪ Goodᶜ := by
    intro ω ⟨hωS, hMℓ⟩; by_cases hG : ω ∈ Good
    · refine Or.inl ⟨hωS, lt_of_le_of_lt (hittingAfter_le_of_mem hℓ_pos hMℓ) ?_⟩
      rw [lt_iff_not_ge, hittingAfter_le_iff]; rintro ⟨j, ⟨_, hjℓ⟩, hjv⟩
      have hdj : G.dist o (ω j) ≤ j := dist_le_of_adj_path hconn hG.1 hG.2 j
      rw [(hjv : ω j = v)] at hdj; omega
    · exact Or.inr hG
  have hmeas_le : Po (excEvent o v ∩ {ω | M ≤ h (ω ℓ)}) ≤ Po (excEvent o v ∩ Eo) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hGood_null, add_zero]))
  have hstep1 : (cond Po (excEvent o v)).real {ω | M ≤ h (ω ℓ)} ≤
      (cond Po (excEvent o v)).real Eo := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [cond_apply (measurableSet_excEvent o v), cond_apply (measurableSet_excEvent o v)]
    exact mul_le_mul_right hmeas_le _
  exact hstep1.trans <| (cond_levelHitTime_lt_eq_symm hconn hc hv h M).trans_le <|
    (cond_levelHitTime_lt_root_le_prob hconn hc hrec hv h M).trans
      (prob_levelHitTime_lt_hitting_root_le hconn hc hh hM)

end LevelHitAndExcursions

end Papers.arxiv_2502_17285

end
