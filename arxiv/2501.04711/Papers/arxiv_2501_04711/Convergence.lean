module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.QuasiNewtonMethod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Section 5: Regular Points, Global Convergence, and Superlinear Convergence Rate

This module formalizes Section 5 (`\label{section5}`, `Revision_Paper.tex`, lines 944–1214) of
`arXiv:2501.04711`:

1. **Regular points and local partition inclusion (Definition 5.1, Lemma 5.2,
`Revision_Paper.tex:947-957`)**:
   `IsRegularPoint`, `IsPartitionRegularPoint`, `eventually_minCard_eq_and_partitionSet_subset`
   (`w(x) = w̄` and `P_x ⊆ P_{xBar}` locally), `eventually_activeMinIdx_subset`, and automatic
   partition-constancy when `|P_{xBar}| = 1` (`isPartitionRegularPoint_of_card_eq_one`).
2. **Gerstewitz set infimum `ς(A)` and global convergence (Theorem 5.3,
   `Revision_Paper.tex:963-1056`)**: `setGerstewitzInf`, `LowerSetLe` monotonicity, telescopic
   descent `setGerstewitzInf_eval_step_le`, summability of `-β t_k Φ(x_k)`, `lim t_k Φ(x_k) = 0`,
   branch `(VOP)` stationarity under Definition 5.1 regularity
   (`exists_isStationaryVOP_of_regular_clusterPt`), and full `(SOP)` stationarity under
   partition-regularity (`isStationarySOP_of_partitionRegular_clusterPt`; see
   `Counterexamples.lean` for why `|P_x| = |P_{xBar}|` locally is sharp).
3. **Taylor and BFGS model approximation bounds (Lemmas 5.4–5.5,
`Revision_Paper.tex:1071-1122`)**: continuous bilinear lift
   `hessianCLM`, `taylor_fderiv_and_value_bounds`, and `bfgs_linear_and_quadratic_approx_bounds`.
4. **KKT dual weights and local Q-superlinear convergence (Theorem 5.6,
   `Revision_Paper.tex:1126-1213`)**: `exists_dualWeights_kkt_of_isMin`, unit step acceptance
   `t_k = 1` eventually under `β ∈ (0, 1/2)` and the Dennis–Moré condition, and Q-superlinear
   convergence `lim_{k → ∞} ‖x_{k+1} - xBar‖ / ‖x_k - xBar‖ = 0`
   (`eventually_unit_step_and_superlinear`).
-/

@[expose] public section

open Filter Topology Matrix
open scoped Pointwise NNReal BigOperators

namespace Papers.arxiv_2501_04711

private theorem tendsto_sum_finset {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Definition 5.1 & Lemma 5.2: Regular Points and Local Partition Stability -/

section RegularPoints

variable {n m p : ℕ}

/-- **Definition 5.1 (`\label{regular_def}`, `Revision_Paper.tex:947-953`)**:
`xBar` is a *regular point* of `F` if `Min(F(xBar), K) = WMin(F(xBar), K)` and the cardinality
function `w(x) = |Min(F(x), K)|` is constant in a neighborhood of `xBar`. -/
def IsRegularPoint (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (xBar : EuclidVec n) : Prop :=
  coneMinSet K (F.eval xBar) = coneWMinSet K (F.eval xBar) ∧
    ∀ᶠ x in 𝓝 xBar, minCard F K x = minCard F K xBar

/-- Strengthened partition-regularity condition adding local constancy of `|P_x|`, ensuring
`P_x = P_{xBar}` in a neighborhood of `xBar` (see Theorem 5.3b and `Counterexamples.lean`). -/
def IsPartitionRegularPoint (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (xBar : EuclidVec n) : Prop :=
  IsRegularPoint F K xBar ∧
    ∀ᶠ x in 𝓝 xBar, (partitionSet F K x).card = (partitionSet F K xBar).card

/-- Condition (i) of Definition 5.1 implies `I(x) ⊆ I(xBar)` in a neighborhood of `xBar`. -/
theorem eventually_activeMinIdx_subset [NeZero m] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) {xBar : EuclidVec n}
    (hmin_eq : coneMinSet K (F.eval xBar) = coneWMinSet K (F.eval xBar)) :
    ∀ᶠ x in 𝓝 xBar, activeMinIdx F K x ⊆ activeMinIdx F K xBar := by
  have hev_i : ∀ i : Fin p, i ∉ activeMinIdx F K xBar →
      ∀ᶠ x in 𝓝 xBar, i ∉ activeMinIdx F K x := by
    intro i hi
    rw [mem_activeMinIdx_iff, hmin_eq, mem_coneWMinSet_iff] at hi
    push Not at hi
    obtain ⟨_, ⟨j, rfl⟩, hint⟩ := hi ⟨i, rfl⟩
    have hopen : IsOpen ((fun x ↦ F.f i x - F.f j x) ⁻¹' interior (K : Set (EuclidVec m))) :=
      isOpen_interior.preimage ((F.continuous i).sub (F.continuous j))
    filter_upwards [hopen.mem_nhds hint] with x hx hmem_x
    rw [mem_activeMinIdx_iff] at hmem_x
    have hw := coneMinSet_subset_coneWMinSet hK (F.eval x) hmem_x
    exact (mem_coneWMinSet_iff.mp hw).2 (F.f j x) ⟨j, rfl⟩ hx
  have hall := Filter.eventually_all.mpr fun i ↦
    Filter.eventually_imp_distrib_left.mpr (hev_i i)
  filter_upwards [hall] with x hx i hi
  by_contra hnot
  exact hx i hnot hi

/-- **Lemma 5.2 (`\label{regular_lemma}`, `Revision_Paper.tex:955-957`)**:
If `xBar ∈ ℝ^n` is a regular point of `F`, then there exists a neighborhood `U` of `xBar` such
that for every `x ∈ U`, `w(x) = w(xBar)` and `P_x ⊆ P_{xBar}`. -/
theorem eventually_minCard_eq_and_partitionSet_subset {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {xBar : EuclidVec n} (hreg : IsRegularPoint F K xBar) :
    ∃ U ∈ 𝓝 xBar, ∀ x ∈ U,
      minCard F K x = minCard F K xBar ∧ partitionSet F K x ⊆ partitionSet F K xBar := by
  have hev : ∀ᶠ x in 𝓝 xBar,
      minCard F K x = minCard F K xBar ∧ partitionSet F K x ⊆ partitionSet F K xBar := by
    filter_upwards [hreg.2, eventually_exists_mem_partitionSet_subset hK xBar] with x hcard hcov
    refine ⟨hcard, fun a ha ↦ ?_⟩
    obtain ⟨aBar, haBar, hsub⟩ := hcov a ha
    obtain ⟨hpw_a, hlen_a, _, _⟩ := mem_partitionSet_iff.mp ha
    obtain ⟨hpw_bar, hlen_bar, _, _⟩ := mem_partitionSet_iff.mp haBar
    have hcard_eq : aBar.toFinset.card = a.toFinset.card := by
      rw [List.toFinset_card_of_nodup hpw_bar.nodup, List.toFinset_card_of_nodup hpw_a.nodup,
        hlen_bar, hlen_a, hcard]
    have hfin_eq : aBar.toFinset = a.toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have ha_eq : a = aBar :=
      eq_of_pairwise_lt_of_mem_iff hpw_a hpw_bar fun i ↦ by
        rw [← List.mem_toFinset, ← List.mem_toFinset, hfin_eq]
    rwa [ha_eq]
  exact ⟨_, hev, fun _ hx ↦ hx⟩

/-- Under `IsPartitionRegularPoint`, `P_x = P_{xBar}` holds in a neighborhood of `xBar`. -/
theorem eventually_partitionSet_eq_of_isPartitionRegularPoint {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {xBar : EuclidVec n} (hreg : IsPartitionRegularPoint F K xBar) :
    ∀ᶠ x in 𝓝 xBar, partitionSet F K x = partitionSet F K xBar := by
  obtain ⟨U, hU, hsub⟩ := eventually_minCard_eq_and_partitionSet_subset hK hreg.1
  filter_upwards [hU, hreg.2] with x hxU hcard
  exact Finset.eq_of_subset_of_card_le (hsub x hxU).2 hcard.ge

/-- Whenever `xBar` is a regular point with `|P_{xBar}| = 1` (e.g. singleton minimal fibers),
`IsPartitionRegularPoint F K xBar` holds automatically. -/
theorem isPartitionRegularPoint_of_card_eq_one {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {xBar : EuclidVec n} (hreg : IsRegularPoint F K xBar)
    (hcard1 : (partitionSet F K xBar).card = 1) :
    IsPartitionRegularPoint F K xBar := by
  obtain ⟨U, hU, hsub⟩ := eventually_minCard_eq_and_partitionSet_subset hK hreg
  refine ⟨hreg, ?_⟩
  filter_upwards [hU] with x hxU
  have hle : (partitionSet F K x).card ≤ 1 :=
    (Finset.card_le_card (hsub x hxU).2).trans_eq hcard1
  have hge : 1 ≤ (partitionSet F K x).card :=
    Finset.card_pos.mpr (partitionSet_nonempty F K x)
  omega

end RegularPoints

/-! ### Gerstewitz Set Infimum `ς(A)` and Theorem 5.3 (Global Convergence) -/

section GlobalConvergence

variable {n m p : ℕ}

/-- Set scalarizing functional `ς(A) = inf_{z ∈ A} G_e(z)` (`Revision_Paper.tex:970-972`). -/
noncomputable def setGerstewitzInf (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m)
    (A : Set (EuclidVec m)) : ℝ :=
  sInf (K.gerstewitz e '' A)

/-- Monotonicity of `ς` wrt `≼^l` on nonempty compact sets (`Revision_Paper.tex:973-976`). -/
theorem setGerstewitzInf_mono_of_lowerSetLe [NeZero m] {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {A B : Set (EuclidVec m)} (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hle : LowerSetLe K A B) :
    setGerstewitzInf K e A ≤ setGerstewitzInf K e B := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have himg_comp : IsCompact (K.gerstewitz e '' A) :=
    hA_comp.image (ProperCone.continuous_gerstewitz htop he)
  have hbddA : BddBelow (K.gerstewitz e '' A) := himg_comp.bddBelow
  refine le_csInf (hB_ne.image _) ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨a, ha, k, hk, rfl⟩ := hle hb
  have hmono : K.gerstewitz e a ≤ K.gerstewitz e (a + k) :=
    ProperCone.gerstewitz_mono htop he (by simpa [coneLe_iff] using hk)
  exact (csInf_le hbddA ⟨a, ha, rfl⟩).trans hmono

/-- Explicit formula `ς(F(x)) = min_{i ∈ [p]} G_e(f^i(x))`, showing continuity of `x ↦ ς(F(x))`. -/
theorem setGerstewitzInf_eval_eq_inf' [NeZero p] {F : FiniteSetObj n m p}
    (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m) (x : EuclidVec n) :
    setGerstewitzInf K e (F.eval x) =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ K.gerstewitz e (F.f i x)) := by
  have himg : K.gerstewitz e '' F.eval x =
      (fun i : Fin p ↦ K.gerstewitz e (F.f i x)) '' ↑(Finset.univ : Finset (Fin p)) := by
    ext t
    simp [FiniteSetObj.eval_def]
  rw [setGerstewitzInf, himg, ← Finset.inf'_eq_csInf_image]

theorem continuous_setGerstewitzInf_eval [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) :
    Continuous (fun x ↦ setGerstewitzInf K e (F.eval x)) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  simp_rw [setGerstewitzInf_eval_eq_inf']
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    (ProperCone.continuous_gerstewitz htop he).comp (F.continuous i)

/-- **Equation `(15)` (`\label{convergence_1}`, `Revision_Paper.tex:980-991`)**:
Single-step descent of `ς(F(x_k))`:
`ς(F(x_{k+1})) ≤ ς(F(x_k)) + β t_k Φ(x_k)`. -/
theorem setGerstewitzInf_eval_step_le [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (run : QuasiNewtonRun F K e β ν) (k : ℕ) :
    setGerstewitzInf K e (F.eval (run.x (k + 1))) ≤
      setGerstewitzInf K e (F.eval (run.x k)) +
        β * run.stepLength k * phiFunc F K e (run.B k) (run.x k) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have ht_pos : 0 < run.stepLength k := run.stepLength_pos hν k
  have hbt_nn : 0 ≤ β * run.stepLength k := mul_nonneg hβ.le ht_pos.le
  have harm : IsArmijoStep F K β (run.x k) (run.a k) (run.u k) (run.stepLength k) :=
    (run.isLeast_q k).1
  obtain ⟨_, _, _, hsurj⟩ := mem_partitionSet_iff.mp (run.a_mem k)
  -- `ς(F(x_k))` is attained at some `i_min ∈ run.a k`.
  obtain ⟨i_all, _, hinf_all⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin p ↦ K.gerstewitz e (F.f i (run.x k)))
  obtain ⟨r_min, hr_min, hdom_min⟩ :=
    exists_mem_coneMinSet_coneLe_of_isCompact hK (F.eval_isCompact (run.x k)) ⟨i_all, rfl⟩
  obtain ⟨i₀, hi₀_a, hfi₀⟩ := hsurj r_min hr_min
  have hi₀_val : K.gerstewitz e (F.f i₀ (run.x k)) ≤ setGerstewitzInf K e (F.eval (run.x k)) := by
    rw [setGerstewitzInf_eval_eq_inf', hinf_all, hfi₀]
    exact ProperCone.gerstewitz_mono htop he hdom_min
  have hstep_i₀ : setGerstewitzInf K e (F.eval (run.x (k + 1))) ≤
      K.gerstewitz e (F.f i₀ (run.x k + run.stepLength k • run.u k)) := by
    have hsucc : run.x (k + 1) = run.x k + run.stepLength k • run.u k := run.x_succ k
    rw [setGerstewitzInf_eval_eq_inf']
    simpa only [← hsucc] using
      Finset.inf'_le (fun i : Fin p ↦ K.gerstewitz e (F.f i (run.x (k + 1)))) (Finset.mem_univ i₀)
  have harm_i₀ : K.gerstewitz e (F.f i₀ (run.x k + run.stepLength k • run.u k)) ≤
      K.gerstewitz e
        (F.f i₀ (run.x k) +
          (β * run.stepLength k) • fderiv ℝ (F.f i₀) (run.x k) (run.u k)) :=
    ProperCone.gerstewitz_mono htop he (harm i₀ hi₀_a)
  obtain ⟨ρ₀, hρ₀, hcoerc₀⟩ := (run.posDef_B k i₀).2
  have hquad_cone : quadEval (run.B k i₀) (run.u k) ∈ K := by
    have h1 := hcoerc₀ (run.u k)
    have h2 : (ρ₀ * ‖run.u k‖ ^ 2) • e ∈ K :=
      K.smul_mem (interior_subset he) (by positivity)
    have hsum := K.add_mem h1 h2
    rwa [sub_add_cancel] at hsum
  have hadd_quad : K.gerstewitz e
      (F.f i₀ (run.x k) +
        (β * run.stepLength k) • fderiv ℝ (F.f i₀) (run.x k) (run.u k)) ≤
      K.gerstewitz e
        (F.f i₀ (run.x k) +
          (β * run.stepLength k) •
            (fderiv ℝ (F.f i₀) (run.x k) (run.u k) +
              (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k))) := by
    refine ProperCone.gerstewitz_mono htop he ?_
    have hnn : 0 ≤ (β * run.stepLength k) * 2⁻¹ := by positivity
    have hsm := K.smul_mem hquad_cone hnn
    rwa [show (F.f i₀ (run.x k) + (β * run.stepLength k) •
          (fderiv ℝ (F.f i₀) (run.x k) (run.u k) + (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k))) -
        (F.f i₀ (run.x k) + (β * run.stepLength k) • fderiv ℝ (F.f i₀) (run.x k) (run.u k)) =
        ((β * run.stepLength k) * 2⁻¹) • quadEval (run.B k i₀) (run.u k) by module]
  have hsubadd := ProperCone.gerstewitz_add_le htop he (F.f i₀ (run.x k))
    ((β * run.stepLength k) •
      (fderiv ℝ (F.f i₀) (run.x k) (run.u k) + (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)))
  rw [ProperCone.gerstewitz_smul_of_nonneg htop he hbt_nn] at hsubadd
  have hle_phi : K.gerstewitz e
      (fderiv ℝ (F.f i₀) (run.x k) (run.u k) + (2⁻¹ : ℝ) • quadEval (run.B k i₀) (run.u k)) ≤
      phiFunc F K e (run.B k) (run.x k) := by
    rw [← run.eq_phi k]
    exact le_xiFunc_of_mem hi₀_a (run.u k)
  have hmul_phi := mul_le_mul_of_nonneg_left hle_phi hbt_nn
  linarith [hstep_i₀, harm_i₀, hadd_quad, hsubadd, hi₀_val, hmul_phi]

/-- **Equations `(17)` & `(19)` (`\label{convergence_6}`,
`Revision_Paper.tex:1001-1020`)**:
If `xBar` is an accumulation point (`MapClusterPt xBar atTop run.x`) of an Algorithm 1 trajectory,
then `∑_{k=0}^∞ (-β t_k Φ(x_k))` is summable and `lim_{k → ∞} t_k Φ(x_k) = 0`. -/
theorem summable_and_tendsto_stepLength_mul_phiFunc_zero [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hacc : MapClusterPt xBar atTop run.x) :
    Summable (fun k ↦ -β * run.stepLength k * phiFunc F K e (run.B k) (run.x k)) ∧
      Tendsto (fun k ↦ run.stepLength k * phiFunc F K e (run.B k) (run.x k)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hacc.tendsto_subseq
  have hanti : Antitone (fun k ↦ setGerstewitzInf K e (F.eval (run.x k))) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hstep := setGerstewitzInf_eval_step_le hK he hβ hν run k
    have hphi_lt := run.phiFunc_lt_zero hK he k
    have ht_pos := run.stepLength_pos hν k
    nlinarith [mul_pos hβ ht_pos]
  -- Along `φ`, `ς(F(x_{φ r})) → ς(F(xBar))`, bounding `ς(F(x_k))` below by `ς(F(xBar)) - 1`.
  have hς_lim : Tendsto (fun r ↦ setGerstewitzInf K e (F.eval (run.x (φ r)))) atTop
      (𝓝 (setGerstewitzInf K e (F.eval xBar))) :=
    (continuous_setGerstewitzInf_eval hK he).continuousAt.tendsto.comp hφ_lim
  have hlower : ∀ k : ℕ, setGerstewitzInf K e (F.eval xBar) ≤
      setGerstewitzInf K e (F.eval (run.x k)) := by
    intro k
    by_contra! hlt
    have hev := hς_lim.eventually (lt_mem_nhds hlt)
    have hge_k : ∀ᶠ r in atTop, k ≤ φ r :=
      hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop k)
    obtain ⟨r, hr⟩ := (hev.and hge_k).exists
    exact (not_lt_of_ge (hanti hr.2)) hr.1
  let term : ℕ → ℝ := fun k ↦ -β * run.stepLength k * phiFunc F K e (run.B k) (run.x k)
  have hterm_nn : ∀ k, 0 ≤ term k := by
    intro k
    dsimp [term]
    have hphi_np := (run.phiFunc_lt_zero hK he k).le
    have ht_nn := (run.stepLength_pos hν k).le
    nlinarith [mul_nonneg hβ.le ht_nn]
  have hterm_le : ∀ k, term k ≤
      setGerstewitzInf K e (F.eval (run.x k)) -
        setGerstewitzInf K e (F.eval (run.x (k + 1))) := by
    intro k
    dsimp [term]
    linarith [setGerstewitzInf_eval_step_le hK he hβ hν run k]
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, term k ≤
      setGerstewitzInf K e (F.eval (run.x 0)) - setGerstewitzInf K e (F.eval xBar) := by
    intro N
    have htel : ∑ k ∈ Finset.range N,
        (setGerstewitzInf K e (F.eval (run.x k)) -
          setGerstewitzInf K e (F.eval (run.x (k + 1)))) =
        setGerstewitzInf K e (F.eval (run.x 0)) -
          setGerstewitzInf K e (F.eval (run.x N)) :=
      Finset.sum_range_sub' (fun k ↦ setGerstewitzInf K e (F.eval (run.x k))) N
    calc
      ∑ k ∈ Finset.range N, term k
        ≤ ∑ k ∈ Finset.range N,
            (setGerstewitzInf K e (F.eval (run.x k)) -
              setGerstewitzInf K e (F.eval (run.x (k + 1)))) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = setGerstewitzInf K e (F.eval (run.x 0)) -
            setGerstewitzInf K e (F.eval (run.x N)) := htel
      _ ≤ setGerstewitzInf K e (F.eval (run.x 0)) -
            setGerstewitzInf K e (F.eval xBar) := sub_le_sub_left (hlower N) _
  have hsummable : Summable term := summable_of_sum_range_le hterm_nn hsum_le
  refine ⟨hsummable, ?_⟩
  have ht0 := hsummable.tendsto_atTop_zero
  have hmul := ht0.const_mul (-β)⁻¹
  rw [mul_zero] at hmul
  refine hmul.congr fun k ↦ ?_
  dsimp [term]
  field_simp [hβ.ne']

/-- Core subsequential stationarity extraction shared by Theorems 5.3a and 5.3b. -/
private theorem subseq_limit_stationarity [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hacc : MapClusterPt xBar atTop run.x)
    (hreg : IsRegularPoint F K xBar)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hcoerc : ∀ k i u, ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval (run.B k i) u))
    (hB_bdd : ∀ k i l r c, |run.B k i l r c| ≤ M) :
    ∃ (ψ : ℕ → ℕ) (aBar : List (Fin p)) (uBar : EuclidVec n)
      (BBar : Fin p → HessianApprox n m),
      StrictMono ψ ∧
      aBar ∈ partitionSet F K xBar ∧
      (∀ k, run.a (ψ k) = aBar) ∧
      Tendsto (run.x ∘ ψ) atTop (𝓝 xBar) ∧
      Tendsto (run.u ∘ ψ) atTop (𝓝 uBar) ∧
      (∀ i l r c, Tendsto (fun k ↦ run.B (ψ k) i l r c) atTop (𝓝 (BBar i l r c))) ∧
      (∀ i, IsKPosDef K e (BBar i)) ∧
      0 ≤ xiFunc F K e BBar xBar aBar uBar ∧
      IsStationaryVOP F K aBar xBar := by
  classical
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  obtain ⟨φ₀, hφ₀_mono, hφ₀_x⟩ := hacc.tendsto_subseq
  -- Bound `run.u (φ₀ r)` along `φ₀`.
  have hu_bdd : ∃ R_u : ℝ, ∀ r : ℕ, ‖run.u (φ₀ r)‖ ≤ R_u := by
    have hC_i : ∀ i : Fin p, ∃ C_i : ℝ, 0 ≤ C_i ∧
        ∀ r, ‖fderiv ℝ (F.f i) (run.x (φ₀ r))‖ ≤ C_i := by
      intro i
      have ht : Tendsto (fun r ↦ ‖fderiv ℝ (F.f i) (run.x (φ₀ r))‖) atTop
          (𝓝 ‖fderiv ℝ (F.f i) xBar‖) :=
        (F.continuous_fderiv i).norm.continuousAt.tendsto.comp hφ₀_x
      obtain ⟨M_i, hM_i⟩ :=
        isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
      refine ⟨max 0 M_i, le_max_left _ _, fun r ↦ ?_⟩
      have h1 := hM_i _ ⟨r, rfl⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_right _ _)
    choose C_i hC_nn hC_le using hC_i
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_i
    refine ⟨2 * C * (L : ℝ) / ρ, fun r ↦ ?_⟩
    have hphi_lt : xiFunc F K e (run.B (φ₀ r)) (run.x (φ₀ r)) (run.a (φ₀ r))
        (run.u (φ₀ r)) < 0 := by
      rw [run.eq_phi (φ₀ r)]
      exact run.phiFunc_lt_zero hK he (φ₀ r)
    have ha_ne : run.a (φ₀ r) ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet (run.a_mem (φ₀ r))
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK (run.x (φ₀ r))).ne hlen
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil (run.a (φ₀ r)) ha_ne
    have hval_lt := (le_xiFunc_of_mem (B := run.B (φ₀ r)) (x := run.x (φ₀ r)) hi₀
      (run.u (φ₀ r))).trans_lt hphi_lt
    have hmono : K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r))) +
        ρ / 2 * ‖run.u (φ₀ r)‖ ^ 2 ≤
        K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r)) +
          (2⁻¹ : ℝ) • quadEval (run.B (φ₀ r) i₀) (run.u (φ₀ r))) := by
      rw [← ProperCone.gerstewitz_add_smul htop he]
      refine ProperCone.gerstewitz_mono htop he ?_
      have hc := K.smul_mem (hcoerc (φ₀ r) i₀ (run.u (φ₀ r))) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [show (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r)) +
          (2⁻¹ : ℝ) • quadEval (run.B (φ₀ r) i₀) (run.u (φ₀ r))) -
          (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r)) + (ρ / 2 * ‖run.u (φ₀ r)‖ ^ 2) • e) =
          (2⁻¹ : ℝ) • (quadEval (run.B (φ₀ r) i₀) (run.u (φ₀ r)) -
            (ρ * ‖run.u (φ₀ r)‖ ^ 2) • e) by module]
    have hd := hLip.dist_le_mul 0 (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r)))
    rw [ProperCone.gerstewitz_zero htop he, dist_zero_left, dist_zero_left,
      Real.norm_eq_abs] at hd
    have h1 : -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r))) ≤
        (L : ℝ) * ‖fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r))‖ := (neg_le_abs _).trans hd
    have h2 : ‖fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r))‖ ≤ C * ‖run.u (φ₀ r)‖ :=
      ((fderiv ℝ (F.f i₀) (run.x (φ₀ r))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          ((hC_le i₀ r).trans (Finset.le_sup' C_i (Finset.mem_univ i₀))) (norm_nonneg _))
    have hlip_b : -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r))) ≤
        (L : ℝ) * C * ‖run.u (φ₀ r)‖ := by
      calc
        -K.gerstewitz e (fderiv ℝ (F.f i₀) (run.x (φ₀ r)) (run.u (φ₀ r)))
          ≤ (L : ℝ) * (C * ‖run.u (φ₀ r)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
        _ = (L : ℝ) * C * ‖run.u (φ₀ r)‖ := by ring
    have hu_pos : 0 < ‖run.u (φ₀ r)‖ := norm_pos_iff.mpr (run.u_ne_zero (φ₀ r))
    rw [le_div_iff₀ hρ]
    nlinarith
  obtain ⟨R_u, hR_u⟩ := hu_bdd
  -- Extract convergent subsequence in compact `Icc 0 1 × closedBall 0 R_u × B_box`.
  let M' : ℝ := max 0 M
  let K_prod : Set (ℝ × EuclidVec n × (Fin p → Fin m → Fin n → Fin n → ℝ)) :=
    Set.Icc 0 1 ×ˢ (Metric.closedBall 0 (max 0 R_u) ×ˢ
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
        Set.Icc (-M') M')
  have hK_comp : IsCompact K_prod :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let seq1 : ℕ → ℝ × EuclidVec n × (Fin p → Fin m → Fin n → Fin n → ℝ) :=
    fun r ↦ (run.stepLength (φ₀ r), run.u (φ₀ r), fun i l r' c' ↦ run.B (φ₀ r) i l r' c')
  have hseq1_mem : ∀ r, seq1 r ∈ K_prod := by
    intro r
    refine ⟨⟨(run.stepLength_pos hν.1 _).le, run.stepLength_le_one hν.1.le hν.2.le _⟩,
      ?_, fun i _ l _ r' _ c' _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR_u r).trans (le_max_right 0 R_u)
    · have hb := abs_le.mp (hB_bdd (φ₀ r) i l r' c')
      exact ⟨(neg_le_neg (le_max_right 0 M)).trans hb.1, hb.2.trans (le_max_right 0 M)⟩
  obtain ⟨⟨tBar, uBar, BBarRaw⟩, hlim_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    hK_comp.tendsto_subseq hseq1_mem
  let BBar : Fin p → HessianApprox n m := BBarRaw
  let φ₂ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ₂_mono : StrictMono φ₂ := hφ₀_mono.comp hφ₁_mono
  have hφ₂_x : Tendsto (run.x ∘ φ₂) atTop (𝓝 xBar) := hφ₀_x.comp hφ₁_mono.tendsto_atTop
  -- By Lemma 5.2, for large `r`, `run.a (φ₂ r) ∈ partitionSet F K xBar` (finite!).
  obtain ⟨U_reg, hU_reg, hsub_reg⟩ := eventually_minCard_eq_and_partitionSet_subset hK hreg
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hφ₂_x.eventually hU_reg)
  have hpigeon : ∃ aBar ∈ partitionSet F K xBar, ∃ᶠ r in atTop, run.a (φ₂ r) = aBar := by
    by_contra! hfin_all
    have hall := (Finset.eventually_all _).mpr hfin_all
    obtain ⟨r, hr_ge, hr_ne⟩ :=
      ((Filter.eventually_ge_atTop R₀).and hall).exists
    have hmem_bar : run.a (φ₂ r) ∈ partitionSet F K xBar :=
      (hsub_reg _ (hR₀ r hr_ge)).2 (run.a_mem (φ₂ r))
    exact hr_ne (run.a (φ₂ r)) hmem_bar rfl
  obtain ⟨aBar, haBar, hfreq_a⟩ := hpigeon
  obtain ⟨φ₃, hφ₃_mono, hφ₃_a⟩ := Filter.extraction_of_frequently_atTop hfreq_a
  let ψ : ℕ → ℕ := φ₂ ∘ φ₃
  have hψ_mono : StrictMono ψ := hφ₂_mono.comp hφ₃_mono
  have hψ_x : Tendsto (run.x ∘ ψ) atTop (𝓝 xBar) := hφ₂_x.comp hφ₃_mono.tendsto_atTop
  have hψ_tup : Tendsto (seq1 ∘ (φ₁ ∘ φ₃)) atTop (𝓝 (tBar, uBar, BBar)) :=
    hφ₁_lim.comp hφ₃_mono.tendsto_atTop
  have hψ_t : Tendsto (fun k ↦ run.stepLength (ψ k)) atTop (𝓝 tBar) :=
    (continuous_fst.tendsto _).comp hψ_tup
  have hψ_u : Tendsto (run.u ∘ ψ) atTop (𝓝 uBar) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hψ_tup
  have hψ_B : ∀ i l r c, Tendsto (fun k ↦ run.B (ψ k) i l r c) atTop (𝓝 (BBar i l r c)) := by
    intro i l r c
    have hc_proj : Continuous (fun T : Fin p → Fin m → Fin n → Fin n → ℝ ↦ T i l r c) :=
      (continuous_apply c).comp ((continuous_apply r).comp
        ((continuous_apply l).comp (continuous_apply i)))
    exact (hc_proj.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hψ_tup
  -- Show `BBar i` is `K`-positive definite with modulus `ρ`.
  have hBBar_pd : ∀ i, IsKPosDef K e (BBar i) := by
    intro i
    refine ⟨fun l ↦ ?_, ρ, hρ, fun u ↦ ?_⟩
    · refine Matrix.IsSymm.ext fun r c ↦ ?_
      have h1 := hψ_B i l r c
      have h2 := hψ_B i l c r
      have heq_k : ∀ k, run.B (ψ k) i l c r = run.B (ψ k) i l r c :=
        fun k ↦ ((run.posDef_B (ψ k) i).1 l).apply r c
      exact tendsto_nhds_unique (h2.congr heq_k) h1
    · rw [coneLe_iff]
      have hq_lim : Tendsto (fun k ↦ quadEval (run.B (ψ k) i) u - (ρ * ‖u‖ ^ 2) • e) atTop
          (𝓝 (quadEval (BBar i) u - (ρ * ‖u‖ ^ 2) • e)) := by
        refine Tendsto.sub ?_ tendsto_const_nhds
        refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun l ↦ ?_)
        simp only [dotProduct, mulVec]
        refine tendsto_sum_finset _ fun r _ ↦ Tendsto.const_mul _ ?_
        exact tendsto_sum_finset _ fun c _ ↦ (hψ_B i l r c).mul_const _
      exact K.isClosed.mem_of_tendsto hq_lim
        (Filter.Eventually.of_forall fun k ↦ hcoerc (ψ k) i u)
  -- Helper: along `ψ`, `ξ_{x_{ψ k}}(a, u_seq k) → ξ_{xBar, BBar}(a, u_lim)`.
  have hxi_tendsto : ∀ (a : List (Fin p)) {u_seq : ℕ → EuclidVec n} {u_lim : EuclidVec n},
      Tendsto u_seq atTop (𝓝 u_lim) →
      Tendsto (fun k ↦ xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) a (u_seq k)) atTop
        (𝓝 (xiFunc F K e BBar xBar a u_lim)) := by
    intro a u_seq u_lim hu_lim
    by_cases ha : a = []
    · subst ha
      simp only [xiFunc_nil]
      exact tendsto_const_nhds
    · simp_rw [xiFunc_eq_sup' ha]
      -- Prove convergence via `Finset.sup'` continuity: each `i ∈ a.toFinset` converges.
      have h_each : ∀ i : Fin p, Tendsto
          (fun k ↦ K.gerstewitz e
            (fderiv ℝ (F.f i) (run.x (ψ k)) (u_seq k) +
              (2⁻¹ : ℝ) • quadEval (run.B (ψ k) i) (u_seq k)))
          atTop
          (𝓝 (K.gerstewitz e
            (fderiv ℝ (F.f i) xBar u_lim + (2⁻¹ : ℝ) • quadEval (BBar i) u_lim))) := by
        intro i
        refine (ProperCone.continuous_gerstewitz htop he).continuousAt.tendsto.comp ?_
        have hD : Tendsto (fun k ↦ fderiv ℝ (F.f i) (run.x (ψ k)) (u_seq k)) atTop
            (𝓝 (fderiv ℝ (F.f i) xBar u_lim)) := by
          have hf_lim : Tendsto (fun k ↦ fderiv ℝ (F.f i) (run.x (ψ k))) atTop
              (𝓝 (fderiv ℝ (F.f i) xBar)) :=
            (F.continuous_fderiv i).continuousAt.tendsto.comp hψ_x
          exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
            (hf_lim.prodMk_nhds hu_lim)
        have hQ : Tendsto (fun k ↦ quadEval (run.B (ψ k) i) (u_seq k)) atTop
            (𝓝 (quadEval (BBar i) u_lim)) := by
          refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
            (tendsto_pi_nhds.mpr fun l ↦ ?_)
          simp only [dotProduct, mulVec]
          have hu_coord : ∀ r : Fin n, Tendsto (fun k ↦ (u_seq k).ofLp r) atTop
              (𝓝 (u_lim.ofLp r)) := fun r ↦
            ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
              hu_lim
          refine tendsto_sum_finset _ fun r _ ↦ (hu_coord r).mul ?_
          exact tendsto_sum_finset _ fun c _ ↦ (hψ_B i l r c).mul (hu_coord c)
        exact hD.add (hQ.const_smul (2⁻¹ : ℝ))
      have hcont_sup : Continuous (fun v : Fin p → ℝ ↦
          a.toFinset.sup' (toFinset_nonempty_of_ne_nil ha) v) :=
        Continuous.finset_sup'_apply (toFinset_nonempty_of_ne_nil ha) fun i _ ↦ continuous_apply i
      simpa only [Function.comp_def] using
        hcont_sup.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h_each)
  -- `uBar` minimizes `ξ_{xBar, BBar}(aBar, ·)` on `ℝ^n`.
  have huBar_min : ∀ u : EuclidVec n,
      xiFunc F K e BBar xBar aBar uBar ≤ xiFunc F K e BBar xBar aBar u := by
    intro u
    have hle_k : ∀ k : ℕ,
        xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) aBar (run.u (ψ k)) ≤
          xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) aBar u := by
      intro k
      have hk_eq : run.a (ψ k) = aBar := hφ₃_a k
      rw [← hk_eq, run.eq_phi (ψ k)]
      exact phiFunc_le_xiFunc hK he (run.posDef_B (ψ k)) (run.a_mem (ψ k)) u
    exact le_of_tendsto_of_tendsto (hxi_tendsto aBar hψ_u) (hxi_tendsto aBar tendsto_const_nhds)
      (Filter.Eventually.of_forall hle_k)
  -- Prove `0 ≤ ξ_{xBar, BBar}(aBar, uBar)` by splitting on `0 < tBar` vs `tBar = 0`.
  have ht_nonneg : 0 ≤ tBar := hlim_mem.1.1
  have hprod_zero :=
    ((summable_and_tendsto_stepLength_mul_phiFunc_zero hK he hβ.1 hν.1 run hacc).2).comp
      hψ_mono.tendsto_atTop
  have hxi_nonneg : 0 ≤ xiFunc F K e BBar xBar aBar uBar := by
    rcases ht_nonneg.eq_or_lt with rfl | ht_pos
    · -- Case (ii): `tBar = 0` (`Revision_Paper.tex:1038-1054`).
      have haBar_ne : aBar ≠ [] := by
        intro hnil
        have hlen := length_of_mem_partitionSet haBar
        rw [hnil, List.length_nil] at hlen
        exact (minCard_pos hK xBar).ne hlen
      have hex_i_κ : ∀ κ : ℕ, ∃ i ∈ aBar,
          (ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
            β • fderiv ℝ (F.f i) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
        intro κ
        have hν_pos : 0 < ν ^ (κ + 1) := pow_pos hν.1 (κ + 1)
        have hev_lt : ∀ᶠ k in atTop, run.stepLength (ψ k) < ν ^ (κ + 1) :=
          hψ_t.eventually (gt_mem_nhds hν_pos)
        have hfail : ∀ᶠ k in atTop,
            ¬ IsArmijoStep F K β (run.x (ψ k)) aBar (run.u (ψ k)) (ν ^ (κ + 1)) := by
          filter_upwards [hev_lt] with k hlt harm_κ
          have hq_le : run.q (ψ k) ≤ κ + 1 := (run.isLeast_q (ψ k)).2 (hφ₃_a k ▸ harm_κ)
          have hpow_ge : ν ^ (κ + 1) ≤ run.stepLength (ψ k) :=
            pow_le_pow_of_le_one hν.1.le hν.2.le hq_le
          exact (not_lt_of_ge hpow_ge) hlt
        -- Since `aBar.toFinset` is finite, some `i ∈ aBar.toFinset` fails infinitely often.
        have hfreq_i : ∃ i ∈ aBar.toFinset, ∃ᶠ k in atTop,
            ¬ ConeLe K (F.f i (run.x (ψ k) + (ν ^ (κ + 1)) • run.u (ψ k)))
              (F.f i (run.x (ψ k)) +
                (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ k)) (run.u (ψ k))) := by
          by_contra! hall_ev
          have hev_all_ok := (Finset.eventually_all _).mpr hall_ev
          obtain ⟨k, hk_fail, hk_ok⟩ := (hfail.and hev_all_ok).exists
          exact hk_fail fun i hi ↦ hk_ok i (List.mem_toFinset.mpr hi)
        obtain ⟨i, hi_fin, hfreq⟩ := hfreq_i
        refine ⟨i, List.mem_toFinset.mp hi_fin, ?_⟩
        let diff_fn : ℕ → EuclidVec m := fun k ↦
          (ν ^ (κ + 1))⁻¹ • (F.f i (run.x (ψ k) + (ν ^ (κ + 1)) • run.u (ψ k)) -
            F.f i (run.x (ψ k))) - β • fderiv ℝ (F.f i) (run.x (ψ k)) (run.u (ψ k))
        have hdiff_lim : Tendsto diff_fn atTop
            (𝓝 ((ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
              β • fderiv ℝ (F.f i) xBar uBar)) := by
          have hf1 : Tendsto (fun k ↦ F.f i (run.x (ψ k) + (ν ^ (κ + 1)) • run.u (ψ k))) atTop
              (𝓝 (F.f i (xBar + (ν ^ (κ + 1)) • uBar))) :=
            (F.continuous i).continuousAt.tendsto.comp
              (hψ_x.add (hψ_u.const_smul (ν ^ (κ + 1))))
          have hf2 : Tendsto (fun k ↦ F.f i (run.x (ψ k))) atTop (𝓝 (F.f i xBar)) :=
            (F.continuous i).continuousAt.tendsto.comp hψ_x
          have hD : Tendsto (fun k ↦ fderiv ℝ (F.f i) (run.x (ψ k)) (run.u (ψ k))) atTop
              (𝓝 (fderiv ℝ (F.f i) xBar uBar)) :=
            (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
              (((F.continuous_fderiv i).continuousAt.tendsto.comp hψ_x).prodMk_nhds hψ_u)
          exact ((hf1.sub hf2).const_smul (ν ^ (κ + 1))⁻¹).sub (hD.const_smul β)
        have hclosed_compl : IsClosed ((-interior (K : Set (EuclidVec m)))ᶜ) :=
          isOpen_interior.neg.isClosed_compl
        obtain ⟨χ, hχ_mono, hχ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
        refine hclosed_compl.mem_of_tendsto (hdiff_lim.comp hχ_mono.tendsto_atTop)
          (Filter.Eventually.of_forall fun m_idx hm_int ↦ hχ_not m_idx ?_)
        rw [Set.mem_neg] at hm_int
        have hsm := K.smul_mem (interior_subset hm_int) hν_pos.le
        dsimp only [Function.comp_def, diff_fn] at hsm
        rw [coneLe_iff]
        rwa [neg_sub, smul_sub, smul_smul, mul_comm (ν ^ (κ + 1)) β,
          smul_inv_smul₀ hν_pos.ne',
          show (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ (χ m_idx))) (run.u (ψ (χ m_idx))) -
              (F.f i (run.x (ψ (χ m_idx)) + (ν ^ (κ + 1)) • run.u (ψ (χ m_idx))) -
                F.f i (run.x (ψ (χ m_idx)))) =
              (F.f i (run.x (ψ (χ m_idx))) +
                (β * ν ^ (κ + 1)) • fderiv ℝ (F.f i) (run.x (ψ (χ m_idx))) (run.u (ψ (χ m_idx)))) -
                F.f i (run.x (ψ (χ m_idx)) + (ν ^ (κ + 1)) • run.u (ψ (χ m_idx))) by
                  module] at hsm
      -- Pigeonhole again on `i ∈ aBar.toFinset` as `κ → ∞` (`ν^{κ+1} → 0^+`).
      have hfreq_κ : ∃ i ∈ aBar.toFinset, ∃ᶠ κ in atTop,
          (ν ^ (κ + 1))⁻¹ • (F.f i (xBar + (ν ^ (κ + 1)) • uBar) - F.f i xBar) -
            β • fderiv ℝ (F.f i) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
        by_contra! hall_ev_κ
        have hev_all := (Finset.eventually_all _).mpr hall_ev_κ
        obtain ⟨κ, hκ⟩ := hev_all.exists
        obtain ⟨i, hi, hnot⟩ := hex_i_κ κ
        exact hnot (hκ i (List.mem_toFinset.mpr hi))
      obtain ⟨iBar, hiBar_fin, hfreq_bar⟩ := hfreq_κ
      obtain ⟨ω, hω_mono, hω_not⟩ := Filter.extraction_of_frequently_atTop hfreq_bar
      have hν_tendsto : Tendsto (fun r ↦ ν ^ (ω r + 1)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hν.1.le hν.2).comp
          ((tendsto_add_atTop_nat 1).comp hω_mono.tendsto_atTop),
          Filter.Eventually.of_forall fun r ↦ pow_pos hν.1 _⟩
      have hslope_lim : Tendsto
          (fun r ↦ (ν ^ (ω r + 1))⁻¹ •
            (F.f iBar (xBar + (ν ^ (ω r + 1)) • uBar) - F.f iBar xBar) -
              β • fderiv ℝ (F.f iBar) xBar uBar)
          atTop (𝓝 ((1 - β) • fderiv ℝ (F.f iBar) xBar uBar)) := by
        have h0 : Tendsto
            (fun r ↦ (ν ^ (ω r + 1))⁻¹ •
              (F.f iBar (xBar + (ν ^ (ω r + 1)) • uBar) - F.f iBar xBar))
            atTop (𝓝 (fderiv ℝ (F.f iBar) xBar uBar)) :=
          (tendsto_pos_slope_fderiv (F.differentiable iBar xBar) uBar).comp hν_tendsto
        have h1 := h0.sub (tendsto_const_nhds (x := β • fderiv ℝ (F.f iBar) xBar uBar))
        rwa [show fderiv ℝ (F.f iBar) xBar uBar - β • fderiv ℝ (F.f iBar) xBar uBar =
          (1 - β) • fderiv ℝ (F.f iBar) xBar uBar by module] at h1
      have hnot_1mβ : (1 - β) • fderiv ℝ (F.f iBar) xBar uBar ∉
          -interior (K : Set (EuclidVec m)) :=
        isOpen_interior.neg.isClosed_compl.mem_of_tendsto hslope_lim
          (Filter.Eventually.of_forall hω_not)
      have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
      have hnot_D : fderiv ℝ (F.f iBar) xBar uBar ∉ -interior (K : Set (EuclidVec m)) := by
        intro hint
        rw [Set.mem_neg] at hint
        refine hnot_1mβ (Set.mem_neg.mpr ?_)
        rw [← smul_neg]
        have hsub : (1 - β) • (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
          rintro _ ⟨y, hy, rfl⟩
          exact K.smul_mem hy h1mβ.le
        exact interior_mono hsub
          (by rw [interior_smul₀ h1mβ.ne']; exact Set.smul_mem_smul_set hint)
      have hge0 : 0 ≤ K.gerstewitz e (fderiv ℝ (F.f iBar) xBar uBar) := by
        rw [Set.mem_neg, ← zero_sub, ← zero_smul ℝ e, ← ProperCone.gerstewitz_lt_iff htop he,
          not_lt] at hnot_D
        exact hnot_D
      have hiBar_mem : iBar ∈ aBar := List.mem_toFinset.mp hiBar_fin
      have hle_xi :=
        le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := BBar) (x := xBar) hiBar_mem uBar
      obtain ⟨ρ_i, hρ_i, hcoerc_i⟩ := (hBBar_pd iBar).2
      have hmono : K.gerstewitz e (fderiv ℝ (F.f iBar) xBar uBar) + ρ_i / 2 * ‖uBar‖ ^ 2 ≤
          K.gerstewitz e
            (fderiv ℝ (F.f iBar) xBar uBar + (2⁻¹ : ℝ) • quadEval (BBar iBar) uBar) := by
        rw [← ProperCone.gerstewitz_add_smul htop he]
        refine ProperCone.gerstewitz_mono htop he ?_
        have hc := K.smul_mem (hcoerc_i uBar) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        rwa [show (fderiv ℝ (F.f iBar) xBar uBar + (2⁻¹ : ℝ) • quadEval (BBar iBar) uBar) -
            (fderiv ℝ (F.f iBar) xBar uBar + (ρ_i / 2 * ‖uBar‖ ^ 2) • e) =
            (2⁻¹ : ℝ) • (quadEval (BBar iBar) uBar - (ρ_i * ‖uBar‖ ^ 2) • e) by module]
      nlinarith [sq_nonneg ‖uBar‖]
    · -- Case (i): `tBar > 0` (`Revision_Paper.tex:1032-1037`).
      have hphi_ψ : Tendsto (fun k ↦ phiFunc F K e (run.B (ψ k)) (run.x (ψ k))) atTop
          (𝓝 (xiFunc F K e BBar xBar aBar uBar)) := by
        refine (hxi_tendsto aBar hψ_u).congr fun k ↦ ?_
        have ha_eq : run.a (ψ k) = aBar := hφ₃_a k
        change xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) aBar (run.u (ψ k)) =
          phiFunc F K e (run.B (ψ k)) (run.x (ψ k))
        rw [← ha_eq, run.eq_phi (ψ k)]
      have hprod_lim := hψ_t.mul hphi_ψ
      have heq0 : tBar * xiFunc F K e BBar xBar aBar uBar = 0 :=
        tendsto_nhds_unique hprod_lim hprod_zero
      rcases mul_eq_zero.mp heq0 with ht0 | hxi0
      · linarith
      · exact hxi0.ge
  -- From `0 ≤ xiFunc ... uBar` and `uBar` minimizing `xiFunc ... aBar`, deduce `IsStationaryVOP`.
  have hvop_stat : IsStationaryVOP F K aBar xBar := by
    rw [isStationaryVOP_iff]
    intro u
    by_contra! hall_neg
    have haBar_ne : aBar ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet haBar
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK xBar).ne hlen
    have hlt_mem : ∀ i ∈ aBar, K.gerstewitz e (fderiv ℝ (F.f i) xBar u) < 0 := by
      intro i hi
      rw [List.mem_iff_get] at hi
      obtain ⟨j, rfl⟩ := hi
      have hj := hall_neg j
      rw [Set.mem_neg, ← zero_sub, ← zero_smul ℝ e, ← ProperCone.gerstewitz_lt_iff htop he] at hj
      exact hj
    let M₁ : ℝ := aBar.toFinset.sup' (toFinset_nonempty_of_ne_nil haBar_ne)
      (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) xBar u))
    have hM₁ : M₁ < 0 :=
      (Finset.sup'_lt_iff _).mpr fun i hi ↦ hlt_mem i (List.mem_toFinset.mp hi)
    let M₂ : ℝ := aBar.toFinset.sup' (toFinset_nonempty_of_ne_nil haBar_ne)
      (fun i ↦ K.gerstewitz e (quadEval (BBar i) u))
    let t : ℝ := -M₁ / (|M₂| + 1)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hM₁) (by positivity)
    have hxi_lt : xiFunc F K e BBar xBar aBar (t • u) < 0 := by
      rw [xiFunc_lt_iff haBar_ne]
      intro i hi
      have hsub : K.gerstewitz e
          (fderiv ℝ (F.f i) xBar (t • u) + (2⁻¹ : ℝ) • quadEval (BBar i) (t • u)) ≤
          t * M₁ + t ^ 2 / 2 * |M₂| := by
        rw [map_smul, quadEval_smul, smul_smul]
        have hadd := ProperCone.gerstewitz_add_le htop he
          (t • fderiv ℝ (F.f i) xBar u) ((2⁻¹ * t ^ 2) • quadEval (BBar i) u)
        have h2t_nn : 0 ≤ 2⁻¹ * t ^ 2 := by positivity
        rw [ProperCone.gerstewitz_smul_of_nonneg htop he ht_pos.le,
          ProperCone.gerstewitz_smul_of_nonneg htop he h2t_nn] at hadd
        have hi_fin : i ∈ aBar.toFinset := List.mem_toFinset.mpr hi
        have hle₁ : K.gerstewitz e (fderiv ℝ (F.f i) xBar u) ≤ M₁ :=
          Finset.le_sup' (fun j ↦ K.gerstewitz e (fderiv ℝ (F.f j) xBar u)) hi_fin
        have hle₂ : K.gerstewitz e (quadEval (BBar i) u) ≤ |M₂| :=
          (Finset.le_sup' (fun j ↦ K.gerstewitz e (quadEval (BBar j) u)) hi_fin).trans
            (le_abs_self M₂)
        nlinarith [sq_nonneg t]
      have ht_bound : t * |M₂| < -M₁ := by
        dsimp [t]
        have hden : 0 < |M₂| + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [abs_nonneg M₂]
      have hmul := mul_lt_mul_of_pos_left ht_bound ht_pos
      have hstrict : t * M₁ + t ^ 2 / 2 * |M₂| < 0 := by nlinarith [abs_nonneg M₂, sq_nonneg t]
      exact hsub.trans_lt hstrict
    linarith [huBar_min (t • u), hxi_nonneg]
  exact ⟨ψ, aBar, uBar, BBar, hψ_mono, haBar, hφ₃_a, hψ_x, hψ_u, hψ_B, hBBar_pd,
    hxi_nonneg, hvop_stat⟩

/-- **Repaired Theorem 5.3a (Branch `(VOP)` Global Convergence under Definition 5.1 Regularity,
`Revision_Paper.tex:963-1056`)**:
For any infinite Algorithm 1 trajectory `run` with uniformly `K`-coercive and bounded Hessian
approximations, if `xBar` is a regular accumulation point (`IsRegularPoint F K xBar`), then `xBar`
is a stationary point of `(VOP)` for at least one active partition branch `aBar ∈ P_{xBar}`. -/
theorem exists_isStationaryVOP_of_regular_clusterPt [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hacc : MapClusterPt xBar atTop run.x)
    (hreg : IsRegularPoint F K xBar)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hcoerc : ∀ k i u, ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval (run.B k i) u))
    (hB_bdd : ∀ k i l r c, |run.B k i l r c| ≤ M) :
    ∃ aBar ∈ partitionSet F K xBar, IsStationaryVOP F K aBar xBar := by
  obtain ⟨_, aBar, _, _, _, haBar, _, _, _, _, _, _, hvop⟩ :=
    subseq_limit_stationarity hK he hβ hν run hacc hreg hρ hcoerc hB_bdd
  exact ⟨aBar, haBar, hvop⟩

/-- **Repaired Theorem 5.3b (Full `(SOP)` Global Convergence under Partition-Regularity,
`Revision_Paper.tex:963-1056`)**:
If `xBar` is an accumulation point of `run` satisfying `IsPartitionRegularPoint F K xBar`
(in particular whenever `IsRegularPoint F K xBar` and `|P_{xBar}| = 1`), and `run.B` is uniformly
`K`-coercive and bounded, then `xBar` is a stationary point of `(SOP)`. -/
theorem isStationarySOP_of_partitionRegular_clusterPt [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {β ν : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (run : QuasiNewtonRun F K e β ν)
    {xBar : EuclidVec n} (hacc : MapClusterPt xBar atTop run.x)
    (hreg : IsPartitionRegularPoint F K xBar)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hcoerc : ∀ k i u, ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval (run.B k i) u))
    (hB_bdd : ∀ k i l r c, |run.B k i l r c| ≤ M) :
    IsStationarySOP F K xBar := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨ψ, aBar, uBar, BBar, _, haBar, hψ_a, hψ_x, hψ_u, hψ_B, hBBar_pd, hxi_nonneg, _⟩ :=
    subseq_limit_stationarity hK he hβ hν run hacc hreg.1 hρ hcoerc hB_bdd
  have hev_part : ∀ᶠ k in atTop, partitionSet F K (run.x (ψ k)) = partitionSet F K xBar :=
    hψ_x.eventually (eventually_partitionSet_eq_of_isPartitionRegularPoint hK hreg)
  -- For all `a ∈ P_{xBar}` and `u`, `0 ≤ ξ_{xBar, BBar}(aBar, uBar) ≤ ξ_{xBar, BBar}(a, u)`.
  have hle_all : ∀ a ∈ partitionSet F K xBar, ∀ u : EuclidVec n,
      0 ≤ xiFunc F K e BBar xBar a u := by
    intro a ha u
    have ha_ne : a ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet ha
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK xBar).ne hlen
    have haBar_ne : aBar ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet haBar
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK xBar).ne hlen
    have h_each : ∀ (a' : List (Fin p)), a' ≠ [] →
        ∀ {u_seq : ℕ → EuclidVec n} {u_lim : EuclidVec n},
        Tendsto u_seq atTop (𝓝 u_lim) →
        Tendsto (fun k ↦ xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) a' (u_seq k)) atTop
          (𝓝 (xiFunc F K e BBar xBar a' u_lim)) := by
      intro a' ha' u_seq u_lim hu_lim
      classical
      simp_rw [xiFunc_eq_sup' ha']
      have h_comp : ∀ i : Fin p, Tendsto
          (fun k ↦ K.gerstewitz e
            (fderiv ℝ (F.f i) (run.x (ψ k)) (u_seq k) +
              (2⁻¹ : ℝ) • quadEval (run.B (ψ k) i) (u_seq k)))
          atTop
          (𝓝 (K.gerstewitz e
            (fderiv ℝ (F.f i) xBar u_lim + (2⁻¹ : ℝ) • quadEval (BBar i) u_lim))) := by
        intro i
        refine (ProperCone.continuous_gerstewitz htop he).continuousAt.tendsto.comp ?_
        have hD : Tendsto (fun k ↦ fderiv ℝ (F.f i) (run.x (ψ k)) (u_seq k)) atTop
            (𝓝 (fderiv ℝ (F.f i) xBar u_lim)) :=
          (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
            (((F.continuous_fderiv i).continuousAt.tendsto.comp hψ_x).prodMk_nhds hu_lim)
        have hQ : Tendsto (fun k ↦ quadEval (run.B (ψ k) i) (u_seq k)) atTop
            (𝓝 (quadEval (BBar i) u_lim)) := by
          refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
            (tendsto_pi_nhds.mpr fun l ↦ ?_)
          simp only [dotProduct, mulVec]
          have hu_c : ∀ r : Fin n, Tendsto (fun k ↦ (u_seq k).ofLp r) atTop
              (𝓝 (u_lim.ofLp r)) := fun r ↦
            ((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).continuousAt.tendsto.comp
              hu_lim
          refine tendsto_sum_finset _ fun r _ ↦ (hu_c r).mul ?_
          exact tendsto_sum_finset _ fun c _ ↦ (hψ_B i l r c).mul (hu_c c)
        exact hD.add (hQ.const_smul (2⁻¹ : ℝ))
      have hcont_sup : Continuous (fun v : Fin p → ℝ ↦
          a'.toFinset.sup' (toFinset_nonempty_of_ne_nil ha') v) :=
        Continuous.finset_sup'_apply (toFinset_nonempty_of_ne_nil ha') fun i _ ↦ continuous_apply i
      simpa only [Function.comp_def] using
        hcont_sup.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h_comp)
    have hev_le : ∀ᶠ k in atTop,
        xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) aBar (run.u (ψ k)) ≤
          xiFunc F K e (run.B (ψ k)) (run.x (ψ k)) a u := by
      filter_upwards [hev_part] with k hpart_k
      have ha_k : a ∈ partitionSet F K (run.x (ψ k)) := hpart_k.symm ▸ ha
      rw [← hψ_a k, run.eq_phi (ψ k)]
      exact phiFunc_le_xiFunc hK he (run.posDef_B (ψ k)) ha_k u
    exact hxi_nonneg.trans
      (le_of_tendsto_of_tendsto (h_each aBar haBar_ne hψ_u)
        (h_each a ha_ne tendsto_const_nhds) hev_le)
  obtain ⟨a₀, ha₀, u₀, heq₀, _⟩ := exists_mem_partitionSet_eq_phiFunc hK he hBBar_pd xBar
  have hphi0 : phiFunc F K e BBar xBar = 0 :=
    le_antisymm (phiFunc_nonpos hK he hBBar_pd xBar) (heq₀ ▸ hle_all a₀ ha₀ u₀)
  exact (isStationarySOP_iff_phi_eq_zero_and_u_eq_zero hK he hBBar_pd ha₀ heq₀.symm).1.mpr hphi0

end GlobalConvergence

end Papers.arxiv_2501_04711
