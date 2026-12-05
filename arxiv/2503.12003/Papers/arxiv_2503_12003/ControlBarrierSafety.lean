module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.BarrierLemma
public import Papers.arxiv_2503_12003.Differentiability

/-!
# Section III-C (Part 2) & IV: End-to-End Theorem 3, Algorithm 1, and Unicycle Safety

This module completes Section III-C (`\label{sec:computing_safe_input}`, `root.tex:477-510`) and
formalizes Section IV (`\label{sec:simulations}`, `root.tex:512-562`) of James Usevitch and
Jackson Sahleen, *"Safety for Time-Varying Parameterized Sets Using Control Barrier Function
Methods"* (`arXiv:2503.12003v1`):

1. **End-to-End Theorem 3 (`root.tex:479-486`)**:
   - `forward_safety_of_controlAffine_ode`: directly from Assumptions 1, 2, 3, control-affine
     parameter ODE dynamics, `u t ∈ feasibleSafeControlSet` evaluated at the actual partial
     gradients `setCbfGradE` and `setCbfGradj`, and $h_j(t_0) \ge 0$, proves that $h_j(t)$ is
     continuous on $[t_0, t_1]$ and differentiable on $[t_0, t_1)$, that $h_j(t) \ge 0$ and
     $d_\epsilon^+(t) \ge R$ for all $t \in [t_0, t_1]$ and $j$, and that Problem 1
     (`SolvesSafetyProblem`) is solved.
   - `forward_safety_of_initial_disjoint_overapprox_controlAffine_ode`: end-to-end safety under
     initial overapproximation disjointness
     $(S_E)_\epsilon^+(\bm \lambda_E(t_0)) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j(t_0)) =
     \emptyset$ (even if $-R < h_j(t_0) < 0$).
   - `forward_safety_of_initial_disjoint_controlAffine_ode`: **literal Theorem 3** assuming only
     initial disjointness of the original sets $S_E(\bm \lambda_E(t_0)) \cap
     \overline{S}(\bm \lambda(t_0)) = \emptyset$ (deriving initial overapproximation disjointness
     for $t_0 < t_1$ from `setCbf_and_grads_of_not_disjoint` and feasibility at $t_0$).
2. **End-to-End Algorithm 1 (`\label{alg:compute}`, `root.tex:494-508`)**:
   - `solvesSafetyProblem_of_algorithm1_controlAffine_ode` (under $h_j(t_0) \ge 0$) and
     `solvesSafetyProblem_of_algorithm1_initial_disjoint_controlAffine_ode` (under literal initial
     disjointness $S_E(\bm \lambda_E(t_0)) \cap \overline{S}(\bm \lambda(t_0)) = \emptyset$).
3. **Section IV (`root.tex:512-562`): Unicycle Input-Output Linearization & Multi-Agent Safety**:
   - `unicycleTransformMatrix`, `det_unicycleTransformMatrix`, `unicycleTransform_mul_inv`,
     `unicycleTransformInv_mul`, `det_unicycleTransformInv`, `unicycleKinematicsMatrix`,
     `hasDerivAt_unicycleLinearizedOutput`, `controlAffineParamField_unicycleModified`, and
     `multiAgent_collision_avoidance_of_min_cbf_nonneg`.
4. **Joint Non-Vacuity Witness**:
   - `exists_nonvacuous_safety_trajectory`: exhibits a concrete moving-set control-affine system
     jointly inhabiting every hypothesis of `forward_safety_of_controlAffine_ode`.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ## 1. End-to-End Theorem 3 via Unconditional Corollary 1 and Lemma 8 -/

/-- Helper: if $g$ is continuous on $[a, b]$ with $g(a) \ge c$ and $g(b) < c$, there is a last
crossing time $\tau \in [a, b)$ with $g(\tau) = c$ and $g(s) \le c$ on $[\tau, b]$. -/
private theorem exists_last_ge_const {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : c ≤ g a) (hgb : g b < c) :
    ∃ τ ∈ Ico a b, g τ = c ∧ ∀ s ∈ Icc τ b, g s ≤ c := by
  let A : Set ℝ := {s ∈ Icc a b | c ≤ g s}
  have hA_closed : IsClosed A := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ := sSup A
  have hmem : τ ∈ A := hA_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : τ < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hle_after : ∀ s ∈ Ioc τ b, g s ≤ c := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hle_τ : g τ ≤ c := by
    have hcont : ContinuousWithinAt g (Ioc τ b) τ :=
      (hg τ hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc τ b] τ).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hle_after s hs)
  refine ⟨τ, ⟨hmem.1.1, hlt⟩, le_antisymm hle_τ hmem.2, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hle_τ) fun hgt ↦ hle_after s ⟨hgt, hs.2⟩

/-- Lower-level invariance for any threshold $c \le 0$: if $\alpha$ is extended class-$\mathcal{K}$,
$h(t_0) \ge c$, and $\dot{h}(s) \ge -\alpha(h(s))$ on $[t_0, t_1)$, then $h(t) \ge c$ on
$[t_0, t_1]$. -/
private theorem ge_const_of_hasDerivWithinAt_ge_neg_extendedClassK {α h h' : ℝ → ℝ}
    {t0 t1 c : ℝ} (hα : IsExtendedClassK α) (hc : c ≤ 0) (hh_cont : ContinuousOn h (Icc t0 t1))
    (hh0 : c ≤ h t0) (hh_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt h (h' t) (Ici t) t)
    (hh_ge : ∀ t ∈ Ico t0 t1, -α (h t) ≤ h' t) :
    ∀ t ∈ Icc t0 t1, c ≤ h t := by
  obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp hα
  intro t ht
  by_contra hlt; push Not at hlt
  obtain ⟨τ, hτ, hτ_eq, hle_c⟩ :=
    exists_last_ge_const ht.1 (hh_cont.mono (Icc_subset_Icc_right ht.2)) hh0 hlt
  have hsub : Icc τ t ⊆ Icc t0 t1 := fun s hs ↦ ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
  have hV_cont : ContinuousOn (fun s ↦ c - h s) (Icc τ t) :=
    continuousOn_const.sub (hh_cont.mono hsub)
  have hV_deriv : ∀ s ∈ Ico τ t, HasDerivWithinAt (fun u ↦ c - h u) (-h' s) (Ici s) s := by
    intro s hs
    have h1 := ((hh_deriv s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩).neg).const_add c
    have hfun : (fun x ↦ c + (-h) x) = fun u ↦ c - h u := by ext u; simp [sub_eq_add_neg]
    rwa [hfun] at h1
  have hV_le : ∀ s ∈ Ico τ t, -h' s ≤ -(0 : ℝ) * (c - h s) := by
    intro s hs
    have hα_nonpos : α (h s) ≤ 0 := by
      rw [← hα0]; exact hα_mono.monotone ((hle_c s (Ico_subset_Icc_self hs)).trans hc)
    linarith [hh_ge s ⟨hτ.1.trans hs.1, hs.2.trans_le ht.2⟩]
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hV_cont hV_deriv hV_le ⟨hτ.2.le, le_rfl⟩
  rw [hτ_eq, sub_self, zero_mul] at hbound; linarith

/-- Core invariance lemma for end-to-end Theorem 3: for any threshold $c \le 0$ with
$c \le h_j(t_0)$, unconditional Corollary 1 (`hasFDerivAt_setCbf_of_standardConditions`), the
chain rule, and Lemma 8 imply $c \le h_j(t)$ for all $t \in [t_0, t_1]$. -/
private theorem le_setCbf_of_controlAffine_ode {N ME PE Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {αj : ℝ → ℝ} {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lamj : ℝ → EuclideanSpace ℝ (Fin Mj)}
    {dlamj : ℝ → EuclideanSpace ℝ (Fin Mj)} {u : ℝ → EuclideanSpace ℝ (Fin PE)}
    {ε R t0 t1 c : ℝ}
    (hStdE : SatisfiesStandardConditions SE FE) (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ x lamj', HasFullColumnRank (spatialJacobianMatrix Fj x lamj'))
    (hε : 0 < ε) (hc_le : c ≤ 0) (hαj : IsExtendedClassK αj)
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1)) (hlamj_cont : ContinuousOn lamj (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1, HasDerivAt lamE (controlAffineParamField f g (lamE t) (u t)) t)
    (hlamj_ode : ∀ t ∈ Ico t0 t1, HasDerivAt lamj (dlamj t) t)
    (hFeas : ∀ t ∈ Ico t0 t1,
      -αj (setCbf FE Fj ε R (lamE t) (lamj t)) ≤
        cbfLieDerivLHS f g (setCbfGradE FE Fj ε R (lamE t) (lamj t))
          (setCbfGradj FE Fj ε R (lamE t) (lamj t)) (lamE t) (dlamj t) (u t))
    (hInit : c ≤ setCbf FE Fj ε R (lamE t0) (lamj t0)) :
    ∀ t ∈ Icc t0 t1, c ≤ setCbf FE Fj ε R (lamE t) (lamj t) := by
  let φ : ℝ → ℝ := fun t ↦ setCbf FE Fj ε R (lamE t) (lamj t)
  let ψ : ℝ → EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) := fun t ↦ (lamE t, lamj t)
  have hψ_cont : ContinuousOn ψ (Icc t0 t1) := hlamE_cont.prodMk hlamj_cont
  have hφ_cont : ContinuousOn φ (Icc t0 t1) := by
    intro s hs
    have hFDeriv_s := hasFDerivAt_setCbf_of_standardConditions R hε hStdE hStdj
      (fun x ↦ hRankE x (lamE s)) (fun x ↦ hRankj x (lamj s))
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) (f := ψ)
      hFDeriv_s.continuousAt (hψ_cont s hs)
  have hφ_deriv : ∀ s ∈ Ico t0 t1,
      HasDerivWithinAt φ
        (cbfLieDerivLHS f g (setCbfGradE FE Fj ε R (lamE s) (lamj s))
          (setCbfGradj FE Fj ε R (lamE s) (lamj s)) (lamE s) (dlamj s) (u s))
        (Ici s) s := by
    intro s hs
    have hFDeriv_s := hasFDerivAt_setCbf_of_standardConditions R hε hStdE hStdj
      (fun x ↦ hRankE x (lamE s)) (fun x ↦ hRankj x (lamj s))
    exact (hasDerivAt_setCbf_eq_cbfLieDerivLHS hFDeriv_s
      (hlamE_ode s hs) (hlamj_ode s hs)).hasDerivWithinAt
  exact ge_const_of_hasDerivWithinAt_ge_neg_extendedClassK hαj hc_le hφ_cont hInit hφ_deriv hFeas

/-- **End-to-End Theorem 3** (`root.tex:479-486`): under Assumptions 1 (`UnsafeUnionAssumption`),
2 (`ApplicableSetsAssumption`), and 3 (`HasFullColumnRank`), with $\epsilon > 0$, $R > 0$,
extended class-$\mathcal{K}$ functions $\alpha_j$, continuous parameter trajectories satisfying the
control-affine ODE $\dot{\bm \lambda}_E = \bm f(\bm \lambda_E) + \bm g(\bm \lambda_E)\bm u$ and
$\dot{\bm \lambda}_j$ on $[t_0, t_1)$, control inputs $\bm u(t) \in K(\bm \lambda_E(t),
\bm \lambda(t))$ evaluated at the actual partial gradients `setCbfGradE` and `setCbfGradj`, and
$h_j(\bm \lambda_E(t_0), \bm \lambda_j(t_0)) \ge 0$ for all $j = 1, \dots, J$:
1) $h_j(\bm \lambda_E(t), \bm \lambda_j(t))$ is continuous on $[t_0, t_1]$ and differentiable on
   $[t_0, t_1)$ with derivative `cbfLieDerivLHS`,
2) $h_j(\bm \lambda_E(t), \bm \lambda_j(t)) \ge 0$ for all $t \in [t_0, t_1]$ and $j$,
3) $d_\epsilon^+(\bm \lambda_E(t), \bm \lambda_j(t)) \ge R$ for all $t \in [t_0, t_1]$ and $j$,
4) $S_E(\bm \lambda_E(t)) \cap \overline{S}(\bm \lambda(t)) = \emptyset$ for all
   $t \in [t_0, t_1]$, and
5) Problem 1 (`SolvesSafetyProblem SE S lamE lam (Icc t0 t1)`) is solved. -/
theorem forward_safety_of_controlAffine_ode {N ME PE M J nFE : ℕ} {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {dlamj : ℝ → ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {u : ℝ → EuclideanSpace ℝ (Fin PE)} {ε R t0 t1 : ℝ}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar)
    (hApp : ApplicableSetsAssumption SE FE Sbar Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ (j : Fin J) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj'))
    (hε : 0 < ε) (hR : 0 < R) (hα : ∀ j : Fin J, IsExtendedClassK (α j))
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1))
    (hlamj_cont : ∀ j : Fin J, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1, HasDerivAt lamE (controlAffineParamField f g (lamE t) (u t)) t)
    (hlamj_ode : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t)
    (hFeas : ∀ t ∈ Ico t0 t1,
      u t ∈ feasibleSafeControlSet f g α
        (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (lamE t) (dlamj t))
    (hInit : ∀ j : Fin J, 0 ≤ setCbf FE (Fj j) ε R (lamE t0) (proj j (lam t0))) :
    (∀ j : Fin J,
      ContinuousOn (fun t ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t))) (Icc t0 t1)) ∧
    (∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ setCbf FE (Fj j) ε R (lamE s) (proj j (lam s)))
        (cbfLieDerivLHS f g (setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (lamE t) (dlamj t j) (u t)) t) ∧
    (∀ t ∈ Icc t0 t1, ∀ j : Fin J, 0 ≤ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t))) ∧
    (∀ t ∈ Icc t0 t1, ∀ j : Fin J, R ≤ lseMinSqDist FE (Fj j) ε (lamE t) (proj j (lam t))) ∧
    (∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t))) ∧
    SolvesSafetyProblem SE S lamE lam (Icc t0 t1) := by
  have hCbfNonneg :
      ∀ t ∈ Icc t0 t1, ∀ j : Fin J, 0 ≤ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)) := by
    intro t ht j
    exact le_setCbf_of_controlAffine_ode hApp.ego_standard (hApp.unsafe_standard j)
      hRankE (hRankj j) hε le_rfl (hα j)
      hlamE_cont (hlamj_cont j) hlamE_ode (fun s hs ↦ hlamj_ode j s hs)
      (fun s hs ↦ (mem_feasibleSafeControlSet_iff.mp (hFeas s hs)) j) (hInit j) t ht
  have hSE : ∀ t ∈ Icc t0 t1, SE (lamE t) ⊆ lseOverapproxSet FE ε (lamE t) := by
    intro t _
    rw [hApp.ego_standard.set_eq (lamE t)]
    exact paramSublevelSet_subset_lseOverapproxSet FE hε (lamE t)
  have hSbar : ∀ (j : Fin J) (t : ℝ), t ∈ Icc t0 t1 →
      closure (Sbar j (proj j (lam t))) ⊆ lseOverapproxSet (Fj j) ε (proj j (lam t)) := by
    intro j t _
    rw [(hApp.unsafe_standard j).set_eq (proj j (lam t))]
    exact closure_paramSublevelSet_subset_lseOverapproxSet (Fj j) hε (proj j (lam t)) fun k ↦
      (((hApp.unsafe_standard j).contDiff_fun k).comp
        (contDiff_id.prodMk contDiff_const)).continuous
  have hCont : ∀ j : Fin J,
      ContinuousOn (fun t ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t))) (Icc t0 t1) := by
    intro j t ht
    have hFDeriv := hasFDerivAt_setCbf_of_standardConditions R hε hApp.ego_standard
      (hApp.unsafe_standard j) (fun x ↦ hRankE x (lamE t))
      (fun x ↦ hRankj j x (proj j (lam t)))
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin (Mj j)) ↦
        setCbf FE (Fj j) ε R p.1 p.2)
      (f := fun s ↦ (lamE s, proj j (lam s)))
      hFDeriv.continuousAt ((hlamE_cont.prodMk (hlamj_cont j)) t ht)
  have hDeriv : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ setCbf FE (Fj j) ε R (lamE s) (proj j (lam s)))
        (cbfLieDerivLHS f g (setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (lamE t) (dlamj t j) (u t)) t := by
    intro j t ht
    have hFDeriv := hasFDerivAt_setCbf_of_standardConditions R hε hApp.ego_standard
      (hApp.unsafe_standard j) (fun x ↦ hRankE x (lamE t))
      (fun x ↦ hRankj j x (proj j (lam t)))
    exact hasDerivAt_setCbf_eq_cbfLieDerivLHS hFDeriv (hlamE_ode t ht) (hlamj_ode j t ht)
  have hDistGeR :
      ∀ t ∈ Icc t0 t1, ∀ j : Fin J, R ≤ lseMinSqDist FE (Fj j) ε (lamE t) (proj j (lam t)) :=
    fun t ht j ↦ setCbf_nonneg_iff.mp (hCbfNonneg t ht j)
  have hDisj : ∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t)) :=
    fun t ht ↦ (disjoint_unsafeSet_of_forall_setCbf_nonneg hUnsafe hR (hSE t ht)
      (fun j ↦ hSbar j t ht) (hCbfNonneg t ht)).1
  exact ⟨hCont, hDeriv, hCbfNonneg, hDistGeR, hDisj,
    solvesSafetyProblem_iff_disjoint_unsafeSet.mpr hDisj⟩

/-- **End-to-End Theorem 3 under Initial Overapproximation Disjointness** (`root.tex:479-486`):
even if $-R < h_j(t_0) < 0$, initial disjointness of the overapproximations
$(S_E)_\epsilon^+(\bm \lambda_E(t_0)) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j(t_0)) =
\emptyset$ for all $j = 1, \dots, J$ together with Assumptions 1–3, the control-affine ODE, and
$\bm u(t) \in K(\bm \lambda_E(t), \bm \lambda(t))$ ensures
$S_E(\bm \lambda_E(t)) \cap \overline{S}(\bm \lambda(t)) = \emptyset$ on $[t_0, t_1]$ and solves
Problem 1 (`SolvesSafetyProblem`). -/
theorem forward_safety_of_initial_disjoint_overapprox_controlAffine_ode {N ME PE M J nFE : ℕ}
    {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {dlamj : ℝ → ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {u : ℝ → EuclideanSpace ℝ (Fin PE)} {ε R t0 t1 : ℝ}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar)
    (hApp : ApplicableSetsAssumption SE FE Sbar Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ (j : Fin J) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj'))
    (hε : 0 < ε) (hR : 0 < R) (hα : ∀ j : Fin J, IsExtendedClassK (α j))
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1))
    (hlamj_cont : ∀ j : Fin J, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1, HasDerivAt lamE (controlAffineParamField f g (lamE t) (u t)) t)
    (hlamj_ode : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t)
    (hFeas : ∀ t ∈ Ico t0 t1,
      u t ∈ feasibleSafeControlSet f g α
        (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (lamE t) (dlamj t))
    (hInitDisj : ∀ j : Fin J,
      Disjoint (lseOverapproxSet FE ε (lamE t0))
        (lseOverapproxSet (Fj j) ε (proj j (lam t0)))) :
    (∀ t ∈ Icc t0 t1, ∀ j : Fin J,
      Disjoint (lseOverapproxSet FE ε (lamE t))
        (lseOverapproxSet (Fj j) ε (proj j (lam t)))) ∧
    (∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t))) ∧
    SolvesSafetyProblem SE S lamE lam (Icc t0 t1) := by
  have hDisjOver : ∀ t ∈ Icc t0 t1, ∀ j : Fin J,
      Disjoint (lseOverapproxSet FE ε (lamE t))
        (lseOverapproxSet (Fj j) ε (proj j (lam t))) := by
    intro t ht j
    obtain ⟨zE0, zj0, hOpt0⟩ := exists_isLseDistOptimalPair_of_standardConditions hε
      (lamE t0) (proj j (lam t0)) hApp.ego_standard (hApp.unsafe_standard j)
    have hne0 : zE0 ≠ zj0 := by
      rintro rfl
      rcases mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt0).1 with ⟨hE, hj⟩
      exact Set.disjoint_left.mp (hInitDisj j) hE hj
    have hDist0_pos : 0 < lseMinSqDist FE (Fj j) ε (lamE t0) (proj j (lam t0)) := by
      rw [hOpt0.lseMinSqDist_eq]
      exact lt_of_le_of_ne (halfNormSubSq_nonneg zE0 zj0)
        (Ne.symm (halfNormSubSq_eq_zero_iff.not.mpr hne0))
    have hφ0_gt : -R < setCbf FE (Fj j) ε R (lamE t0) (proj j (lam t0)) := by
      rw [setCbf_def]; linarith
    let c : ℝ := min (setCbf FE (Fj j) ε R (lamE t0) (proj j (lam t0))) 0
    have hc_gt : -R < c := lt_min hφ0_gt (neg_lt_zero.mpr hR)
    have hle_t : c ≤ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)) :=
      le_setCbf_of_controlAffine_ode hApp.ego_standard (hApp.unsafe_standard j)
        hRankE (hRankj j) hε (min_le_right _ _) (hα j)
        hlamE_cont (hlamj_cont j) hlamE_ode (fun s hs ↦ hlamj_ode j s hs)
        (fun s hs ↦ (mem_feasibleSafeControlSet_iff.mp (hFeas s hs)) j) (min_le_left _ _) t ht
    by_contra hNotDisj
    have hle0 := lseMinSqDist_nonpos_of_not_disjoint hNotDisj
    rw [setCbf_def] at hle_t
    linarith
  have hDisj : ∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t)) := by
    intro t ht
    have hSE : SE (lamE t) ⊆ lseOverapproxSet FE ε (lamE t) := by
      rw [hApp.ego_standard.set_eq (lamE t)]
      exact paramSublevelSet_subset_lseOverapproxSet FE hε (lamE t)
    have hDisjUnion :
        Disjoint (SE (lamE t)) (⋃ j : Fin J, closure (Sbar j (proj j (lam t)))) := by
      refine Set.disjoint_iUnion_right.mpr fun j ↦ ?_
      have hSbar : closure (Sbar j (proj j (lam t))) ⊆
          lseOverapproxSet (Fj j) ε (proj j (lam t)) := by
        rw [(hApp.unsafe_standard j).set_eq (proj j (lam t))]
        exact closure_paramSublevelSet_subset_lseOverapproxSet (Fj j) hε (proj j (lam t)) fun k ↦
          (((hApp.unsafe_standard j).contDiff_fun k).comp
            (contDiff_id.prodMk contDiff_const)).continuous
      exact (hDisjOver t ht j).mono hSE hSbar
    exact hDisjUnion.mono_right (unsafeUnionAssumption_iff.mp hUnsafe (lam t))
  exact ⟨hDisjOver, hDisj, solvesSafetyProblem_iff_disjoint_unsafeSet.mpr hDisj⟩

/-- **Literal End-to-End Theorem 3** (`root.tex:479-486`): under Assumptions 1–3, $\epsilon > 0$,
$R > 0$, extended class-$\mathcal{K}$ functions $\alpha_j$, control-affine parameter ODE dynamics,
$\bm u(t) \in K(\bm \lambda_E(t), \bm \lambda(t))$ on $[t_0, t_1)$, and **only** initial
disjointness of the unapproximated sets
$S_E(\bm \lambda_E(t_0)) \cap \overline{S}(\bm \lambda(t_0)) = \emptyset$ (requiring neither
$h_j(t_0) \ge 0$ nor initial overapproximation disjointness), the trajectory remains safe
$S_E(\bm \lambda_E(t)) \cap \overline{S}(\bm \lambda(t)) = \emptyset$ for all $t \in [t_0, t_1]$
and solves Problem 1 (`SolvesSafetyProblem`). Indeed, for $t_0 < t_1$, feasibility of $\bm u(t_0)
\in K(\bm \lambda_E(t_0), \bm \lambda(t_0))$ forces initial overapproximation disjointness because
overlapping overapproximations give $h_j = -R < 0$ and vanishing partial gradients
(`setCbf_and_grads_of_not_disjoint`), contradicting $0 \ge -\alpha_j(-R) > 0$. -/
theorem forward_safety_of_initial_disjoint_controlAffine_ode {N ME PE M J nFE : ℕ}
    {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {dlamj : ℝ → ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {u : ℝ → EuclideanSpace ℝ (Fin PE)} {ε R t0 t1 : ℝ}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar)
    (hApp : ApplicableSetsAssumption SE FE Sbar Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ (j : Fin J) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj'))
    (hε : 0 < ε) (hR : 0 < R) (hα : ∀ j : Fin J, IsExtendedClassK (α j))
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1))
    (hlamj_cont : ∀ j : Fin J, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1, HasDerivAt lamE (controlAffineParamField f g (lamE t) (u t)) t)
    (hlamj_ode : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t)
    (hFeas : ∀ t ∈ Ico t0 t1,
      u t ∈ feasibleSafeControlSet f g α
        (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
        (lamE t) (dlamj t))
    (hInitDisj : Disjoint (SE (lamE t0)) (unsafeSet S (lam t0))) :
    (∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t))) ∧
    SolvesSafetyProblem SE S lamE lam (Icc t0 t1) := by
  rcases le_or_gt t1 t0 with hle | hlt
  · have hDisj : ∀ t ∈ Icc t0 t1, Disjoint (SE (lamE t)) (unsafeSet S (lam t)) := by
      intro t ht
      have ht0 : t = t0 := le_antisymm (ht.2.trans hle) ht.1
      rwa [ht0]
    exact ⟨hDisj, solvesSafetyProblem_iff_disjoint_unsafeSet.mpr hDisj⟩
  · have hInitOver : ∀ j : Fin J,
        Disjoint (lseOverapproxSet FE ε (lamE t0))
          (lseOverapproxSet (Fj j) ε (proj j (lam t0))) := by
      intro j
      by_contra hNotDisj
      obtain ⟨hval, hgradE, hgradj⟩ := setCbf_and_grads_of_not_disjoint R hε hApp.ego_standard
        (hApp.unsafe_standard j) (fun x ↦ hRankE x (lamE t0))
        (fun x ↦ hRankj j x (proj j (lam t0))) hNotDisj
      have hfeas0 := (mem_feasibleSafeControlSet_iff.mp (hFeas t0 ⟨le_rfl, hlt⟩)) j
      rw [hval, hgradE, hgradj, cbfLieDerivLHS_def, inner_zero_left, inner_zero_left,
        add_zero] at hfeas0
      obtain ⟨_, hα0, hα_mono⟩ := isExtendedClassK_iff.mp (hα j)
      have hα_neg : α j (-R) < 0 := by
        rw [← hα0]; exact hα_mono (neg_lt_zero.mpr hR)
      linarith
    exact (forward_safety_of_initial_disjoint_overapprox_controlAffine_ode hUnsafe hApp hRankE
      hRankj hε hR hα hlamE_cont hlamj_cont hlamE_ode hlamj_ode hFeas hInitOver).2

/-! ## 2. End-to-End Algorithm 1 Correctness (`\label{alg:compute}`, `root.tex:494-508`) -/

/-- **End-to-End Algorithm 1 Correctness** (`\label{alg:compute}`, `root.tex:494-508`): under
Assumptions 1–3, if at each time $t \in [t_0, t_1)$ the control input $\bm u^*(t)$ solves the
multi-constraint CBF-QP (`IsSafeControlQPOptimal`) with the
actual partial gradients `setCbfGradE` and `setCbfGradj`, and $h_j(t_0) \ge 0$ for all $j$, then
the closed-loop trajectory solves Problem 1 (`SolvesSafetyProblem`). -/
theorem solvesSafetyProblem_of_algorithm1_controlAffine_ode {N ME PE M J nFE : ℕ}
    {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {dlamj : ℝ → ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {uNom uStar : ℝ → EuclideanSpace ℝ (Fin PE)} {ε R t0 t1 : ℝ}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar)
    (hApp : ApplicableSetsAssumption SE FE Sbar Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ (j : Fin J) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj'))
    (hε : 0 < ε) (hR : 0 < R) (hα : ∀ j : Fin J, IsExtendedClassK (α j))
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1))
    (hlamj_cont : ∀ j : Fin J, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1,
      HasDerivAt lamE (controlAffineParamField f g (lamE t) (uStar t)) t)
    (hlamj_ode : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t)
    (hQP : ∀ t ∈ Ico t0 t1,
      IsSafeControlQPOptimal
        (feasibleSafeControlSet f g α
          (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (lamE t) (dlamj t)) (uNom t) (uStar t))
    (hInit : ∀ j : Fin J, 0 ≤ setCbf FE (Fj j) ε R (lamE t0) (proj j (lam t0))) :
    SolvesSafetyProblem SE S lamE lam (Icc t0 t1) :=
  (forward_safety_of_controlAffine_ode hUnsafe hApp hRankE hRankj hε hR hα
    hlamE_cont hlamj_cont hlamE_ode hlamj_ode
    (fun t ht ↦ (isSafeControlQPOptimal_iff.mp (hQP t ht)).1) hInit).2.2.2.2.2

/-- **Literal End-to-End Algorithm 1 Correctness** (`\label{alg:compute}`, `root.tex:494-508`):
under Assumptions 1–3, if $\bm u^*(t)$ solves the multi-constraint CBF-QP on $[t_0, t_1)$ and
only $S_E(\bm \lambda_E(t_0)) \cap \overline{S}(\bm \lambda(t_0)) = \emptyset$ holds initially,
then the closed-loop trajectory solves Problem 1 (`SolvesSafetyProblem`). -/
theorem solvesSafetyProblem_of_algorithm1_initial_disjoint_controlAffine_ode {N ME PE M J nFE : ℕ}
    {Mj nFj : Fin J → ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {S : EuclideanSpace ℝ (Fin M) → Set (EuclideanSpace ℝ (Fin N))}
    {proj : ∀ j : Fin J, EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (Mj j))}
    {Sbar : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {f : EuclideanSpace ℝ (Fin ME) → EuclideanSpace ℝ (Fin ME)}
    {g : EuclideanSpace ℝ (Fin ME) → Matrix (Fin ME) (Fin PE) ℝ}
    {α : Fin J → ℝ → ℝ}
    {lamE : ℝ → EuclideanSpace ℝ (Fin ME)} {lam : ℝ → EuclideanSpace ℝ (Fin M)}
    {dlamj : ℝ → ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j))}
    {uNom uStar : ℝ → EuclideanSpace ℝ (Fin PE)} {ε R t0 t1 : ℝ}
    (hUnsafe : UnsafeUnionAssumption S proj Sbar)
    (hApp : ApplicableSetsAssumption SE FE Sbar Fj)
    (hRankE : ∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE'))
    (hRankj : ∀ (j : Fin J) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj'))
    (hε : 0 < ε) (hR : 0 < R) (hα : ∀ j : Fin J, IsExtendedClassK (α j))
    (hlamE_cont : ContinuousOn lamE (Icc t0 t1))
    (hlamj_cont : ∀ j : Fin J, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1))
    (hlamE_ode : ∀ t ∈ Ico t0 t1,
      HasDerivAt lamE (controlAffineParamField f g (lamE t) (uStar t)) t)
    (hlamj_ode : ∀ (j : Fin J) (t : ℝ), t ∈ Ico t0 t1 →
      HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t)
    (hQP : ∀ t ∈ Ico t0 t1,
      IsSafeControlQPOptimal
        (feasibleSafeControlSet f g α
          (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (lamE t) (dlamj t)) (uNom t) (uStar t))
    (hInitDisj : Disjoint (SE (lamE t0)) (unsafeSet S (lam t0))) :
    SolvesSafetyProblem SE S lamE lam (Icc t0 t1) :=
  (forward_safety_of_initial_disjoint_controlAffine_ode hUnsafe hApp hRankE hRankj hε hR hα
    hlamE_cont hlamj_cont hlamE_ode hlamj_ode
    (fun t ht ↦ (isSafeControlQPOptimal_iff.mp (hQP t ht)).1) hInitDisj).2

/-! ## 3. Section IV: Unicycle Input-Output Linearization & Multi-Agent Safety -/

/-- Forward unicycle output Jacobian matrix
$T(\theta) = \begin{bmatrix} \cos \theta & -b \sin \theta \\ \sin \theta & b \cos \theta
\end{bmatrix}$ (`root.tex:524-530`). -/
noncomputable def unicycleTransformMatrix (b θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -b * Real.sin θ; Real.sin θ, b * Real.cos θ]

theorem unicycleTransformMatrix_def (b θ : ℝ) :
    unicycleTransformMatrix b θ =
      !![Real.cos θ, -b * Real.sin θ; Real.sin θ, b * Real.cos θ] := by rfl

/-- Standard unicycle kinematics control matrix
$\bm g(\theta) = \begin{bmatrix} \cos \theta & 0 \\ \sin \theta & 0 \\ 0 & 1 \end{bmatrix}$
mapping $(v, \omega)^\intercal$ to $(\dot{x}_{c1}, \dot{x}_{c2}, \dot{\theta})^\intercal$
(`root.tex:523-530`). -/
noncomputable def unicycleKinematicsMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.cos θ, 0; Real.sin θ, 0; 0, 1]

theorem unicycleKinematicsMatrix_def (θ : ℝ) :
    unicycleKinematicsMatrix θ = !![Real.cos θ, 0; Real.sin θ, 0; 0, 1] := by rfl

/-- The determinant of $T(\theta)$ is $b$ (`root.tex:524-530`). -/
theorem det_unicycleTransformMatrix (b θ : ℝ) :
    (unicycleTransformMatrix b θ).det = b := by
  rw [unicycleTransformMatrix_def, Matrix.det_fin_two_of]
  calc
    Real.cos θ * (b * Real.cos θ) - (-b * Real.sin θ) * Real.sin θ
      = b * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = b := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Verification of the unicycle input-output linearization right-inverse identity
$T(\theta) T^{-1}(\theta) = I$ for $b \neq 0$ (`root.tex:525-530`). -/
theorem unicycleTransform_mul_inv {b θ : ℝ} (hb : b ≠ 0) :
    unicycleTransformMatrix b θ * unicycleTransformInv b θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [unicycleTransformMatrix_def, unicycleTransformInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, not_false_eq_true]
  · calc
      Real.cos θ * Real.cos θ + -b * Real.sin θ * (-Real.sin θ / b)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hb]
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · field_simp [hb]; ring
  · field_simp [hb]; ring
  · calc
      Real.sin θ * Real.sin θ + b * Real.cos θ * (Real.cos θ / b)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hb]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ

/-- Verification of the left-inverse identity $T^{-1}(\theta) T(\theta) = I$ for $b \neq 0$
(`root.tex:525-530`). -/
theorem unicycleTransformInv_mul {b θ : ℝ} (hb : b ≠ 0) :
    unicycleTransformInv b θ * unicycleTransformMatrix b θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [unicycleTransformMatrix_def, unicycleTransformInv_def, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, not_false_eq_true]
  · calc
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · ring
  · field_simp [hb]; ring
  · calc
      -Real.sin θ / b * (-b * Real.sin θ) + Real.cos θ / b * (b * Real.cos θ)
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by field_simp [hb]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ

/-- For $b \neq 0$, $\det(T^{-1}(\theta)) = b^{-1}$ (`root.tex:526-530`). -/
theorem det_unicycleTransformInv {b θ : ℝ} (hb : b ≠ 0) :
    (unicycleTransformInv b θ).det = b⁻¹ := by
  have hdet : (unicycleTransformMatrix b θ).det * (unicycleTransformInv b θ).det = 1 := by
    rw [← Matrix.det_mul, unicycleTransform_mul_inv hb, Matrix.det_one]
  rw [det_unicycleTransformMatrix] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

/-- Equation (`root.tex:537`): for the modified control matrix
$\tilde{\bm g}(\bm \lambda_E) = \bm g(\bm \lambda_E) T^{-1}(\theta)$
(`unicycleModifiedControlMatrix`), the control-affine parameter vector field
$\bm f(\bm \lambda_E) + \tilde{\bm g}(\bm \lambda_E) \bm u$ coincides with
$\bm f(\bm \lambda_E) + \bm g(\bm \lambda_E) (T^{-1}(\theta) \bm u)$. -/
theorem controlAffineParamField_unicycleModified (b : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 2) ℝ)
    (lamE : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    controlAffineParamField f (unicycleModifiedControlMatrix b g) lamE u =
      controlAffineParamField f g lamE
        (WithLp.toLp 2 (unicycleTransformInv b (lamE.ofLp 2) *ᵥ u.ofLp)) := by
  ext i
  simp [controlAffineParamField_apply, unicycleModifiedControlMatrix_def, Matrix.mulVec_mulVec]

/-- Input-output linearization ODE verification (`root.tex:524-530`, `537`): if $b \neq 0$ and the
unicycle state $\bm \lambda_E = [x_{c1}, x_{c2}, \theta]^\intercal$ evolves under the modified
control-affine unicycle dynamics $\dot{\bm \lambda}_E = \bm g(\theta) T^{-1}(\theta) \bm u$, then
the linearized output $\bm y = [x_{c1} + b\cos\theta, x_{c2} + b\sin\theta]^\intercal$ satisfies
single-integrator dynamics $\dot{\bm y}(t) = \bm u(t)$. -/
theorem hasDerivAt_unicycleLinearizedOutput {b t : ℝ} (hb : b ≠ 0)
    {lamE : ℝ → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 2)}
    (hODE : HasDerivAt lamE
      (controlAffineParamField (fun _ ↦ 0)
        (unicycleModifiedControlMatrix b (fun x ↦ unicycleKinematicsMatrix (x.ofLp 2)))
        (lamE t) u) t) :
    HasDerivAt (fun s ↦ unicycleLinearizedOutput b (lamE s)) u t := by
  set v := controlAffineParamField (fun _ ↦ 0)
    (unicycleModifiedControlMatrix b (fun x ↦ unicycleKinematicsMatrix (x.ofLp 2))) (lamE t) u
  have hcomp : ∀ k : Fin 3, HasDerivAt (fun s ↦ (lamE s).ofLp k) (v.ofLp k) t := fun k ↦ by
    have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      t hODE.hasFDerivAt).hasDerivAt
    have hproj : ∀ x : EuclideanSpace ℝ (Fin 3),
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x = x.ofLp k := fun _ ↦ rfl
    simpa only [Function.comp_def, hproj, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
  set θ := (lamE t).ofLp 2
  have hv0 : v.ofLp 0 =
      Real.cos θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) := by
    simp [v, controlAffineParamField_apply, unicycleModifiedControlMatrix_def,
      unicycleKinematicsMatrix_def, unicycleTransformInv_def, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, θ]
    ring
  have hv1 : v.ofLp 1 =
      Real.sin θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) := by
    simp [v, controlAffineParamField_apply, unicycleModifiedControlMatrix_def,
      unicycleKinematicsMatrix_def, unicycleTransformInv_def, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, θ]
    ring
  have hv2 : v.ofLp 2 = (-Real.sin θ / b) * u.ofLp 0 + (Real.cos θ / b) * u.ofLp 1 := by
    simp [v, controlAffineParamField_apply, unicycleModifiedControlMatrix_def,
      unicycleKinematicsMatrix_def, unicycleTransformInv_def, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, θ]
  have hy_fderiv : HasFDerivAt (fun s : ℝ ↦
      (![((lamE s).ofLp 0 + b * Real.cos ((lamE s).ofLp 2)),
        ((lamE s).ofLp 1 + b * Real.sin ((lamE s).ofLp 2))] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u.ofLp i)) t := by
    rw [hasFDerivAt_pi]
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hd := (hcomp 0).add ((hcomp 2).cos.const_mul b)
      have hval : v.ofLp 0 + b * (-Real.sin θ * v.ofLp 2) = u.ofLp 0 := by
        rw [hv0, hv2]
        calc
          Real.cos θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) +
              b * (-Real.sin θ * (-Real.sin θ / b * u.ofLp 0 + Real.cos θ / b * u.ofLp 1))
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 0 := by field_simp [hb]; ring
          _ = u.ofLp 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      have hd' : HasDerivAt (fun s ↦ (lamE s).ofLp 0 + b * Real.cos ((lamE s).ofLp 2))
          (u.ofLp 0) t := by rwa [hval] at hd
      exact hd'.hasFDerivAt
    · have hd := (hcomp 1).add ((hcomp 2).sin.const_mul b)
      have hval : v.ofLp 1 + b * (Real.cos θ * v.ofLp 2) = u.ofLp 1 := by
        rw [hv1, hv2]
        calc
          Real.sin θ * (Real.cos θ * u.ofLp 0 + Real.sin θ * u.ofLp 1) +
              b * (Real.cos θ * (-Real.sin θ / b * u.ofLp 0 + Real.cos θ / b * u.ofLp 1))
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * u.ofLp 1 := by field_simp [hb]; ring
          _ = u.ofLp 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      have hd' : HasDerivAt (fun s ↦ (lamE s).ofLp 1 + b * Real.sin ((lamE s).ofLp 2))
          (u.ofLp 1) t := by rwa [hval] at hd
      exact hd'.hasFDerivAt
  have hcomp_eq := (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp
    t hy_fderiv).hasDerivAt
  have hfun_eq : (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![(lamE s).ofLp 0 + b * Real.cos ((lamE s).ofLp 2),
        (lamE s).ofLp 1 + b * Real.sin ((lamE s).ofLp 2)]) =
      fun s ↦ unicycleLinearizedOutput b (lamE s) := by
    funext s; rw [unicycleLinearizedOutput_def]; ext i; rfl
  have hval_u : ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u.ofLp i))) 1) = u := by
    ext i; simp
  rw [← hfun_eq, ← hval_u]
  exact hcomp_eq

/-- Section IV Multi-Agent Collision Avoidance (`root.tex:535`, `550-561`): for $M_{\mathrm{ag}}$
agents with ego sets $S_E^i(\bm \lambda_E^i(t)) \subseteq (S_E^i)_\epsilon^+(\bm \lambda_E^i(t))$,
if at time $t$ agent $i$'s pairwise CBF values satisfy $h_j^i(\bm \lambda_E^i(t),
\bm \lambda_E^j(t)) \ge 0$ for all $j \neq i$ with safety distance $R > 0$, then agent $i$'s body
$S_E^i(\bm \lambda_E^i(t))$ is disjoint from the multi-agent unsafe union
$\overline{S}^i(\bm \lambda(t)) = \bigcup_{j \neq i} S_E^j(\bm \lambda_E^j(t))$. -/
theorem multiAgent_collision_avoidance_of_min_cbf_nonneg {N M_ag : ℕ}
    {ME nFE : Fin M_ag → ℕ}
    {SE : ∀ i : Fin M_ag, EuclideanSpace ℝ (Fin (ME i)) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : ∀ i : Fin M_ag, Fin (nFE i) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (ME i)) → ℝ}
    {ε R : ℝ} {lamE : ∀ i : Fin M_ag, EuclideanSpace ℝ (Fin (ME i))} {i : Fin M_ag}
    (hR : 0 < R) (hOver : ∀ k : Fin M_ag, SE k (lamE k) ⊆ lseOverapproxSet (FE k) ε (lamE k))
    (hMinCbf : ∀ j : Fin M_ag, j ≠ i → 0 ≤ setCbf (FE i) (FE j) ε R (lamE i) (lamE j)) :
    Disjoint (SE i (lamE i)) (⋃ (j : Fin M_ag) (_ : j ≠ i), SE j (lamE j)) := by
  rw [Set.disjoint_iUnion_right]; intro j; rw [Set.disjoint_iUnion_right]; intro hji
  have hDisjOver :
      Disjoint (lseOverapproxSet (FE i) ε (lamE i)) (lseOverapproxSet (FE j) ε (lamE j)) := by
    by_contra hNotDisj
    linarith [lseMinSqDist_nonpos_of_not_disjoint hNotDisj,
      setCbf_nonneg_iff.mp (hMinCbf j hji)]
  exact hDisjOver.mono (hOver i) (hOver j)

/-! ## 4. Joint Non-Vacuity Witness for End-to-End Theorem 3 -/

/-- Translating unit-radius interval constraint in $\mathbb{R}^1$:
$F^0(x, \lambda) = x - \lambda - 1 \le 0$, $F^1(x, \lambda) = -x + \lambda - 1 \le 0$,
defining $S(\lambda) = [\lambda - 1, \lambda + 1]$. -/
private def movingUnitInterval1D :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i x lam ↦
    if i = 0 then x.ofLp 0 - lam.ofLp 0 - 1 else -x.ofLp 0 + lam.ofLp 0 - 1

private lemma mem_movingUnitInterval1D_iff (x lam : EuclideanSpace ℝ (Fin 1)) :
    x ∈ paramSublevelSet movingUnitInterval1D lam ↔
      lam.ofLp 0 - 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ lam.ofLp 0 + 1 := by
  rw [mem_paramSublevelSet_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [movingUnitInterval1D, ↓reduceIte, one_ne_zero] at h0 h1
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;>
      simp only [movingUnitInterval1D, ↓reduceIte, one_ne_zero] <;> linarith

private lemma satisfiesStandardConditions_movingUnitInterval1D :
    SatisfiesStandardConditions (paramSublevelSet movingUnitInterval1D) movingUnitInterval1D := by
  refine
    { nF_pos := by norm_num
      set_eq := fun _ ↦ rfl
      convex_set := fun lam ↦ ?_
      compact_set := fun lam ↦ ?_
      interior_nonempty := fun lam ↦ ?_
      convex_fun := fun i lam ↦ ?_
      contDiff_fun := fun i ↦ ?_
      contDiff_fderiv_x := fun i ↦ ?_ }
  · intro x hx y hy a b ha hb hab
    rw [mem_movingUnitInterval1D_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlo : a * (lam.ofLp 0 - 1) + b * (lam.ofLp 0 - 1) = lam.ofLp 0 - 1 := by
      rw [← add_mul, hab, one_mul]
    have hhi : a * (lam.ofLp 0 + 1) + b * (lam.ofLp 0 + 1) = lam.ofLp 0 + 1 := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  · have hsub : paramSublevelSet movingUnitInterval1D lam ⊆ Metric.closedBall lam 1 := by
      intro x hx
      rw [mem_movingUnitInterval1D_iff] at hx
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hclosed : IsClosed (paramSublevelSet movingUnitInterval1D lam) := by
      have hEq : paramSublevelSet movingUnitInterval1D lam =
          {x | lam.ofLp 0 - 1 ≤ x.ofLp 0} ∩ {x | x.ofLp 0 ≤ lam.ofLp 0 + 1} := by
        ext x; exact mem_movingUnitInterval1D_iff x lam
      rw [hEq]
      exact (isClosed_le continuous_const
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).inter
        (isClosed_le (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
          continuous_const)
    exact (isCompact_closedBall lam 1).of_isClosed_subset hclosed hsub
  · refine ⟨lam, mem_interior.mpr ⟨Metric.ball lam 1, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hx
    rw [mem_movingUnitInterval1D_iff]
    exact ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [movingUnitInterval1D, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hEq : a * (x.ofLp 0 - lam.ofLp 0 - 1) + b * (y.ofLp 0 - lam.ofLp 0 - 1) =
          a * x.ofLp 0 + b * y.ofLp 0 - lam.ofLp 0 - 1 := by
        calc
          a * (x.ofLp 0 - lam.ofLp 0 - 1) + b * (y.ofLp 0 - lam.ofLp 0 - 1)
            = a * x.ofLp 0 + b * y.ofLp 0 - (a + b) * (lam.ofLp 0 + 1) := by ring
          _ = a * x.ofLp 0 + b * y.ofLp 0 - lam.ofLp 0 - 1 := by rw [hab]; ring
      linarith
    · refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [movingUnitInterval1D, one_ne_zero, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hEq : a * (-x.ofLp 0 + lam.ofLp 0 - 1) + b * (-y.ofLp 0 + lam.ofLp 0 - 1) =
          -(a * x.ofLp 0 + b * y.ofLp 0) + lam.ofLp 0 - 1 := by
        calc
          a * (-x.ofLp 0 + lam.ofLp 0 - 1) + b * (-y.ofLp 0 + lam.ofLp 0 - 1)
            = -(a * x.ofLp 0 + b * y.ofLp 0) + (a + b) * (lam.ofLp 0 - 1) := by ring
          _ = -(a * x.ofLp 0 + b * y.ofLp 0) + lam.ofLp 0 - 1 := by rw [hab]; ring
      linarith
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change ContDiff ℝ (1 : ℕ∞ω)
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.1.ofLp 0 - p.2.ofLp 0 - 1)
      exact (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).sub
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
          contDiff_snd)).sub contDiff_const
    · change ContDiff ℝ (1 : ℕ∞ω)
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          -p.1.ofLp 0 + p.2.ofLp 0 - 1)
      exact ((((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).neg).add
        ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
          contDiff_snd)).sub contDiff_const
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hfd : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ movingUnitInterval1D 0 x p.2) p.1 =
            (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun p ↦ by
        have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 - p.2.ofLp 0 - 1)
            (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) p.1 :=
          (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).sub_const
            (p.2.ofLp 0)).sub_const (1 : ℝ)
        exact h.fderiv
      simp_rw [hfd]; exact contDiff_const
    · have hfd : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ movingUnitInterval1D 1 x p.2) p.1 =
            -(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun p ↦ by
        have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x.ofLp 0 + p.2.ofLp 0 - 1)
            (-(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) p.1 :=
          ((((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).neg).add_const
            (p.2.ofLp 0)).sub_const (1 : ℝ)
        exact h.fderiv
      simp_rw [hfd]; exact contDiff_const

private lemma hasFullColumnRank_movingUnitInterval1D (x lam : EuclideanSpace ℝ (Fin 1)) :
    HasFullColumnRank (spatialJacobianMatrix movingUnitInterval1D x lam) := by
  have hfd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ movingUnitInterval1D 0 z lam)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x := by
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 - lam.ofLp 0 - 1)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x
    exact (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).sub_const
      (lam.ofLp 0)).sub_const (1 : ℝ)
  have hentry : spatialJacobianMatrix movingUnitInterval1D x lam 0 0 = 1 := by
    rw [spatialJacobianMatrix_apply, hfd0.fderiv]
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1
    simp [EuclideanSpace.single]
  rw [hasFullColumnRank_iff]
  intro v hv
  have hrow0 := congr_fun hv 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hentry, one_mul, Pi.zero_apply] at hrow0
  ext j
  fin_cases j
  exact hrow0

/-- **Joint Non-Vacuity Witness for End-to-End Theorem 3**: on $\mathbb{R}^1$ with a moving
ego interval $S_E(\lambda_E) = [\lambda_E - 1, \lambda_E + 1]$ and moving unsafe interval
$\overline{S}_0(\lambda) = [\lambda - 1, \lambda + 1]$, single-integrator control-affine dynamics
$\dot{\lambda}_E = u$, $\epsilon = 1$, $R = 1$, $\alpha_0 = \mathrm{id}$, and $[t_0, t_1] =
[0, 1]$, every hypothesis of `forward_safety_of_controlAffine_ode` holds jointly. -/
theorem exists_nonvacuous_safety_trajectory :
    ∃ (SE : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (S : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (proj : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Sbar : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (FE : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Fj : ∀ _ : Fin 1, Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (α : Fin 1 → ℝ → ℝ)
      (lamE lam : ℝ → EuclideanSpace ℝ (Fin 1))
      (dlamj : ℝ → ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (ε R t0 t1 : ℝ),
      t0 < t1 ∧ 0 < ε ∧ 0 < R ∧
      UnsafeUnionAssumption S proj Sbar ∧
      ApplicableSetsAssumption SE FE Sbar Fj ∧
      (∀ x lamE', HasFullColumnRank (spatialJacobianMatrix FE x lamE')) ∧
      (∀ (j : Fin 1) x lamj', HasFullColumnRank (spatialJacobianMatrix (Fj j) x lamj')) ∧
      (∀ j : Fin 1, IsExtendedClassK (α j)) ∧
      ContinuousOn lamE (Icc t0 t1) ∧
      (∀ j : Fin 1, ContinuousOn (fun t ↦ proj j (lam t)) (Icc t0 t1)) ∧
      (∀ t ∈ Ico t0 t1, HasDerivAt lamE (controlAffineParamField f g (lamE t) (u t)) t) ∧
      (∀ (j : Fin 1) (t : ℝ), t ∈ Ico t0 t1 →
        HasDerivAt (fun s ↦ proj j (lam s)) (dlamj t j) t) ∧
      (∀ t ∈ Ico t0 t1,
        u t ∈ feasibleSafeControlSet f g α
          (fun j ↦ setCbf FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradE FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (fun j ↦ setCbfGradj FE (Fj j) ε R (lamE t) (proj j (lam t)))
          (lamE t) (dlamj t)) ∧
      (∀ j : Fin 1, 0 ≤ setCbf FE (Fj j) ε R (lamE t0) (proj j (lam t0))) := by
  let lamE0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
  let lam0 : EuclideanSpace ℝ (Fin 1) := 0
  have hCbf0 : 0 ≤ setCbf movingUnitInterval1D movingUnitInterval1D 1 1 lamE0 lam0 := by
    rw [setCbf_nonneg_iff, lseMinSqDist_def]
    have hne : ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        halfNormSubSq p.1 p.2) ''
        lseDistFeasibleSet movingUnitInterval1D movingUnitInterval1D 1 lamE0 lam0).Nonempty := by
      refine ⟨halfNormSubSq lamE0 lam0, ⟨(lamE0, lam0), ?_, rfl⟩⟩
      refine mem_lseDistFeasibleSet_iff.mpr ⟨?_, ?_⟩
      · exact paramSublevelSet_subset_lseOverapproxSet movingUnitInterval1D zero_lt_one lamE0
          ((mem_movingUnitInterval1D_iff lamE0 lamE0).mpr ⟨by linarith, by linarith⟩)
      · exact paramSublevelSet_subset_lseOverapproxSet movingUnitInterval1D zero_lt_one lam0
          ((mem_movingUnitInterval1D_iff lam0 lam0).mpr ⟨by linarith, by linarith⟩)
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    refine le_csInf hne ?_
    rintro _ ⟨⟨zE, zj⟩, hmem, rfl⟩
    rcases mem_lseDistFeasibleSet_iff.mp hmem with ⟨hzE, hzj⟩
    rw [mem_lseOverapproxSet_iff, lseEpsPlus_apply, Fin.sum_univ_two] at hzE hzj
    simp only [inv_one, one_mul, div_one, Nat.cast_ofNat, movingUnitInterval1D, ↓reduceIte,
      one_ne_zero, lamE0, lam0, PiLp.zero_apply] at hzE hzj
    have hsumE : 1 + Real.exp (zE.ofLp 0 - 10 - 1) + Real.exp (-zE.ofLp 0 + 10 - 1) ≤ 3 := by
      have hlogE : Real.log (1 + Real.exp (zE.ofLp 0 - 10 - 1) +
          Real.exp (-zE.ofLp 0 + 10 - 1)) ≤ Real.log 3 := by
        simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using hzE
      exact (Real.log_le_log_iff (by positivity) (by norm_num : (0 : ℝ) < 3)).mp hlogE
    have hsumj : 1 + Real.exp (zj.ofLp 0 - 0 - 1) + Real.exp (-zj.ofLp 0 + 0 - 1) ≤ 3 := by
      have hlogj : Real.log (1 + Real.exp (zj.ofLp 0 - 0 - 1) +
          Real.exp (-zj.ofLp 0 + 0 - 1)) ≤ Real.log 3 := by
        simpa [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using hzj
      exact (Real.log_le_log_iff (by positivity) (by norm_num : (0 : ℝ) < 3)).mp hlogj
    have hzE_gt : 7 < zE.ofLp 0 := by
      have hlt : Real.exp (-zE.ofLp 0 + 10 - 1) < Real.exp 2 := by
        linarith [Real.exp_pos (zE.ofLp 0 - 10 - 1)]
      linarith [Real.exp_lt_exp.mp hlt]
    have hzj_lt : zj.ofLp 0 < 3 := by
      have hlt : Real.exp (zj.ofLp 0 - 0 - 1) < Real.exp 2 := by
        linarith [Real.exp_pos (-zj.ofLp 0 + 0 - 1)]
      linarith [Real.exp_lt_exp.mp hlt]
    dsimp only
    rw [halfNormSubSq_def, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    nlinarith
  refine ⟨paramSublevelSet movingUnitInterval1D,
    fun l ↦ (paramSublevelSet movingUnitInterval1D l)ᶜ,
    fun _ l ↦ l, fun _ ↦ paramSublevelSet movingUnitInterval1D,
    movingUnitInterval1D, fun _ ↦ movingUnitInterval1D,
    fun _ ↦ 0, fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ),
    fun _ r ↦ r, fun _ ↦ lamE0, fun _ ↦ lam0, fun _ _ ↦ 0, fun _ ↦ 0,
    1, 1, 0, 1,
    zero_lt_one, zero_lt_one, zero_lt_one,
    ?_, ⟨satisfiesStandardConditions_movingUnitInterval1D,
      fun _ ↦ satisfiesStandardConditions_movingUnitInterval1D⟩,
    hasFullColumnRank_movingUnitInterval1D,
    fun _ ↦ hasFullColumnRank_movingUnitInterval1D,
    fun _ ↦ isExtendedClassK_iff.mpr ⟨continuous_id, rfl, strictMono_id⟩,
    continuousOn_const, fun _ ↦ continuousOn_const, ?_, fun _ t _ ↦ hasDerivAt_const t lam0,
    ?_, fun _ ↦ hCbf0⟩
  · rw [unsafeUnionAssumption_iff]
    intro l
    rw [unsafeSet_def, compl_compl]
    exact subset_closure.trans (Set.subset_iUnion (fun _ : Fin 1 ↦
      closure (paramSublevelSet movingUnitInterval1D l)) 0)
  · intro t _
    have hfield : controlAffineParamField (fun _ ↦ 0)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) lamE0 0 = 0 := by
      ext i; simp [controlAffineParamField_apply]
    rw [hfield]
    exact hasDerivAt_const t lamE0
  · intro t _
    rw [mem_feasibleSafeControlSet_iff]
    intro j
    have hfield : controlAffineParamField (fun _ ↦ 0)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) lamE0 0 = 0 := by
      ext i; simp [controlAffineParamField_apply]
    rw [cbfLieDerivLHS_def, hfield, inner_zero_right, inner_zero_right, add_zero]
    linarith [hCbf0]

end Papers.arxiv_2503_12003
