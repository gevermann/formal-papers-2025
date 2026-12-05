module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.Defs

import Papers.arxiv_2509_24689.KLApproach

/-!
# Lyapunov Approach to Discrete-Time Peak Computation (`arXiv:2509.24689`)

Formalization of the local Lyapunov theory, positive-definite ratio operators, boundedness on
stable sets, and direct and continuous Lyapunov constructions for solving the discrete-time peak
computation envelope problem (`arXiv:2509.24689`), on canonical `ODE.IsClassKOn`,
`ODE.IsClassKInf`, `Dynamics.invClassKOn`, `Dynamics.invClassKInf`, and `Dynamics.IsPosDefOn`
carriers from `PaperLib`, under standard Lean axioms.

## Main declarations

1. **Local Lyapunov functions and decrease characterizations**:
   - `IsLocalLyapunov.posDefOn`, `IsLocalLyapunov.map_zero`,
     `IsLocalLyapunov.exists_posDef_sub_decrease`, `IsLocalLyapunov.exists_posDef_comp_decrease`,
     `IsLocalLyapunov.of_posDef_closedBall`, `IsLocalLyapunov.of_posDef_bounded`,
     `IsLocalLyapunov.equiv_norm_bounds`.
2. **Local positive definite ratio operators**:
   - `posDefRatioOp_id`, `posDefRatioOp_apply_le`, `posDefRatioOp_apply_toReal_le`,
     `posDefRatioOp_iterate_le`, `posDefRatioOp_le_of_forall`, `posDefRatioOp_lt_one_iff`,
     `posDefRatioOp_pos_iff`, `posDefRatioOp_mem_Ioo_iff`.
   - `IsLocalLyapunov.posDefRatioOp_lt_one`, `IsLocalLyapunov.posDefRatioOp_mem_Ioo`,
     `IsLocalLyapunov.apply_le_posDefRatioOp`, `IsLocalLyapunov.iterate_apply_le_posDefRatioOp`,
     `IsLocalLyapunov.posDefRatioOp_iterate_le`.
3. **Boundedness and direct / continuous Lyapunov constructions**:
   - `IsLocalLyapunov.bddAbove_image`, `IsLocalLyapunov.mem_finSet`,
     `IsLocalLyapunov.stateSupOn_pos`, `closed_norm_lt_exists_max`.
   - `directLyapunov_unconditional`, `directLyapunov`, `directLyapunov_isPaperClassKL_bridge`.
   - `continuousLyapunov_unconditional`, `continuousLyapunov`,
     `exists_continuousLyapunov_of_continuous`, `continuousLyapunov_strong_dom_bridge`.

## Source correspondence

- `lyapunovworkarxiv.tex` (`arXiv:2509.24689`), Sections 5.1–5.2:
  `\label{lyapclassic}`, `\label{lyapunovversion}`.

## Formalization Notes

See `README.md#formalization-notes` for documented source-statement notes on
`posDefRatioOp F X W` when $F$ vanishes identically on $X$, unbounded domains, and fixed-$V$
decrease converses.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Private Sequence Limsup Helper -/

private lemma seqLimsup_le_zero_of_tendsto {u g : ℕ → ℝ} (hle : ∀ k : ℕ, u k ≤ g k)
    (htend : Filter.Tendsto g Filter.atTop (𝓝 0)) :
    seqLimsup u ≤ 0 := by
  rw [seqLimsup_def]
  have hcoe : Filter.Tendsto (fun n : ℕ ↦ (g n : EReal)) Filter.atTop (𝓝 (0 : EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr htend
  calc Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop
      ≤ Filter.limsup (fun n : ℕ ↦ (g n : EReal)) Filter.atTop :=
        Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hle n))
    _ = (0 : EReal) := hcoe.limsup_eq

/-! ## 2. Local Lyapunov Functions and Decrease Characterizations (Section 5.1) -/

section LocalLyapunovProps

variable {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The domain set $X$ of a local Lyapunov function lies in $\mathrm{Sta}(F)$. -/
theorem IsLocalLyapunov.stableSet (hV : IsLocalLyapunov F X V) : X ∈ stableSets F :=
  (isLocalLyapunov_iff.mp hV).1

/-- The origin $0$ belongs to the domain $X$ of a local Lyapunov function. -/
theorem IsLocalLyapunov.zero_mem (hV : IsLocalLyapunov F X V) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ X :=
  (mem_stableSets_iff.mp hV.stableSet).2.1

/-- Forward invariance $F(X) \subseteq X$ on the domain of a local Lyapunov function. -/
theorem IsLocalLyapunov.mapsTo (hV : IsLocalLyapunov F X V) : Set.MapsTo F X X :=
  (mem_stableSets_iff.mp hV.stableSet).2.2.2

/-- Forward invariance of iterates $F^{[k]}(x) \in X$ for $x \in X$. -/
theorem IsLocalLyapunov.iterate_mem (hV : IsLocalLyapunov F X V) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) (k : ℕ) : F^[k] x ∈ X := by
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa only [Function.iterate_succ_apply'] using hV.mapsTo ih

/-- A local Lyapunov function $V$ for $F$ on $X$ is positive definite on $X$
(`Dynamics.IsPosDefOn X V`). -/
theorem IsLocalLyapunov.posDefOn (hV : IsLocalLyapunov F X V) : Dynamics.IsPosDefOn X V := by
  obtain ⟨_, ⟨a₁, a₂, α₁, α₂, hα₁, hα₂, hsand⟩, _⟩ := isLocalLyapunov_iff.mp hV
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hV.zero_mem
  refine Dynamics.isPosDefOn_iff.mpr
    ⟨h0, fun x hx ↦ ?_, fun x hx ↦ ⟨fun hVx ↦ ?_, fun hx0 ↦ ?_⟩⟩
  · obtain ⟨hx1, _, hle, _⟩ := hsand x hx
    exact (hα₁.nonneg ⟨norm_nonneg x, hx1⟩).trans hle
  · obtain ⟨hx1, _, hle, _⟩ := hsand x hx
    have hnn := hα₁.nonneg ⟨norm_nonneg x, hx1⟩
    have hα1_0 : α₁ ‖x‖ = 0 := le_antisymm (hVx ▸ hle) hnn
    by_contra hx_ne
    exact (hα₁.pos_of_pos ⟨norm_nonneg x, hx1⟩ (norm_pos_iff.mpr hx_ne)).ne' hα1_0
  · subst hx0
    obtain ⟨_, _, hle, hge⟩ := hsand 0 h0
    simp only [norm_zero, hα₁.map_zero, hα₂.map_zero] at hle hge
    exact le_antisymm hge hle

/-- Nonnegativity $V(x) \ge 0$ for all $x \in X$ on a local Lyapunov domain. -/
theorem IsLocalLyapunov.nonneg (hV : IsLocalLyapunov F X V) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) : 0 ≤ V x :=
  hV.posDefOn.nonneg hx

/-- Existence of a local Lyapunov function for $F$ forces $F(0) = 0$. -/
theorem IsLocalLyapunov.map_zero (hV : IsLocalLyapunov F X V) : F 0 = 0 := by
  obtain ⟨_, _, lam, _, hdec⟩ := isLocalLyapunov_iff.mp hV
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hV.zero_mem
  have hpd := hV.posDefOn
  have hVF0_le : V (F 0) ≤ 0 := by
    calc V (F 0) ≤ lam * V 0 := hdec 0 h0
      _ = 0 := by rw [hpd.map_zero, mul_zero]
  have hVF0_eq : V (F 0) = 0 := le_antisymm hVF0_le (hpd.nonneg (hV.mapsTo h0))
  exact (hpd.eq_zero_iff (hV.mapsTo h0)).mp hVF0_eq

/-- Geometric Lyapunov decrease implies additive positive-definite decrease
$V(F(x)) \le V(x) - \alpha(\|x\|)$ on $X$ for a continuous positive-definite $\alpha :
\mathbb{R}_+ \to \mathbb{R}_+$. -/
theorem IsLocalLyapunov.exists_posDef_sub_decrease (hV : IsLocalLyapunov F X V) :
    ∃ α : ℝ → ℝ, ContinuousOn α (Set.Ici 0) ∧ α 0 = 0 ∧ (∀ s > 0, 0 < α s) ∧
      ∀ x ∈ X, V (F x) ≤ V x - α ‖x‖ := by
  obtain ⟨hX, ⟨a₁, _, α₁, _, hα₁, _, hsand⟩, lam, hlam, hdec⟩ := isLocalLyapunov_iff.mp hV
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hX_prop := mem_stableSets_iff.mp hX
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hX_prop.2.1
  have hne0 : ∃ x₀ ∈ X, x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hX_prop.2.2.1
      (Set.Subset.antisymm (fun x hx ↦ hnone x hx) (Set.singleton_subset_iff.mpr h0))
  cases ha1 : a₁ with
  | bot => exact False.elim (not_lt_bot (ha1 ▸ hα₁.pos))
  | top =>
    have hα₁' : ODE.IsClassKOn α₁ ⊤ := ha1 ▸ hα₁
    have hsub : Set.Ici (0 : ℝ) ⊆ ODE.classKInterval ⊤ := by rw [ODE.classKInterval_top]
    refine ⟨fun s ↦ (1 - lam) * α₁ s, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · exact continuousOn_const.mul (hα₁'.continuousOn.mono hsub)
    · simp [hα₁'.map_zero]
    · intro s hs
      exact mul_pos h1lam (hα₁'.pos_of_pos ⟨hs.le, EReal.coe_lt_top s⟩ hs)
    · have hle_V : α₁ ‖x‖ ≤ V x := (hsand x hx).2.2.1
      have hlamV := hdec x hx
      nlinarith
  | coe r₁ =>
    have hα₁' : ODE.IsClassKOn α₁ (r₁ : EReal) := ha1 ▸ hα₁
    have hr₁_lt : ∀ x ∈ X, ‖x‖ < r₁ := fun x hx ↦
      EReal.coe_lt_coe_iff.mp (ha1 ▸ (hsand x hx).1)
    have hX_cpt : IsCompact X :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r₁).of_isClosed_subset hX_prop.1
        fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hr₁_lt x hx).le
    obtain ⟨y₀, hy₀, hy₀_max⟩ := hX_cpt.exists_isMaxOn ⟨0, h0⟩ continuous_norm.continuousOn
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne0
    have hr₀_pos : 0 < ‖y₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx₀_ne) (hy₀_max hx₀)
    have hr₀_lt : ‖y₀‖ < r₁ := hr₁_lt y₀ hy₀
    have hmap : Set.MapsTo (fun s : ℝ ↦ min s ‖y₀‖) (Set.Ici 0)
        (ODE.classKInterval (r₁ : EReal)) := fun s hs ↦
      ODE.mem_classKInterval_iff.mpr
        ⟨le_min hs hr₀_pos.le,
          EReal.coe_lt_coe_iff.mpr ((min_le_right s ‖y₀‖).trans_lt hr₀_lt)⟩
    refine ⟨fun s ↦ (1 - lam) * α₁ (min s ‖y₀‖), ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · exact continuousOn_const.mul
        (hα₁'.continuousOn.comp (continuousOn_id.inf continuousOn_const) hmap)
    · simp [hα₁'.map_zero, hr₀_pos.le]
    · intro s hs
      have hm_pos : 0 < min s ‖y₀‖ := lt_min hs hr₀_pos
      exact mul_pos h1lam (hα₁'.pos_of_pos (hmap hs.le) hm_pos)
    · have hxmin : min ‖x‖ ‖y₀‖ = ‖x‖ := min_eq_left (hy₀_max hx)
      have hle_V : α₁ ‖x‖ ≤ V x := (hsand x hx).2.2.1
      have hlamV := hdec x hx
      dsimp only
      rw [hxmin]
      nlinarith

/-- Geometric Lyapunov decrease implies multiplicative comparison decrease
$V(F(x)) \le \rho(V(x))$ on $X$ for a continuous positive-definite $\rho : \mathbb{R}_+ \to
\mathbb{R}_+$ with $\mathrm{Id} - \rho$ positive definite. -/
theorem IsLocalLyapunov.exists_posDef_comp_decrease (hV : IsLocalLyapunov F X V) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧ (∀ s > 0, 0 < ρ s) ∧
      ContinuousOn (fun s ↦ s - ρ s) (Set.Ici 0) ∧ (∀ s > 0, 0 < s - ρ s) ∧
      ∀ x ∈ X, V (F x) ≤ ρ (V x) := by
  obtain ⟨_, _, lam, hlam, hdec⟩ := isLocalLyapunov_iff.mp hV
  refine ⟨fun s ↦ lam * s, continuousOn_const.mul continuousOn_id, by simp,
    fun s hs ↦ mul_pos hlam.1 hs,
    continuousOn_id.sub (continuousOn_const.mul continuousOn_id),
    fun s hs ↦ ?_, hdec⟩
  nlinarith [hlam.2]

/-- Sufficiency of continuous positive-definiteness and geometric decrease on a closed ball
$\overline{B}(0, r) \in \mathrm{Sta}(F)$ ($r > 0$) for `IsLocalLyapunov` via Khalil's radial
envelope sandwich lemma. -/
theorem IsLocalLyapunov.of_posDef_closedBall {r : ℝ} (hr : 0 < r)
    (hball_stab : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∈ stableSets F)
    (hV_pd : Dynamics.IsPosDefOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) V)
    (hV_cont : ContinuousOn V (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))
    (hdec : ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, V (F x) ≤ lam * V x) :
    IsLocalLyapunov F (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) V := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hsand⟩ :=
    Dynamics.exists_isClassK_sandwich_of_isPosDefOn hr Set.Subset.rfl hV_pd hV_cont
  refine isLocalLyapunov_iff.mpr
    ⟨hball_stab, ⟨⊤, ⊤, α₁, α₂, ODE.isClassKOn_top_iff_isClassK.mpr hα₁,
      ODE.isClassKOn_top_iff_isClassK.mpr hα₂, fun x hx ↦ ?_⟩, hdec⟩
  exact ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, hsand x hx⟩

/-- Sufficiency of continuous positive-definiteness and geometric decrease on a bounded stable set
$X \in \mathrm{Sta}(F)$ containing $0$ in its interior (`IsLocalLyapunov` equivalence via
Khalil's lemma). -/
theorem IsLocalLyapunov.of_posDef_bounded (hX : X ∈ stableSets F)
    (hX_bdd : Bornology.IsBounded X) (h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior X)
    (hV_pd : Dynamics.IsPosDefOn X V) (hV_cont : ContinuousOn V X)
    (hdec : ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x) :
    IsLocalLyapunov F X V := by
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let r₀ : ℝ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆ X := fun x hx ↦
    hball_δ (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp [r₀]; linarith))
  obtain ⟨α₁', α₂', hα₁', hα₂', hsand'⟩ :=
    Dynamics.exists_isClassK_sandwich_of_isPosDefOn hr₀ hball_sub hV_pd (hV_cont.mono hball_sub)
  obtain ⟨R₀, hR₀⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ r₀
  have hXR : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let K : Set (EuclideanSpace ℝ (Fin d)) := X \ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
      ((mem_stableSets_iff.mp hX).1.sdiff isOpen_ball) (Set.sdiff_subset.trans hXR)
  by_cases hK_ne : K.Nonempty
  · obtain ⟨xmin, hxmin, hmin⟩ := hK_cpt.exists_isMinOn hK_ne (hV_cont.mono Set.sdiff_subset)
    obtain ⟨xmax, hxmax, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne (hV_cont.mono Set.sdiff_subset)
    have hxmin_ne : xmin ≠ 0 := by
      intro h0
      rw [h0] at hxmin
      exact hxmin.2 (Metric.mem_ball_self hr₀)
    have hm_pos : 0 < V xmin := hV_pd.pos_of_ne_zero hxmin.1 hxmin_ne
    let m : ℝ := V xmin
    let M : ℝ := V xmax
    have hM_nn : 0 ≤ M := hV_pd.nonneg hxmax.1
    let c : ℝ := min 1 (m / (2 * (α₁' r₀ + 1)))
    have hα₁'_nn : 0 ≤ α₁' r₀ := hα₁'.nonneg hr₀.le
    have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hm_pos (by positivity))
    have hc_le_one : c ≤ 1 := min_le_left _ _
    have hcm_lt : c * α₁' r₀ < m / 2 := by
      have hc2 : c ≤ m / (2 * (α₁' r₀ + 1)) := min_le_right _ _
      calc c * α₁' r₀ ≤ (m / (2 * (α₁' r₀ + 1))) * α₁' r₀ :=
            mul_le_mul_of_nonneg_right hc2 hα₁'_nn
        _ < (m / (2 * (α₁' r₀ + 1))) * (α₁' r₀ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hm_pos (by positivity))
        _ = m / 2 := by field_simp
    have hR_pos : 0 < R + 1 := by linarith [le_max_right R₀ r₀]
    let k_slope : ℝ := m / (2 * (R + 1))
    have hk_slope_pos : 0 < k_slope := div_pos hm_pos (by positivity)
    let α₁ : ℝ → ℝ := fun s ↦ c * α₁' (min s r₀) + k_slope * max (s - r₀) 0
    let α₂ : ℝ → ℝ := fun s ↦ α₂' s + ((M + 1) / r₀) * s
    have hα₁_cont : ContinuousOn α₁ (Set.Ici 0) :=
      (continuousOn_const.mul (hα₁'.continuousOn.comp
        (continuousOn_id.inf continuousOn_const)
        fun _ hs ↦ le_min hs hr₀.le)).add
        (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).sup continuousOn_const))
    have hα₁_zero : α₁ 0 = 0 := by
      dsimp [α₁]
      rw [min_eq_left hr₀.le, hα₁'.map_zero, max_eq_right (by linarith : (0 : ℝ) - r₀ ≤ 0)]
      ring
    have hα₁_strict : StrictMonoOn α₁ (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
      change 0 ≤ s₁ at hs₁
      change 0 ≤ s₂ at hs₂
      rcases le_or_gt s₂ r₀ with hs₂_le | hs₂_gt
      · have hs₁_le : s₁ ≤ r₀ := hlt.le.trans hs₂_le
        have h1 : α₁' (min s₁ r₀) < α₁' (min s₂ r₀) := by
          rw [min_eq_left hs₁_le, min_eq_left hs₂_le]
          exact hα₁'.strictMonoOn hs₁ hs₂ hlt
        have h2 : max (s₁ - r₀) 0 = 0 := max_eq_right (by linarith)
        have h3 : max (s₂ - r₀) 0 = 0 := max_eq_right (by linarith)
        dsimp [α₁]
        rw [h2, h3]
        nlinarith
      · have h1 : min s₁ r₀ ≤ min s₂ r₀ := min_le_min_right r₀ hlt.le
        have hα1_le : c * α₁' (min s₁ r₀) ≤ c * α₁' (min s₂ r₀) :=
          mul_le_mul_of_nonneg_left
            (hα₁'.monotoneOn (le_min hs₁ hr₀.le) (le_min hs₂ hr₀.le) h1) hc_pos.le
        have hmax_lt : max (s₁ - r₀) 0 < max (s₂ - r₀) 0 := by
          rw [max_eq_left (by linarith : 0 ≤ s₂ - r₀)]
          exact max_lt (by linarith) (by linarith)
        dsimp [α₁]
        nlinarith
    have hα₁_K : ODE.IsClassK α₁ := ⟨hα₁_cont, hα₁_zero, hα₁_strict⟩
    have hα₂_K : ODE.IsClassK α₂ := hα₂'.add (ODE.isClassK_mul_left (div_pos (by positivity) hr₀))
    refine isLocalLyapunov_iff.mpr
      ⟨hX, ⟨⊤, ⊤, α₁, α₂, ODE.isClassKOn_top_iff_isClassK.mpr hα₁_K,
        ODE.isClassKOn_top_iff_isClassK.mpr hα₂_K, fun x hx ↦ ?_⟩, hdec⟩
    refine ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, ?_, ?_⟩
    · by_cases hxr₀ : ‖x‖ ≤ r₀
      · have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hxr₀
        have hmax0 : max (‖x‖ - r₀) 0 = 0 := max_eq_right (by linarith)
        dsimp [α₁]
        rw [min_eq_left hxr₀, hmax0, mul_zero, add_zero]
        calc c * α₁' ‖x‖ ≤ 1 * α₁' ‖x‖ :=
              mul_le_mul_of_nonneg_right hc_le_one (hα₁'.nonneg (norm_nonneg x))
          _ = α₁' ‖x‖ := one_mul _
          _ ≤ V x := (hsand' x hx_ball).1
      · have hxr₀' : r₀ < ‖x‖ := lt_of_not_ge hxr₀
        have hxK : x ∈ K := ⟨hx, by simpa [Metric.mem_ball, dist_zero_right] using hxr₀'.le⟩
        have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXR hx
        have hmin_eq : min ‖x‖ r₀ = r₀ := min_eq_right hxr₀'.le
        have hmax_eq : max (‖x‖ - r₀) 0 = ‖x‖ - r₀ := max_eq_left (by linarith)
        have h2 : k_slope * (‖x‖ - r₀) ≤ m / 2 := by
          have hxr : ‖x‖ - r₀ ≤ R + 1 := by linarith
          calc k_slope * (‖x‖ - r₀) ≤ k_slope * (R + 1) :=
                mul_le_mul_of_nonneg_left hxr hk_slope_pos.le
            _ = m / 2 := by dsimp [k_slope]; field_simp
        have hm_le : m ≤ V x := hmin hxK
        dsimp [α₁]
        rw [hmin_eq, hmax_eq]
        linarith
    · by_cases hxr₀ : ‖x‖ ≤ r₀
      · have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hxr₀
        have hterm : 0 ≤ ((M + 1) / r₀) * ‖x‖ := mul_nonneg (div_pos (by positivity) hr₀).le
          (norm_nonneg x)
        dsimp [α₂]
        linarith [(hsand' x hx_ball).2]
      · have hxr₀' : r₀ < ‖x‖ := lt_of_not_ge hxr₀
        have hxK : x ∈ K := ⟨hx, by simpa [Metric.mem_ball, dist_zero_right] using hxr₀'.le⟩
        have hα₂'_nn : 0 ≤ α₂' ‖x‖ := hα₂'.nonneg (norm_nonneg x)
        have hmul_ge : M + 1 ≤ ((M + 1) / r₀) * ‖x‖ := by
          calc M + 1 = ((M + 1) / r₀) * r₀ := by field_simp
            _ ≤ ((M + 1) / r₀) * ‖x‖ :=
              mul_le_mul_of_nonneg_left hxr₀'.le (div_pos (by positivity) hr₀).le
        have hM_ge : V x ≤ M := hmax hxK
        dsimp [α₂]
        linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    have hX_ball : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ := fun x hx ↦ by
      by_contra hnot
      have hx_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ := fun hb ↦
        hnot (Metric.ball_subset_closedBall hb)
      have hxK : x ∈ K := ⟨hx, hx_ball⟩
      rw [hK_ne] at hxK
      exact hxK
    refine isLocalLyapunov_iff.mpr
      ⟨hX, ⟨⊤, ⊤, α₁', α₂', ODE.isClassKOn_top_iff_isClassK.mpr hα₁',
        ODE.isClassKOn_top_iff_isClassK.mpr hα₂', fun x hx ↦ ?_⟩, hdec⟩
    exact ⟨EReal.coe_lt_top _, EReal.coe_lt_top _, hsand' x (hX_ball hx)⟩

private noncomputable def scaleEReal (c : ℝ) (a : EReal) : EReal :=
  match a with
  | ⊥ => ⊥
  | ⊤ => ⊤
  | (r : ℝ) => ((c * r : ℝ) : EReal)

private lemma pos_scaleEReal {c : ℝ} {a : EReal} (hc : 0 < c) (ha : (0 : EReal) < a) :
    (0 : EReal) < scaleEReal c a := by
  cases a with
  | bot => exact False.elim (not_lt_bot ha)
  | top => exact EReal.coe_lt_top 0
  | coe r => exact EReal.coe_lt_coe_iff.mpr (mul_pos hc (EReal.coe_lt_coe_iff.mp ha))

private lemma div_lt_of_lt_scaleEReal {c s : ℝ} {a : EReal} (hc : 0 < c)
    (hs : (s : EReal) < scaleEReal c a) : ((s / c : ℝ) : EReal) < a := by
  cases a with
  | bot => exact False.elim (not_lt_bot hs)
  | top => exact EReal.coe_lt_top _
  | coe r =>
    exact EReal.coe_lt_coe_iff.mpr
      ((div_lt_iff₀ hc).mpr (mul_comm c r ▸ EReal.coe_lt_coe_iff.mp hs))

private lemma lt_scaleEReal_of_lt {c s t : ℝ} {a : EReal} (hc : 0 < c) (hst : s ≤ c * t)
    (hta : (t : EReal) < a) : (s : EReal) < scaleEReal c a := by
  cases a with
  | bot => exact False.elim (not_lt_bot hta)
  | top => exact EReal.coe_lt_top s
  | coe r =>
    have htr : t < r := EReal.coe_lt_coe_iff.mp hta
    exact EReal.coe_lt_coe_iff.mpr (hst.trans_lt (mul_lt_mul_of_pos_left htr hc))

/-- Invariance of the local Lyapunov comparison-function bounds under equivalent norms on
$\mathbb{R}^d$. -/
theorem IsLocalLyapunov.equiv_norm_bounds (hV : IsLocalLyapunov F X V)
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (heq : ∀ x : EuclideanSpace ℝ (Fin d), c₁ * ‖x‖ ≤ n x ∧ n x ≤ c₂ * ‖x‖) :
    ∃ a₁' a₂' : EReal, ∃ α₁' α₂' : ℝ → ℝ,
      ODE.IsClassKOn α₁' a₁' ∧ ODE.IsClassKOn α₂' a₂' ∧
      ∀ x ∈ X, (n x : EReal) < a₁' ∧ (n x : EReal) < a₂' ∧ α₁' (n x) ≤ V x ∧ V x ≤ α₂' (n x) := by
  obtain ⟨hX, ⟨a₁, a₂, α₁, α₂, hα₁, hα₂, hsand⟩, _⟩ := isLocalLyapunov_iff.mp hV
  let a₁' := scaleEReal c₂ a₁
  let α₁' : ℝ → ℝ := fun s ↦ α₁ (s / c₂)
  have hk₁ : ODE.IsClassKOn α₁' a₁' := ODE.isClassKOn_iff.mpr
    ⟨pos_scaleEReal hc₂ hα₁.pos,
      hα₁.continuousOn.comp (continuousOn_id.div_const c₂)
        (fun _ hs ↦ ⟨div_nonneg hs.1 hc₂.le, div_lt_of_lt_scaleEReal hc₂ hs.2⟩),
      by simp [α₁', hα₁.map_zero],
      fun s₁ hs₁ s₂ hs₂ hlt ↦ hα₁.strictMonoOn
        ⟨div_nonneg hs₁.1 hc₂.le, div_lt_of_lt_scaleEReal hc₂ hs₁.2⟩
        ⟨div_nonneg hs₂.1 hc₂.le, div_lt_of_lt_scaleEReal hc₂ hs₂.2⟩
        (div_lt_div_of_pos_right hlt hc₂)⟩
  have hex_upper : ∃ α₂_top : ℝ → ℝ, ODE.IsClassK α₂_top ∧
      ∀ x ∈ X, α₂ ‖x‖ ≤ α₂_top ‖x‖ := by
    cases ha₂ : a₂ with
    | bot => exact False.elim (not_lt_bot (ha₂ ▸ hα₂.pos))
    | top => exact ⟨α₂, ODE.isClassKOn_top_iff_isClassK.mp (ha₂ ▸ hα₂), fun _ _ ↦ le_rfl⟩
    | coe r₂ =>
      have hα₂' : ODE.IsClassKOn α₂ (r₂ : EReal) := ha₂ ▸ hα₂
      have hX_prop := mem_stableSets_iff.mp hX
      have hX_cpt : IsCompact X :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r₂).of_isClosed_subset hX_prop.1
          fun x hx ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (EReal.coe_lt_coe_iff.mp (ha₂ ▸ (hsand x hx).2.1)).le
      obtain ⟨y₀, hy₀, hy₀_max⟩ := hX_cpt.exists_isMaxOn ⟨0, hX_prop.2.1⟩
        continuous_norm.continuousOn
      have hr₀_lt : ‖y₀‖ < r₂ := EReal.coe_lt_coe_iff.mp (ha₂ ▸ (hsand y₀ hy₀).2.1)
      let β : ℝ → ℝ := fun s ↦ α₂ (min s ‖y₀‖) + max (s - ‖y₀‖) 0
      have hmap : Set.MapsTo (fun s : ℝ ↦ min s ‖y₀‖) (Set.Ici 0)
          (ODE.classKInterval (r₂ : EReal)) := fun s hs ↦
        ODE.mem_classKInterval_iff.mpr
          ⟨le_min hs (norm_nonneg y₀),
            EReal.coe_lt_coe_iff.mpr ((min_le_right s ‖y₀‖).trans_lt hr₀_lt)⟩
      have hβ_cont : ContinuousOn β (Set.Ici 0) :=
        (hα₂'.continuousOn.comp (continuousOn_id.inf continuousOn_const) hmap).add
          ((continuousOn_id.sub continuousOn_const).sup continuousOn_const)
      have hβ_zero : β 0 = 0 := by
        dsimp [β]
        rw [min_eq_left (norm_nonneg y₀), hα₂'.map_zero,
          max_eq_right (by linarith [norm_nonneg y₀] : (0 : ℝ) - ‖y₀‖ ≤ 0), add_zero]
      have hβ_strict : StrictMonoOn β (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        change 0 ≤ s₁ at hs₁
        change 0 ≤ s₂ at hs₂
        rcases le_or_gt s₂ ‖y₀‖ with hs₂_le | hs₂_gt
        · have hs₁_le : s₁ ≤ ‖y₀‖ := hlt.le.trans hs₂_le
          have hα₂_lt : α₂ (min s₁ ‖y₀‖) < α₂ (min s₂ ‖y₀‖) := by
            rw [min_eq_left hs₁_le, min_eq_left hs₂_le]
            exact hα₂'.strictMonoOn
              ⟨hs₁, EReal.coe_lt_coe_iff.mpr (hs₁_le.trans_lt hr₀_lt)⟩
              ⟨hs₂, EReal.coe_lt_coe_iff.mpr (hs₂_le.trans_lt hr₀_lt)⟩ hlt
          dsimp [β]
          rw [max_eq_right (by linarith : s₁ - ‖y₀‖ ≤ 0),
            max_eq_right (by linarith : s₂ - ‖y₀‖ ≤ 0)]
          linarith
        · have hmin_le : min s₁ ‖y₀‖ ≤ min s₂ ‖y₀‖ := min_le_min_right ‖y₀‖ hlt.le
          have hα₂_le : α₂ (min s₁ ‖y₀‖) ≤ α₂ (min s₂ ‖y₀‖) :=
            hα₂'.monotoneOn (hmap hs₁) (hmap hs₂) hmin_le
          have hmax_lt : max (s₁ - ‖y₀‖) 0 < max (s₂ - ‖y₀‖) 0 := by
            rw [max_eq_left (by linarith : 0 ≤ s₂ - ‖y₀‖)]
            exact max_lt (by linarith) (by linarith)
          dsimp [β]
          linarith
      refine ⟨β, ⟨hβ_cont, hβ_zero, hβ_strict⟩, fun x hx ↦ ?_⟩
      have hle_y₀ : ‖x‖ ≤ ‖y₀‖ := hy₀_max hx
      dsimp [β]
      rw [min_eq_left hle_y₀, max_eq_right (by linarith : ‖x‖ - ‖y₀‖ ≤ 0), add_zero]
  obtain ⟨α₂_top, hα₂_top, hα₂_top_ge⟩ := hex_upper
  let α₂' : ℝ → ℝ := fun s ↦ α₂_top (s / c₁)
  have hk₂ : ODE.IsClassKOn α₂' ⊤ := ODE.isClassKOn_top_iff_isClassK.mpr
    ⟨hα₂_top.continuousOn.comp (continuousOn_id.div_const c₁)
        fun _ hs ↦ div_nonneg hs hc₁.le,
      by simp [α₂', hα₂_top.map_zero],
      fun _ hs₁ _ hs₂ hlt ↦ hα₂_top.strictMonoOn
        (div_nonneg hs₁ hc₁.le) (div_nonneg hs₂ hc₁.le) (div_lt_div_of_pos_right hlt hc₁)⟩
  refine ⟨a₁', ⊤, α₁', α₂', hk₁, hk₂, fun x hx ↦ ?_⟩
  obtain ⟨hxa₁, _, hlow, hupp⟩ := hsand x hx
  have hnx_nn : 0 ≤ n x := (mul_nonneg hc₁.le (norm_nonneg x)).trans (heq x).1
  have hnx_a₁' : (n x : EReal) < a₁' := lt_scaleEReal_of_lt hc₂ (heq x).2 hxa₁
  have hdiv_le : n x / c₂ ≤ ‖x‖ := (div_le_iff₀ hc₂).mpr (by linarith [(heq x).2])
  have hle_div : ‖x‖ ≤ n x / c₁ := (le_div_iff₀ hc₁).mpr (by linarith [(heq x).1])
  refine ⟨hnx_a₁', EReal.coe_lt_top _, ?_, ?_⟩
  · exact (hα₁.monotoneOn ⟨div_nonneg hnx_nn hc₂.le, div_lt_of_lt_scaleEReal hc₂ hnx_a₁'⟩
      ⟨norm_nonneg x, hxa₁⟩ hdiv_le).trans hlow
  · exact (hupp.trans (hα₂_top_ge x hx)).trans
      (hα₂_top.monotoneOn (norm_nonneg x) (div_nonneg hnx_nn hc₁.le) hle_div)

end LocalLyapunovProps

/-! ## 3. Local Positive Definite Ratio Operators (`\label{ratioprop}` and Corollary) -/

section RatioOperator

variable {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : Set (EuclideanSpace ℝ (Fin d))} {W V : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma exists_ne_zero_of_ne_singleton {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (hne : X ≠ {x₀}) : ∃ x ∈ X, x ≠ x₀ := by
  by_contra hnone
  push Not at hnone
  exact hne (Set.Subset.antisymm (fun x hx ↦ hnone x hx) (Set.singleton_subset_iff.mpr hx₀))

/-- Identity ratio property (`\label{ratioprop}`, item 1): $N_{\mathrm{Id}}^X(W) = 1$ whenever
$X \neq \{0\}$ and `Dynamics.IsPosDefOn X W`. -/
theorem posDefRatioOp_id (hne : X ≠ {0}) (hW : Dynamics.IsPosDefOn X W) :
    posDefRatioOp id X W = 1 := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_ne_zero_of_ne_singleton hW.zero_mem hne
  have : Nonempty {x : EuclideanSpace ℝ (Fin d) // x ∈ X ∧ x ≠ 0} := ⟨⟨x₀, hx₀, hx₀_ne⟩⟩
  rw [posDefRatioOp_def]
  have hterm : ∀ x : {x : EuclideanSpace ℝ (Fin d) // x ∈ X ∧ x ≠ 0},
      ENNReal.ofReal (W (id x.1)) / ENNReal.ofReal (W x.1) = 1 := fun x ↦ by
    have hpos : 0 < W x.1 := hW.pos_of_ne_zero x.2.1 x.2.2
    have hepos : ENNReal.ofReal (W x.1) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpos
    exact ENNReal.div_self hepos ENNReal.ofReal_ne_top
  simp only [hterm]
  exact ciSup_const

/-- Unconditional ratio bound (`\label{ratioprop}`, item 2, `ℝ≥0∞` form):
$W(F(x)) \le N_F^X(W) W(x)$ for all $x \in X$. -/
theorem posDefRatioOp_apply_le (hF0 : F 0 = 0) (_hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ENNReal.ofReal (W (F x)) ≤ posDefRatioOp F X W * ENNReal.ofReal (W x) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [hF0, hW.map_zero, ENNReal.ofReal_zero, mul_zero]
  · have hpos : 0 < W x := hW.pos_of_ne_zero hx hx0
    have hle : ENNReal.ofReal (W (F x)) / ENNReal.ofReal (W x) ≤ posDefRatioOp F X W := by
      rw [posDefRatioOp_def]
      exact le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ X ∧ y ≠ 0} ↦
        ENNReal.ofReal (W (F y.1)) / ENNReal.ofReal (W y.1)) ⟨x, hx, hx0⟩
    exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mp hle

/-- Real-valued ratio bound (`\label{ratioprop}`, item 2) when $N_F^X(W) < +\infty$. -/
theorem posDefRatioOp_apply_toReal_le (hF0 : F 0 = 0) (hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) (hfin : posDefRatioOp F X W ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    W (F x) ≤ (posDefRatioOp F X W).toReal * W x := by
  have hX_prop := mem_stableSets_iff.mp hX
  have hle := posDefRatioOp_apply_le hF0 hX hW hx
  have hfx_nn : 0 ≤ W (F x) := hW.nonneg (hX_prop.2.2.2 hx)
  have hx_nn : 0 ≤ W x := hW.nonneg hx
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfx_nn, ENNReal.toReal_ofReal hx_nn] at htoReal

/-- Submultiplicativity along iterates (`\label{ratioprop}`, item 3):
$N_{F^k}^X(W) \le (N_F^X(W))^k$ for all $k \in \mathbb{N}$. -/
theorem posDefRatioOp_iterate_le (hF0 : F 0 = 0) (hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) (k : ℕ) :
    posDefRatioOp (F^[k]) X W ≤ (posDefRatioOp F X W) ^ k := by
  have hX_prop := mem_stableSets_iff.mp hX
  induction k with
  | zero =>
    simpa only [Function.iterate_zero, pow_zero] using (posDefRatioOp_id hX_prop.2.2.1 hW).le
  | succ k ih =>
    have hit_mem : ∀ x ∈ X, F^[k] x ∈ X := fun x hx ↦ by
      clear ih
      induction k with
      | zero => simpa using hx
      | succ m ihm => simpa only [Function.iterate_succ_apply'] using hX_prop.2.2.2 ihm
    rw [posDefRatioOp_def]
    refine iSup_le fun x ↦ ?_
    have hpos : 0 < W x.1 := hW.pos_of_ne_zero x.2.1 x.2.2
    have hstep : ENNReal.ofReal (W (F (F^[k] x.1))) ≤
        posDefRatioOp F X W * ENNReal.ofReal (W (F^[k] x.1)) :=
      posDefRatioOp_apply_le hF0 hX hW (hit_mem x.1 x.2.1)
    have hfk_le : ENNReal.ofReal (W (F^[k] x.1)) / ENNReal.ofReal (W x.1) ≤
        (posDefRatioOp F X W) ^ k := by
      calc ENNReal.ofReal (W (F^[k] x.1)) / ENNReal.ofReal (W x.1)
          ≤ posDefRatioOp (F^[k]) X W := by
            rw [posDefRatioOp_def]
            exact le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ X ∧ y ≠ 0} ↦
              ENNReal.ofReal (W (F^[k] y.1)) / ENNReal.ofReal (W y.1)) x
        _ ≤ (posDefRatioOp F X W) ^ k := ih
    have hfk_mul : ENNReal.ofReal (W (F^[k] x.1)) ≤
        (posDefRatioOp F X W) ^ k * ENNReal.ofReal (W x.1) :=
      (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mp hfk_le
    have hcomb : ENNReal.ofReal (W (F^[k + 1] x.1)) ≤
        (posDefRatioOp F X W) ^ (k + 1) * ENNReal.ofReal (W x.1) := by
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_right hfk_mul _)
    exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mpr
      hcomb

/-- Upper bound on $N_F^X(W)$ from a uniform contraction ratio $\lambda \ge 0$ on $X$. -/
theorem posDefRatioOp_le_of_forall (hW : Dynamics.IsPosDefOn X W) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdec : ∀ x ∈ X, W (F x) ≤ lam * W x) :
    posDefRatioOp F X W ≤ ENNReal.ofReal lam := by
  rw [posDefRatioOp_def]
  refine iSup_le fun x ↦ ?_
  have hpos : 0 < W x.1 := hW.pos_of_ne_zero x.2.1 x.2.2
  have hmul : ENNReal.ofReal (W (F x.1)) ≤ ENNReal.ofReal lam * ENNReal.ofReal (W x.1) := by
    calc ENNReal.ofReal (W (F x.1)) ≤ ENNReal.ofReal (lam * W x.1) :=
          ENNReal.ofReal_le_ofReal (hdec x.1 x.2.1)
      _ = ENNReal.ofReal lam * ENNReal.ofReal (W x.1) := ENNReal.ofReal_mul hlam
  exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top).mpr hmul

/-- Real-valued bound $(N_F^X(W)).\mathrm{toReal} \le \lambda$ from $W(F(x)) \le \lambda W(x)$
on $X$. -/
theorem posDefRatioOp_toReal_le_of_forall (hW : Dynamics.IsPosDefOn X W) {lam : ℝ} (hlam : 0 ≤ lam)
    (hdec : ∀ x ∈ X, W (F x) ≤ lam * W x) :
    (posDefRatioOp F X W).toReal ≤ lam := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (posDefRatioOp_le_of_forall hW hlam hdec)
  rwa [ENNReal.toReal_ofReal hlam] at hle

/-- Unconditional contraction equivalence (`\label{ratioprop}`, item 4): existence of
$\lambda \in (0, 1)$ with $W(F(x)) \le \lambda W(x)$ on $X$ holds if and only if
$N_F^X(W) < 1$. -/
theorem posDefRatioOp_lt_one_iff (hF0 : F 0 = 0) (hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) :
    (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, W (F x) ≤ lam * W x) ↔ posDefRatioOp F X W < 1 := by
  constructor
  · rintro ⟨lam, hlam, hdec⟩
    exact (posDefRatioOp_le_of_forall hW hlam.1.le hdec).trans_lt (ENNReal.ofReal_lt_one.mpr hlam.2)
  · intro hlt
    have hfin : posDefRatioOp F X W ≠ ⊤ := hlt.ne_top
    let r : ℝ := (posDefRatioOp F X W).toReal
    have hr_lt : r < 1 :=
      (ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt).trans_eq ENNReal.toReal_one
    let lam : ℝ := max r (1 / 2)
    have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hr_lt (by norm_num)⟩
    refine ⟨lam, hlam_mem, fun x hx ↦ ?_⟩
    exact (posDefRatioOp_apply_toReal_le hF0 hX hW hfin hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left r (1 / 2)) (hW.nonneg hx))

/-- Exact positivity characterization: $N_F^X(W) > 0$ if and only if $F$ does not vanish
identically on $X$. -/
theorem posDefRatioOp_pos_iff (hF0 : F 0 = 0) (hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) :
    0 < posDefRatioOp F X W ↔ ∃ x ∈ X, F x ≠ 0 := by
  have hX_prop := mem_stableSets_iff.mp hX
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : posDefRatioOp F X W ≤ 0 := by
      rw [posDefRatioOp_def]
      refine iSup_le fun x ↦ ?_
      rw [hnone x.1 x.2.1, hW.map_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
    exact (not_le_of_gt hpos) hzero
  · rintro ⟨x, hx, hFx⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ hFx (h0 ▸ hF0)
    have hpos_fx : 0 < W (F x) := hW.pos_of_ne_zero (hX_prop.2.2.2 hx) hFx
    have hpos_x : 0 < W x := hW.pos_of_ne_zero hx hx_ne
    have hdiv_pos : 0 < ENNReal.ofReal (W (F x)) / ENNReal.ofReal (W x) :=
      ENNReal.div_pos (ENNReal.ofReal_ne_zero_iff.mpr hpos_fx) ENNReal.ofReal_ne_top
    rw [posDefRatioOp_def]
    exact hdiv_pos.trans_le (le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ X ∧ y ≠ 0} ↦
      ENNReal.ofReal (W (F y.1)) / ENNReal.ofReal (W y.1)) ⟨x, hx, hx_ne⟩)

/-- Nontrivial contraction equivalence (`\label{ratioprop}`, item 4): when $F$ does not vanish
identically on $X$, existence of $\lambda \in (0, 1)$ with $W(F(x)) \le \lambda W(x)$ on $X$
holds if and only if $N_F^X(W) \in (0, 1)$. -/
theorem posDefRatioOp_mem_Ioo_iff (hF0 : F 0 = 0) (hX : X ∈ stableSets F)
    (hW : Dynamics.IsPosDefOn X W) (hF_nontriv : ∃ x ∈ X, F x ≠ 0) :
    (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, W (F x) ≤ lam * W x) ↔
      posDefRatioOp F X W ∈ Set.Ioo 0 1 := by
  rw [posDefRatioOp_lt_one_iff hF0 hX hW, Set.mem_Ioo]
  have hpos : 0 < posDefRatioOp F X W := (posDefRatioOp_pos_iff hF0 hX hW).mpr hF_nontriv
  exact ⟨fun hlt ↦ ⟨hpos, hlt⟩, fun h ↦ h.2⟩

/-- Unconditional upper bound $N_F^X(V) < 1$ for any local Lyapunov function $V$ on $X$. -/
theorem IsLocalLyapunov.posDefRatioOp_lt_one (hV : IsLocalLyapunov F X V) :
    posDefRatioOp F X V < 1 := by
  obtain ⟨_, _, hdec⟩ := isLocalLyapunov_iff.mp hV
  exact (posDefRatioOp_lt_one_iff hV.map_zero hV.stableSet hV.posDefOn).mp hdec

/-- Real value $(N_F^X(V)).\mathrm{toReal} \in [0, 1)$ for any local Lyapunov function $V$. -/
theorem IsLocalLyapunov.posDefRatioOp_toReal_mem_Ico (hV : IsLocalLyapunov F X V) :
    (posDefRatioOp F X V).toReal ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_strict_mono ENNReal.one_ne_top hV.posDefRatioOp_lt_one).trans_eq
      ENNReal.toReal_one⟩

/-- Open-interval containment $N_F^X(V) \in (0, 1)$ when $F$ does not vanish identically on $X$. -/
theorem IsLocalLyapunov.posDefRatioOp_mem_Ioo (hV : IsLocalLyapunov F X V)
    (hF_nontriv : ∃ x ∈ X, F x ≠ 0) :
    posDefRatioOp F X V ∈ Set.Ioo 0 1 :=
  ⟨(posDefRatioOp_pos_iff hV.map_zero hV.stableSet hV.posDefOn).mpr hF_nontriv,
    hV.posDefRatioOp_lt_one⟩

/-- Real open-interval containment $(N_F^X(V)).\mathrm{toReal} \in (0, 1)$ when $F$ does not vanish
identically on $X$. -/
theorem IsLocalLyapunov.posDefRatioOp_toReal_mem_Ioo (hV : IsLocalLyapunov F X V)
    (hF_nontriv : ∃ x ∈ X, F x ≠ 0) :
    (posDefRatioOp F X V).toReal ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := hV.posDefRatioOp_mem_Ioo hF_nontriv
  have hfin := hV.posDefRatioOp_lt_one.ne_top
  exact ⟨ENNReal.toReal_pos hmem.1.ne' hfin, hV.posDefRatioOp_toReal_mem_Ico.2⟩

/-- Pointwise decrease $V(F(x)) \le N_F^X(V)\, V(x)$ for all $x \in X$ when $V$ is a local
Lyapunov function on $X$. -/
theorem IsLocalLyapunov.apply_le_posDefRatioOp (hV : IsLocalLyapunov F X V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    V (F x) ≤ (posDefRatioOp F X V).toReal * V x :=
  posDefRatioOp_apply_toReal_le hV.map_zero hV.stableSet hV.posDefOn
    hV.posDefRatioOp_lt_one.ne_top hx

/-- Iterated geometric decay $V(F^{[k]}(x)) \le (N_F^X(V))^k\, V(x)$ for all $k \in \mathbb{N}$
and $x \in X$. -/
theorem IsLocalLyapunov.iterate_apply_le_posDefRatioOp (hV : IsLocalLyapunov F X V) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    V (F^[k] x) ≤ (posDefRatioOp F X V).toReal ^ k * V x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hstep := hV.apply_le_posDefRatioOp (hV.iterate_mem hx k)
    have hr_nn : 0 ≤ (posDefRatioOp F X V).toReal := ENNReal.toReal_nonneg
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hr_nn)

/-- Iterated operator inequality $N_{F^k}^X(V) \le (N_F^X(V))^k$ for all $k \in \mathbb{N}$ when
$V$ is a local Lyapunov function on $X$. -/
theorem IsLocalLyapunov.posDefRatioOp_iterate_le (hV : IsLocalLyapunov F X V) (k : ℕ) :
    posDefRatioOp (F^[k]) X V ≤ (posDefRatioOp F X V) ^ k :=
  Papers.arxiv_2509_24689.posDefRatioOp_iterate_le hV.map_zero hV.stableSet hV.posDefOn k

/-- Real-valued iterated operator inequality $(N_{F^k}^X(V)).\mathrm{toReal} \le
(N_F^X(V)).\mathrm{toReal}^k$ for all $k \in \mathbb{N}$. -/
theorem IsLocalLyapunov.posDefRatioOp_iterate_toReal_le (hV : IsLocalLyapunov F X V) (k : ℕ) :
    (posDefRatioOp (F^[k]) X V).toReal ≤ (posDefRatioOp F X V).toReal ^ k := by
  have hfin : (posDefRatioOp F X V) ^ k ≠ ⊤ :=
    ENNReal.pow_ne_top hV.posDefRatioOp_lt_one.ne_top
  have hle := ENNReal.toReal_mono hfin (hV.posDefRatioOp_iterate_le k)
  rwa [ENNReal.toReal_pow] at hle

end RatioOperator

/-! ## 4. Boundedness on Stable Sets and Direct / Continuous Lyapunov Constructions -/

section LyapunovConstructions

variable {d : ℕ}

/-- Compactness of a closed set $X \subseteq \mathbb{R}^d$ whose norms are strictly bounded by a
finite extended real $a < +\infty$, attaining its maximum norm on $X$ (supporting the closedness
condition in $\mathrm{Sta}(F)$). -/
theorem closed_norm_lt_exists_max {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) {a : EReal} (ha : a < ⊤)
    (hlt : ∀ x ∈ X, (‖x‖ : EReal) < a) :
    ∃ y₀ ∈ X, ∀ x ∈ X, ‖x‖ ≤ ‖y₀‖ := by
  cases a with
  | bot =>
    obtain ⟨x, hx⟩ := hX_ne
    exact False.elim (not_lt_bot (hlt x hx))
  | top => exact False.elim ((lt_self_iff_false ⊤).mp ha)
  | coe r =>
    have hX_cpt : IsCompact X :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset hX_closed
        fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (EReal.coe_lt_coe_iff.mp (hlt x hx)).le
    exact hX_cpt.exists_isMaxOn hX_ne continuous_norm.continuousOn

/-- Boundedness of a local Lyapunov function over any nonempty bounded subset $B \subseteq X$. -/
theorem IsLocalLyapunov.bddAbove_image
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsLocalLyapunov T D V) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hBD : B ⊆ D) (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B) :
    BddAbove (V '' B) := by
  obtain ⟨hD, ⟨_, a₂, _, α₂, _, hα₂, hsand⟩, _⟩ := isLocalLyapunov_iff.mp hV
  have hD_closed : IsClosed D := (mem_stableSets_iff.mp hD).1
  obtain ⟨R, hR⟩ := hB_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hclB_cpt : IsCompact (closure B) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset isClosed_closure
      (closure_minimal hR isClosed_closedBall)
  have hclB_sub : closure B ⊆ D := closure_minimal hBD hD_closed
  obtain ⟨y₀, hy₀_cl, hy₀_max⟩ := hclB_cpt.exists_isMaxOn hB_ne.closure continuous_norm.continuousOn
  have hy₀D : y₀ ∈ D := hclB_sub hy₀_cl
  have hy₀_a₂ : (‖y₀‖ : EReal) < a₂ := (hsand y₀ hy₀D).2.1
  refine ⟨α₂ ‖y₀‖, fun _ hv ↦ ?_⟩
  obtain ⟨x, hxB, rfl⟩ := hv
  have hxD : x ∈ D := hBD hxB
  have hxa₂ : (‖x‖ : EReal) < a₂ := (hsand x hxD).2.1
  have hle_y₀ : ‖x‖ ≤ ‖y₀‖ := hy₀_max (subset_closure hxB)
  exact (hsand x hxD).2.2.2.trans
    (hα₂.monotoneOn ⟨norm_nonneg x, hxa₂⟩ ⟨norm_nonneg y₀, hy₀_a₂⟩ hle_y₀)

/-- Membership $V \in \mathrm{Fin}(B)$ for any nonempty bounded $B \subseteq D$. -/
theorem IsLocalLyapunov.mem_finSet
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsLocalLyapunov T D V) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hBD : B ⊆ D) (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B) :
    V ∈ finSet B :=
  mem_finSet_iff.mpr (hV.bddAbove_image hBD hB_ne hB_bdd)

/-- Strict positivity $0 < \overline{V_B}$ when $B \subseteq D$ is nonempty, bounded, and not
reduced to $\{0\}$. -/
theorem IsLocalLyapunov.stateSupOn_pos
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsLocalLyapunov T D V) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hBD : B ⊆ D) (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B) (hB_ne0 : B ≠ {0}) :
    0 < stateSupOn V B := by
  have hbdd := hV.bddAbove_image hBD hB_ne hB_bdd
  have hex : ∃ x ∈ B, x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨x₀, hx₀⟩ := hB_ne
    have hx₀0 : x₀ = 0 := hnone x₀ hx₀
    rw [hx₀0] at hx₀
    exact hB_ne0 (Set.Subset.antisymm (fun x hx ↦ hnone x hx)
      (Set.singleton_subset_iff.mpr hx₀))
  obtain ⟨x₀, hx₀B, hx₀_ne⟩ := hex
  have hV_pos : 0 < V x₀ := hV.posDefOn.pos_of_ne_zero (hBD hx₀B) hx₀_ne
  rw [stateSupOn_apply]
  exact hV_pos.trans_le (le_csSup hbdd ⟨x₀, hx₀B, rfl⟩)

private lemma exists_beta_ge_ratio {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsLocalLyapunov T D V) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, posDefRatioOp T D V ≤ ENNReal.ofReal β := by
  let r : ℝ := (posDefRatioOp T D V).toReal
  have hr_mem := hV.posDefRatioOp_toReal_mem_Ico
  let β : ℝ := max r (1 / 2)
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hr_mem.2 (by norm_num)⟩
  have hle : posDefRatioOp T D V ≤ ENNReal.ofReal β := by
    have hfin := hV.posDefRatioOp_lt_one.ne_top
    calc posDefRatioOp T D V = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal (le_max_left r (1 / 2))
  exact ⟨β, hβ_mem, hle⟩

private lemma directLyapunov_core
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D) (hφ_le : ∀ x ∈ D, φ x ≤ V x)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hβ_ge : posDefRatioOp T D V ≤ ENNReal.ofReal β) :
    HoldsMainAssum X_in T φ ∧
      dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      ((fun s ↦ s * stateSupOn V X_in), β) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulPair (dpcpStepVal X_in T φ) (fun s ↦ s * stateSupOn V X_in) β) := by
  let M : ℝ := stateSupOn V X_in
  let h : ℝ → ℝ := fun s ↦ s * M
  let ν : ℕ → ℝ := dpcpStepVal X_in T φ
  have hM_pos : 0 < M := hV.stateSupOn_pos hX_sub hX_ne hX_bdd hX_ne0
  have hV_bdd : BddAbove (V '' X_in) := hV.bddAbove_image hX_sub hX_ne hX_bdd
  have hr_le : (posDefRatioOp T D V).toReal ≤ β := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hβ_ge
    rwa [ENNReal.toReal_ofReal hβ.1.le] at hto
  have hstep_bound : ∀ k : ℕ, ∀ x ∈ X_in, φ (T^[k] x) ≤ h (β ^ k) := fun k x hx ↦ by
    have hTkxD : T^[k] x ∈ D := hV.iterate_mem (hX_sub hx) k
    have hVx_nn : 0 ≤ V x := hV.nonneg (hX_sub hx)
    have hVx_le : V x ≤ M := by
      rw [show M = stateSupOn V X_in from rfl, stateSupOn_apply]
      exact le_csSup hV_bdd ⟨x, hx, rfl⟩
    have hpow_le : (posDefRatioOp T D V).toReal ^ k ≤ β ^ k :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hr_le k
    calc φ (T^[k] x) ≤ V (T^[k] x) := hφ_le (T^[k] x) hTkxD
      _ ≤ (posDefRatioOp T D V).toReal ^ k * V x := hV.iterate_apply_le_posDefRatioOp k (hX_sub hx)
      _ ≤ β ^ k * V x := mul_le_mul_of_nonneg_right hpow_le hVx_nn
      _ ≤ β ^ k * M := mul_le_mul_of_nonneg_left hVx_le (pow_nonneg hβ.1.le k)
      _ = h (β ^ k) := rfl
  have hfin_k : ∀ k : ℕ, BddAbove ((φ ∘ T^[k]) '' X_in) := fun k ↦
    ⟨h (β ^ k), fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hstep_bound k x hx⟩
  have hmain : HoldsMainAssum X_in T φ := holdsMainAssum_iff.mpr ⟨hX_ne, hfin_k⟩
  have hν_le : ∀ k : ℕ, ν k ≤ h (β ^ k) := fun k ↦ by
    dsimp [ν]
    rw [dpcpStepVal_apply]
    exact csSup_le (hX_ne.image _) fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hstep_bound k x hx
  have hν_bdd : ν ∈ bddAboveSeqSet := by
    rw [mem_bddAboveSeqSet_iff]
    refine ⟨M, fun _ hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hy
    have hpow_one : β ^ k ≤ 1 := pow_le_one₀ hβ.1.le hβ.2.le
    exact (hν_le k).trans (by dsimp [h]; nlinarith)
  have htend : Filter.Tendsto (fun k : ℕ ↦ h (β ^ k)) Filter.atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2
    simpa [h, zero_mul] using hpow.mul_const M
  have hlimsup : seqLimsup ν ≤ 0 := seqLimsup_le_zero_of_tendsto hν_le htend
  have hω : h ∈ omegaUnitSet := mem_omegaUnitSet_iff.mpr
    ⟨(continuous_id.mul continuous_const).continuousOn,
      fun s₁ _ s₂ _ hlt ↦ mul_lt_mul_of_pos_right hlt hM_pos⟩
  have hpair : (h, β) ∈ gammaPairs ν := mem_gammaPairs_iff.mpr ⟨hω, hβ, hν_le⟩
  refine ⟨hmain, hν_bdd, hlimsup, hpair, fun hpos ↦ ?_⟩
  obtain ⟨k, x, hx, hφpos⟩ := holdsPositivityAssum_iff.mp hpos
  have hνk_pos : 0 < ν k := by
    dsimp [ν]
    rw [dpcpStepVal_apply]
    exact hφpos.trans_le (le_csSup (hfin_k k) ⟨x, hx, rfl⟩)
  have h0_eq : h 0 = 0 := by simp [h]
  have hk_res : k ∈ residualRanks ν h := mem_residualRanks_iff.mpr (by rw [h0_eq]; exact hνk_pos)
  have hk_lim : k ∈ strictLimsupRanks ν :=
    mem_strictLimsupRanks_iff.mpr (hlimsup.trans_lt (EReal.coe_pos.mpr hνk_pos))
  exact ⟨⟨k, hk_lim⟩, isUsefulPair_iff.mpr ⟨hpair, ⟨k, hk_res⟩⟩⟩

/-- Unconditional direct Lyapunov construction (`\label{directlyap}` without ruling out
$T|_{D} \equiv 0$): constructs $h(s) = s\,\overline{V_{X^{\mathrm{in}}}}$ in $\Omega([0,1])$,
establishes $\limsup_{n\to\infty} \nu_n \le 0$, proves $(h, \beta) \in \Gamma(\nu)$ for every
$\beta \in (0, 1)$ with $N_T^D(V) \le \beta$ (and guarantees such a $\beta$ exists), and
establishes usefulness under the positivity assumption. -/
theorem directLyapunov_unconditional
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D) (hφ_le : ∀ x ∈ D, φ x ≤ V x) :
    HoldsMainAssum X_in T φ ∧
      dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (fun s ↦ s * stateSupOn V X_in) ∈ gammaFuns (dpcpStepVal X_in T φ) ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, posDefRatioOp T D V ≤ ENNReal.ofReal β →
        ((fun s ↦ s * stateSupOn V X_in), β) ∈ gammaPairs (dpcpStepVal X_in T φ)) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulFun (dpcpStepVal X_in T φ) (fun s ↦ s * stateSupOn V X_in)) := by
  obtain ⟨β₀, hβ₀, hβ₀_ge⟩ := exists_beta_ge_ratio hV
  obtain ⟨hmain, hbdd, hlim, hpair₀, hpos₀⟩ :=
    directLyapunov_core hX_ne hX_bdd hX_ne0 hV hX_sub hφ_le hβ₀ hβ₀_ge
  have hfun : (fun s ↦ s * stateSupOn V X_in) ∈ gammaFuns (dpcpStepVal X_in T φ) :=
    mem_gammaFuns_iff.mpr ⟨β₀, hβ₀, hpair₀⟩
  refine ⟨hmain, hbdd, hlim, hfun, fun β hβ hβ_ge ↦ ?_, fun hpos ↦ ?_⟩
  · exact (directLyapunov_core hX_ne hX_bdd hX_ne0 hV hX_sub hφ_le hβ hβ_ge).2.2.2.1
  · obtain ⟨hstrict, huse⟩ := hpos₀ hpos
    exact ⟨hstrict, isUsefulFun_iff.mpr ⟨hfun, (isUsefulPair_iff.mp huse).2⟩⟩

/-- Direct Lyapunov construction: when $T$ does not vanish identically
on $D$, $h(s) = s\,\overline{V_{X^{\mathrm{in}}}} \in \Gamma_{\mathrm{fun}}(\nu)$ and
$N_T^D(V) \in \Gamma_{\mathrm{sc}}(\nu, h)$, with $\limsup_{n\to\infty} \nu_n \le 0$, and under
positivity both $\mathrm{R}_\nu^s \neq \emptyset$ and $(h, N_T^D(V))$ is useful for $\nu$. -/
theorem directLyapunov
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D) (hφ_le : ∀ x ∈ D, φ x ≤ V x)
    (hT_nontriv : ∃ x ∈ D, T x ≠ 0) :
    HoldsMainAssum X_in T φ ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (fun s ↦ s * stateSupOn V X_in) ∈ gammaFuns (dpcpStepVal X_in T φ) ∧
      (posDefRatioOp T D V).toReal ∈
        gammaScales (dpcpStepVal X_in T φ) (fun s ↦ s * stateSupOn V X_in) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulPair (dpcpStepVal X_in T φ) (fun s ↦ s * stateSupOn V X_in)
            (posDefRatioOp T D V).toReal) := by
  have hr_mem := hV.posDefRatioOp_toReal_mem_Ioo hT_nontriv
  have hr_eq : posDefRatioOp T D V ≤ ENNReal.ofReal (posDefRatioOp T D V).toReal :=
    (ENNReal.ofReal_toReal hV.posDefRatioOp_lt_one.ne_top).symm.le
  obtain ⟨hmain, _, hlim, hpair, hpos⟩ :=
    directLyapunov_core hX_ne hX_bdd hX_ne0 hV hX_sub hφ_le hr_mem hr_eq
  have hfun : (fun s ↦ s * stateSupOn V X_in) ∈ gammaFuns (dpcpStepVal X_in T φ) :=
    mem_gammaFuns_iff.mpr ⟨_, hr_mem, hpair⟩
  have hsc : (posDefRatioOp T D V).toReal ∈
      gammaScales (dpcpStepVal X_in T φ) (fun s ↦ s * stateSupOn V X_in) :=
    mem_gammaScales_iff.mpr hpair
  exact ⟨hmain, hlim, hfun, hsc, hpos⟩

/-- $\mathcal{KL}$ bridge for the direct Lyapunov construction: when $T$ does not vanish
identically on $D$, $\gamma(s, t) = s \exp(t \ln N_T^D(V))$ belongs to `IsPaperClassKL`,
$V \in \mathrm{Fin}(X^{\mathrm{in}})$ with $\overline{V_{X^{\mathrm{in}}}} > 0$, and
$\varphi(T^{[k]}(x)) \le \gamma(V(x), k)$ for all $x \in X^{\mathrm{in}}$ and $k \in
\mathbb{N}$. -/
theorem directLyapunov_isPaperClassKL_bridge
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D) (hφ_le : ∀ x ∈ D, φ x ≤ V x)
    (hT_nontriv : ∃ x ∈ D, T x ≠ 0) :
    let r : ℝ := (posDefRatioOp T D V).toReal
    let γ : ℝ → ℝ → ℝ := fun s t ↦ s * Real.exp (t * Real.log r)
    IsPaperClassKL γ ∧ V ∈ finSet X_in ∧ 0 < stateSupOn V X_in ∧
      (∀ x ∈ D, 0 ≤ V x) ∧
      ∀ x ∈ X_in, ∀ k : ℕ, φ (T^[k] x) ≤ γ (V x) k := by
  intro r γ
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := hV.posDefRatioOp_toReal_mem_Ioo hT_nontriv
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_mem.1 hr_mem.2
  have hKL : IsPaperClassKL γ := by
    refine isPaperClassKL_iff.mpr ⟨fun t _ ↦ ?_, fun s hs ↦ ?_⟩
    · have hc : 0 < Real.exp (t * Real.log r) := Real.exp_pos _
      convert ODE.isClassK_mul_left hc using 1
      ext s
      dsimp [γ]
      ring
    · have hL :=
        (IsPaperClassL.of_ode (ODE.isClassL_exp_neg (neg_pos.mpr hlog_neg))).const_mul hs
      simpa [γ, neg_mul, mul_comm] using hL
  refine ⟨hKL, hV.mem_finSet hX_sub hX_ne hX_bdd, hV.stateSupOn_pos hX_sub hX_ne hX_bdd hX_ne0,
    fun x hx ↦ hV.nonneg hx, fun x hx k ↦ ?_⟩
  have hTkxD : T^[k] x ∈ D := hV.iterate_mem (hX_sub hx) k
  have hexp : Real.exp ((k : ℝ) * Real.log r) = r ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log hr_mem.1]
  calc φ (T^[k] x) ≤ V (T^[k] x) := hφ_le (T^[k] x) hTkxD
    _ ≤ r ^ k * V x := hV.iterate_apply_le_posDefRatioOp k (hX_sub hx)
    _ = γ (V x) k := by dsimp [γ]; rw [hexp, mul_comm]

private lemma continuousLyapunov_core
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D)
    {a_V : EReal} (α_V α : ℝ → ℝ)
    (hαV : ODE.IsClassKOn α_V a_V)
    (hαV_le : ∀ x ∈ D, (‖x‖ : EReal) < a_V ∧ α_V ‖x‖ ≤ V x)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V X_in < α_V s₀)
    (hα : ODE.IsClassKInf α) (hφ_le : ∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hβ_ge : posDefRatioOp T D V ≤ ENNReal.ofReal β) :
    HoldsMainAssum X_in T φ ∧
      dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      ((fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))), β) ∈
        gammaPairs (dpcpStepVal X_in T φ) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulPair (dpcpStepVal X_in T φ)
            (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))) β) := by
  let M : ℝ := stateSupOn V X_in
  let h : ℝ → ℝ := fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * M))
  let ν : ℕ → ℝ := dpcpStepVal X_in T φ
  have hM_pos : 0 < M := hV.stateSupOn_pos hX_sub hX_ne hX_bdd hX_ne0
  have hV_bdd : BddAbove (V '' X_in) := hV.bddAbove_image hX_sub hX_ne hX_bdd
  obtain ⟨s₀, hs₀_pos, hs₀_dom, hs₀_gt⟩ := hs₀
  have hs₀_mem : s₀ ∈ ODE.classKInterval a_V := ⟨hs₀_pos.le, hs₀_dom⟩
  have hinv_cont := Dynamics.continuousOn_invClassKOn hαV hs₀_mem
  have hinv_mono := Dynamics.strictMonoOn_invClassKOn hαV hs₀_mem
  have hinv_zero := Dynamics.invClassKOn_zero hαV
  have hα_K : ODE.IsClassK α := hα.isClassK
  have hmul_maps : Set.MapsTo (fun s : ℝ ↦ s * M) (Set.Icc 0 1) (Set.Icc 0 (α_V s₀)) :=
    fun s hs ↦ ⟨mul_nonneg hs.1 hM_pos.le,
      (mul_le_of_le_one_left hM_pos.le hs.2).trans hs₀_gt.le⟩
  have hinv_maps : Set.MapsTo (fun s : ℝ ↦ Dynamics.invClassKOn α_V a_V (s * M))
      (Set.Icc 0 1) (Set.Ici 0) := fun s hs ↦
    (Dynamics.invClassKOn_mem_classKInterval hαV hs₀_mem (hmul_maps hs).1 (hmul_maps hs).2).1
  have hω_cont : ContinuousOn h (Set.Icc 0 1) :=
    hα_K.continuousOn.comp
      (hinv_cont.comp (continuousOn_id.mul continuousOn_const) hmul_maps) hinv_maps
  have hω_mono : StrictMonoOn h (Set.Icc 0 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    have hmul_lt : s₁ * M < s₂ * M := mul_lt_mul_of_pos_right hlt hM_pos
    have hinv_lt : Dynamics.invClassKOn α_V a_V (s₁ * M) <
        Dynamics.invClassKOn α_V a_V (s₂ * M) :=
      hinv_mono (hmul_maps hs₁) (hmul_maps hs₂) hmul_lt
    exact hα_K.strictMonoOn (hinv_maps hs₁) (hinv_maps hs₂) hinv_lt
  have hω : h ∈ omegaUnitSet := mem_omegaUnitSet_iff.mpr ⟨hω_cont, hω_mono⟩
  have hr_le : (posDefRatioOp T D V).toReal ≤ β := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hβ_ge
    rwa [ENNReal.toReal_ofReal hβ.1.le] at hto
  have hstep_bound : ∀ k : ℕ, ∀ x ∈ X_in, φ (T^[k] x) ≤ h (β ^ k) := fun k x hx ↦ by
    have hTkxD : T^[k] x ∈ D := hV.iterate_mem (hX_sub hx) k
    have hVx_nn : 0 ≤ V x := hV.nonneg (hX_sub hx)
    have hVx_le : V x ≤ M := by
      rw [show M = stateSupOn V X_in from rfl, stateSupOn_apply]
      exact le_csSup hV_bdd ⟨x, hx, rfl⟩
    have hpow_le : (posDefRatioOp T D V).toReal ^ k ≤ β ^ k :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hr_le k
    have hpow_mem : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩
    have hVTkx_le : V (T^[k] x) ≤ β ^ k * M := by
      calc V (T^[k] x) ≤ (posDefRatioOp T D V).toReal ^ k * V x :=
            hV.iterate_apply_le_posDefRatioOp k (hX_sub hx)
        _ ≤ β ^ k * V x := mul_le_mul_of_nonneg_right hpow_le hVx_nn
        _ ≤ β ^ k * M := mul_le_mul_of_nonneg_left hVx_le hpow_mem.1
    obtain ⟨hdom_Tkx, hαV_Tkx⟩ := hαV_le (T^[k] x) hTkxD
    have hnorm_le : ‖T^[k] x‖ ≤ Dynamics.invClassKOn α_V a_V (β ^ k * M) :=
      Dynamics.le_invClassKOn_of_le hαV ⟨norm_nonneg _, hdom_Tkx⟩ hs₀_mem
        (hαV_Tkx.trans hVTkx_le) (hmul_maps hpow_mem).2
    have hα_le : α ‖T^[k] x‖ ≤ h (β ^ k) :=
      hα_K.monotoneOn (norm_nonneg _) (hinv_maps hpow_mem) hnorm_le
    exact (hφ_le (T^[k] x)).trans hα_le
  have hfin_k : ∀ k : ℕ, BddAbove ((φ ∘ T^[k]) '' X_in) := fun k ↦
    ⟨h (β ^ k), fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hstep_bound k x hx⟩
  have hmain : HoldsMainAssum X_in T φ := holdsMainAssum_iff.mpr ⟨hX_ne, hfin_k⟩
  have hν_le : ∀ k : ℕ, ν k ≤ h (β ^ k) := fun k ↦ by
    dsimp [ν]
    rw [dpcpStepVal_apply]
    exact csSup_le (hX_ne.image _) fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hstep_bound k x hx
  have hν_bdd : ν ∈ bddAboveSeqSet := by
    rw [mem_bddAboveSeqSet_iff]
    refine ⟨h 1, fun _ hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hy
    have hpow_mem : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩
    exact (hν_le k).trans (hω_mono.monotoneOn hpow_mem ⟨zero_le_one, le_rfl⟩ hpow_mem.2)
  have h0_eq : h 0 = 0 := by simp [h, hinv_zero, hα_K.map_zero]
  have htend : Filter.Tendsto (fun k : ℕ ↦ h (β ^ k)) Filter.atTop (𝓝 0) := by
    have hpow_within : Filter.Tendsto (fun k : ℕ ↦ β ^ k) Filter.atTop (𝓝[Set.Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2)
        (Filter.Eventually.of_forall fun k ↦ ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩)
    have hcont0 := (hω_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rw [h0_eq] at hcont0
    exact hcont0.comp hpow_within
  have hlimsup : seqLimsup ν ≤ 0 := seqLimsup_le_zero_of_tendsto hν_le htend
  have hpair : (h, β) ∈ gammaPairs ν := mem_gammaPairs_iff.mpr ⟨hω, hβ, hν_le⟩
  refine ⟨hmain, hν_bdd, hlimsup, hpair, fun hpos ↦ ?_⟩
  obtain ⟨k, x, hx, hφpos⟩ := holdsPositivityAssum_iff.mp hpos
  have hνk_pos : 0 < ν k := by
    dsimp [ν]
    rw [dpcpStepVal_apply]
    exact hφpos.trans_le (le_csSup (hfin_k k) ⟨x, hx, rfl⟩)
  have hk_res : k ∈ residualRanks ν h := mem_residualRanks_iff.mpr (by rw [h0_eq]; exact hνk_pos)
  have hk_lim : k ∈ strictLimsupRanks ν :=
    mem_strictLimsupRanks_iff.mpr (hlimsup.trans_lt (EReal.coe_pos.mpr hνk_pos))
  exact ⟨⟨k, hk_lim⟩, isUsefulPair_iff.mpr ⟨hpair, ⟨k, hk_res⟩⟩⟩

/-- Unconditional continuous Lyapunov construction (`\label{lyapunovversion}` without ruling
out $T|_D \equiv 0$): for $h(s) = \alpha(\alpha_V^{-1}(s\,\overline{V_{X^{\mathrm{in}}}}))$,
establishes $h \in \Omega([0,1])$, $\limsup_{n\to\infty} \nu_n \le 0$, and $(h, \beta) \in
\Gamma(\nu)$ for every $\beta \in (0, 1)$ with $N_T^D(V) \le \beta$ (and such $\beta$
exists), together with usefulness under positivity. -/
theorem continuousLyapunov_unconditional
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    {a_V : EReal} {α_V α : ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D)
    (hαV : ODE.IsClassKOn α_V a_V)
    (hαV_le : ∀ x ∈ D, (‖x‖ : EReal) < a_V ∧ α_V ‖x‖ ≤ V x)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V X_in < α_V s₀)
    (hα : ODE.IsClassKInf α) (hφ_le : ∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖) :
    HoldsMainAssum X_in T φ ∧
      dpcpStepVal X_in T φ ∈ bddAboveSeqSet ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))) ∈
        gammaFuns (dpcpStepVal X_in T φ) ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, posDefRatioOp T D V ≤ ENNReal.ofReal β →
        ((fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))), β) ∈
          gammaPairs (dpcpStepVal X_in T φ)) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulFun (dpcpStepVal X_in T φ)
            (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in)))) := by
  obtain ⟨β₀, hβ₀, hβ₀_ge⟩ := exists_beta_ge_ratio hV
  obtain ⟨hmain, hbdd, hlim, hpair₀, hpos₀⟩ :=
    continuousLyapunov_core
      hX_ne hX_bdd hX_ne0 hV hX_sub α_V α hαV hαV_le hs₀ hα hφ_le hβ₀ hβ₀_ge
  have hfun : (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))) ∈
      gammaFuns (dpcpStepVal X_in T φ) :=
    mem_gammaFuns_iff.mpr ⟨β₀, hβ₀, hpair₀⟩
  refine ⟨hmain, hbdd, hlim, hfun, fun β hβ hβ_ge ↦ ?_, fun hpos ↦ ?_⟩
  · exact (continuousLyapunov_core
      hX_ne hX_bdd hX_ne0 hV hX_sub α_V α hαV hαV_le hs₀ hα hφ_le hβ hβ_ge).2.2.2.1
  · obtain ⟨hstrict, huse⟩ := hpos₀ hpos
    exact ⟨hstrict, isUsefulFun_iff.mpr ⟨hfun, (isUsefulPair_iff.mp huse).2⟩⟩

/-- Continuous Lyapunov construction: when $T$ does not vanish
identically on $D$, $(h, N_T^D(V)) \in \Gamma(\nu)$ for
$h(s) = \alpha(\alpha_V^{-1}(s\,\overline{V_{X^{\mathrm{in}}}}))$, $\limsup_{n\to\infty}\nu_n
\le 0$, and under positivity $h$ is useful for $\nu$. -/
theorem continuousLyapunov
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    {a_V : EReal} {α_V α : ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D)
    (hαV : ODE.IsClassKOn α_V a_V)
    (hαV_le : ∀ x ∈ D, (‖x‖ : EReal) < a_V ∧ α_V ‖x‖ ≤ V x)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V X_in < α_V s₀)
    (hα : ODE.IsClassKInf α) (hφ_le : ∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖)
    (hT_nontriv : ∃ x ∈ D, T x ≠ 0) :
    HoldsMainAssum X_in T φ ∧
      seqLimsup (dpcpStepVal X_in T φ) ≤ 0 ∧
      ((fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))),
        (posDefRatioOp T D V).toReal) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
      (HoldsPositivityAssum X_in T φ →
        (strictLimsupRanks (dpcpStepVal X_in T φ)).Nonempty ∧
          IsUsefulPair (dpcpStepVal X_in T φ)
            (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in)))
            (posDefRatioOp T D V).toReal) := by
  have hr_mem := hV.posDefRatioOp_toReal_mem_Ioo hT_nontriv
  have hr_eq : posDefRatioOp T D V ≤ ENNReal.ofReal (posDefRatioOp T D V).toReal :=
    (ENNReal.ofReal_toReal hV.posDefRatioOp_lt_one.ne_top).symm.le
  obtain ⟨hmain, _, hlim, hpair, hpos⟩ :=
    continuousLyapunov_core
      hX_ne hX_bdd hX_ne0 hV hX_sub α_V α hαV hαV_le hs₀ hα hφ_le hr_mem hr_eq
  exact ⟨hmain, hlim, hpair, hpos⟩

/-- Existence of a dominating $\mathcal{K}_\infty$ envelope $\alpha$ from continuity of $\varphi$
with $\varphi(0) = 0$, instantiating the continuous Lyapunov construction. -/
theorem exists_continuousLyapunov_of_continuous
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    {a_V : EReal} {α_V : ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hX_bdd : Bornology.IsBounded X_in) (hX_ne0 : X_in ≠ {0})
    (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0)
    (hV : IsLocalLyapunov T D V) (hX_sub : X_in ⊆ D)
    (hαV : ODE.IsClassKOn α_V a_V)
    (hαV_le : ∀ x ∈ D, (‖x‖ : EReal) < a_V ∧ α_V ‖x‖ ≤ V x)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V X_in < α_V s₀)
    (hT_nontriv : ∃ x ∈ D, T x ≠ 0) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ (∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖) ∧
      ((fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in))),
        (posDefRatioOp T D V).toReal) ∈ gammaPairs (dpcpStepVal X_in T φ) ∧
      (HoldsPositivityAssum X_in T φ →
        IsUsefulPair (dpcpStepVal X_in T φ)
          (fun s ↦ α (Dynamics.invClassKOn α_V a_V (s * stateSupOn V X_in)))
          (posDefRatioOp T D V).toReal) := by
  let φ_bar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max ‖x‖ (φ x)
  have hφ_bar_cont : Continuous φ_bar := continuous_norm.max hφ_cont
  have hφ_bar_pd : Dynamics.IsPosDefOn Set.univ φ_bar := by
    refine Dynamics.isPosDefOn_iff.mpr
      ⟨trivial, fun x _ ↦ (norm_nonneg x).trans (le_max_left _ _), fun x _ ↦ ⟨fun h0 ↦ ?_,
        fun hx0 ↦ by rw [hx0]; simp [φ_bar, hφ0]⟩⟩
    have hnorm0 : ‖x‖ ≤ 0 := (le_max_left ‖x‖ (φ x)).trans h0.le
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg x))
  have hφ_bar_coercive :
      Filter.Tendsto φ_bar (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x ↦ le_max_left ‖x‖ (φ x)) tendsto_norm_cobounded_atTop
  obtain ⟨_, α, _, hα, hsand⟩ :=
    Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ hφ_bar_pd hφ_bar_cont hφ_bar_coercive
  have hφ_ub : ∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖ := fun x ↦
    (le_max_right ‖x‖ (φ x)).trans (hsand x).2
  obtain ⟨_, _, hpair, hpos⟩ := continuousLyapunov hX_ne hX_bdd hX_ne0 hV hX_sub
    hαV hαV_le hs₀ hα hφ_ub hT_nontriv
  exact ⟨α, hα, hφ_ub, hpair, fun hp ↦ (hpos hp).2⟩

/-- Reduction from the continuous Lyapunov hypotheses under the stronger global-domain bound
$\alpha_V(s_0) > \overline{V_D}$ to the direct Lyapunov condition
$\tilde{\varphi}(x) = \alpha_V(\alpha^{-1}(\max\{\varphi(x), 0\})) \le V(x)$ on $D$, recovering
the envelope bound of the continuous Lyapunov construction. -/
theorem continuousLyapunov_strong_dom_bridge
    {X_in D : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ V : EuclideanSpace ℝ (Fin d) → ℝ}
    {a_V : EReal} {α_V α : ℝ → ℝ}
    (hX_ne : X_in.Nonempty) (hX_sub : X_in ⊆ D)
    (hD_bdd : BddAbove (V '' D))
    (hV : IsLocalLyapunov T D V)
    (hαV : ODE.IsClassKOn α_V a_V)
    (hαV_le : ∀ x ∈ D, (‖x‖ : EReal) < a_V ∧ α_V ‖x‖ ≤ V x)
    (hα : ODE.IsClassKInf α) (hφ_le : ∀ x : EuclideanSpace ℝ (Fin d), φ x ≤ α ‖x‖)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V D < α_V s₀) :
    let φ_tilde : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ α_V (Dynamics.invClassKInf α hα (max (φ x) 0))
    (∀ x ∈ D, φ_tilde x ≤ V x) ∧
      (∃ s₀ : ℝ, 0 < s₀ ∧ (s₀ : EReal) < a_V ∧ stateSupOn V X_in < α_V s₀) ∧
      (∀ k : ℕ, ∀ x ∈ X_in, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        φ_tilde (T^[k] x) ≤ r ^ k * stateSupOn V X_in →
          φ (T^[k] x) ≤ α (Dynamics.invClassKOn α_V a_V (r ^ k * stateSupOn V X_in))) := by
  intro φ_tilde
  have htilde_le : ∀ x ∈ D, φ_tilde x ≤ V x := fun x hx ↦ by
    obtain ⟨hxa, hαVx⟩ := hαV_le x hx
    have hmax_nn : 0 ≤ max (φ x) 0 := le_max_right _ _
    have hmax_le : max (φ x) 0 ≤ α ‖x‖ := max_le (hφ_le x) (hα.isClassK.nonneg (norm_nonneg x))
    have hinv_nn : 0 ≤ Dynamics.invClassKInf α hα (max (φ x) 0) :=
      Dynamics.invClassKInf_mem_Ici hα hmax_nn
    have hinv_le : Dynamics.invClassKInf α hα (max (φ x) 0) ≤ ‖x‖ := by
      rw [← Dynamics.invClassKInf_apply hα (norm_nonneg x)]
      exact (Dynamics.invClassKInf_strictMonoOn hα).monotoneOn hmax_nn
        (hα.isClassK.nonneg (norm_nonneg x)) hmax_le
    have hinv_dom : (Dynamics.invClassKInf α hα (max (φ x) 0) : EReal) < a_V :=
      (EReal.coe_le_coe_iff.mpr hinv_le).trans_lt hxa
    have hmono := hαV.monotoneOn ⟨hinv_nn, hinv_dom⟩ ⟨norm_nonneg x, hxa⟩ hinv_le
    exact hmono.trans hαVx
  have hsup_le : stateSupOn V X_in ≤ stateSupOn V D := by
    rw [stateSupOn_apply, stateSupOn_apply]
    exact csSup_le_csSup hD_bdd (hX_ne.image V) (Set.image_mono hX_sub)
  obtain ⟨s₀, hs₀_pos, hs₀_dom, hs₀_gt⟩ := hs₀
  have hs₀_mem : s₀ ∈ ODE.classKInterval a_V := ⟨hs₀_pos.le, hs₀_dom⟩
  have hs₀_X : stateSupOn V X_in < α_V s₀ := hsup_le.trans_lt hs₀_gt
  refine ⟨htilde_le, ⟨s₀, hs₀_pos, hs₀_dom, hs₀_X⟩, fun k x hx r hr hbound ↦ ?_⟩
  have hM_nn : 0 ≤ stateSupOn V X_in := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    have hbdd_X : BddAbove (V '' X_in) := hD_bdd.mono (Set.image_mono hX_sub)
    exact (hV.nonneg (hX_sub hx₀)).trans (by
      rw [stateSupOn_apply]
      exact le_csSup hbdd_X ⟨x₀, hx₀, rfl⟩)
  have hpow_nn : 0 ≤ r ^ k := pow_nonneg hr.1 k
  have hpow_one : r ^ k ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hrM_nn : 0 ≤ r ^ k * stateSupOn V X_in := mul_nonneg hpow_nn hM_nn
  have hrM_le : r ^ k * stateSupOn V X_in ≤ α_V s₀ :=
    (mul_le_of_le_one_left hM_nn hpow_one).trans hs₀_X.le
  have hpinv_nn : 0 ≤ Dynamics.invClassKOn α_V a_V (r ^ k * stateSupOn V X_in) :=
    (Dynamics.invClassKOn_mem_classKInterval hαV hs₀_mem hrM_nn hrM_le).1
  have hmax_nn : 0 ≤ max (φ (T^[k] x)) 0 := le_max_right _ _
  have hd_inv_nn : 0 ≤ Dynamics.invClassKInf α hα (max (φ (T^[k] x)) 0) :=
    Dynamics.invClassKInf_mem_Ici hα hmax_nn
  have hTkxD : T^[k] x ∈ D := hV.iterate_mem (hX_sub hx) k
  have hd_inv_le_norm : Dynamics.invClassKInf α hα (max (φ (T^[k] x)) 0) ≤ ‖T^[k] x‖ := by
    rw [← Dynamics.invClassKInf_apply hα (norm_nonneg _)]
    exact (Dynamics.invClassKInf_strictMonoOn hα).monotoneOn hmax_nn
      (hα.isClassK.nonneg (norm_nonneg _))
      (max_le (hφ_le _) (hα.isClassK.nonneg (norm_nonneg _)))
  have hd_inv_dom : (Dynamics.invClassKInf α hα (max (φ (T^[k] x)) 0) : EReal) < a_V :=
    (EReal.coe_le_coe_iff.mpr hd_inv_le_norm).trans_lt (hαV_le (T^[k] x) hTkxD).1
  have hd_le_pinv : Dynamics.invClassKInf α hα (max (φ (T^[k] x)) 0) ≤
      Dynamics.invClassKOn α_V a_V (r ^ k * stateSupOn V X_in) :=
    Dynamics.le_invClassKOn_of_le hαV ⟨hd_inv_nn, hd_inv_dom⟩ hs₀_mem hbound hrM_le
  calc φ (T^[k] x) ≤ max (φ (T^[k] x)) 0 := le_max_left _ _
    _ = α (Dynamics.invClassKInf α hα (max (φ (T^[k] x)) 0)) :=
        (Dynamics.apply_invClassKInf hα hmax_nn).symm
    _ ≤ α (Dynamics.invClassKOn α_V a_V (r ^ k * stateSupOn V X_in)) :=
        hα.isClassK.monotoneOn hd_inv_nn hpinv_nn hd_le_pinv

end LyapunovConstructions

end Papers.arxiv_2509_24689
