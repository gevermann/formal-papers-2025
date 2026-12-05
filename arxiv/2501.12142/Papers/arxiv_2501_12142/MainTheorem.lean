module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxing Du, Xifeng Su, "Anti-integrable
   limits for generalized Frenkel-Kontorova models on almost-periodic media", arXiv:2501.12142v1,
   https://arxiv.org/abs/2501.12142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12142/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2501_12142.InvariantOperators
public import Papers.arxiv_2501_12142.AubryCriterion

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Anti-Integrable Limit Main Theorem

Formalizes Section 3 ("Main theorem and its proof") of Jianxing Du and Xifeng Su, *Anti-integrable
limits for generalized Frenkel-Kontorova models on almost-periodic media* (`arXiv:2501.12142v1`),
under standard Lean axioms:

1. **Anchor configuration and contraction domain**: for any homomorphism
   $\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, `aubryAnchorConfig` selects an anchor
   configuration $a : \mathbb{Z}^s \to O$ within $R$ of $\rho$, and `AubryBallConfig a r` equips
   the closed ball $\overline{B}_r(a) \subseteq \mathcal{C}$ with a complete metric space structure
   induced by `configDist`.
2. **Contraction mapping**: `antiIntegrableMap` sends $u \in \overline{B}_r(a)$ to
   $i \mapsto \varphi_{a_i}(-\lambda^{-1} \Delta(u)_i)$. When $\Delta$ is invariant and
   $K$-Lipschitz on $\overline{B}_{r+R}(\rho)$ and
   $\lambda \ge (K(r+R) + \|\Delta|_{\mathrm{Hom}}(\rho)\|) / (rm)$ with $\lambda > 0$,
   `antiIntegrableMap` maps $\overline{B}_r(a)$ into itself, is a contraction with constant
   $r / (r + R) < 1$, and its fixed points in $\overline{B}_r(a)$ coincide with solutions of
   $(\Delta + \lambda \Psi)u = 0$ in $\overline{B}_r(a)$.
3. **Existence and local uniqueness**: `exists_antiIntegrable_equilibrium` and
   `main_antiIntegrable_theorem` establish existence of an equilibrium $u$ satisfying
   $\sup_i \inf_{z \in O} \|u_i - z\| \le r$ and $d(u, \rho) \le r + R$, uniqueness within
   $\overline{B}_r(a(\rho))$, and uniqueness under $\forall i, \exists x \in O,\, u_i, u'_i \in
   \overline{B}_r(x)$ when the balls $\{\overline{B}_r(z)\}_{z \in O}$ are pairwise disjoint.
4. **Counterexample to unrestricted uniqueness**: `erratum_unrestricted_uniqueness_counterexample`
   constructs an explicit one-dimensional counterexample showing that without pairwise disjointness
   of $\{\overline{B}_r(z)\}_{z \in O}$ (or confinement to $\overline{B}_r(a(\rho))$), two
   distinct equilibria $u \ne u'$ can satisfy $\forall i, \exists x \in O,\, u_i, u'_i \in
   \overline{B}_r(x)$.

## Main declarations

* `Papers.arxiv_2501_12142.aubryAnchorConfig`,
  `Papers.arxiv_2501_12142.aubryAnchorConfig_mem`,
  `Papers.arxiv_2501_12142.configEDist_aubryAnchorConfig_le`
* `Papers.arxiv_2501_12142.AubryBallConfig`,
  `Papers.arxiv_2501_12142.instMetricSpaceAubryBallConfig`,
  `Papers.arxiv_2501_12142.instCompleteSpaceAubryBallConfig`
* `Papers.arxiv_2501_12142.antiIntegrableMap`,
  `Papers.arxiv_2501_12142.antiIntegrableMap_mem_opClosedBall`,
  `Papers.arxiv_2501_12142.antiIntegrableSelfMap`,
  `Papers.arxiv_2501_12142.contractingWith_antiIntegrableSelfMap`,
  `Papers.arxiv_2501_12142.antiIntegrableMap_eq_self_iff`
* `Papers.arxiv_2501_12142.exists_antiIntegrable_equilibrium`,
  `Papers.arxiv_2501_12142.main_antiIntegrable_theorem`
* `Papers.arxiv_2501_12142.triWave`, `Papers.arxiv_2501_12142.erratumSiteMap`,
  `Papers.arxiv_2501_12142.erratumLatticeZeroSet`,
  `Papers.arxiv_2501_12142.erratumInteractionMap`,
  `Papers.arxiv_2501_12142.erratumInteractionOp`,
  `Papers.arxiv_2501_12142.erratumInteractionLipConst`,
  `Papers.arxiv_2501_12142.erratumEquilibriumU`,
  `Papers.arxiv_2501_12142.erratumEquilibriumU'`,
  `Papers.arxiv_2501_12142.erratum_unrestricted_uniqueness_counterexample`

## Source correspondence

Read against Section 3 (`\label{sec:main}`, `anti_integrable_limit5Su.tex`):
* Anchor configuration and contraction domain $\Pi = \{u \mid d(u, a) \le r\}$:
  `aubryAnchorConfig`, `AubryBallConfig`.
* Contraction map $\Phi$ and fixed-point characterization: `antiIntegrableMap`,
  `antiIntegrableSelfMap`, `contractingWith_antiIntegrableSelfMap`,
  `antiIntegrableMap_eq_self_iff`.
* Main existence and local uniqueness theorem:
  `exists_antiIntegrable_equilibrium`, `main_antiIntegrable_theorem`.

## Formalization Notes

* In the proof of `\label{thm:main}`, the contraction map is written with $+\Delta(u)_i / \lambda$
  in place of $-\Delta(u)_i / \lambda$ (and $\psi(u_i) = \Delta(u)_i / \lambda$ is claimed to
  imply $(\Delta + \lambda \Psi)u = 0$). Using $-\Delta(u)_i / \lambda$ in `antiIntegrableMap`
  restores exact equivalence between fixed points in $\Pi$ and solutions of
  $(\Delta + \lambda \Psi)u = 0$.
* In `\label{thm:main}`, the uniqueness clause claims that if $(\Delta + \lambda \Psi)u' = 0$ and
  for every $i \in \mathbb{Z}^s$ there exists $x \in O$ with $u_i, u'_i \in \overline{B}_r(x)$,
  then $u = u'$, deducing $u, u' \in \Pi$ from that pointwise condition. When the closed balls
  $\{\overline{B}_r(z)\}_{z \in O}$ are not pairwise disjoint, $u_i$ may belong to
  $\overline{B}_r(x)$ for a center $x \in O \setminus \{a_i\}$, allowing a second equilibrium
  $u' \ne u$ to share $\overline{B}_r(x)$ at every site while lying outside $\Pi$. Adding pairwise
  disjointness of $\{\overline{B}_r(z)\}_{z \in O}$ (or restricting $u'$ to $\Pi$) repairs the
  uniqueness claim, and `erratum_unrestricted_uniqueness_counterexample` refutes the unrestricted
  statement.
-/

@[expose] public section

namespace Papers.arxiv_2501_12142

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Anchor Configuration and Contraction Domain -/

section ContractionDomain

/-- Anchor configuration $a : \mathbb{Z}^s \to O$ associated with a homomorphism
$\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$, selecting for each site $i \in \mathbb{Z}^s$
a point $a_i \in O \cap B_R(\rho_i)$ via relative density of $O$. -/
noncomputable def aubryAnchorConfig {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) : Config s d :=
  fun i ↦ (hψ.relatively_dense (ρ i)).choose

/-- Definitional unfolding of `aubryAnchorConfig`. -/
theorem aubryAnchorConfig_def {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) :
    aubryAnchorConfig hψ ρ = fun i ↦ (hψ.relatively_dense (ρ i)).choose :=
  rfl

/-- Every coordinate of `aubryAnchorConfig hψ ρ` belongs to the zero set $O$. -/
theorem aubryAnchorConfig_mem {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) (i : LatticeSite s) :
    aubryAnchorConfig hψ ρ i ∈ O :=
  (hψ.relatively_dense (ρ i)).choose_spec.1

/-- The anchor configuration lies within extended supremum distance $R$ of $\rho$. -/
theorem configEDist_aubryAnchorConfig_le {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) :
    configEDist (aubryAnchorConfig hψ ρ) (⇑ρ) ≤ ENNReal.ofReal R := by
  refine (configEDist_le_ofReal_iff hψ.R_pos.le).mpr fun i ↦ ?_
  have hball : aubryAnchorConfig hψ ρ i ∈ Metric.ball (ρ i) R :=
    (hψ.relatively_dense (ρ i)).choose_spec.2
  rw [Metric.mem_ball, dist_eq_norm] at hball
  exact hball.le

/-- Membership of `aubryAnchorConfig hψ ρ` in `opClosedBall (⇑ρ) R`. -/
theorem aubryAnchorConfig_mem_opClosedBall {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) :
    aubryAnchorConfig hψ ρ ∈ opClosedBall (⇑ρ) R :=
  configEDist_aubryAnchorConfig_le hψ ρ

/-- Closed ball $\Pi = \{u \in \mathcal{C} \mid d(u, a) \le r\}$ around a configuration
$a \in \mathcal{C}$, equipped with the restricted supremum metric. -/
@[ext]
structure AubryBallConfig {s d : ℕ} (a : Config s d) (r : ℝ) where
  /-- Underlying configuration in $\mathcal{C}$. -/
  val : Config s d
  /-- Membership witness $d(\mathrm{val}, a) \le r$. -/
  mem : val ∈ opClosedBall a r

/-- Metric space structure on `AubryBallConfig a r` induced by `configDist`. -/
noncomputable instance instMetricSpaceAubryBallConfig {s d : ℕ} (a : Config s d) (r : ℝ) :
    MetricSpace (AubryBallConfig a r) where
  dist u v := configDist u.val v.val
  dist_self u := by simp [configDist_def]
  dist_comm u v := by simp [configDist_def, configEDist_comm]
  dist_triangle u v w := by
    have huv : configEDist u.val v.val ≠ ⊤ :=
      configEDist_ne_top_of_mem_opClosedBall u.mem v.mem
    have hvw : configEDist v.val w.val ≠ ⊤ :=
      configEDist_ne_top_of_mem_opClosedBall v.mem w.mem
    rw [configDist_def, configDist_def, configDist_def, ← ENNReal.toReal_add huv hvw]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huv, hvw⟩)
      (configEDist_triangle u.val v.val w.val)
  edist u v := configEDist u.val v.val
  edist_dist u v := by
    have huv : configEDist u.val v.val ≠ ⊤ :=
      configEDist_ne_top_of_mem_opClosedBall u.mem v.mem
    rw [configDist_def, ENNReal.ofReal_toReal huv]
  eq_of_dist_eq_zero {u v} h := by
    have huv : configEDist u.val v.val ≠ ⊤ :=
      configEDist_ne_top_of_mem_opClosedBall u.mem v.mem
    have h0 : configEDist u.val v.val = 0 := by
      rw [← ENNReal.ofReal_toReal huv, ← configDist_def, h, ENNReal.ofReal_zero]
    ext1
    exact configEDist_eq_zero.mp h0

/-- Distance on `AubryBallConfig` agrees with `configDist` on underlying configurations. -/
@[simp, grind =]
theorem aubryBallConfig_dist_eq {s d : ℕ} {a : Config s d} {r : ℝ}
    (u v : AubryBallConfig a r) :
    dist u v = configDist u.val v.val :=
  rfl

/-- Extended distance on `AubryBallConfig` agrees with `configEDist` on underlying
configurations. -/
@[simp, grind =]
theorem aubryBallConfig_edist_eq {s d : ℕ} {a : Config s d} {r : ℝ}
    (u v : AubryBallConfig a r) :
    edist u v = configEDist u.val v.val :=
  rfl

private lemma dist_apply_le_aubryBallConfig_dist {s d : ℕ} {a : Config s d} {r : ℝ}
    (u v : AubryBallConfig a r) (i : LatticeSite s) :
    dist (u.val i) (v.val i) ≤ dist u v := by
  have huv : configEDist u.val v.val ≠ ⊤ :=
    configEDist_ne_top_of_mem_opClosedBall u.mem v.mem
  rw [dist_eq_norm, aubryBallConfig_dist_eq]
  exact norm_sub_le_configDist_of_ne_top huv i

/-- Completeness of `AubryBallConfig a r`, deduced from pointwise completeness of
$\mathbb{R}^d$. -/
instance instCompleteSpaceAubryBallConfig {s d : ℕ} (a : Config s d) (r : ℝ) :
    CompleteSpace (AubryBallConfig a r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hpt_cauchy : ∀ i : LatticeSite s, CauchySeq fun n ↦ (f n).val i := by
    intro i
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun m hm n hn ↦ (dist_apply_le_aubryBallConfig_dist (f m) (f n) i).trans_lt
      (hN m hm n hn)⟩
  choose u hu using fun i ↦ cauchySeq_tendsto_of_complete (hpt_cauchy i)
  have hu_mem : u ∈ opClosedBall a r := by
    rw [mem_opClosedBall_iff, configEDist_def]
    refine iSup_le fun i ↦ ?_
    have hed : Tendsto (fun n ↦ edist ((f n).val i) (a i)) atTop (𝓝 (edist (u i) (a i))) :=
      (hu i).edist tendsto_const_nhds
    refine isClosed_Iic.mem_of_tendsto hed (Eventually.of_forall fun n ↦ ?_)
    exact (edist_apply_le_configEDist (f n).val a i).trans (f n).mem
  refine ⟨⟨u, hu_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) hε2
  refine ⟨N, fun m hm ↦ ?_⟩
  have hed_le : configEDist (f m).val u ≤ ENNReal.ofReal (ε / 2) := by
    refine (configEDist_le_ofReal_iff hε2.le).mpr fun i ↦ ?_
    have hnorm_lim : Tendsto (fun n ↦ ‖(f m).val i - (f n).val i‖) atTop
        (𝓝 ‖(f m).val i - u i‖) :=
      (tendsto_const_nhds.sub (hu i)).norm
    refine isClosed_Iic.mem_of_tendsto hnorm_lim
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    exact ((dist_eq_norm ((f m).val i) ((f n).val i) ▸
      dist_apply_le_aubryBallConfig_dist (f m) (f n) i).trans_lt (hN m hm n hn)).le
  have hdist_le : dist (f m) ⟨u, hu_mem⟩ ≤ ε / 2 :=
    configDist_le_of_le hε2.le ((configEDist_le_ofReal_iff hε2.le).mp hed_le)
  exact hdist_le.trans_lt (half_lt_self hε)

end ContractionDomain

/-! ### Anti-Integrable Contraction Mapping -/

section ContractionMap

/-- Contraction operator $\Phi(u)_i = \varphi_{a_i}(-\lambda^{-1} \Delta(u)_i)$ on
`AubryBallConfig (aubryAnchorConfig hψ ρ) r`, where $\varphi_{a_i}$ is the quantitative local
inverse of $\psi$ around $a_i$. -/
noncomputable def antiIntegrableMap {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (Δ : Config s d → Config s d) (ρ : LatticeSite s →+ StateVec d) (lam : ℝ)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) : Config s d :=
  fun i ↦ aubryLocalInv hψ (aubryAnchorConfig_mem hψ ρ i) (-(lam⁻¹ • Δ u.val i))

/-- Definitional unfolding of `antiIntegrableMap`. -/
theorem antiIntegrableMap_def {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (Δ : Config s d → Config s d) (ρ : LatticeSite s →+ StateVec d) (lam : ℝ)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) :
    antiIntegrableMap hψ Δ ρ lam u =
      fun i ↦ aubryLocalInv hψ (aubryAnchorConfig_mem hψ ρ i) (-(lam⁻¹ • Δ u.val i)) :=
  rfl

/-- Pointwise evaluation of `antiIntegrableMap`. -/
@[simp, grind =]
theorem antiIntegrableMap_apply {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    (Δ : Config s d → Config s d) (ρ : LatticeSite s →+ StateVec d) (lam : ℝ)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) (i : LatticeSite s) :
    antiIntegrableMap hψ Δ ρ lam u i =
      aubryLocalInv hψ (aubryAnchorConfig_mem hψ ρ i) (-(lam⁻¹ • Δ u.val i)) :=
  rfl

private lemma mem_opClosedBall_add_of_mem_aubryBall {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {ρ : LatticeSite s →+ StateVec d} (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) :
    u.val ∈ opClosedBall (⇑ρ) (r + R) := by
  have hr_nonneg : 0 ≤ r := hψ.r_pos.le
  have hR_nonneg : 0 ≤ R := hψ.R_pos.le
  have htri : configEDist u.val (⇑ρ) ≤
      configEDist u.val (aubryAnchorConfig hψ ρ) +
        configEDist (aubryAnchorConfig hψ ρ) (⇑ρ) :=
    configEDist_triangle u.val (aubryAnchorConfig hψ ρ) (⇑ρ)
  have hsum : configEDist u.val (aubryAnchorConfig hψ ρ) +
      configEDist (aubryAnchorConfig hψ ρ) (⇑ρ) ≤
      ENNReal.ofReal r + ENNReal.ofReal R :=
    add_le_add u.mem (configEDist_aubryAnchorConfig_le hψ ρ)
  rw [← ENNReal.ofReal_add hr_nonneg hR_nonneg] at hsum
  exact htri.trans hsum

private lemma hom_mem_opClosedBall {s d : ℕ} (ρ : LatticeSite s →+ StateVec d) (R' : ℝ) :
    (⇑ρ : Config s d) ∈ opClosedBall (⇑ρ) R' := by
  rw [mem_opClosedBall_iff, configEDist_self]
  exact bot_le

private lemma neg_inv_smul_op_mem_closedBall {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) (i : LatticeSite s) :
    -(lam⁻¹ • Δ u.val i) ∈ Metric.closedBall 0 (r * m) := by
  have hrR_nonneg : 0 ≤ r + R := (add_pos hψ.r_pos hψ.R_pos).le
  have hu_ball : u.val ∈ opClosedBall (⇑ρ) (r + R) :=
    mem_opClosedBall_add_of_mem_aubryBall hψ u
  have hρ_ball : (⇑ρ : Config s d) ∈ opClosedBall (⇑ρ) (r + R) :=
    hom_mem_opClosedBall ρ (r + R)
  have huρ_ne_top : configEDist u.val (⇑ρ) ≠ ⊤ :=
    configEDist_ne_top_of_mem_opClosedBall hu_ball hρ_ball
  have hdist_le : configDist u.val (⇑ρ) ≤ r + R :=
    configDist_le_of_le hrR_nonneg ((configEDist_le_ofReal_iff hrR_nonneg).mp hu_ball)
  have hdiff_le : ‖Δ u.val i - Δ (⇑ρ) i‖ ≤ K * (r + R) := by
    have h1 := norm_sub_le_mul_configDist_of_isOpLipschitzOn hK hu_ball hρ_ball huρ_ne_top i
    have h2 : K * configDist u.val (⇑ρ) ≤ K * (r + R) :=
      mul_le_mul_of_nonneg_left hdist_le hK.1
    exact h1.trans h2
  have hhom_eq : Δ (⇑ρ) i = invariantOpOnHom Δ ρ := by
    rw [invariantOpOnHom_apply, invariantOp_apply_hom_eq hΔ ρ i]
  have hnorm_Δ : ‖Δ u.val i‖ ≤ K * (r + R) + ‖invariantOpOnHom Δ ρ‖ := by
    calc ‖Δ u.val i‖
        = ‖(Δ u.val i - Δ (⇑ρ) i) + Δ (⇑ρ) i‖ := by rw [sub_add_cancel]
      _ ≤ ‖Δ u.val i - Δ (⇑ρ) i‖ + ‖Δ (⇑ρ) i‖ := norm_add_le _ _
      _ ≤ K * (r + R) + ‖invariantOpOnHom Δ ρ‖ := by
          rw [← hhom_eq]
          gcongr
  have hrm_pos : 0 < r * m := mul_pos hψ.r_pos hψ.m_pos
  have hbound : K * (r + R) + ‖invariantOpOnHom Δ ρ‖ ≤ lam * (r * m) :=
    (div_le_iff₀ hrm_pos).mp hlam
  have hnorm_scaled : ‖-(lam⁻¹ • Δ u.val i)‖ ≤ r * m := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * ‖Δ u.val i‖
        ≤ lam⁻¹ * (lam * (r * m)) :=
          mul_le_mul_of_nonneg_left (hnorm_Δ.trans hbound) (inv_pos.mpr hlam_pos).le
      _ = r * m := by field_simp
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_scaled

/-- Under the anti-integrable parameter bound, `antiIntegrableMap` maps
`opClosedBall (aubryAnchorConfig hψ ρ) r` into itself. -/
theorem antiIntegrableMap_mem_opClosedBall {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) :
    antiIntegrableMap hψ Δ ρ lam u ∈ opClosedBall (aubryAnchorConfig hψ ρ) r := by
  refine (mem_opClosedBall_iff_norm hψ.r_pos.le).mpr fun i ↦ ?_
  have hx : -(lam⁻¹ • Δ u.val i) ∈ Metric.closedBall 0 (r * m) :=
    neg_inv_smul_op_mem_closedBall hψ hΔ hK hlam_pos hlam u i
  have hmem := aubryLocalInv_mem hψ (aubryAnchorConfig_mem hψ ρ i) hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using hmem

/-- Bundled self-mapping of `AubryBallConfig (aubryAnchorConfig hψ ρ) r` induced by
`antiIntegrableMap`. -/
noncomputable def antiIntegrableSelfMap {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam) :
    AubryBallConfig (aubryAnchorConfig hψ ρ) r →
      AubryBallConfig (aubryAnchorConfig hψ ρ) r :=
  fun u ↦ ⟨antiIntegrableMap hψ Δ ρ lam u,
    antiIntegrableMap_mem_opClosedBall hψ hΔ hK hlam_pos hlam u⟩

/-- Underlying configuration of `antiIntegrableSelfMap`. -/
@[simp, grind =]
theorem antiIntegrableSelfMap_val {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) :
    (antiIntegrableSelfMap hψ hΔ hK hlam_pos hlam u).val =
      antiIntegrableMap hψ Δ ρ lam u :=
  rfl

/-- `antiIntegrableSelfMap` is a contraction on `AubryBallConfig (aubryAnchorConfig hψ ρ) r` with
contraction factor $r / (r + R) < 1$. -/
theorem contractingWith_antiIntegrableSelfMap {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam) :
    ContractingWith (r / (r + R)).toNNReal
      (antiIntegrableSelfMap hψ hΔ hK hlam_pos hlam) := by
  have hrR_pos : 0 < r + R := add_pos hψ.r_pos hψ.R_pos
  have hcontr_nonneg : 0 ≤ r / (r + R) := div_nonneg hψ.r_pos.le hrR_pos.le
  have hcontr_lt_one : r / (r + R) < 1 := (div_lt_one hrR_pos).mpr (lt_add_of_pos_right r hψ.R_pos)
  refine ⟨Real.toNNReal_lt_one.mpr hcontr_lt_one,
    LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.coe_toNNReal _ hcontr_nonneg, aubryBallConfig_dist_eq, antiIntegrableSelfMap_val,
    antiIntegrableSelfMap_val]
  have hrm_pos : 0 < r * m := mul_pos hψ.r_pos hψ.m_pos
  have hmlam_pos : 0 < m * lam := mul_pos hψ.m_pos hlam_pos
  have hm_inv : 0 ≤ m⁻¹ := inv_nonneg.mpr hψ.m_pos.le
  have hlam_inv : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hbound : K * (r + R) ≤ lam * (r * m) := by
    have h1 := (div_le_iff₀ hrm_pos).mp hlam
    linarith [norm_nonneg (invariantOpOnHom Δ ρ)]
  have hratio : K / (m * lam) ≤ r / (r + R) := by
    rw [div_le_div_iff₀ hmlam_pos hrR_pos]
    linarith
  have hu_ball : u.val ∈ opClosedBall (⇑ρ) (r + R) :=
    mem_opClosedBall_add_of_mem_aubryBall hψ u
  have hv_ball : v.val ∈ opClosedBall (⇑ρ) (r + R) :=
    mem_opClosedBall_add_of_mem_aubryBall hψ v
  have huv_ne_top : configEDist u.val v.val ≠ ⊤ :=
    configEDist_ne_top_of_mem_opClosedBall u.mem v.mem
  have hdist_nonneg : 0 ≤ dist u v := dist_nonneg
  refine configDist_le_of_le (mul_nonneg hcontr_nonneg hdist_nonneg) fun i ↦ ?_
  have hxu : -(lam⁻¹ • Δ u.val i) ∈ Metric.closedBall 0 (r * m) :=
    neg_inv_smul_op_mem_closedBall hψ hΔ hK hlam_pos hlam u i
  have hxv : -(lam⁻¹ • Δ v.val i) ∈ Metric.closedBall 0 (r * m) :=
    neg_inv_smul_op_mem_closedBall hψ hΔ hK hlam_pos hlam v i
  have hinv_lip := norm_aubryLocalInv_sub_le hψ (aubryAnchorConfig_mem hψ ρ i) hxu hxv
  have hΔ_lip := norm_sub_le_mul_configDist_of_isOpLipschitzOn hK hu_ball hv_ball huv_ne_top i
  have hsub_eq : -(lam⁻¹ • Δ u.val i) - -(lam⁻¹ • Δ v.val i) =
      -(lam⁻¹ • (Δ u.val i - Δ v.val i)) := by
    rw [smul_sub]
    abel
  calc ‖antiIntegrableMap hψ Δ ρ lam u i - antiIntegrableMap hψ Δ ρ lam v i‖
      ≤ m⁻¹ * ‖-(lam⁻¹ • Δ u.val i) - -(lam⁻¹ • Δ v.val i)‖ := hinv_lip
    _ = m⁻¹ * (lam⁻¹ * ‖Δ u.val i - Δ v.val i‖) := by
        rw [hsub_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    _ ≤ m⁻¹ * (lam⁻¹ * (K * configDist u.val v.val)) := by
        gcongr
    _ = (K / (m * lam)) * dist u v := by
        rw [aubryBallConfig_dist_eq]
        ring
    _ ≤ (r / (r + R)) * dist u v := by
        gcongr

/-- Fixed points of `antiIntegrableMap` in `AubryBallConfig (aubryAnchorConfig hψ ρ) r` coincide
with solutions of $(\Delta + \lambda \Psi)u = 0$ in `AubryBallConfig (aubryAnchorConfig hψ ρ) r`. -/
theorem antiIntegrableMap_eq_self_iff {s d : ℕ} {ψ : StateVec d → StateVec d}
    {O : Set (StateVec d)} {R r m K lam : ℝ} (hψ : SatisfiesAubryCriterion ψ O R r m)
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ρ : LatticeSite s →+ StateVec d}
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam)
    (u : AubryBallConfig (aubryAnchorConfig hψ ρ) r) :
    antiIntegrableMap hψ Δ ρ lam u = u.val ↔
      (fun i ↦ Δ u.val i + lam • pointwiseOp ψ u.val i) = 0 := by
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  constructor
  · intro hfix
    funext i
    have hi : aubryLocalInv hψ (aubryAnchorConfig_mem hψ ρ i) (-(lam⁻¹ • Δ u.val i)) = u.val i :=
      congrArg (fun f ↦ f i) hfix
    have hx : -(lam⁻¹ • Δ u.val i) ∈ Metric.closedBall 0 (r * m) :=
      neg_inv_smul_op_mem_closedBall hψ hΔ hK hlam_pos hlam u i
    have hψu : ψ (u.val i) = -(lam⁻¹ • Δ u.val i) := by
      rw [← hi]
      exact apply_aubryLocalInv hψ (aubryAnchorConfig_mem hψ ρ i) hx
    simp only [Pi.zero_apply, pointwiseOp_apply, hψu, smul_neg, smul_smul,
      mul_inv_cancel₀ hlam_ne, one_smul, add_neg_cancel]
  · intro heq
    funext i
    have hi : Δ u.val i + lam • ψ (u.val i) = 0 := by
      simpa [pointwiseOp_apply] using congrArg (fun f ↦ f i) heq
    have hψu : ψ (u.val i) = -(lam⁻¹ • Δ u.val i) := by
      have h1 : lam • ψ (u.val i) = -Δ u.val i := eq_neg_of_add_eq_zero_right hi
      calc ψ (u.val i)
          = (lam⁻¹ * lam) • ψ (u.val i) := by rw [inv_mul_cancel₀ hlam_ne, one_smul]
        _ = lam⁻¹ • (lam • ψ (u.val i)) := mul_smul _ _ _
        _ = lam⁻¹ • (-Δ u.val i) := by rw [h1]
        _ = -(lam⁻¹ • Δ u.val i) := smul_neg _ _
    have hu_ball : u.val i ∈ Metric.closedBall (aubryAnchorConfig hψ ρ i) r := by
      have h := (mem_opClosedBall_iff_norm hψ.r_pos.le).mp u.mem i
      simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have hx : ψ (u.val i) ∈ Metric.closedBall 0 (r * m) := by
      rw [hψu]
      exact neg_inv_smul_op_mem_closedBall hψ hΔ hK hlam_pos hlam u i
    rw [antiIntegrableMap_apply, ← hψu]
    exact aubryLocalInv_apply hψ (aubryAnchorConfig_mem hψ ρ i) hu_ball hx

end ContractionMap

/-! ### Main Theorem -/

section MainTheorem

private lemma eq_of_mem_closedBall_of_pairwiseDisjoint {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hdisj : O.PairwiseDisjoint (fun z ↦ Metric.closedBall z r))
    {a x y y' : EuclideanSpace ℝ (Fin d)} (ha : a ∈ O) (hx : x ∈ O)
    (hya : y ∈ Metric.closedBall a r) (hyx : y ∈ Metric.closedBall x r)
    (hy'x : y' ∈ Metric.closedBall x r) :
    y' ∈ Metric.closedBall a r := by
  have hndisj : ¬ Disjoint (Metric.closedBall a r) (Metric.closedBall x r) :=
    Set.not_disjoint_iff.mpr ⟨y, hya, hyx⟩
  have hax : a = x := hdisj.eq ha hx hndisj
  rwa [hax]

/-- Existence and local uniqueness of an anti-integrable equilibrium for a fixed rotation
homomorphism $\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$ and local Lipschitz constant $K$
on $\overline{B}_{r+R}(\rho)$. -/
theorem exists_antiIntegrable_equilibrium {s d : ℕ}
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ψ : StateVec d → StateVec d} {O : Set (StateVec d)} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    (ρ : LatticeSite s →+ StateVec d) (K lam : ℝ)
    (hK : IsOpLipschitzOn Δ (opClosedBall (⇑ρ) (r + R)) K)
    (hlam_pos : 0 < lam)
    (hlam : (K * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam) :
    ∃ u : Config s d,
      (fun i ↦ Δ u i + lam • pointwiseOp ψ u i) = 0 ∧
      (∀ i : LatticeSite s, ∃ z ∈ O, ‖u i - z‖ ≤ r) ∧
      configEDist u (⇑ρ) ≤ ENNReal.ofReal (r + R) ∧
      u ∈ opClosedBall (aubryAnchorConfig hψ ρ) r ∧
      (∀ u' : Config s d, (fun i ↦ Δ u' i + lam • pointwiseOp ψ u' i) = 0 →
        u' ∈ opClosedBall (aubryAnchorConfig hψ ρ) r → u' = u) := by
  let a : Config s d := aubryAnchorConfig hψ ρ
  have ha_mem : a ∈ opClosedBall a r :=
    (mem_opClosedBall_iff_norm hψ.r_pos.le).mpr fun i ↦ by simp [hψ.r_pos.le]
  let Φ := antiIntegrableSelfMap hψ hΔ hK hlam_pos hlam
  have hcontr := contractingWith_antiIntegrableSelfMap hψ hΔ hK hlam_pos hlam
  obtain ⟨u, hu_fix, -⟩ := hcontr.exists_fixedPoint ⟨a, ha_mem⟩ (edist_ne_top _ _)
  have hu_map : antiIntegrableMap hψ Δ ρ lam u = u.val :=
    congrArg AubryBallConfig.val hu_fix
  have hu_eq : (fun i ↦ Δ u.val i + lam • pointwiseOp ψ u.val i) = 0 :=
    (antiIntegrableMap_eq_self_iff hψ hΔ hK hlam_pos hlam u).mp hu_map
  have hu_near : ∀ i : LatticeSite s, ∃ z ∈ O, ‖u.val i - z‖ ≤ r := by
    intro i
    exact ⟨a i, aubryAnchorConfig_mem hψ ρ i,
      (mem_opClosedBall_iff_norm hψ.r_pos.le).mp u.mem i⟩
  have hu_ball : configEDist u.val (⇑ρ) ≤ ENNReal.ofReal (r + R) :=
    mem_opClosedBall_add_of_mem_aubryBall hψ u
  refine ⟨u.val, hu_eq, hu_near, hu_ball, u.mem, fun u' hu'_eq hu'_mem ↦ ?_⟩
  let v : AubryBallConfig a r := ⟨u', hu'_mem⟩
  have hv_map : antiIntegrableMap hψ Δ ρ lam v = v.val :=
    (antiIntegrableMap_eq_self_iff hψ hΔ hK hlam_pos hlam v).mpr hu'_eq
  have hv_fix : Function.IsFixedPt Φ v := AubryBallConfig.ext hv_map
  let _ : Nonempty (AubryBallConfig a r) := ⟨⟨a, ha_mem⟩⟩
  exact congrArg AubryBallConfig.val
    ((hcontr.fixedPoint_unique hv_fix).trans (hcontr.fixedPoint_unique hu_fix).symm)

/-- Anti-integrable limit main theorem: if $\Delta$ is an invariant operator that is
$K(\rho', R')$-Lipschitz on every closed ball $\overline{B}_{R'}(\rho')$ ($R' > 0$) and $\psi$
satisfies the Aubry criterion with parameters $(O, R, r, m)$, then for every
$\rho \in \mathrm{Hom}(\mathbb{Z}^s, \mathbb{R}^d)$ and every $\lambda > 0$ with
$\lambda \ge (K(\rho, r + R)(r + R) + \|\Delta|_{\mathrm{Hom}}(\rho)\|) / (rm)$, there exists an
equilibrium configuration $u$ of $\Delta + \lambda \Psi$ within distance $r$ of $O$ at every site
and within distance $r + R$ of $\rho$. Moreover, $u$ is unique within $\overline{B}_r(a(\rho))$,
and when the closed balls $\{\overline{B}_r(z)\}_{z \in O}$ are pairwise disjoint it is also
unique among all equilibria $u'$ sharing a closed ball $\overline{B}_r(x)$ ($x \in O$) with $u$ at
every site. -/
theorem main_antiIntegrable_theorem {s d : ℕ}
    {Δ : Config s d → Config s d} (hΔ : IsInvariantOp Δ)
    {ψ : StateVec d → StateVec d} {O : Set (StateVec d)} {R r m : ℝ}
    (hψ : SatisfiesAubryCriterion ψ O R r m)
    (K : (LatticeSite s →+ StateVec d) → ℝ → ℝ)
    (hK : ∀ (ρ' : LatticeSite s →+ StateVec d) (R' : ℝ),
      0 < R' → IsOpLipschitzOn Δ (opClosedBall (⇑ρ') R') (K ρ' R')) :
    ∀ (ρ : LatticeSite s →+ StateVec d) (lam : ℝ),
      0 < lam →
      (K ρ (r + R) * (r + R) + ‖invariantOpOnHom Δ ρ‖) / (r * m) ≤ lam →
      ∃ u : Config s d,
        (fun i ↦ Δ u i + lam • pointwiseOp ψ u i) = 0 ∧
        (∀ i : LatticeSite s, ∃ z ∈ O, ‖u i - z‖ ≤ r) ∧
        configEDist u (⇑ρ) ≤ ENNReal.ofReal (r + R) ∧
        u ∈ opClosedBall (aubryAnchorConfig hψ ρ) r ∧
        (∀ u' : Config s d, (fun i ↦ Δ u' i + lam • pointwiseOp ψ u' i) = 0 →
          u' ∈ opClosedBall (aubryAnchorConfig hψ ρ) r → u' = u) ∧
        (O.PairwiseDisjoint (fun z ↦ Metric.closedBall z r) →
          ∀ u' : Config s d, (fun i ↦ Δ u' i + lam • pointwiseOp ψ u' i) = 0 →
            (∀ i : LatticeSite s, ∃ x ∈ O,
              u i ∈ Metric.closedBall x r ∧ u' i ∈ Metric.closedBall x r) →
            u' = u) := by
  intro ρ lam hlam_pos hlam
  have hrR_pos : 0 < r + R := add_pos hψ.r_pos hψ.R_pos
  obtain ⟨u, hu_eq, hu_near, hu_ball, hu_mem, hu_uniq⟩ :=
    exists_antiIntegrable_equilibrium hΔ hψ ρ (K ρ (r + R)) lam
      (hK ρ (r + R) hrR_pos) hlam_pos hlam
  refine ⟨u, hu_eq, hu_near, hu_ball, hu_mem, hu_uniq, fun hdisj u' hu'_eq hsame ↦ ?_⟩
  have hu'_mem : u' ∈ opClosedBall (aubryAnchorConfig hψ ρ) r := by
    refine (mem_opClosedBall_iff_norm hψ.r_pos.le).mpr fun i ↦ ?_
    obtain ⟨x, hxO, hux, hu'x⟩ := hsame i
    have hua : u i ∈ Metric.closedBall (aubryAnchorConfig hψ ρ i) r := by
      have h := (mem_opClosedBall_iff_norm hψ.r_pos.le).mp hu_mem i
      simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have hu'a := eq_of_mem_closedBall_of_pairwiseDisjoint hdisj
      (aubryAnchorConfig_mem hψ ρ i) hxO hua hux hu'x
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu'a
  exact hu_uniq u' hu'_eq hu'_mem

end MainTheorem

/-! ### Counterexample to Unrestricted Uniqueness -/

section UnrestrictedUniquenessCounterexample

private lemma stateVec_one_norm_eq' (x : StateVec 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Continuous $4$-periodic triangle wave on $\mathbb{R}$ with unit slope on $[-1, 1]$ around even
integers. -/
noncomputable def triWave (t : ℝ) : ℝ :=
  |Int.fract ((t - 1) / 4) * 4 - 2| - 1

/-- Definitional unfolding of `triWave`. -/
theorem triWave_def (t : ℝ) :
    triWave t = |Int.fract ((t - 1) / 4) * 4 - 2| - 1 :=
  rfl

private lemma triWave_two_mul_add (k : ℤ) {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    triWave (2 * (k : ℝ) + u) = if k % 2 = 0 then u else -u := by
  rw [triWave_def]
  set q : ℤ := k / 2
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hk | hk
  · have hkq : k = 2 * q := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), hkq]
    have harg : (2 * ((2 * q : ℤ) : ℝ) + u - 1) / 4 = (q : ℝ) + (u - 1) / 4 := by
      push_cast
      ring
    rw [harg, Int.fract_intCast_add]
    rcases lt_or_ge u 1 with hu_lt | hu_ge
    · have hfl : Int.floor ((u - 1) / 4) = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [Int.fract, hfl]
      push_cast
      have hlin : ((u - 1) / 4 - -1) * 4 - 2 = u + 1 := by ring
      rw [hlin, abs_of_nonneg (by linarith)]
      ring
    · have hu_eq : u = 1 := le_antisymm hu2 hu_ge
      rw [hu_eq]
      norm_num
  · have hkq : k = 2 * q + 1 := by omega
    have hne : ¬ (k % 2 = 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hkq]
    have harg : (2 * ((2 * q + 1 : ℤ) : ℝ) + u - 1) / 4 = (q : ℝ) + (u + 1) / 4 := by
      push_cast
      ring
    rw [harg, Int.fract_intCast_add]
    have hfl : Int.floor ((u + 1) / 4) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [Int.fract, hfl]
    push_cast
    have hlin : ((u + 1) / 4 - 0) * 4 - 2 = u - 1 := by ring
    rw [hlin, abs_of_nonpos (by linarith)]
    ring

/-- Continuity of `triWave` on $\mathbb{R}$. -/
theorem continuous_triWave : Continuous triWave := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let k : ℤ := round (t₀ / 2)
  have hround : |t₀ / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (t₀ / 2)
  have hdist : |t₀ - 2 * (k : ℝ)| ≤ 1 := by
    calc |t₀ - 2 * (k : ℝ)|
        = |2 * (t₀ / 2 - (k : ℝ))| := by ring_nf
      _ = 2 * |t₀ / 2 - (k : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * (1 / 2) := by gcongr
      _ = 1 := by norm_num
  rcases lt_or_ge |t₀ - 2 * (k : ℝ)| 1 with hlt | hge
  · let f : ℝ → ℝ := fun t ↦ if k % 2 = 0 then t - 2 * (k : ℝ) else -(t - 2 * (k : ℝ))
    have hf_cont : ContinuousAt f t₀ := by
      dsimp only [f]
      by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] <;> fun_prop
    refine hf_cont.congr_of_eventuallyEq (Eventually.mono (isOpen_ball.mem_nhds hlt) fun t ht ↦ ?_)
    have ht_le : |t - 2 * (k : ℝ)| ≤ 1 := by
      rw [Real.dist_eq] at ht
      exact ht.le
    obtain ⟨h1, h2⟩ := abs_le.mp ht_le
    have htri := triWave_two_mul_add k h1 h2
    have hadd : 2 * (k : ℝ) + (t - 2 * (k : ℝ)) = t := by ring
    rwa [hadd] at htri
  · have heq1 : |t₀ - 2 * (k : ℝ)| = 1 := le_antisymm hdist hge
    have hm : ∃ m : ℤ, t₀ = 2 * (m : ℝ) + 1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq1 with hpos | hneg
      · exact ⟨k, by linarith⟩
      · exact ⟨k - 1, by push_cast; linarith⟩
    obtain ⟨m, rfl⟩ := hm
    let g : ℝ → ℝ := fun t ↦
      if m % 2 = 0 then 1 - |t - (2 * (m : ℝ) + 1)| else |t - (2 * (m : ℝ) + 1)| - 1
    have hg_cont : ContinuousAt g (2 * (m : ℝ) + 1) := by
      dsimp only [g]
      by_cases hm2 : m % 2 = 0 <;> simp only [hm2, ↓reduceIte] <;> fun_prop
    refine hg_cont.congr_of_eventuallyEq
      (Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) fun t ht ↦ ?_)
    have ht_abs : |t - (2 * (m : ℝ) + 1)| < 1 := by
      rw [Real.dist_eq] at ht
      exact ht
    obtain ⟨ht1, ht2⟩ := abs_lt.mp ht_abs
    rcases le_total t (2 * (m : ℝ) + 1) with hle | hge'
    · have htri := triWave_two_mul_add m (by linarith : (-1 : ℝ) ≤ t - 2 * (m : ℝ))
        (by linarith : t - 2 * (m : ℝ) ≤ 1)
      have hadd : 2 * (m : ℝ) + (t - 2 * (m : ℝ)) = t := by ring
      rw [hadd] at htri
      rw [htri]
      dsimp only [g]
      rw [abs_of_nonpos (by linarith : t - (2 * (m : ℝ) + 1) ≤ 0)]
      split_ifs <;> ring
    · have htri := triWave_two_mul_add (m + 1)
        (by push_cast; linarith : (-1 : ℝ) ≤ t - 2 * ((m + 1 : ℤ) : ℝ))
        (by push_cast; linarith : t - 2 * ((m + 1 : ℤ) : ℝ) ≤ 1)
      have hadd : 2 * ((m + 1 : ℤ) : ℝ) + (t - 2 * ((m + 1 : ℤ) : ℝ)) = t := by ring
      rw [hadd] at htri
      rw [htri]
      dsimp only [g]
      rw [abs_of_nonneg (by linarith : 0 ≤ t - (2 * (m : ℝ) + 1))]
      have hm1 : (m + 1) % 2 = 0 ↔ ¬ (m % 2 = 0) := by omega
      split_ifs <;> push_cast <;> simp_all <;> ring

/-- One-dimensional site map $\psi(x)_0 = \mathrm{triWave}(x_0)$ for the uniqueness
counterexample. -/
noncomputable def erratumSiteMap (x : StateVec 1) : StateVec 1 :=
  WithLp.toLp 2 fun _ ↦ triWave (x 0)

/-- Zero set $O = \{z \in \mathbb{R}^1 \mid z_0 \in 2\mathbb{Z}\}$ of `erratumSiteMap`. -/
def erratumLatticeZeroSet : Set (StateVec 1) :=
  {z : StateVec 1 | ∃ k : ℤ, z 0 = 2 * (k : ℝ)}

/-- `erratumSiteMap` satisfies the Aubry criterion on `erratumLatticeZeroSet` with parameters
$R = 2$, $r = 1$, $m = 1$. -/
theorem satisfiesAubryCriterion_erratumSiteMap :
    SatisfiesAubryCriterion erratumSiteMap erratumLatticeZeroSet 2 1 1 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_triWave.comp (PiLp.continuous_apply 2 _ 0))
  · intro x
    let k : ℤ := round (x 0 / 2)
    refine ⟨WithLp.toLp 2 fun _ ↦ 2 * (k : ℝ), ⟨k, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, stateVec_one_norm_eq']
    have hround : |x 0 / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (x 0 / 2)
    have hdist : |2 * (k : ℝ) - x 0| ≤ 1 := by
      calc |2 * (k : ℝ) - x 0|
          = |2 * ((k : ℝ) - x 0 / 2)| := by ring_nf
        _ = 2 * |x 0 / 2 - (k : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
        _ ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
    exact hdist.trans_lt (by norm_num)
  · rintro z ⟨k, hk⟩
    ext i
    fin_cases i
    simp only [erratumSiteMap, WithLp.ofLp_toLp, PiLp.zero_apply]
    have htri := triWave_two_mul_add k (u := 0) (by norm_num) (by norm_num)
    rw [add_zero, ← hk] at htri
    rw [htri]
    split_ifs <;> ring
  · rintro z ⟨k, hk⟩ x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm, stateVec_one_norm_eq'] at hx hy
    rw [one_mul, stateVec_one_norm_eq', stateVec_one_norm_eq']
    have hx_le : |x 0 - 2 * (k : ℝ)| ≤ 1 := by simpa [hk] using hx
    have hy_le : |y 0 - 2 * (k : ℝ)| ≤ 1 := by simpa [hk] using hy
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx_le
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy_le
    have htrix := triWave_two_mul_add k hx1 hx2
    have htriy := triWave_two_mul_add k hy1 hy2
    have hax : 2 * (k : ℝ) + (x 0 - 2 * (k : ℝ)) = x 0 := by ring
    have hay : 2 * (k : ℝ) + (y 0 - 2 * (k : ℝ)) = y 0 := by ring
    rw [hax] at htrix
    rw [hay] at htriy
    simp only [PiLp.sub_apply, erratumSiteMap, htrix, htriy]
    split_ifs
    · have hsub : x 0 - 2 * (k : ℝ) - (y 0 - 2 * (k : ℝ)) = x 0 - y 0 := by ring
      rw [hsub]
    · have hsub : -(x 0 - 2 * (k : ℝ)) - -(y 0 - 2 * (k : ℝ)) = -(x 0 - y 0) := by ring
      rw [hsub, abs_neg]

/-- Piecewise-linear interaction function $\varphi$ for the uniqueness counterexample. -/
def erratumInteractionMap (t : ℝ) : ℝ :=
  -t + 4 * max 0 (t - 6) - 4 * max 0 (-6 - t) - 3 * max 0 (t - 10) + 3 * max 0 (-10 - t)

private lemma erratumInteractionMap_eq_ite (t : ℝ) :
    erratumInteractionMap t =
      if t ≤ -10 then -6
      else if t ≤ -6 then 3 * t + 24
      else if t ≤ 6 then -t
      else if t ≤ 10 then 3 * t - 24
      else 6 := by
  simp only [erratumInteractionMap, max_def]
  split_ifs <;> linarith

private lemma abs_erratumInteractionMap_sub_le (a b : ℝ) :
    |erratumInteractionMap a - erratumInteractionMap b| ≤ 3 * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm a b, abs_sub_comm (erratumInteractionMap a)]
    exact this b a (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, abs_le]
  rw [erratumInteractionMap_eq_ite a, erratumInteractionMap_eq_ite b]
  split_ifs <;> constructor <;> linarith

private lemma erratumInteractionMap_eq_neg_of_abs_le {t : ℝ} (ht : |t| ≤ 6) :
    erratumInteractionMap t = -t := by
  rw [erratumInteractionMap_eq_ite]
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  split_ifs <;> linarith

/-- One-dimensional nearest-neighbor invariant operator $\Delta(w)_i = \varphi(w_{i+1} - w_i)$
for the uniqueness counterexample. -/
def erratumInteractionOp (w : Config 1 1) : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ erratumInteractionMap ((w (i + 1) - w i) 0)

/-- Lipschitz constant $K(\rho', R')$ of `erratumInteractionOp` on `opClosedBall (⇑ρ') R'`. -/
noncomputable def erratumInteractionLipConst (ρ' : LatticeSite 1 →+ StateVec 1) (R' : ℝ) : ℝ :=
  if 2 * R' + ‖ρ' (fun _ ↦ 1)‖ ≤ 6 then 2 else 6

/-- `erratumInteractionOp` is an invariant operator. -/
theorem isInvariantOp_erratumInteractionOp : IsInvariantOp erratumInteractionOp := by
  refine ⟨fun k w ↦ ?_, fun c w ↦ ?_⟩
  · ext i j
    fin_cases j
    simp only [erratumInteractionOp, shiftOp_apply, WithLp.ofLp_toLp]
    have hidx : i + 1 + k = i + k + 1 := add_right_comm i 1 k
    rw [hidx]
  · ext i j
    fin_cases j
    simp only [erratumInteractionOp, transOp_apply, PiLp.sub_apply, add_sub_add_right_eq_sub]

/-- `erratumInteractionOp` is Lipschitz continuous on `opClosedBall (⇑ρ') R'` with constant
`erratumInteractionLipConst ρ' R'` for every $R' > 0$. -/
theorem isOpLipschitzOn_erratumInteractionOp (ρ' : LatticeSite 1 →+ StateVec 1) {R' : ℝ}
    (hR' : 0 < R') :
    IsOpLipschitzOn erratumInteractionOp (opClosedBall (⇑ρ') R')
      (erratumInteractionLipConst ρ' R') := by
  have hK_nonneg : 0 ≤ erratumInteractionLipConst ρ' R' := by
    dsimp only [erratumInteractionLipConst]
    split_ifs <;> norm_num
  refine ⟨hK_nonneg, fun w hw w' hw' ↦ ?_⟩
  have hww'_ne_top : configEDist w w' ≠ ⊤ := configEDist_ne_top_of_mem_opClosedBall hw hw'
  set D : ℝ := configDist w w'
  have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_bound : ∀ j : LatticeSite 1, |w j 0 - w' j 0| ≤ D := by
    intro j
    simpa [D, stateVec_one_norm_eq'] using norm_sub_le_configDist_of_ne_top hww'_ne_top j
  have h_edist : configEDist (erratumInteractionOp w) (erratumInteractionOp w') ≤
      ENNReal.ofReal (erratumInteractionLipConst ρ' R' * D) := by
    refine (configEDist_le_ofReal_iff (mul_nonneg hK_nonneg hD_nonneg)).mpr fun i ↦ ?_
    rw [stateVec_one_norm_eq']
    simp only [PiLp.sub_apply, erratumInteractionOp]
    have hdiff_le : |(w (i + 1) 0 - w i 0) - (w' (i + 1) 0 - w' i 0)| ≤ 2 * D := by
      have hsplit : (w (i + 1) 0 - w i 0) - (w' (i + 1) 0 - w' i 0) =
          (w (i + 1) 0 - w' (i + 1) 0) - (w i 0 - w' i 0) := by ring
      rw [hsplit]
      calc |(w (i + 1) 0 - w' (i + 1) 0) - (w i 0 - w' i 0)|
          ≤ |w (i + 1) 0 - w' (i + 1) 0| + |w i 0 - w' i 0| := abs_sub _ _
        _ ≤ D + D := add_le_add (hD_bound (i + 1)) (hD_bound i)
        _ = 2 * D := by ring
    dsimp only [erratumInteractionLipConst]
    split_ifs with hcond
    · have hstep_le : ∀ v ∈ opClosedBall (⇑ρ') R', |v (i + 1) 0 - v i 0| ≤ 6 := by
        intro v hv
        have hnorm : ∀ j, |v j 0 - ρ' j 0| ≤ R' := by
          intro j
          simpa [stateVec_one_norm_eq'] using (mem_opClosedBall_iff_norm hR'.le).mp hv j
        let e₁ : LatticeSite 1 := fun _ ↦ 1
        have he1 : i + 1 = i + e₁ := by
          ext m
          fin_cases m
          rfl
        have hρ_diff : ρ' (i + 1) 0 - ρ' i 0 = ρ' e₁ 0 := by
          rw [he1, map_add, PiLp.add_apply]
          ring
        have hsplit : v (i + 1) 0 - v i 0 =
            (v (i + 1) 0 - ρ' (i + 1) 0) + (ρ' (i + 1) 0 - ρ' i 0) - (v i 0 - ρ' i 0) := by
          ring
        calc |v (i + 1) 0 - v i 0|
            ≤ |(v (i + 1) 0 - ρ' (i + 1) 0) + (ρ' (i + 1) 0 - ρ' i 0)| +
                |v i 0 - ρ' i 0| := by
              rw [hsplit]
              exact abs_sub _ _
          _ ≤ (|v (i + 1) 0 - ρ' (i + 1) 0| + |ρ' (i + 1) 0 - ρ' i 0|) +
                |v i 0 - ρ' i 0| := by
              gcongr
              exact abs_add_le _ _
          _ ≤ (R' + ‖ρ' e₁‖) + R' := by
              rw [hρ_diff, stateVec_one_norm_eq']
              gcongr
              · exact hnorm (i + 1)
              · exact hnorm i
          _ = 2 * R' + ‖ρ' e₁‖ := by ring
          _ ≤ 6 := hcond
      rw [erratumInteractionMap_eq_neg_of_abs_le (hstep_le w hw),
        erratumInteractionMap_eq_neg_of_abs_le (hstep_le w' hw')]
      have hneg_eq : -(w (i + 1) 0 - w i 0) - -(w' (i + 1) 0 - w' i 0) =
          -((w (i + 1) 0 - w' (i + 1) 0) - (w i 0 - w' i 0)) := by ring
      rw [hneg_eq, abs_neg]
      have h1 : |(w (i + 1) 0 - w' (i + 1) 0) - (w i 0 - w' i 0)| ≤ 2 * D := by
        have hsp : (w (i + 1) 0 - w i 0) - (w' (i + 1) 0 - w' i 0) =
            (w (i + 1) 0 - w' (i + 1) 0) - (w i 0 - w' i 0) := by ring
        rwa [← hsp]
      exact h1
    · calc |erratumInteractionMap (w (i + 1) 0 - w i 0) -
            erratumInteractionMap (w' (i + 1) 0 - w' i 0)|
          ≤ 3 * |(w (i + 1) 0 - w i 0) - (w' (i + 1) 0 - w' i 0)| :=
            abs_erratumInteractionMap_sub_le _ _
        _ ≤ 3 * (2 * D) := by gcongr
        _ = 6 * D := by ring
  refine h_edist.trans_eq ?_
  rw [ENNReal.ofReal_mul hK_nonneg, configEDist_ofReal_configDist hww'_ne_top]

/-- First alternating equilibrium configuration $u_i = 3(-1)^i$ for the uniqueness
counterexample. -/
noncomputable def erratumEquilibriumU : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ 3 * ((-1 : ℝ) ^ (i 0))

/-- Second alternating equilibrium configuration $u'_i = 5(-1)^i$ for the uniqueness
counterexample. -/
noncomputable def erratumEquilibriumU' : Config 1 1 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ 5 * ((-1 : ℝ) ^ (i 0))

private lemma neg_one_zpow_cases (n : ℤ) :
    ((-1 : ℝ) ^ n = 1 ∧ n % 2 = 0) ∨ ((-1 : ℝ) ^ n = -1 ∧ n % 2 = 1) := by
  set q : ℤ := n / 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with hn | hn
  · left
    refine ⟨?_, hn⟩
    have hnq : n = 2 * q := by omega
    rw [hnq, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  · right
    refine ⟨?_, hn⟩
    have hnq : n = 2 * q + 1 := by omega
    rw [hnq, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]

/-- Counterexample refuting the unrestricted uniqueness claim in the anti-integrable limit
theorem: for $s = d = 1$, $\rho = 0$, $O = 2\mathbb{Z}$, $R = 2$, $r = 1$, $m = 1$, and
$\lambda = 6 \ge (K(0, 3) \cdot 3 + \|\Delta|_{\mathrm{Hom}}(0)\|) / 1$, the two distinct
configurations $u_i = 3(-1)^i$ and $u'_i = 5(-1)^i$ both solve $(\Delta + 6\Psi)w = 0$, satisfy
$\sup_i \inf_{z \in O} \|u_i - z\| \le 1$ and $d(u, 0) \le 3$, and share a closed ball
$\overline{B}_1(4(-1)^i)$ ($4(-1)^i \in O$) at every lattice site $i \in \mathbb{Z}$. -/
theorem erratum_unrestricted_uniqueness_counterexample :
    ∃ (Δ : Config 1 1 → Config 1 1) (ψ : StateVec 1 → StateVec 1)
      (O : Set (StateVec 1)) (K : (LatticeSite 1 →+ StateVec 1) → ℝ → ℝ)
      (ρ : LatticeSite 1 →+ StateVec 1) (u u' : Config 1 1),
      IsInvariantOp Δ ∧
      SatisfiesAubryCriterion ψ O 2 1 1 ∧
      (∀ (ρ' : LatticeSite 1 →+ StateVec 1) (R' : ℝ),
        0 < R' → IsOpLipschitzOn Δ (opClosedBall (⇑ρ') R') (K ρ' R')) ∧
      (K ρ (1 + 2) * (1 + 2) + ‖invariantOpOnHom Δ ρ‖) / (1 * 1) ≤ (6 : ℝ) ∧
      (fun i ↦ Δ u i + (6 : ℝ) • pointwiseOp ψ u i) = 0 ∧
      (∀ i : LatticeSite 1, ∃ z ∈ O, ‖u i - z‖ ≤ 1) ∧
      configEDist u (⇑ρ) ≤ ENNReal.ofReal (1 + 2) ∧
      (fun i ↦ Δ u' i + (6 : ℝ) • pointwiseOp ψ u' i) = 0 ∧
      (∀ i : LatticeSite 1, ∃ x ∈ O,
        u i ∈ Metric.closedBall x 1 ∧ u' i ∈ Metric.closedBall x 1) ∧
      u ≠ u' := by
  refine ⟨erratumInteractionOp, erratumSiteMap, erratumLatticeZeroSet,
    erratumInteractionLipConst, 0, erratumEquilibriumU, erratumEquilibriumU',
    isInvariantOp_erratumInteractionOp, satisfiesAubryCriterion_erratumSiteMap,
    fun ρ' R' hR' ↦ isOpLipschitzOn_erratumInteractionOp ρ' hR', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hK0 : erratumInteractionLipConst 0 (1 + 2) = 2 := by
      dsimp only [erratumInteractionLipConst]
      split_ifs with h
      · rfl
      · exfalso
        apply h
        simp only [AddMonoidHom.zero_apply, norm_zero, add_zero]
        norm_num
    have hhom0 : invariantOpOnHom erratumInteractionOp 0 = 0 := by
      ext j
      fin_cases j
      rw [invariantOpOnHom_apply]
      simp [erratumInteractionOp, erratumInteractionMap]
    rw [hK0, hhom0]
    norm_num
  · ext i j
    fin_cases j
    simp only [Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratumInteractionOp, pointwiseOp_apply, erratumSiteMap]
    have hi1 : (i + 1) 0 = i 0 + 1 := rfl
    simp only [erratumEquilibriumU, PiLp.sub_apply, WithLp.ofLp_toLp, hi1,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    rcases neg_one_zpow_cases (i 0) with ⟨hpow, _⟩ | ⟨hpow, _⟩
    · rw [hpow]
      have hdiff : 3 * (1 * -1 : ℝ) - 3 * 1 = -6 := by ring
      have hphi : erratumInteractionMap (-6) = 6 := by
        rw [erratumInteractionMap_eq_ite]
        norm_num
      have htri : triWave (3 * (1 : ℝ)) = -1 := by
        convert triWave_two_mul_add 1 (u := 1) (by norm_num) (by norm_num) using 2 <;> norm_num
      rw [hdiff, hphi, htri]
      norm_num
    · rw [hpow]
      have hdiff : 3 * (-1 * -1 : ℝ) - 3 * -1 = 6 := by ring
      have hphi : erratumInteractionMap 6 = -6 := by
        rw [erratumInteractionMap_eq_ite]
        norm_num
      have htri : triWave (3 * (-1 : ℝ)) = 1 := by
        convert triWave_two_mul_add (-1) (u := -1) (by norm_num) (by norm_num) using 2 <;> norm_num
      rw [hdiff, hphi, htri]
      norm_num
  · intro i
    rcases neg_one_zpow_cases (i 0) with ⟨hpow, _⟩ | ⟨hpow, _⟩
    · refine ⟨WithLp.toLp 2 fun _ ↦ 2, ⟨1, by norm_num⟩, ?_⟩
      rw [stateVec_one_norm_eq']
      simp only [erratumEquilibriumU, PiLp.sub_apply, hpow]
      norm_num
    · refine ⟨WithLp.toLp 2 fun _ ↦ -2, ⟨-1, by norm_num⟩, ?_⟩
      rw [stateVec_one_norm_eq']
      simp only [erratumEquilibriumU, PiLp.sub_apply, hpow]
      norm_num
  · refine (configEDist_le_ofReal_iff (by norm_num)).mpr fun i ↦ ?_
    rw [stateVec_one_norm_eq']
    rw [PiLp.sub_apply]
    change |erratumEquilibriumU i 0 - (0 : LatticeSite 1 →+ StateVec 1) i 0| ≤ 1 + 2
    simp only [AddMonoidHom.zero_apply, PiLp.zero_apply, sub_zero, erratumEquilibriumU,
      WithLp.ofLp_toLp, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
    norm_num
  · ext i j
    fin_cases j
    simp only [Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratumInteractionOp, pointwiseOp_apply, erratumSiteMap]
    have hi1 : (i + 1) 0 = i 0 + 1 := rfl
    simp only [erratumEquilibriumU', PiLp.sub_apply, WithLp.ofLp_toLp, hi1,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    rcases neg_one_zpow_cases (i 0) with ⟨hpow, _⟩ | ⟨hpow, _⟩
    · rw [hpow]
      have hdiff : 5 * (1 * -1 : ℝ) - 5 * 1 = -10 := by ring
      have hphi : erratumInteractionMap (-10) = -6 := by
        rw [erratumInteractionMap_eq_ite]
        norm_num
      have htri : triWave (5 * (1 : ℝ)) = 1 := by
        convert triWave_two_mul_add 2 (u := 1) (by norm_num) (by norm_num) using 2 <;> norm_num
      rw [hdiff, hphi, htri]
      norm_num
    · rw [hpow]
      have hdiff : 5 * (-1 * -1 : ℝ) - 5 * -1 = 10 := by ring
      have hphi : erratumInteractionMap 10 = 6 := by
        rw [erratumInteractionMap_eq_ite]
        norm_num
      have htri : triWave (5 * (-1 : ℝ)) = -1 := by
        convert triWave_two_mul_add (-2) (u := -1) (by norm_num) (by norm_num) using 2 <;> norm_num
      rw [hdiff, hphi, htri]
      norm_num
  · intro i
    rcases neg_one_zpow_cases (i 0) with ⟨hpow, _⟩ | ⟨hpow, _⟩
    · refine ⟨WithLp.toLp 2 fun _ ↦ 4, ⟨2, by norm_num⟩, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, stateVec_one_norm_eq']
        simp only [erratumEquilibriumU, PiLp.sub_apply, hpow]
        norm_num
      · rw [Metric.mem_closedBall, dist_eq_norm, stateVec_one_norm_eq']
        simp only [erratumEquilibriumU', PiLp.sub_apply, hpow]
        norm_num
    · refine ⟨WithLp.toLp 2 fun _ ↦ -4, ⟨-2, by norm_num⟩, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, stateVec_one_norm_eq']
        simp only [erratumEquilibriumU, PiLp.sub_apply, hpow]
        norm_num
      · rw [Metric.mem_closedBall, dist_eq_norm, stateVec_one_norm_eq']
        simp only [erratumEquilibriumU', PiLp.sub_apply, hpow]
        norm_num
  · intro heq
    have h0 := congrArg (fun w : Config 1 1 ↦ w 0 0) heq
    simp [erratumEquilibriumU, erratumEquilibriumU'] at h0

end UnrestrictedUniquenessCounterexample

end Papers.arxiv_2501_12142
