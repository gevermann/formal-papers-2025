module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "General
   Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with
   Superiorization", arXiv:2507.00717, https://arxiv.org/abs/2507.00717. Original paper
   copyright (c) 2025 Kay Barshad, Yair Censor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Papers.arxiv_2507_00717.Prelims

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Coherence, Admissible Control, Error-Perturbation Stability, and Hilbert Subdifferentials

Formalization of the remaining results in Section 2 of Kay Barshad and Yair Censor, *"General
Perturbation Resilient Dynamic String-Averaging for Inconsistent Problems with Superiorization"*
(`arXiv:2507.00717`, lines 766–925) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_00717`:

- Coherence and relaxation invariance: `IsStronglyCoherent.isCoherent`,
  `isCoherent_krasnoselskiiAvg_iff`, `isStronglyCoherent_krasnoselskiiAvg_iff`.
- Weak convergence of relaxed cutter iterations: `norm_alg1_succ_sub_sq_le_of_isCutter`,
  `isFejerMonotone_alg1_of_isCutter`, `tendsto_toWeakSpace_alg1_of_isCoherent`.
- Admissible control and strong coherence:
  `weakSeqClusterSet_subset_iInter_of_admissible_control`,
  `isStronglyCoherent_of_admissible_control`,
  `tendsto_toWeakSpace_alg1_of_admissible_control`.
- Tail compositions and summable-error stability for nonexpansive operator sequences:
  `tailCompose`, `tailCompose_def`, `tailCompose_zero`, `tailCompose_succ`,
  `lipschitzWith_one_tailCompose`, `tailCompose_eq_self`,
  `tendsto_toWeakSpace_of_inexact_tail_nonexpansive`, `tendsto_of_inexact_tail_nonexpansive`.
- Hilbert-space convex subdifferential nonemptiness:
  `nonempty_hilbertSubdiff_of_convex_continuousAt`.

## Source correspondence

Anchored to `GDSA_revised-JOTA-150625.tex`, Section 2 (lines 766–925):

- Remark 2.27 (first claim): `IsStronglyCoherent.isCoherent`.
- Lemma 2.28: `isCoherent_krasnoselskiiAvg_iff` (with strong-coherence counterpart
  `isStronglyCoherent_krasnoselskiiAvg_iff`).
- Theorem 2.30: `norm_alg1_succ_sub_sq_le_of_isCutter`,
  `isFejerMonotone_alg1_of_isCutter`, `tendsto_toWeakSpace_alg1_of_isCoherent`.
- Theorem 2.31 and Remark 2.32 (lines 887–892):
  `weakSeqClusterSet_subset_iInter_of_admissible_control`,
  `isStronglyCoherent_of_admissible_control`,
  `tendsto_toWeakSpace_alg1_of_admissible_control` (omitting unused closedness, convexity, and
  nonemptiness assumptions on the index set and family).
- Theorem 2.33 (weak and strong): `tailCompose` API,
  `tendsto_toWeakSpace_of_inexact_tail_nonexpansive`, `tendsto_of_inexact_tail_nonexpansive`
  (the direct tail-comparison argument shows that neither `C.Nonempty` nor
  $C \subseteq \bigcap_k \mathrm{Fix}(T_k)$ is needed).
- Theorem 2.34: `nonempty_hilbertSubdiff_of_convex_continuousAt`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_00717

/-! ### Coherence, Strong Coherence, and Relaxation Invariance -/

section Coherence

private lemma tendsto_zero_of_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    {u : ℕ → H} (hu : Summable (fun k ↦ ‖u k‖ ^ 2)) :
    Tendsto u atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hu.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Every strongly coherent operator sequence is coherent. -/
theorem IsStronglyCoherent.isCoherent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℕ → H → H} (hT : IsStronglyCoherent T) : IsCoherent T := by
  intro z hbdd hsum_z hsum_T
  exact hT z hbdd (tendsto_zero_of_summable_norm_sq hsum_z)
    (tendsto_zero_of_summable_norm_sq hsum_T)

private lemma iInter_fixedPoints_krasnoselskiiAvg_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {δ : ℝ} (hδ : 0 < δ) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc δ 1) (T : ℕ → H → H) :
    (⋂ k, Function.fixedPoints (krasnoselskiiAvg (lam k) (T k))) =
      ⋂ k, Function.fixedPoints (T k) := by
  refine Set.iInter_congr fun k ↦ ?_
  exact fixedPoints_krasnoselskiiAvg (lt_of_lt_of_le hδ (hlam k).1).ne' (T k)

/-- For $\delta \in (0, 1]$ and $\lambda_k \in [\delta, 1]$, the sequence of relaxations
$k \mapsto (T_k)_{\lambda_k}$ is coherent if and only if $T$ is coherent. -/
theorem isCoherent_krasnoselskiiAvg_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc δ 1)
    (T : ℕ → H → H) :
    IsCoherent (fun k ↦ krasnoselskiiAvg (lam k) (T k)) ↔ IsCoherent T := by
  have hfix := iInter_fixedPoints_krasnoselskiiAvg_eq hδ.1 hlam T
  have hsum_iff : ∀ z : ℕ → H,
      Summable (fun k ↦ ‖krasnoselskiiAvg (lam k) (T k) (z k) - z k‖ ^ 2) ↔
        Summable (fun k ↦ ‖T k (z k) - z k‖ ^ 2) := fun z ↦ by
    have hnorm : ∀ k, ‖krasnoselskiiAvg (lam k) (T k) (z k) - z k‖ ^ 2 =
        lam k ^ 2 * ‖T k (z k) - z k‖ ^ 2 := fun k ↦ by
      rw [krasnoselskiiAvg_sub_self, norm_smul_of_nonneg (hδ.1.le.trans (hlam k).1), mul_pow]
    simp_rw [hnorm]
    constructor
    · intro hs
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (hs.mul_left (δ ^ 2)⁻¹)
      have hsq : δ ^ 2 ≤ lam k ^ 2 :=
        pow_le_pow_left₀ hδ.1.le (hlam k).1 2
      have hmul : δ ^ 2 * ‖T k (z k) - z k‖ ^ 2 ≤ lam k ^ 2 * ‖T k (z k) - z k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hmul' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg δ))
      rwa [inv_mul_cancel_left₀ (pow_ne_zero 2 hδ.1.ne')] at hmul'
    · intro hs
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
      have hsq : lam k ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (hδ.1.le.trans (hlam k).1) (hlam k).2 2
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  simp only [isCoherent_iff, hfix]
  constructor
  · intro h z hbdd hz hT
    exact h z hbdd hz ((hsum_iff z).mpr hT)
  · intro h z hbdd hz hS
    exact h z hbdd hz ((hsum_iff z).mp hS)

/-- For $\delta \in (0, 1]$ and $\lambda_k \in [\delta, 1]$, the sequence of relaxations
$k \mapsto (T_k)_{\lambda_k}$ is strongly coherent if and only if $T$ is strongly coherent. -/
theorem isStronglyCoherent_krasnoselskiiAvg_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc δ 1) (T : ℕ → H → H) :
    IsStronglyCoherent (fun k ↦ krasnoselskiiAvg (lam k) (T k)) ↔ IsStronglyCoherent T := by
  have hfix := iInter_fixedPoints_krasnoselskiiAvg_eq hδ.1 hlam T
  have hlim_iff : ∀ z : ℕ → H,
      Tendsto (fun k ↦ krasnoselskiiAvg (lam k) (T k) (z k) - z k) atTop (𝓝 0) ↔
        Tendsto (fun k ↦ T k (z k) - z k) atTop (𝓝 0) := fun z ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    nth_rw 2 [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ k, ‖krasnoselskiiAvg (lam k) (T k) (z k) - z k‖ =
        lam k * ‖T k (z k) - z k‖ := fun k ↦ by
      rw [krasnoselskiiAvg_sub_self, norm_smul_of_nonneg (hδ.1.le.trans (hlam k).1)]
    simp_rw [hnorm]
    constructor
    · intro h
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using h.const_mul δ⁻¹)
      have hmul : δ * ‖T k (z k) - z k‖ ≤ lam k * ‖T k (z k) - z k‖ :=
        mul_le_mul_of_nonneg_right (hlam k).1 (norm_nonneg _)
      have hmul' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.1.le)
      rwa [inv_mul_cancel_left₀ hδ.1.ne'] at hmul'
    · intro h
      refine squeeze_zero (fun k ↦ mul_nonneg (hδ.1.le.trans (hlam k).1) (norm_nonneg _))
        (fun k ↦ ?_) h
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hlam k).2 (norm_nonneg _)
  simp only [isStronglyCoherent_iff, hfix]
  constructor
  · intro h z hbdd hz hT
    exact h z hbdd hz ((hlim_iff z).mpr hT)
  · intro h z hbdd hz hS
    exact h z hbdd hz ((hlim_iff z).mp hS)

end Coherence

/-! ### Weak Convergence for Coherent Cutter Sequences -/

section MainBC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step squared-norm descent inequality along an `IsAlg1Seq` sequence for cutter operators:
if each $T_k$ is a cutter, $\lambda_k \ge 0$, and $z \in \bigcap_k \mathrm{Fix}(T_k)$, then
$\|x_{k+1} - z\|^2 \le \|x_k - z\|^2 - \lambda_k (2 - \lambda_k) \|T_k(x_k) - x_k\|^2$. -/
theorem norm_alg1_succ_sub_sq_le_of_isCutter {T : ℕ → H → H} (hT : ∀ k, IsCutter (T k))
    {lam : ℕ → ℝ} {x : ℕ → H} (hx : IsAlg1Seq T lam x)
    {z : H} (hz : z ∈ ⋂ k, Function.fixedPoints (T k)) {k : ℕ} (hlam : 0 ≤ lam k) :
    ‖x (k + 1) - z‖ ^ 2 ≤
      ‖x k - z‖ ^ 2 - lam k * (2 - lam k) * ‖T k (x k) - x k‖ ^ 2 := by
  have hz_k : z ∈ Function.fixedPoints (T k) := Set.mem_iInter.mp hz k
  have hcut : ⟪z - T k (x k), x k - T k (x k)⟫_ℝ ≤ 0 :=
    isCutter_iff_inner.mp (hT k) (x k) z hz_k
  have hsplit : x k - z = (x k - T k (x k)) - (z - T k (x k)) := by abel
  have hinner : ⟪x k - z, T k (x k) - x k⟫_ℝ ≤ -‖T k (x k) - x k‖ ^ 2 := by
    calc ⟪x k - z, T k (x k) - x k⟫_ℝ
        = -⟪x k - z, x k - T k (x k)⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ = -(⟪x k - T k (x k), x k - T k (x k)⟫_ℝ - ⟪z - T k (x k), x k - T k (x k)⟫_ℝ) := by
          rw [hsplit, inner_sub_left]
      _ = -‖T k (x k) - x k‖ ^ 2 + ⟪z - T k (x k), x k - T k (x k)⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, norm_sub_rev (x k) (T k (x k))]
          ring
      _ ≤ -‖T k (x k) - x k‖ ^ 2 := by linarith
  have hx_sub : x (k + 1) - z = (x k - z) + lam k • (T k (x k) - x k) := by
    rw [hx k]
    abel
  rw [hx_sub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam, mul_pow]
  have hmul : 2 * lam k * ⟪x k - z, T k (x k) - x k⟫_ℝ ≤
      2 * lam k * (-‖T k (x k) - x k‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  linarith

/-- Any `IsAlg1Seq` sequence of cutters with $\lambda_k \in [0, 2]$ is Fejér monotone with
respect to $\bigcap_k \mathrm{Fix}(T_k)$. -/
theorem isFejerMonotone_alg1_of_isCutter {T : ℕ → H → H} (hT : ∀ k, IsCutter (T k))
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) {x : ℕ → H}
    (hx : IsAlg1Seq T lam x) :
    Metric.IsFejerMonotone (⋂ k, Function.fixedPoints (T k)) x := by
  rw [Metric.isFejerMonotone_iff]
  intro z hz k
  rw [dist_eq_norm, dist_eq_norm]
  have hstep := norm_alg1_succ_sub_sq_le_of_isCutter hT hx hz (hlam k).1
  have hwt : 0 ≤ lam k * (2 - lam k) * ‖T k (x k) - x k‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2)) (sq_nonneg _)
  have hsq : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma summable_alg1_residuals_of_isCutter {T : ℕ → H → H} (hT : ∀ k, IsCutter (T k))
    {ε : ℝ} (hε : 0 < ε) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    {x : ℕ → H} (hx : IsAlg1Seq T lam x) {z₀ : H}
    (hz₀ : z₀ ∈ ⋂ k, Function.fixedPoints (T k)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧ Summable (fun k ↦ ‖T k (x k) - x k‖ ^ 2) := by
  have hsum_T_eps : Summable (fun k ↦ ε ^ 2 * ‖T k (x k) - x k‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := ‖x 0 - z₀‖ ^ 2) fun N ↦ ?_
    have hle : ∀ k, ε ^ 2 * ‖T k (x k) - x k‖ ^ 2 ≤ ‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2 :=
      fun k ↦ by
        have hstep := norm_alg1_succ_sub_sq_le_of_isCutter hT hx hz₀ (hε.le.trans (hlam k).1)
        have h1 : ε ≤ lam k := (hlam k).1
        have h2 : ε ≤ 2 - lam k := by linarith [(hlam k).2]
        have hmul : ε ^ 2 ≤ lam k * (2 - lam k) := by
          rw [sq]
          exact mul_le_mul h1 h2 hε.le (hε.le.trans h1)
        have hwt : ε ^ 2 * ‖T k (x k) - x k‖ ^ 2 ≤
            lam k * (2 - lam k) * ‖T k (x k) - x k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        linarith
    calc ∑ k ∈ Finset.range N, ε ^ 2 * ‖T k (x k) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = ‖x 0 - z₀‖ ^ 2 - ‖x N - z₀‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖x k - z₀‖ ^ 2) N
      _ ≤ ‖x 0 - z₀‖ ^ 2 := by linarith [sq_nonneg ‖x N - z₀‖]
  have hsum_T : Summable (fun k ↦ ‖T k (x k) - x k‖ ^ 2) := by
    have heq : (fun k ↦ (ε ^ 2)⁻¹ * (ε ^ 2 * ‖T k (x k) - x k‖ ^ 2)) =
        fun k ↦ ‖T k (x k) - x k‖ ^ 2 :=
      funext fun k ↦ inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne') _
    rw [← heq]
    exact hsum_T_eps.mul_left (ε ^ 2)⁻¹
  have hsum_x : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum_T.mul_left 4)
    have hdiff : x (k + 1) - x k = lam k • (T k (x k) - x k) := by
      rw [hx k]
      abel
    have hlam_nn : 0 ≤ lam k := hε.le.trans (hlam k).1
    have hlam_le : lam k ≤ 2 := by linarith [(hlam k).2]
    rw [hdiff, norm_smul_of_nonneg hlam_nn, mul_pow]
    have hsq : lam k ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  exact ⟨hsum_x, hsum_T⟩

/-- If $T : \mathbb{N} \to H \to H$ is a coherent sequence of cutters on a real Hilbert space
with nonempty common fixed-point set $\bigcap_k \mathrm{Fix}(T_k)$, then any relaxed sequence
$x_{k+1} = x_k + \lambda_k (T_k(x_k) - x_k)$ with $\varepsilon \in (0, 1]$ and
$\lambda_k \in [\varepsilon, 2 - \varepsilon]$ converges weakly to a point in
$\bigcap_k \mathrm{Fix}(T_k)$. -/
theorem tendsto_toWeakSpace_alg1_of_isCoherent [CompleteSpace H] {T : ℕ → H → H}
    (hT : ∀ k, IsCutter (T k)) (hcoh : IsCoherent T)
    (hne : (⋂ k, Function.fixedPoints (T k)).Nonempty) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε)) {x : ℕ → H}
    (hx : IsAlg1Seq T lam x) :
    ∃ z ∈ ⋂ k, Function.fixedPoints (T k),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hfejer : Metric.IsFejerMonotone (⋂ k, Function.fixedPoints (T k)) x :=
    isFejerMonotone_alg1_of_isCutter hT
      (fun k ↦ ⟨hε.1.le.trans (hlam k).1, by linarith [(hlam k).2, hε.1]⟩) hx
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨hsum_x, hsum_T⟩ := summable_alg1_residuals_of_isCutter hT hε.1 hlam hx hz₀
  have hcl : Optimization.weakSeqClusterSet x ⊆ ⋂ k, Function.fixedPoints (T k) :=
    hcoh x (hfejer.isBounded_range ⟨z₀, hz₀⟩) hsum_x hsum_T
  obtain ⟨z, ⟨hz_mem, hz_lim⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace ⟨z₀, hz₀⟩ fun φ hφ w hw ↦
      hcl ⟨φ, hφ, hw⟩
  exact ⟨z, hz_mem, hz_lim⟩

end MainBC

/-! ### Admissible Control and Strong Coherence -/

section AdmissibleControl

private lemma strictMono_nat_add_le {n : ℕ → ℕ} (hn : StrictMono n) (a : ℕ) :
    ∀ M : ℕ, n a + M ≤ n (a + M)
  | 0 => le_rfl
  | M + 1 => by
    have h1 := strictMono_nat_add_le hn a M
    have h2 : n (a + M) < n (a + (M + 1)) := hn (by omega)
    omega

private lemma eq_sum_Ico_sub {H : Type*} [AddCommGroup H] (z : ℕ → H) :
    ∀ {a b : ℕ}, a ≤ b → z b - z a = ∑ j ∈ Finset.Ico a b, (z (j + 1) - z j)
  | a, b, hab => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d),
        ← ih (Nat.le_add_right a d)]
      abel

/-- Admissible-control cluster inclusion: if $(I_k)_{k=0}^\infty$ visits every index $i \in \iota$
within bounded gaps $M_i > 0$ and every weak cluster point along an $i$-active subsequence of a
bounded asymptotically regular sequence lies in $C_i$, then every weak sequential cluster point of a
bounded sequence $z$ with $z_{k+1} - z_k \to 0$ and $T_k(z_k) - z_k \to 0$ lies in
$\bigcap_{i \in \iota} C_i$. -/
theorem weakSeqClusterSet_subset_iInter_of_admissible_control {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {C : ι → Set H} {Iseq : ℕ → Set ι}
    {T : ℕ → H → H}
    (hadm : ∀ i : ι, ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), i ∈ Iseq n)
    (hlim : ∀ (i : ι) (w : H) (x : ℕ → H) (φ : ℕ → ℕ),
      IsBounded (Set.range x) → StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      (∀ k, i ∈ Iseq (φ k)) →
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) →
      Tendsto (fun k ↦ T k (x k) - x k) atTop (𝓝 0) →
      w ∈ C i)
    {z : ℕ → H} (hbdd : IsBounded (Set.range z))
    (hdiff : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0))
    (hres : Tendsto (fun k ↦ T k (z k) - z k) atTop (𝓝 0)) :
    Optimization.weakSeqClusterSet z ⊆ ⋂ i, C i := by
  classical
  rintro w ⟨n, hn, hw⟩
  refine Set.mem_iInter.mpr fun i ↦ ?_
  obtain ⟨M, hM_pos, hM_cov⟩ := hadm i
  let m : ℕ → ℕ := fun k ↦ n (k * M)
  have hm_mono : StrictMono m := fun a b hab ↦
    hn (Nat.mul_lt_mul_of_pos_right hab hM_pos)
  have hm_step : ∀ k, m k + M ≤ m (k + 1) := fun k ↦ by
    dsimp only [m]
    rw [Nat.add_mul, Nat.one_mul]
    exact strictMono_nat_add_le hn (k * M) M
  choose p hp_mem hp_Iseq using fun k ↦ hM_cov (m k)
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (hp_mem k).2 ((hm_step k).trans (hp_mem (k + 1)).1)
  have hdiff_sub : Tendsto (fun k ↦ z (p k) - z (m k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro r hr
    let r' : ℝ := r / ((M : ℝ) + 1)
    have hr'_pos : 0 < r' := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_zero_iff_norm_tendsto_zero.mp hdiff) r' hr'_pos
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hmk_ge : K ≤ m k := by
      have hk1 : k ≤ k * M := Nat.le_mul_of_pos_right k hM_pos
      exact hk.trans (hk1.trans (hn.id_le (k * M)))
    have hsum_eq : z (p k) - z (m k) = ∑ j ∈ Finset.Ico (m k) (p k), (z (j + 1) - z j) :=
      eq_sum_Ico_sub z (hp_mem k).1
    have hterm_le : ∀ j ∈ Finset.Ico (m k) (p k), ‖z (j + 1) - z j‖ ≤ r' := fun j hj ↦ by
      have hj_ge : K ≤ j := hmk_ge.trans (Finset.mem_Ico.mp hj).1
      have hdist := hK j hj_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      exact hdist.le
    have hcard_le : ((p k - m k : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by have := (hp_mem k).2; omega : p k - m k ≤ M)
    have hMr : (M : ℝ) * r' < r := by
      dsimp only [r']
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    calc ‖z (p k) - z (m k)‖
        ≤ ∑ j ∈ Finset.Ico (m k) (p k), ‖z (j + 1) - z j‖ := by
          rw [hsum_eq]; exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico (m k) (p k), r' := Finset.sum_le_sum hterm_le
      _ = ((p k - m k : ℕ) : ℝ) * r' := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (M : ℝ) * r' := mul_le_mul_of_nonneg_right hcard_le hr'_pos.le
      _ < r := hMr
  have hm_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z (m k))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    have hmul : StrictMono (fun k ↦ k * M) := fun a b hab ↦
      Nat.mul_lt_mul_of_pos_right hab hM_pos
    exact hw.comp hmul.tendsto_atTop
  have hdiff_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (p k) - z (m k))) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hdiff_sub
  have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z (p k))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    have hadd := hdiff_weak.add hm_weak
    simp only [map_zero, zero_add] at hadd
    refine hadd.congr fun k ↦ ?_
    rw [← map_add, sub_add_cancel]
  exact hlim i w z p hbdd hp_mono hp_weak hp_Iseq hdiff hres

/-- Under an admissible control schedule $(I_k)_{k=0}^\infty$ for a family $(C_i)_{i \in \iota}$
satisfying $\bigcap_{i \in \iota} C_i \subseteq \bigcap_{k=0}^\infty \mathrm{Fix}(T_k)$ and the
weak-cluster inclusion property along active subsequences, $(T_k)_{k=0}^\infty$ is strongly
coherent. -/
theorem isStronglyCoherent_of_admissible_control {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {C : ι → Set H} {Iseq : ℕ → Set ι}
    {T : ℕ → H → H} (hCF : (⋂ i, C i) ⊆ ⋂ k, Function.fixedPoints (T k))
    (hadm : ∀ i : ι, ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), i ∈ Iseq n)
    (hlim : ∀ (i : ι) (w : H) (x : ℕ → H) (φ : ℕ → ℕ),
      IsBounded (Set.range x) → StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      (∀ k, i ∈ Iseq (φ k)) →
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) →
      Tendsto (fun k ↦ T k (x k) - x k) atTop (𝓝 0) →
      w ∈ C i) :
    IsStronglyCoherent T := fun _ hbdd hdiff hres ↦
  (weakSeqClusterSet_subset_iInter_of_admissible_control hadm hlim hbdd hdiff hres).trans hCF

/-- Weak convergence of `IsAlg1Seq` sequences of cutters under an admissible control schedule
toward $\bigcap_{i \in \iota} C_i$. -/
theorem tendsto_toWeakSpace_alg1_of_admissible_control {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : ι → Set H} {Iseq : ℕ → Set ι} {T : ℕ → H → H} (hT : ∀ k, IsCutter (T k))
    (hCF : (⋂ i, C i) ⊆ ⋂ k, Function.fixedPoints (T k)) (hC_ne : (⋂ i, C i).Nonempty)
    (hadm : ∀ i : ι, ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ n ∈ Set.Ico k (k + M), i ∈ Iseq n)
    (hlim : ∀ (i : ι) (w : H) (x : ℕ → H) (φ : ℕ → ℕ),
      IsBounded (Set.range x) → StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      (∀ k, i ∈ Iseq (φ k)) →
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) →
      Tendsto (fun k ↦ T k (x k) - x k) atTop (𝓝 0) →
      w ∈ C i)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε)) {x : ℕ → H} (hx : IsAlg1Seq T lam x) :
    ∃ z ∈ ⋂ i, C i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hfejer : Metric.IsFejerMonotone (⋂ i, C i) x :=
    (isFejerMonotone_alg1_of_isCutter hT
      (fun k ↦ ⟨hε.1.le.trans (hlam k).1, by linarith [(hlam k).2, hε.1]⟩) hx).mono hCF
  obtain ⟨z₀, hz₀⟩ := hC_ne
  obtain ⟨hsum_x, hsum_T⟩ := summable_alg1_residuals_of_isCutter hT hε.1 hlam hx (hCF hz₀)
  have hbdd : IsBounded (Set.range x) := hfejer.isBounded_range ⟨z₀, hz₀⟩
  have hcl : Optimization.weakSeqClusterSet x ⊆ ⋂ i, C i :=
    weakSeqClusterSet_subset_iInter_of_admissible_control hadm hlim hbdd
      (tendsto_zero_of_summable_norm_sq hsum_x) (tendsto_zero_of_summable_norm_sq hsum_T)
  obtain ⟨z, ⟨hz_mem, hz_lim⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace ⟨z₀, hz₀⟩ fun φ hφ w hw ↦
      hcl ⟨φ, hφ, hw⟩
  exact ⟨z, hz_mem, hz_lim⟩

end AdmissibleControl

/-! ### Tail Compositions and Summable-Error Stability for Nonexpansive Sequences -/

section TailCompositionAndErrorStability

/-- Tail composition $T_{q+k} \circ \dots \circ T_{q+1} \circ T_q$ of an operator sequence
$T : \mathbb{N} \to H \to H$ starting at index $q \in \mathbb{N}$. -/
def tailCompose {H : Type*} (T : ℕ → H → H) (q : ℕ) : ℕ → H → H
  | 0 => T q
  | k + 1 => fun y ↦ T (q + k + 1) (tailCompose T q k y)

/-- Definitional equality for `tailCompose`. -/
theorem tailCompose_def {H : Type*} (T : ℕ → H → H) (q : ℕ) :
    tailCompose T q =
      fun k ↦ match k with
      | 0 => T q
      | m + 1 => fun y ↦ T (q + m + 1) (tailCompose T q m y) := by
  funext k
  cases k <;> rfl

/-- At step `0`, `tailCompose T q 0` reduces to `T q`. -/
@[simp]
theorem tailCompose_zero {H : Type*} (T : ℕ → H → H) (q : ℕ) :
    tailCompose T q 0 = T q :=
  rfl

/-- Recursive step for `tailCompose` at index `k + 1`. -/
theorem tailCompose_succ {H : Type*} (T : ℕ → H → H) (q k : ℕ) (y : H) :
    tailCompose T q (k + 1) y = T (q + k + 1) (tailCompose T q k y) :=
  rfl

/-- Every tail composition `tailCompose T q k` of $1$-Lipschitz operators is $1$-Lipschitz. -/
theorem lipschitzWith_one_tailCompose {H : Type*} [PseudoMetricSpace H] {T : ℕ → H → H}
    (hT : ∀ k, LipschitzWith 1 (T k)) (q : ℕ) :
    ∀ k : ℕ, LipschitzWith 1 (tailCompose T q k)
  | 0 => hT q
  | k + 1 => by
    change LipschitzWith 1 (T (q + k + 1) ∘ tailCompose T q k)
    simpa only [one_mul] using (hT (q + k + 1)).comp (lipschitzWith_one_tailCompose hT q k)

/-- Every common fixed point of $(T_k)_{k=0}^\infty$ is fixed by every tail composition
`tailCompose T q k`. -/
theorem tailCompose_eq_self {H : Type*} {T : ℕ → H → H} {x : H}
    (hx : x ∈ ⋂ k, Function.fixedPoints (T k)) (q : ℕ) :
    ∀ k : ℕ, tailCompose T q k x = x
  | 0 => Set.mem_iInter.mp hx q
  | k + 1 => by
    rw [tailCompose_succ, tailCompose_eq_self hx q k]
    exact Set.mem_iInter.mp hx (q + k + 1)

private lemma norm_sub_tailCompose_le {H : Type*} [NormedAddCommGroup H]
    {T : ℕ → H → H} (hT : ∀ k, LipschitzWith 1 (T k)) {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) {y : ℕ → H} (hy_step : ∀ k, ‖y (k + 1) - T k (y k)‖ ≤ γ k)
    (q k : ℕ) :
    ‖y (q + 1 + k) - tailCompose T q k (y q)‖ ≤ ∑' j, γ (j + q) := by
  have hrange : ∀ m : ℕ, ‖y (q + 1 + m) - tailCompose T q m (y q)‖ ≤
      ∑ j ∈ Finset.range (m + 1), γ (j + q) := fun m ↦ by
    induction m with
    | zero =>
      simpa only [zero_add, add_zero, Finset.sum_range_one, tailCompose_zero] using hy_step q
    | succ m ih =>
      have hidx1 : q + 1 + (m + 1) = (m + 1 + q) + 1 := by omega
      have hidx2 : q + m + 1 = m + 1 + q := by omega
      have hidx3 : q + 1 + m = m + 1 + q := by omega
      have hlip : ‖T (m + 1 + q) (y (m + 1 + q)) - T (m + 1 + q) (tailCompose T q m (y q))‖ ≤
          ‖y (q + 1 + m) - tailCompose T q m (y q)‖ := by
        have hd := (hT (m + 1 + q)).dist_le_mul (y (m + 1 + q)) (tailCompose T q m (y q))
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm, hidx3] using hd
      calc ‖y (q + 1 + (m + 1)) - tailCompose T q (m + 1) (y q)‖
          = ‖(y ((m + 1 + q) + 1) - T (m + 1 + q) (y (m + 1 + q))) +
              (T (m + 1 + q) (y (m + 1 + q)) - T (m + 1 + q) (tailCompose T q m (y q)))‖ := by
              rw [tailCompose_succ, hidx1, hidx2]
              congr 1
              abel
        _ ≤ ‖y ((m + 1 + q) + 1) - T (m + 1 + q) (y (m + 1 + q))‖ +
              ‖T (m + 1 + q) (y (m + 1 + q)) - T (m + 1 + q) (tailCompose T q m (y q))‖ :=
              norm_add_le _ _
        _ ≤ γ (m + 1 + q) + ‖y (q + 1 + m) - tailCompose T q m (y q)‖ := add_le_add
              (hy_step (m + 1 + q)) hlip
        _ ≤ γ (m + 1 + q) + ∑ j ∈ Finset.range (m + 1), γ (j + q) :=
              add_le_add_right ih _
        _ = ∑ j ∈ Finset.range (m + 2), γ (j + q) := by
              rw [add_comm, ← Finset.sum_range_succ]
  have hsum_q : Summable (fun j ↦ γ (j + q)) := hγ_sum.comp_injective (add_left_injective q)
  exact (hrange k).trans (hsum_q.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ hγ0 (j + q))

/-- Weak summable-error stability for nonexpansive operator sequences: if $C \subseteq H$ is
closed, $(T_k)_{k=0}^\infty$ are $1$-Lipschitz, every exact tail orbit $k \mapsto
(T_{q+k} \circ \dots \circ T_q)(u)$ converges weakly to a point of $C$, and $(y_k)$ satisfies
$\|y_{k+1} - T_k(y_k)\| \le \gamma_k$ with $\gamma_k \ge 0$ and $\sum_{k=0}^\infty \gamma_k <
\infty$, then $(y_k)$ converges weakly to a point of $C$. -/
theorem tendsto_toWeakSpace_of_inexact_tail_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    {T : ℕ → H → H} (hT : ∀ k, LipschitzWith 1 (T k))
    (htail : ∀ (u : H) (q : ℕ), ∃ z ∈ C,
      Tendsto (fun k ↦ toWeakSpace ℝ H (tailCompose T q k u)) atTop (𝓝 (toWeakSpace ℝ H z)))
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) {y : ℕ → H}
    (hy_step : ∀ k, ‖y (k + 1) - T k (y k)‖ ≤ γ k) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  classical
  choose z hzC hz_lim using fun q : ℕ ↦ htail (y q) q
  have htail_zero : Tendsto (fun q ↦ ∑' j, γ (j + q)) atTop (𝓝 0) := tendsto_sum_nat_add γ
  have hbdd_y : IsBounded (Set.range y) := by
    have hbdd_tail : IsBounded (Set.range fun k ↦ tailCompose T 0 k (y 0)) :=
      (hz_lim 0).isBounded_range_of_toWeakSpace
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd_tail
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max ‖y 0‖ (M + ∑' j, γ (j + 0)), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases k with _ | k
    · exact le_max_left _ _
    · have herr := norm_sub_tailCompose_le hT hγ0 hγ_sum hy_step 0 k
      have hidx : 0 + 1 + k = k + 1 := by omega
      rw [hidx] at herr
      have htri : ‖y (k + 1)‖ ≤
          ‖y (k + 1) - tailCompose T 0 k (y 0)‖ + ‖tailCompose T 0 k (y 0)‖ := by
        calc ‖y (k + 1)‖
            = ‖(y (k + 1) - tailCompose T 0 k (y 0)) + tailCompose T 0 k (y 0)‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖y (k + 1) - tailCompose T 0 k (y 0)‖ + ‖tailCompose T 0 k (y 0)‖ :=
              norm_add_le _ _
      have hMk : ‖tailCompose T 0 k (y 0)‖ ≤ M := hM _ (Set.mem_range_self k)
      exact (htri.trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨w, φ, hφ, hw_sub⟩ := Optimization.weakSeqClusterSet_nonempty_of_isBounded hbdd_y
  have hcauchy : ∀ f : StrongDual ℝ H, CauchySeq (fun k ↦ f (y k)) := by
    intro f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hq_lim : Tendsto (fun q ↦ (‖f‖ + 1) * ∑' j, γ (j + q)) atTop (𝓝 0) := by
      simpa only [mul_zero] using htail_zero.const_mul (‖f‖ + 1)
    obtain ⟨q, hq⟩ :=
      eventually_atTop.mp ((tendsto_order.mp hq_lim).2 (ε / 4) (by linarith))
    have hq_lt : (‖f‖ + 1) * ∑' j, γ (j + q) < ε / 4 := hq q le_rfl
    have hf_tail : Tendsto (fun k ↦ f (tailCompose T q k (y q))) atTop (𝓝 (f (z q))) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_lim q)) f
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf_tail (ε / 4) (by linarith)
    have hclose : ∀ n, q + 1 + K ≤ n → |f (y n) - f (z q)| < ε / 2 := fun n hn ↦ by
      let k : ℕ := n - (q + 1)
      have hn_eq : q + 1 + k = n := by omega
      have hk_ge : K ≤ k := by omega
      have herr := norm_sub_tailCompose_le hT hγ0 hγ_sum hy_step q k
      have htsum_nn : 0 ≤ ∑' j, γ (j + q) := tsum_nonneg fun j ↦ hγ0 (j + q)
      have hf_diff : |f (y n) - f (tailCompose T q k (y q))| ≤
          (‖f‖ + 1) * ∑' j, γ (j + q) := by
        rw [← hn_eq, ← map_sub, ← Real.norm_eq_abs]
        calc ‖f (y (q + 1 + k) - tailCompose T q k (y q))‖
            ≤ ‖f‖ * ‖y (q + 1 + k) - tailCompose T q k (y q)‖ := f.le_opNorm _
          _ ≤ ‖f‖ * ∑' j, γ (j + q) := mul_le_mul_of_nonneg_left herr (norm_nonneg _)
          _ ≤ (‖f‖ + 1) * ∑' j, γ (j + q) :=
              mul_le_mul_of_nonneg_right (by linarith) htsum_nn
      have hKt : |f (tailCompose T q k (y q)) - f (z q)| < ε / 4 := hK k hk_ge
      have htri := abs_add_le (f (y n) - f (tailCompose T q k (y q)))
        (f (tailCompose T q k (y q)) - f (z q))
      rw [sub_add_sub_cancel] at htri
      linarith
    refine ⟨q + 1 + K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have htri := abs_sub_le (f (y m)) (f (z q)) (f (y n))
    rw [abs_sub_comm (f (z q)) (f (y n))] at htri
    linarith [hclose m hm, hclose n hn]
  have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy f)
    have hf_sub : Tendsto (fun k ↦ f (y (φ k))) atTop (𝓝 (f w)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_sub) f
    have hLw : L = f w := tendsto_nhds_unique (hL.comp hφ.tendsto_atTop) hf_sub
    rwa [hLw] at hL
  have hz_bound : ∀ q : ℕ, ‖w - z q‖ ≤ ∑' j, γ (j + q) := fun q ↦ by
    let f₀ : StrongDual ℝ H := innerSL ℝ (w - z q)
    have hwy : Tendsto (fun k ↦ f₀ (y (q + 1 + k))) atTop (𝓝 (f₀ w)) := by
      have hshift : Tendsto (fun k : ℕ ↦ q + 1 + k) atTop atTop := by
        simpa only [add_comm] using tendsto_add_atTop_nat (q + 1)
      exact ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) f₀).comp hshift
    have htz : Tendsto (fun k ↦ f₀ (tailCompose T q k (y q))) atTop (𝓝 (f₀ (z q))) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_lim q)) f₀
    have hsub : Tendsto (fun k ↦ ⟪w - z q, y (q + 1 + k) - tailCompose T q k (y q)⟫_ℝ)
        atTop (𝓝 (‖w - z q‖ ^ 2)) := by
      have hid : f₀ w - f₀ (z q) = ‖w - z q‖ ^ 2 := by
        simp only [f₀, innerSL_apply_apply, ← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [← hid]
      exact (hwy.sub htz).congr fun k ↦ by simp only [f₀, innerSL_apply_apply, inner_sub_right]
    have hle_ev : ∀ k, ⟪w - z q, y (q + 1 + k) - tailCompose T q k (y q)⟫_ℝ ≤
        ‖w - z q‖ * ∑' j, γ (j + q) := fun k ↦ by
      have hcs := real_inner_le_norm (w - z q) (y (q + 1 + k) - tailCompose T q k (y q))
      have herr := norm_sub_tailCompose_le hT hγ0 hγ_sum hy_step q k
      exact hcs.trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
    have hsq_le : ‖w - z q‖ ^ 2 ≤ ‖w - z q‖ * ∑' j, γ (j + q) :=
      le_of_tendsto hsub (Eventually.of_forall hle_ev)
    rcases eq_or_lt_of_le (norm_nonneg (w - z q)) with h0 | hpos
    · rw [← h0]
      exact tsum_nonneg fun j ↦ hγ0 (j + q)
    · rw [sq] at hsq_le
      exact le_of_mul_le_mul_left hsq_le hpos
  have hz_strong : Tendsto z atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) htail_zero
    simpa only [norm_sub_rev] using hz_bound q
  exact ⟨w, hC_closed.mem_of_tendsto hz_strong (Eventually.of_forall hzC), hw_weak⟩

/-- Strong summable-error stability for nonexpansive operator sequences: if $C \subseteq H$ is
closed, $(T_k)_{k=0}^\infty$ are $1$-Lipschitz, every exact tail orbit $k \mapsto
(T_{q+k} \circ \dots \circ T_q)(u)$ converges strongly to a point of $C$, and $(y_k)$ satisfies
$\|y_{k+1} - T_k(y_k)\| \le \gamma_k$ with $\gamma_k \ge 0$ and $\sum_{k=0}^\infty \gamma_k <
\infty$, then $(y_k)$ converges strongly to a point of $C$. -/
theorem tendsto_of_inexact_tail_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C) {T : ℕ → H → H}
    (hT : ∀ k, LipschitzWith 1 (T k))
    (htail : ∀ (u : H) (q : ℕ), ∃ z ∈ C, Tendsto (fun k ↦ tailCompose T q k u) atTop (𝓝 z))
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) {y : ℕ → H}
    (hy_step : ∀ k, ‖y (k + 1) - T k (y k)‖ ≤ γ k) :
    ∃ z ∈ C, Tendsto y atTop (𝓝 z) := by
  classical
  choose z hzC hz_lim using fun q : ℕ ↦ htail (y q) q
  have htail_zero : Tendsto (fun q ↦ ∑' j, γ (j + q)) atTop (𝓝 0) := tendsto_sum_nat_add γ
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq⟩ :=
      eventually_atTop.mp ((tendsto_order.mp htail_zero).2 (ε / 4) (by linarith))
    have hq_lt : ∑' j, γ (j + q) < ε / 4 := hq q le_rfl
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hz_lim q) (ε / 4) (by linarith)
    have hclose : ∀ n, q + 1 + K ≤ n → ‖y n - z q‖ < ε / 2 := fun n hn ↦ by
      let k : ℕ := n - (q + 1)
      have hn_eq : q + 1 + k = n := by omega
      have hk_ge : K ≤ k := by omega
      have herr := norm_sub_tailCompose_le hT hγ0 hγ_sum hy_step q k
      have hKt : ‖tailCompose T q k (y q) - z q‖ < ε / 4 := by
        simpa only [dist_eq_norm] using hK k hk_ge
      calc ‖y n - z q‖
          ≤ ‖y (q + 1 + k) - tailCompose T q k (y q)‖ +
              ‖tailCompose T q k (y q) - z q‖ := by
            rw [← hn_eq]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ∑' j, γ (j + q) + ε / 4 := add_lt_add_of_le_of_lt herr hKt
        _ < ε / 2 := by linarith
    refine ⟨q + 1 + K, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub (y m) (z q) (y n)
    rw [norm_sub_rev (z q) (y n)] at htri
    linarith [hclose m hm, hclose n hn]
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_bound : ∀ q : ℕ, ‖w - z q‖ ≤ ∑' j, γ (j + q) := fun q ↦ by
    have hshift : Tendsto (fun k : ℕ ↦ q + 1 + k) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat (q + 1)
    have hdiff_lim : Tendsto (fun k ↦ ‖y (q + 1 + k) - tailCompose T q k (y q)‖)
        atTop (𝓝 ‖w - z q‖) :=
      ((hw_lim.comp hshift).sub (hz_lim q)).norm
    exact le_of_tendsto hdiff_lim
      (Eventually.of_forall fun k ↦ norm_sub_tailCompose_le hT hγ0 hγ_sum hy_step q k)
  have hz_strong : Tendsto z atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) htail_zero
    simpa only [norm_sub_rev] using hz_bound q
  exact ⟨w, hC_closed.mem_of_tendsto hz_strong (Eventually.of_forall hzC), hw_lim⟩

end TailCompositionAndErrorStability

/-! ### Nonemptiness of the Hilbert Subdifferential -/

section SubdifferentialNonemptiness

/-- For a globally convex function $\varphi : H \to \mathbb{R}$ on a real Hilbert space that is
continuous at $x \in H$, the Hilbert subdifferential $\partial \varphi(x)$ is nonempty. -/
theorem nonempty_hilbertSubdiff_of_convex_continuousAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x : H} (hx : ContinuousAt φ x) :
    (Optimization.hilbertSubdiff φ x).Nonempty := by
  let epi : Set (H × ℝ) := {p | φ p.1 ≤ p.2}
  have hepi_conv : Convex ℝ epi := by
    intro p hp q hq a b ha hb hab
    change φ (a • p.1 + b • q.1) ≤ a * p.2 + b * q.2
    have h1 : φ (a • p.1 + b • q.1) ≤ a * φ p.1 + b * φ q.1 := by
      simpa only [smul_eq_mul] using hφ.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    have h2 : a * φ p.1 + b * φ q.1 ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    exact h1.trans h2
  obtain ⟨δ, hδ, hball_φ⟩ := Metric.tendsto_nhds_nhds.mp hx 1 zero_lt_one
  let U : Set (H × ℝ) := Metric.ball x δ ×ˢ Set.Ioi (φ x + 1)
  have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hU_sub : U ⊆ epi := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    change φ y ≤ t
    have hdist : |φ y - φ x| < 1 := by
      simpa only [Real.dist_eq] using hball_φ (Metric.mem_ball.mp hy)
    have hy_lt : φ y < φ x + 1 := by linarith [(abs_lt.mp hdist).2]
    exact (hy_lt.trans ht).le
  let p₀ : H × ℝ := (x, φ x + 2)
  have hp₀_U : p₀ ∈ U := ⟨Metric.mem_ball_self hδ, by change φ x + 1 < φ x + 2; linarith⟩
  have hnotmem : (x, φ x) ∉ interior epi := by
    intro hmem
    let g : ℝ → H × ℝ := fun t ↦ (x, φ x - t)
    have hg : Continuous g := continuous_const.prodMk (continuous_const.sub continuous_id)
    have hnhds : g ⁻¹' interior epi ∈ 𝓝 (0 : ℝ) :=
      hg.continuousAt.preimage_mem_nhds (by simpa [g] using isOpen_interior.mem_nhds hmem)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem_epi : g (ε / 2) ∈ epi := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith))
    change φ x ≤ φ x - ε / 2 at hmem_epi
    linarith
  obtain ⟨f, hf_int⟩ :=
    geometric_hahn_banach_open_point hepi_conv.interior isOpen_interior hnotmem
  have hf_epi : ∀ q ∈ epi, f q ≤ f (x, φ x) := by
    intro q hq
    have hseq : ∀ n : ℕ,
        f ((1 - ((n : ℝ) + 2)⁻¹) • q + ((n : ℝ) + 2)⁻¹ • p₀) < f (x, φ x) := by
      intro n
      let s : ℝ := ((n : ℝ) + 2)⁻¹
      have hs_pos : 0 < s := by positivity
      have hs_lt : s < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
      let r : H × ℝ := (1 - s) • q + s • p₀
      let V : Set (H × ℝ) := (fun z : H × ℝ ↦ s⁻¹ • (z - (1 - s) • q)) ⁻¹' U
      have hV_open : IsOpen V :=
        hU_open.preimage ((continuous_const_smul s⁻¹).comp (continuous_id.sub continuous_const))
      have hr_V : r ∈ V := by
        change s⁻¹ • (((1 - s) • q + s • p₀) - (1 - s) • q) ∈ U
        rw [add_sub_cancel_left, inv_smul_smul₀ hs_pos.ne']
        exact hp₀_U
      have hV_sub : V ⊆ epi := by
        intro z hz
        let u : H × ℝ := s⁻¹ • (z - (1 - s) • q)
        have hu_epi : u ∈ epi := hU_sub hz
        have hz_eq : z = (1 - s) • q + s • u := by
          dsimp only [u]
          rw [smul_inv_smul₀ hs_pos.ne']
          abel
        rw [hz_eq]
        exact hepi_conv hq hu_epi (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel 1 s)
      exact hf_int r (mem_interior.mpr ⟨V, hV_sub, hV_open, hr_V⟩)
    have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hgt : ε⁻¹ < (n : ℝ) + 2 := by
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (inv_lt_comm₀ hε (by positivity)).mp hgt
    have hlim : Tendsto (fun n : ℕ ↦ f ((1 - ((n : ℝ) + 2)⁻¹) • q + ((n : ℝ) + 2)⁻¹ • p₀))
        atTop (𝓝 (f q)) := by
      have harg : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • q + ((n : ℝ) + 2)⁻¹ • p₀)
          atTop (𝓝 q) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • q)
            atTop (𝓝 (((1 : ℝ) - 0) • q)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim).smul_const q
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • p₀) atTop (𝓝 ((0 : ℝ) • p₀)) :=
          hinv_lim.smul_const p₀
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1.add h2
      exact (f.continuous.tendsto q).comp harg
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hseq n).le)
  have hp₀_int : p₀ ∈ interior epi := interior_maximal hU_sub hU_open hp₀_U
  have hf_p₀ : f p₀ < f (x, φ x) := hf_int p₀ hp₀_int
  have hp₀_split : p₀ = (x, φ x) + (2 : ℝ) • ((0 : H), (1 : ℝ)) :=
    Prod.ext (by simp [p₀]) (by simp [p₀])
  have hf01_neg : f (0, 1) < 0 := by
    rw [hp₀_split, map_add, map_smul, smul_eq_mul] at hf_p₀
    linarith
  let c : ℝ := -f (0, 1)
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let L : StrongDual ℝ H := c⁻¹ • f.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let g : H := (InnerProductSpace.toDual ℝ H).symm L
  refine ⟨g, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  have hy_epi : (y, φ y) ∈ epi := by
    change φ y ≤ φ y
    exact le_rfl
  have hfy : f (y, φ y) ≤ f (x, φ x) := hf_epi (y, φ y) hy_epi
  have hdiff : (y, φ y) - (x, φ x) = (y - x, (0 : ℝ)) + (φ y - φ x) • ((0 : H), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  have hf_sub : f (y - x, 0) - c * (φ y - φ x) ≤ 0 := by
    have h1 : f ((y, φ y) - (x, φ x)) ≤ 0 := by rw [map_sub]; linarith
    rw [hdiff, map_add, map_smul, smul_eq_mul] at h1
    dsimp only [c]
    linarith
  have hinner : ⟪g, y - x⟫_ℝ = c⁻¹ * f (y - x, 0) := by
    dsimp only [g]
    rw [InnerProductSpace.toDual_symm_apply]
    simp [L]
  rw [hinner]
  have hdiv : c⁻¹ * f (y - x, 0) ≤ φ y - φ x := by
    have hmul := mul_le_mul_of_nonneg_left (show f (y - x, 0) ≤ c * (φ y - φ x) by linarith)
      (inv_nonneg.mpr hc_pos.le)
    rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hmul
  linarith

end SubdifferentialNonemptiness

end Papers.arxiv_2507_00717
