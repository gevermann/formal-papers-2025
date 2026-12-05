module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Papers.arxiv_2506_17990.KrasnoselskijIteration
public import Papers.arxiv_2506_17990.NormsAndMajorants
public import Papers.arxiv_2506_17990.RademacherJacobian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Nonlinear Consensus in Monotone Multi-Agent Systems

This module formalizes Section 5 of Deplano, Grammatico, and Franceschelli,
*Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone Dynamical Systems*
(`arXiv:2506.17990v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
reusing the canonical `Digraph.IsQuasiStronglyConnected`, `Digraph.ofArcSet`, `krasnoselskiiAvg`,
`Function.fixedPoints`, `Matrix.weightedInfNorm`, and `Complementarity.jacobianMatrix`.

## Main declarations

- **Multi-agent operators and consensus subspace**:
  `masLaplacianOp`, `masLaplacianOp_def`, `masLaplacianOp_apply`,
  `masLaplacianOp_eq_diagonal_mul_sub_mul_diagonal`, `masConsensusOp`, `masConsensusOp_def`,
  `masConsensusOp_apply`, `krasnoselskiiAvg_masConsensusOp_apply`, `consensusSet`,
  `consensusSet_def`, `mem_consensusSet_iff`, `mem_consensusSet_iff_all_eq`.
- **Rademacher and measure-theoretic bridges**:
  `monotone_iff_ae_deriv_nonneg`, `eq_zero_of_monotone_of_ae_ne_zero_nhd`.
- **Theorem 6**:
  `thm_consensus_DT_part1`, `thm_consensus_DT_part2`.
- **Jacobian proof-step counterexample and sub-unit non-vacuity witness**:
  `thm_consensus_DT_jacobian_step_counterexample`, `thm_consensus_DT_subone_nonvacuous_fin_two`.

## Source correspondence

- Section 5:
  - Eq. (36)–(38): `masLaplacianOp`, `masConsensusOp`,
    `krasnoselskiiAvg_masConsensusOp_apply`, `consensusSet`.
  - Theorem 6: `thm_consensus_DT_part1`,
    `thm_consensus_DT_part2`, `thm_consensus_DT_jacobian_step_counterexample`,
    `thm_consensus_DT_subone_nonvacuous_fin_two`.

## Formalization Notes

- In the proof of Theorem 6, the intermediate claim that
  $D\mathsf{T}^\pm(c\mathbf{1})$ has a simple eigenvalue $\lambda = 1$ under condition $(ii)$
  requires $f'_{ij}(0) > 0$ and fails in general, whereas Theorem 6 itself remains true and is
  proved via extremal propagation along directed walks to the globally reachable root
  (`thm_consensus_DT_part2`, `thm_consensus_DT_jacobian_step_counterexample`).
-/

public section

noncomputable section

open Complementarity Filter Matrix MeasureTheory Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Multi-Agent Laplacian, Consensus Operator, and Consensus Subspace -/

/-- The relative-state matrix operator $\mathcal{L}(\boldsymbol{x}) = \mathrm{diag}(\boldsymbol{x})
A - A \mathrm{diag}(\boldsymbol{x})$, whose $(i, j)$ entry is $A_{ij}(x_i - x_j)$. -/
def masLaplacianOp {n : Type*} (A : Matrix n n ℝ) (x : n → ℝ) : Matrix n n ℝ :=
  fun i j ↦ A i j * (x i - x j)

/-- Definitional expansion of `masLaplacianOp`. -/
theorem masLaplacianOp_def {n : Type*} (A : Matrix n n ℝ) (x : n → ℝ) :
    masLaplacianOp A x = fun i j ↦ A i j * (x i - x j) := by rfl

/-- Entrywise evaluation of `masLaplacianOp`. -/
@[simp, grind =]
theorem masLaplacianOp_apply {n : Type*} (A : Matrix n n ℝ) (x : n → ℝ) (i j : n) :
    masLaplacianOp A x i j = A i j * (x i - x j) := by rfl

/-- Matrix-product identity $\mathcal{L}(\boldsymbol{x}) = \mathrm{diag}(\boldsymbol{x}) A - A
\mathrm{diag}(\boldsymbol{x})$. -/
theorem masLaplacianOp_eq_diagonal_mul_sub_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) :
    masLaplacianOp A x = Matrix.diagonal x * A - A * Matrix.diagonal x := by
  ext i j
  simp only [masLaplacianOp_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The multi-agent consensus operator $\mathsf{T}(\boldsymbol{x})_i = x_i - \sum_{j} A_{ij}
f_{ij}(x_i - x_j)$ in Eq. (36)–(38). -/
def masConsensusOp {n : Type*} [Fintype n] (A : Matrix n n ℝ) (f : n → n → ℝ → ℝ)
    (x : n → ℝ) : n → ℝ :=
  fun i ↦ x i - ∑ j : n, A i j * f i j (x i - x j)

/-- Definitional expansion of `masConsensusOp`. -/
theorem masConsensusOp_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (f : n → n → ℝ → ℝ) :
    masConsensusOp A f = fun x i ↦ x i - ∑ j : n, A i j * f i j (x i - x j) := by rfl

/-- Pointwise evaluation of `masConsensusOp`. -/
@[simp, grind =]
theorem masConsensusOp_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (f : n → n → ℝ → ℝ)
    (x : n → ℝ) (i : n) :
    masConsensusOp A f x i = x i - ∑ j : n, A i j * f i j (x i - x j) := by rfl

/-- The $\theta$-Krasnoselskij iterate of `masConsensusOp A f` expands to the discrete-time
consensus update in Eq. (36). -/
theorem krasnoselskiiAvg_masConsensusOp_apply {n : Type*} [Fintype n] (θ : ℝ)
    (A : Matrix n n ℝ) (f : n → n → ℝ → ℝ) (x : n → ℝ) (i : n) :
    krasnoselskiiAvg θ (masConsensusOp A f) x i =
      x i - θ * ∑ j : n, A i j * f i j (x i - x j) := by
  simp only [krasnoselskiiAvg_apply, masConsensusOp_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The consensus subspace $\mathcal{C} = \{\alpha \mathbf{1}_n \mid \alpha \in \mathbb{R}\}$. -/
def consensusSet (n : Type*) : Set (n → ℝ) :=
  {x | ∃ α : ℝ, x = fun _ ↦ α}

/-- Definitional expansion of `consensusSet`. -/
theorem consensusSet_def (n : Type*) : consensusSet n = {x | ∃ α : ℝ, x = fun _ ↦ α} := by rfl

/-- Membership characterization for `consensusSet`. -/
@[simp, grind =]
theorem mem_consensusSet_iff {n : Type*} {x : n → ℝ} :
    x ∈ consensusSet n ↔ ∃ α : ℝ, x = fun _ ↦ α := Iff.rfl

/-- On a nonempty index type, a vector belongs to `consensusSet n` if and only if all its entries
are equal. -/
theorem mem_consensusSet_iff_all_eq {n : Type*} [Nonempty n] {x : n → ℝ} :
    x ∈ consensusSet n ↔ ∀ i j : n, x i = x j := by
  constructor
  · rintro ⟨α, rfl⟩ i j; rfl
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact ⟨x i₀, funext fun i ↦ h i i₀⟩

/-! ### 2. Rademacher and Measure-Theoretic Bridges for Lipschitz Functions -/

/-- A Lipschitz function $g : \mathbb{R} \to \mathbb{R}$ is monotone if and only if
$g'(s) \ge 0$ for Lebesgue-almost every $s \in \mathbb{R}$. -/
theorem monotone_iff_ae_deriv_nonneg {C : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith C g) :
    Monotone g ↔ ∀ᵐ s ∂volume, 0 ≤ deriv g s := by
  constructor
  · intro hg_mono
    refine Eventually.of_forall fun s ↦ ?_
    by_cases hd : DifferentiableAt ℝ g s
    · have h_tend :
          Tendsto (fun t : ℝ ↦ t⁻¹ • (g (s + t) - g s)) (𝓝[>] 0) (𝓝 (deriv g s)) := by
        simpa using hd.hasDerivAt.tendsto_slope_zero_right
      have h_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (g (s + t) - g s) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hg_mono (by linarith)))
      exact ge_of_tendsto h_tend h_nonneg
    · rw [deriv_zero_of_not_differentiableAt hd]
  · intro h_ae a b hab
    let F : (Fin 1 → ℝ) → ℝ := fun z ↦ g (z 0)
    have hF_lip : LipschitzWith C F := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      exact (hg.dist_le_mul (x 0) (y 0)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) C.coe_nonneg)
    have h_ae_pi : ∀ᵐ z : Fin 1 → ℝ ∂volume, 0 ≤ deriv g (z 0) := by
      have h :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving.ae h_ae
      simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] at h
      convert h
    let v : Fin 1 → ℝ := fun _ ↦ a - b
    have hv0 : v 0 = a - b := rfl
    have h_ae_ld : ∀ᵐ z ∂volume, lineDeriv ℝ F z v ≤ 0 := by
      filter_upwards [hF_lip.ae_differentiableAt, h_ae_pi] with z hzF hz_deriv
      let ι : ℝ →L[ℝ] (Fin 1 → ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun _ : Fin 1 ↦ (1 : ℝ))
      have hz_eq : ι (z 0) = z := by
        ext i; simp [ι, Subsingleton.elim i 0]
      have hF_at_ι : DifferentiableAt ℝ F (ι (z 0)) := by rw [hz_eq]; exact hzF
      have hg_eq : F ∘ ι = g := by ext t; simp [F, ι]
      have hg_diff : DifferentiableAt ℝ g (z 0) :=
        hg_eq ▸ hF_at_ι.comp (z 0) ι.differentiableAt
      let π0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
      have hF_fderiv : HasFDerivAt F (deriv g (z 0) • π0) z :=
        hg_diff.hasDerivAt.comp_hasFDerivAt z π0.hasFDerivAt
      rw [hF_fderiv.differentiableAt.lineDeriv_eq_fderiv, hF_fderiv.fderiv]
      simp only [smul_apply, smul_eq_mul, π0, ContinuousLinearMap.proj_apply, hv0]
      exact mul_nonpos_of_nonneg_of_nonpos hz_deriv (sub_nonpos.mpr hab)
    have h_sub := sub_le_of_ae_lineDeriv_le hF_lip v 0 h_ae_ld (fun _ ↦ b)
    have h_add : (fun _ : Fin 1 ↦ b) + v = fun _ ↦ a := by
      ext i; simp [v]
    rw [h_add] at h_sub
    change g a - g b ≤ 0 at h_sub
    linarith

/-- If $g : \mathbb{R} \to \mathbb{R}$ is monotone, satisfies $g(0) = 0$, and is nonzero almost
everywhere on an open neighborhood $(-\varepsilon, \varepsilon)$ of $0$, then $0$ is the unique
zero of $g$. -/
theorem eq_zero_of_monotone_of_ae_ne_zero_nhd {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_zero : g 0 = 0) (hg_nhd : ∃ ε > 0, ∀ᵐ s ∂volume, s ∈ Set.Ioo (-ε) ε → g s ≠ 0) :
    ∀ s : ℝ, g s = 0 → s = 0 := by
  obtain ⟨ε, hε, h_ae⟩ := hg_nhd
  have hnull : volume {t : ℝ | t ∈ Set.Ioo (-ε) ε ∧ g t = 0} = 0 := by
    rw [ae_iff] at h_ae
    convert h_ae using 2
    ext t
    simp [not_imp, and_comm, and_assoc]
  intro s hs
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · set m : ℝ := max s (-ε)
    have hm_neg : m < 0 := max_lt hlt (neg_lt_zero.mpr hε)
    have hsub : Set.Ioo m 0 ⊆ {t : ℝ | t ∈ Set.Ioo (-ε) ε ∧ g t = 0} := by
      intro t ht
      refine ⟨⟨(le_max_right s (-ε)).trans_lt ht.1, ht.2.trans hε⟩, ?_⟩
      have h1 : g s ≤ g t := hg_mono ((le_max_left s (-ε)).trans ht.1.le)
      have h2 : g t ≤ g 0 := hg_mono ht.2.le
      exact le_antisymm (h2.trans_eq hg_zero) (hs ▸ h1)
    have hvol0 : volume (Set.Ioo m 0) = 0 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  · rfl
  · set m : ℝ := min s ε
    have hm_pos : 0 < m := lt_min hgt hε
    have hsub : Set.Ioo 0 m ⊆ {t : ℝ | t ∈ Set.Ioo (-ε) ε ∧ g t = 0} := by
      intro t ht
      refine ⟨⟨(neg_lt_zero.mpr hε).trans ht.1, ht.2.trans_le (min_le_right s ε)⟩, ?_⟩
      have h1 : g 0 ≤ g t := hg_mono ht.1.le
      have h2 : g t ≤ g s := hg_mono (ht.2.le.trans (min_le_left s ε))
      exact le_antisymm (h2.trans_eq hs) (hg_zero ▸ h1)
    have hvol0 : volume (Set.Ioo 0 m) = 0 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith

/-! ### 3. Theorem 6: Discrete-Time Consensus in Monotone Multi-Agent Systems -/

/-- **Theorem 6, Part 1**: for a discrete-time
multi-agent system on $n \ge 1$ agents with $\{0, 1\}$ adjacency matrix $A$ ($A_{ii} = 0$) and
$L$-Lipschitz local interaction rules $f_{ij}$ ($L \ge 0$, $L \max_i |\mathcal{N}_i| > 0$)
satisfying $f'_{ij} \ge 0$ a.e., the averaged operator $\mathsf{T}_{1/(L\max_i |\mathcal{N}_i|)}$
is weakly contractive with respect to $\|\cdot\|_\infty$ and $\mathsf{T}$ is $(\max(0, L\max_i
|\mathcal{N}_i| - 1), 0)$-enriched weakly contractive with respect to $\|\cdot\|_\infty$.
Consequently, whenever $\mathrm{fix}(\mathsf{T}) \ne \emptyset$, for every $\theta \in (0, 1 /
(L \max_i |\mathcal{N}_i|))$ and every initial state $\boldsymbol{x}(0) \in \mathbb{R}^n$, the
consensus iteration converges to an equilibrium point $\bar{\boldsymbol{x}} \in
\mathrm{fix}(\mathsf{T})$. -/
theorem thm_consensus_DT_part1 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA01 : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1) (hAdiag : ∀ i : Fin n, A i i = 0)
    {L : ℝ} (hL : 0 ≤ L) (f : Fin n → Fin n → ℝ → ℝ)
    (hf_lip : ∀ i j : Fin n, LipschitzWith ⟨L, hL⟩ (f i j))
    (hf_deriv : ∀ i j : Fin n, ∀ᵐ s ∂volume, 0 ≤ deriv (f i j) s)
    (hLdeg :
      0 < L * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j : Fin n, A i j)) :
    let maxDeg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j : Fin n, A i j)
    let η : Fin n → ℝ := fun _ ↦ 1
    IsWeightedInfWeaklyContractive η
        (krasnoselskiiAvg (1 / (L * maxDeg)) (masConsensusOp A f)) ∧
      IsWeightedInfEnrichedWeaklyContractive η (max 0 (L * maxDeg - 1)) 0 (masConsensusOp A f) ∧
      ((Function.fixedPoints (masConsensusOp A f)).Nonempty →
        ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (1 / (L * maxDeg)) → ∀ (x₀ : Fin n → ℝ),
          ∃ xBar ∈ Function.fixedPoints (masConsensusOp A f),
            Tendsto (fun k ↦ (krasnoselskiiAvg θ (masConsensusOp A f))^[k] x₀) atTop
              (nhds xBar)) := by
  intro maxDeg η
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun _ ↦ zero_lt_one
  have hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j := by
    intro i j
    rcases hA01 i j with h0 | h1 <;> linarith
  have hf_mono : ∀ i j : Fin n, Monotone (f i j) :=
    fun i j ↦ (monotone_iff_ae_deriv_nonneg (hf_lip i j)).mpr (hf_deriv i j)
  let μ : ℝ := L * maxDeg
  have hμ_pos : 0 < μ := hLdeg
  let S : (Fin n → ℝ) → (Fin n → ℝ) := krasnoselskiiAvg (1 / μ) (masConsensusOp A f)
  have hS_weak : IsWeightedInfWeaklyContractive η S := by
    refine (isWeightedInfWeaklyContractive_def η S).mpr
      ((isWeightedInfLipschitz_def η 1 S).mpr ⟨zero_le_one, fun x y ↦ ?_⟩)
    rw [one_mul]
    set r : ℝ := Matrix.weightedInfNorm η (x - y)
    have hr_nonneg : 0 ≤ r := Matrix.weightedInfNorm_nonneg η (x - y)
    have hxy_le : ∀ k : Fin n, |x k - y k| ≤ r := by
      intro k
      have hk := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) k
      change |x k - y k| ≤ r * 1 at hk
      rwa [mul_one] at hk
    rw [weightedInfNorm_le_iff_mul hη hr_nonneg]
    intro i
    dsimp only [η]
    rw [mul_one, Pi.sub_apply]
    have h_deg_le : ∑ j : Fin n, A i j ≤ maxDeg :=
      Finset.le_sup' (fun k : Fin n ↦ ∑ j : Fin n, A k j) (Finset.mem_univ i)
    let q : Fin n → ℝ := fun j ↦
      if x i - x j = y i - y j then 0
      else (f i j (x i - x j) - f i j (y i - y j)) / ((x i - x j) - (y i - y j))
    have hq_mem : ∀ j : Fin n, q j ∈ Set.Icc 0 L := by
      intro j
      dsimp only [q]
      split_ifs with hst
      · exact ⟨le_refl 0, hL⟩
      · set s := x i - x j
        set t := y i - y j
        rcases lt_trichotomy t s with hlt | heq | hgt
        · have hst_pos : 0 < s - t := sub_pos.mpr hlt
          have hmono_le : 0 ≤ f i j s - f i j t := sub_nonneg.mpr (hf_mono i j hlt.le)
          have hlip_le : f i j s - f i j t ≤ L * (s - t) := by
            have h1 := (hf_lip i j).dist_le_mul s t
            rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hmono_le, abs_of_pos hst_pos] at h1
            exact h1
          exact ⟨div_nonneg hmono_le hst_pos.le, (div_le_iff₀ hst_pos).mpr hlip_le⟩
        · exact absurd heq.symm hst
        · have hts_pos : 0 < t - s := sub_pos.mpr hgt
          have hmono_le : 0 ≤ f i j t - f i j s := sub_nonneg.mpr (hf_mono i j hgt.le)
          have hlip_le : f i j t - f i j s ≤ L * (t - s) := by
            have h1 := (hf_lip i j).dist_le_mul t s
            rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hmono_le, abs_of_pos hts_pos] at h1
            exact h1
          have h_symm : (f i j s - f i j t) / (s - t) = (f i j t - f i j s) / (t - s) := by
            have h1 : s - t = -(t - s) := by ring
            have h2 : f i j s - f i j t = -(f i j t - f i j s) := by ring
            rw [h1, h2, neg_div_neg_eq]
          rw [h_symm]
          exact ⟨div_nonneg hmono_le hts_pos.le, (div_le_iff₀ hts_pos).mpr hlip_le⟩
    have hf_diff : ∀ j : Fin n,
        f i j (x i - x j) - f i j (y i - y j) = q j * ((x i - x j) - (y i - y j)) := by
      intro j
      dsimp only [q]
      split_ifs with hst
      · rw [hst]; ring
      · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hst)).symm
    let w : Fin n → ℝ := fun j ↦ (1 / μ) * (A i j * q j)
    have hw_nonneg : ∀ j : Fin n, 0 ≤ w j := fun j ↦
      mul_nonneg (one_div_nonneg.mpr hμ_pos.le) (mul_nonneg (hA_nonneg i j) (hq_mem j).1)
    have hw_sum_le : ∑ j : Fin n, w j ≤ 1 := by
      have hsum_erase : ∑ j : Fin n, A i j * q j = ∑ j ∈ Finset.univ.erase i, A i j * q j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * q j) (Finset.mem_univ i),
          hAdiag i, zero_mul, zero_add]
      have hdeg_erase : ∑ j : Fin n, A i j = ∑ j ∈ Finset.univ.erase i, A i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i),
          hAdiag i, zero_add]
      have hsum_le : ∑ j : Fin n, A i j * q j ≤ L * ∑ j : Fin n, A i j := by
        rw [hsum_erase, hdeg_erase, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm L (A i j)]
        exact mul_le_mul_of_nonneg_left (hq_mem j).2 (hA_nonneg i j)
      calc
        ∑ j : Fin n, w j = (1 / μ) * ∑ j : Fin n, A i j * q j := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / μ) * (L * ∑ j : Fin n, A i j) :=
            mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hμ_pos.le)
        _ ≤ (1 / μ) * (L * maxDeg) := by
            gcongr
        _ = 1 := one_div_mul_cancel hμ_pos.ne'
    have h1w_nonneg : 0 ≤ 1 - ∑ j : Fin n, w j := sub_nonneg.mpr hw_sum_le
    have h_decomp : S x i - S y i =
        (1 - ∑ j : Fin n, w j) * (x i - y i) + ∑ j : Fin n, w j * (x j - y j) := by
      simp only [S, krasnoselskiiAvg_masConsensusOp_apply]
      have h_sub_sum :
          (1 / μ) * (∑ j : Fin n, A i j * f i j (x i - x j) -
            ∑ j : Fin n, A i j * f i j (y i - y j)) =
            ∑ j : Fin n, w j * ((x i - y i) - (x j - y j)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_sub, hf_diff j]
        dsimp only [w]; ring
      have h_split : ∑ j : Fin n, w j * ((x i - y i) - (x j - y j)) =
          (∑ j : Fin n, w j) * (x i - y i) - ∑ j : Fin n, w j * (x j - y j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linarith
    rw [h_decomp]
    calc
      |(1 - ∑ j : Fin n, w j) * (x i - y i) + ∑ j : Fin n, w j * (x j - y j)|
        ≤ |(1 - ∑ j : Fin n, w j) * (x i - y i)| + |∑ j : Fin n, w j * (x j - y j)| :=
          abs_add_le _ _
      _ ≤ (1 - ∑ j : Fin n, w j) * |x i - y i| + ∑ j : Fin n, |w j * (x j - y j)| := by
          rw [abs_mul, abs_of_nonneg h1w_nonneg]
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = (1 - ∑ j : Fin n, w j) * |x i - y i| + ∑ j : Fin n, w j * |x j - y j| := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nonneg j)]
      _ ≤ (1 - ∑ j : Fin n, w j) * r + ∑ j : Fin n, w j * r := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hxy_le i) h1w_nonneg) ?_
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy_le j) (hw_nonneg j)
      _ = (1 - ∑ j : Fin n, w j) * r + (∑ j : Fin n, w j) * r := by rw [← Finset.sum_mul]
      _ = r := by ring
  have h_ewc :
      IsWeightedInfEnrichedWeaklyContractive η (max 0 (L * maxDeg - 1)) 0 (masConsensusOp A f) := by
    by_cases hμ1 : 1 ≤ μ
    · have hmax : max 0 (μ - 1) = μ - 1 := max_eq_right (sub_nonneg.mpr hμ1)
      change IsWeightedInfEnrichedWeaklyContractive η (max 0 (μ - 1)) 0 (masConsensusOp A f)
      rw [hmax]
      have hb0 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ1
      have hc0 : (0 : ℝ) ∈ Set.Icc 0 (μ - 1 + 1) := ⟨le_refl 0, by linarith⟩
      rw [isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg
        η hb0 hc0 (masConsensusOp A f)]
      have h_eq : (1 - 0 / (μ - 1 + 1) : ℝ) = 1 := by simp
      have h_step : μ - 1 + 1 = μ := by ring
      rw [h_eq, h_step]
      exact (isWeightedInfWeaklyContractive_def η S).mp hS_weak
    · push Not at hμ1
      have hmax : max 0 (μ - 1) = 0 := max_eq_left (sub_nonpos.mpr hμ1.le)
      change IsWeightedInfEnrichedWeaklyContractive η (max 0 (μ - 1)) 0 (masConsensusOp A f)
      rw [hmax, isWeightedInfEnrichedWeaklyContractive_zero_zero_iff]
      refine (isWeightedInfWeaklyContractive_def η _).mpr
        ((isWeightedInfLipschitz_def η 1 _).mpr ⟨zero_le_one, fun x y ↦ ?_⟩)
      rw [one_mul]
      have hT_eq : masConsensusOp A f = krasnoselskiiAvg μ S := by
        dsimp only [S]
        rw [krasnoselskiiAvg_krasnoselskiiAvg, mul_one_div_cancel hμ_pos.ne', krasnoselskiiAvg_one]
      have hdiff : masConsensusOp A f x - masConsensusOp A f y =
          (1 - μ) • (x - y) + μ • (S x - S y) := by
        rw [hT_eq, krasnoselskiiAvg_sub_krasnoselskiiAvg]
      have hS_lip := ((isWeightedInfLipschitz_def η 1 S).mp
        ((isWeightedInfWeaklyContractive_def η S).mp hS_weak)).2 x y
      rw [one_mul] at hS_lip
      calc
        Matrix.weightedInfNorm η (masConsensusOp A f x - masConsensusOp A f y)
          ≤ Matrix.weightedInfNorm η ((1 - μ) • (x - y)) +
              Matrix.weightedInfNorm η (μ • (S x - S y)) :=
            hdiff ▸ Matrix.weightedInfNorm_add_le η _ _
        _ = (1 - μ) * Matrix.weightedInfNorm η (x - y) +
              μ * Matrix.weightedInfNorm η (S x - S y) := by
            rw [Matrix.weightedInfNorm_smul, Matrix.weightedInfNorm_smul,
              abs_of_nonneg (sub_nonneg.mpr hμ1.le), abs_of_pos hμ_pos]
        _ ≤ (1 - μ) * Matrix.weightedInfNorm η (x - y) +
              μ * Matrix.weightedInfNorm η (x - y) := by
            gcongr
        _ = Matrix.weightedInfNorm η (x - y) := by ring
  refine ⟨hS_weak, h_ewc, fun hfix {θ} hθ x₀ ↦ ?_⟩
  have hS_ewc : IsWeightedInfEnrichedWeaklyContractive η 0 0 S :=
    (isWeightedInfEnrichedWeaklyContractive_zero_zero_iff η S).mpr hS_weak
  have hS_fix : (Function.fixedPoints S).Nonempty := by
    rwa [fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hμ_pos).ne' (masConsensusOp A f)]
  set α : ℝ := θ * μ
  have hα : α ∈ Set.Ioo (0 : ℝ) (1 / (0 + 1)) := by
    rw [zero_add, div_one]
    exact ⟨mul_pos hθ.1 hμ_pos, (lt_div_iff₀ hμ_pos).mp hθ.2⟩
  obtain ⟨xBar, hxBar_S, htend⟩ := thm_nonlin_bene_part_a hη hS_ewc hS_fix hα x₀
  have hxBar : xBar ∈ Function.fixedPoints (masConsensusOp A f) := by
    rwa [fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hμ_pos).ne' (masConsensusOp A f)] at hxBar_S
  have h_avg_eq : krasnoselskiiAvg α S = krasnoselskiiAvg θ (masConsensusOp A f) := by
    have hb_ne : (μ - 1) + 1 ≠ 0 := by linarith
    have h_eq := krasnoselskiiAvg_eq_krasnoselskiiAvg_div (θ := θ) (b := μ - 1) hb_ne
      (masConsensusOp A f)
    have h_step : μ - 1 + 1 = μ := by ring
    rw [h_step] at h_eq
    exact h_eq.symm
  rw [h_avg_eq] at htend
  exact ⟨xBar, hxBar, htend⟩

/-- **Theorem 6, Part 2**: if, in addition to the hypotheses of Part 1,
$(ii)$ $f_{ij}(0) = 0$ and $f_{ij} \ne 0$ almost everywhere in a neighborhood of $0$, and $(iii)$
the directed communication graph `Digraph.ofArcSet {p : Fin n × Fin n | A p.2 p.1 = 1}` is
quasi-strongly connected (`Digraph.IsQuasiStronglyConnected`), then $\mathrm{fix}(\mathsf{T}) =
\mathcal{C}$ (`consensusSet (Fin n)`), and for every $\theta \in (0, 1 / (L \max_i
|\mathcal{N}_i|))$ and every initial state $\boldsymbol{x}(0) \in \mathbb{R}^n$, the discrete-time
multi-agent system converges asymptotically to a consensus state $\bar{\boldsymbol{x}} \in
\mathcal{C}$. -/
theorem thm_consensus_DT_part2 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA01 : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1) (hAdiag : ∀ i : Fin n, A i i = 0)
    {L : ℝ} (hL : 0 ≤ L) (f : Fin n → Fin n → ℝ → ℝ)
    (hf_lip : ∀ i j : Fin n, LipschitzWith ⟨L, hL⟩ (f i j))
    (hf_deriv : ∀ i j : Fin n, ∀ᵐ s ∂volume, 0 ≤ deriv (f i j) s)
    (hLdeg :
      0 < L * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j : Fin n, A i j))
    (hf_ii : ∀ i j : Fin n,
      f i j 0 = 0 ∧ ∃ ε > 0, ∀ᵐ s ∂volume, s ∈ Set.Ioo (-ε) ε → f i j s ≠ 0)
    (hRoot : Digraph.IsQuasiStronglyConnected
      (Digraph.ofArcSet {p : Fin n × Fin n | A p.2 p.1 = 1})) :
    let maxDeg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ∑ j : Fin n, A i j)
    Function.fixedPoints (masConsensusOp A f) = consensusSet (Fin n) ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (1 / (L * maxDeg)) → ∀ (x₀ : Fin n → ℝ),
        ∃ xBar ∈ consensusSet (Fin n),
          Tendsto (fun k ↦ (krasnoselskiiAvg θ (masConsensusOp A f))^[k] x₀) atTop
            (nhds xBar) := by
  intro maxDeg
  have hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j := by
    intro i j
    rcases hA01 i j with h0 | h1 <;> linarith
  have hf_mono : ∀ i j : Fin n, Monotone (f i j) :=
    fun i j ↦ (monotone_iff_ae_deriv_nonneg (hf_lip i j)).mpr (hf_deriv i j)
  have hf_zero : ∀ i j : Fin n, f i j 0 = 0 := fun i j ↦ (hf_ii i j).1
  have hf_inj0 : ∀ i j : Fin n, ∀ s : ℝ, f i j s = 0 → s = 0 :=
    fun i j ↦ eq_zero_of_monotone_of_ae_ne_zero_nhd (hf_mono i j) (hf_ii i j).1 (hf_ii i j).2
  let D : Digraph (Fin n) := Digraph.ofArcSet {p : Fin n × Fin n | A p.2 p.1 = 1}
  have h_fix_eq : Function.fixedPoints (masConsensusOp A f) = consensusSet (Fin n) := by
    ext x
    constructor
    · intro hx
      have hsum0 : ∀ i : Fin n, ∑ j : Fin n, A i j * f i j (x i - x j) = 0 := by
        intro i
        have hi := congr_fun (Function.mem_fixedPoints_iff.mp hx) i
        simp only [masConsensusOp_apply] at hi
        linarith
      obtain ⟨r, hr⟩ := Digraph.isQuasiStronglyConnected_iff.mp hRoot
      set xMax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
      set xMin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
      obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
      have h_prop_max : ∀ u v : Fin n, Relation.ReflTransGen D.Adj u v →
          x v = xMax → x u = xMax := by
        intro u v huv
        induction huv using Relation.ReflTransGen.head_induction_on with
        | refl => intro hv; exact hv
        | @head a c hac _ ih =>
          intro hv
          have hc_max : x c = xMax := ih hv
          have h_nonneg : ∀ j ∈ Finset.univ, 0 ≤ A c j * f c j (x c - x j) := by
            intro j _
            have hxj_le : x j ≤ x c := hc_max ▸ Finset.le_sup' x (Finset.mem_univ j)
            have hf_nonneg : 0 ≤ f c j (x c - x j) :=
              hf_zero c j ▸ hf_mono c j (sub_nonneg.mpr hxj_le)
            exact mul_nonneg (hA_nonneg c j) hf_nonneg
          have h_zero : A c a * f c a (x c - x a) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg h_nonneg).mp (hsum0 c) a (Finset.mem_univ a)
          have hac' : A c a = 1 := (Digraph.ofArcSet_adj _ a c).mp hac
          rw [hac', one_mul] at h_zero
          have hsub0 : x c - x a = 0 := hf_inj0 c a _ h_zero
          linarith
      have h_prop_min : ∀ u v : Fin n, Relation.ReflTransGen D.Adj u v →
          x v = xMin → x u = xMin := by
        intro u v huv
        induction huv using Relation.ReflTransGen.head_induction_on with
        | refl => intro hv; exact hv
        | @head a c hac _ ih =>
          intro hv
          have hc_min : x c = xMin := ih hv
          have h_nonpos : ∀ j ∈ Finset.univ, A c j * f c j (x c - x j) ≤ 0 := by
            intro j _
            have hxj_ge : x c ≤ x j := hc_min ▸ Finset.inf'_le x (Finset.mem_univ j)
            have hf_nonpos : f c j (x c - x j) ≤ 0 :=
              hf_zero c j ▸ hf_mono c j (sub_nonpos.mpr hxj_ge)
            exact mul_nonpos_of_nonneg_of_nonpos (hA_nonneg c j) hf_nonpos
          have h_neg_nonneg : ∀ j ∈ Finset.univ, 0 ≤ -(A c j * f c j (x c - x j)) :=
            fun j hj ↦ neg_nonneg.mpr (h_nonpos j hj)
          have hsum_neg : ∑ j : Fin n, -(A c j * f c j (x c - x j)) = 0 := by
            rw [Finset.sum_neg_distrib, hsum0 c, neg_zero]
          have h_zero_neg :=
            (Finset.sum_eq_zero_iff_of_nonneg h_neg_nonneg).mp hsum_neg a (Finset.mem_univ a)
          have h_zero : A c a * f c a (x c - x a) = 0 := neg_eq_zero.mp h_zero_neg
          have hac' : A c a = 1 := (Digraph.ofArcSet_adj _ a c).mp hac
          rw [hac', one_mul] at h_zero
          have hsub0 : x c - x a = 0 := hf_inj0 c a _ h_zero
          linarith
      have hr_max : x r = xMax := h_prop_max r iMax (hr iMax) hiMax.symm
      have hr_min : x r = xMin := h_prop_min r iMin (hr iMin) hiMin.symm
      refine ⟨x r, funext fun i ↦ ?_⟩
      have hle : x i ≤ xMax := Finset.le_sup' x (Finset.mem_univ i)
      have hge : xMin ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
      linarith
    · rintro ⟨α, rfl⟩
      ext i
      simp [masConsensusOp_apply, hf_zero]
  refine ⟨h_fix_eq, fun {θ} hθ x₀ ↦ ?_⟩
  have hfix_ne : (Function.fixedPoints (masConsensusOp A f)).Nonempty := by
    rw [h_fix_eq]
    exact ⟨0, 0, rfl⟩
  obtain ⟨xBar, hxBar, h_tendsto⟩ :=
    (thm_consensus_DT_part1 A hA01 hAdiag hL f hf_lip hf_deriv hLdeg).2.2 hfix_ne hθ x₀
  rw [h_fix_eq] at hxBar
  exact ⟨xBar, hxBar, h_tendsto⟩

/-! ### 4. Jacobian Proof-Step Counterexample and Sub-Unit Non-Vacuity Witness -/

/-- **Theorem 6 Proof-Step Counterexample**: on $n = 2$ agents with symmetric $2$-cycle adjacency
matrix $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$ and saturated cubic
interaction rule $f_{ij}(s) = \max(-1, \min(1, s^3))$, all literal hypotheses of Theorem 6 hold
(with $L = 3$ and $\max_i |\mathcal{N}_i| = 1$), yet $f'_{ij}(0) = 0$ forces the Jacobian at the
origin to satisfy $D\mathsf{T}(\boldsymbol{0}) = I$ (which has eigenvalue $1$ of multiplicity $2$,
rather than a simple eigenvalue $1$). -/
theorem thm_consensus_DT_jacobian_step_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let f : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ s ↦ max (-1) (min 1 (s ^ 3))
    (∀ i j : Fin 2, A i j = 0 ∨ A i j = 1) ∧
      (∀ i : Fin 2, A i i = 0) ∧
      (∀ i j : Fin 2, LipschitzWith ⟨3, by norm_num⟩ (f i j)) ∧
      (∀ i j : Fin 2, ∀ᵐ s ∂volume, 0 ≤ deriv (f i j) s) ∧
      0 < (3 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j) ∧
      (∀ i j : Fin 2,
        f i j 0 = 0 ∧ ∃ ε > 0, ∀ᵐ s ∂volume, s ∈ Set.Ioo (-ε) ε → f i j s ≠ 0) ∧
      Digraph.IsQuasiStronglyConnected (Digraph.ofArcSet {p : Fin 2 × Fin 2 | A p.2 p.1 = 1}) ∧
      jacobianMatrix (masConsensusOp A f) 0 = 1 := by
  intro A f
  let clamp : ℝ → ℝ := fun s ↦ max (-1) (min 1 s)
  let φ : ℝ → ℝ := fun s ↦ max (-1) (min 1 (s ^ 3))
  have hclamp_bounds : ∀ s : ℝ, clamp s ∈ Set.Icc (-1 : ℝ) 1 := fun s ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_lip : ∀ s t : ℝ, |clamp s - clamp t| ≤ |s - t| := by
    intro s t
    have hmin : |min 1 s - min 1 t| ≤ |s - t| := by
      rcases le_total 1 s with hs | hs <;> rcases le_total 1 t with ht | ht
      · simp [min_eq_left hs, min_eq_left ht]
      · rw [min_eq_left hs, min_eq_right ht, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hs, min_eq_left ht, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right hs, min_eq_right ht]
    have hmax : |max (-1) (min 1 s) - max (-1) (min 1 t)| ≤ |min 1 s - min 1 t| := by
      set u := min 1 s
      set v := min 1 t
      rcases le_total (-1) u with hu | hu <;> rcases le_total (-1) v with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left hu, max_eq_left hv]
    exact hmax.trans hmin
  have hφ_eq_clamp : ∀ s : ℝ, φ s = (clamp s) ^ 3 := by
    intro s
    rcases lt_trichotomy s (-1) with hlt1 | rfl | hgt1
    · have hs3 : s ^ 3 ≤ -1 := by nlinarith [sq_nonneg (s + 1)]
      have hmin1 : min 1 (s ^ 3) = s ^ 3 := min_eq_right (by linarith)
      have hmax1 : φ s = -1 := by dsimp only [φ]; rw [hmin1, max_eq_left hs3]
      have hmin2 : min 1 s = s := min_eq_right (by linarith)
      have hmax2 : clamp s = -1 := by dsimp only [clamp]; rw [hmin2, max_eq_left hlt1.le]
      rw [hmax1, hmax2]; norm_num
    · dsimp only [φ, clamp]; norm_num
    · rcases le_total s 1 with hle1 | hgt1'
      · have hs3_lo : -1 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
        have hs3_hi : s ^ 3 ≤ 1 := by nlinarith [sq_nonneg s]
        have hmin1 : min 1 (s ^ 3) = s ^ 3 := min_eq_right hs3_hi
        have hmax1 : φ s = s ^ 3 := by dsimp only [φ]; rw [hmin1, max_eq_right hs3_lo]
        have hmin2 : min 1 s = s := min_eq_right hle1
        have hmax2 : clamp s = s := by dsimp only [clamp]; rw [hmin2, max_eq_right hgt1.le]
        rw [hmax1, hmax2]
      · have hs3 : 1 ≤ s ^ 3 := by nlinarith [sq_nonneg (s - 1)]
        have hmin1 : min 1 (s ^ 3) = 1 := min_eq_left hs3
        have hmax1 : φ s = 1 := by dsimp only [φ]; rw [hmin1, max_eq_right (by norm_num)]
        have hmin2 : min 1 s = 1 := min_eq_left hgt1'
        have hmax2 : clamp s = 1 := by dsimp only [clamp]; rw [hmin2, max_eq_right (by norm_num)]
        rw [hmax1, hmax2]; norm_num
  have hφ_lip : LipschitzWith ⟨3, by norm_num⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, hφ_eq_clamp s, hφ_eq_clamp t]
    set a := clamp s
    set b := clamp t
    have ha := hclamp_bounds s
    have hb := hclamp_bounds t
    have h_alg : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have h_quad : |a ^ 2 + a * b + b ^ 2| ≤ 3 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> nlinarith [ha.1, ha.2, hb.1, hb.2, sq_nonneg (a + b)]
    calc
      |a ^ 3 - b ^ 3| = |a - b| * |a ^ 2 + a * b + b ^ 2| := by rw [h_alg, abs_mul]
      _ ≤ |s - t| * 3 := mul_le_mul (hclamp_lip s t) h_quad (abs_nonneg _) (abs_nonneg _)
      _ = 3 * |s - t| := by ring
  have hφ_mono : Monotone φ := by
    intro s t hst
    have hpow : s ^ 3 ≤ t ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hst
    exact max_le_max_left (-1) (min_le_min_left 1 hpow)
  have hφ_deriv : ∀ᵐ s ∂volume, 0 ≤ deriv φ s :=
    (monotone_iff_ae_deriv_nonneg hφ_lip).mp hφ_mono
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; norm_num
  have hφ_inj0 : ∀ s : ℝ, φ s = 0 → s = 0 := by
    intro s hs
    have h_eq : (clamp s) ^ 3 = 0 := by rwa [← hφ_eq_clamp]
    have hclamp0 : clamp s = 0 := eq_zero_of_pow_eq_zero h_eq
    dsimp only [clamp] at hclamp0
    have hmin0 : min 1 s = 0 := by
      apply le_antisymm
      · rw [← hclamp0]; exact le_max_right (-1) (min 1 s)
      · by_contra hlt; push Not at hlt
        linarith [max_lt (by norm_num : (-1 : ℝ) < 0) hlt]
    rcases le_total 1 s with h1 | h1
    · rw [min_eq_left h1] at hmin0; norm_num at hmin0
    · rwa [min_eq_right h1] at hmin0
  have hφ_nhd : ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ s ∂volume, s ∈ Set.Ioo (-ε) ε → φ s ≠ 0 := by
    refine ⟨1, zero_lt_one, ?_⟩
    have h_ae_ne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [h_ae_ne] with s hs _ h0
    exact hs (hφ_inj0 s h0)
  have hA01 : ∀ i j : Fin 2, A i j = 0 ∨ A i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdiag : ∀ i : Fin 2, A i i = 0 := by
    intro i; fin_cases i <;> simp [A]
  have hLdeg :
      0 < (3 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j) := by
    have h0 :
        (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j) := by
      have hmem :=
        Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j) (Finset.mem_univ (0 : Fin 2))
      have hsum : (∑ j : Fin 2, A 0 j) = 1 := by simp [A, Fin.sum_univ_two]
      linarith
    linarith
  have hRoot :
      Digraph.IsQuasiStronglyConnected (Digraph.ofArcSet {p : Fin 2 × Fin 2 | A p.2 p.1 = 1}) := by
    refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [A])
  have h_hasDeriv_φ : HasDerivAt φ 0 0 := by
    have h_cub : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    refine h_cub.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
      s hs
    have hs3_lo : -1 ≤ s ^ 3 := by nlinarith [hs.1, hs.2, sq_nonneg s]
    have hs3_hi : s ^ 3 ≤ 1 := by nlinarith [hs.1, hs.2, sq_nonneg s]
    dsimp only [φ]
    rw [min_eq_right hs3_hi, max_eq_right hs3_lo]
  have h_hasFDeriv_T :
      HasFDerivAt (masConsensusOp A f) (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 := by
    have h_eq :
        masConsensusOp A f = fun x i ↦ x i - ∑ j : Fin 2, A i j * f i j (x i - x j) := rfl
    have h_pi : HasFDerivAt
        (fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ x i - ∑ j : Fin 2, A i j * f i j (x i - x j))
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 ↦ ℝ) i) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      let πi : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 ↦ ℝ) i
      have h_term : ∀ j : Fin 2,
          HasFDerivAt (fun x : Fin 2 → ℝ ↦ A i j * f i j (x i - x j))
            (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        intro j
        let πj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 ↦ ℝ) j
        have hdiff_lin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i - x j) (πi - πj) 0 :=
          πi.hasFDerivAt.sub πj.hasFDerivAt
        have hcomp : HasFDerivAt (fun x : Fin 2 → ℝ ↦ φ (x i - x j))
            (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
          have h := (by simpa using h_hasDeriv_φ.hasFDerivAt :
            HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ 0)
              ((0 : Fin 2 → ℝ) i - (0 : Fin 2 → ℝ) j)).comp 0 hdiff_lin
          rw [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_comp] at h
          exact h
        have hmul := hcomp.const_mul (A i j)
        rw [smul_zero] at hmul
        exact hmul
      have h_sum : HasFDerivAt (fun x : Fin 2 → ℝ ↦ ∑ j : Fin 2, A i j * f i j (x i - x j))
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        simp only [Fin.sum_univ_two]
        have h := (h_term 0).add (h_term 1)
        rw [add_zero] at h
        exact h
      have h_sub : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i - ∑ j : Fin 2, A i j * f i j (x i - x j))
          πi 0 := by
        have h := πi.hasFDerivAt.sub h_sum
        rw [sub_zero] at h
        exact h
      exact h_sub
    have h_id_eq : ContinuousLinearMap.pi
        (fun i : Fin 2 ↦
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 ↦ ℝ) i) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      ext x i; simp
    rwa [h_eq, ← h_id_eq]
  have h_jac0 : jacobianMatrix (masConsensusOp A f) 0 = 1 := by
    ext i j
    simp [jacobianMatrix_apply, h_hasFDeriv_T.fderiv, Pi.single_apply, Matrix.one_apply]
  exact ⟨hA01, hAdiag, fun _ _ ↦ hφ_lip, fun _ _ ↦ hφ_deriv, hLdeg,
    fun _ _ ↦ ⟨hφ_zero, hφ_nhd⟩, hRoot, h_jac0⟩

/-- Joint `Fin 2` non-vacuity witness for `thm_consensus_DT_part1` and `thm_consensus_DT_part2` in
the sub-unit regime $0 < L \max_i |\mathcal{N}_i| < 1$: with $2$-cycle matrix
$A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$ and $f_{ij}(s) =
\frac{1}{2} s$, we have $L \max_i |\mathcal{N}_i| = \frac{1}{2} < 1$, $\theta = \frac{3}{2} \in
(0, 2)$ lies strictly above $1$, and every trajectory converges to consensus. -/
theorem thm_consensus_DT_subone_nonvacuous_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let f : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ s ↦ (1 / 2 : ℝ) * s
    let maxDeg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j)
    0 < (1 / 2 : ℝ) * maxDeg ∧ (1 / 2 : ℝ) * maxDeg < 1 ∧
      (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / ((1 / 2 : ℝ) * maxDeg)) ∧
      IsWeightedInfWeaklyContractive (fun _ ↦ 1) (masConsensusOp A f) ∧
      Function.fixedPoints (masConsensusOp A f) = consensusSet (Fin 2) ∧
      ∀ x₀ : Fin 2 → ℝ, ∃ xBar ∈ consensusSet (Fin 2),
        Tendsto (fun k ↦ (krasnoselskiiAvg (3 / 2) (masConsensusOp A f))^[k] x₀) atTop
          (nhds xBar) := by
  intro A f maxDeg
  have hA01 : ∀ i j : Fin 2, A i j = 0 ∨ A i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdiag : ∀ i : Fin 2, A i i = 0 := by
    intro i; fin_cases i <;> simp [A]
  have hmaxDeg : maxDeg = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _; fin_cases i <;> simp [A, Fin.sum_univ_two]
    · have hmem :=
        Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, A i j) (Finset.mem_univ (0 : Fin 2))
      have hsum : (∑ j : Fin 2, A 0 j) = 1 := by simp [A, Fin.sum_univ_two]
      linarith
  have hL : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hLdeg_pos : 0 < (1 / 2 : ℝ) * maxDeg := by rw [hmaxDeg]; norm_num
  have hLdeg_lt : (1 / 2 : ℝ) * maxDeg < 1 := by rw [hmaxDeg]; norm_num
  have hθ : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / ((1 / 2 : ℝ) * maxDeg)) := by
    rw [hmaxDeg]; constructor <;> norm_num
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
  have hφ_lip : LipschitzWith ⟨1 / 2, hL⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    change |(1 / 2 : ℝ) * s - (1 / 2 : ℝ) * t| ≤ (1 / 2 : ℝ) * |s - t|
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  have hφ_deriv : ∀ᵐ s ∂volume, 0 ≤ deriv φ s := by
    refine Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt φ (1 / 2) s := by
      simpa [φ] using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]
    exact hL
  have hφ_ii : φ 0 = 0 ∧ ∃ ε > 0, ∀ᵐ s ∂volume, s ∈ Set.Ioo (-ε) ε → φ s ≠ 0 := by
    refine ⟨by simp [φ], 1, zero_lt_one, ?_⟩
    have h_ae_ne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [h_ae_ne] with s hs _ h0
    apply hs
    dsimp only [φ] at h0
    linarith
  have hRoot :
      Digraph.IsQuasiStronglyConnected (Digraph.ofArcSet {p : Fin 2 × Fin 2 | A p.2 p.1 = 1}) := by
    refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [A])
  have h1 := thm_consensus_DT_part1 A hA01 hAdiag hL f (fun _ _ ↦ hφ_lip) (fun _ _ ↦ hφ_deriv)
    hLdeg_pos
  have h_ewc0 : IsWeightedInfEnrichedWeaklyContractive (fun _ ↦ 1) 0 0 (masConsensusOp A f) := by
    have hmax : max 0 ((1 / 2 : ℝ) * maxDeg - 1) = 0 := max_eq_left (sub_nonpos.mpr hLdeg_lt.le)
    have h1' := h1.2.1
    change IsWeightedInfEnrichedWeaklyContractive (fun _ ↦ 1)
      (max 0 ((1 / 2 : ℝ) * maxDeg - 1)) 0 (masConsensusOp A f) at h1'
    rwa [hmax] at h1'
  have h_weak : IsWeightedInfWeaklyContractive (fun _ ↦ 1) (masConsensusOp A f) :=
    (isWeightedInfEnrichedWeaklyContractive_zero_zero_iff (fun _ ↦ 1) (masConsensusOp A f)).mp
      h_ewc0
  have h2 := thm_consensus_DT_part2 A hA01 hAdiag hL f (fun _ _ ↦ hφ_lip) (fun _ _ ↦ hφ_deriv)
    hLdeg_pos (fun _ _ ↦ hφ_ii) hRoot
  exact ⟨hLdeg_pos, hLdeg_lt, hθ, h_weak, h2.1, fun x₀ ↦ h2.2 hθ x₀⟩

end Papers.arxiv_2506_17990
