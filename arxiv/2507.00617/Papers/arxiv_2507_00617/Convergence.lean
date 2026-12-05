module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.Algorithms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trajectory Invariants, CG Descent, and Face Convergence of MPRGP and MPPCG

Convergence and algorithmic trajectory properties for unpreconditioned and preconditioned MPRGP
and MPPCG (`arXiv:2507.00617`, Sections 2, 3, and 7) under standard Lean axioms:

1. **Trajectory invariants and identity-preconditioner equivalence**: `MprgpInvariant A b l u s`
   (`s.g = qpGrad A b s.x ∧ s.x ∈ boxSet l u ∧ s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z`), preserved across
   initialization, individual CG/expansion/proportioning/projected-CG steps, full iterations, and
   multi-step runs for both unpreconditioned (`mprgpRun`, `mppcgRun`) and preconditioned
   (`precondMprgpRun`, `precondMppcgRun`) algorithms, together with exact multi-step trajectory
   equivalence when `prec := fun _ v ↦ v` (`precondMprgpRun_id`, `precondMppcgRun_id`).
2. **Step and Hessian multiplication accounting (Section 7)**: exact total iteration count
   `totalSteps = k` and sharp Hessian multiplication bounds `k ≤ hessianMults ≤ 2 * k` for all
   four multi-step runners.
3. **Conjugate gradient orthogonality, `A`-conjugacy, and quadratic descent**: orthogonality of
   the updated gradient to the previous search direction, `A`-conjugacy of consecutive search
   directions, exact quadratic cost reduction along unpreconditioned and preconditioned CG steps,
   and quadratic cost non-increase along proportioning steps.
4. **Single-iteration face convergence (Section 7)**: under the CG-branch condition on the
   chopped and free gradients, when starting at `x₀ ∈ boxSet l u` with an exact face
   preconditioner action `z₀` whose update `x₀ - z₀` stays feasible, one iteration of
   `precondMprgpRun` or `precondMppcgRun` reaches `x₀ - z₀` and annihilates the free gradient.
5. **Non-vacuity witness**: concrete positive definite instance on `Fin 2` demonstrating strict
   quadratic cost decrease in one MPRGP iteration.

## Main declarations

- `Papers.arxiv_2507_00617.MprgpInvariant`,
  `Papers.arxiv_2507_00617.mprgpInit_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpInit_invariant`,
  `Papers.arxiv_2507_00617.mprgpCgStep_invariant`,
  `Papers.arxiv_2507_00617.mprgpExpStep_invariant`,
  `Papers.arxiv_2507_00617.mprgpPropStep_invariant`,
  `Papers.arxiv_2507_00617.mprgpProjCgStep_invariant`,
  `Papers.arxiv_2507_00617.mprgpStep_invariant`,
  `Papers.arxiv_2507_00617.mppcgStep_invariant`,
  `Papers.arxiv_2507_00617.mprgpRun_invariant`,
  `Papers.arxiv_2507_00617.mppcgRun_invariant`.
- `Papers.arxiv_2507_00617.precondMprgpCgStep_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpExpStep_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpPropStep_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpProjCgStep_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpStep_invariant`,
  `Papers.arxiv_2507_00617.precondMppcgStep_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpRun_invariant`,
  `Papers.arxiv_2507_00617.precondMppcgRun_invariant`,
  `Papers.arxiv_2507_00617.precondMprgpRun_id`,
  `Papers.arxiv_2507_00617.precondMppcgRun_id`.
- `Papers.arxiv_2507_00617.mprgpRun_totalSteps`,
  `Papers.arxiv_2507_00617.mppcgRun_totalSteps`,
  `Papers.arxiv_2507_00617.precondMprgpRun_totalSteps`,
  `Papers.arxiv_2507_00617.precondMppcgRun_totalSteps`,
  `Papers.arxiv_2507_00617.mprgpRun_hessianMults_bounds`,
  `Papers.arxiv_2507_00617.mppcgRun_hessianMults_bounds`,
  `Papers.arxiv_2507_00617.precondMprgpRun_hessianMults_bounds`,
  `Papers.arxiv_2507_00617.precondMppcgRun_hessianMults_bounds`.
- `Papers.arxiv_2507_00617.mprgpCgStep_dot_grad_dir`,
  `Papers.arxiv_2507_00617.mprgpCgStep_conjugate`,
  `Papers.arxiv_2507_00617.mprgpCgStep_qpCost_sub`,
  `Papers.arxiv_2507_00617.mprgpPropStep_qpCost_le`,
  `Papers.arxiv_2507_00617.precondMprgpCgStep_dot_grad_dir`,
  `Papers.arxiv_2507_00617.precondMprgpCgStep_conjugate`,
  `Papers.arxiv_2507_00617.precondMprgpCgStep_qpCost_sub`,
  `Papers.arxiv_2507_00617.precondMprgpPropStep_qpCost_le`.
- `Papers.arxiv_2507_00617.precondMprgpRun_one_eq_sub`,
  `Papers.arxiv_2507_00617.precondMppcgRun_one_eq_sub`,
  `Papers.arxiv_2507_00617.exists_fin2_mprgp_witness`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Sections 2, 3, and 7):
  - Section 2 (Algorithms 1–5, CG orthogonality, conjugacy, cost decrease):
    `MprgpInvariant`, `mprgpInit_invariant`, `mprgpCgStep_invariant`, `mprgpExpStep_invariant`,
    `mprgpPropStep_invariant`, `mprgpProjCgStep_invariant`, `mprgpStep_invariant`,
    `mppcgStep_invariant`, `mprgpRun_invariant`, `mppcgRun_invariant`,
    `mprgpCgStep_dot_grad_dir`, `mprgpCgStep_conjugate`, `mprgpCgStep_qpCost_sub`,
    `mprgpPropStep_qpCost_le`.
  - Section 3 (Algorithms 6–10, preconditioned trajectory invariants, CG properties, cost
    decrease, and identity equivalence): `precondMprgpInit_invariant`,
    `precondMprgpCgStep_invariant`, `precondMprgpExpStep_invariant`,
    `precondMprgpPropStep_invariant`, `precondMprgpProjCgStep_invariant`,
    `precondMprgpStep_invariant`, `precondMppcgStep_invariant`, `precondMprgpRun_invariant`,
    `precondMppcgRun_invariant`, `precondMprgpCgStep_dot_grad_dir`,
    `precondMprgpCgStep_conjugate`, `precondMprgpCgStep_qpCost_sub`,
    `precondMprgpPropStep_qpCost_le`, `precondMprgpRun_id`, `precondMppcgRun_id`.
  - Section 7 (step/Hessian multiplication accounting & single-iteration face convergence):
    `mprgpRun_totalSteps`, `mppcgRun_totalSteps`, `precondMprgpRun_totalSteps`,
    `precondMppcgRun_totalSteps`, `mprgpRun_hessianMults_bounds`, `mppcgRun_hessianMults_bounds`,
    `precondMprgpRun_hessianMults_bounds`, `precondMppcgRun_hessianMults_bounds`,
    `precondMprgpRun_one_eq_sub`, `precondMppcgRun_one_eq_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00617

open Matrix Set

section TrajectoryInvariants

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm u, dotProduct_mulVec, ← vecMul_transpose, hA.eq,
    ← dotProduct_mulVec, dotProduct_comm]

private lemma dotProduct_freeGrad_self (l u x g : ι → ℝ) :
    g ⬝ᵥ freeGrad l u x g = freeGrad l u x g ⬝ᵥ freeGrad l u x g := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [freeGrad_apply]
  split_ifs <;> ring

private lemma dotProduct_choppedGrad_self (l u x g : ι → ℝ) :
    g ⬝ᵥ choppedGrad l u x g = choppedGrad l u x g ⬝ᵥ choppedGrad l u x g := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [choppedGrad_apply]
  split_ifs with hf hl hu
  · ring
  · rcases le_total (g i) 0 with hle | hge
    · simp [min_eq_left hle]
    · simp [min_eq_right hge]
  · rcases le_total (g i) 0 with hle | hge
    · simp [max_eq_right hle]
    · simp [max_eq_left hge]
  · ring

private lemma dotProduct_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma cgStepLen_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g p : ι → ℝ} (hgp : 0 ≤ g ⬝ᵥ p) : 0 ≤ cgStepLen A g p := by
  rw [cgStepLen_def]
  split_ifs with hp
  · exact le_rfl
  · have hq : 0 ≤ p ⬝ᵥ (A *ᵥ p) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg p
    exact div_nonneg hgp hq

private lemma precondCgStepLen_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g z p : ι → ℝ} (hgz : 0 ≤ g ⬝ᵥ z) : 0 ≤ precondCgStepLen A g z p := by
  rw [precondCgStepLen_def]
  split_ifs with hp
  · exact le_rfl
  · have hq : 0 ≤ p ⬝ᵥ (A *ᵥ p) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg p
    exact div_nonneg hgz hq

private lemma sdStepLen_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (g : ι → ℝ) : 0 ≤ sdStepLen A l u x g := by
  simp only [sdStepLen_def]
  refine le_min ?_ (maxFeasibleStep_nonneg hx)
  split_ifs with hq0
  · exact le_rfl
  · have hnum : 0 ≤ g ⬝ᵥ choppedGrad l u x g := by
      rw [dotProduct_choppedGrad_self]
      exact dotProduct_self_nonneg _
    have hden : 0 ≤ choppedGrad l u x g ⬝ᵥ (A *ᵥ choppedGrad l u x g) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (choppedGrad l u x g)
    exact div_nonneg hnum hden

private lemma mprgpCgStep_x_mem_boxSet (A : Matrix ι ι ℝ) {l u : ι → ℝ} {s : MprgpIterate ι}
    (hx : s.x ∈ boxSet l u) (hα_nn : 0 ≤ cgStepLen A s.g s.p)
    (hα_le : cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p) :
    (mprgpCgStep A l u s).x ∈ boxSet l u := by
  rw [mprgpCgStep_def]
  dsimp only
  by_cases hp : s.p = 0
  · simpa [hp] using hx
  · exact (sub_smul_mem_boxSet_iff hx hp hα_nn).mpr hα_le

private lemma precondMprgpCgStep_x_mem_boxSet (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) {l u : ι → ℝ} {s : MprgpIterate ι}
    (hx : s.x ∈ boxSet l u) (hα_nn : 0 ≤ precondCgStepLen A s.g s.z s.p)
    (hα_le : precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p) :
    (precondMprgpCgStep A prec l u s).x ∈ boxSet l u := by
  rw [precondMprgpCgStep_def]
  dsimp only
  by_cases hp : s.p = 0
  · simpa [hp] using hx
  · exact (sub_smul_mem_boxSet_iff hx hp hα_nn).mpr hα_le

private lemma mprgpPropStep_x_mem_boxSet {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {l u : ι → ℝ} {s : MprgpIterate ι} (hx : s.x ∈ boxSet l u) :
    (mprgpPropStep A l u s).x ∈ boxSet l u := by
  rw [mprgpPropStep_def]
  dsimp only
  by_cases hgc : choppedGrad l u s.x s.g = 0
  · simpa [hgc] using hx
  · exact (sub_smul_mem_boxSet_iff hx hgc (sdStepLen_nonneg_of_posSemidef hA hx s.g)).mpr
      (min_le_right _ _)

/-- Trajectory invariant maintained across MPRGP and MPPCG iterations: gradient consistency
`s.g = qpGrad A b s.x`, box feasibility `s.x ∈ boxSet l u`, and inner-product alignment
`s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z` (`arXiv:2507.00617`, Sections 2 and 3). -/
def MprgpInvariant (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (s : MprgpIterate ι) : Prop :=
  s.g = qpGrad A b s.x ∧ s.x ∈ boxSet l u ∧ s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z

theorem MprgpInvariant_def (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpInvariant A b l u s ↔
      s.g = qpGrad A b s.x ∧ s.x ∈ boxSet l u ∧ s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z :=
  Iff.rfl

@[simp, grind =]
theorem MprgpInvariant_iff (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpInvariant A b l u s ↔
      s.g = qpGrad A b s.x ∧ s.x ∈ boxSet l u ∧ s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z :=
  Iff.rfl

/-- `mprgpInit` establishes `MprgpInvariant` whenever `x₀ ∈ boxSet l u`. -/
theorem mprgpInit_invariant (A : Matrix ι ι ℝ) (b : ι → ℝ) {l u x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ boxSet l u) :
    MprgpInvariant A b l u (mprgpInit A b l u x₀) :=
  ⟨rfl, hx₀, rfl⟩

/-- `precondMprgpInit` establishes `MprgpInvariant` whenever `x₀ ∈ boxSet l u`. -/
theorem precondMprgpInit_invariant (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b : ι → ℝ) {l u x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ boxSet l u) :
    MprgpInvariant A b l u (precondMprgpInit A prec b l u x₀) :=
  ⟨rfl, hx₀, rfl⟩

private lemma grad_sub_smul_mulVec_eq_qpGrad {A : Matrix ι ι ℝ} {b x g d : ι → ℝ}
    (hg : g = qpGrad A b x) (α : ℝ) :
    g - α • (A *ᵥ d) = qpGrad A b (x - α • d) := by
  ext i
  simp [hg, qpGrad_apply, mulVec_sub, mulVec_smul]
  ring

/-- Unpreconditioned CG step preserves `MprgpInvariant` when the step length lies in
`[0, maxFeasibleStep]`. -/
theorem mprgpCgStep_invariant {A : Matrix ι ι ℝ} {b l u : ι → ℝ}
    {s : MprgpIterate ι} (hs : MprgpInvariant A b l u s)
    (hα_nn : 0 ≤ cgStepLen A s.g s.p)
    (hα_le : cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p) :
    MprgpInvariant A b l u (mprgpCgStep A l u s) := by
  refine ⟨?_, mprgpCgStep_x_mem_boxSet A hs.2.1 hα_nn hα_le, ?_⟩
  · rw [mprgpCgStep_def]
    exact grad_sub_smul_mulVec_eq_qpGrad hs.1 _
  · by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
    · simp [mprgpCgStep_def, cgBeta_def, hp]
    · have horth : (mprgpCgStep A l u s).g ⬝ᵥ s.p = 0 := by
        rw [mprgpCgStep_def]
        dsimp only
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, cgStepLen_of_ne_zero hp,
          dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]
      rw [mprgpCgStep_def] at horth ⊢
      dsimp only at horth ⊢
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, mul_zero, sub_zero]

/-- Unpreconditioned expansion step establishes `MprgpInvariant` whenever `∀ i, l i ≤ u i`. -/
theorem mprgpExpStep_invariant (A : Matrix ι ι ℝ) (b : ι → ℝ) {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (αbar : ℝ) (s : MprgpIterate ι) :
    MprgpInvariant A b l u (mprgpExpStep A b l u αbar s) :=
  ⟨rfl, boxProj_mem hlu _, rfl⟩

/-- Unpreconditioned proportioning step preserves `MprgpInvariant` when `A.PosSemidef`. -/
theorem mprgpPropStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {b l u : ι → ℝ}
    {s : MprgpIterate ι} (hs : MprgpInvariant A b l u s) :
    MprgpInvariant A b l u (mprgpPropStep A l u s) :=
  ⟨grad_sub_smul_mulVec_eq_qpGrad hs.1 _, mprgpPropStep_x_mem_boxSet hA hs.2.1, rfl⟩

/-- Unpreconditioned projected CG step establishes `MprgpInvariant` whenever `∀ i, l i ≤ u i`. -/
theorem mprgpProjCgStep_invariant (A : Matrix ι ι ℝ) (b : ι → ℝ) {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (s : MprgpIterate ι) :
    MprgpInvariant A b l u (mprgpProjCgStep A b l u s) :=
  ⟨rfl, boxProj_mem hlu _, rfl⟩

private lemma mprgpStep_z_eq (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) :
    let s' := mprgpStep A b l u Γ αbar s
    s'.z = freeGrad l u s'.x s'.g := by
  simp only [mprgpStep_def]
  split_ifs <;> rfl

private lemma mppcgStep_z_eq (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) :
    let s' := mppcgStep A b l u Γ s
    s'.z = freeGrad l u s'.x s'.g := by
  simp only [mppcgStep_def]
  split_ifs <;> rfl

/-- One iteration of unpreconditioned MPRGP preserves `MprgpInvariant` when `A.PosSemidef` and
`∀ i, l i ≤ u i`. -/
theorem mprgpStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {b l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (Γ αbar : ℝ) {s : MprgpIterate ι}
    (hs : MprgpInvariant A b l u s) (hz : s.z = freeGrad l u s.x s.g) :
    MprgpInvariant A b l u (mprgpStep A b l u Γ αbar s) := by
  rw [mprgpStep_def]
  dsimp only
  split_ifs with h1 h2
  · have hgp : 0 ≤ s.g ⬝ᵥ s.p := by
      rw [hs.2.2, hz, dotProduct_freeGrad_self]
      exact dotProduct_self_nonneg _
    exact mprgpCgStep_invariant hs (cgStepLen_nonneg_of_posSemidef hA hgp) h2
  · exact mprgpExpStep_invariant A b hlu αbar s
  · exact mprgpPropStep_invariant hA hs

/-- One iteration of unpreconditioned MPPCG preserves `MprgpInvariant` when `A.PosSemidef` and
`∀ i, l i ≤ u i`. -/
theorem mppcgStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {b l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (Γ : ℝ) {s : MprgpIterate ι}
    (hs : MprgpInvariant A b l u s) (hz : s.z = freeGrad l u s.x s.g) :
    MprgpInvariant A b l u (mppcgStep A b l u Γ s) := by
  rw [mppcgStep_def]
  dsimp only
  split_ifs with h1 h2
  · have hgp : 0 ≤ s.g ⬝ᵥ s.p := by
      rw [hs.2.2, hz, dotProduct_freeGrad_self]
      exact dotProduct_self_nonneg _
    exact mprgpCgStep_invariant hs (cgStepLen_nonneg_of_posSemidef hA hgp) h2
  · exact mprgpProjCgStep_invariant A b hlu s
  · exact mprgpPropStep_invariant hA hs

/-- Multi-step invariance along `mprgpRun` for any positive semidefinite Hessian `A` and feasible
starting point `x₀ ∈ boxSet l u`. -/
theorem mprgpRun_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ αbar : ℝ) (k : ℕ) :
    MprgpInvariant A b l u (mprgpRun A b l u x₀ Γ αbar k) := by
  suffices h :
      MprgpInvariant A b l u (mprgpRun A b l u x₀ Γ αbar k) ∧
        (mprgpRun A b l u x₀ Γ αbar k).z =
          freeGrad l u (mprgpRun A b l u x₀ Γ αbar k).x (mprgpRun A b l u x₀ Γ αbar k).g from
    h.1
  induction k with
  | zero => exact ⟨mprgpInit_invariant A b hx₀, rfl⟩
  | succ k ih =>
    rw [mprgpRun_succ]
    exact ⟨mprgpStep_invariant hA hlu Γ αbar ih.1 ih.2, mprgpStep_z_eq A b l u Γ αbar _⟩

/-- Multi-step invariance along `mppcgRun` for any positive semidefinite Hessian `A` and feasible
starting point `x₀ ∈ boxSet l u`. -/
theorem mppcgRun_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ : ℝ) (k : ℕ) :
    MprgpInvariant A b l u (mppcgRun A b l u x₀ Γ k) := by
  suffices h :
      MprgpInvariant A b l u (mppcgRun A b l u x₀ Γ k) ∧
        (mppcgRun A b l u x₀ Γ k).z =
          freeGrad l u (mppcgRun A b l u x₀ Γ k).x (mppcgRun A b l u x₀ Γ k).g from
    h.1
  induction k with
  | zero => exact ⟨mprgpInit_invariant A b hx₀, rfl⟩
  | succ k ih =>
    rw [mppcgRun_succ]
    exact ⟨mppcgStep_invariant hA hlu Γ ih.1 ih.2, mppcgStep_z_eq A b l u Γ _⟩

/-- Preconditioned CG step preserves `MprgpInvariant` when the step length lies in
`[0, maxFeasibleStep]`. -/
theorem precondMprgpCgStep_invariant {A : Matrix ι ι ℝ}
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) {b l u : ι → ℝ}
    {s : MprgpIterate ι} (hs : MprgpInvariant A b l u s)
    (hα_nn : 0 ≤ precondCgStepLen A s.g s.z s.p)
    (hα_le : precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p) :
    MprgpInvariant A b l u (precondMprgpCgStep A prec l u s) := by
  refine ⟨?_, precondMprgpCgStep_x_mem_boxSet A prec hs.2.1 hα_nn hα_le, ?_⟩
  · rw [precondMprgpCgStep_def]
    exact grad_sub_smul_mulVec_eq_qpGrad hs.1 _
  · by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
    · simp [precondMprgpCgStep_def, cgBeta_def, hp]
    · have horth : (precondMprgpCgStep A prec l u s).g ⬝ᵥ s.p = 0 := by
        rw [precondMprgpCgStep_def]
        dsimp only
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, precondCgStepLen_of_ne_zero hp,
          ← hs.2.2, dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]
      rw [precondMprgpCgStep_def] at horth ⊢
      dsimp only at horth ⊢
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, mul_zero, sub_zero]

/-- Preconditioned expansion step establishes `MprgpInvariant` whenever `∀ i, l i ≤ u i`. -/
theorem precondMprgpExpStep_invariant (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b : ι → ℝ) {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (αbar : ℝ) (s : MprgpIterate ι) :
    MprgpInvariant A b l u (precondMprgpExpStep A prec b l u αbar s) :=
  ⟨rfl, boxProj_mem hlu _, rfl⟩

/-- Preconditioned proportioning step preserves `MprgpInvariant` when `A.PosSemidef`. -/
theorem precondMprgpPropStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) {b l u : ι → ℝ}
    {s : MprgpIterate ι} (hs : MprgpInvariant A b l u s) :
    MprgpInvariant A b l u (precondMprgpPropStep A prec l u s) :=
  ⟨grad_sub_smul_mulVec_eq_qpGrad hs.1 _, mprgpPropStep_x_mem_boxSet hA hs.2.1, rfl⟩

/-- Preconditioned projected CG step establishes `MprgpInvariant` whenever `∀ i, l i ≤ u i`. -/
theorem precondMprgpProjCgStep_invariant (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b : ι → ℝ) {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (s : MprgpIterate ι) :
    MprgpInvariant A b l u (precondMprgpProjCgStep A prec b l u s) :=
  ⟨rfl, boxProj_mem hlu _, rfl⟩

private lemma precondMprgpStep_z_eq (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) :
    let s' := precondMprgpStep A prec b l u Γ αbar s
    s'.z = prec s'.x (freeGrad l u s'.x s'.g) := by
  simp only [precondMprgpStep_def]
  split_ifs <;> rfl

private lemma precondMppcgStep_z_eq (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) :
    let s' := precondMppcgStep A prec b l u Γ s
    s'.z = prec s'.x (freeGrad l u s'.x s'.g) := by
  simp only [precondMppcgStep_def]
  split_ifs <;> rfl

/-- One iteration of preconditioned MPRGP preserves `MprgpInvariant` when `A.PosSemidef`,
`∀ i, l i ≤ u i`, and `prec` satisfies `0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)`. -/
theorem precondMprgpStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) {b l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hprec : ∀ x g, 0 ≤ g ⬝ᵥ prec x (freeGrad l u x g))
    (Γ αbar : ℝ) {s : MprgpIterate ι}
    (hs : MprgpInvariant A b l u s) (hz : s.z = prec s.x (freeGrad l u s.x s.g)) :
    MprgpInvariant A b l u (precondMprgpStep A prec b l u Γ αbar s) := by
  rw [precondMprgpStep_def]
  dsimp only
  split_ifs with h1 h2
  · have hgz : 0 ≤ s.g ⬝ᵥ s.z := hz ▸ hprec s.x s.g
    exact precondMprgpCgStep_invariant prec hs
      (precondCgStepLen_nonneg_of_posSemidef hA hgz) h2
  · exact precondMprgpExpStep_invariant A prec b hlu αbar s
  · exact precondMprgpPropStep_invariant hA prec hs

/-- One iteration of preconditioned MPPCG preserves `MprgpInvariant` when `A.PosSemidef`,
`∀ i, l i ≤ u i`, and `prec` satisfies `0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)`. -/
theorem precondMppcgStep_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) {b l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hprec : ∀ x g, 0 ≤ g ⬝ᵥ prec x (freeGrad l u x g))
    (Γ : ℝ) {s : MprgpIterate ι}
    (hs : MprgpInvariant A b l u s) (hz : s.z = prec s.x (freeGrad l u s.x s.g)) :
    MprgpInvariant A b l u (precondMppcgStep A prec b l u Γ s) := by
  rw [precondMppcgStep_def]
  dsimp only
  split_ifs with h1 h2
  · have hgz : 0 ≤ s.g ⬝ᵥ s.z := hz ▸ hprec s.x s.g
    exact precondMprgpCgStep_invariant prec hs
      (precondCgStepLen_nonneg_of_posSemidef hA hgz) h2
  · exact precondMprgpProjCgStep_invariant A prec b hlu s
  · exact precondMprgpPropStep_invariant hA prec hs

/-- Multi-step invariance along `precondMprgpRun` for any positive semidefinite Hessian `A`,
feasible starting point `x₀ ∈ boxSet l u`, and preconditioner satisfying
`0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)`. -/
theorem precondMprgpRun_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b : ι → ℝ) {l u x₀ : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u)
    (hprec : ∀ x g, 0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)) (Γ αbar : ℝ) (k : ℕ) :
    MprgpInvariant A b l u (precondMprgpRun A prec b l u x₀ Γ αbar k) := by
  suffices h :
      MprgpInvariant A b l u (precondMprgpRun A prec b l u x₀ Γ αbar k) ∧
        (precondMprgpRun A prec b l u x₀ Γ αbar k).z =
          prec (precondMprgpRun A prec b l u x₀ Γ αbar k).x
            (freeGrad l u (precondMprgpRun A prec b l u x₀ Γ αbar k).x
              (precondMprgpRun A prec b l u x₀ Γ αbar k).g) from
    h.1
  induction k with
  | zero => exact ⟨precondMprgpInit_invariant A prec b hx₀, rfl⟩
  | succ k ih =>
    rw [precondMprgpRun_succ]
    exact ⟨precondMprgpStep_invariant hA prec hlu hprec Γ αbar ih.1 ih.2,
      precondMprgpStep_z_eq A prec b l u Γ αbar _⟩

/-- Multi-step invariance along `precondMppcgRun` for any positive semidefinite Hessian `A`,
feasible starting point `x₀ ∈ boxSet l u`, and preconditioner satisfying
`0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)`. -/
theorem precondMppcgRun_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b : ι → ℝ) {l u x₀ : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u)
    (hprec : ∀ x g, 0 ≤ g ⬝ᵥ prec x (freeGrad l u x g)) (Γ : ℝ) (k : ℕ) :
    MprgpInvariant A b l u (precondMppcgRun A prec b l u x₀ Γ k) := by
  suffices h :
      MprgpInvariant A b l u (precondMppcgRun A prec b l u x₀ Γ k) ∧
        (precondMppcgRun A prec b l u x₀ Γ k).z =
          prec (precondMppcgRun A prec b l u x₀ Γ k).x
            (freeGrad l u (precondMppcgRun A prec b l u x₀ Γ k).x
              (precondMppcgRun A prec b l u x₀ Γ k).g) from
    h.1
  induction k with
  | zero => exact ⟨precondMprgpInit_invariant A prec b hx₀, rfl⟩
  | succ k ih =>
    rw [precondMppcgRun_succ]
    exact ⟨precondMppcgStep_invariant hA prec hlu hprec Γ ih.1 ih.2,
      precondMppcgStep_z_eq A prec b l u Γ _⟩

private lemma mprgpCgStep_dot_grad_eq (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    (mprgpCgStep A l u s).g ⬝ᵥ (mprgpCgStep A l u s).p =
      (mprgpCgStep A l u s).g ⬝ᵥ (mprgpCgStep A l u s).z := by
  by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
  · simp [mprgpCgStep_def, cgBeta_def, hp]
  · have horth : (mprgpCgStep A l u s).g ⬝ᵥ s.p = 0 := by
      rw [mprgpCgStep_def]
      dsimp only
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, cgStepLen_of_ne_zero hp,
        dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]
    rw [mprgpCgStep_def] at horth ⊢
    dsimp only at horth ⊢
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, mul_zero, sub_zero]

private lemma mprgpRun_dot_grad_eq (A : Matrix ι ι ℝ)
    (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    (mprgpRun A b l u x₀ Γ αbar k).g ⬝ᵥ (mprgpRun A b l u x₀ Γ αbar k).p =
      (mprgpRun A b l u x₀ Γ αbar k).g ⬝ᵥ (mprgpRun A b l u x₀ Γ αbar k).z := by
  induction k with
  | zero => rfl
  | succ k _ =>
    rw [mprgpRun_succ, mprgpStep_def]
    dsimp only
    split_ifs
    · exact mprgpCgStep_dot_grad_eq A l u _
    · rfl
    · rfl

private lemma mppcgRun_dot_grad_eq (A : Matrix ι ι ℝ)
    (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    (mppcgRun A b l u x₀ Γ k).g ⬝ᵥ (mppcgRun A b l u x₀ Γ k).p =
      (mppcgRun A b l u x₀ Γ k).g ⬝ᵥ (mppcgRun A b l u x₀ Γ k).z := by
  induction k with
  | zero => rfl
  | succ k _ =>
    rw [mppcgRun_succ, mppcgStep_def]
    dsimp only
    split_ifs
    · exact mprgpCgStep_dot_grad_eq A l u _
    · rfl
    · rfl

/-- Multi-step trajectory equivalence between `precondMprgpRun` with the identity preconditioner
`fun _ v ↦ v` and unpreconditioned `mprgpRun` (`arXiv:2507.00617`, Section 3). -/
theorem precondMprgpRun_id (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ)
    (Γ αbar : ℝ) (k : ℕ) :
    precondMprgpRun A (fun _ v ↦ v) b l u x₀ Γ αbar k = mprgpRun A b l u x₀ Γ αbar k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [precondMprgpRun_succ, mprgpRun_succ, ih]
    exact precondMprgpStep_id (mprgpRun_dot_grad_eq A b l u x₀ Γ αbar k)

/-- Multi-step trajectory equivalence between `precondMppcgRun` with the identity preconditioner
`fun _ v ↦ v` and unpreconditioned `mppcgRun` (`arXiv:2507.00617`, Section 3). -/
theorem precondMppcgRun_id (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ)
    (Γ : ℝ) (k : ℕ) :
    precondMppcgRun A (fun _ v ↦ v) b l u x₀ Γ k = mppcgRun A b l u x₀ Γ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [precondMppcgRun_succ, mppcgRun_succ, ih]
    exact precondMppcgStep_id (mppcgRun_dot_grad_eq A b l u x₀ Γ k)

end TrajectoryInvariants

section StepAndHessianAccounting

variable {ι : Type*} [Fintype ι]

private lemma mprgpStep_totalSteps (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) :
    (mprgpStep A b l u Γ αbar s).totalSteps = s.totalSteps + 1 := by
  simp only [mprgpStep_def, MprgpIterate.totalSteps_apply]
  split_ifs <;> simp [mprgpCgStep_def, mprgpExpStep_def, mprgpPropStep_def] <;> omega

private lemma mppcgStep_totalSteps (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) :
    (mppcgStep A b l u Γ s).totalSteps = s.totalSteps + 1 := by
  simp only [mppcgStep_def, MprgpIterate.totalSteps_apply]
  split_ifs <;> simp [mprgpCgStep_def, mprgpProjCgStep_def, mprgpPropStep_def] <;> omega

private lemma precondMprgpStep_totalSteps (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) :
    (precondMprgpStep A prec b l u Γ αbar s).totalSteps = s.totalSteps + 1 := by
  simp only [precondMprgpStep_def, MprgpIterate.totalSteps_apply]
  split_ifs <;>
    simp [precondMprgpCgStep_def, precondMprgpExpStep_def, precondMprgpPropStep_def] <;> omega

private lemma precondMppcgStep_totalSteps (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) :
    (precondMppcgStep A prec b l u Γ s).totalSteps = s.totalSteps + 1 := by
  simp only [precondMppcgStep_def, MprgpIterate.totalSteps_apply]
  split_ifs <;>
    simp [precondMprgpCgStep_def, precondMprgpProjCgStep_def, precondMprgpPropStep_def] <;> omega

/-- Each iteration of `mprgpRun` increments `totalSteps` by `1` (`arXiv:2507.00617`, Section 7). -/
theorem mprgpRun_totalSteps (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    (mprgpRun A b l u x₀ Γ αbar k).totalSteps = k := by
  induction k with
  | zero => simp [mprgpRun_zero, mprgpInit_def, MprgpIterate.totalSteps_apply]
  | succ k ih => rw [mprgpRun_succ, mprgpStep_totalSteps, ih]

/-- Each iteration of `mppcgRun` increments `totalSteps` by `1` (`arXiv:2507.00617`, Section 7). -/
theorem mppcgRun_totalSteps (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    (mppcgRun A b l u x₀ Γ k).totalSteps = k := by
  induction k with
  | zero => simp [mppcgRun_zero, mprgpInit_def, MprgpIterate.totalSteps_apply]
  | succ k ih => rw [mppcgRun_succ, mppcgStep_totalSteps, ih]

/-- Each iteration of `precondMprgpRun` increments `totalSteps` by `1` (`arXiv:2507.00617`,
Section 7). -/
theorem precondMprgpRun_totalSteps (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    (precondMprgpRun A prec b l u x₀ Γ αbar k).totalSteps = k := by
  induction k with
  | zero => simp [precondMprgpRun_zero, precondMprgpInit_def, MprgpIterate.totalSteps_apply]
  | succ k ih => rw [precondMprgpRun_succ, precondMprgpStep_totalSteps, ih]

/-- Each iteration of `precondMppcgRun` increments `totalSteps` by `1` (`arXiv:2507.00617`,
Section 7). -/
theorem precondMppcgRun_totalSteps (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    (precondMppcgRun A prec b l u x₀ Γ k).totalSteps = k := by
  induction k with
  | zero => simp [precondMppcgRun_zero, precondMprgpInit_def, MprgpIterate.totalSteps_apply]
  | succ k ih => rw [precondMppcgRun_succ, precondMppcgStep_totalSteps, ih]

/-- Sharp bounds `k ≤ hessianMults ≤ 2 * k` after `k` iterations of `mprgpRun`, since expansion
steps require two Hessian multiplications while CG and proportioning require one
(`arXiv:2507.00617`, Section 7). -/
theorem mprgpRun_hessianMults_bounds (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    k ≤ (mprgpRun A b l u x₀ Γ αbar k).hessianMults ∧
      (mprgpRun A b l u x₀ Γ αbar k).hessianMults ≤ 2 * k := by
  have h1 := (mprgpRun A b l u x₀ Γ αbar k).totalSteps_le_hessianMults
  have h2 := (mprgpRun A b l u x₀ Γ αbar k).hessianMults_le_two_mul_totalSteps
  rw [mprgpRun_totalSteps] at h1 h2
  exact ⟨h1, h2⟩

/-- Sharp bounds `k ≤ hessianMults ≤ 2 * k` after `k` iterations of `mppcgRun`, since projected
CG expansion steps require two Hessian multiplications while CG and proportioning require one
(`arXiv:2507.00617`, Section 7). -/
theorem mppcgRun_hessianMults_bounds (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    k ≤ (mppcgRun A b l u x₀ Γ k).hessianMults ∧
      (mppcgRun A b l u x₀ Γ k).hessianMults ≤ 2 * k := by
  have h1 := (mppcgRun A b l u x₀ Γ k).totalSteps_le_hessianMults
  have h2 := (mppcgRun A b l u x₀ Γ k).hessianMults_le_two_mul_totalSteps
  rw [mppcgRun_totalSteps] at h1 h2
  exact ⟨h1, h2⟩

/-- Sharp bounds `k ≤ hessianMults ≤ 2 * k` after `k` iterations of `precondMprgpRun`, since
expansion steps require two Hessian multiplications while CG and proportioning require one
(`arXiv:2507.00617`, Section 7). -/
theorem precondMprgpRun_hessianMults_bounds (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    k ≤ (precondMprgpRun A prec b l u x₀ Γ αbar k).hessianMults ∧
      (precondMprgpRun A prec b l u x₀ Γ αbar k).hessianMults ≤ 2 * k := by
  have h1 := (precondMprgpRun A prec b l u x₀ Γ αbar k).totalSteps_le_hessianMults
  have h2 := (precondMprgpRun A prec b l u x₀ Γ αbar k).hessianMults_le_two_mul_totalSteps
  rw [precondMprgpRun_totalSteps] at h1 h2
  exact ⟨h1, h2⟩

/-- Sharp bounds `k ≤ hessianMults ≤ 2 * k` after `k` iterations of `precondMppcgRun`, since
projected CG expansion steps require two Hessian multiplications while CG and proportioning require
one (`arXiv:2507.00617`, Section 7). -/
theorem precondMppcgRun_hessianMults_bounds (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    k ≤ (precondMppcgRun A prec b l u x₀ Γ k).hessianMults ∧
      (precondMppcgRun A prec b l u x₀ Γ k).hessianMults ≤ 2 * k := by
  have h1 := (precondMppcgRun A prec b l u x₀ Γ k).totalSteps_le_hessianMults
  have h2 := (precondMppcgRun A prec b l u x₀ Γ k).hessianMults_le_two_mul_totalSteps
  rw [precondMppcgRun_totalSteps] at h1 h2
  exact ⟨h1, h2⟩

end StepAndHessianAccounting

section ConjugateGradientProperties

variable {ι : Type*} [Fintype ι]

/-- Orthogonality of the updated gradient to the search direction after an unpreconditioned CG
step (`arXiv:2507.00617`, Section 2, Algorithm 2). -/
theorem mprgpCgStep_dot_grad_dir (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι)
    (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    (mprgpCgStep A l u s).g ⬝ᵥ s.p = 0 := by
  rw [mprgpCgStep_def]
  dsimp only
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, cgStepLen_of_ne_zero hp,
    dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]

/-- `A`-conjugacy of consecutive search directions in an unpreconditioned CG step when `A` is
symmetric (`arXiv:2507.00617`, Section 2, Algorithm 2). -/
theorem mprgpCgStep_conjugate {A : Matrix ι ι ℝ} (hA : A.IsSymm) (l u : ι → ℝ)
    (s : MprgpIterate ι) (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    (mprgpCgStep A l u s).p ⬝ᵥ (A *ᵥ s.p) = 0 := by
  rw [mprgpCgStep_def]
  dsimp only
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, cgBeta_of_ne_zero hp,
    div_mul_cancel₀ _ hp, dotProduct_mulVec_symm hA _ s.p, sub_self]

/-- Exact quadratic cost decrease in an unpreconditioned CG step when `A.IsSymm` and
`s.g = qpGrad A b s.x` (`arXiv:2507.00617`, Section 2, Algorithm 2). -/
theorem mprgpCgStep_qpCost_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b l u : ι → ℝ)
    (s : MprgpIterate ι) (hg : s.g = qpGrad A b s.x) (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    qpCost A b (mprgpCgStep A l u s).x =
      qpCost A b s.x - (1 / 2 : ℝ) * (s.g ⬝ᵥ s.p) ^ 2 / (s.p ⬝ᵥ (A *ᵥ s.p)) := by
  rw [mprgpCgStep_def]
  dsimp only
  rw [qpCost_sub_smul hA b s.x s.p, ← hg, cgStepLen_of_ne_zero hp]
  field_simp [hp]
  ring

/-- Quadratic cost non-increase in an unpreconditioned proportioning step when `A.PosSemidef`,
`s.g = qpGrad A b s.x`, and `s.x ∈ boxSet l u` (`arXiv:2507.00617`, Section 2, Algorithm 4). -/
theorem mprgpPropStep_qpCost_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b l u : ι → ℝ)
    (s : MprgpIterate ι) (hg : s.g = qpGrad A b s.x) (hx : s.x ∈ boxSet l u) :
    qpCost A b (mprgpPropStep A l u s).x ≤ qpCost A b s.x := by
  rw [mprgpPropStep_def]
  dsimp only
  set gc := choppedGrad l u s.x s.g
  set α := sdStepLen A l u s.x s.g
  have hα_def : α =
      min (if gc ⬝ᵥ (A *ᵥ gc) = 0 then 0 else (s.g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc)))
        (maxFeasibleStep l u s.x gc) := rfl
  rw [qpCost_sub_smul hA.isHermitian.isSymm b s.x gc α, ← hg]
  have hq_nn : 0 ≤ gc ⬝ᵥ (A *ᵥ gc) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg gc
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hα0 : α = 0 := by
      rw [hα_def]
      split_ifs with hq
      · exact min_eq_left (maxFeasibleStep_nonneg hx)
      · exact (hq hq0.symm).elim
    rw [hα0]
    ring_nf
    exact le_rfl
  · have hα_nn : 0 ≤ α := sdStepLen_nonneg_of_posSemidef hA hx s.g
    have hα_le : α ≤ (s.g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc)) := by
      rw [hα_def]
      split_ifs with hq
      · exact (hq_pos.ne' hq).elim
      · exact min_le_left _ _
    have hmul : α * (gc ⬝ᵥ (A *ᵥ gc)) ≤ s.g ⬝ᵥ gc := (le_div_iff₀ hq_pos).mp hα_le
    have hquad : α * (α * (gc ⬝ᵥ (A *ᵥ gc))) ≤ α * (s.g ⬝ᵥ gc) :=
      mul_le_mul_of_nonneg_left hmul hα_nn
    nlinarith [hα_nn, hq_pos]

/-- Orthogonality of the updated gradient to the search direction after a preconditioned CG step
when `s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z` (`arXiv:2507.00617`, Section 3, Algorithm 7). -/
theorem precondMprgpCgStep_dot_grad_dir (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (l u : ι → ℝ) (s : MprgpIterate ι)
    (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z) (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    (precondMprgpCgStep A prec l u s).g ⬝ᵥ s.p = 0 := by
  rw [precondMprgpCgStep_def]
  dsimp only
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, precondCgStepLen_of_ne_zero hp, ← hgp,
    dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]

/-- `A`-conjugacy of consecutive search directions in a preconditioned CG step when `A` is
symmetric (`arXiv:2507.00617`, Section 3, Algorithm 7). -/
theorem precondMprgpCgStep_conjugate {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (l u : ι → ℝ) (s : MprgpIterate ι)
    (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    (precondMprgpCgStep A prec l u s).p ⬝ᵥ (A *ᵥ s.p) = 0 := by
  rw [precondMprgpCgStep_def]
  dsimp only
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, precondCgBeta_of_ne_zero hp,
    div_mul_cancel₀ _ hp, dotProduct_mulVec_symm hA _ s.p, sub_self]

/-- Exact quadratic cost decrease in a preconditioned CG step when `A.IsSymm`,
`s.g = qpGrad A b s.x`, and `s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z` (`arXiv:2507.00617`, Section 3,
Algorithm 7). -/
theorem precondMprgpCgStep_qpCost_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (s : MprgpIterate ι)
    (hg : s.g = qpGrad A b s.x) (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z)
    (hp : s.p ⬝ᵥ (A *ᵥ s.p) ≠ 0) :
    qpCost A b (precondMprgpCgStep A prec l u s).x =
      qpCost A b s.x - (1 / 2 : ℝ) * (s.g ⬝ᵥ s.z) ^ 2 / (s.p ⬝ᵥ (A *ᵥ s.p)) := by
  rw [precondMprgpCgStep_def]
  dsimp only
  rw [qpCost_sub_smul hA b s.x s.p, ← hg, hgp, precondCgStepLen_of_ne_zero hp]
  field_simp [hp]
  ring

/-- Quadratic cost non-increase in a preconditioned proportioning step when `A.PosSemidef`,
`s.g = qpGrad A b s.x`, and `s.x ∈ boxSet l u` (`arXiv:2507.00617`, Section 3, Algorithm 9). -/
theorem precondMprgpPropStep_qpCost_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (s : MprgpIterate ι)
    (hg : s.g = qpGrad A b s.x) (hx : s.x ∈ boxSet l u) :
    qpCost A b (precondMprgpPropStep A prec l u s).x ≤ qpCost A b s.x :=
  mprgpPropStep_qpCost_le hA b l u s hg hx

end ConjugateGradientProperties

section OptimalFaceConvergence

variable {ι : Type*} [Fintype ι]

private lemma precondInit_cgStep_eq_sub {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ)
    (hx₀ : x₀ ∈ boxSet l u)
    (hz_act : ∀ i ∈ activeSet l u x₀,
      prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) i = 0)
    (hz_free : ∀ i ∈ freeSet l u x₀,
      (A *ᵥ prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))) i = freeGrad l u x₀ (qpGrad A b x₀) i)
    (hx₁ : x₀ - prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) ∈ boxSet l u) :
    let s₀ := precondMprgpInit A prec b l u x₀
    let z₀ := prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))
    precondCgStepLen A s₀.g s₀.z s₀.p ≤ maxFeasibleStep l u s₀.x s₀.p ∧
      (precondMprgpCgStep A prec l u s₀).x = x₀ - z₀ ∧
      freeGrad l u (x₀ - z₀) (qpGrad A b (x₀ - z₀)) = 0 := by
  dsimp only
  set g₀ := qpGrad A b x₀
  set gf₀ := freeGrad l u x₀ g₀
  set z₀ := prec x₀ gf₀
  have hstep :
      precondCgStepLen A g₀ z₀ z₀ ≤ maxFeasibleStep l u x₀ z₀ ∧
        (precondMprgpCgStep A prec l u (precondMprgpInit A prec b l u x₀)).x = x₀ - z₀ := by
    by_cases hz₀ : z₀ = 0
    · have hlen0 : precondCgStepLen A g₀ z₀ z₀ = 0 := by
        simp [hz₀]
      refine ⟨hlen0.symm ▸ maxFeasibleStep_nonneg hx₀, ?_⟩
      rw [precondMprgpCgStep_def, precondMprgpInit_def]
      dsimp only
      change x₀ - precondCgStepLen A g₀ z₀ z₀ • z₀ = x₀ - z₀
      rw [hlen0, hz₀, zero_smul, sub_zero]
    · have hq_pos : 0 < z₀ ⬝ᵥ (A *ᵥ z₀) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hz₀
      have hdot : g₀ ⬝ᵥ z₀ = z₀ ⬝ᵥ (A *ᵥ z₀) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hf : i ∈ freeSet l u x₀
        · have hgi : g₀ i = gf₀ i := by
            simp only [gf₀, freeGrad_apply, mem_freeSet_iff.mp hf, and_self, ↓reduceIte]
          rw [hgi, ← hz_free i hf, mul_comm]
        · have ha : i ∈ activeSet l u x₀ := by
            rw [← activeSet_freeSet_compl (mem_boxSet_iff.mp hx₀)]
            exact hf
          simp [hz_act i ha]
      have hlen1 : precondCgStepLen A g₀ z₀ z₀ = 1 := by
        rw [precondCgStepLen_of_ne_zero hq_pos.ne', hdot, div_self hq_pos.ne']
      have hfeas1 : (1 : ℝ) ≤ maxFeasibleStep l u x₀ z₀ :=
        (sub_smul_mem_boxSet_iff hx₀ hz₀ zero_le_one).mp (by simpa using hx₁)
      refine ⟨hlen1.symm ▸ hfeas1, ?_⟩
      rw [precondMprgpCgStep_def, precondMprgpInit_def]
      dsimp only
      change x₀ - precondCgStepLen A g₀ z₀ z₀ • z₀ = x₀ - z₀
      rw [hlen1, one_smul]
  refine ⟨hstep.1, hstep.2, ?_⟩
  ext i
  simp only [freeGrad_apply, Pi.zero_apply]
  split_ifs with hf₁
  · have hnot_act : i ∉ activeSet l u x₀ := by
      intro ha
      have hza := hz_act i ha
      have hxa : (x₀ - z₀) i = x₀ i := by simp [hza]
      rcases mem_activeSet_iff.mp ha with hl | hu
      · linarith [hf₁.1, hxa]
      · linarith [hf₁.2, hxa]
    have hf₀ : i ∈ freeSet l u x₀ := by
      have hc := activeSet_freeSet_compl (mem_boxSet_iff.mp hx₀)
      have : i ∈ (activeSet l u x₀)ᶜ := hnot_act
      rwa [← hc, compl_compl] at this
    have hgi : g₀ i = gf₀ i := by
      simp only [gf₀, freeGrad_apply, mem_freeSet_iff.mp hf₀, and_self, ↓reduceIte]
    have hgrad1 : qpGrad A b (x₀ - z₀) i = g₀ i - (A *ᵥ z₀) i := by
      simp only [g₀, qpGrad_apply, mulVec_sub, Pi.sub_apply]
      ring
    rw [hgrad1, hgi, hz_free i hf₀, sub_self]
  · rfl

/-- Single-iteration exact face convergence of preconditioned MPRGP (`arXiv:2507.00617`,
Section 7): when starting at `x₀ ∈ boxSet l u` satisfying the CG-branch condition
`‖g^c‖² ≤ Γ² ‖g^f‖²` with an exact face preconditioner step `z₀` whose update `x₀ - z₀` stays
feasible, one iteration of `precondMprgpRun` reaches `x₀ - z₀` and annihilates the free gradient.
-/
theorem precondMprgpRun_one_eq_sub {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ)
    (hx₀ : x₀ ∈ boxSet l u)
    (hprop : choppedGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ choppedGrad l u x₀ (qpGrad A b x₀) ≤
      Γ ^ 2 * (freeGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ freeGrad l u x₀ (qpGrad A b x₀)))
    (hz_act : ∀ i ∈ activeSet l u x₀,
      prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) i = 0)
    (hz_free : ∀ i ∈ freeSet l u x₀,
      (A *ᵥ prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))) i = freeGrad l u x₀ (qpGrad A b x₀) i)
    (hx₁ : x₀ - prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) ∈ boxSet l u) :
    let z₀ := prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))
    let x₁ := (precondMprgpRun A prec b l u x₀ Γ αbar 1).x
    x₁ = x₀ - z₀ ∧ freeGrad l u x₁ (qpGrad A b x₁) = 0 := by
  dsimp only
  obtain ⟨hfeas, hsub, hfg⟩ := precondInit_cgStep_eq_sub hA prec b l u x₀ hx₀ hz_act hz_free hx₁
  have hstep1 :
      (precondMprgpRun A prec b l u x₀ Γ αbar 1).x =
        x₀ - prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) := by
    rw [precondMprgpRun_succ, precondMprgpRun_zero, precondMprgpStep_def]
    dsimp only
    split_ifs <;> first | exact hsub | contradiction
  exact ⟨hstep1, hstep1 ▸ hfg⟩

/-- Single-iteration exact face convergence of preconditioned MPPCG (`arXiv:2507.00617`,
Section 7): when starting at `x₀ ∈ boxSet l u` satisfying the CG-branch condition
`‖g^c‖² ≤ Γ² ‖g^f‖²` with an exact face preconditioner step `z₀` whose update `x₀ - z₀` stays
feasible, one iteration of `precondMppcgRun` reaches `x₀ - z₀` and annihilates the free gradient.
-/
theorem precondMppcgRun_one_eq_sub {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ)
    (hx₀ : x₀ ∈ boxSet l u)
    (hprop : choppedGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ choppedGrad l u x₀ (qpGrad A b x₀) ≤
      Γ ^ 2 * (freeGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ freeGrad l u x₀ (qpGrad A b x₀)))
    (hz_act : ∀ i ∈ activeSet l u x₀,
      prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) i = 0)
    (hz_free : ∀ i ∈ freeSet l u x₀,
      (A *ᵥ prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))) i = freeGrad l u x₀ (qpGrad A b x₀) i)
    (hx₁ : x₀ - prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) ∈ boxSet l u) :
    let z₀ := prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))
    let x₁ := (precondMppcgRun A prec b l u x₀ Γ 1).x
    x₁ = x₀ - z₀ ∧ freeGrad l u x₁ (qpGrad A b x₁) = 0 := by
  dsimp only
  obtain ⟨hfeas, hsub, hfg⟩ := precondInit_cgStep_eq_sub hA prec b l u x₀ hx₀ hz_act hz_free hx₁
  have hstep1 :
      (precondMppcgRun A prec b l u x₀ Γ 1).x =
        x₀ - prec x₀ (freeGrad l u x₀ (qpGrad A b x₀)) := by
    rw [precondMppcgRun_succ, precondMppcgRun_zero, precondMppcgStep_def]
    dsimp only
    split_ifs <;> first | exact hsub | contradiction
  exact ⟨hstep1, hstep1 ▸ hfg⟩

end OptimalFaceConvergence

section NonVacuityWitness

/-- Concrete non-vacuity witness on `Fin 2`: for the identity Hessian `A = 1`, `b = (1, 1)`,
box `[0, 2]²`, and interior starting point `x₀ = (1/2, 1/2)`, one step of `mprgpRun` produces
`x₁ = (1, 1) ∈ [0, 2]²` with `x₁ ≠ x₀` and strictly decreases `qpCost`. -/
theorem exists_fin2_mprgp_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l u x₀ : Fin 2 → ℝ) (Γ αbar : ℝ) (k : ℕ),
      A.PosDef ∧ (∀ i, l i < u i) ∧ x₀ ∈ boxSet l u ∧
      (mprgpRun A b l u x₀ Γ αbar k).x ∈ boxSet l u ∧
      (mprgpRun A b l u x₀ Γ αbar k).x ≠ x₀ ∧
      qpCost A b (mprgpRun A b l u x₀ Γ αbar k).x < qpCost A b x₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let l : Fin 2 → ℝ := fun _ ↦ 0
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let x₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hA : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    simp only [A, one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · have := mul_self_pos.mpr h0
      have := mul_self_nonneg (x 1)
      linarith
    · have := mul_self_nonneg (x 0)
      have := mul_self_pos.mpr h1
      linarith
  refine ⟨A, b, l, u, x₀, 1, 1, 1, hA, ?_, ?_, ?_⟩
  · intro i; norm_num [l, u]
  · rw [mem_boxSet_iff]; intro i; norm_num [l, u, x₀]
  · set g₀ := qpGrad A b x₀
    set gf₀ := freeGrad l u x₀ g₀
    set gc₀ := choppedGrad l u x₀ g₀
    have hg₀ : g₀ = fun _ ↦ -(1 / 2 : ℝ) := by
      ext i; simp only [g₀, A, b, x₀, qpGrad_apply, one_mulVec]; norm_num
    have hgf₀ : gf₀ = fun _ ↦ -(1 / 2 : ℝ) := by
      ext i; simp only [gf₀, hg₀, l, u, x₀, freeGrad_apply]; norm_num
    have hgc₀ : gc₀ = 0 := by
      ext i; simp [gc₀, hg₀, l, u, x₀, choppedGrad_apply]
    have hqp : gf₀ ⬝ᵥ (A *ᵥ gf₀) = (1 / 2 : ℝ) := by
      rw [hgf₀]; simp only [A, one_mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hgp : g₀ ⬝ᵥ gf₀ = (1 / 2 : ℝ) := by
      rw [hg₀, hgf₀]; simp only [dotProduct, Fin.sum_univ_two]; norm_num
    have hlen : cgStepLen A g₀ gf₀ = 1 := by
      rw [cgStepLen_of_ne_zero (by linarith [hqp]), hgp, hqp]
      norm_num
    have hfeas : (1 : ℝ) ≤ maxFeasibleStep l u x₀ gf₀ := by
      refine (sub_smul_mem_boxSet_iff ?_ ?_ zero_le_one).mp ?_
      · rw [mem_boxSet_iff]; intro i; norm_num [l, u, x₀]
      · intro h0
        have := congr_fun h0 0
        rw [hgf₀] at this
        norm_num at this
      · rw [mem_boxSet_iff, hgf₀]
        intro i
        simp only [l, u, x₀, Pi.sub_apply, one_smul]
        norm_num
    have hx₁ : (mprgpRun A b l u x₀ 1 1 1).x = fun _ ↦ (1 : ℝ) := by
      rw [mprgpRun_succ, mprgpRun_zero, mprgpStep_def, mprgpInit_def]
      dsimp only
      change (let gc := gc₀; let gf := gf₀
        if gc ⬝ᵥ gc ≤ (1 : ℝ) ^ 2 * (gf ⬝ᵥ gf) then
          if cgStepLen A g₀ gf₀ ≤ maxFeasibleStep l u x₀ gf₀ then
            mprgpCgStep A l u { x := x₀, g := g₀, z := gf₀, p := gf₀ }
          else mprgpExpStep A b l u 1 { x := x₀, g := g₀, z := gf₀, p := gf₀ }
        else mprgpPropStep A l u { x := x₀, g := g₀, z := gf₀, p := gf₀ }).x = fun _ ↦ 1
      dsimp only
      have hcond1 : gc₀ ⬝ᵥ gc₀ ≤ (1 : ℝ) ^ 2 * (gf₀ ⬝ᵥ gf₀) := by
        rw [hgc₀, hgf₀]
        simp only [dotProduct, Fin.sum_univ_two, Pi.zero_apply]
        norm_num
      rw [ite_eq_left_iff.mpr fun h ↦ (h hcond1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hlen.symm ▸ hfeas)).elim]
      rw [mprgpCgStep_def]
      dsimp only
      rw [hlen, one_smul, hgf₀]
      ext i
      simp only [Pi.sub_apply, x₀]
      norm_num
    rw [hx₁]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_boxSet_iff]; intro i; norm_num [l, u]
    · intro h0
      have := congr_fun h0 0
      norm_num [x₀] at this
    · simp only [A, b, x₀, qpCost_apply, one_mulVec, dotProduct, Fin.sum_univ_two]
      norm_num

end NonVacuityWitness

end Papers.arxiv_2507_00617
