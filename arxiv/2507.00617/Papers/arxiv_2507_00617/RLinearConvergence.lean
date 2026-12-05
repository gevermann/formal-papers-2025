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
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Q-Linear and R-Linear Convergence of MPRGP

Formalization of Theorem 2.1 (`arXiv:2507.00617`, Section 2) under standard Lean axioms, together
with explicit `Fin 2` counterexamples to literal statements in `main.tex` and the sharp repaired
convergence theory on lower-bounded feasible sets $\Omega = \{x \mid l \le x\}$.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

section LowerBoxOperators

variable {ι : Type*}

/-- Lower-bounded feasible region $\Omega = \{x \mid l \le x\}$ (`arXiv:2507.00617`, Thm 2.1). -/
def lowerBoxSet (l : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, l i ≤ x i}

theorem mem_lowerBoxSet_iff {l x : ι → ℝ} : x ∈ lowerBoxSet l ↔ ∀ i, l i ≤ x i := Iff.rfl

/-- Free gradient on `lowerBoxSet l`. -/
noncomputable def lowerFreeGrad (l x g : ι → ℝ) : ι → ℝ :=
  fun i ↦ if l i < x i then g i else 0

/-- Chopped gradient on `lowerBoxSet l`. -/
noncomputable def lowerChoppedGrad (l x g : ι → ℝ) : ι → ℝ :=
  fun i ↦ if l i < x i then 0 else if x i = l i then min (g i) 0 else 0

/-- Projected gradient on `lowerBoxSet l`: $g^P = g^f + g^c$. -/
noncomputable def lowerProjGrad (l x g : ι → ℝ) : ι → ℝ :=
  lowerFreeGrad l x g + lowerChoppedGrad l x g

/-- Coordinatewise Euclidean projection onto `lowerBoxSet l`. -/
def lowerBoxProj (l x : ι → ℝ) : ι → ℝ := fun i ↦ max (l i) (x i)

theorem lowerBoxProj_mem (l x : ι → ℝ) : lowerBoxProj l x ∈ lowerBoxSet l :=
  fun i ↦ le_max_left (l i) (x i)

private lemma lowerChoppedGrad_nonpos (l x g : ι → ℝ) (i : ι) : lowerChoppedGrad l x g i ≤ 0 := by
  simp only [lowerChoppedGrad]; split_ifs <;> [exact le_rfl; exact min_le_right _ _; exact le_rfl]

variable [Fintype ι]

/-- Maximal feasible step length along `-p` in `lowerBoxSet l` (`⊤` when `∀ i, p i ≤ 0`). -/
noncomputable def lowerMaxFeasibleStep (l x p : ι → ℝ) : WithTop ℝ := by
  classical
  exact if hne : (Finset.univ.filter fun i ↦ 0 < p i).Nonempty then
    ↑((Finset.univ.filter fun i ↦ 0 < p i).inf' hne fun i ↦ (x i - l i) / p i)
  else ⊤

theorem lowerMaxFeasibleStep_nonneg {l x p : ι → ℝ} (hx : x ∈ lowerBoxSet l) :
    (0 : WithTop ℝ) ≤ lowerMaxFeasibleStep l x p := by
  classical
  rw [lowerMaxFeasibleStep]; split_ifs with hne
  · exact WithTop.coe_le_coe.mpr (Finset.le_inf' hne _ fun i hi ↦
      div_nonneg (sub_nonneg.mpr (hx i)) (Finset.mem_filter.mp hi).2.le)
  · exact le_top

theorem sub_smul_mem_lowerBoxSet_iff {l x p : ι → ℝ} (hx : x ∈ lowerBoxSet l)
    {α : ℝ} (hα : 0 ≤ α) :
    x - α • p ∈ lowerBoxSet l ↔ (α : WithTop ℝ) ≤ lowerMaxFeasibleStep l x p := by
  classical
  rw [lowerMaxFeasibleStep]; split_ifs with hne
  · rw [WithTop.coe_le_coe, Finset.le_inf'_iff]
    refine ⟨fun hmem i hi ↦ (le_div_iff₀ (Finset.mem_filter.mp hi).2).mpr ?_, fun hle i ↦ ?_⟩
    · have hmi : l i ≤ x i - α * p i := hmem i; linarith
    · change l i ≤ x i - α * p i
      rcases lt_or_ge 0 (p i) with hp | hp
      · linarith [(le_div_iff₀ hp).mp (hle i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩))]
      · linarith [mul_nonpos_of_nonneg_of_nonpos hα hp, hx i]
  · simp only [le_top, iff_true]; intro i; change l i ≤ x i - α * p i
    have hp : p i ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos hα hp, hx i]

private lemma dotProduct_lowerFreeGrad_self (l x g : ι → ℝ) :
    g ⬝ᵥ lowerFreeGrad l x g = lowerFreeGrad l x g ⬝ᵥ lowerFreeGrad l x g :=
  Finset.sum_congr rfl fun i _ ↦ by simp only [lowerFreeGrad]; split_ifs <;> ring

private lemma dotProduct_lowerChoppedGrad_self (l x g : ι → ℝ) :
    g ⬝ᵥ lowerChoppedGrad l x g = lowerChoppedGrad l x g ⬝ᵥ lowerChoppedGrad l x g :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp only [lowerChoppedGrad]; split_ifs
    · ring
    · rcases le_total (g i) 0 with h | h <;> [simp [min_eq_left h]; simp [min_eq_right h]]
    · ring

theorem dotProduct_lowerFreeGrad_lowerChoppedGrad (l x g : ι → ℝ) :
    lowerFreeGrad l x g ⬝ᵥ lowerChoppedGrad l x g = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp only [lowerFreeGrad, lowerChoppedGrad]; split_ifs <;> ring

theorem norm_sq_lowerProjGrad (l x g : ι → ℝ) :
    lowerProjGrad l x g ⬝ᵥ lowerProjGrad l x g =
      lowerFreeGrad l x g ⬝ᵥ lowerFreeGrad l x g +
        lowerChoppedGrad l x g ⬝ᵥ lowerChoppedGrad l x g := by
  have h1 := dotProduct_lowerFreeGrad_lowerChoppedGrad l x g
  have h2 : lowerChoppedGrad l x g ⬝ᵥ lowerFreeGrad l x g = 0 := by rwa [dotProduct_comm]
  simp only [lowerProjGrad, add_dotProduct, dotProduct_add, h1, h2, add_zero, zero_add]

end LowerBoxOperators

section TextbookMprgpHalf

variable {ι : Type*} [Fintype ι]

/-- Textbook two-sided expansion step using `freeGrad` at $x_{k+1/2}$ (commented `main.tex:359`). -/
noncomputable def mprgpExpStepHalf (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let αf := maxFeasibleStep l u s.x s.p
  let xHalf := s.x - αf • s.p
  let xNext := boxProj l u (xHalf - αbar • freeGrad l u xHalf (s.g - αf • (A *ᵥ s.p)))
  let gNext := qpGrad A b xNext
  let gfNext := freeGrad l u xNext gNext
  { x := xNext, g := gNext, z := gfNext, p := gfNext,
    cgSteps := s.cgSteps, expSteps := s.expSteps + 1, propSteps := s.propSteps }

/-- One iteration of textbook two-sided MPRGP using `mprgpExpStepHalf`. -/
noncomputable def mprgpStepHalf (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  if choppedGrad l u s.x s.g ⬝ᵥ choppedGrad l u s.x s.g ≤
      Γ ^ 2 * (freeGrad l u s.x s.g ⬝ᵥ freeGrad l u s.x s.g) then
    if cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p then mprgpCgStep A l u s
    else mprgpExpStepHalf A b l u αbar s
  else mprgpPropStep A l u s

/-- Multi-step run of textbook two-sided MPRGP using `mprgpStepHalf`. -/
noncomputable def mprgpRunHalf (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (mprgpStepHalf A b l u Γ αbar)^[k] (mprgpInit A b l u x₀)

@[simp]
theorem mprgpRunHalf_zero (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) :
    mprgpRunHalf A b l u x₀ Γ αbar 0 = mprgpInit A b l u x₀ := by rw [mprgpRunHalf]; rfl

@[simp]
theorem mprgpRunHalf_succ (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    mprgpRunHalf A b l u x₀ Γ αbar (k + 1) =
      mprgpStepHalf A b l u Γ αbar (mprgpRunHalf A b l u x₀ Γ αbar k) :=
  Function.iterate_succ_apply' _ k _

/-- Steepest-descent step length along `-lowerChoppedGrad l x g` on `lowerBoxSet l`. -/
noncomputable def lowerSdStepLen (A : Matrix ι ι ℝ) (l x g : ι → ℝ) : ℝ :=
  let gc := lowerChoppedGrad l x g
  if gc ⬝ᵥ (A *ᵥ gc) = 0 then 0 else (g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc))

/-- Initial iterate for lower-bounded textbook MPRGP. -/
noncomputable def lowerMprgpInit (A : Matrix ι ι ℝ) (b l x₀ : ι → ℝ) : MprgpIterate ι :=
  let g₀ := qpGrad A b x₀
  let gf₀ := lowerFreeGrad l x₀ g₀
  { x := x₀, g := g₀, z := gf₀, p := gf₀, cgSteps := 0, expSteps := 0, propSteps := 0 }

/-- Lower-bounded CG step. -/
noncomputable def lowerMprgpCgStep (A : Matrix ι ι ℝ) (l : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let α := cgStepLen A s.g s.p
  let xNext := s.x - α • s.p
  let gNext := s.g - α • (A *ᵥ s.p)
  let gfNext := lowerFreeGrad l xNext gNext
  { x := xNext, g := gNext, z := gfNext, p := gfNext - cgBeta A s.p gfNext • s.p,
    cgSteps := s.cgSteps + 1, expSteps := s.expSteps, propSteps := s.propSteps }

/-- Lower-bounded textbook expansion step using `lowerFreeGrad l xHalf gHalf`. -/
noncomputable def lowerMprgpExpStepHalf (A : Matrix ι ι ℝ) (b l : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let αf := (lowerMaxFeasibleStep l s.x s.p).untopD 0
  let xHalf := s.x - αf • s.p
  let xNext := lowerBoxProj l (xHalf - αbar • lowerFreeGrad l xHalf (s.g - αf • (A *ᵥ s.p)))
  let gNext := qpGrad A b xNext
  let gfNext := lowerFreeGrad l xNext gNext
  { x := xNext, g := gNext, z := gfNext, p := gfNext,
    cgSteps := s.cgSteps, expSteps := s.expSteps + 1, propSteps := s.propSteps }

/-- Lower-bounded proportioning step along `-lowerChoppedGrad l s.x s.g`. -/
noncomputable def lowerMprgpPropStep (A : Matrix ι ι ℝ) (l : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let gc := lowerChoppedGrad l s.x s.g
  let α := lowerSdStepLen A l s.x s.g
  let xNext := s.x - α • gc
  let gNext := s.g - α • (A *ᵥ gc)
  let gfNext := lowerFreeGrad l xNext gNext
  { x := xNext, g := gNext, z := gfNext, p := gfNext,
    cgSteps := s.cgSteps, expSteps := s.expSteps, propSteps := s.propSteps + 1 }

/-- One iteration of lower-bounded textbook MPRGP (`lowerBoxSet l`). -/
noncomputable def lowerMprgpStepHalf (A : Matrix ι ι ℝ) (b l : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  if lowerChoppedGrad l s.x s.g ⬝ᵥ lowerChoppedGrad l s.x s.g ≤
      Γ ^ 2 * (lowerFreeGrad l s.x s.g ⬝ᵥ lowerFreeGrad l s.x s.g) then
    if (cgStepLen A s.g s.p : WithTop ℝ) ≤ lowerMaxFeasibleStep l s.x s.p then
      lowerMprgpCgStep A l s
    else lowerMprgpExpStepHalf A b l αbar s
  else lowerMprgpPropStep A l s

/-- Multi-step run of lower-bounded textbook MPRGP (`lowerBoxSet l`). -/
noncomputable def lowerMprgpRunHalf (A : Matrix ι ι ℝ) (b l x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (lowerMprgpStepHalf A b l Γ αbar)^[k] (lowerMprgpInit A b l x₀)

@[simp]
theorem lowerMprgpRunHalf_zero (A : Matrix ι ι ℝ) (b l x₀ : ι → ℝ) (Γ αbar : ℝ) :
    lowerMprgpRunHalf A b l x₀ Γ αbar 0 = lowerMprgpInit A b l x₀ := by
  rw [lowerMprgpRunHalf]; rfl

@[simp]
theorem lowerMprgpRunHalf_succ (A : Matrix ι ι ℝ) (b l x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    lowerMprgpRunHalf A b l x₀ Γ αbar (k + 1) =
      lowerMprgpStepHalf A b l Γ αbar (lowerMprgpRunHalf A b l x₀ Γ αbar k) :=
  Function.iterate_succ_apply' _ k _

end TextbookMprgpHalf

section SpectralAndRateConstants

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Smallest eigenvalue of a symmetric real matrix (zero if not Hermitian). -/
noncomputable def minEig (A : Matrix ι ι ℝ) : ℝ :=
  if h : A.IsHermitian then
    h.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  else 0

private lemma minEig_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    minEig A = hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simp only [minEig, hA, ↓reduceDIte]

private lemma minEig_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    minEig A ≤ hA.eigenvalues i := by
  rw [minEig_eq hA]
  exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i).isLt))

private lemma eigenvalues_le_opNorm {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (i : ι) :
    hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_eigenvalues₀_zero]
  exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

private lemma minEig_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < minEig A := by
  rw [minEig_eq hA.isHermitian]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← show hA.isHermitian.eigenvalues (e ⟨Fintype.card ι - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) =
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ by simp [IsHermitian.eigenvalues, e]]
  exact hA.eigenvalues_pos _

private lemma minEig_le_opNorm {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : minEig A ≤ ‖A‖ := by
  rw [minEig_eq hA.isHermitian, hA.l2_opNorm_eq_eigenvalues₀_zero]
  exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

private lemma opNorm_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < ‖A‖ :=
  (minEig_pos hA).trans_le (minEig_le_opNorm hA.posSemidef)

private lemma eigen_quadratic_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) :
    minEig A * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * (x ⬝ᵥ x) ∧
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * (x ⬝ᵥ (A *ᵥ x)) := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hA.isHermitian.eigenvalues
  let y : ι → ℝ := Uᵀ *ᵥ x
  have hUs : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hU1 : Uᵀ * U = 1 := hUs ▸ hA.isHermitian.eigenvectorUnitary.prop.1
  have hU2 : U * Uᵀ = 1 := hUs ▸ hA.isHermitian.eigenvectorUnitary.prop.2
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    rw [← hUs]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.isHermitian.spectral_theorem
  have hAx : A *ᵥ x = U *ᵥ (Matrix.diagonal d *ᵥ y) := by
    rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hUy : U *ᵥ y = x := by simp only [y, mulVec_mulVec, hU2, one_mulVec]
  have hUt : ∀ u v : ι → ℝ, (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = u ⬝ᵥ v := fun u v ↦ by
    have ht : (U *ᵥ u) ᵥ* U = Uᵀ *ᵥ (U *ᵥ u) := by
      simpa only [Matrix.transpose_transpose] using vecMul_transpose Uᵀ (U *ᵥ u)
    rw [dotProduct_mulVec, ht, mulVec_mulVec, hU1, one_mulVec]
  have hnorm_sq : x ⬝ᵥ x = ∑ i, y i ^ 2 := by rw [← hUy, hUt, dotProduct]; simp only [← sq]
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i, d i * y i ^ 2 := by
    rw [hAx, ← hUy, hUt]; simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, d i ^ 2 * y i ^ 2 := by
    rw [hAx, hUt]; simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnorm_sq, hquad, hsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (minEig_le_eigenvalues hA.isHermitian i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (eigenvalues_le_opNorm hA.posSemidef i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ ?_⟩
  have h1 : d i ^ 2 ≤ ‖A‖ * d i := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (eigenvalues_le_opNorm hA.posSemidef i)
      (hA.eigenvalues_pos i).le
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (y i))]

private lemma l2CondNumber_eq_opNorm_div_minEig {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber = ‖A‖ / minEig A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹
  have hinv_eq : A⁻¹ = (U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id]
    have hdd : Matrix.diagonal hA.isHermitian.eigenvalues * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, mul_inv_cancel₀ (hA.eigenvalues_pos i).ne']
      · simp [hij]
    calc (U : Matrix ι ι ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
          star (U : Matrix ι ι ℝ) *
          ((U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ))
        = (U : Matrix ι ι ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
            (star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) * Matrix.diagonal d *
            star (U : Matrix ι ι ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℝ) * (Matrix.diagonal hA.isHermitian.eigenvalues * Matrix.diagonal d) *
            star (U : Matrix ι ι ℝ) := by
              rw [U.prop.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdd, Matrix.mul_one, U.prop.2]
  have hinv_norm : ‖A⁻¹‖ = (minEig A)⁻¹ := by
    rw [hinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    have hmp := minEig_pos hA
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmp.le)).2 fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hA.eigenvalues_pos i).le)]
      exact inv_anti₀ hmp (minEig_le_eigenvalues hA.isHermitian i)
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      let i0 := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      have hi0 : hA.isHermitian.eigenvalues i0 = minEig A := by
        rw [minEig_eq hA.isHermitian]; simp [IsHermitian.eigenvalues, i0, e]
      simpa only [d, hi0, Real.norm_of_nonneg (inv_nonneg.mpr hmp.le)] using norm_le_pi_norm d i0
  rw [Matrix.l2CondNumber_def, hinv_norm, div_eq_mul_inv]

/-- MPRGP convergence rate $\eta = 1 - \widehat{\alpha} \lambda_{\min} / (\vartheta +
\vartheta \widehat{\Gamma}^2)$ (`arXiv:2507.00617`, Theorem 2.1). -/
noncomputable def mprgpEta (A : Matrix ι ι ℝ) (Γ αbar : ℝ) : ℝ :=
  let ΓHat := max Γ Γ⁻¹
  let ϑ := 2 * max (αbar * ‖A‖) 1
  let αHat := min αbar (2 / ‖A‖ - αbar)
  1 - (αHat * minEig A) / (ϑ + ϑ * ΓHat ^ 2)

private lemma one_le_max_inv {Γ : ℝ} (hΓ : 0 < Γ) : 1 ≤ max Γ Γ⁻¹ := by
  rcases le_total 1 Γ with h | h
  · exact h.trans (le_max_left _ _)
  · exact ((one_le_inv₀ hΓ).mpr h).trans (le_max_right _ _)

theorem mprgpEta_bounds_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {Γ αbar : ℝ}
    (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖) :
    0 ≤ mprgpEta A Γ αbar ∧ mprgpEta A Γ αbar ≤ 1 := by
  dsimp only [mprgpEta]
  have hnorm := opNorm_pos_of_posDef hA; have hmin := minEig_pos hA
  have hden : (4 : ℝ) ≤ 2 * max (αbar * ‖A‖) 1 + 2 * max (αbar * ‖A‖) 1 * (max Γ Γ⁻¹) ^ 2 := by
    nlinarith [le_max_right (αbar * ‖A‖) 1, one_le_max_inv hΓ]
  have hαHat_nn : 0 ≤ min αbar (2 / ‖A‖ - αbar) := le_min hα0.le (sub_nonneg.mpr hαu)
  have hαHat_le : min αbar (2 / ‖A‖ - αbar) ≤ 1 / ‖A‖ := by
    have : 2 / ‖A‖ = 2 * (1 / ‖A‖) := by ring
    linarith [min_le_left αbar (2 / ‖A‖ - αbar), min_le_right αbar (2 / ‖A‖ - αbar)]
  have hnum_le : min αbar (2 / ‖A‖ - αbar) * minEig A ≤ 1 :=
    (mul_le_mul hαHat_le (minEig_le_opNorm hA.posSemidef) hmin.le (by positivity)).trans_eq
      (one_div_mul_cancel hnorm.ne')
  have h1 : 0 ≤ (min αbar (2 / ‖A‖ - αbar) * minEig A) /
      (2 * max (αbar * ‖A‖) 1 + 2 * max (αbar * ‖A‖) 1 * (max Γ Γ⁻¹) ^ 2) :=
    div_nonneg (mul_nonneg hαHat_nn hmin.le) (by linarith)
  have h2 : (min αbar (2 / ‖A‖ - αbar) * minEig A) /
      (2 * max (αbar * ‖A‖) 1 + 2 * max (αbar * ‖A‖) 1 * (max Γ Γ⁻¹) ^ 2) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Strict contraction bounds `0 ≤ mprgpEta A Γ αbar < 1` for `0 < Γ` and
`0 < αbar < 2 / ‖A‖` (`arXiv:2507.00617`, Theorem 2.1). -/
theorem mprgpEta_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef) {Γ αbar : ℝ}
    (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar < 2 / ‖A‖) :
    0 ≤ mprgpEta A Γ αbar ∧ mprgpEta A Γ αbar < 1 := by
  refine ⟨(mprgpEta_bounds_le hA hΓ hα0 hαu.le).1, ?_⟩
  dsimp only [mprgpEta]
  have hαHat_pos : 0 < min αbar (2 / ‖A‖ - αbar) := lt_min hα0 (sub_pos.mpr hαu)
  have hden_pos : 0 < 2 * max (αbar * ‖A‖) 1 + 2 * max (αbar * ‖A‖) 1 * (max Γ Γ⁻¹) ^ 2 := by
    nlinarith [le_max_right (αbar * ‖A‖) 1, one_le_max_inv hΓ]
  linarith [div_pos (mul_pos hαHat_pos (minEig_pos hA)) hden_pos]

/-- Optimal convergence bound $\eta^{\mathrm{opt}} = 1 - \kappa(A)^{-1} / 4$ achieved at
$\Gamma = 1$ and $\overline{\alpha} = \|A\|^{-1}$ (`arXiv:2507.00617`, Section 2). -/
theorem mprgpEta_opt {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    mprgpEta A 1 ‖A‖⁻¹ = 1 - A.l2CondNumber⁻¹ / 4 := by
  dsimp only [mprgpEta]
  rw [l2CondNumber_eq_opNorm_div_minEig hA]
  have hnorm : ‖A‖ ≠ 0 := (opNorm_pos_of_posDef hA).ne'
  have hmin : minEig A ≠ 0 := (minEig_pos hA).ne'
  have h2 : 2 / ‖A‖ - ‖A‖⁻¹ = ‖A‖⁻¹ := by field_simp [hnorm]; ring
  rw [inv_mul_cancel₀ hnorm, h2, inv_one, max_self, min_self, inv_div]
  field_simp [hnorm, hmin]; ring

end SpectralAndRateConstants

section LowerBoxMinimizerAndErrorBound

variable {ι : Type*} [Fintype ι]

/-- Variational optimality characterization on `lowerBoxSet l` for a positive semidefinite `A`. -/
theorem isMinOn_qpCost_lowerBoxSet_iff_variational {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (b : ι → ℝ) {l x : ι → ℝ} (hx : x ∈ lowerBoxSet l) :
    IsMinOn (qpCost A b) (lowerBoxSet l) x ↔
      ∀ y ∈ lowerBoxSet l, 0 ≤ qpGrad A b x ⬝ᵥ (y - x) := by
  have hsymm := hA.isHermitian.isSymm
  refine ⟨fun hmin y hy ↦ ?_, fun hvar y hy ↦ ?_⟩
  · by_contra hneg; push Not at hneg; let d := y - x
    have hq_nn : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg d
    have hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ lowerBoxSet l := fun t ht i ↦ by
      have : (x + t • d) i = (1 - t) * x i + t * y i := by simp [d]; ring
      rw [this]; nlinarith [ht.1, ht.2, hx i, hy i]
    rcases eq_or_lt_of_le hq_nn with hq0 | hqpos
    · have h1 : qpCost A b x ≤ qpCost A b (x + (1 : ℝ) • d) := hmin (hconv 1 ⟨zero_le_one, le_rfl⟩)
      have heq := qpCost_sub_eq hsymm b x (x + (1 : ℝ) • d)
      rw [show x + (1 : ℝ) • d - x = d by ext i; simp, ← hq0, mul_zero, add_zero] at heq; linarith
    · let t : ℝ := min 1 ((-(qpGrad A b x ⬝ᵥ d)) / (d ⬝ᵥ (A *ᵥ d)))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hqpos)
      have hmin_t : qpCost A b x ≤ qpCost A b (x + t • d) :=
        hmin (hconv t ⟨ht_pos.le, min_le_left _ _⟩)
      have heq := qpCost_sub_eq hsymm b x (x + t • d)
      rw [show x + t • d - x = t • d by ext i; simp, dotProduct_smul, mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at heq
      have ht_le : t ≤ -(qpGrad A b x ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d)) := min_le_right _ _
      nlinarith [ht_pos, hneg, (le_div_iff₀ hqpos).mp ht_le]
  · have heq := qpCost_sub_eq hsymm b x y
    have hq_nn : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (y - x)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - x)
    change qpCost A b x ≤ qpCost A b y; linarith [hvar y hy]

/-- Energy-norm bound `(x - xHat)ᵀ A (x - xHat) ≤ 2 (f(x) - f(xHat))` on `lowerBoxSet l`. -/
theorem energy_sq_le_two_mul_qpCost_sub {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ)
    {l xHat x : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat) (hx : x ∈ lowerBoxSet l) :
    (x - xHat) ⬝ᵥ (A *ᵥ (x - xHat)) ≤ 2 * (qpCost A b x - qpCost A b xHat) := by
  have hvar := (isMinOn_qpCost_lowerBoxSet_iff_variational hA b hxHat_mem).mp hxHat x hx
  linarith [qpCost_sub_eq hA.isHermitian.isSymm b xHat x]

variable [Nonempty ι]

/-- Existence and uniqueness of the global minimizer $\widehat{x}$ of `qpCost A b` on
`lowerBoxSet l` for SPD `A` (`arXiv:2507.00617`, Theorem 2.1). -/
theorem existsUnique_isMinOn_qpCost_lowerBoxSet {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l : ι → ℝ) :
    ∃! xHat : ι → ℝ, xHat ∈ lowerBoxSet l ∧ IsMinOn (qpCost A b) (lowerBoxSet l) xHat := by
  classical
  set lmin := minEig A; have hlmin : 0 < lmin := minEig_pos hA
  have hcoerc : ∀ x : ι → ℝ,
      (lmin / 4) * (x ⬝ᵥ x) - (1 / lmin) * (b ⬝ᵥ b) ≤ qpCost A b x := fun x ↦ by
    have hquad := (eigen_quadratic_bounds hA x).1
    have hlin : x ⬝ᵥ b ≤ (lmin / 4) * (x ⬝ᵥ x) + (1 / lmin) * (b ⬝ᵥ b) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have : (lmin / 4) * (x i * x i) + (1 / lmin) * (b i * b i) - x i * b i =
          (lmin * x i - 2 * b i) ^ 2 / (4 * lmin) := by field_simp [hlmin.ne']; ring
      linarith [show 0 ≤ (lmin * x i - 2 * b i) ^ 2 / (4 * lmin) by positivity]
    rw [qpCost_apply]; linarith
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |l i|)
  set C := max 0 ((4 / lmin) * (qpCost A b l + (1 / lmin) * (b ⬝ᵥ b)))
  set R := max M (Real.sqrt C) + 1
  have hR_pos : 0 < R := by linarith [Real.sqrt_nonneg C, le_max_right M (Real.sqrt C)]
  let K : Set (ι → ℝ) := Set.Icc (fun i ↦ max (l i) (-R)) (fun _ ↦ R)
  have hK_sub : K ⊆ lowerBoxSet l := fun x hx i ↦ (le_max_left (l i) (-R)).trans (hx.1 i)
  have hl_mem : l ∈ K := ⟨fun i ↦ max_le le_rfl (by
      linarith [Finset.le_sup' (fun j ↦ |l j|) (Finset.mem_univ i),
        le_max_left M (Real.sqrt C), neg_abs_le (l i)]),
    fun i ↦ by linarith [Finset.le_sup' (fun j ↦ |l j|) (Finset.mem_univ i),
      le_max_left M (Real.sqrt C), le_abs_self (l i)]⟩
  have hcont : Continuous (qpCost A b) := by
    rw [show qpCost A b = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) - x ⬝ᵥ b from
      funext (qpCost_apply A b)]
    have h1 : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) := by
      simp only [dotProduct, mulVec]; fun_prop
    have h2 : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ b := by simp only [dotProduct]; fun_prop
    fun_prop
  obtain ⟨xHat, hxHat_K, hxHat_minK⟩ := isCompact_Icc.exists_isMinOn ⟨l, hl_mem⟩ hcont.continuousOn
  have hxHat_min : IsMinOn (qpCost A b) (lowerBoxSet l) xHat := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact hxHat_minK hxK
    · have ⟨i, hi⟩ : ∃ i, R < |x i| := by
        by_contra hall; push Not at hall; apply hxK
        exact ⟨fun i ↦ max_le (hx i) (by linarith [neg_abs_le (x i), hall i]),
          fun i ↦ by linarith [le_abs_self (x i), hall i]⟩
      have hdot : (x i) ^ 2 ≤ x ⬝ᵥ x := by
        simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j ↦ x j * x j)
          (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      have hx2_gt : C < x ⬝ᵥ x := by
        have hsq : C = (Real.sqrt C) ^ 2 := (Real.sq_sqrt (le_max_left 0 _)).symm
        have h1 : R ^ 2 < (x i) ^ 2 := by rw [← sq_abs (x i)]; nlinarith [hR_pos, hi]
        nlinarith [Real.sqrt_nonneg C,
          lt_of_le_of_lt (le_max_right M (Real.sqrt C)) (by linarith : max M (Real.sqrt C) < R)]
      have hle2 : qpCost A b l + (1 / lmin) * (b ⬝ᵥ b) ≤ (lmin / 4) * C := by
        rw [← show (lmin / 4) * ((4 / lmin) * (qpCost A b l + (1 / lmin) * (b ⬝ᵥ b))) =
          qpCost A b l + (1 / lmin) * (b ⬝ᵥ b) by field_simp [hlmin.ne']]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hmul := mul_lt_mul_of_pos_left hx2_gt (by positivity : 0 < lmin / 4)
      have hmin_l : qpCost A b xHat ≤ qpCost A b l := hxHat_minK hl_mem
      change qpCost A b xHat ≤ qpCost A b x; linarith [hcoerc x]
  refine ⟨xHat, ⟨hK_sub hxHat_K, hxHat_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  have hcost_eq : qpCost A b y = qpCost A b xHat :=
    le_antisymm (hy_min (hK_sub hxHat_K)) (hxHat_min hy_mem)
  have hq_le := energy_sq_le_two_mul_qpCost_sub hA.posSemidef b (hK_sub hxHat_K) hxHat_min hy_mem
  rw [hcost_eq, sub_self, mul_zero] at hq_le
  by_contra hne
  linarith [show 0 < (y - xHat) ⬝ᵥ (A *ᵥ (y - xHat)) by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)]

variable [DecidableEq ι]

/-- Dostál's Lemma 5.11: `f(x) - f(xHat) ≤ (2 * minEig A)⁻¹ * ‖lowerProjGrad l x g‖₂²`. -/
theorem qpCost_sub_le_projGrad_sq {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l xHat x : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l) (hx : x ∈ lowerBoxSet l) :
    let gP := lowerProjGrad l x (qpGrad A b x)
    qpCost A b x - qpCost A b xHat ≤ (1 / (2 * minEig A)) * (gP ⬝ᵥ gP) := by
  dsimp only
  set g := qpGrad A b x; set gP := lowerProjGrad l x g; set d := xHat - x; set lmin := minEig A
  have hlmin : 0 < lmin := minEig_pos hA
  have hgp_le : gP ⬝ᵥ d ≤ g ⬝ᵥ d := Finset.sum_le_sum fun i _ ↦ by
    simp only [gP, lowerProjGrad, lowerFreeGrad, lowerChoppedGrad, Pi.add_apply]
    rcases lt_or_eq_of_le (hx i) with hlt | heq
    · simp [hlt]
    · have hd_nn : 0 ≤ d i := sub_nonneg.mpr (heq ▸ hxHat_mem i)
      simp only [heq.symm, lt_self_iff_false, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_right (min_le_left (g i) 0) hd_nn
  have hquad := (eigen_quadratic_bounds hA d).1
  have hexp := qpCost_sub_eq hA.isHermitian.isSymm b x xHat
  have hcomplete : -(gP ⬝ᵥ d) - (lmin / 2) * (d ⬝ᵥ d) ≤ (1 / (2 * lmin)) * (gP ⬝ᵥ gP) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ (gP i + lmin * d i) ^ 2 / (2 * lmin) := by positivity
    have hid : (1 / (2 * lmin)) * (gP i * gP i) - (-(gP i * d i) - (lmin / 2) * (d i * d i)) =
        (gP i + lmin * d i) ^ 2 / (2 * lmin) := by field_simp [hlmin.ne']; ring
    linarith
  change qpCost A b x - qpCost A b xHat ≤ (1 / (2 * lmin)) * (gP ⬝ᵥ gP); linarith

end LowerBoxMinimizerAndErrorBound

section MprgpInvariantsAndConvergence

variable {ι : Type*} [Fintype ι]

/-- Full MPRGP trajectory invariant on `lowerBoxSet l`: gradient consistency, feasibility,
`z = g^f`, inner-product alignment `g ⬝ᵥ p = ‖g^f‖²`, and `pᵀ A p ≤ (g^f)ᵀ A g^f`. -/
def LowerMprgpInvariant (A : Matrix ι ι ℝ) (b l : ι → ℝ) (s : MprgpIterate ι) : Prop :=
  s.g = qpGrad A b s.x ∧ s.x ∈ lowerBoxSet l ∧ s.z = lowerFreeGrad l s.x s.g ∧
    s.g ⬝ᵥ s.p = s.z ⬝ᵥ s.z ∧ s.p ⬝ᵥ (A *ᵥ s.p) ≤ s.z ⬝ᵥ (A *ᵥ s.z)

private lemma dotProduct_mulVec_symm_local {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_comm u, dotProduct_mulVec, ← vecMul_transpose, hA.eq,
    ← dotProduct_mulVec, dotProduct_comm]

private lemma grad_sub_smul_eq {A : Matrix ι ι ℝ} {b x g d : ι → ℝ} (hg : g = qpGrad A b x)
    (α : ℝ) : g - α • (A *ᵥ d) = qpGrad A b (x - α • d) := by
  ext i; simp [hg, qpGrad_apply, mulVec_sub, mulVec_smul]; ring

private lemma dotProduct_self_nonneg_local (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma lowerSdStepLen_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (l x g : ι → ℝ) :
    0 ≤ lowerSdStepLen A l x g := by
  simp only [lowerSdStepLen]; split_ifs with hq
  · exact le_rfl
  · rw [dotProduct_lowerChoppedGrad_self]
    exact div_nonneg (dotProduct_self_nonneg_local _)
      (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (lowerChoppedGrad l x g))

theorem lowerMprgpInit_invariant (A : Matrix ι ι ℝ) (b : ι → ℝ) {l x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ lowerBoxSet l) : LowerMprgpInvariant A b l (lowerMprgpInit A b l x₀) :=
  ⟨rfl, hx₀, rfl, dotProduct_lowerFreeGrad_self l x₀ (qpGrad A b x₀), le_rfl⟩

theorem lowerMprgpStepHalf_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b l : ι → ℝ)
    (Γ αbar : ℝ) {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s) :
    LowerMprgpInvariant A b l (lowerMprgpStepHalf A b l Γ αbar s) := by
  obtain ⟨hg, hx, _, hgp, _⟩ := hs
  rw [lowerMprgpStepHalf]
  split_ifs with hprop hcg
  · have hα_nn : 0 ≤ cgStepLen A s.g s.p := by
      rw [cgStepLen_def]; split_ifs with hp
      · exact le_rfl
      · exact div_nonneg (hgp ▸ dotProduct_self_nonneg_local s.z)
          (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg s.p)
    refine ⟨grad_sub_smul_eq hg _, (sub_smul_mem_lowerBoxSet_iff hx hα_nn).mpr hcg, rfl, ?_, ?_⟩
    · by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
      · simp only [lowerMprgpCgStep, cgBeta_def, hp, ↓reduceIte, zero_smul, sub_zero]
        exact dotProduct_lowerFreeGrad_self _ _ _
      · have horth : (s.g - cgStepLen A s.g s.p • (A *ᵥ s.p)) ⬝ᵥ s.p = 0 := by
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, cgStepLen_of_ne_zero hp,
            dotProduct_comm (A *ᵥ s.p) s.p, div_mul_cancel₀ _ hp, sub_self]
        dsimp only [lowerMprgpCgStep]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, mul_zero, sub_zero]
        exact dotProduct_lowerFreeGrad_self _ _ _
    · by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
      · simp [lowerMprgpCgStep, cgBeta_def, hp]
      · dsimp only [lowerMprgpCgStep]
        set gfNext := lowerFreeGrad l (s.x - cgStepLen A s.g s.p • s.p)
          (s.g - cgStepLen A s.g s.p • (A *ᵥ s.p))
        set β := cgBeta A s.p gfNext
        have hsymm := hA.isHermitian.isSymm
        have hconj : (gfNext - β • s.p) ⬝ᵥ (A *ᵥ s.p) = 0 := by
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, show β = (s.p ⬝ᵥ (A *ᵥ gfNext)) /
              (s.p ⬝ᵥ (A *ᵥ s.p)) from cgBeta_of_ne_zero hp,
            div_mul_cancel₀ _ hp, dotProduct_mulVec_symm_local hsymm gfNext s.p, sub_self]
        have hpyth : gfNext ⬝ᵥ (A *ᵥ gfNext) =
            (gfNext - β • s.p) ⬝ᵥ (A *ᵥ (gfNext - β • s.p)) + β ^ 2 * (s.p ⬝ᵥ (A *ᵥ s.p)) := by
          have hsplit : gfNext = (gfNext - β • s.p) + β • s.p := by abel
          conv_lhs => rw [hsplit]
          rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, mulVec_smul,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul,
            dotProduct_mulVec_symm_local hsymm s.p (gfNext - β • s.p), hconj]; ring
        have hq_nn : 0 ≤ s.p ⬝ᵥ (A *ᵥ s.p) := by
          simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg s.p
        nlinarith [sq_nonneg β, hq_nn]
  · exact ⟨rfl, lowerBoxProj_mem l _, rfl, dotProduct_lowerFreeGrad_self _ _ _, le_rfl⟩
  · have hα_nn := lowerSdStepLen_nonneg hA l s.x s.g
    have hxNext : s.x - lowerSdStepLen A l s.x s.g • lowerChoppedGrad l s.x s.g ∈ lowerBoxSet l :=
      fun i ↦ by
        change l i ≤ s.x i - lowerSdStepLen A l s.x s.g * lowerChoppedGrad l s.x s.g i
        linarith [mul_nonpos_of_nonneg_of_nonpos hα_nn (lowerChoppedGrad_nonpos l s.x s.g i), hx i]
    exact ⟨grad_sub_smul_eq hg _, hxNext, rfl, dotProduct_lowerFreeGrad_self _ _ _, le_rfl⟩

theorem lowerMprgpRunHalf_invariant {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ)
    {l x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l) (Γ αbar : ℝ) (k : ℕ) :
    LowerMprgpInvariant A b l (lowerMprgpRunHalf A b l x₀ Γ αbar k) := by
  induction k with
  | zero => exact lowerMprgpInit_invariant A b hx₀
  | succ k ih => rw [lowerMprgpRunHalf_succ]; exact lowerMprgpStepHalf_invariant hA b l Γ αbar ih

private lemma qpCost_lineSearch_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm) {b x g d : ι → ℝ}
    (hg : g = qpGrad A b x) (hq : d ⬝ᵥ (A *ᵥ d) ≠ 0) :
    qpCost A b x - qpCost A b (x - ((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) =
      (1 / 2 : ℝ) * (g ⬝ᵥ d) ^ 2 / (d ⬝ᵥ (A *ᵥ d)) := by
  rw [qpCost_sub_smul hA b x d, ← hg]; field_simp [hq]; ring

private lemma expHalfStep_spec {A : Matrix ι ι ℝ} (hA : A.PosDef) {b l : ι → ℝ}
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s)
    (hexp : ¬ (cgStepLen A s.g s.p : WithTop ℝ) ≤ lowerMaxFeasibleStep l s.x s.p) :
    let αf := (lowerMaxFeasibleStep l s.x s.p).untopD 0
    (αf : WithTop ℝ) = lowerMaxFeasibleStep l s.x s.p ∧ 0 ≤ αf ∧ αf < cgStepLen A s.g s.p ∧
      s.x - αf • s.p ∈ lowerBoxSet l ∧
      s.g - αf • (A *ᵥ s.p) = qpGrad A b (s.x - αf • s.p) ∧
      qpCost A b (s.x - αf • s.p) ≤ qpCost A b s.x := by
  dsimp only
  obtain ⟨hg, hx, _, _, _⟩ := hs
  have hlt := lt_of_not_ge hexp
  set αf := (lowerMaxFeasibleStep l s.x s.p).untopD 0
  have hcoe : (αf : WithTop ℝ) = lowerMaxFeasibleStep l s.x s.p := by
    cases h : lowerMaxFeasibleStep l s.x s.p with
    | top => exact (ne_top_of_lt hlt h).elim
    | coe r => simp [αf, h]
  have hαf_nn : 0 ≤ αf := WithTop.coe_le_coe.mp (hcoe ▸ lowerMaxFeasibleStep_nonneg (p := s.p) hx)
  have hαf_lt : αf < cgStepLen A s.g s.p := WithTop.coe_lt_coe.mp (hcoe ▸ hlt)
  refine ⟨hcoe, hαf_nn, hαf_lt, (sub_smul_mem_lowerBoxSet_iff hx hαf_nn).mpr hcoe.le,
    grad_sub_smul_eq hg αf, ?_⟩
  rw [qpCost_sub_smul hA.isHermitian.isSymm b s.x s.p αf, ← hg]
  have hq_nn : 0 ≤ s.p ⬝ᵥ (A *ᵥ s.p) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg s.p
  by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
  · simp only [cgStepLen_def, hp, ↓reduceIte] at hαf_lt; linarith
  · have hq_pos : 0 < s.p ⬝ᵥ (A *ᵥ s.p) := lt_of_le_of_ne hq_nn (Ne.symm hp)
    rw [cgStepLen_of_ne_zero hp, lt_div_iff₀ hq_pos] at hαf_lt
    nlinarith [hαf_nn, hq_pos]

variable [DecidableEq ι] [Nonempty ι]

theorem lowerMprgpRunHalf_dir_energy_le_norm {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l) (Γ αbar : ℝ) (k : ℕ) :
    let s := lowerMprgpRunHalf A b l x₀ Γ αbar k
    s.p ⬝ᵥ (A *ᵥ s.p) ≤ ‖A‖ * (s.z ⬝ᵥ s.z) :=
  (lowerMprgpRunHalf_invariant hA.posSemidef b hx₀ Γ αbar k).2.2.2.2.trans
    (eigen_quadratic_bounds hA _).2.1

private lemma lowerProjStep_descent {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l y : ι → ℝ)
    (hy : y ∈ lowerBoxSet l) {αbar : ℝ} (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖) :
    let z := lowerBoxProj l (y - αbar • lowerFreeGrad l y (qpGrad A b y))
    let gfz := lowerFreeGrad l z (qpGrad A b z)
    qpCost A b z ≤ qpCost A b y ∧
      (1 / 2 : ℝ) * αbar * (2 - αbar * ‖A‖) * (gfz ⬝ᵥ gfz) ≤ qpCost A b y - qpCost A b z := by
  dsimp only
  set g := qpGrad A b y; set gf := lowerFreeGrad l y g
  set z := lowerBoxProj l (y - αbar • gf); set w := y - z
  set gfz := lowerFreeGrad l z (qpGrad A b z)
  have hnorm := opNorm_pos_of_posDef hA
  have hw_dot : w ⬝ᵥ w ≤ αbar * (g ⬝ᵥ w) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : w i = y i - max (l i) (y i - αbar * gf i) := rfl
    by_cases hl : l i < y i
    · have hgi : gf i = g i := by simp [gf, lowerFreeGrad, hl]
      rcases le_total (g i) 0 with hle | hge
      · rw [hwi, hgi, max_eq_right (by nlinarith [hy i, hα0, hle])]; nlinarith
      · have hle1 : y i - αbar * g i ≤ max (l i) (y i - αbar * g i) := le_max_right _ _
        have hle2 : max (l i) (y i - αbar * g i) ≤ y i := max_le (hy i) (by nlinarith [hα0, hge])
        rw [hwi, hgi]; nlinarith
    · have hgf0 : gf i = 0 := by simp [gf, lowerFreeGrad, hl]
      rw [hwi, hgf0, mul_zero, sub_zero, max_eq_right (hy i), sub_self, mul_zero, mul_zero]
      exact mul_nonneg hα0.le le_rfl
  have hquad := (eigen_quadratic_bounds hA w).2.1
  have hexp : qpCost A b y - qpCost A b z = g ⬝ᵥ w - (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) := by
    have hsub := qpCost_sub_eq hA.isHermitian.isSymm b y z
    rw [show z - y = -w by ext i; simp [w], dotProduct_neg, mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg] at hsub; linarith
  have hdec_w : (1 / αbar - ‖A‖ / 2) * (w ⬝ᵥ w) ≤ qpCost A b y - qpCost A b z := by
    have hdiv : (1 / αbar) * (w ⬝ᵥ w) ≤ g ⬝ᵥ w := by rw [one_div, inv_mul_le_iff₀ hα0]; exact hw_dot
    linarith
  have hcoef_nn : 0 ≤ 1 / αbar - ‖A‖ / 2 := by
    have := (le_div_iff₀ hnorm).mp hαu
    have : ‖A‖ / 2 ≤ 1 / αbar := by rw [div_le_div_iff₀ two_pos hα0]; linarith
    linarith
  refine ⟨by nlinarith [mul_nonneg hcoef_nn (dotProduct_self_nonneg_local w)], ?_⟩
  set v : ι → ℝ := (1 / αbar) • w - A *ᵥ w
  have hgfz_le : gfz ⬝ᵥ gfz ≤ v ⬝ᵥ v := Finset.sum_le_sum fun i _ ↦ by
    simp only [gfz, lowerFreeGrad]; split_ifs with hz
    · have hzi : z i = y i - αbar * gf i := max_eq_right (by
        by_contra hle; push Not at hle
        have hz' : l i < max (l i) ((y - αbar • gf) i) := hz
        rw [max_eq_left hle.le] at hz'; exact lt_irrefl _ hz')
      have hyi : l i < y i := by
        by_contra hle; have hyeq : y i = l i := le_antisymm (not_lt.mp hle) (hy i)
        have hgf0 : gf i = 0 := by simp [gf, lowerFreeGrad, hyeq]
        rw [hgf0, mul_zero, sub_zero, hyeq] at hzi; linarith
      have hwi : w i = αbar * g i := by
        change y i - z i =
          αbar * g i; rw [hzi]; simp only [gf, lowerFreeGrad, hyi, ↓reduceIte]; ring
      have hgz_eq : qpGrad A b z i = v i := by
        have hgrad : qpGrad A b z i = g i - (A *ᵥ w) i := by
          simp only [g, show z = y - w by ext j; simp [w], qpGrad_apply, mulVec_sub, Pi.sub_apply]
          ring
        rw [hgrad]; simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwi]
        field_simp [hα0.ne']
      rw [hgz_eq]
    · simpa only [zero_mul] using mul_self_nonneg (v i)
  have hv_le : v ⬝ᵥ v ≤ (1 / αbar ^ 2) * (w ⬝ᵥ w) := by
    have hexpand : v ⬝ᵥ v = (1 / αbar ^ 2) * (w ⬝ᵥ w) - (2 / αbar) * (w ⬝ᵥ (A *ᵥ w)) +
        (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
      simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (A *ᵥ w) w]; ring
    have hAw := (eigen_quadratic_bounds hA w).2.2
    have h2 : ‖A‖ ≤ 2 / αbar := by rw [le_div_iff₀ hα0]; linarith [(le_div_iff₀ hnorm).mp hαu]
    have hq_nn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
    nlinarith [mul_le_mul_of_nonneg_right h2 hq_nn]
  have hw_ge : αbar ^ 2 * (gfz ⬝ᵥ gfz) ≤ w ⬝ᵥ w := by
    have h2 := mul_le_mul_of_nonneg_left (hgfz_le.trans hv_le) (sq_nonneg αbar)
    rwa [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hα0.ne'), one_mul] at h2
  have hid : (1 / αbar - ‖A‖ / 2) * αbar ^ 2 = (1 / 2 : ℝ) * αbar * (2 - αbar * ‖A‖) := by
    field_simp [hα0.ne']
  calc (1 / 2 : ℝ) * αbar * (2 - αbar * ‖A‖) * (gfz ⬝ᵥ gfz)
      = (1 / αbar - ‖A‖ / 2) * (αbar ^ 2 * (gfz ⬝ᵥ gfz)) := by rw [← hid]; ring
    _ ≤ (1 / αbar - ‖A‖ / 2) * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hw_ge hcoef_nn
    _ ≤ qpCost A b y - qpCost A b z := hdec_w

private lemma alphaHat_div_theta_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef) {αbar : ℝ}
    (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖) :
    let c := min αbar (2 / ‖A‖ - αbar) / (2 * max (αbar * ‖A‖) 1)
    0 ≤ c ∧ c ≤ 1 / (2 * ‖A‖) ∧ c ≤ (1 / 2 : ℝ) * αbar * (2 - αbar * ‖A‖) := by
  dsimp only
  have hnorm := opNorm_pos_of_posDef hA; set t := αbar * ‖A‖
  have ht2 : t ≤ 2 := (le_div_iff₀ hnorm).mp hαu
  have hαHat_nn : 0 ≤ min αbar (2 / ‖A‖ - αbar) := le_min hα0.le (sub_nonneg.mpr hαu)
  have hαHat_le : min αbar (2 / ‖A‖ - αbar) ≤ 1 / ‖A‖ := by
    have : 2 / ‖A‖ = 2 * (1 / ‖A‖) := by ring
    linarith [min_le_left αbar (2 / ‖A‖ - αbar), min_le_right αbar (2 / ‖A‖ - αbar)]
  have hϑ : (2 : ℝ) ≤ 2 * max t 1 := by linarith [le_max_right t 1]
  refine ⟨div_nonneg hαHat_nn (by linarith), ?_, ?_⟩
  · calc min αbar (2 / ‖A‖ - αbar) / (2 * max t 1)
        ≤ min αbar (2 / ‖A‖ - αbar) / 2 := div_le_div_of_nonneg_left hαHat_nn two_pos hϑ
      _ ≤ (1 / ‖A‖) / 2 := div_le_div_of_nonneg_right hαHat_le two_pos.le
      _ = 1 / (2 * ‖A‖) := by ring
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_left (by rw [le_sub_iff_add_le, ← two_mul, le_div_iff₀ hnorm]; linarith),
        max_eq_right ht1]; nlinarith [hα0, ht1]
    · rw [min_eq_right (by rw [sub_le_iff_le_add, ← two_mul, div_le_iff₀ hnorm]; linarith),
        max_eq_left ht1, show 2 / ‖A‖ - αbar =
          (2 - t) / ‖A‖ by simp only [t]; field_simp [hnorm.ne'],
        div_div, div_le_iff₀ (by positivity)]
      have hmul : (1 / 2 : ℝ) * αbar * (2 - t) * (‖A‖ * (2 * t)) = (2 - t) * t ^ 2 := by
        simp only [t]; ring
      have ht_sq : 1 ≤ t ^ 2 := by nlinarith [ht1]
      rw [hmul]; nlinarith [ht2, ht_sq]

/-- Cost monotonicity of every lower-bounded textbook MPRGP step for `0 < αbar ≤ 2 / ‖A‖`. -/
theorem lowerMprgpStepHalf_qpCost_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l : ι → ℝ)
    (Γ : ℝ) {αbar : ℝ} (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s) :
    qpCost A b (lowerMprgpStepHalf A b l Γ αbar s).x ≤ qpCost A b s.x := by
  have hg := hs.1; rw [lowerMprgpStepHalf]; split_ifs with hprop hcg
  · dsimp only [lowerMprgpCgStep]
    by_cases hp : s.p ⬝ᵥ (A *ᵥ s.p) = 0
    · simp [cgStepLen_def, hp]
    · have hq_pos : 0 < s.p ⬝ᵥ (A *ᵥ s.p) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos (by intro h0; simp [h0] at hp)
      rw [cgStepLen_of_ne_zero hp]
      linarith [qpCost_lineSearch_sub hA.isHermitian.isSymm hg hp,
        show (0 : ℝ) ≤ (1 / 2 : ℝ) * (s.g ⬝ᵥ s.p) ^ 2 / (s.p ⬝ᵥ (A *ᵥ s.p)) by positivity]
  · obtain ⟨_, _, _, hxHalf, hgHalf, h1⟩ := expHalfStep_spec hA hs hcg
    dsimp only [lowerMprgpExpStepHalf]; rw [hgHalf]
    exact (lowerProjStep_descent hA b l _ hxHalf hα0 hαu).1.trans h1
  · dsimp only [lowerMprgpPropStep]; set gc := lowerChoppedGrad l s.x s.g
    by_cases hq : gc ⬝ᵥ (A *ᵥ gc) = 0
    · simp [lowerSdStepLen, gc, hq]
    · have hq_pos : 0 < gc ⬝ᵥ (A *ᵥ gc) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos (by intro h0; simp [h0] at hq)
      rw [show lowerSdStepLen A l s.x s.g = (s.g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc)) by
        simp [lowerSdStepLen, gc, hq]]
      linarith [qpCost_lineSearch_sub hA.isHermitian.isSymm hg hq,
        show (0 : ℝ) ≤ (1 / 2 : ℝ) * (s.g ⬝ᵥ gc) ^ 2 / (gc ⬝ᵥ (A *ᵥ gc)) by positivity]

theorem lowerMprgpRunHalf_qpCost_antitone {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l) (Γ : ℝ) {αbar : ℝ}
    (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖) :
    Antitone fun k ↦ qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar k).x :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [lowerMprgpRunHalf_succ]
    exact lowerMprgpStepHalf_qpCost_le hA b l Γ hα0 hαu
      (lowerMprgpRunHalf_invariant hA.posSemidef b hx₀ Γ αbar k)

private lemma mprgpEta_eq_one_sub_c (A : Matrix ι ι ℝ) (Γ αbar : ℝ) :
    mprgpEta A Γ αbar = 1 - (min αbar (2 / ‖A‖ - αbar) / (2 * max (αbar * ‖A‖) 1)) *
      minEig A / (1 + (max Γ Γ⁻¹) ^ 2) := by
  dsimp only [mprgpEta]
  have hϑ : 2 * max (αbar * ‖A‖) 1 ≠ 0 := by linarith [le_max_right (αbar * ‖A‖) 1]
  have hden : 1 + (max Γ Γ⁻¹) ^ 2 ≠ 0 := by positivity
  congr 1; field_simp [hϑ, hden]

private lemma grad_sq_ge_of_projGrad {A : Matrix ι ι ℝ} (hA : A.PosDef) {b l xHat x : ι → ℝ}
    {Γ vsq : ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l) (hx : x ∈ lowerBoxSet l)
    (hgp_le : lowerProjGrad l x (qpGrad A b x) ⬝ᵥ lowerProjGrad l x (qpGrad A b x) ≤
      (1 + (max Γ Γ⁻¹) ^ 2) * vsq) :
    2 * minEig A / (1 + (max Γ Γ⁻¹) ^ 2) * (qpCost A b x - qpCost A b xHat) ≤ vsq := by
  have herr := qpCost_sub_le_projGrad_sq hA b hxHat_mem hx
  have hlmin := minEig_pos hA; have hden_pos : 0 < 1 + (max Γ Γ⁻¹) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have h2 := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * minEig A)
  have hc : (2 * minEig A) * ((1 / (2 * minEig A)) *
      (lowerProjGrad l x (qpGrad A b x) ⬝ᵥ lowerProjGrad l x (qpGrad A b x))) =
      lowerProjGrad l x (qpGrad A b x) ⬝ᵥ lowerProjGrad l x (qpGrad A b x) := by
    field_simp [hlmin.ne']
  linarith

private lemma qlinear_of_grad_sq_descent {A : Matrix ι ι ℝ} (hA : A.PosDef) {b l xHat x y : ι → ℝ}
    {Γ αbar vsq : ℝ} (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    (hxHat_mem : xHat ∈ lowerBoxSet l) (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    (hx : x ∈ lowerBoxSet l) (hv_nn : 0 ≤ vsq)
    (hgp_le : lowerProjGrad l x (qpGrad A b x) ⬝ᵥ lowerProjGrad l x (qpGrad A b x) ≤
      (1 + (max Γ Γ⁻¹) ^ 2) * vsq)
    (hdec : (1 / (2 * ‖A‖)) * vsq ≤ qpCost A b x - qpCost A b y) :
    qpCost A b y - qpCost A b xHat ≤ mprgpEta A Γ αbar * (qpCost A b x - qpCost A b xHat) := by
  have hv_ge := grad_sq_ge_of_projGrad hA hxHat_mem hx hgp_le
  obtain ⟨hc_nn, hc_le, _⟩ := alphaHat_div_theta_bounds hA hα0 hαu
  set c := min αbar (2 / ‖A‖ - αbar) / (2 * max (αbar * ‖A‖) 1)
  have hE_nn : 0 ≤ qpCost A b x - qpCost A b xHat := sub_nonneg.mpr (hxHat hx)
  have hlmin := (minEig_pos hA).le
  have h1 := mul_le_mul_of_nonneg_right hc_le hv_nn
  have h2 := mul_le_mul_of_nonneg_left hv_ge hc_nn
  have h3 : 0 ≤ c * minEig A / (1 + (max Γ Γ⁻¹) ^ 2) * (qpCost A b x - qpCost A b xHat) := by
    positivity
  have h4 : c * (2 * minEig A / (1 + (max Γ Γ⁻¹) ^ 2) * (qpCost A b x - qpCost A b xHat)) =
      2 * (c * minEig A / (1 + (max Γ Γ⁻¹) ^ 2) * (qpCost A b x - qpCost A b xHat)) := by ring
  rw [mprgpEta_eq_one_sub_c]; linarith

/-- Single-step `η`-decrease for a proportioning step on `lowerBoxSet l`. -/
theorem lowerMprgpPropStep_qpCost_sub_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l : ι → ℝ)
    {Γ αbar : ℝ} (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s)
    (hnotprop : ¬ lowerChoppedGrad l s.x s.g ⬝ᵥ lowerChoppedGrad l s.x s.g ≤
      Γ ^ 2 * (lowerFreeGrad l s.x s.g ⬝ᵥ lowerFreeGrad l s.x s.g)) :
    qpCost A b (lowerMprgpPropStep A l s).x - qpCost A b xHat ≤
      mprgpEta A Γ αbar * (qpCost A b s.x - qpCost A b xHat) := by
  obtain ⟨hg, hx, _, _, _⟩ := hs
  set gc := lowerChoppedGrad l s.x s.g; set gf := lowerFreeGrad l s.x s.g
  have hgt := lt_of_not_ge hnotprop
  have hgc_pos : 0 < gc ⬝ᵥ gc :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg Γ) (dotProduct_self_nonneg_local gf)) hgt
  have hq_pos : 0 < gc ⬝ᵥ (A *ᵥ gc) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (by intro h0; simp [h0] at hgc_pos)
  have hq_le := (eigen_quadratic_bounds hA gc).2.1; have hnorm := opNorm_pos_of_posDef hA
  have hdec : (1 / (2 * ‖A‖)) * (gc ⬝ᵥ gc) ≤
      qpCost A b s.x - qpCost A b (lowerMprgpPropStep A l s).x := by
    dsimp only [lowerMprgpPropStep]
    have hα : lowerSdStepLen A l s.x s.g = (s.g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc)) := by
      simp [lowerSdStepLen, gc, hq_pos.ne']
    rw [hα, qpCost_lineSearch_sub hA.isHermitian.isSymm hg hq_pos.ne',
      dotProduct_lowerChoppedGrad_self, one_div_mul_eq_div,
      div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith [hgc_pos, hq_le]
  have hgf_le : gf ⬝ᵥ gf ≤ (Γ⁻¹) ^ 2 * (gc ⬝ᵥ gc) := by
    have h1 := mul_le_mul_of_nonneg_left hgt.le (sq_nonneg Γ⁻¹)
    have h2 : (Γ⁻¹) ^ 2 * (Γ ^ 2 * (gf ⬝ᵥ gf)) = gf ⬝ᵥ gf := by field_simp [hΓ.ne']
    linarith
  have hgp_le : lowerProjGrad l s.x (qpGrad A b s.x) ⬝ᵥ lowerProjGrad l s.x (qpGrad A b s.x) ≤
      (1 + (max Γ Γ⁻¹) ^ 2) * (gc ⬝ᵥ gc) := by
    rw [← hg, norm_sq_lowerProjGrad]
    have hsq : (Γ⁻¹) ^ 2 ≤ (max Γ Γ⁻¹) ^ 2 := by nlinarith [inv_pos.mpr hΓ, le_max_right Γ Γ⁻¹]
    nlinarith [hgc_pos, hgf_le, hsq]
  exact qlinear_of_grad_sq_descent hA hα0 hαu hxHat_mem hxHat hx hgc_pos.le hgp_le hdec

/-- Single-step `η`-decrease for a CG step on `lowerBoxSet l`. -/
theorem lowerMprgpCgStep_qpCost_sub_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l : ι → ℝ)
    {Γ αbar : ℝ} (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s)
    (hprop : lowerChoppedGrad l s.x s.g ⬝ᵥ lowerChoppedGrad l s.x s.g ≤
      Γ ^ 2 * (lowerFreeGrad l s.x s.g ⬝ᵥ lowerFreeGrad l s.x s.g)) :
    qpCost A b (lowerMprgpCgStep A l s).x - qpCost A b xHat ≤
      mprgpEta A Γ αbar * (qpCost A b s.x - qpCost A b xHat) := by
  obtain ⟨hg, hx, hz, hgp, hpA⟩ := hs; set gf := lowerFreeGrad l s.x s.g
  have hgp_le : lowerProjGrad l s.x (qpGrad A b s.x) ⬝ᵥ lowerProjGrad l s.x (qpGrad A b s.x) ≤
      (1 + (max Γ Γ⁻¹) ^ 2) * (gf ⬝ᵥ gf) := by
    rw [← hg, norm_sq_lowerProjGrad]
    have hsq : Γ ^ 2 ≤ (max Γ Γ⁻¹) ^ 2 := by nlinarith [hΓ, le_max_left Γ Γ⁻¹]
    nlinarith [dotProduct_self_nonneg_local gf, hprop, hsq]
  by_cases hgf0 : gf ⬝ᵥ gf = 0
  · have hgp0 : s.g ⬝ᵥ s.p = 0 := by rw [hgp, hz, hgf0]
    have hα0' : cgStepLen A s.g s.p = 0 := by rw [cgStepLen_def]; split_ifs <;> simp [hgp0]
    exact qlinear_of_grad_sq_descent hA hα0 hαu hxHat_mem hxHat hx (by linarith) hgp_le
      (by simp [lowerMprgpCgStep, hα0', hgf0])
  · have hgf_pos : 0 < gf ⬝ᵥ gf := lt_of_le_of_ne (dotProduct_self_nonneg_local gf) (Ne.symm hgf0)
    have hq_pos : 0 < s.p ⬝ᵥ (A *ᵥ s.p) := by
      have hp_ne : s.p ≠ 0 := by
        intro h0; have : s.g ⬝ᵥ s.p = 0 := by simp [h0]
        rw [hgp, hz] at this; linarith
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp_ne
    have hq_le : s.p ⬝ᵥ (A *ᵥ s.p) ≤ ‖A‖ * (gf ⬝ᵥ gf) :=
      (hz ▸ hpA).trans (eigen_quadratic_bounds hA gf).2.1
    have hnorm := opNorm_pos_of_posDef hA
    have hdec : (1 / (2 * ‖A‖)) * (gf ⬝ᵥ gf) ≤
        qpCost A b s.x - qpCost A b (lowerMprgpCgStep A l s).x := by
      dsimp only [lowerMprgpCgStep]
      rw [cgStepLen_of_ne_zero hq_pos.ne', qpCost_lineSearch_sub hA.isHermitian.isSymm hg
        hq_pos.ne', hgp, hz, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith [hgf_pos, hq_le]
    exact qlinear_of_grad_sq_descent hA hα0 hαu hxHat_mem hxHat hx hgf_pos.le hgp_le hdec

/-- Single-step `η`-decrease for an expansion step whose successor `s₁` is proportional. -/
theorem lowerMprgpExpStepHalf_qpCost_sub_le_of_proportional {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b l : ι → ℝ) {Γ αbar : ℝ} (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s)
    (hexp : ¬ (cgStepLen A s.g s.p : WithTop ℝ) ≤ lowerMaxFeasibleStep l s.x s.p)
    (hprop1 : let s₁ := lowerMprgpExpStepHalf A b l αbar s
      lowerChoppedGrad l s₁.x s₁.g ⬝ᵥ lowerChoppedGrad l s₁.x s₁.g ≤
        Γ ^ 2 * (lowerFreeGrad l s₁.x s₁.g ⬝ᵥ lowerFreeGrad l s₁.x s₁.g)) :
    qpCost A b (lowerMprgpExpStepHalf A b l αbar s).x - qpCost A b xHat ≤
      mprgpEta A Γ αbar * (qpCost A b s.x - qpCost A b xHat) := by
  set s₁ := lowerMprgpExpStepHalf A b l αbar s
  obtain ⟨_, _, _, hxHalf, hgHalf, hhalf_le⟩ := expHalfStep_spec hA hs hexp
  have hproj := (lowerProjStep_descent hA b l _ hxHalf hα0 hαu).2
  have hs1_x : s₁.x = lowerBoxProj l ((s.x - (lowerMaxFeasibleStep l s.x s.p).untopD 0 • s.p) -
      αbar • lowerFreeGrad l (s.x - (lowerMaxFeasibleStep l s.x s.p).untopD 0 • s.p)
        (qpGrad A b (s.x - (lowerMaxFeasibleStep l s.x s.p).untopD 0 • s.p))) := by
    simp only [s₁, lowerMprgpExpStepHalf, hgHalf]
  have hs1_g : s₁.g = qpGrad A b s₁.x := rfl
  have hs1_mem : s₁.x ∈ lowerBoxSet l := by rw [hs1_x]; exact lowerBoxProj_mem l _
  rw [← hs1_x] at hproj
  set gf₁ := lowerFreeGrad l s₁.x s₁.g
  obtain ⟨hc_nn, hc_le, hc_proj⟩ := alphaHat_div_theta_bounds hA hα0 hαu
  set c := min αbar (2 / ‖A‖ - αbar) / (2 * max (αbar * ‖A‖) 1)
  have hdec1 : c * (gf₁ ⬝ᵥ gf₁) ≤ qpCost A b s.x - qpCost A b s₁.x := by
    have h1 := mul_le_mul_of_nonneg_right hc_proj (dotProduct_self_nonneg_local gf₁)
    have hproj' := hproj; rw [← hs1_g] at hproj'; linarith
  have hgp_le : lowerProjGrad l s₁.x (qpGrad A b s₁.x) ⬝ᵥ lowerProjGrad l s₁.x (qpGrad A b s₁.x) ≤
      (1 + (max Γ Γ⁻¹) ^ 2) * (gf₁ ⬝ᵥ gf₁) := by
    rw [← hs1_g, norm_sq_lowerProjGrad]
    have hsq : Γ ^ 2 ≤ (max Γ Γ⁻¹) ^ 2 := by nlinarith [hΓ, le_max_left Γ Γ⁻¹]
    nlinarith [dotProduct_self_nonneg_local gf₁, hprop1, hsq]
  have hgf1_ge := grad_sq_ge_of_projGrad hA hxHat_mem hs1_mem hgp_le
  have hlmin := minEig_pos hA
  set r := c * minEig A / (1 + (max Γ Γ⁻¹) ^ 2)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    have hnorm := opNorm_pos_of_posDef hA
    have hden2 : (2 : ℝ) ≤ 1 + (max Γ Γ⁻¹) ^ 2 := by nlinarith [one_le_max_inv hΓ]
    have hnum : c * minEig A ≤ 1 / 2 := by
      calc c * minEig A ≤ (1 / (2 * ‖A‖)) * ‖A‖ :=
            mul_le_mul hc_le (minEig_le_opNorm hA.posSemidef) hlmin.le (by positivity)
        _ = 1 / 2 := by field_simp [hnorm.ne']
    exact (div_le_div₀ (by positivity) hnum two_pos hden2).trans (by norm_num)
  have h2r : 2 * r * (qpCost A b s₁.x - qpCost A b xHat) ≤ qpCost A b s.x - qpCost A b s₁.x := by
    have h1 := mul_le_mul_of_nonneg_left hgf1_ge hc_nn
    have hid : c * (2 * minEig A / (1 + (max Γ Γ⁻¹) ^ 2) * (qpCost A b s₁.x - qpCost A b xHat)) =
        2 * r * (qpCost A b s₁.x - qpCost A b xHat) := by simp only [r]; ring
    linarith
  have hE1_nn : 0 ≤ qpCost A b s₁.x - qpCost A b xHat := sub_nonneg.mpr (hxHat hs1_mem)
  rw [mprgpEta_eq_one_sub_c]
  change qpCost A b s₁.x - qpCost A b xHat ≤ (1 - r) * (qpCost A b s.x - qpCost A b xHat)
  nlinarith [show (1 : ℝ) ≤ (1 - r) * (1 + 2 * r) by nlinarith [hr_nn, hr_le], hE1_nn]

/-- Unconditional 2-step Q-linear decrease of lower-bounded textbook MPRGP
(`arXiv:2507.00617`, sharp repaired Theorem 2.1). -/
theorem lowerMprgpStepHalf_two_step_qlinear {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l : ι → ℝ)
    {Γ αbar : ℝ} (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s) :
    let s₁ := lowerMprgpStepHalf A b l Γ αbar s
    let s₂ := lowerMprgpStepHalf A b l Γ αbar s₁
    qpCost A b s₂.x - qpCost A b xHat ≤
      mprgpEta A Γ αbar * (qpCost A b s.x - qpCost A b xHat) := by
  dsimp only
  set s₁ := lowerMprgpStepHalf A b l Γ αbar s; set s₂ := lowerMprgpStepHalf A b l Γ αbar s₁
  have hs₁ := lowerMprgpStepHalf_invariant hA.posSemidef b l Γ αbar hs
  have hmono₁ := lowerMprgpStepHalf_qpCost_le hA b l Γ hα0 hαu hs
  have hmono₂ := lowerMprgpStepHalf_qpCost_le hA b l Γ hα0 hαu hs₁
  have hη_nn := (mprgpEta_bounds_le hA hΓ hα0 hαu).1
  by_cases hprop : lowerChoppedGrad l s.x s.g ⬝ᵥ lowerChoppedGrad l s.x s.g ≤
      Γ ^ 2 * (lowerFreeGrad l s.x s.g ⬝ᵥ lowerFreeGrad l s.x s.g)
  · by_cases hcg : (cgStepLen A s.g s.p : WithTop ℝ) ≤ lowerMaxFeasibleStep l s.x s.p
    · have hs1_eq : s₁ = lowerMprgpCgStep A l s := by simp [s₁, lowerMprgpStepHalf, hprop, hcg]
      have h1 := lowerMprgpCgStep_qpCost_sub_le hA b l hΓ hα0 hαu hxHat_mem hxHat hs hprop
      rw [← hs1_eq] at h1; linarith
    · have hs1_eq : s₁ = lowerMprgpExpStepHalf A b l αbar s := by
        simp [s₁, lowerMprgpStepHalf, hprop, hcg]
      by_cases hprop1 : lowerChoppedGrad l s₁.x s₁.g ⬝ᵥ lowerChoppedGrad l s₁.x s₁.g ≤
          Γ ^ 2 * (lowerFreeGrad l s₁.x s₁.g ⬝ᵥ lowerFreeGrad l s₁.x s₁.g)
      · have h1 := lowerMprgpExpStepHalf_qpCost_sub_le_of_proportional hA b l hΓ hα0 hαu
          hxHat_mem hxHat hs hcg (by rwa [← hs1_eq])
        rw [← hs1_eq] at h1; linarith
      · have hs2_eq : s₂ = lowerMprgpPropStep A l s₁ := by simp [s₂, lowerMprgpStepHalf, hprop1]
        have h2 := lowerMprgpPropStep_qpCost_sub_le hA b l hΓ hα0 hαu hxHat_mem hxHat hs₁ hprop1
        rw [← hs2_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hη_nn)
  · have hs1_eq : s₁ = lowerMprgpPropStep A l s := by simp [s₁, lowerMprgpStepHalf, hprop]
    have h1 := lowerMprgpPropStep_qpCost_sub_le hA b l hΓ hα0 hαu hxHat_mem hxHat hs hprop
    rw [← hs1_eq] at h1; linarith

/-- Unconditional Q-linear convergence of lower-bounded textbook MPRGP
(`arXiv:2507.00617`, sharp repaired Theorem 2.1). -/
theorem lowerMprgpRunHalf_qlinear {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l) {Γ αbar : ℝ}
    (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat) (k : ℕ) :
    qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar k).x - qpCost A b xHat ≤
      mprgpEta A Γ αbar ^ (k / 2) * (qpCost A b x₀ - qpCost A b xHat) := by
  have hη_nn := (mprgpEta_bounds_le hA hΓ hα0 hαu).1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [lowerMprgpInit]
    | 1 =>
      have hmono := lowerMprgpRunHalf_qpCost_antitone hA b hx₀ Γ hα0 hαu (Nat.zero_le 1)
      rw [show (1 : ℕ) / 2 = 0 from rfl, pow_zero, one_mul]
      simp only [lowerMprgpRunHalf_zero, lowerMprgpInit] at hmono; linarith
    | m + 2 =>
      have h2 := lowerMprgpStepHalf_two_step_qlinear hA b l hΓ hα0 hαu hxHat_mem hxHat
        (lowerMprgpRunHalf_invariant hA.posSemidef b hx₀ Γ αbar m)
      dsimp only at h2; rw [← lowerMprgpRunHalf_succ, ← lowerMprgpRunHalf_succ] at h2
      have hpow : mprgpEta A Γ αbar * mprgpEta A Γ αbar ^ (m / 2) =
          mprgpEta A Γ αbar ^ ((m + 2) / 2) := by
        rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ']
      calc qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar (m + 2)).x - qpCost A b xHat
          ≤ mprgpEta A Γ αbar *
              (qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar m).x - qpCost A b xHat) := h2
        _ ≤ mprgpEta A Γ αbar *
              (mprgpEta A Γ αbar ^ (m / 2) * (qpCost A b x₀ - qpCost A b xHat)) :=
            mul_le_mul_of_nonneg_left (ih m (by omega)) hη_nn
        _ = mprgpEta A Γ αbar ^ ((m + 2) / 2) * (qpCost A b x₀ - qpCost A b xHat) := by
            rw [← mul_assoc, hpow]

/-- Unconditional squared R-linear convergence of lower-bounded textbook MPRGP
(`arXiv:2507.00617`, sharp repaired Theorem 2.1). -/
theorem lowerMprgpRunHalf_rlinear_sq {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l) {Γ αbar : ℝ}
    (hΓ : 0 < Γ) (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat) (k : ℕ) :
    let xk := (lowerMprgpRunHalf A b l x₀ Γ αbar k).x
    (xk - xHat) ⬝ᵥ (A *ᵥ (xk - xHat)) ≤
      2 * mprgpEta A Γ αbar ^ (k / 2) * (qpCost A b x₀ - qpCost A b xHat) := by
  dsimp only
  have h1 := energy_sq_le_two_mul_qpCost_sub hA.posSemidef b hxHat_mem hxHat
    (lowerMprgpRunHalf_invariant hA.posSemidef b hx₀ Γ αbar k).2.1
  linarith [lowerMprgpRunHalf_qlinear hA b hx₀ hΓ hα0 hαu hxHat_mem hxHat k]

private lemma mprgpStepHalf_eq_lowerMprgpStepHalf {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l u : ι → ℝ} {Γ αbar : ℝ} (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖)
    {s : MprgpIterate ι} (hs : LowerMprgpInvariant A b l s)
    (hsub : ∀ x ∈ lowerBoxSet l, qpCost A b x ≤ qpCost A b s.x → ∀ i, x i < u i) :
    mprgpStepHalf A b l u Γ αbar s = lowerMprgpStepHalf A b l Γ αbar s := by
  have hx := hs.2.1; have hgp := hs.2.2.2.1; have hsu : ∀ i, s.x i < u i := hsub s.x hx le_rfl
  have hfg : ∀ {x g : ι → ℝ}, (∀ i, x i < u i) → freeGrad l u x g = lowerFreeGrad l x g :=
    fun hxu ↦ funext fun i ↦ by simp [freeGrad_apply, lowerFreeGrad, hxu i]
  have hcg : ∀ {x g : ι → ℝ}, (∀ i, x i < u i) → choppedGrad l u x g = lowerChoppedGrad l x g :=
    fun hxu ↦ funext fun i ↦ by simp [choppedGrad_apply, lowerChoppedGrad, hxu i, (hxu i).ne]
  have hbox : ∀ {x : ι → ℝ}, x ∈ lowerBoxSet l → (∀ i, x i < u i) → x ∈ boxSet l u :=
    fun hxm hxu ↦ mem_boxSet_iff.mpr fun i ↦ ⟨hxm i, (hxu i).le⟩
  have hs_box : s.x ∈ boxSet l u := hbox hx hsu
  have hnext_u : ∀ i, (lowerMprgpStepHalf A b l Γ αbar s).x i < u i :=
    hsub _ (lowerMprgpStepHalf_invariant hA.posSemidef b l Γ αbar hs).2.1
      (lowerMprgpStepHalf_qpCost_le hA b l Γ hα0 hαu hs)
  have hα_nn : 0 ≤ cgStepLen A s.g s.p := by
    rw [cgStepLen_def]; split_ifs with hp
    · exact le_rfl
    · exact div_nonneg (hgp ▸ dotProduct_self_nonneg_local s.z)
        (by simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg s.p)
  by_cases hprop : lowerChoppedGrad l s.x s.g ⬝ᵥ lowerChoppedGrad l s.x s.g ≤
      Γ ^ 2 * (lowerFreeGrad l s.x s.g ⬝ᵥ lowerFreeGrad l s.x s.g)
  · by_cases hcg_low : (cgStepLen A s.g s.p : WithTop ℝ) ≤ lowerMaxFeasibleStep l s.x s.p
    · have hlow_eq : lowerMprgpStepHalf A b l Γ αbar s = lowerMprgpCgStep A l s := by
        simp [lowerMprgpStepHalf, hprop, hcg_low]
      have hxN_u : ∀ i, (s.x - cgStepLen A s.g s.p • s.p) i < u i := by
        simpa [hlow_eq, lowerMprgpCgStep] using hnext_u
      have hcg_two : cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p := by
        by_cases hp : s.p = 0
        · rw [hp, cgStepLen_zero_right]; exact maxFeasibleStep_nonneg hs_box
        · exact (sub_smul_mem_boxSet_iff hs_box hp hα_nn).mp
            (hbox ((sub_smul_mem_lowerBoxSet_iff hx hα_nn).mpr hcg_low) hxN_u)
      rw [hlow_eq, mprgpStepHalf, hcg hsu, hfg hsu]
      simp only [hprop, hcg_two, ↓reduceIte, mprgpCgStep_def, lowerMprgpCgStep, hfg hxN_u]
    · have hlow_eq : lowerMprgpStepHalf A b l Γ αbar s = lowerMprgpExpStepHalf A b l αbar s := by
        simp [lowerMprgpStepHalf, hprop, hcg_low]
      have hcg_two : ¬ cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p := fun hle ↦ by
        have hmem_box : s.x - cgStepLen A s.g s.p • s.p ∈ boxSet l u := by
          by_cases hp : s.p = 0
          · simpa [hp] using hs_box
          · exact (sub_smul_mem_boxSet_iff hs_box hp hα_nn).mpr hle
        exact hcg_low ((sub_smul_mem_lowerBoxSet_iff hx hα_nn).mp
          fun i ↦ (mem_boxSet_iff.mp hmem_box i).1)
      obtain ⟨hcoe, hαf_nn, hαf_lt, hxHalf_low, _, hhalf_cost⟩ := expHalfStep_spec hA hs hcg_low
      set αf := (lowerMaxFeasibleStep l s.x s.p).untopD 0
      have hxHalf_u : ∀ i, (s.x - αf • s.p) i < u i := hsub _ hxHalf_low hhalf_cost
      have hp_ne : s.p ≠ 0 := fun h0 ↦ by rw [h0, cgStepLen_zero_right] at hαf_lt; linarith
      have hmax_eq : maxFeasibleStep l u s.x s.p = αf := le_antisymm
        (WithTop.coe_le_coe.mp (hcoe ▸ (sub_smul_mem_lowerBoxSet_iff hx
          (maxFeasibleStep_nonneg hs_box)).mp fun i ↦
          (mem_boxSet_iff.mp (isGreatest_maxFeasibleStep hs_box hp_ne).1 i).1))
        ((sub_smul_mem_boxSet_iff hs_box hp_ne hαf_nn).mp (hbox hxHalf_low hxHalf_u))
      have hxN_u : ∀ i, lowerBoxProj l (s.x - αf • s.p - αbar •
          lowerFreeGrad l (s.x - αf • s.p) (s.g - αf • (A *ᵥ s.p))) i < u i := by
        simpa [hlow_eq, lowerMprgpExpStepHalf, αf] using hnext_u
      have hproj_eq : boxProj l u (s.x - αf • s.p - αbar •
          lowerFreeGrad l (s.x - αf • s.p) (s.g - αf • (A *ᵥ s.p))) =
          lowerBoxProj l (s.x - αf • s.p - αbar •
            lowerFreeGrad l (s.x - αf • s.p) (s.g - αf • (A *ᵥ s.p))) :=
        funext fun i ↦ min_eq_right (hxN_u i).le
      rw [hlow_eq, mprgpStepHalf, hcg hsu, hfg hsu]
      simp only [hprop, hcg_two, ↓reduceIte, mprgpExpStepHalf, lowerMprgpExpStepHalf]
      rw [hmax_eq, hfg hxHalf_u, hproj_eq, hfg hxN_u]
  · have hlow_eq : lowerMprgpStepHalf A b l Γ αbar s = lowerMprgpPropStep A l s := by
      simp [lowerMprgpStepHalf, hprop]
    have hxN_u : ∀ i,
        (s.x - lowerSdStepLen A l s.x s.g • lowerChoppedGrad l s.x s.g) i < u i := by
      simpa [hlow_eq, lowerMprgpPropStep] using hnext_u
    have hsd_nn := lowerSdStepLen_nonneg hA.posSemidef l s.x s.g
    have hxN_low : s.x - lowerSdStepLen A l s.x s.g • lowerChoppedGrad l s.x s.g ∈ lowerBoxSet l :=
      fun i ↦ by
        change l i ≤ s.x i - lowerSdStepLen A l s.x s.g * lowerChoppedGrad l s.x s.g i
        linarith [mul_nonpos_of_nonneg_of_nonpos hsd_nn (lowerChoppedGrad_nonpos l s.x s.g i), hx i]
    have hsd_eq : sdStepLen A l u s.x s.g = lowerSdStepLen A l s.x s.g := by
      rw [sdStepLen_def, lowerSdStepLen]; dsimp only; rw [hcg hsu]
      by_cases hgc0 : lowerChoppedGrad l s.x s.g = 0
      · simp only [hgc0, mulVec_zero, dotProduct_zero, ↓reduceIte]
        exact min_eq_left (maxFeasibleStep_nonneg hs_box)
      · exact min_eq_left ((sub_smul_mem_boxSet_iff hs_box hgc0 hsd_nn).mp (hbox hxN_low hxN_u))
    rw [hlow_eq, mprgpStepHalf, hcg hsu, hfg hsu]
    simp only [hprop, ↓reduceIte, mprgpPropStep_def, lowerMprgpPropStep, hcg hsu, hsd_eq, hfg hxN_u]

/-- Equivalence between two-sided `mprgpRunHalf` and lower-bounded `lowerMprgpRunHalf` when the
upper bound `u` strictly exceeds the sublevel ellipsoid. -/
theorem mprgpRunHalf_eq_lowerMprgpRunHalf {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hx₀ : x₀ ∈ lowerBoxSet l)
    {xHat : ι → ℝ} (hxHat_mem : xHat ∈ lowerBoxSet l)
    (hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat)
    (hu : ∀ i, xHat i +
      Real.sqrt ((2 / minEig A) * (qpCost A b x₀ - qpCost A b xHat)) < u i)
    (Γ : ℝ) {αbar : ℝ} (hα0 : 0 < αbar) (hαu : αbar ≤ 2 / ‖A‖) (k : ℕ) :
    mprgpRunHalf A b l u x₀ Γ αbar k = lowerMprgpRunHalf A b l x₀ Γ αbar k := by
  have hsub : ∀ x ∈ lowerBoxSet l, qpCost A b x ≤ qpCost A b x₀ → ∀ i, x i < u i := by
    intro x hx hcost i
    have h1 := (eigen_quadratic_bounds hA (x - xHat)).1
    have h2 := energy_sq_le_two_mul_qpCost_sub hA.posSemidef b hxHat_mem hxHat hx
    have hdot : (x i - xHat i) ^ 2 ≤ (x - xHat) ⬝ᵥ (x - xHat) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (f := fun j ↦ (x j - xHat j) * (x j - xHat j))
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    have hsq : (x i - xHat i) ^ 2 ≤ (2 / minEig A) * (qpCost A b x₀ - qpCost A b xHat) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (minEig_pos hA)]
      nlinarith [h1, h2, hdot, hcost, minEig_pos hA]
    linarith [hu i, (le_abs_self (x i - xHat i)).trans (Real.abs_le_sqrt hsq)]
  induction k with
  | zero =>
    have hfg0 : freeGrad l u x₀ (qpGrad A b x₀) = lowerFreeGrad l x₀ (qpGrad A b x₀) :=
      funext fun i ↦ by simp [freeGrad_apply, lowerFreeGrad, hsub x₀ hx₀ le_rfl i]
    simp [mprgpRunHalf_zero, lowerMprgpRunHalf_zero, mprgpInit_def, lowerMprgpInit, hfg0]
  | succ k ih =>
    rw [mprgpRunHalf_succ, lowerMprgpRunHalf_succ, ih]
    have hcost_k := lowerMprgpRunHalf_qpCost_antitone hA b hx₀ Γ hα0 hαu (Nat.zero_le k)
    exact mprgpStepHalf_eq_lowerMprgpStepHalf hA b hα0 hαu
      (lowerMprgpRunHalf_invariant hA.posSemidef b hx₀ Γ αbar k)
      fun x hx hle ↦ hsub x hx (hle.trans hcost_k)

end MprgpInvariantsAndConvergence

section LiteralCounterexamplesAndWitness

private lemma posDef_diagonal_fin2 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (Matrix.diagonal ![a, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]; exact Matrix.diagonal_transpose _
  · simp only [mulVec_diagonal, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_nonneg (x 0), mul_self_pos.mpr h1]

private lemma one_eq_diag_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  one_eq_diag_fin2 ▸ posDef_diagonal_fin2 one_pos one_pos

private lemma opNorm_diagonal_fin2 {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    ‖(Matrix.diagonal ![a, c] : Matrix (Fin 2) (Fin 2) ℝ)‖ = c := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (ha.trans hac)).2 fun i ↦ ?_) ?_
  · fin_cases i
    · simpa [abs_of_nonneg ha] using hac
    · simp [abs_of_nonneg (ha.trans hac)]
  · simpa [Real.norm_of_nonneg (ha.trans hac)] using
      norm_le_pi_norm (![a, c] : Fin 2 → ℝ) (1 : Fin 2)

private lemma minEig_diagonal_fin2 {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    minEig (Matrix.diagonal ![a, c] : Matrix (Fin 2) (Fin 2) ℝ) = a := by
  have hA := posDef_diagonal_fin2 ha (ha.trans_le hac)
  have hinv : (Matrix.diagonal ![a, c] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.diagonal ![a⁻¹, c⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ (ha.trans_le hac).ne']
  have hcond := l2CondNumber_eq_opNorm_div_minEig hA
  rw [Matrix.l2CondNumber_def, hinv, opNorm_diagonal_fin2 ha.le hac] at hcond
  have hnormInv : ‖(Matrix.diagonal ![a⁻¹, c⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)‖ = a⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ha.le)).2 fun i ↦ ?_) ?_
    · fin_cases i
      · simp [abs_of_pos ha]
      · simpa [abs_of_pos (ha.trans_le hac)] using inv_anti₀ ha hac
    · simpa [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] using
        norm_le_pi_norm (![a⁻¹, c⁻¹] : Fin 2 → ℝ) (0 : Fin 2)
  rw [hnormInv] at hcond
  have hmp := (minEig_pos hA).ne'; have hc0 : c ≠ 0 := (ha.trans_le hac).ne'
  field_simp [ha.ne', hmp, hc0] at hcond; linarith

private lemma opNorm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
  one_eq_diag_fin2 ▸ opNorm_diagonal_fin2 zero_le_one le_rfl

private lemma minEig_one_fin2 : minEig (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
  one_eq_diag_fin2 ▸ minEig_diagonal_fin2 one_pos le_rfl

/-- Case-1 counterexample to the literal `main.tex:361` expansion step (`mprgpExpStep`):
for `A = 1`, `b = 0`, `l = (1/4, -10)`, `u = (10, 10)`, `x₀ = (1, 4)`, `Γ = 1`, and
`αbar = 3/2 ∈ (0, 2 ‖A‖⁻¹)`, `mprgpRun ... 1` takes `mprgpExpStep` and strictly increases
`qpCost` (`401/32 > 17/2`). -/
theorem exists_mprgpExpStep_energy_increase :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l u x₀ : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ x₀ ∈ boxSet l u ∧ 0 < Γ ∧ 0 < αbar ∧ αbar < 2 * ‖A‖⁻¹ ∧
      let s₀ := mprgpInit A b l u x₀
      let s₁ := mprgpRun A b l u x₀ Γ αbar 1
      s₁ = mprgpExpStep A b l u αbar s₀ ∧ qpCost A b s₀.x < qpCost A b s₁.x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := 0
  let l : Fin 2 → ℝ := ![1 / 4, -10]; let u : Fin 2 → ℝ := ![10, 10]
  let x₀ : Fin 2 → ℝ := ![1, 4]
  have hx₀ : x₀ ∈ boxSet l u := mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x₀]
  refine ⟨A, b, l, u, x₀, 1, 3 / 2, posDef_one_fin2, hx₀, by norm_num, by norm_num,
    by rw [opNorm_one_fin2]; norm_num, ?_⟩
  dsimp only
  have hg₀ : qpGrad A b x₀ = x₀ := by ext i; fin_cases i <;> simp [A, b, x₀, qpGrad_apply]
  have hgf₀ : freeGrad l u x₀ (qpGrad A b x₀) = x₀ := by
    rw [hg₀]; ext i; fin_cases i <;> simp [freeGrad_apply, l, u, x₀] <;> norm_num
  have hgc₀ : choppedGrad l u x₀ (qpGrad A b x₀) = 0 := by
    rw [hg₀]; ext i; fin_cases i <;> simp [choppedGrad_apply, l, u, x₀]
  have hcg : cgStepLen A (qpGrad A b x₀) x₀ = 1 := by
    rw [hg₀, cgStepLen_of_ne_zero] <;>
      (simp only [A, one_mulVec, dotProduct, Fin.sum_univ_two, x₀]; norm_num)
  have hmax : maxFeasibleStep l u x₀ x₀ = 3 / 4 := by
    have hp : x₀ ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num [x₀] at this
    refine le_antisymm ?_ ((sub_smul_mem_boxSet_iff hx₀ hp (by norm_num)).mp
      (mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x₀]))
    have := maxFeasibleStep_le_of_pos (l := l) (u := u) (x := x₀) (p := x₀) (i := 0)
      (by norm_num [x₀])
    norm_num [l, x₀] at this; linarith
  have hs1 : mprgpRun A b l u x₀ 1 (3 / 2) 1 =
      mprgpExpStep A b l u (3 / 2) (mprgpInit A b l u x₀) := by
    rw [mprgpRun_succ, mprgpRun_zero, mprgpStep_def, mprgpInit_def]; dsimp only
    rw [hgc₀, hgf₀, hcg, hmax, ite_eq_left_iff.mpr (fun h ↦ (h (by
        simp only [dotProduct, Fin.sum_univ_two, Pi.zero_apply, x₀]; norm_num)).elim),
      ite_eq_right_iff.mpr (by norm_num)]
  refine ⟨hs1, ?_⟩
  rw [hs1, mprgpExpStep_def, mprgpInit_def]; dsimp only; rw [hgf₀, hmax,
    show boxProj l u (x₀ - (3 / 4 : ℝ) • x₀ - (3 / 2 : ℝ) • x₀) = ![1 / 4, -5] by
      ext i; fin_cases i <;> simp [boxProj_apply, l, u, x₀] <;> norm_num]
  simp only [qpCost_apply, A, b, x₀, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  norm_num

/-- Even at `αbar = ‖A‖⁻¹`, the literal `main.tex:361` expansion sub-step (`mprgpExpStep`)
strictly increases `qpCost` over `xHalf` on `A = diag(1, 10)`. -/
theorem exists_mprgpExpStep_halfStep_energy_increase :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l u x₀ : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ x₀ ∈ boxSet l u ∧ 0 < Γ ∧ 0 < αbar ∧ αbar ≤ ‖A‖⁻¹ ∧
      let s₀ := mprgpInit A b l u x₀
      let xHalf := s₀.x - maxFeasibleStep l u s₀.x s₀.p • s₀.p
      let s₁ := mprgpRun A b l u x₀ Γ αbar 1
      s₁ = mprgpExpStep A b l u αbar s₀ ∧ qpCost A b xHalf < qpCost A b s₁.x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]; let b : Fin 2 → ℝ := 0
  let l : Fin 2 → ℝ := ![5 / 6, -10]; let u : Fin 2 → ℝ := ![10, 10]
  let x₀ : Fin 2 → ℝ := ![1, 1 / 10]
  have hx₀ : x₀ ∈ boxSet l u := mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x₀]
  refine ⟨A, b, l, u, x₀, 1, 1 / 10, posDef_diagonal_fin2 one_pos (by norm_num), hx₀,
    by norm_num, by norm_num, by rw [opNorm_diagonal_fin2 zero_le_one (by norm_num)]; norm_num, ?_⟩
  dsimp only
  have hg₀ : qpGrad A b x₀ = ![1, 1] := by
    ext i; fin_cases i <;> simp [A, b, x₀, qpGrad_apply, mulVec_diagonal]
  have hgf₀ : freeGrad l u x₀ (qpGrad A b x₀) = ![1, 1] := by
    rw [hg₀]; ext i; fin_cases i <;> simp [freeGrad_apply, l, u, x₀] <;> norm_num
  have hgc₀ : choppedGrad l u x₀ (qpGrad A b x₀) = 0 := by
    rw [hg₀]; ext i; fin_cases i <;> simp [choppedGrad_apply, l, u, x₀]; norm_num
  have hcg : cgStepLen A (qpGrad A b x₀) ![1, 1] = 2 / 11 := by
    rw [hg₀, cgStepLen_of_ne_zero] <;>
      (simp only [A, mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num)
  have hmax : maxFeasibleStep l u x₀ ![1, 1] = 1 / 6 := by
    have hp : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
    refine le_antisymm ?_ ((sub_smul_mem_boxSet_iff hx₀ hp (by norm_num)).mp
      (mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x₀]))
    have := maxFeasibleStep_le_of_pos (l := l) (u := u) (x := x₀) (p := ![1, 1]) (i := 0)
      (by norm_num)
    norm_num [l, x₀] at this; linarith
  have hs1 : mprgpRun A b l u x₀ 1 (1 / 10) 1 =
      mprgpExpStep A b l u (1 / 10) (mprgpInit A b l u x₀) := by
    rw [mprgpRun_succ, mprgpRun_zero, mprgpStep_def, mprgpInit_def]; dsimp only
    rw [hgc₀, hgf₀, hcg, hmax, ite_eq_left_iff.mpr (fun h ↦ (h (by
        simp only [dotProduct, Fin.sum_univ_two, Pi.zero_apply]; norm_num)).elim),
      ite_eq_right_iff.mpr (by norm_num)]
  refine ⟨hs1, ?_⟩
  rw [hs1, mprgpExpStep_def, mprgpInit_def]; dsimp only; rw [hgf₀, hmax,
    show boxProj l u (x₀ - (1 / 6 : ℝ) • ![1, 1] - (1 / 10 : ℝ) • ![1, 1]) = ![5 / 6, -1 / 6] by
      ext i; fin_cases i <;> simp [boxProj_apply, l, u, x₀] <;> norm_num]
  simp only [qpCost_apply, A, b, x₀, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; norm_num

/-- Case-1 counterexample to the unsquared `main.tex:409` R-linear inequality at `k = 0`:
`A = 1`, `b = 0`, `l = (-1, -1)`, `x₀ = (1/2, 0)`, `xHat = 0`, where `1/2 > 1/4`. -/
theorem exists_literal_rlinear_unsquared_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l x₀ xHat : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ x₀ ∈ lowerBoxSet l ∧ xHat ∈ lowerBoxSet l ∧
      IsMinOn (qpCost A b) (lowerBoxSet l) xHat ∧ 0 < Γ ∧ 0 < αbar ∧ αbar < 2 / ‖A‖ ∧
      ¬ (Real.sqrt ((x₀ - xHat) ⬝ᵥ (A *ᵥ (x₀ - xHat))) ≤
          2 * mprgpEta A Γ αbar ^ 0 * (qpCost A b x₀ - qpCost A b xHat)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := 0
  let l : Fin 2 → ℝ := ![-1, -1]; let x₀ : Fin 2 → ℝ := ![1 / 2, 0]; let xHat : Fin 2 → ℝ := 0
  have hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat := fun y _ ↦ by
    change qpCost A b xHat ≤ qpCost A b y
    simp only [qpCost_apply, A, b, xHat, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1)]
  refine ⟨A, b, l, x₀, xHat, 1, 1, posDef_one_fin2,
    fun i ↦ by fin_cases i <;> norm_num [l, x₀], fun i ↦ by fin_cases i <;> norm_num [l, xHat],
    hxHat, by norm_num, by norm_num, by rw [opNorm_one_fin2]; norm_num, ?_⟩
  rw [show (x₀ - xHat) ⬝ᵥ (A *ᵥ (x₀ - xHat)) = (1 / 2) ^ 2 by
      simp only [A, x₀, xHat, sub_zero, one_mulVec, dotProduct, Fin.sum_univ_two]; norm_num,
    Real.sqrt_sq (by norm_num), show qpCost A b x₀ - qpCost A b xHat = 1 / 8 by
      simp only [qpCost_apply, A, b, x₀, xHat, one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.zero_apply]; norm_num, pow_zero]
  norm_num

/-- Case-1 counterexample to single-step `η`-decrease (`main.tex:408`) even with `mprgpExpStepHalf`:
`A = 1`, `b = (1, -1)`, `l = (0, 0)`, `x₀ = (0, 1/100)`, `Γ = 2`, `αbar = 1`, where
`f(x₁) - f(xHat) = 1/2 > (9/10) * (10201/20000)`. -/
theorem exists_single_step_eta_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l x₀ xHat : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ x₀ ∈ lowerBoxSet l ∧ xHat ∈ lowerBoxSet l ∧
      IsMinOn (qpCost A b) (lowerBoxSet l) xHat ∧ 0 < Γ ∧ 0 < αbar ∧ αbar < 2 / ‖A‖ ∧
      ¬ (qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar 1).x - qpCost A b xHat ≤
          mprgpEta A Γ αbar * (qpCost A b x₀ - qpCost A b xHat)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := ![1, -1]
  let l : Fin 2 → ℝ := ![0, 0]; let x₀ : Fin 2 → ℝ := ![0, 1 / 100]; let xHat : Fin 2 → ℝ := ![1, 0]
  have hx₀ : x₀ ∈ lowerBoxSet l := fun i ↦ by fin_cases i <;> norm_num [l, x₀]
  have hxHat_mem : xHat ∈ lowerBoxSet l := fun i ↦ by fin_cases i <;> norm_num [l, xHat]
  have hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat := by
    rw [isMinOn_qpCost_lowerBoxSet_iff_variational posDef_one_fin2.posSemidef b hxHat_mem]
    intro y hy; have h1 : 0 ≤ y 1 := by simpa [l] using hy 1
    simp only [qpGrad_apply, b, xHat, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  refine ⟨A, b, l, x₀, xHat, 2, 1, posDef_one_fin2, hx₀, hxHat_mem, hxHat,
    by norm_num, by norm_num, by rw [opNorm_one_fin2]; norm_num, ?_⟩
  have hg₀ : qpGrad A b x₀ = ![-1, 101 / 100] := by
    ext i; fin_cases i <;> simp [A, b, x₀, qpGrad_apply, one_mulVec]; norm_num
  have hgf₀ : lowerFreeGrad l x₀ (qpGrad A b x₀) = ![0, 101 / 100] := by
    rw [hg₀]; ext i; fin_cases i <;> simp [lowerFreeGrad, l, x₀]
  have hgc₀ : lowerChoppedGrad l x₀ (qpGrad A b x₀) = ![-1, 0] := by
    rw [hg₀]; ext i; fin_cases i <;> simp [lowerChoppedGrad, l, x₀]
  have hcg : cgStepLen A (qpGrad A b x₀) ![0, 101 / 100] = 1 := by
    rw [hg₀, cgStepLen_of_ne_zero] <;>
      (simp only [A, one_mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hmax : lowerMaxFeasibleStep l x₀ ![0, 101 / 100] = ↑(1 / 101 : ℝ) := by
    refine le_antisymm ?_ ((sub_smul_mem_lowerBoxSet_iff hx₀ (by norm_num)).mp
      fun i ↦ by fin_cases i <;> norm_num [l, x₀])
    classical
    rw [lowerMaxFeasibleStep]
    have hi : (1 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦
        0 < (![0, 101 / 100] : Fin 2 → ℝ) i := by simp
    have hne : (Finset.univ.filter fun i : Fin 2 ↦
        0 < (![0, 101 / 100] : Fin 2 → ℝ) i).Nonempty := ⟨1, hi⟩
    simp only [hne, ↓reduceDIte, WithTop.coe_le_coe]
    exact (Finset.inf'_le (fun i : Fin 2 ↦ (x₀ i - l i) / (![0, 101 / 100] : Fin 2 → ℝ) i)
      hi).trans_eq (by norm_num [l, x₀])
  have hx1 : (lowerMprgpRunHalf A b l x₀ 2 1 1).x = 0 := by
    rw [lowerMprgpRunHalf_succ, lowerMprgpRunHalf_zero, lowerMprgpStepHalf, lowerMprgpInit]
    dsimp only; rw [hgc₀, hgf₀, hcg, hmax, ite_eq_left_iff.mpr (fun h ↦ (h (by
        simp only [dotProduct, Fin.sum_univ_two]; norm_num)).elim),
      ite_eq_right_iff.mpr (fun h ↦ by rw [WithTop.coe_le_coe] at h; norm_num at h)]
    dsimp only [lowerMprgpExpStepHalf]
    rw [hmax, WithTop.untopD_coe, show x₀ - (1 / 101 : ℝ) • ![0, 101 / 100] = 0 by
        ext i; fin_cases i <;> simp [x₀]; norm_num,
      show lowerFreeGrad l 0 (qpGrad A b x₀ - (1 / 101 : ℝ) • (A *ᵥ ![0, 101 / 100])) = 0 by
        ext i; fin_cases i <;> simp [lowerFreeGrad, l],
      smul_zero, sub_zero]
    ext i; fin_cases i <;> simp [lowerBoxProj, l]
  rw [hx1, show mprgpEta A 2 1 = 9 / 10 by
    dsimp only [mprgpEta]; rw [opNorm_one_fin2, minEig_one_fin2]; norm_num]
  simp only [qpCost_apply, A, b, x₀, xHat, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  norm_num

/-- Unconditional non-degenerate `Fin 2` witness for the sharp repaired Theorem 2.1 on
anisotropic SPD `A = diag(1, 4)` with optimal rate `η = 15/16`. -/
theorem exists_fin2_rlinear_convergence_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l u x₀ xHat : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ x₀ ∈ lowerBoxSet l ∧ xHat ∈ lowerBoxSet l ∧
      IsMinOn (qpCost A b) (lowerBoxSet l) xHat ∧ 0 < Γ ∧ 0 < αbar ∧ αbar < 2 / ‖A‖ ∧
      mprgpEta A Γ αbar = 15 / 16 ∧ 0 < qpCost A b x₀ - qpCost A b xHat ∧
      (∀ k, mprgpRunHalf A b l u x₀ Γ αbar k = lowerMprgpRunHalf A b l x₀ Γ αbar k) ∧
      (∀ k, qpCost A b (lowerMprgpRunHalf A b l x₀ Γ αbar k).x - qpCost A b xHat ≤
        (15 / 16 : ℝ) ^ (k / 2) * (qpCost A b x₀ - qpCost A b xHat)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]; let b : Fin 2 → ℝ := ![1, -4]
  let l : Fin 2 → ℝ := ![0, 0]; let u : Fin 2 → ℝ := ![10, 10]
  let x₀ : Fin 2 → ℝ := ![2, 1]; let xHat : Fin 2 → ℝ := ![1, 0]
  have hA := posDef_diagonal_fin2 (a := 1) (c := 4) one_pos (by norm_num)
  have hmax : ‖A‖ = 4 := opNorm_diagonal_fin2 zero_le_one (by norm_num)
  have hmin : minEig A = 1 := minEig_diagonal_fin2 one_pos (by norm_num)
  have hx₀ : x₀ ∈ lowerBoxSet l := fun i ↦ by fin_cases i <;> norm_num [l, x₀]
  have hxHat_mem : xHat ∈ lowerBoxSet l := fun i ↦ by fin_cases i <;> norm_num [l, xHat]
  have hxHat : IsMinOn (qpCost A b) (lowerBoxSet l) xHat := by
    rw [isMinOn_qpCost_lowerBoxSet_iff_variational hA.posSemidef b hxHat_mem]
    intro y hy; have h1 : 0 ≤ y 1 := by simpa [l] using hy 1
    simp only [qpGrad_apply, b, xHat, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hη : mprgpEta A 1 ‖A‖⁻¹ = 15 / 16 := by
    rw [mprgpEta_opt hA, l2CondNumber_eq_opNorm_div_minEig hA, hmax, hmin]; norm_num
  have hgap : qpCost A b x₀ - qpCost A b xHat = 13 / 2 := by
    simp only [qpCost_apply, A, b, x₀, xHat, mulVec_diagonal, dotProduct,
      Fin.sum_univ_two]; norm_num
  have hu : ∀ i, xHat i +
      Real.sqrt ((2 / minEig A) * (qpCost A b x₀ - qpCost A b xHat)) < u i := by
    intro i; rw [hmin, hgap]
    have hsq : Real.sqrt (2 / 1 * (13 / 2)) < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    fin_cases i
    · change (1 : ℝ) + Real.sqrt (2 / 1 * (13 / 2)) < 10; linarith
    · change (0 : ℝ) + Real.sqrt (2 / 1 * (13 / 2)) < 10; linarith
  refine ⟨A, b, l, u, x₀, xHat, 1, ‖A‖⁻¹, hA, hx₀, hxHat_mem, hxHat,
    by norm_num, by rw [hmax]; norm_num, by rw [hmax]; norm_num, hη, by linarith,
    mprgpRunHalf_eq_lowerMprgpRunHalf hA b hx₀ hxHat_mem hxHat hu 1
      (by rw [hmax]; norm_num) (by rw [hmax]; norm_num),
    fun k ↦ hη ▸ lowerMprgpRunHalf_qlinear hA b hx₀ (by norm_num)
      (by rw [hmax]; norm_num) (by rw [hmax]; norm_num) hxHat_mem hxHat k⟩

end LiteralCounterexamplesAndWitness

end Papers.arxiv_2507_00617
