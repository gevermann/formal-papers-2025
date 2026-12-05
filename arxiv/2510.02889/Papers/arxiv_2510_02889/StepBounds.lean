module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.Dynamics
public import Papers.arxiv_2510_02889.GainMatrix
public import Papers.arxiv_2510_02889.SteinContraction

/-!
# Three-Step Error Inequalities and Small-Gain Matrix Recursion for DTAC-ADDOPT

Coupled three-coordinate error bounds and small-gain matrix recursion for delayed distributed
optimization over directed networks:

1. **Error and perturbation vectors (`dtacErrorVec`, `dtacPerturbVec`)**: consensus primal error,
   optimality distance to `zStar`, and gradient-tracking consensus error.
2. **Augmented primal state norm bound (`augEuclidNorm_dtacAugX_le`)**: triangle-inequality
   control of `augEuclidNorm (dtacAugX ... k)` by the first two error coordinates and `‖zStar‖`.
3. **Three-step error inequalities (`dtacError_coord0_le`, `dtacError_coord1_le`,
   `dtacError_coord2_le`)**: coupled one-step bounds in the Stein and Euclidean norms.
4. **Combined matrix small-gain inequality (`exists_dtacError_gain_step`)**: existence of a
   step-size threshold `α_max > 0`, geometric rate `γ₁ ∈ (0, 1)`, perturbation constant
   `C_pert > 0`, and entrywise nonnegative gain matrix `G` with `Matrix.perronRoot G < 1`
   bounding `dtacErrorVec ... (k + 1)` componentwise.
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped InnerProductSpace Matrix NNReal

private theorem dtacAugX_succ_eq {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugX (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ)
        (dtacAugX (τbar := τbar) C τ g x₀ α k) - α • dtacAugG (τbar := τbar) C τ g x₀ α k :=
  congrArg DtacState.x (Function.iterate_succ_apply' (dtacAugStep C τ g α) k (dtacAugInit g x₀))

private theorem dtacAugG_succ_eq {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacAugG (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ)
        (dtacAugG (τbar := τbar) C τ g x₀ α k) +
      injBlock0 (τbar := τbar) fun i ↦
        g i (dtacAugZ (τbar := τbar) C τ g x₀ α (k + 1) (0, i)) -
        g i (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i)) := by
  have hx := dtacAugX_succ_eq (τbar := τbar) C τ g x₀ α k
  have hy : dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) =
      augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α k :=
    congrArg DtacState.y (Function.iterate_succ_apply' (dtacAugStep C τ g α) k (dtacAugInit g x₀))
  have hg := congrArg DtacState.g
    (Function.iterate_succ_apply' (dtacAugStep C τ g α) k (dtacAugInit (τbar := τbar) g x₀))
  simp_rw [dtacAugZ_apply, hx, hy]
  exact hg

/-! ### 1. Error and perturbation vectors -/

section ErrorVectors

variable {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ) (τbar : ℕ)
  (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
  (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m)) (k : ℕ)

/-- Three-component error vector `t_k : Fin 3 → ℝ` tracking augmented primal consensus error,
distance of the network average iterate to `zStar`, and gradient-tracking consensus error. -/
def dtacErrorVec : Fin 3 → ℝ :=
  ![steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacAugX (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a • augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)),
    ‖augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k) - zStar‖,
    steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacAugG (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a •
          nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k)))]

/-- Definitional unfolding of `dtacErrorVec`. -/
theorem dtacErrorVec_def : dtacErrorVec C τ τbar g x₀ α zStar k =
    ![steinBlockNorm (augLyapunovMatrix C τ τbar)
        (dtacAugX (τbar := τbar) C τ g x₀ α k -
          fun a ↦ dtacAugYInf C τ τbar a • augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)),
      ‖augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k) - zStar‖,
      steinBlockNorm (augLyapunovMatrix C τ τbar)
        (dtacAugG (τbar := τbar) C τ g x₀ α k -
          fun a ↦ dtacAugYInf C τ τbar a •
            nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k)))] := rfl

/-- Coordinate `0` of `dtacErrorVec`. -/
@[simp, grind =] theorem dtacErrorVec_zero : dtacErrorVec C τ τbar g x₀ α zStar k 0 =
    steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacAugX (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a • augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)) := rfl

/-- Coordinate `1` of `dtacErrorVec`. -/
@[simp, grind =] theorem dtacErrorVec_one : dtacErrorVec C τ τbar g x₀ α zStar k 1 =
    ‖augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k) - zStar‖ := rfl

/-- Coordinate `2` of `dtacErrorVec`. -/
@[simp, grind =] theorem dtacErrorVec_two : dtacErrorVec C τ τbar g x₀ α zStar k 2 =
    steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacAugG (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a •
          nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k))) := rfl

/-- Entrywise nonnegativity of `dtacErrorVec`. -/
theorem dtacErrorVec_nonneg (idx : Fin 3) : 0 ≤ dtacErrorVec C τ τbar g x₀ α zStar k idx := by
  fin_cases idx
  · exact steinBlockNorm_nonneg _ _
  · exact norm_nonneg _
  · exact steinBlockNorm_nonneg _ _

/-- Three-component perturbation vector `s_k : Fin 3 → ℝ` holding `augEuclidNorm (dtacAugX ... k)`
in coordinate `0` and `0` in coordinates `1` and `2`. -/
def dtacPerturbVec : Fin 3 → ℝ := ![augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k), 0, 0]

/-- Definitional unfolding of `dtacPerturbVec`. -/
theorem dtacPerturbVec_def : dtacPerturbVec C τ τbar g x₀ α k =
    ![augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k), 0, 0] := rfl

/-- Coordinate `0` of `dtacPerturbVec`. -/
@[simp, grind =] theorem dtacPerturbVec_zero : dtacPerturbVec C τ τbar g x₀ α k 0 =
    augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := rfl

/-- Coordinate `1` of `dtacPerturbVec`. -/
@[simp, grind =] theorem dtacPerturbVec_one : dtacPerturbVec C τ τbar g x₀ α k 1 = 0 := rfl

/-- Coordinate `2` of `dtacPerturbVec`. -/
@[simp, grind =] theorem dtacPerturbVec_two : dtacPerturbVec C τ τbar g x₀ α k 2 = 0 := rfl

/-- Entrywise nonnegativity of `dtacPerturbVec`. -/
theorem dtacPerturbVec_nonneg (idx : Fin 3) : 0 ≤ dtacPerturbVec C τ τbar g x₀ α k idx := by
  fin_cases idx
  · exact augEuclidNorm_nonneg _
  · exact le_rfl
  · exact le_rfl

end ErrorVectors

/-- Perturbation matrix `H_k` (`\eqref{eq_Hk}`) with geometric decay factor `γ₁ ^ k` in column
`0` (entries `(1, 0)` and `(2, 0)`), and zeros elsewhere. -/
def dtacPerturbMatrix (h10 h20 γ₁ : ℝ) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     h10 * γ₁ ^ k, 0, 0;
     h20 * γ₁ ^ k, 0, 0]

/-- Definitional unfolding of `dtacPerturbMatrix`. -/
theorem dtacPerturbMatrix_def (h10 h20 γ₁ : ℝ) (k : ℕ) :
    dtacPerturbMatrix h10 h20 γ₁ k =
      !![0, 0, 0;
         h10 * γ₁ ^ k, 0, 0;
         h20 * γ₁ ^ k, 0, 0] := rfl

/-- Entry evaluation for `dtacPerturbMatrix`. -/
@[simp, grind =]
theorem dtacPerturbMatrix_apply (h10 h20 γ₁ : ℝ) (k : ℕ) (i j : Fin 3) :
    dtacPerturbMatrix h10 h20 γ₁ k i j =
      !![0, 0, 0;
         h10 * γ₁ ^ k, 0, 0;
         h20 * γ₁ ^ k, 0, 0] i j := rfl

/-- Action of `dtacPerturbMatrix h10 h20 γ₁ k` on `dtacPerturbVec`. -/
theorem dtacPerturbMatrix_mulVec_dtacPerturbVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (τbar : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (h10 h20 γ₁ : ℝ) (k : ℕ) :
    dtacPerturbMatrix h10 h20 γ₁ k *ᵥ dtacPerturbVec C τ τbar g x₀ α k =
      ![0,
        (h10 * γ₁ ^ k) * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k),
        (h20 * γ₁ ^ k) * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)] := by
  ext idx
  fin_cases idx <;>
    simp [dtacPerturbMatrix_apply, dtacPerturbVec_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Stationarity of `dtacAugYInf C τ τbar` under `augConsensusMatrix (τbar := τbar) C τ`. -/
theorem dtacAugYInf_mulVec_eq {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugYInf C τ τbar = dtacAugYInf C τ τbar := by
  rw [dtacAugYInf_def, Matrix.mulVec_smul,
    augConsensusMatrix_mulVec_augStationaryVec hC hC_irr hτ]

/-! ### 2. Augmented primal state norm bound -/

section StateNormBound

private lemma sum_norm_le_sqrt_card_mul_augEuclidNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin m)) :
    ∑ a : ι, ‖w a‖ ≤ √(Fintype.card ι : ℝ) * augEuclidNorm w := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖w a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← augEuclidNorm_sq] at hcs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (augEuclidNorm_nonneg w))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs

private lemma augEuclidNorm_yInf_smul_le {n τbar m : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    {y : ℝ} (hy : ∀ a, |dtacAugYInf C τ τbar a| ≤ y) (z : EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (fun a : Fin (τbar + 1) × Fin n ↦ dtacAugYInf C τ τbar a • z) ≤
      (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖z‖ := by
  have hy_nn : 0 ≤ y := (abs_nonneg _).trans (hy (0, ⟨0, Nat.pos_of_neZero n⟩))
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [augEuclidNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ a : Fin (τbar + 1) × Fin n, ‖dtacAugYInf C τ τbar a • z‖ ^ 2
      ≤ ∑ _a : Fin (τbar + 1) × Fin n, y ^ 2 * ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy a) 2) (sq_nonneg _)
    _ = y ^ 2 * ((n : ℝ) * ((τbar : ℝ) + 1)) * ‖z‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

private lemma norm_augSumAvg_le {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ‖augSumAvg w‖ ≤ (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  rw [augSumAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have h := sum_norm_le_sqrt_card_mul_augEuclidNorm w
  rw [hcard] at h
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans h)
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)

private lemma sum_block0_norm_le {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, ‖w (0, i)‖ ≤ √(n : ℝ) * augEuclidNorm w := by
  have hsub : augEuclidNorm (fun i : Fin n ↦ w (0, i)) ≤ augEuclidNorm w := by
    refine le_of_sq_le_sq ?_ (augEuclidNorm_nonneg w)
    rw [augEuclidNorm_sq, augEuclidNorm_sq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun r : Fin (τbar + 1) ↦ ∑ i : Fin n, ‖w (r, i)‖ ^ 2)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (τbar + 1)))
  have h := sum_norm_le_sqrt_card_mul_augEuclidNorm (fun i : Fin n ↦ w (0, i))
  simp only [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _))

/-- Upper bound on the augmented primal Euclidean norm `augEuclidNorm (dtacAugX ... k)` in terms
of the first two error coordinates and `‖zStar‖`. -/
theorem augEuclidNorm_dtacAugX_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {y : ℝ} (hy : ∀ a, |dtacAugYInf C τ τbar a| ≤ y)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) ≤
      dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖zStar‖ := by
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let xk := dtacAugX (τbar := τbar) C τ g x₀ α k
  let xbar := augSumAvg xk
  let yinf := dtacAugYInf C τ τbar
  have hdecomp : xk =
      (xk - fun a ↦ yinf a • xbar) +
      ((fun a ↦ yinf a • (xbar - zStar)) + fun a ↦ yinf a • zStar) := by
    ext a c; simp [smul_sub]
  have h1 := (hbds (xk - fun a ↦ yinf a • xbar)).1
  have h2 := augEuclidNorm_yInf_smul_le C τ hy (xbar - zStar)
  have h3 := augEuclidNorm_yInf_smul_le C τ hy zStar
  have htri : augEuclidNorm xk ≤ augEuclidNorm (xk - fun a ↦ yinf a • xbar) +
      (augEuclidNorm (fun a ↦ yinf a • (xbar - zStar)) +
        augEuclidNorm (fun a ↦ yinf a • zStar)) := by
    conv_lhs => rw [hdecomp]
    exact (augEuclidNorm_add_le _ _).trans (add_le_add le_rfl (augEuclidNorm_add_le _ _))
  rw [dtacErrorVec_zero, dtacErrorVec_one]
  dsimp only [xk, xbar, yinf] at h1 h2 h3 htri ⊢
  linarith

end StateNormBound

/-! ### 3. Step-I consensus primal bound -/

section StepOne

/-- Step-I consensus error recursion bounding coordinate `0` of `dtacErrorVec` at step `k + 1`. -/
theorem dtacError_coord0_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {σ : ℝ}
    (hσ : ∀ {m' : ℕ} (a : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m')),
      steinBlockNorm (augLyapunovMatrix C τ τbar)
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) a -
          fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) ≤
        σ * steinBlockNorm (augLyapunovMatrix C τ τbar)
          (a - fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a))
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α)
    (zStar : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 0 ≤
      σ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        α * dtacErrorVec C τ τbar g x₀ α zStar k 2 := by
  let P := augLyapunovMatrix C τ τbar
  let Cbar := augConsensusMatrix (τbar := τbar) C τ
  let yinf := dtacAugYInf C τ τbar
  let xk := dtacAugX (τbar := τbar) C τ g x₀ α k
  let gk := dtacAugG (τbar := τbar) C τ g x₀ α k
  have hP := (augLyapunovMatrix_posDef hC hC_irr hτ hdiag).posSemidef
  have hx_succ : dtacAugX (τbar := τbar) C τ g x₀ α (k + 1) = augMulVec Cbar xk - α • gk :=
    dtacAugX_succ_eq C τ g x₀ α k
  have havg_succ : augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α (k + 1)) =
      augSumAvg xk - α • augSumAvg gk := by
    rw [augSumAvg_dtacAugX_succ hC hτ, augSumAvg_dtacAugG_eq hC hτ]
  have hsplit : dtacAugX (τbar := τbar) C τ g x₀ α (k + 1) -
      (fun b ↦ yinf b • augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α (k + 1))) =
      (augMulVec Cbar xk - (fun b ↦ yinf b • augSumAvg xk)) -
        α • (gk - (fun b ↦ yinf b • augSumAvg gk)) := by
    rw [havg_succ, hx_succ]; ext b c; simp [smul_sub]; ring
  rw [dtacErrorVec_zero, hsplit]
  have htri := steinBlockNorm_sub_le hP
    (augMulVec Cbar xk - (fun b ↦ yinf b • augSumAvg xk))
    (α • (gk - (fun b ↦ yinf b • augSumAvg gk)))
  rw [steinBlockNorm_smul, abs_of_nonneg hα] at htri
  have hstep := hσ xk
  rw [dtacErrorVec_zero, dtacErrorVec_two, ← augSumAvg_dtacAugG_eq hC hτ]
  dsimp only [P, Cbar, yinf, xk, gk] at htri hstep ⊢
  linarith

end StepOne

/-! ### 4. Step-II optimization error bound -/

section StepTwo

private lemma norm_dtacAugZ_sub_augSumAvg_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m))
    {y_ γ₁ T : ℝ} (hy'_nn : 0 ≤ y_) (hT_nn : 0 ≤ T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ) (i : Fin n)
    (hy_inv : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_err : |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) :
    ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
      augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)‖ ≤
      y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
          augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := by
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let xk := dtacAugX (τbar := τbar) C τ g x₀ α k
  let yk := dtacAugY (τbar := τbar) C τ g x₀ α k
  let yinf := dtacAugYInf C τ τbar
  let xbar := augSumAvg xk
  let wx := xk - fun a ↦ yinf a • xbar
  have hyk_nn : 0 ≤ (yk (0, i))⁻¹ := inv_nonneg.mpr (dtacAugY_nonneg hC τ g x₀ α k (0, i))
  have hdecomp : dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - xbar =
      (yk (0, i))⁻¹ • wx (0, i) + ((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar := by
    rw [dtacAugZ_apply]
    dsimp only [wx, xk, yk, yinf, xbar]
    rw [Pi.sub_apply, smul_sub, sub_smul, mul_smul, one_smul]; abel
  have h1 : ‖(yk (0, i))⁻¹ • wx (0, i)‖ ≤ y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 := by
    rw [norm_smul, Real.norm_of_nonneg hyk_nn]
    exact (mul_le_mul hy_inv (norm_apply_le_augEuclidNorm wx (0, i)) (norm_nonneg _) hy'_nn).trans
      (mul_le_mul_of_nonneg_left (hbds wx).1 hy'_nn)
  have h2 : ‖((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar‖ ≤
      y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k * augEuclidNorm xk := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hy_err (norm_augSumAvg_le xk) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Step-II optimality distance bound for coordinate `1` of `dtacErrorVec` at step `k + 1`. -/
theorem dtacError_coord1_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hconv : ∀ i, StrongConvexOn Set.univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα0 : 0 < α) (hαl : α < 1 / l)
    {y_ γ₁ T : ℝ} (hy'_pos : 0 < y_) (hT_pos : 0 < T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ)
    (hy_inv : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_err : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) :
    dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 1 ≤
      (α * 1 * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (1 - α * ((n : ℝ)⁻¹ * s)) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (α * l * y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k) *
          augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := by
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let xbar := augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)
  let zk := dtacAugZ (τbar := τbar) C τ g x₀ α k
  have hsplit : augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α (k + 1)) - zStar =
      ((xbar - α • ((1 : ℝ) • avgGrad g xbar)) - zStar) -
        α • (nodeAvgGrad g (projBlock0 zk) - avgGrad g xbar) := by
    rw [augSumAvg_dtacAugX_succ hC hτ]
    dsimp only [xbar, zk]
    rw [one_smul, smul_sub]
    abel
  have hgd : ‖(xbar - α • ((1 : ℝ) • avgGrad g xbar)) - zStar‖ ≤
      (1 - α * ((n : ℝ)⁻¹ * s)) * dtacErrorVec C τ τbar g x₀ α zStar k 1 := by
    have h1 := norm_gradStep_sub_minimizer_smul_avgGrad hs hsl zero_lt_one hα0.le hconv hsmooth
      hmin xbar
    have hα_mul : α * (1 * l) < 1 := by simpa using (lt_div_iff₀ hl).1 hαl
    have hle : α ≤ 2 / (1 * s + 1 * l) :=
      (le_div_iff₀ (by linarith)).2 (by nlinarith [mul_le_mul_of_nonneg_left hsl hα0.le])
    have hmax : max |1 - α * 1 * l| |1 - α * 1 * s| = 1 - α * s := by
      have hm := max_abs_one_sub_mul_eq (m := 1 * s) (M := 1 * l) (by linarith) (by linarith) hα0.le
      rw [ite_eq_left_iff.mpr (fun hneg ↦ False.elim (hneg hle))] at hm
      simpa [mul_assoc] using hm
    have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_neZero n))
    have hη_le : 1 - α * s ≤ 1 - α * ((n : ℝ)⁻¹ * s) := by nlinarith [mul_pos hα0 hs]
    rw [hmax] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hη_le (norm_nonneg _))
  let B := y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
    y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
      augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)
  have hlip_avg : ‖nodeAvgGrad g (projBlock0 zk) - avgGrad g xbar‖ ≤ l * B := by
    have hdiff : nodeAvgGrad g (projBlock0 zk) - avgGrad g xbar =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i xbar) := by
      rw [nodeAvgGrad_def, avgGrad_def, globalGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum : ∑ i : Fin n, ‖g i (zk (0, i)) - g i xbar‖ ≤ (n : ℝ) * (l * B) := by
      calc ∑ i : Fin n, ‖g i (zk (0, i)) - g i xbar‖
          ≤ ∑ i : Fin n, l * ‖zk (0, i) - xbar‖ :=
            Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz (zk (0, i)) xbar
        _ ≤ ∑ _i : Fin n, l * B := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (norm_dtacAugZ_sub_augSumAvg_le hC hC_irr hτ hdiag g x₀ α zStar hy'_pos.le
              hT_pos.le hγ₁_nn k i (hy_inv i) (hy_err i)) hl.le
        _ = (n : ℝ) * (l * B) := by simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
      (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  rw [dtacErrorVec_one, hsplit]
  have hsub := norm_sub_le ((xbar - α • ((1 : ℝ) • avgGrad g xbar)) - zStar)
    (α • (nodeAvgGrad g (projBlock0 zk) - avgGrad g xbar))
  rw [norm_smul, Real.norm_of_nonneg hα0.le] at hsub
  have hmul := mul_le_mul_of_nonneg_left hlip_avg hα0.le
  dsimp only [B] at hmul; linarith

end StepTwo

/-! ### 5. Step-III gradient-tracking error bound -/

section StepThree

private lemma sum_block0_augMulVec_sub_one_le {n τbar m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (τ : Fin n → Fin n → ℕ) (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, ‖augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) w (0, i)‖ ≤
      (2 * √((n : ℝ) * ((τbar : ℝ) + 1))) * augEuclidNorm w := by
  have hCnn : ∀ i j, 0 ≤ C i j := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC
  let Cbar := augConsensusMatrix (τbar := τbar) C τ
  let Iaug : Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ := 1
  have hcol : ∀ b : Fin (τbar + 1) × Fin n, ∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| ≤ 2 := by
    intro b
    by_cases hb0 : b.1.1 = 0
    · have hb1 : b.1 = 0 := Fin.ext hb0
      have hterm : ∀ i : Fin n,
          |Cbar (0, i) b - Iaug (0, i) b| ≤ C i b.2 + (if i = b.2 then 1 else 0) := fun i ↦ by
        have hC0 : Cbar (0, i) b = delayBlock C τ 0 i b.2 := by
          simp [Cbar, augConsensusMatrix_apply, hb0]
        have hI0 : Iaug (0, i) b = if i = b.2 then 1 else 0 := by
          dsimp only [Iaug]; rw [Matrix.one_apply]
          by_cases hij : i = b.2
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Prod.ext hb1.symm hij))),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij))]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij (congrArg Prod.snd h))),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
        rw [hC0, hI0]
        calc |delayBlock C τ 0 i b.2 - if i = b.2 then (1 : ℝ) else 0|
            ≤ |delayBlock C τ 0 i b.2| + |if i = b.2 then (1 : ℝ) else 0| := abs_sub _ _
          _ ≤ C i b.2 + (if i = b.2 then 1 else 0) := by
              rw [abs_of_nonneg (delayBlock_nonneg hCnn τ 0 i b.2)]
              refine add_le_add (delayBlock_le_of_nonneg hCnn τ 0 i b.2) ?_
              split_ifs <;> norm_num
      calc ∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b|
          ≤ ∑ i : Fin n, (C i b.2 + (if i = b.2 then 1 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 := by
            rw [Finset.sum_add_distrib]; simp [Matrix.sum_col_of_mem_colStochastic hC b.2]; norm_num
    · have hI_zero : ∀ i : Fin n, Iaug (0, i) b = 0 := fun i ↦ by
        dsimp only [Iaug]; rw [Matrix.one_apply]
        simp [show ((0 : Fin (τbar + 1)), i) ≠ b from
          fun h ↦ hb0 (by simpa using congrArg (fun p ↦ p.1.1) h.symm)]
      by_cases hb1 : b.1.1 = 1
      · have hterm : ∀ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| = if i = b.2 then 1 else 0 :=
          fun i ↦ by
            rw [hI_zero, sub_zero]
            have hC1 : Cbar (0, i) b = if i = b.2 then 1 else 0 := by
              simp [Cbar, augConsensusMatrix_apply, hb1, Matrix.one_apply]
            rw [hC1]; split_ifs <;> norm_num
        simp_rw [hterm]; simp
      · have hterm : ∀ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| = 0 := fun i ↦ by
          rw [hI_zero, sub_zero]
          have hC2 : Cbar (0, i) b = 0 := by simp [Cbar, augConsensusMatrix_apply, hb0, hb1]
          rw [hC2, abs_zero]
        simp_rw [hterm]; simp
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  calc ∑ i : Fin n, ‖augMulVec (Cbar - 1) w (0, i)‖
      ≤ ∑ i : Fin n, ∑ b, |Cbar (0, i) b - Iaug (0, i) b| * ‖w b‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [augMulVec_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [Matrix.sub_apply, norm_smul, Real.norm_eq_abs]
    _ = ∑ b, (∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b|) * ‖w b‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
    _ ≤ 2 * ∑ b, ‖w b‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hcol b) (norm_nonneg _)
    _ ≤ (2 * √((n : ℝ) * ((τbar : ℝ) + 1))) * augEuclidNorm w := by
        have h := sum_norm_le_sqrt_card_mul_augEuclidNorm w
        rw [hcard] at h; nlinarith

private lemma norm_nodeAvgGrad_dtacAugZ_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : ℝ} (hl : 0 < l) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {y_ γ₁ T : ℝ} (hy'_pos : 0 < y_) (hT_pos : 0 < T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ)
    (hy_inv : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_err : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) :
    ‖nodeAvgGrad g (projBlock0 (dtacAugZ (τbar := τbar) C τ g x₀ α k))‖ ≤
      l * y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        l * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        l * y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
          augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let xbar := augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)
  let zk := dtacAugZ (τbar := τbar) C τ g x₀ α k
  let B := l * y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
    l * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
    l * y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
      augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)
  have hzero : nodeAvgGrad g (projBlock0 zk) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i zStar) := by
    have havg0 := avgGrad_eq_zero_of_isMinOn hsmooth hmin
    rw [avgGrad_def, globalGrad_def] at havg0; dsimp only at havg0
    calc nodeAvgGrad g (projBlock0 zk)
        = nodeAvgGrad g (projBlock0 zk) - (n : ℝ)⁻¹ • ∑ i : Fin n, g i zStar := by
          rw [havg0, sub_zero]
      _ = (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i zStar) := by
          rw [nodeAvgGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]; rfl
  rw [hzero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum : ∑ i : Fin n, ‖g i (zk (0, i)) - g i zStar‖ ≤ (n : ℝ) * B := by
    calc ∑ i : Fin n, ‖g i (zk (0, i)) - g i zStar‖
        ≤ ∑ _i : Fin n, B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri : ‖zk (0, i) - zStar‖ ≤ ‖zk (0, i) - xbar‖ + ‖xbar - zStar‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub (zk (0, i)) xbar zStar
          have hz := norm_dtacAugZ_sub_augSumAvg_le hC hC_irr hτ hdiag g x₀ α zStar
            hy'_pos.le hT_pos.le hγ₁_nn k i (hy_inv i) (hy_err i)
          have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hz le_rfl)) hl.le
          dsimp only [B, xbar] at hmul ⊢
          rw [← dtacErrorVec_one] at hmul
          exact ((hsmooth i).lipschitz _ _).trans (hmul.trans_eq (by ring))
      _ = (n : ℝ) * B := by simp [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
    (inv_nonneg.mpr hn_pos.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])

/-- Step-III gradient-tracking error recursion bounding coordinate `2` of `dtacErrorVec` at
step `k + 1` with coefficients matching row `2` of `gainMatrixG`. -/
theorem dtacError_coord2_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {σ d : ℝ}
    (hσ : ∀ {m' : ℕ} (a : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m')),
      steinBlockNorm (augLyapunovMatrix C τ τbar)
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) a -
          fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) ≤
        σ * steinBlockNorm (augLyapunovMatrix C τ τbar)
          (a - fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a))
    (hd : 1 < d)
    (hd_bound : ∀ {m' : ℕ} (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m')),
      steinBlockNorm (augLyapunovMatrix C τ τbar) w ≤ d * augEuclidNorm w)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : ℝ} (hl : 0 < l) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα0 : 0 ≤ α)
    {y y_ γ₁ T : ℝ} (hy_ge1 : 1 ≤ y) (hy'_pos : 0 < y_) (hT_pos : 0 < T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ)
    (hy_inv : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_inv_succ : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ ≤ y_)
    (hy_err : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k)
    (hy_diff : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ -
      (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹| ≤ 2 * y_ ^ 2 * T * γ₁ ^ k) :
    let c' := √((n : ℝ) * ((τbar : ℝ) + 1))
    let d' := (n : ℝ) * d
    let ε' := (2 : ℝ)
    let κ' := 2 * √((n : ℝ) * ((τbar : ℝ) + 1))
    let r_norm := (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))
    dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 2 ≤
      (c' * d' * ε' * l * y_ * (κ' + α * l * y * y_)) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (α * d' * ε' * l ^ 2 * y * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (σ + α * c' * d' * ε' * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 2 +
        (d * ε' * l * y_ * T * (α * (n : ℝ) * y * l * y_ * r_norm + 2 * y_ * c') * γ₁ ^ k) *
          augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := by
  intro c' d' ε' κ' r_norm
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_neZero n)
  have hy_nn : 0 ≤ y := by linarith
  have hc'_ge1 : 1 ≤ c' := (Real.sqrt_one).symm ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hd_le_d' : d ≤ d' := by dsimp only [d']; nlinarith
  have hτ1 : (1 : ℝ) ≤ (τbar : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) τbar]
  have hsqrt_le : √(n : ℝ) ≤ c' := Real.sqrt_le_sqrt (by nlinarith)
  let P := augLyapunovMatrix C τ τbar
  let Cbar := augConsensusMatrix (τbar := τbar) C τ
  let yinf := dtacAugYInf C τ τbar
  let xk := dtacAugX (τbar := τbar) C τ g x₀ α k
  let xk1 := dtacAugX (τbar := τbar) C τ g x₀ α (k + 1)
  let yk := dtacAugY (τbar := τbar) C τ g x₀ α k
  let yk1 := dtacAugY (τbar := τbar) C τ g x₀ α (k + 1)
  let gk := dtacAugG (τbar := τbar) C τ g x₀ α k
  let zk := dtacAugZ (τbar := τbar) C τ g x₀ α k
  let zk1 := dtacAugZ (τbar := τbar) C τ g x₀ α (k + 1)
  let xbar := augSumAvg xk
  let hk := nodeAvgGrad g (projBlock0 zk)
  let wx := xk - fun a ↦ yinf a • xbar
  let wg := gk - fun a ↦ yinf a • hk
  let dg : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) :=
    injBlock0 (τbar := τbar) fun i ↦ g i (zk1 (0, i)) - g i (zk (0, i))
  have hP := (augLyapunovMatrix_posDef hC hC_irr hτ hdiag).posSemidef
  have hg_succ : dtacAugG (τbar := τbar) C τ g x₀ α (k + 1) = augMulVec Cbar gk + dg :=
    dtacAugG_succ_eq C τ g x₀ α k
  have havg_dg : augSumAvg dg = nodeAvgGrad g (projBlock0 zk1) - hk := by
    dsimp only [hk]; rw [augSumAvg_def, sum_injBlock0, nodeAvgGrad_def, nodeAvgGrad_def,
      ← smul_sub, ← Finset.sum_sub_distrib]; rfl
  have hsplit : dtacAugG (τbar := τbar) C τ g x₀ α (k + 1) -
      (fun b ↦ yinf b • nodeAvgGrad g (projBlock0 zk1)) =
      (augMulVec Cbar gk - (fun b ↦ yinf b • augSumAvg gk)) +
        (dg - (fun b ↦ yinf b • augSumAvg dg)) := by
    rw [hg_succ, augSumAvg_dtacAugG_eq hC hτ, havg_dg]; ext b c; simp [hk, smul_sub]; ring
  have hyinf_sum_all : ∑ a : Fin (τbar + 1) × Fin n, |yinf a| = (n : ℝ) := by
    simp only [yinf, dtacAugYInf_def, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun a ↦ abs_of_nonneg (mul_nonneg hn_pos.le (augStationaryVec_nonneg hC hC_irr hτ a))]
    simp [← Finset.mul_sum, sum_augStationaryVec hC hC_irr hτ]
  have hdg_euclid : augEuclidNorm (dg - fun b ↦ yinf b • augSumAvg dg) ≤
      ε' * l * ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ := by
    let S := ∑ i : Fin n, ‖g i (zk1 (0, i)) - g i (zk (0, i))‖
    have havg_norm : ‖augSumAvg dg‖ ≤ (n : ℝ)⁻¹ * S := by
      rw [augSumAvg_def, sum_injBlock0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    have hdg_sum : ∑ a : Fin (τbar + 1) × Fin n, ‖dg a‖ = S := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (τbar + 1))]
      · simp [dg, S]
      · intro r _ hr; simp [dg, show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hsum_all : ∑ a : Fin (τbar + 1) × Fin n, ‖(dg - fun b ↦ yinf b • augSumAvg dg) a‖ ≤
        2 * S := by
      calc ∑ a, ‖(dg - fun b ↦ yinf b • augSumAvg dg) a‖
          ≤ ∑ a, (‖dg a‖ + |yinf a| * ((n : ℝ)⁻¹ * S)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h1 := norm_sub_le (dg a) (yinf a • augSumAvg dg)
            rw [norm_smul, Real.norm_eq_abs] at h1
            exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left havg_norm (abs_nonneg _)))
        _ = (∑ a, ‖dg a‖) + (∑ a, |yinf a|) * ((n : ℝ)⁻¹ * S) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = 2 * S := by
            rw [hdg_sum, hyinf_sum_all, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]; ring
    have hS_lip : S ≤ l * ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz _ _
    exact (augEuclidNorm_le_sum _).trans (hsum_all.trans
      ((mul_le_mul_of_nonneg_left hS_lip (by norm_num)).trans_eq (by ring)))
  have hfix : augMulVec (Cbar - 1) (fun a ↦ yinf a • xbar) = 0 := by
    rw [augMulVec_const_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      dtacAugYInf_mulVec_eq hC hC_irr hτ, sub_self]
    ext a c; simp
  have hxk_diff : xk1 - xk = augMulVec (Cbar - 1) wx - α • wg - α • (fun a ↦ yinf a • hk) := by
    have hx_succ : xk1 = augMulVec Cbar xk - α • gk :=
      dtacAugX_succ_eq C τ g x₀ α k
    have h1 : augMulVec (Cbar - 1) wx = augMulVec Cbar xk - xk := by
      dsimp only [wx]; rw [augMulVec_sub, hfix, sub_zero, augMulVec_sub_matrix, augMulVec_one]
    rw [hx_succ, h1]; ext a c; simp [wg]; ring
  have hyinf_sum0 : ∑ i : Fin n, |yinf (0, i)| ≤ (n : ℝ) * y := by
    have hsum1 : ∑ i : Fin n, augStationaryVec C τ τbar (0, i) ≤ 1 := by
      rw [← sum_augStationaryVec hC hC_irr hτ, Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun r : Fin (τbar + 1) ↦ ∑ i : Fin n, augStationaryVec C τ τbar (r, i))
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ augStationaryVec_nonneg hC hC_irr hτ _)
        (Finset.mem_univ (0 : Fin (τbar + 1)))
    simp only [yinf, dtacAugYInf_def, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun i ↦ abs_of_nonneg
      (mul_nonneg hn_pos.le (augStationaryVec_nonneg hC hC_irr hτ (0, i)))]
    simp only [← Finset.mul_sum]
    nlinarith
  have hsum_xk : ∑ i : Fin n, ‖xk1 (0, i) - xk (0, i)‖ ≤
      (κ' + α * (n : ℝ) * y * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (α * (n : ℝ) * y * l) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (α * c') * dtacErrorVec C τ τbar g x₀ α zStar k 2 +
        (α * (n : ℝ) * y * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk := by
    have htri : ∀ i : Fin n, ‖xk1 (0, i) - xk (0, i)‖ ≤
        ‖augMulVec (Cbar - 1) wx (0, i)‖ + α * ‖wg (0, i)‖ + α * |yinf (0, i)| * ‖hk‖ := by
      intro i; change ‖(xk1 - xk) (0, i)‖ ≤ _; rw [congrFun hxk_diff (0, i)]
      have h1 := (norm_sub_le (augMulVec (Cbar - 1) wx (0, i) - (α • wg) (0, i))
        ((α • (fun a ↦ yinf a • hk)) (0, i))).trans
        (add_le_add (norm_sub_le (augMulVec (Cbar - 1) wx (0, i)) ((α • wg) (0, i))) le_rfl)
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hα0, Real.norm_eq_abs, ← mul_assoc] at h1
      exact h1
    have hA1 : ∑ i : Fin n, ‖augMulVec (Cbar - 1) wx (0, i)‖ ≤
        κ' * dtacErrorVec C τ τbar g x₀ α zStar k 0 :=
      (sum_block0_augMulVec_sub_one_le hC τ wx).trans
        (mul_le_mul_of_nonneg_left (hbds wx).1 (by positivity))
    have hA2 : ∑ i : Fin n, α * ‖wg (0, i)‖ ≤
        (α * c') * dtacErrorVec C τ τbar g x₀ α zStar k 2 := by
      rw [← Finset.mul_sum]
      have hwg_norm : augEuclidNorm wg ≤ dtacErrorVec C τ τbar g x₀ α zStar k 2 := by
        simpa [wg, gk, hk, augSumAvg_dtacAugG_eq hC hτ] using (hbds wg).1
      nlinarith [sum_block0_norm_le wg,
        mul_le_mul hsqrt_le hwg_norm (augEuclidNorm_nonneg _) (by positivity)]
    have hhk := norm_nodeAvgGrad_dtacAugZ_le hC hC_irr hτ hdiag hl hsmooth hmin x₀ α
      hy'_pos hT_pos hγ₁_nn k hy_inv hy_err
    have hA3 : ∑ i : Fin n, α * |yinf (0, i)| * ‖hk‖ ≤
        (α * (n : ℝ) * y * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
          (α * (n : ℝ) * y * l) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
          (α * (n : ℝ) * y * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hyinf_sum0 hα0) hhk (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ htri i
    simp only [Finset.sum_add_distrib] at hsum_all; linarith
  have hz_step : ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ ≤
      (y_ * (κ' + α * (n : ℝ) * y * l * y_)) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (α * (n : ℝ) * y * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (α * c' * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 2 +
        (y_ * T * (α * (n : ℝ) * y * l * y_ * r_norm + 2 * y_ * c') * γ₁ ^ k) *
          augEuclidNorm xk := by
    have hsum_y : ∑ i : Fin n, |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ ≤
        (2 * y_ ^ 2 * T * c' * γ₁ ^ k) * augEuclidNorm xk := by
      have h1 : ∑ i : Fin n, |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ ≤
          (2 * y_ ^ 2 * T * γ₁ ^ k) * ∑ i : Fin n, ‖xk (0, i)‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hy_diff i) (norm_nonneg _)
      have h2 := (sum_block0_norm_le xk).trans
        (mul_le_mul_of_nonneg_right hsqrt_le (augEuclidNorm_nonneg _))
      nlinarith [show 0 ≤ 2 * y_ ^ 2 * T * γ₁ ^ k by positivity]
    have hterm_z : ∀ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ ≤
        y_ * ‖xk1 (0, i) - xk (0, i)‖ + |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ := by
      intro i
      have hid : zk1 (0, i) - zk (0, i) = (yk1 (0, i))⁻¹ • (xk1 (0, i) - xk (0, i)) +
          ((yk1 (0, i))⁻¹ - (yk (0, i))⁻¹) • xk (0, i) := by
        dsimp only [zk1, zk]
        rw [dtacAugZ_apply, dtacAugZ_apply]
        dsimp only [xk1, xk, yk1, yk]
        rw [smul_sub, sub_smul]; abel
      have hyk1_nn : 0 ≤ (yk1 (0, i))⁻¹ :=
        inv_nonneg.mpr (dtacAugY_nonneg hC τ g x₀ α (k + 1) (0, i))
      rw [hid]
      have hadd := norm_add_le ((yk1 (0, i))⁻¹ • (xk1 (0, i) - xk (0, i)))
        (((yk1 (0, i))⁻¹ - (yk (0, i))⁻¹) • xk (0, i))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hyk1_nn, Real.norm_eq_abs] at hadd
      exact hadd.trans
        (add_le_add (mul_le_mul_of_nonneg_right (hy_inv_succ i) (norm_nonneg _)) le_rfl)
    have hsum_z := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_z i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_z
    linarith [mul_le_mul_of_nonneg_left hsum_xk hy'_pos.le]
  have hcoeff0 : d * ε' * l * y_ * (κ' + α * (n : ℝ) * y * l * y_) ≤
      c' * d' * ε' * l * y_ * (κ' + α * l * y * y_) := by
    have hd_prod : d ≤ c' * d' := hd_le_d'.trans (le_mul_of_one_le_left (by positivity) hc'_ge1)
    have h1 : d * ε' * l * y_ * κ' ≤ c' * d' * ε' * l * y_ * κ' := by
      nlinarith [show 0 ≤ ε' * l * y_ * κ' by positivity]
    have h2 : d' * ε' * l * y_ * (α * l * y * y_) ≤ c' * d' * ε' * l * y_ * (α * l * y * y_) := by
      nlinarith [show 0 ≤ d' * ε' * l * y_ * (α * l * y * y_) by positivity]
    calc d * ε' * l * y_ * (κ' + α * (n : ℝ) * y * l * y_)
        = d * ε' * l * y_ * κ' + d' * ε' * l * y_ * (α * l * y * y_) := by dsimp only [d']; ring
      _ ≤ _ := add_le_add h1 h2
      _ = c' * d' * ε' * l * y_ * (κ' + α * l * y * y_) := by ring
  have hcoeff2 : α * c' * d * ε' * l * y_ ≤ α * c' * d' * ε' * l * y_ := by
    nlinarith [show 0 ≤ α * c' * ε' * l * y_ by positivity]
  have hdg_stein : steinBlockNorm P (dg - fun b ↦ yinf b • augSumAvg dg) ≤
      (c' * d' * ε' * l * y_ * (κ' + α * l * y * y_)) * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        (α * d' * ε' * l ^ 2 * y * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
        (α * c' * d' * ε' * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 2 +
        (d * ε' * l * y_ * T * (α * (n : ℝ) * y * l * y_ * r_norm + 2 * y_ * c') * γ₁ ^ k) *
          augEuclidNorm xk := by
    have h1 := ((hd_bound _).trans (mul_le_mul_of_nonneg_left
      (hdg_euclid.trans (mul_le_mul_of_nonneg_left hz_step (by positivity))) (by linarith)))
    have h1' : steinBlockNorm P (dg - fun b ↦ yinf b • augSumAvg dg) ≤
        (d * ε' * l * y_ * (κ' + α * (n : ℝ) * y * l * y_)) *
          dtacErrorVec C τ τbar g x₀ α zStar k 0 +
          (α * d' * ε' * l ^ 2 * y * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 1 +
          (α * c' * d * ε' * l * y_) * dtacErrorVec C τ τbar g x₀ α zStar k 2 +
          (d * ε' * l * y_ * T * (α * (n : ℝ) * y * l * y_ * r_norm + 2 * y_ * c') * γ₁ ^ k) *
            augEuclidNorm xk :=
      h1.trans_eq (by dsimp only [d']; ring)
    exact h1'.trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff0 (dtacErrorVec_nonneg _ _ _ _ _ _ _ _ 0)) le_rfl)
      (mul_le_mul_of_nonneg_right hcoeff2 (dtacErrorVec_nonneg _ _ _ _ _ _ _ _ 2))) le_rfl)
  rw [dtacErrorVec_two, hsplit]
  have hstep : steinBlockNorm (augLyapunovMatrix C τ τbar)
      (augMulVec (augConsensusMatrix (τbar := τbar) C τ) (dtacAugG (τbar := τbar) C τ g x₀ α k) -
        fun b ↦ dtacAugYInf C τ τbar b • augSumAvg (dtacAugG (τbar := τbar) C τ g x₀ α k)) ≤
      σ * dtacErrorVec C τ τbar g x₀ α zStar k 2 := by
    have h0 := hσ gk
    dsimp only [P, Cbar, yinf, gk] at h0
    rw [dtacErrorVec_two, ← augSumAvg_dtacAugG_eq hC hτ]
    exact h0
  have htri := steinBlockNorm_add_le hP
    (augMulVec Cbar gk - (fun b ↦ yinf b • augSumAvg gk))
    (dg - (fun b ↦ yinf b • augSumAvg dg))
  dsimp only [P, Cbar, yinf, gk, xk] at htri hdg_stein
  linarith

end StepThree

/-! ### 6. Combined matrix small-gain step inequality (Lemma 5) -/

section CombinedSmallGainStep

private lemma pert_linear_bound (c₀ c₁ : ℝ) {α α_max M_x C_pert γ₁ xnorm err_sum : ℝ} {k : ℕ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hα0 : 0 ≤ α) (hα_le : α ≤ α_max)
    (hγ₁0 : 0 ≤ γ₁) (hx_nn : 0 ≤ xnorm) (herr_nn : 0 ≤ err_sum)
    (hx_bound : xnorm ≤ M_x * err_sum) (hC : (c₀ + α_max * c₁) * M_x ≤ C_pert) :
    ((c₀ + α * c₁) * γ₁ ^ k) * xnorm ≤ C_pert * γ₁ ^ k * err_sum := by
  by_cases he : err_sum = 0
  · rw [he, mul_zero] at hx_bound ⊢
    have hx0 : xnorm = 0 := le_antisymm hx_bound hx_nn
    simp [hx0]
  · have hM_nn : 0 ≤ M_x :=
      nonneg_of_mul_nonneg_left (hx_nn.trans hx_bound) (lt_of_le_of_ne herr_nn (Ne.symm he))
    have h1 : (c₀ + α * c₁) * M_x ≤ C_pert :=
      (mul_le_mul_of_nonneg_right (by nlinarith) hM_nn).trans hC
    calc ((c₀ + α * c₁) * γ₁ ^ k) * xnorm
        ≤ ((c₀ + α * c₁) * γ₁ ^ k) * (M_x * err_sum) :=
          mul_le_mul_of_nonneg_left hx_bound (by positivity)
      _ = ((c₀ + α * c₁) * M_x) * (γ₁ ^ k * err_sum) := by ring
      _ ≤ C_pert * (γ₁ ^ k * err_sum) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C_pert * γ₁ ^ k * err_sum := by ring

/-- **Combined matrix small-gain step inequality:** there exist `α_max > 0`, `γ₁ ∈ (0, 1)`, and
`C_pert > 0` such that for every step size `α ∈ (0, α_max)`, there exists an entrywise
nonnegative `3 × 3` gain matrix `G` with `Matrix.perronRoot G < 1` satisfying the componentwise
linear error recursion
`dtacErrorVec ... (k + 1) idx ≤ (G *ᵥ dtacErrorVec ... k) idx +`
`C_pert * γ₁ ^ k * (dtacErrorVec ... k 0 + dtacErrorVec ... k 1 + 1)`
for all `k : ℕ` and `idx : Fin 3`. -/
theorem exists_dtacError_gain_step {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hconv : ∀ i, StrongConvexOn Set.univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar) :
    ∃ α_max > 0, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_pert > 0,
      ∀ α ∈ Set.Ioo 0 α_max,
        ∃ G : Matrix (Fin 3) (Fin 3) ℝ,
          G.IsEntrywiseNonneg ∧ Matrix.perronRoot G < 1 ∧
          ∀ (k : ℕ) (idx : Fin 3),
            dtacErrorVec C τ τbar g x₀ α zStar (k + 1) idx ≤
              (G *ᵥ dtacErrorVec C τ τbar g x₀ α zStar k) idx +
                C_pert * γ₁ ^ k *
                  (dtacErrorVec C τ τbar g x₀ α zStar k 0 +
                    dtacErrorVec C τ τbar g x₀ α zStar k 1 + 1) := by
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_neZero n)
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  have hdiag : ∃ i : Fin n, 0 < delayBlock C τ 0 i i := ⟨i₀, hself i₀⟩
  obtain ⟨d, hd, hd_bds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  obtain ⟨σ, hσ_mem, _, hσ_contr⟩ :=
    steinBlockNorm_augConsensusMatrix_contraction hC hC_irr hτ hdiag
  obtain ⟨y₀, _, y_, hy'_pos, γ₁, hγ₁, T, hT_pos, hy_rates⟩ :=
    exists_dtacAugY_bounds_and_rates hC hC_irr hτ hself g x₀ 0
  let Nbar : ℝ := (n : ℝ)⁻¹
  let c' : ℝ := √((n : ℝ) * ((τbar : ℝ) + 1))
  let d' : ℝ := (n : ℝ) * d
  let ε' : ℝ := 2
  let κ' : ℝ := 2 * √((n : ℝ) * ((τbar : ℝ) + 1))
  let r_norm : ℝ := (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))
  let y' : ℝ := max y₀ 1
  have hy'_ge1 : 1 ≤ y' := le_max_right y₀ 1
  have hy'_pos' : 0 < y' := lt_of_lt_of_le zero_lt_one hy'_ge1
  have hc'_ge1 : 1 ≤ c' := (Real.sqrt_one).symm ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hNbar_pos : 0 < Nbar := inv_pos.mpr hn_pos
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have hd'_pos : 0 < d' := mul_pos hn_pos (by linarith)
  let α₃ := gainMatrixAlpha3 Nbar s c' d' ε' l y' y_ σ κ'
  have hα₃_pos : 0 < α₃ :=
    gainMatrixAlpha3_pos hNbar_pos hs hl hc'_pos hd'_pos (by norm_num) hy'_pos' hy'_pos hσ_mem.2
  let α_max := min α₃ (1 / l)
  have hα_max_pos : 0 < α_max := lt_min hα₃_pos (one_div_pos.mpr hl)
  let M_x : ℝ := max 1 (max (y' * c') ((y' * c') * ‖zStar‖))
  have hMx_ge1 : 1 ≤ M_x := le_max_left 1 _
  let B₁ := (0 + α_max * (l * y_ * T * r_norm)) * M_x
  let B₂ := (d * ε' * l * y_ * T * (2 * y_ * c') +
    α_max * (d * ε' * l * y_ * T * ((n : ℝ) * y' * l * y_ * r_norm))) * M_x
  let C_pert : ℝ := max B₁ B₂ + 1
  have hC_pert_pos : 0 < C_pert := by
    have h0 : 0 ≤ B₁ := by dsimp only [B₁]; positivity
    linarith [le_max_left B₁ B₂]
  refine ⟨α_max, hα_max_pos, γ₁, hγ₁, C_pert, hC_pert_pos, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα_lt_Nbar : α < min α₃ (1 / (Nbar * l)) := by
    refine lt_min (lt_of_lt_of_le hα.2 (min_le_left _ _))
      ((lt_of_lt_of_le hα.2 (min_le_right _ _)).trans_le ?_)
    exact one_div_le_one_div_of_le (mul_pos hNbar_pos hl)
      ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn_ge1) hl.le).trans_eq (one_mul l))
  obtain ⟨hGnn, _, hGρ⟩ := perronRoot_gainMatrixG_lt_one_of_pos hNbar_pos hσ_mem.1.le hσ_mem.2
    hs hsl hc'_pos hd'_pos (by norm_num) hy'_pos' hy'_pos (by positivity) hα0 hα_lt_Nbar
  let G := gainMatrixG σ α c' d' ε' l y' y_ (1 - α * Nbar * s) κ'
  refine ⟨G, hGnn, hGρ, fun k idx ↦ ?_⟩
  have hy_eq : ∀ t, dtacAugY (τbar := τbar) C τ g x₀ α t = dtacAugY (τbar := τbar) C τ g x₀ 0 t :=
    fun t ↦ by rw [dtacAugY_eq_pow_mulVec, dtacAugY_eq_pow_mulVec]
  have hy_inf_le : ∀ a, |dtacAugYInf C τ τbar a| ≤ y' := fun a ↦
    ((hy_rates k).2.1 a).trans (le_max_left y₀ 1)
  have hy_inv_k : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_ := fun i ↦ by
    rw [hy_eq k]; exact (hy_rates k).2.2.1 i
  have hy_inv_k1 : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ ≤ y_ := fun i ↦ by
    rw [hy_eq (k + 1)]; exact (hy_rates (k + 1)).2.2.1 i
  have hy_err_k : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k := fun i ↦ by
    rw [hy_eq k]; exact (hy_rates k).2.2.2.2.1 i
  have hy_diff_k : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ -
      (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹| ≤ 2 * y_ ^ 2 * T * γ₁ ^ k := fun i ↦ by
    rw [hy_eq (k + 1), hy_eq k]; exact (hy_rates k).2.2.2.2.2 i
  have hσ' : ∀ {m' : ℕ} (a : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m')),
      steinBlockNorm (augLyapunovMatrix C τ τbar)
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) a -
          fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) ≤
        σ * steinBlockNorm (augLyapunovMatrix C τ τbar)
          (a - fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) :=
    fun a ↦ hσ_contr hn_pos.ne' a
  let t := dtacErrorVec C τ τbar g x₀ α zStar k
  have ht0 : 0 ≤ t 0 := dtacErrorVec_nonneg _ _ _ _ _ _ _ _ 0
  have ht1 : 0 ≤ t 1 := dtacErrorVec_nonneg _ _ _ _ _ _ _ _ 1
  have hpert_nn : 0 ≤ C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by
    have := hγ₁.1.le; positivity
  have hx_bound : augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) ≤ M_x * (t 0 + t 1 + 1) := by
    have hx0 := augEuclidNorm_dtacAugX_le hC hC_irr hτ hdiag hy_inf_le g x₀ α zStar k
    have hM1 : y' * c' ≤ M_x := (le_max_left _ _).trans (le_max_right _ _)
    have hM2 : (y' * c') * ‖zStar‖ ≤ M_x := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  fin_cases idx
  · change dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 0 ≤
      (G *ᵥ t) 0 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
    have h0 := dtacError_coord0_le hC hC_irr hτ hdiag hσ' g x₀ hα0.le zStar k
    have hG0 : (G *ᵥ t) 0 = σ * t 0 + α * t 2 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    linarith
  · change dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 1 ≤
      (G *ᵥ t) 1 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
    have h1 := dtacError_coord1_le hC hC_irr hτ hdiag hs hsl hconv hsmooth hmin x₀ hα0
      (lt_of_lt_of_le hα.2 (min_le_right _ _)) hy'_pos hT_pos hγ₁.1.le k hy_inv_k hy_err_k
    have hG1 : (G *ᵥ t) 1 = (α * c' * l * y_) * t 0 + (1 - α * Nbar * s) * t 1 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    have hc1 : (α * 1 * l * y_) * t 0 ≤ (α * c' * l * y_) * t 0 := by
      nlinarith [show 0 ≤ α * l * y_ * t 0 by positivity]
    have hp1 := pert_linear_bound (k := k) 0 (l * y_ * T * r_norm) le_rfl (by positivity)
      hα0.le hα.2.le hγ₁.1.le (augEuclidNorm_nonneg _) (by linarith) hx_bound
      ((le_max_left B₁ B₂).trans (le_add_of_nonneg_right zero_le_one))
    rw [zero_add] at hp1; linarith
  · change dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 2 ≤
      (G *ᵥ t) 2 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
    have h2 := dtacError_coord2_le hC hC_irr hτ hdiag hσ' hd (fun w ↦ (hd_bds w).2)
      hl hsmooth hmin x₀ hα0.le hy'_ge1 hy'_pos hT_pos hγ₁.1.le k
      hy_inv_k hy_inv_k1 hy_err_k hy_diff_k
    have hG2 : (G *ᵥ t) 2 =
        (c' * d' * ε' * l * y_ * (κ' + α * l * y' * y_)) * t 0 +
          (α * d' * ε' * l ^ 2 * y' * y_) * t 1 +
          (σ + α * c' * d' * ε' * l * y_) * t 2 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    have hp2 := pert_linear_bound (k := k) (d * ε' * l * y_ * T * (2 * y_ * c'))
      (d * ε' * l * y_ * T * ((n : ℝ) * y' * l * y_ * r_norm)) (by positivity) (by positivity)
      hα0.le hα.2.le hγ₁.1.le (augEuclidNorm_nonneg _) (by linarith) hx_bound
      ((le_max_right B₁ B₂).trans (le_add_of_nonneg_right zero_le_one))
    have hp2' : (d * ε' * l * y_ * T * (α * (n : ℝ) * y' * l * y_ * r_norm + 2 * y_ * c') *
        γ₁ ^ k) * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) ≤
        C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by
      convert hp2 using 2; ring
    linarith

/-- **Lemma 5 (`\label{lem_ts}`, `\eqref{eq_lem5}`):** literal matrix small-gain recursion
`t_{k+1} ≤ G t_k + H_k s_k` pairing `dtacErrorVec`, `gainMatrixG`, `dtacPerturbMatrix`, and
`dtacPerturbVec` (with repaired `s_k = (‖x̂_k‖₂, 0, 0)`) on an admissible step-size interval
`(0, α_max)` where `G` is entrywise nonnegative with `Matrix.perronRoot G < 1`. -/
theorem exists_dtacError_lemma5_step {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hconv : ∀ i, StrongConvexOn Set.univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar) :
    ∃ α_max > 0, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ α ∈ Set.Ioo 0 α_max,
        ∃ G : Matrix (Fin 3) (Fin 3) ℝ, ∃ h10 > 0, ∃ h20 > 0,
          G.IsEntrywiseNonneg ∧ Matrix.perronRoot G < 1 ∧
          ∀ (k : ℕ) (idx : Fin 3),
            dtacErrorVec C τ τbar g x₀ α zStar (k + 1) idx ≤
              (G *ᵥ dtacErrorVec C τ τbar g x₀ α zStar k +
                dtacPerturbMatrix h10 h20 γ₁ k *ᵥ dtacPerturbVec C τ τbar g x₀ α k) idx := by
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_neZero n)
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  have hdiag : ∃ i : Fin n, 0 < delayBlock C τ 0 i i := ⟨i₀, hself i₀⟩
  obtain ⟨d, hd, hd_bds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  obtain ⟨σ, hσ_mem, _, hσ_contr⟩ :=
    steinBlockNorm_augConsensusMatrix_contraction hC hC_irr hτ hdiag
  obtain ⟨y₀, _, y_, hy'_pos, γ₁, hγ₁, T, hT_pos, hy_rates⟩ :=
    exists_dtacAugY_bounds_and_rates hC hC_irr hτ hself g x₀ 0
  let Nbar : ℝ := (n : ℝ)⁻¹
  let c' : ℝ := √((n : ℝ) * ((τbar : ℝ) + 1))
  let d' : ℝ := (n : ℝ) * d
  let ε' : ℝ := 2
  let κ' : ℝ := 2 * √((n : ℝ) * ((τbar : ℝ) + 1))
  let r_norm : ℝ := (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))
  let y' : ℝ := max y₀ 1
  have hy'_ge1 : 1 ≤ y' := le_max_right y₀ 1
  have hy'_pos' : 0 < y' := lt_of_lt_of_le zero_lt_one hy'_ge1
  have hc'_ge1 : 1 ≤ c' := (Real.sqrt_one).symm ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hNbar_pos : 0 < Nbar := inv_pos.mpr hn_pos
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  have hd'_pos : 0 < d' := mul_pos hn_pos (by linarith)
  let α₃ := gainMatrixAlpha3 Nbar s c' d' ε' l y' y_ σ κ'
  have hα₃_pos : 0 < α₃ :=
    gainMatrixAlpha3_pos hNbar_pos hs hl hc'_pos hd'_pos (by norm_num) hy'_pos' hy'_pos hσ_mem.2
  let α_max := min α₃ (1 / l)
  refine ⟨α_max, lt_min hα₃_pos (one_div_pos.mpr hl), γ₁, hγ₁, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα_lt_Nbar : α < min α₃ (1 / (Nbar * l)) := by
    refine lt_min (lt_of_lt_of_le hα.2 (min_le_left _ _))
      ((lt_of_lt_of_le hα.2 (min_le_right _ _)).trans_le ?_)
    exact one_div_le_one_div_of_le (mul_pos hNbar_pos hl)
      ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn_ge1) hl.le).trans_eq (one_mul l))
  obtain ⟨hGnn, _, hGρ⟩ := perronRoot_gainMatrixG_lt_one_of_pos hNbar_pos hσ_mem.1.le hσ_mem.2
    hs hsl hc'_pos hd'_pos (by norm_num) hy'_pos' hy'_pos (by positivity) hα0 hα_lt_Nbar
  let G := gainMatrixG σ α c' d' ε' l y' y_ (1 - α * Nbar * s) κ'
  let h10 := α * l * y_ * T * r_norm
  let h20 := d * ε' * l * y_ * T * (α * (n : ℝ) * y' * l * y_ * r_norm + 2 * y_ * c')
  have hh10 : 0 < h10 := by dsimp only [h10, r_norm]; positivity
  have hh20 : 0 < h20 := by
    have hd_pos : 0 < d := by linarith
    have hr_pos : 0 < r_norm := by dsimp only [r_norm]; positivity
    dsimp only [h20, ε']; positivity
  refine ⟨G, h10, hh10, h20, hh20, hGnn, hGρ, fun k idx ↦ ?_⟩
  have hy_eq : ∀ t, dtacAugY (τbar := τbar) C τ g x₀ α t = dtacAugY (τbar := τbar) C τ g x₀ 0 t :=
    fun t ↦ by rw [dtacAugY_eq_pow_mulVec, dtacAugY_eq_pow_mulVec]
  have hy_inv_k : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_ := fun i ↦ by
    rw [hy_eq k]; exact (hy_rates k).2.2.1 i
  have hy_inv_k1 : ∀ i, (dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ ≤ y_ := fun i ↦ by
    rw [hy_eq (k + 1)]; exact (hy_rates (k + 1)).2.2.1 i
  have hy_err_k : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k := fun i ↦ by
    rw [hy_eq k]; exact (hy_rates k).2.2.2.2.1 i
  have hy_diff_k : ∀ i, |(dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) (0, i))⁻¹ -
      (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹| ≤ 2 * y_ ^ 2 * T * γ₁ ^ k := fun i ↦ by
    rw [hy_eq (k + 1), hy_eq k]; exact (hy_rates k).2.2.2.2.2 i
  have hσ' : ∀ {m' : ℕ} (a : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m')),
      steinBlockNorm (augLyapunovMatrix C τ τbar)
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) a -
          fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) ≤
        σ * steinBlockNorm (augLyapunovMatrix C τ τbar)
          (a - fun b ↦ dtacAugYInf C τ τbar b • augSumAvg a) :=
    fun a ↦ hσ_contr hn_pos.ne' a
  let t := dtacErrorVec C τ τbar g x₀ α zStar k
  have ht0 : 0 ≤ t 0 := dtacErrorVec_nonneg _ _ _ _ _ _ _ _ 0
  rw [Pi.add_apply, dtacPerturbMatrix_mulVec_dtacPerturbVec]
  fin_cases idx
  · have h0 := dtacError_coord0_le hC hC_irr hτ hdiag hσ' g x₀ hα0.le zStar k
    have hG0 : (G *ᵥ t) 0 = σ * t 0 + α * t 2 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    simpa [t, hG0] using h0
  · have h1 := dtacError_coord1_le hC hC_irr hτ hdiag hs hsl hconv hsmooth hmin x₀ hα0
      (lt_of_lt_of_le hα.2 (min_le_right _ _)) hy'_pos hT_pos hγ₁.1.le k hy_inv_k hy_err_k
    have hG1 : (G *ᵥ t) 1 = (α * c' * l * y_) * t 0 + (1 - α * Nbar * s) * t 1 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    have hc1 : (α * 1 * l * y_) * t 0 ≤ (α * c' * l * y_) * t 0 := by
      nlinarith [show 0 ≤ α * l * y_ * t 0 by positivity]
    change dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 1 ≤
      (G *ᵥ t) 1 + (h10 * γ₁ ^ k) * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)
    dsimp only [h10, r_norm, t] at hG1 hc1 ⊢
    linarith
  · have h2 := dtacError_coord2_le hC hC_irr hτ hdiag hσ' hd (fun w ↦ (hd_bds w).2)
      hl hsmooth hmin x₀ hα0.le hy'_ge1 hy'_pos hT_pos hγ₁.1.le k
      hy_inv_k hy_inv_k1 hy_err_k hy_diff_k
    have hG2 : (G *ᵥ t) 2 =
        (c' * d' * ε' * l * y_ * (κ' + α * l * y' * y_)) * t 0 +
          (α * d' * ε' * l ^ 2 * y' * y_) * t 1 +
          (σ + α * c' * d' * ε' * l * y_) * t 2 := by
      simp [G, gainMatrixG_apply, mulVec, dotProduct, Fin.sum_univ_three]
    change dtacErrorVec C τ τbar g x₀ α zStar (k + 1) 2 ≤
      (G *ᵥ t) 2 + (h20 * γ₁ ^ k) * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)
    dsimp only [h20, r_norm, c', d', ε', κ', t] at hG2 ⊢
    linarith

end CombinedSmallGainStep

end

end

end Papers.arxiv_2510_02889
