module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Papers.arxiv_2505_15025.SmoothedAlgorithms

/-!
# Armijo Line Search, Monotone Convergence, and Algorithm Errata

Formalizes Section 3.2 (`\label{prop_convergence}`) and Appendix C (proof of `prop_convergence`)
of *Inverse Optimization via Learning Feasible Regions* (`arXiv:2505.15025v1`) under standard Lean
axioms:

1. **Armijo backtracking termination**: `exists_armijo_step_of_hasGradientAt` proves strict Armijo
   decrease along `-G` whenever `HasGradientAt L G A` and `G ≠ 0`.
2. **Empirical monotone convergence (`\label{prop_convergence}`)**:
   `alg_empirical_monotone_convergent`, `ermPredLoss_coordinate_monotone_convergent`,
   `ermSuboptLossWith_coordinate_monotone_convergent`, and
   `smoothedPred_coordinate_monotone_convergent` establish antitone convergence to a finite
   nonnegative limit for alternating coordinate updates on empirical training risk (and on fixed
   penalty weights for smoothed risk).
3. **Convergence counterexamples**: `erratum_prop_convergence_pointwise_disproof` constructs an
   explicit `N = 8` counterexample under full `(b₀, b₁)` minimization and joint `(A₀, A₁)` Armijo
   gradient updates refuting universal pointwise monotonicity `∀ (x, s), ℓ_{θ^t}(x, s) ≥
   ℓ_{θ^{t+1}}(x, s)`, while `erratum_alg2_adaptive_eps_nonmonotone` shows that doubling
   `(ε₁, ε₂) = (1, 1) → (2, 2)` via `algSmoothPenaltyStep` strictly increases
   `smoothedPredOptVal`.

## Main declarations

- `Papers.«arxiv-2505.15025».exists_armijo_step_of_hasGradientAt`,
  `Papers.«arxiv-2505.15025».alg_empirical_monotone_convergent`,
  `Papers.«arxiv-2505.15025».ermPredLoss_coordinate_monotone_convergent`,
  `Papers.«arxiv-2505.15025».ermSuboptLossWith_coordinate_monotone_convergent`,
  `Papers.«arxiv-2505.15025».smoothedPred_coordinate_monotone_convergent`,
  `Papers.«arxiv-2505.15025».erratum_prop_convergence_pointwise_disproof`,
  `Papers.«arxiv-2505.15025».erratum_alg2_adaptive_eps_nonmonotone`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`:
- Section 3.2 (lines 516--520, `\label{prop_convergence}`) and Appendix C (lines 815--820):
  `exists_armijo_step_of_hasGradientAt`, `alg_empirical_monotone_convergent`,
  `ermPredLoss_coordinate_monotone_convergent`,
  `ermSuboptLossWith_coordinate_monotone_convergent`,
  `smoothedPred_coordinate_monotone_convergent`, `erratum_prop_convergence_pointwise_disproof`,
  `erratum_alg2_adaptive_eps_nonmonotone`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

/-! ### Armijo Backtracking Termination, Empirical Convergence, and Errata -/

section ConvergenceAndErrata

/-- **Armijo backtracking termination along negative gradient**: if `L : E → ℝ` has nonzero
gradient `G ≠ 0` at `A`, `0 < β < 1`, and `σ < 1`, then there exists a backtracking exponent `ℓ`
giving strict decrease `L (A - (β ^ ℓ) • G) ≤ L A - σ * β ^ ℓ * ‖G‖²`. -/
theorem exists_armijo_step_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {A G : E}
    (hgrad : HasGradientAt L G A) (hG : G ≠ 0) {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hσ : σ < 1) :
    ∃ ℓ : ℕ, L (A + (β ^ ℓ) • (-G)) ≤ L A + σ * (β ^ ℓ) * (-‖G‖ ^ 2) := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ L (A + t • (-G))) (-‖G‖ ^ 2) (Ici 0) 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ L (A + t • (-G))) (inner ℝ G (-G)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ A + t • (-G)) (-G) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-G)).const_add A
      have hgrad' : HasFDerivAt L (InnerProductSpace.toDual ℝ E G) (A + (0 : ℝ) • (-G)) := by
        simpa using hgrad.hasFDerivAt
      have heq_val : ((InnerProductSpace.toDual ℝ E G).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (-G))) 1 = inner ℝ G (-G) := by
        simp [InnerProductSpace.toDual_apply_apply]
      rw [← heq_val]; exact (hgrad'.comp (0 : ℝ) hlin.hasFDerivAt).hasDerivAt
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hcomp
    exact hcomp.hasDerivWithinAt
  have hneg : -‖G‖ ^ 2 < 0 := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hG)]
  simpa using Optimization.exists_armijo_backtrack_of_hasDerivWithinAt hline hneg hσ hβ0 hβ1

/-- Monotone convergence of alternating coordinate updates on a nonnegative objective: if
`L (A^t, b^t) ≥ 0` is nonincreasing on every `A`-update and every `b`-update, then
`t ↦ L (A^t, b^t)` is antitone and converges to a finite limit `L* ≥ 0`. -/
theorem alg_empirical_monotone_convergent {Θ_A Θ_b : Type*} (L : Θ_A → Θ_b → ℝ)
    (Aseq : ℕ → Θ_A) (bseq : ℕ → Θ_b) (hnn : ∀ a b, 0 ≤ L a b)
    (hA : ∀ t : ℕ, L (Aseq (t + 1)) (bseq t) ≤ L (Aseq t) (bseq t))
    (hb : ∀ t : ℕ, L (Aseq (t + 1)) (bseq (t + 1)) ≤ L (Aseq (t + 1)) (bseq t)) :
    Antitone (fun t ↦ L (Aseq t) (bseq t)) ∧
      ∃ Lstar : ℝ, 0 ≤ Lstar ∧ Tendsto (fun t ↦ L (Aseq t) (bseq t)) atTop (𝓝 Lstar) := by
  have hanti : Antitone (fun t ↦ L (Aseq t) (bseq t)) :=
    antitone_nat_of_succ_le fun t ↦ (hb t).trans (hA t)
  refine ⟨hanti, iInf (fun t ↦ L (Aseq t) (bseq t)), le_ciInf fun t ↦ hnn (Aseq t) (bseq t),
    tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨t, h⟩ ↦ h ▸ hnn (Aseq t) (bseq t)⟩⟩

private lemma toReal_nonneg_of_nonneg {u : EReal} (hu : 0 ≤ u) : 0 ≤ u.toReal := by
  cases u with
  | bot => exact absurd hu (by decide)
  | top => simp
  | coe r => simpa using EReal.coe_nonneg.mp hu

private lemma toReal_le_toReal_of_nonneg_of_lt_top {u v : EReal}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < ⊤) : u.toReal ≤ v.toReal := by
  cases u with
  | bot => exact absurd hu (by decide)
  | top => exact absurd (huv.trans_lt hv) (lt_irrefl _)
  | coe r =>
    cases v with
    | bot => exact absurd (hu.trans huv) (by decide)
    | top => exact absurd hv (lt_irrefl _)
    | coe s => simpa using EReal.coe_le_coe_iff.mp huv

private lemma ereal_seq_antitone_convergent (f : ℕ → EReal)
    (hnn : ∀ t, 0 ≤ f t) (hfin0 : f 0 < ⊤) (hstep : ∀ t, f (t + 1) ≤ f t) :
    (∀ t : ℕ, f t < ⊤) ∧ Antitone (fun t ↦ (f t).toReal) ∧
      ∃ Lstar : ℝ, 0 ≤ Lstar ∧ Tendsto (fun t ↦ (f t).toReal) atTop (𝓝 Lstar) := by
  have hfin : ∀ t : ℕ, f t < ⊤ := fun t ↦ by
    induction t with
    | zero => exact hfin0
    | succ t ih => exact (hstep t).trans_lt ih
  have hanti : Antitone (fun t ↦ (f t).toReal) := antitone_nat_of_succ_le fun t ↦
    toReal_le_toReal_of_nonneg_of_lt_top (hnn _) (hstep t) (hfin t)
  exact ⟨hfin, hanti, iInf (fun t ↦ (f t).toReal),
    le_ciInf fun t ↦ toReal_nonneg_of_nonneg (hnn t),
    tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ toReal_nonneg_of_nonneg (hnn t)⟩⟩

private lemma conicPredLoss_nonneg {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ conicPredLoss A b c Z x := by
  rw [conicPredLoss_def]; refine le_sInf fun _ ⟨γ, _, h⟩ ↦ h ▸ EReal.coe_nonneg.mpr (norm_nonneg γ)

private lemma ermPredLoss_nonneg {n p K N : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    0 ≤ ermPredLoss A0 A1 b0 b1 c Z xData sData :=
  EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (Finset.sum_nonneg fun _ _ ↦ conicPredLoss_nonneg _ _ _ _ _)

private lemma ermSuboptLossWith_nonneg {n p K N : ℕ} {pairNorm : ℝ × ℝ → ℝ}
    (hpnn : ∀ q, 0 ≤ pairNorm q) (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    0 ≤ ermSuboptLossWith pairNorm A0 A1 b0 b1 c Z xData sData :=
  EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))
    (Finset.sum_nonneg fun _ _ ↦ le_sInf fun _ ⟨q, _, hq⟩ ↦ hq ▸ EReal.coe_nonneg.mpr (hpnn q))

/-- Coordinate-descent convergence for `ermPredLoss`: if `(Aseq 0, bseq 0)` has finite empirical
predictability risk (`< ⊤`) and each `A`-step and `b`-step is nonincreasing in `EReal`, then every
iterate remains finite and `(ermPredLoss ...).toReal` is antitone and converges to `Lstar ≥ 0`. -/
theorem ermPredLoss_coordinate_monotone_convergent {n p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (Aseq : ℕ → Matrix (Fin n) (Fin p) ℝ × (Fin K → Matrix (Fin n) (Fin p) ℝ))
    (bseq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)))
    (hfin0 : ermPredLoss (Aseq 0).1 (Aseq 0).2 (bseq 0).1 (bseq 0).2 c Z xData sData < ⊤)
    (hA : ∀ t : ℕ,
      ermPredLoss (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2 c Z xData sData ≤
        ermPredLoss (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData)
    (hb : ∀ t : ℕ,
      ermPredLoss (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq (t + 1)).1 (bseq (t + 1)).2
          c Z xData sData ≤
        ermPredLoss (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2 c Z xData sData) :
    (∀ t : ℕ, ermPredLoss (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData < ⊤) ∧
    Antitone (fun t ↦
      (ermPredLoss (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData).toReal) ∧
    ∃ Lstar : ℝ, 0 ≤ Lstar ∧ Tendsto (fun t ↦
      (ermPredLoss (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData).toReal)
      atTop (𝓝 Lstar) :=
  ereal_seq_antitone_convergent
    (fun t ↦ ermPredLoss (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData)
    (fun _ ↦ ermPredLoss_nonneg _ _ _ _ c Z xData sData) hfin0 fun t ↦ (hb t).trans (hA t)

/-- Coordinate-descent convergence for `ermSuboptLossWith`: for nonnegative `pairNorm`, if
`(Aseq 0, bseq 0)` has finite empirical suboptimality risk (`< ⊤`) and each `A`-step and `b`-step
is nonincreasing in `EReal`, then every iterate remains finite and `(ermSuboptLossWith ...).toReal`
is antitone and converges to `Lstar ≥ 0`. -/
theorem ermSuboptLossWith_coordinate_monotone_convergent {n p K N : ℕ}
    {pairNorm : ℝ × ℝ → ℝ} (hpnn : ∀ q, 0 ≤ pairNorm q)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (Aseq : ℕ → Matrix (Fin n) (Fin p) ℝ × (Fin K → Matrix (Fin n) (Fin p) ℝ))
    (bseq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)))
    (hfin0 :
      ermSuboptLossWith pairNorm (Aseq 0).1 (Aseq 0).2 (bseq 0).1 (bseq 0).2 c Z xData sData < ⊤)
    (hA : ∀ t : ℕ,
      ermSuboptLossWith pairNorm (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2
          c Z xData sData ≤
        ermSuboptLossWith pairNorm (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData)
    (hb : ∀ t : ℕ,
      ermSuboptLossWith pairNorm (Aseq (t + 1)).1 (Aseq (t + 1)).2
          (bseq (t + 1)).1 (bseq (t + 1)).2 c Z xData sData ≤
        ermSuboptLossWith pairNorm (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2
          c Z xData sData) :
    (∀ t : ℕ,
      ermSuboptLossWith pairNorm (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData < ⊤) ∧
    Antitone (fun t ↦
      (ermSuboptLossWith pairNorm (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2
        c Z xData sData).toReal) ∧
    ∃ Lstar : ℝ, 0 ≤ Lstar ∧ Tendsto (fun t ↦
      (ermSuboptLossWith pairNorm (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2
        c Z xData sData).toReal) atTop (𝓝 Lstar) :=
  ereal_seq_antitone_convergent
    (fun t ↦ ermSuboptLossWith pairNorm (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 c Z xData sData)
    (fun _ ↦ ermSuboptLossWith_nonneg hpnn _ _ _ _ c Z xData sData) hfin0
    fun t ↦ (hb t).trans (hA t)

/-- Coordinate-descent convergence for `smoothedPredEmpiricalObj` when the nonnegative penalty
weights `(eps1, eps2)` (`0 ≤ eps1`, `0 ≤ eps2`) are held fixed across iterations. -/
theorem smoothedPred_coordinate_monotone_convergent {n l p K N : ℕ}
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    {eps1 eps2 : ℝ} (heps1 : 0 ≤ eps1) (heps2 : 0 ≤ eps2)
    (Aseq : ℕ → Matrix (Fin n) (Fin p) ℝ × (Fin K → Matrix (Fin n) (Fin p) ℝ))
    (bseq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)))
    (hfin0 : smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
      (Aseq 0).1 (Aseq 0).2 (bseq 0).1 (bseq 0).2 < ⊤)
    (hA : ∀ t : ℕ,
      smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
          (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2 ≤
        smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
          (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2)
    (hb : ∀ t : ℕ,
      smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
          (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq (t + 1)).1 (bseq (t + 1)).2 ≤
        smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
          (Aseq (t + 1)).1 (Aseq (t + 1)).2 (bseq t).1 (bseq t).2) :
    (∀ t : ℕ, smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
        (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2 < ⊤) ∧
    Antitone (fun t ↦ (smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
        (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2).toReal) ∧
    ∃ Lstar : ℝ, 0 ≤ Lstar ∧ Tendsto (fun t ↦
      (smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
        (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2).toReal) atTop (𝓝 Lstar) :=
  ereal_seq_antitone_convergent
    (fun t ↦ smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2
      (Aseq t).1 (Aseq t).2 (bseq t).1 (bseq t).2)
    (fun _ ↦ (smoothedPredOptVal_nonneg H h Kcone c xData sData heps1 heps2).trans
      (smoothedPredOptVal_le_smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2 _ _ _ _))
    hfin0 fun t ↦ (hb t).trans (hA t)

private lemma unitInterval_conicPredLoss {m w : ℝ} (hm : 0 < m) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let H : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let Z : Set (EuclideanSpace ℝ (Fin 1)) :=
      conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin 2))
    (0 < w →
      conicPredLoss (!![m]) (!₂[v]) (!₂[w]) Z x = ((|v - x.ofLp 0| : ℝ) : EReal)) ∧
    (w < 0 →
      conicPredLoss (!![m]) (!₂[v]) (!₂[w]) Z x = ((|m + v - x.ofLp 0| : ℝ) : EReal)) := by
  intro H h Z
  have hZ_eq : Z = {z : EuclideanSpace ℝ (Fin 1) | 0 ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ 1} := by
    ext z
    simp only [Z, mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff,
      Fin.forall_fin_two, WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply]
    simp [H, h]
  have hZ_ne : Z.Nonempty := ⟨0, by rw [hZ_eq]; simp⟩
  have hZ_comp : IsCompact Z := by
    rw [show Z = (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ⁻¹' Set.Icc 0 1 by
      ext z; rw [hZ_eq]; rfl]
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0))
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz ↦ ?_⟩)
    simp only [Set.mem_preimage, Set.mem_Icc] at hz
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hz.1]
    exact hz.2
  let bVec : EuclideanSpace ℝ (Fin 1) := !₂[v]
  let cVec : EuclideanSpace ℝ (Fin 1) := !₂[w]
  have himg_cl : IsClosed ((fun z ↦ matMulCLM (!![m]) z + bVec) '' Z) :=
    (hZ_comp.image ((matMulCLM (!![m])).continuous.add continuous_const)).isClosed
  have hpt (y_opt z_opt : EuclideanSpace ℝ (Fin 1)) (hz_opt : z_opt ∈ Z)
      (hy_eq : y_opt = matMulCLM (!![m]) z_opt + bVec)
      (hopt_all : ∀ z ∈ Z, inner ℝ cVec y_opt ≤ inner ℝ cVec (matMulCLM (!![m]) z + bVec))
      (huniq_opt : ∀ z ∈ Z,
        inner ℝ cVec (matMulCLM (!![m]) z + bVec) ≤ inner ℝ cVec y_opt →
        matMulCLM (!![m]) z + bVec = y_opt) :
      conicPredLoss (!![m]) bVec cVec Z x = (‖y_opt - x‖ : EReal) := by
    have hfeas_set : {γ : EuclideanSpace ℝ (Fin 1) |
        conicConstraint (!![m]) bVec Z (x + γ) ≤ 0 ∧
        linearSubopt cVec (!![m]) bVec Z (x + γ) ≤ 0} = {y_opt - x} := by
      ext γ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun hγ ↦ hγ ▸ ⟨(conicConstraint_le_zero_iff hZ_ne hZ_comp).mpr
        ⟨z_opt, hz_opt, by rw [hy_eq]; abel⟩, ?_⟩⟩
      · obtain ⟨z, hz, hxy⟩ := (conicConstraint_le_zero_iff hZ_ne hZ_comp).mp hc
        change linearSubopt cVec (!![m]) bVec Z (x + γ) ≤ ((0 : ℝ) : EReal) at hs
        have hle := (linearSubopt_le_iff_of_isClosed hZ_ne himg_cl).mp hs z_opt hz_opt
        rw [sub_zero, hxy, ← hy_eq] at hle
        exact eq_sub_of_add_eq' (hxy ▸ huniq_opt z hz hle)
      · change linearSubopt cVec (!![m]) bVec Z (x + (y_opt - x)) ≤ ((0 : ℝ) : EReal)
        rw [linearSubopt_le_iff_of_isClosed hZ_ne himg_cl]
        intro z hz; rw [show x + (y_opt - x) = y_opt by abel, sub_zero]; exact hopt_all z hz
    rw [conicPredLoss_def, hfeas_set, Set.image_singleton, sInf_singleton]
  have hn_val (y₀ : ℝ) : ‖(!₂[y₀] : EuclideanSpace ℝ (Fin 1)) - x‖ = |y₀ - x.ofLp 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hmul_val (z : EuclideanSpace ℝ (Fin 1)) :
      (matMulCLM (!![m]) z + bVec).ofLp 0 = m * z.ofLp 0 + v := by simp [bVec, dotProduct]
  have hin1 (u₁ u₂ : EuclideanSpace ℝ (Fin 1)) : inner ℝ u₁ u₂ = u₂.ofLp 0 * u₁.ofLp 0 := by
    simp [inner_eq_dotProduct, dotProduct, mul_comm]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hp := hpt bVec 0 (by rw [hZ_eq]; simp) (by ext i; fin_cases i; simp)
      (fun z hz ↦ by
        rw [hZ_eq] at hz; rw [hin1, hin1, hmul_val]
        simp only [bVec, cVec, Matrix.cons_val_fin_one]
        nlinarith [hz.1, mul_pos hm hw])
      (fun z hz hle ↦ by
        rw [hZ_eq] at hz; rw [hin1, hin1, hmul_val] at hle
        simp only [bVec, cVec, Matrix.cons_val_fin_one] at hle
        have hz0 : z.ofLp 0 = 0 := by nlinarith [hz.1, mul_pos hm hw]
        ext i; fin_cases i; change (matMulCLM (!![m]) z + bVec).ofLp 0 = _
        rw [hmul_val, hz0]; simp [bVec])
    rw [hp, hn_val]
  · have hp := hpt (!₂[m + v]) (!₂[1]) (by rw [hZ_eq]; simp) (by ext i; fin_cases i; simp [bVec])
      (fun z hz ↦ by
        rw [hZ_eq] at hz; rw [hin1, hin1, hmul_val]
        simp only [cVec, Matrix.cons_val_fin_one]
        nlinarith [hz.2, mul_neg_of_pos_of_neg hm hw])
      (fun z hz hle ↦ by
        rw [hZ_eq] at hz; rw [hin1, hin1, hmul_val] at hle
        simp only [cVec, Matrix.cons_val_fin_one] at hle
        have hz1 : z.ofLp 0 = 1 := by nlinarith [hz.2, mul_neg_of_pos_of_neg hm hw]
        ext i; fin_cases i; change (matMulCLM (!![m]) z + bVec).ofLp 0 = _
        rw [hmul_val, hz1]; simp)
    rw [hp, hn_val]

/-- Full-parameter counterexample refuting universal pointwise monotonicity
`∀ (x, s), ℓ_{θ^t}(x, s) ≥ ℓ_{θ^{t+1}}(x, s)` under alternating coordinate minimization over all
`(b₀, b₁)` and joint Armijo gradient updates on both `(A₀, A₁)`: on `n = 1, p = 1, K = 1`,
`Z = [0, 1]`, `c = id`, and `N = 8` samples (`4` at `(x, s) = (0, 1)`, `3` at `(0, 2)`, and `1`
at `(3, -1)`), `(b₀, b₁) = (0, 0)` is the unique global `(b₀, b₁)`-minimizer for every `(a₀, a₁)`
with `|a₀ - 2| < 1/2` and `|a₁| < 1/2`, achieving `L(a₀, a₁, 0, 0) = (3 - a₀ + a₁) / 8`. At
`(a₀, a₁) = (2, 0)`, `algVanillaStepA0 (1/8)` and `algVanillaStepA1 (1/8)` produce
`(17/8, -1/8)`, satisfying joint Armijo decrease (`1/8 → 3/32`) for every `σ ≤ 1` while `(0, 0)`
remains the unique global `(b₀, b₁)`-minimizer, yet at `(xEval, sEval) = (2, -1)` the pointwise
predictability loss strictly increases from `0` to `1/4`. -/
theorem erratum_prop_convergence_pointwise_disproof :
    let H : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let Kcone := ProperCone.nonnegOrthant (Fin 2)
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := conicPrimitiveSet H h Kcone
    let sData : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
      ![!₂[1], !₂[1], !₂[1], !₂[1], !₂[2], !₂[2], !₂[2], !₂[-1]]
    let xData : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
      ![!₂[0], !₂[0], !₂[0], !₂[0], !₂[0], !₂[0], !₂[0], !₂[3]]
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let aMat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun a0 ↦ !![a0]
    let a1Map : ℝ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun a1 _ ↦ !![a1]
    let L : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun a0 a1 b0 b1 ↦ (ermPredLoss (aMat a0) (a1Map a1) b0 b1 c Z xData sData).toReal
    let beta : Fin 8 → EuclideanSpace ℝ (Fin 1) := Function.update 0 7 (!₂[1])
    let z : Fin 8 → EuclideanSpace ℝ (Fin 1) := Function.update 0 7 (!₂[1])
    let mu : Fin 8 → EuclideanSpace ℝ (Fin 1) := 0
    let xEval : EuclideanSpace ℝ (Fin 1) := !₂[2]
    let sEval : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    (∀ a0 a1 : ℝ, |a0 - 2| < 1 / 2 → |a1| < 1 / 2 →
      L a0 a1 0 0 = (3 - a0 + a1) / 8 ∧
      ∀ (b0 : EuclideanSpace ℝ (Fin 1)) (b1 : Fin 1 → EuclideanSpace ℝ (Fin 1)),
        L a0 a1 0 0 ≤ L a0 a1 b0 b1 ∧ (L a0 a1 b0 b1 = L a0 a1 0 0 ↔ b0 = 0 ∧ b1 = 0)) ∧
    (HasDerivAt (fun a0 ↦ L a0 0 0 0) (-1 / 8) 2 ∧
      HasDerivAt (fun a1 ↦ L 2 a1 0 0) (1 / 8) 0 ∧
      algVanillaStepA0 (1 / 8) c sData beta z mu (aMat 2) = aMat (17 / 8) ∧
      algVanillaStepA1 (1 / 8) c sData beta z mu (a1Map 0) = a1Map (-1 / 8) ∧
      |(17 / 8 : ℝ) - 2| < 1 / 2 ∧ |(-1 / 8 : ℝ)| < 1 / 2 ∧
      ∀ σ : ℝ, σ ≤ 1 →
        L (17 / 8) (-1 / 8) 0 0 ≤
          L 2 0 0 0 + σ * 1 * (-((-1 / 8 : ℝ) ^ 2 + (1 / 8 : ℝ) ^ 2))) ∧
    (conicPredLoss (affineMatrixParam (aMat 2) (a1Map 0) sEval) (affineVecParam 0 0 sEval)
        (c sEval) Z xEval = 0 ∧
      conicPredLoss (affineMatrixParam (aMat (17 / 8)) (a1Map (-1 / 8)) sEval)
        (affineVecParam 0 0 sEval) (c sEval) Z xEval = ((1 / 4 : ℝ) : EReal) ∧
      conicPredLoss (affineMatrixParam (aMat 2) (a1Map 0) sEval) (affineVecParam 0 0 sEval)
        (c sEval) Z xEval <
      conicPredLoss (affineMatrixParam (aMat (17 / 8)) (a1Map (-1 / 8)) sEval)
        (affineVecParam 0 0 sEval) (c sEval) Z xEval) := by
  intro H h Kcone Z sData xData c aMat a1Map L beta z mu xEval sEval
  have hA (a0 a1 s₀ : ℝ) :
      affineMatrixParam (aMat a0) (a1Map a1) (!₂[s₀]) = !![a0 + s₀ * a1] := by
    ext i j; fin_cases i; fin_cases j; simp [aMat, a1Map]
  have hb (b0 : EuclideanSpace ℝ (Fin 1)) (b1 : Fin 1 → EuclideanSpace ℝ (Fin 1)) (s₀ : ℝ) :
      affineVecParam b0 b1 (!₂[s₀]) = !₂[b0.ofLp 0 + s₀ * (b1 0).ofLp 0] := by
    ext i; fin_cases i; simp [affineVecParam_def]
  have hL_eval {a0 a1 : ℝ} (ha0 : |a0 - 2| < 1 / 2) (ha1 : |a1| < 1 / 2)
      (b0 : EuclideanSpace ℝ (Fin 1)) (b1 : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
      L a0 a1 b0 b1 =
        (4 * |b0.ofLp 0 + (b1 0).ofLp 0| + 3 * |b0.ofLp 0 + 2 * (b1 0).ofLp 0| +
          |(a0 - a1) + (b0.ofLp 0 - (b1 0).ofLp 0) - 3|) / 8 := by
    have hm1 : 0 < a0 + 1 * a1 := by linarith [(abs_lt.mp ha0).1, (abs_lt.mp ha1).1]
    have hm2 : 0 < a0 + 2 * a1 := by linarith [(abs_lt.mp ha0).1, (abs_lt.mp ha1).1]
    have hm3 : 0 < a0 + (-1) * a1 := by linarith [(abs_lt.mp ha0).1, (abs_lt.mp ha1).2]
    have hl1 := (unitInterval_conicPredLoss hm1 (b0.ofLp 0 + 1 * (b1 0).ofLp 0) (!₂[0])).1
      (by norm_num : (0 : ℝ) < 1)
    have hl2 := (unitInterval_conicPredLoss hm2 (b0.ofLp 0 + 2 * (b1 0).ofLp 0) (!₂[0])).1
      (by norm_num : (0 : ℝ) < 2)
    have hl3 := (unitInterval_conicPredLoss hm3 (b0.ofLp 0 + (-1) * (b1 0).ofLp 0) (!₂[3])).2
      (by norm_num : (-1 : ℝ) < 0)
    have h8 : (((8 : ℕ) : ℝ) : EReal)⁻¹ = ((1 / 8 : ℝ) : EReal) := by
      rw [← EReal.coe_inv, EReal.coe_eq_coe_iff]; norm_num
    let term : Fin 8 → EReal := fun i ↦
      conicPredLoss (affineMatrixParam (aMat a0) (a1Map a1) (sData i))
        (affineVecParam b0 b1 (sData i)) (c (sData i)) Z (xData i)
    have ht0 : term 0 = ((|b0.ofLp 0 + 1 * (b1 0).ofLp 0 - 0| : ℝ) : EReal) := by
      dsimp [term, sData, xData, c]; rw [hA, hb]; exact hl1
    have ht4 : term 4 = ((|b0.ofLp 0 + 2 * (b1 0).ofLp 0 - 0| : ℝ) : EReal) := by
      dsimp [term, sData, xData, c]; rw [hA, hb]; exact hl2
    have ht7 : term 7 =
        ((|(a0 + (-1) * a1) + (b0.ofLp 0 + (-1) * (b1 0).ofLp 0) - 3| : ℝ) : EReal) := by
      dsimp [term, sData, xData, c]; rw [hA, hb]; exact hl3
    have hsum : ∑ i : Fin 8, term i =
        term 0 + term 0 + term 0 + term 0 + term 4 + term 4 + term 4 + term 7 := by
      rw [Fin.sum_univ_eight]; rfl
    change (((((8 : ℕ) : ℝ) : EReal)⁻¹) * ∑ i : Fin 8, term i).toReal = _
    rw [hsum, ht0, ht4, ht7, h8]
    simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.toReal_coe]
    rw [show b0.ofLp 0 + 1 * (b1 0).ofLp 0 - 0 = b0.ofLp 0 + (b1 0).ofLp 0 by ring,
      show b0.ofLp 0 + 2 * (b1 0).ofLp 0 - 0 = b0.ofLp 0 + 2 * (b1 0).ofLp 0 by ring,
      show (a0 + (-1) * a1) + (b0.ofLp 0 + (-1) * (b1 0).ofLp 0) - 3 =
        (a0 - a1) + (b0.ofLp 0 - (b1 0).ofLp 0) - 3 by ring]
    ring
  have hL00 {a0 a1 : ℝ} (ha0 : |a0 - 2| < 1 / 2) (ha1 : |a1| < 1 / 2) :
      L a0 a1 0 0 = (3 - a0 + a1) / 8 := by
    rw [hL_eval ha0 ha1 0 0]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero, sub_zero, abs_zero]
    rw [abs_of_nonpos (by linarith [(abs_lt.mp ha0).2, (abs_lt.mp ha1).1])]; ring
  refine ⟨fun a0 a1 ha0 ha1 ↦ ⟨hL00 ha0 ha1, fun b0 b1 ↦ ?_⟩,
    ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, fun σ hσ ↦ ?_⟩, ?_⟩
  · let u₁ : ℝ := b0.ofLp 0 + (b1 0).ofLp 0
    let u₂ : ℝ := b0.ofLp 0 + 2 * (b1 0).ofLp 0
    let u₃ : ℝ := (a0 - a1) + (b0.ofLp 0 - (b1 0).ofLp 0) - 3
    have hid : 3 * u₁ - 2 * u₂ - u₃ = 3 - a0 + a1 := by dsimp [u₁, u₂, u₃]; ring
    have hlow : (3 - a0 + a1) + |u₁| + |u₂| ≤ 4 * |u₁| + 3 * |u₂| + |u₃| := by
      linarith [le_abs_self u₁, neg_le_abs u₂, neg_le_abs u₃]
    rw [hL00 ha0 ha1, hL_eval ha0 ha1 b0 b1]
    change (3 - a0 + a1) / 8 ≤ (4 * |u₁| + 3 * |u₂| + |u₃|) / 8 ∧
      ((4 * |u₁| + 3 * |u₂| + |u₃|) / 8 = (3 - a0 + a1) / 8 ↔ b0 = 0 ∧ b1 = 0)
    refine ⟨div_le_div_of_nonneg_right (by linarith [abs_nonneg u₁, abs_nonneg u₂]) (by norm_num),
      ⟨fun heq ↦ ?_, fun ⟨hb0, hb1⟩ ↦ ?_⟩⟩
    · have hu1 : |u₁| = 0 := by linarith [abs_nonneg u₁, abs_nonneg u₂]
      have hu2 : |u₂| = 0 := by linarith [abs_nonneg u₁, abs_nonneg u₂]
      have hβ0 : b0.ofLp 0 = 0 := by linarith [abs_eq_zero.mp hu1, abs_eq_zero.mp hu2]
      have hβ1 : (b1 0).ofLp 0 = 0 := by linarith [abs_eq_zero.mp hu1, abs_eq_zero.mp hu2]
      exact ⟨by ext i; fin_cases i; exact hβ0, by ext k i; fin_cases k; fin_cases i; exact hβ1⟩
    · subst hb0 hb1
      simp only [u₁, u₂, u₃, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero, sub_zero,
        abs_zero]
      rw [abs_of_nonpos (by linarith [(abs_lt.mp ha0).2, (abs_lt.mp ha1).1])]; ring
  · have hev : (fun a0 ↦ L a0 0 0 0) =ᶠ[𝓝 2] (fun a0 : ℝ ↦ (3 - a0 + 0) / 8) := by
      filter_upwards [Metric.ball_mem_nhds (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with a0 ha0
      exact hL00 (by simpa [Real.dist_eq] using ha0) (by norm_num)
    exact (by simpa using (((hasDerivAt_id (2 : ℝ)).const_sub 3).add_const 0).div_const 8 :
      HasDerivAt (fun a0 : ℝ ↦ (3 - a0 + 0) / 8) (-1 / 8) 2).congr_of_eventuallyEq hev
  · have hev : (fun a1 ↦ L 2 a1 0 0) =ᶠ[𝓝 0] (fun a1 : ℝ ↦ (3 - 2 + a1) / 8) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with a1 ha1
      exact hL00 (by norm_num) (by simpa [Real.dist_eq] using ha1)
    exact (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add (3 - 2)).div_const 8 :
      HasDerivAt (fun a1 : ℝ ↦ (3 - 2 + a1) / 8) (1 / 8) 0).congr_of_eventuallyEq hev
  · rw [algVanillaStepA0_eq, Fintype.sum_eq_single (7 : Fin 8)
      (fun i hi ↦ by ext r s; simp [beta, mu, hi])]
    ext r s; fin_cases r; fin_cases s; simp [aMat, beta, z, mu, sData, c]; norm_num
  · ext k r s; fin_cases k; fin_cases r; fin_cases s
    rw [algVanillaStepA1_apply, Fintype.sum_eq_single (7 : Fin 8)
      (fun i hi ↦ by ext r' s'; simp [beta, mu, hi])]
    simp [a1Map, beta, z, mu, sData, c]; norm_num
  · rw [hL00 (by norm_num) (by norm_num), hL00 (by norm_num) (by norm_num)]; nlinarith
  · have hb_zero : affineVecParam (0 : EuclideanSpace ℝ (Fin 1)) (0 : Fin 1 → _) sEval = !₂[0] := by
      ext i; fin_cases i; simp [affineVecParam_def]
    have he1 : conicPredLoss (affineMatrixParam (aMat 2) (a1Map 0) sEval)
        (affineVecParam 0 0 sEval) (c sEval) Z xEval = 0 := by
      dsimp [sEval, xEval, c]; rw [hA, hb_zero, show (2 : ℝ) + (-1) * 0 = 2 by ring,
        (unitInterval_conicPredLoss (by norm_num : (0 : ℝ) < 2) 0 (!₂[2])).2
          (by norm_num : (-1 : ℝ) < 0)]
      norm_num
    have he2 : conicPredLoss (affineMatrixParam (aMat (17 / 8)) (a1Map (-1 / 8)) sEval)
        (affineVecParam 0 0 sEval) (c sEval) Z xEval = ((1 / 4 : ℝ) : EReal) := by
      dsimp [sEval, xEval, c]; rw [hA, hb_zero,
        show (17 / 8 : ℝ) + (-1) * (-1 / 8) = 9 / 4 by ring,
        (unitInterval_conicPredLoss (by norm_num : (0 : ℝ) < 9 / 4) 0 (!₂[2])).2
          (by norm_num : (-1 : ℝ) < 0)]
      congr 1; norm_num
    exact ⟨he1, he2, by rw [he1, he2]; exact EReal.coe_pos.mpr (by norm_num)⟩

/-- Counterexample proving that the adaptive penalty-doubling step `algSmoothPenaltyStep` from
Algorithm 2's initial penalty weights `(1, 1)` can strictly increase the global optimal value
`smoothedPredOptVal`: on `n = 1, l = 2, p = 1, K = 0, N = 2` with `Z = [0, 100]`, `c = 1`,
`xData = ![0, 200]`, and stationary slack change `0`, `algSmoothPenaltyStep 1 1 0 0 = (2, 2)` while
`smoothedPredOptVal` jumps strictly from `2` to `4`. -/
theorem erratum_alg2_adaptive_eps_nonmonotone :
    let H : Matrix (Fin 2) (Fin 1) ℝ := !![(1 / 100 : ℝ); (-1 / 100 : ℝ)]
    let h : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let Kcone := ProperCone.nonnegOrthant (Fin 2)
    let c : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
    let xData : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[200]]
    let sData : Fin 2 → EuclideanSpace ℝ (Fin 0) := 0
    algSmoothPenaltyStep 1 1 0 0 = (2, 2) ∧
    smoothedPredOptVal H h Kcone c xData sData 1 1 = (2 : EReal) ∧
    smoothedPredOptVal H h Kcone c xData sData 2 2 = (4 : EReal) ∧
    smoothedPredOptVal H h Kcone c xData sData 1 1 <
      smoothedPredOptVal H h Kcone c xData sData
        (algSmoothPenaltyStep 1 1 0 0).1
        (algSmoothPenaltyStep 1 1 0 0).2 := by
  intro H h Kcone c xData sData
  have hthresh : (0 : ℝ) < 0.01 / (10 : ℝ) ^ (Real.logb 2 1 + 1) :=
    div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hstep : algSmoothPenaltyStep 1 1 0 0 = (2, 2) := by
    rw [algSmoothPenaltyStep_def]
    split_ifs with hcond
    · norm_num
    · exact absurd ⟨hthresh, hthresh⟩ hcond
  have hopt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 50) :
      smoothedPredOptVal H h Kcone c xData sData ε ε = ((2 * ε : ℝ) : EReal) := by
    have h2inv : (((2 : ℕ) : ℝ) : EReal)⁻¹ = ((1 / 2 : ℝ) : EReal) := by
      rw [← EReal.coe_inv, EReal.coe_eq_coe_iff]; norm_num
    refine le_antisymm ?_ (le_sInf ?_)
    · let zVec : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[100], !₂[0]]
      let lamVec : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 200], !₂[0, 0]]
      let gs2 : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[2]]
      have hfeas : ∀ i : Fin 2, SmoothedPredSampleFeasible H h Kcone (c (sData i)) (xData i)
          (affineMatrixParam !![-2] 0 (sData i)) (affineVecParam (!₂[200]) 0 (sData i))
          0 0 (zVec i) (lamVec i) (gs2 i) := fun i ↦ by
        rw [smoothedPredSampleFeasible_iff,
          (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq]
        fin_cases i
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff]
            intro r; fin_cases r <;> simp [zVec, H, h]; norm_num
          · rw [ProperCone.mem_nonnegOrthant_iff]; intro r; fin_cases r <;> norm_num [lamVec]
          · ext r; fin_cases r; simp [zVec, xData, affineMatrixParam_def, affineVecParam_def]
            norm_num
          · simp [c, xData, lamVec, h, affineVecParam_def, inner_eq_dotProduct, dotProduct]
          · ext r; fin_cases r
            simp [c, H, lamVec, gs2, affineMatrixParam_def]
            norm_num
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff]
            intro r; fin_cases r <;> simp [zVec, H, h]
          · rw [ProperCone.mem_nonnegOrthant_iff]; intro r; fin_cases r <;> norm_num [lamVec]
          · ext r; fin_cases r; simp [zVec, xData, affineMatrixParam_def, affineVecParam_def]
          · simp [c, xData, lamVec, h, affineVecParam_def, inner_eq_dotProduct, dotProduct]
          · ext r; fin_cases r
            simp [c, H, lamVec, gs2, affineMatrixParam_def]
      have hn_2 : ‖(!₂[2] : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hn_0 : ‖(!₂[0] : EuclideanSpace ℝ (Fin 1))‖ = 0 := by
        rw [EuclideanSpace.norm_eq]; simp
      have hval : ((2 * ε : ℝ) : EReal) =
          (((2 : ℕ) : ℝ) : EReal)⁻¹ * ∑ i : Fin 2, (‖(0 : EuclideanSpace ℝ (Fin 1))‖ : EReal) +
            (ε : EReal) * ∑ i : Fin 2, (‖(0 : EuclideanSpace ℝ (Fin 1))‖ : EReal) +
            (ε : EReal) * ∑ i : Fin 2, (‖gs2 i‖ : EReal) := by
        simp_rw [Fin.sum_univ_two]; rw [h2inv]
        simp only [norm_zero, EReal.coe_zero, add_zero, mul_zero, zero_add]
        simp only [gs2, Matrix.cons_val_zero, Matrix.cons_val_one, hn_0, hn_2, EReal.coe_zero,
          zero_add, ← EReal.coe_mul]
        congr 1; ring
      exact hval ▸ sInf_le ⟨!![-2], 0, !₂[200], 0, 0, 0, zVec, lamVec, gs2, hfeas, rfl⟩
    · rintro _ ⟨A0, A1, b0, b1, γ, γs1, z, lam, γs2, hfeas, rfl⟩
      have hA_eq (i : Fin 2) : affineMatrixParam A0 A1 (sData i) = A0 := by
        simp [affineMatrixParam_def]
      have hb_eq (i : Fin 2) : affineVecParam b0 b1 (sData i) = b0 := by
        simp [affineVecParam_def]
      have hH0 : H 0 0 = 1 / 100 := rfl
      have hH1 : H 1 0 = -1 / 100 := rfl
      have hh0 : h.ofLp 0 = 0 := rfl
      have hh1 : h.ofLp 1 = -1 := rfl
      have hx0 : (xData 0).ofLp 0 = 0 := rfl
      have hx1 : (xData 1).ofLp 0 = 200 := rfl
      have hc1 : (c (sData 1)).ofLp 0 = 1 := rfl
      have hf0 := hfeas 0; have hf1 := hfeas 1
      rw [hA_eq, hb_eq, smoothedPredSampleFeasible_iff] at hf0 hf1
      rcases hf0 with ⟨hz0, _, heq0, _, _⟩
      rcases hf1 with ⟨_, hlam1, _, hineq1, hstat1⟩
      rw [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two] at hz0
      rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two] at hlam1
      simp only [WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply, Fin.sum_univ_one,
        hH0, hH1, hh0, hh1] at hz0
      have hz_lo : 0 ≤ (z 0).ofLp 0 := by linarith [hz0.1]
      have hz_hi : (z 0).ofLp 0 ≤ 100 := by linarith [hz0.2]
      have hst_val : A0 0 0 - ((1 / 100 : ℝ) * (lam 1).ofLp 0 - (1 / 100 : ℝ) * (lam 1).ofLp 1) +
          (γs2 1).ofLp 0 = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hstat1
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
          matMulCLM_ofLp_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply,
          hH0, hH1, hc1, WithLp.ofLp_zero, Pi.zero_apply] at h0
        linarith
      have hin_val : 200 + (γ 1).ofLp 0 - b0.ofLp 0 + (lam 1).ofLp 1 ≤ 0 := by
        rw [inner_eq_dotProduct, inner_eq_dotProduct, dotProduct, dotProduct,
          Fin.sum_univ_one, Fin.sum_univ_two] at hineq1
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
          hc1, hx1, hh0, hh1] at hineq1
        linarith
      have heq_val : (γ 0).ofLp 0 = A0 0 0 * (z 0).ofLp 0 + b0.ofLp 0 + (γs1 0).ofLp 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq0
        simp only [WithLp.ofLp_add, Pi.add_apply, matMulCLM_ofLp_apply,
          Fin.sum_univ_one, hx0] at h0
        linarith
      have hn1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      have hsum_ge : 200 ≤ ‖γ 0‖ + ‖γ 1‖ + ‖γs1 0‖ + 100 * ‖γs2 1‖ := by
        rw [hn1, hn1, hn1, hn1]
        have hb1 : 200 - |(γ 1).ofLp 0| - 100 * |(γs2 1).ofLp 0| ≤ b0.ofLp 0 := by
          linarith [hin_val, hlam1.2, neg_le_abs ((γ 1).ofLp 0), le_abs_self ((γ 1).ofLp 0),
            abs_nonneg ((γs2 1).ofLp 0)]
        have hb2 : 200 - |(γ 1).ofLp 0| - 100 * |(γs2 1).ofLp 0| ≤ b0.ofLp 0 + 100 * A0 0 0 := by
          linarith [hlam1.1, hst_val, hin_val, neg_le_abs ((γ 1).ofLp 0),
            le_abs_self ((γ 1).ofLp 0), neg_le_abs ((γs2 1).ofLp 0), le_abs_self ((γs2 1).ofLp 0)]
        have hconv : 100 * (200 - |(γ 1).ofLp 0| - 100 * |(γs2 1).ofLp 0|) ≤
            100 * (b0.ofLp 0 + A0 0 0 * (z 0).ofLp 0) := by
          nlinarith [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hz_hi),
            mul_le_mul_of_nonneg_left hb2 hz_lo]
        linarith [heq_val, le_abs_self ((γ 0).ofLp 0), neg_le_abs ((γs1 0).ofLp 0)]
      change ((2 * ε : ℝ) : EReal) ≤ (((2 : ℕ) : ℝ) : EReal)⁻¹ * ∑ i : Fin 2, (‖γ i‖ : EReal) +
        (ε : EReal) * ∑ i : Fin 2, (‖γs1 i‖ : EReal) +
        (ε : EReal) * ∑ i : Fin 2, (‖γs2 i‖ : EReal)
      simp_rw [Fin.sum_univ_two]; rw [h2inv]
      simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      nlinarith [norm_nonneg (γ 0), norm_nonneg (γ 1), norm_nonneg (γs1 0), norm_nonneg (γs1 1),
        norm_nonneg (γs2 0), norm_nonneg (γs2 1)]
  have hv1 : smoothedPredOptVal H h Kcone c xData sData 1 1 = (2 : EReal) := by
    rw [hopt (by norm_num) (by norm_num)]; norm_num; norm_cast
  have hv2 : smoothedPredOptVal H h Kcone c xData sData 2 2 = (4 : EReal) := by
    rw [hopt (by norm_num) (by norm_num)]; norm_num; norm_cast
  exact ⟨hstep, hv1, hv2, by
    rw [hstep, hv1, hv2]
    change ((2 : ℝ) : EReal) < ((4 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]; norm_num⟩

end ConvergenceAndErrata

end Papers.arxiv_2505_15025
