module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.QuantumInfoHelpers
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.Naimark
import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Direct Product Machinery (`arXiv:2505.16457`)

This module establishes the two technical pillars of the Jain–Kundu direct product theorem
(Theorem 5 of `arXiv:2505.16457`, `body.tex:98-102`) unconditionally under standard Lean axioms:

## Main results

* `Papers.arxiv_2505_16457.single_coord_uhlmann_bound`:
  given a normalized bipartite purification `Φ` on `(X × ιA) × (Y × ιB)` of a conditioned
  protocol state and answer-reading functions `getA : ιA → A`, `getB : ιB → B`, the excess
  winning probability on a product-distribution two-prover game `G` above `G.quantumValue` is
  bounded by `√D_A + √D_B`, where `D_A` and `D_B` are the classical–quantum relative entropies
  measuring how far `X` (resp. `Y`) is from being independent of Bob's (resp. Alice's) system
  with prior `pX` (resp. `pY`).
* `Papers.arxiv_2505_16457.protocol_bob_side_domination` and
  `Papers.arxiv_2505_16457.protocol_cond_winProb_step`:
  interactive operator domination induction across all `q` communication qubits (giving factor
  `4^{q_A}` on Bob's side and `4^{q_B}` on Alice's side, `q_A + q_B = q`) combined with
  superadditivity of CQ relative entropy and `single_coord_uhlmann_bound` to extract a fresh
  coordinate `i ∉ C` with bounded conditional winning probability `Pr[W_i | W_C]`.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker MatrixOrder

/-! ### Part 1: Abstract single-coordinate Uhlmann extraction (`Γ₁, Γ₂, Γ₃`) -/

/-- Weighted root-fidelity Jensen bound: if `q.support ⊆ p.support` and each `ρ x` is a density
matrix with `SupportLE (ρ x) σ`, then
`2 * (1 - ∑ x, √((p x).toReal * (q x).toReal) * rootFidelity (ρ x) σ) ≤
  relativeEntropyReal (classicalQuantumState q ρ) (classicalQuantumState p (fun _ => σ))`. -/
private theorem two_mul_one_sub_sum_sqrt_rootFidelity_le {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (q p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ)
    (hsupp : q.support ⊆ p.support) (hS : ∀ x ∈ q.support, SupportLE (ρ x) σ) :
    2 * (1 - ∑ x : X, Real.sqrt ((p x).toReal * (q x).toReal) * rootFidelity (ρ x) σ) ≤
      relativeEntropyReal (classicalQuantumState q ρ) (classicalQuantumState p (fun _ => σ)) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hS_cq : SupportLE (classicalQuantumState q ρ) (classicalQuantumState p (fun _ => σ)) :=
    (supportLE_classicalQuantumState_iff q p hρ).mpr ⟨hsupp, hS⟩
  have hD_eq : relativeEntropyReal (classicalQuantumState q ρ)
      (classicalQuantumState p (fun _ => σ)) =
      ∑ x : X, (q x).toReal *
        (Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) := by
    have h1 := relativeEntropy_classicalQuantumState q p hρ (fun _ => hσ)
    rw [relativeEntropy_of_supportLE hS_cq,
      Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp,
      ite_eq_right ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Probability.PMF.sum_mul_log_div_nonneg hsupp)] at h1
    have hsum_coe : (∑ x : X, ((q x).toReal : WithTop ℝ) * relativeEntropy (ρ x) σ) =
        ((∑ x : X, (q x).toReal * relativeEntropyReal (ρ x) σ : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ q.support
      · rw [relativeEntropy_of_supportLE (hS x hx), ← WithTop.coe_mul]
      · have h0 : (q x).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
        rw [h0]; simp
    rw [hsum_coe, ← WithTop.coe_add] at h1
    have hreal := WithTop.coe_injective h1
    rw [hreal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ x : X,
      (q x).toReal *
        Real.exp (-(Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) / 2) ≤
      Real.sqrt ((p x).toReal * (q x).toReal) * rootFidelity (ρ x) σ := by
    intro x
    by_cases hx : x ∈ q.support
    · have hqpos : 0 < (q x).toReal := ENNReal.toReal_pos hx (q.apply_ne_top x)
      have hppos : 0 < (p x).toReal := ENNReal.toReal_pos (hsupp hx) (p.apply_ne_top x)
      have hF := exp_neg_half_relativeEntropyReal_le_rootFidelity (hρ x) hσ (hS x hx)
      have hexp_split :
          Real.exp (-(Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) / 2) =
          Real.sqrt ((p x).toReal / (q x).toReal) *
            Real.exp (-relativeEntropyReal (ρ x) σ / 2) := by
        rw [show -(Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) / 2 =
            (-Real.log ((q x).toReal / (p x).toReal) / 2) +
              (-relativeEntropyReal (ρ x) σ / 2) by ring,
          Real.exp_add]
        congr 1
        rw [← Real.log_inv, inv_div, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos (div_pos hppos hqpos)]
        congr 1; ring
      rw [hexp_split, ← mul_assoc]
      have hsqrt : (q x).toReal * Real.sqrt ((p x).toReal / (q x).toReal) =
          Real.sqrt ((p x).toReal * (q x).toReal) := by
        rw [Real.sqrt_div hppos.le, Real.sqrt_mul hppos.le]
        have hsq : Real.sqrt (q x).toReal ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
        calc (q x).toReal * (Real.sqrt (p x).toReal / Real.sqrt (q x).toReal)
            = (Real.sqrt (q x).toReal * Real.sqrt (q x).toReal) *
                (Real.sqrt (p x).toReal / Real.sqrt (q x).toReal) := by
              rw [Real.mul_self_sqrt hqpos.le]
          _ = Real.sqrt (p x).toReal * Real.sqrt (q x).toReal := by field_simp [hsq]
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
    · have hq0 : (q x).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
      simp [hq0]
  have hjensen :
      Real.exp (-relativeEntropyReal (classicalQuantumState q ρ)
          (classicalQuantumState p (fun _ => σ)) / 2) ≤
        ∑ x : X, (q x).toReal *
          Real.exp
            (-(Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) / 2) := by
    have hsum1 : ∑ x : X, (q x).toReal = 1 := Probability.PMF.sum_toReal q
    have h := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun x => (q x).toReal)
      (p := fun x => -(Real.log ((q x).toReal / (p x).toReal) + relativeEntropyReal (ρ x) σ) / 2)
      (fun _ _ => ENNReal.toReal_nonneg) hsum1 (fun _ _ => Set.mem_univ _)
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [hD_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by simp [smul_eq_mul]; ring
  have hsum_le :
      Real.exp (-relativeEntropyReal (classicalQuantumState q ρ)
          (classicalQuantumState p (fun _ => σ)) / 2) ≤
        ∑ x : X, Real.sqrt ((p x).toReal * (q x).toReal) * rootFidelity (ρ x) σ :=
    hjensen.trans (Finset.sum_le_sum fun x _ => hterm x)
  have hexp_lin := Real.add_one_le_exp
    (-relativeEntropyReal (classicalQuantumState q ρ)
      (classicalQuantumState p (fun _ => σ)) / 2)
  linarith

/-- Symmetric Uhlmann alignment on the LEFT register: given purifications `ψ φ` on `ι × κ`,
there exists a local unitary `U ∈ unitaryGroup ι ℂ` such that
`(inner ℂ (WithLp.toLp 2 ((U ⊗ₖ 1) *ᵥ ψ.ofLp)) φ).re =
  rootFidelity (partialTraceLeft (pureState ψ)) (partialTraceLeft (pureState φ))`. -/
private theorem exists_left_localUnitary_inner_re_eq_rootFidelity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ψ φ : EuclideanSpace ℂ (ι × κ)) :
    ∃ U ∈ unitaryGroup ι ℂ,
      (inner ℂ (WithLp.toLp 2 ((U ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)) φ).re =
        rootFidelity (partialTraceLeft (pureState ψ)) (partialTraceLeft (pureState φ)) := by
  let e := Equiv.prodComm ι κ
  let ψ' : EuclideanSpace ℂ (κ × ι) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e ψ
  let φ' : EuclideanSpace ℂ (κ × ι) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e φ
  obtain ⟨U, hU, hin⟩ := exists_localUnitary_inner_re_eq_rootFidelity ψ' φ'
  refine ⟨U, hU, ?_⟩
  have hpt : ∀ w : EuclideanSpace ℂ (ι × κ),
      partialTraceRight (pureState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e w)) =
        partialTraceLeft (pureState w) := by
    intro w; ext k k'
    simp [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply, e]
  rw [hpt ψ, hpt φ] at hin
  rw [← hin]
  congr 1
  have hvec : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      (WithLp.toLp 2 ((U ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)) =
      WithLp.toLp 2 (((1 : Matrix κ κ ℂ) ⊗ₖ U) *ᵥ ψ'.ofLp) := by
    ext ⟨k, i⟩
    change ((U ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) (i, k) =
      (((1 : Matrix κ κ ℂ) ⊗ₖ U) *ᵥ ψ'.ofLp) (k, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨i', k'⟩ _ => ?_
    change U i i' * (1 : Matrix κ κ ℂ) k k' * ψ.ofLp (i', k') =
      (1 : Matrix κ κ ℂ) k k' * U i i' * ψ.ofLp (i', k')
    ring
  rw [← LinearIsometryEquiv.inner_map_map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e), hvec]

/-- **Single-coordinate Uhlmann extraction bound**:
for any normalized bipartite state `Φ` on `(X × ιA) × (Y × ιB)`, product-distribution game `G`
with `G.questions = pX × pY`, and computational-basis answer projections `getA : ιA → A`,
`getB : ιB → B`, if `qX.support ⊆ pX.support` and `qY.support ⊆ pY.support`, then
`winProb Φ - G.quantumValue ≤ √D_A + √D_B`. -/
theorem single_coord_uhlmann_bound {X Y A B ιA ιB : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y)
    (hG : G.questions = pX.bind fun x => pY.map (x, ·))
    (getA : ιA → A) (getB : ιB → B)
    (Φ : EuclideanSpace ℂ ((X × ιA) × (Y × ιB))) (hΦ : ‖Φ‖ = 1)
    [∀ x y a b, Decidable (G.accepts x y a b)] :
    let qXY_fn : X × Y → ℝ := fun ⟨x, y⟩ =>
      ∑ pA : ιA, ∑ pB : ιB, ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2
    let hqXY_sum : ∑ z : X × Y, ENNReal.ofReal (qXY_fn z) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have htot : ∑ z : X × Y, qXY_fn z = ‖Φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [qXY_fn]
        conv_rhs =>
          arg 2; ext p; rw [Fintype.sum_prod_type]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
      rw [htot, hΦ]; norm_num
    let qXY : PMF (X × Y) := PMF.ofFintype (fun z => ENNReal.ofReal (qXY_fn z)) hqXY_sum
    let qX : PMF X := qXY.map Prod.fst
    let qY : PMF Y := qXY.map Prod.snd
    let Φ_x (x : X) : EuclideanSpace ℂ ((X × ιA) × (Y × ιB)) :=
      if _hx : 0 < (qX x).toReal then
        (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) •
          WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) => if p.1.1 = x then Φ.ofLp p else 0)
      else Φ
    let Φ_y (y : Y) : EuclideanSpace ℂ ((X × ιA) × (Y × ιB)) :=
      if _hy : 0 < (qY y).toReal then
        (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) •
          WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) => if p.2.1 = y then Φ.ofLp p else 0)
      else Φ
    let ρB_of (x : X) : Matrix (Y × ιB) (Y × ιB) ℂ := partialTraceLeft (pureState (Φ_x x))
    let ρA_of (y : Y) : Matrix (X × ιA) (X × ιA) ℂ := partialTraceRight (pureState (Φ_y y))
    qX.support ⊆ pX.support →
    qY.support ⊆ pY.support →
    (∑ x : X, ∑ y : Y, ∑ pA : ιA, ∑ pB : ιB,
        if G.accepts x y (getA pA) (getB pB) then ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2 else 0) -
      G.quantumValue ≤
      Real.sqrt (relativeEntropyReal (classicalQuantumState qX ρB_of)
        (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ)))) +
      Real.sqrt (relativeEntropyReal (classicalQuantumState qY ρA_of)
        (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ)))) := by
  classical
  intro qXY_fn hqXY_sum qXY qX qY Φ_x Φ_y ρB_of ρA_of hsuppX hsuppY
  -- Norm-squared identities for `qXY`, `qX`, `qY`, `Φ_x`, `Φ_y`, `Φ_xy`.
  have hqXY_nn : ∀ z, 0 ≤ qXY_fn z := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqXY_toReal : ∀ x y, (qXY (x, y)).toReal = qXY_fn (x, y) := fun x y => by
    simp [qXY, ENNReal.toReal_ofReal (hqXY_nn (x, y))]
  have hqX_toReal : ∀ x, (qX x).toReal = ∑ y : Y, qXY_fn (x, y) := fun x => by
    have h1 := Probability.PMF.map_fst_apply qXY x
    rw [show qX x = ∑' y, qXY (x, y) from h1, tsum_fintype,
      ENNReal.toReal_sum (fun y _ => qXY.apply_ne_top _)]
    exact Finset.sum_congr rfl fun y _ => hqXY_toReal x y
  have hqY_toReal : ∀ y, (qY y).toReal = ∑ x : X, qXY_fn (x, y) := fun y => by
    have h1 : qY y = ∑' x, qXY (x, y) := by
      change (qXY.map Prod.snd) y = _
      rw [PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, tsum_fintype, ENNReal.toReal_sum (fun x _ => qXY.apply_ne_top _)]
    exact Finset.sum_congr rfl fun x _ => hqXY_toReal x y
  have hsliceX_norm : ∀ x : X,
      ‖WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) => if p.1.1 = x then Φ.ofLp p else 0)‖ ^ 2 =
        (qX x).toReal := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, hqX_toReal, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext p; rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [↓reduceIte, qXY_fn]
      rw [Finset.sum_comm]
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsliceY_norm : ∀ y : Y,
      ‖WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) => if p.2.1 = y then Φ.ofLp p else 0)‖ ^ 2 =
        (qY y).toReal := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, hqY_toReal, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext p; rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [qXY_fn]
    refine Finset.sum_congr rfl fun pA _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm_Φ_x : ∀ x : X, ‖Φ_x x‖ = 1 := fun x => by
    dsimp only [Φ_x]
    split_ifs with hx
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have h1 : ‖WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) =>
          if p.1.1 = x then Φ.ofLp p else 0)‖ = Real.sqrt (qX x).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsliceX_norm x]
      rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne']
    · exact hΦ
  have hnorm_Φ_y : ∀ y : Y, ‖Φ_y y‖ = 1 := fun y => by
    dsimp only [Φ_y]
    split_ifs with hy
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have h1 : ‖WithLp.toLp 2 (fun p : (X × ιA) × (Y × ιB) =>
          if p.2.1 = y then Φ.ofLp p else 0)‖ = Real.sqrt (qY y).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsliceY_norm y]
      rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr hy).ne']
    · exact hΦ
  have hρB_dm : ∀ x, IsDensityMatrix (ρB_of x) := fun x =>
    (isDensityMatrix_pureState (hnorm_Φ_x x)).partialTraceLeft
  have hρA_dm : ∀ y, IsDensityMatrix (ρA_of y) := fun y =>
    (isDensityMatrix_pureState (hnorm_Φ_y y)).partialTraceRight
  have hσB_dm : IsDensityMatrix (partialTraceLeft (pureState Φ)) :=
    (isDensityMatrix_pureState hΦ).partialTraceLeft
  have hσA_dm : IsDensityMatrix (partialTraceRight (pureState Φ)) :=
    (isDensityMatrix_pureState hΦ).partialTraceRight
  -- Partial traces match the CQ marginals!
  have hmargB : partialTraceRight (classicalQuantumState qX ρB_of) =
      partialTraceLeft (pureState Φ) := by
    rw [partialTraceRight_classicalQuantumState]
    ext q q'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, ρB_of,
      partialTraceLeft_apply, pureState_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < (qX x).toReal
    · simp only [Φ_x, hx, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun pA _ => ?_
        simp only [↓reduceIte]
        have hsq : ((qX x).toReal : ℂ) * (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have h1 : (qX x).toReal * (Real.sqrt (qX x).toReal)⁻¹ *
              (Real.sqrt (qX x).toReal)⁻¹ = 1 := by
            have hs : Real.sqrt (qX x).toReal ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
            calc (qX x).toReal * (Real.sqrt (qX x).toReal)⁻¹ * (Real.sqrt (qX x).toReal)⁻¹
                = (Real.sqrt (qX x).toReal * Real.sqrt (qX x).toReal) *
                    (Real.sqrt (qX x).toReal)⁻¹ * (Real.sqrt (qX x).toReal)⁻¹ := by
                  rw [Real.mul_self_sqrt hx.le]
              _ = 1 := by field_simp [hs]
          rw [h1, Complex.ofReal_one]
        calc ((qX x).toReal : ℂ) *
              ((((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) * Φ.ofLp ((x, pA), q) *
                ((((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) * star (Φ.ofLp ((x, pA), q'))))
            = (((qX x).toReal : ℂ) * (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ)) *
              (Φ.ofLp ((x, pA), q) * star (Φ.ofLp ((x, pA), q'))) := by ring
          _ = Φ.ofLp ((x, pA), q) * star (Φ.ofLp ((x, pA), q')) := by rw [hsq, one_mul]
      · intro x' _ hx'; simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hq0 : (qX x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
      rw [hq0, Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun pA _ => ?_
      have h0 : ‖Φ.ofLp ((x, pA), q)‖ ^ 2 = 0 := by
        have hsum0 : ∑ y : Y, qXY_fn (x, y) = 0 := by rw [← hqX_toReal, hq0]
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hqXY_nn (x, y))).mp hsum0
          q.1 (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 pA (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
          q.2 (Finset.mem_univ _)
      have hval0 : Φ.ofLp ((x, pA), q) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [hval0, zero_mul]
  have hmargA : partialTraceRight (classicalQuantumState qY ρA_of) =
      partialTraceRight (pureState Φ) := by
    rw [partialTraceRight_classicalQuantumState]
    ext p p'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, ρA_of,
      partialTraceRight_apply, pureState_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : 0 < (qY y).toReal
    · simp only [Φ_y, hy, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun pB _ => ?_
        simp only [↓reduceIte]
        have hsq : ((qY y).toReal : ℂ) * (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have h1 : (qY y).toReal * (Real.sqrt (qY y).toReal)⁻¹ *
              (Real.sqrt (qY y).toReal)⁻¹ = 1 := by
            have hs : Real.sqrt (qY y).toReal ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
            calc (qY y).toReal * (Real.sqrt (qY y).toReal)⁻¹ * (Real.sqrt (qY y).toReal)⁻¹
                = (Real.sqrt (qY y).toReal * Real.sqrt (qY y).toReal) *
                    (Real.sqrt (qY y).toReal)⁻¹ * (Real.sqrt (qY y).toReal)⁻¹ := by
                  rw [Real.mul_self_sqrt hy.le]
              _ = 1 := by field_simp [hs]
          rw [h1, Complex.ofReal_one]
        calc ((qY y).toReal : ℂ) *
              ((((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) * Φ.ofLp (p, (y, pB)) *
                ((((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) * star (Φ.ofLp (p', (y, pB)))))
            = (((qY y).toReal : ℂ) * (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ)) *
              (Φ.ofLp (p, (y, pB)) * star (Φ.ofLp (p', (y, pB)))) := by ring
          _ = Φ.ofLp (p, (y, pB)) * star (Φ.ofLp (p', (y, pB))) := by rw [hsq, one_mul]
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hq0 : (qY y).toReal = 0 := le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg
      rw [hq0, Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun pB _ => ?_
      have h0 : ‖Φ.ofLp (p, (y, pB))‖ ^ 2 = 0 := by
        have hsum0 : ∑ x : X, qXY_fn (x, y) = 0 := by rw [← hqY_toReal, hq0]
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hqXY_nn (x, y))).mp hsum0
          p.1 (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 p.2 (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
          pB (Finset.mem_univ _)
      have hval0 : Φ.ofLp (p, (y, pB)) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [hval0, zero_mul]
  -- Support domination for `ρB_of x ≤ partialTraceLeft (pureState Φ)` and `ρA_of y`.
  have hS_B : ∀ x ∈ qX.support, SupportLE (ρB_of x) (partialTraceLeft (pureState Φ)) := by
    intro x hx
    rw [← hmargB]
    exact supportLE_partialTraceRight_classicalQuantumState qX hρB_dm hx
  have hS_A : ∀ y ∈ qY.support, SupportLE (ρA_of y) (partialTraceRight (pureState Φ)) := by
    intro y hy
    rw [← hmargA]
    exact supportLE_partialTraceRight_classicalQuantumState qY hρA_dm hy
  -- Choose Uhlmann unitaries `U x` on `X × ιA` and `V y` on `Y × ιB` (via adjoint so order is
  -- `rootFidelity (ρB_of x) σB` and `rootFidelity (ρA_of y) σA`).
  have hexU : ∀ x : X, ∃ U ∈ unitaryGroup (X × ιA) ℂ,
      (inner ℂ (WithLp.toLp 2 ((U ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp)) (Φ_x x)).re =
        rootFidelity (ρB_of x) (partialTraceLeft (pureState Φ)) := by
    intro x
    obtain ⟨W, hW, hWin⟩ := exists_left_localUnitary_inner_re_eq_rootFidelity (Φ_x x) Φ
    have hW_star : Wᴴ ∈ unitaryGroup (X × ιA) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, ← Matrix.star_eq_conjTranspose, star_star]
      exact Matrix.mem_unitaryGroup_iff'.mp hW
    refine ⟨Wᴴ, hW_star, ?_⟩
    let G : unitaryGroup ((X × ιA) × (Y × ιB)) ℂ :=
      ⟨W ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ), Matrix.kronecker_mem_unitary hW (one_mem _)⟩
    have hmul : (W ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *
        (Wᴴ ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp hW, one_kronecker_one]
    have h1 : unitaryEquiv G (WithLp.toLp 2 ((Wᴴ ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp)) =
        Φ := by
      ext pq; rw [unitaryEquiv_apply]
      change ((W ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ
        ((Wᴴ ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp)) pq = Φ.ofLp pq
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have h2 : unitaryEquiv G (Φ_x x) =
        WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ (Φ_x x).ofLp) := by
      ext pq; rw [unitaryEquiv_apply]
    have hin_eq :
        inner ℂ (WithLp.toLp 2 ((Wᴴ ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp)) (Φ_x x) =
        star (inner ℂ
          (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ (Φ_x x).ofLp)) Φ) := by
      rw [← LinearIsometryEquiv.inner_map_map (unitaryEquiv G), h1, h2, RCLike.star_def,
        inner_conj_symm]
    rw [hin_eq, RCLike.star_def, Complex.conj_re, hWin]
  have hexV : ∀ y : Y, ∃ V ∈ unitaryGroup (Y × ιB) ℂ,
      (inner ℂ (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V) *ᵥ Φ.ofLp)) (Φ_y y)).re =
        rootFidelity (ρA_of y) (partialTraceRight (pureState Φ)) := by
    intro y
    obtain ⟨W, hW, hWin⟩ := exists_localUnitary_inner_re_eq_rootFidelity (Φ_y y) Φ
    have hW_star : Wᴴ ∈ unitaryGroup (Y × ιB) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, ← Matrix.star_eq_conjTranspose, star_star]
      exact Matrix.mem_unitaryGroup_iff'.mp hW
    refine ⟨Wᴴ, hW_star, ?_⟩
    let G : unitaryGroup ((X × ιA) × (Y × ιB)) ℂ :=
      ⟨(1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ W, Matrix.kronecker_mem_unitary (one_mem _) hW⟩
    have hmul : ((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ W) *
        ((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ Wᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp hW, one_kronecker_one]
    have h1 : unitaryEquiv G
        (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ Wᴴ) *ᵥ Φ.ofLp)) = Φ := by
      ext pq; rw [unitaryEquiv_apply]
      change (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ W) *ᵥ
        (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ Wᴴ) *ᵥ Φ.ofLp)) pq = Φ.ofLp pq
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have h2 : unitaryEquiv G (Φ_y y) =
        WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ W) *ᵥ (Φ_y y).ofLp) := by
      ext pq; rw [unitaryEquiv_apply]
    have hin_eq :
        inner ℂ (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ Wᴴ) *ᵥ Φ.ofLp)) (Φ_y y) =
        star (inner ℂ (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ W) *ᵥ (Φ_y y).ofLp))
          Φ) := by
      rw [← LinearIsometryEquiv.inner_map_map (unitaryEquiv G), h1, h2, RCLike.star_def,
        inner_conj_symm]
    rw [hin_eq, RCLike.star_def, Complex.conj_re, hWin]
  choose U hU hU_in using hexU
  choose V hV hV_in using hexV
  -- Construct the 3 global unit vectors `Γ₁, Γ₂, Γ₃` on `(X × Y) × ((X × ιA) × (Y × ιB))`.
  let Γ₁ : EuclideanSpace ℂ ((X × Y) × ((X × ιA) × (Y × ιB))) :=
    WithLp.toLp 2 fun ⟨⟨x, y⟩, pq⟩ =>
      ((Real.sqrt ((pX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
        ((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq
  let Γ₂ : EuclideanSpace ℂ ((X × Y) × ((X × ιA) × (Y × ιB))) :=
    WithLp.toLp 2 fun ⟨⟨x, y⟩, pq⟩ =>
      ((Real.sqrt ((qX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
        (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq
  let Γ₃ : EuclideanSpace ℂ ((X × Y) × ((X × ιA) × (Y × ιB))) :=
    WithLp.toLp 2 fun ⟨⟨x, y⟩, pq⟩ =>
      if pq.1.1 = x ∧ pq.2.1 = y then Φ.ofLp pq else 0
  have hunit_norm : ∀ (M : Matrix ((X × ιA) × (Y × ιB)) ((X × ιA) × (Y × ιB)) ℂ)
      (hM : M ∈ unitaryGroup _ ℂ) (w : EuclideanSpace ℂ ((X × ιA) × (Y × ιB))),
      ‖WithLp.toLp 2 (M *ᵥ w.ofLp)‖ = ‖w‖ := fun M hM w => by
    have heq : WithLp.toLp 2 (M *ᵥ w.ofLp) = unitaryEquiv ⟨M, hM⟩ w := by
      ext i; rw [unitaryEquiv_apply]
    rw [heq]
    exact LinearIsometryEquiv.norm_map (unitaryEquiv ⟨M, hM⟩) w
  have hΓ₁_norm : ‖Γ₁‖ = 1 := by
    have hsq : ‖Γ₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinner : ∀ x y,
          ∑ pq, ‖((Real.sqrt ((pX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
              ((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq‖ ^ 2 = (pX x).toReal * (pY y).toReal := by
        intro x y
        simp_rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ← Finset.mul_sum]
        have h1 : ∑ pq, ‖((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq‖ ^ 2 = 1 := by
          have hnorm := hunit_norm (U x ⊗ₖ V y) (Matrix.kronecker_mem_unitary (hU x) (hV y)) Φ
          change ∑ pq, ‖(WithLp.toLp 2 ((U x ⊗ₖ V y) *ᵥ Φ.ofLp)).ofLp pq‖ ^ 2 = 1
          rw [← EuclideanSpace.norm_sq_eq, hnorm, hΦ]; norm_num
        rw [h1, mul_one]
      simp_rw [Γ₁, hinner, ← Finset.mul_sum, Probability.PMF.sum_toReal pY, mul_one,
        Probability.PMF.sum_toReal pX]
    nlinarith [norm_nonneg Γ₁]
  have hΓ₂_norm : ‖Γ₂‖ = 1 := by
    have hsq : ‖Γ₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinner : ∀ x y,
          ∑ pq, ‖((Real.sqrt ((qX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
              (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq‖ ^ 2 =
            (qX x).toReal * (pY y).toReal := by
        intro x y
        simp_rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ← Finset.mul_sum]
        have h1 :
            ∑ pq, ‖(((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq‖ ^ 2 = 1 := by
          have hnorm := hunit_norm ((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y)
            (Matrix.kronecker_mem_unitary (one_mem _) (hV y)) (Φ_x x)
          change ∑ pq, ‖(WithLp.toLp 2
            (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp)).ofLp pq‖ ^ 2 = 1
          rw [← EuclideanSpace.norm_sq_eq, hnorm, hnorm_Φ_x x]; norm_num
        rw [h1, mul_one]
      simp_rw [Γ₂, hinner, ← Finset.mul_sum, Probability.PMF.sum_toReal pY, mul_one,
        Probability.PMF.sum_toReal qX]
    nlinarith [norm_nonneg Γ₂]
  have hΓ₃_norm : ‖Γ₃‖ = 1 := by
    have hsq : ‖Γ₃‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ pq : (X × ιA) × (Y × ιB),
          ∑ xy : X × Y, ‖(if pq.1.1 = xy.1 ∧ pq.2.1 = xy.2 then Φ.ofLp pq else 0)‖ ^ 2 =
            ‖Φ.ofLp pq‖ ^ 2 := by
        intro pq
        rw [Finset.sum_eq_single (pq.1.1, pq.2.1)]
        · simp
        · intro ⟨x, y⟩ _ hxy
          have hnot : ¬ (pq.1.1 = x ∧ pq.2.1 = y) := fun ⟨h1, h2⟩ => hxy (Prod.ext h1.symm h2.symm)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [Γ₃, hinner]
      rw [← EuclideanSpace.norm_sq_eq, hΦ]; norm_num
    nlinarith [norm_nonneg Γ₃]
  -- Step 1: exact inner product `Re⟨Γ₁, Γ₂⟩ = ∑ x, √(pX x * qX x) * rootFidelity (ρB_of x) σB`.
  have hin12 : (inner ℂ Γ₁ Γ₂).re =
      ∑ x : X, Real.sqrt ((pX x).toReal * (qX x).toReal) *
        rootFidelity (ρB_of x) (partialTraceLeft (pureState Φ)) := by
    have hdot : inner ℂ Γ₁ Γ₂ =
        ∑ x : X, ∑ y : Y,
          ((Real.sqrt ((pX x).toReal * (qX x).toReal) * (pY y).toReal : ℝ) : ℂ) *
            inner ℂ (WithLp.toLp 2 ((U x ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp))
              (Φ_x x) := by
      conv_lhs => rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hfactor : (U x ⊗ₖ V y) =
          ((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *
            (U x ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
      have hunit_in :
          inner ℂ (WithLp.toLp 2 ((U x ⊗ₖ V y) *ᵥ Φ.ofLp))
            (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp)) =
          inner ℂ (WithLp.toLp 2 ((U x ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp))
            (Φ_x x) := by
        let W : unitaryGroup ((X × ιA) × (Y × ιB)) ℂ :=
          ⟨(1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y,
            Matrix.kronecker_mem_unitary (one_mem _) (hV y)⟩
        have h1 : WithLp.toLp 2 ((U x ⊗ₖ V y) *ᵥ Φ.ofLp) =
            unitaryEquiv W
              (WithLp.toLp 2 ((U x ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp)) := by
          ext pq
          rw [unitaryEquiv_apply]
          change ((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq = _
          rw [hfactor, Matrix.mulVec_mulVec]
        have h2 : WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) =
            unitaryEquiv W (Φ_x x) := by
          ext pq; rw [unitaryEquiv_apply]
        rw [h1, h2]
        exact LinearIsometryEquiv.inner_map_map (unitaryEquiv W) _ _
      rw [← hunit_in, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun pq _ => ?_
      dsimp only [Γ₁, Γ₂]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, map_mul]
      have hsc : Real.sqrt ((qX x).toReal * (pY y).toReal) *
          Real.sqrt ((pX x).toReal * (pY y).toReal) =
          Real.sqrt ((pX x).toReal * (qX x).toReal) * (pY y).toReal := by
        rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
          Real.sqrt_mul ENNReal.toReal_nonneg]
        calc Real.sqrt (qX x).toReal * Real.sqrt (pY y).toReal *
              (Real.sqrt (pX x).toReal * Real.sqrt (pY y).toReal)
            = Real.sqrt (pX x).toReal * Real.sqrt (qX x).toReal *
                (Real.sqrt (pY y).toReal * Real.sqrt (pY y).toReal) := by ring
          _ = Real.sqrt (pX x).toReal * Real.sqrt (qX x).toReal * (pY y).toReal := by
                rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
      calc ((Real.sqrt ((qX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
              (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq *
            (((Real.sqrt ((pX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
              star (((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq))
          = (((Real.sqrt ((qX x).toReal * (pY y).toReal) *
                Real.sqrt ((pX x).toReal * (pY y).toReal) : ℝ) : ℂ)) *
              ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq *
                star (((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq)) := by push_cast; ring
        _ = ((Real.sqrt ((pX x).toReal * (qX x).toReal) * (pY y).toReal : ℝ) : ℂ) *
              ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) pq *
                star (((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq)) := by rw [hsc]
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    have hre : ∀ y : Y,
        (((Real.sqrt ((pX x).toReal * (qX x).toReal) * (pY y).toReal : ℝ) : ℂ) *
          inner ℂ (WithLp.toLp 2 ((U x ⊗ₖ (1 : Matrix (Y × ιB) (Y × ιB) ℂ)) *ᵥ Φ.ofLp))
            (Φ_x x)).re =
        (pY y).toReal * (Real.sqrt ((pX x).toReal * (qX x).toReal) *
          rootFidelity (ρB_of x) (partialTraceLeft (pureState Φ))) := fun y => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hU_in x]
      ring
    simp_rw [hre, ← Finset.sum_mul, Probability.PMF.sum_toReal pY, one_mul]
  -- Step 2: exact inner product `Re⟨Γ₂, Γ₃⟩ = ∑ y, √(pY y * qY y) * rootFidelity (ρA_of y) σA`.
  have hin23 : (inner ℂ Γ₂ Γ₃).re =
      ∑ y : Y, Real.sqrt ((pY y).toReal * (qY y).toReal) *
        rootFidelity (ρA_of y) (partialTraceRight (pureState Φ)) := by
    have hdot : inner ℂ Γ₂ Γ₃ =
        ∑ y : Y, ((Real.sqrt ((pY y).toReal * (qY y).toReal) : ℝ) : ℂ) *
          inner ℂ (WithLp.toLp 2 (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp))
            (Φ_y y) := by
      conv_lhs =>
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      conv_rhs =>
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      -- Match each `x` block!
      have hterm_x :
          ∑ pA : ιA, ∑ q : Y × ιB,
            Γ₃.ofLp ((x, y), ((x, pA), q)) * star (Γ₂.ofLp ((x, y), ((x, pA), q))) =
          ∑ pA : ιA, ∑ q : Y × ιB,
            ((Real.sqrt ((pY y).toReal * (qY y).toReal) : ℝ) : ℂ) *
              ((Φ_y y).ofLp ((x, pA), q) *
                star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp) ((x, pA), q))) := by
        refine Finset.sum_congr rfl fun pA _ => Finset.sum_congr rfl fun q _ => ?_
        -- First compute `(((1 ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) ((x, pA), q))`!
        have hblock : ∀ w : EuclideanSpace ℂ ((X × ιA) × (Y × ιB)),
            (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ w.ofLp) ((x, pA), q) =
              ∑ q' : Y × ιB, V y q q' * w.ofLp ((x, pA), q') := by
          intro w
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, pA)]
          · simp
          · intro p' _ hp'; simp [Ne.symm hp']
          · intro h; exact absurd (Finset.mem_univ _) h
        by_cases hqy : q.1 = y
        · by_cases hxpos : 0 < (qX x).toReal
          · by_cases hypos : 0 < (qY y).toReal
            · have hΦx_eq :
                  (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ (Φ_x x).ofLp) ((x, pA), q) =
                  (((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) *
                    (((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp) ((x, pA), q) := by
                rw [hblock (Φ_x x), hblock Φ, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q' _ => ?_
                simp only [Φ_x, hxpos, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, ↓reduceIte]
                ring
              have hΦy_eq : (Φ_y y).ofLp ((x, pA), q) =
                  (((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) * Φ.ofLp ((x, pA), q) := by
                simp only [Φ_y, hypos, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, hqy,
                  ↓reduceIte]
              dsimp only [Γ₂, Γ₃]
              simp only [hqy, and_self, ↓reduceIte, hΦx_eq, hΦy_eq, star_mul',
                Complex.star_def, Complex.conj_ofReal]
              have hsc1 : Real.sqrt ((qX x).toReal * (pY y).toReal) *
                  (Real.sqrt (qX x).toReal)⁻¹ = Real.sqrt (pY y).toReal := by
                rw [Real.sqrt_mul hxpos.le]
                have hs := (Real.sqrt_pos.mpr hxpos).ne'
                field_simp [hs]
              have hsc2 : Real.sqrt ((pY y).toReal * (qY y).toReal) *
                  (Real.sqrt (qY y).toReal)⁻¹ = Real.sqrt (pY y).toReal := by
                rw [Real.sqrt_mul ENNReal.toReal_nonneg]
                have hs := (Real.sqrt_pos.mpr hypos).ne'
                field_simp [hs]
              calc Φ.ofLp ((x, pA), q) *
                    (((Real.sqrt ((qX x).toReal * (pY y).toReal) : ℝ) : ℂ) *
                      ((((Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ) *
                        star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp)
                          ((x, pA), q))))
                  = (((Real.sqrt ((qX x).toReal * (pY y).toReal) *
                        (Real.sqrt (qX x).toReal)⁻¹ : ℝ) : ℂ)) *
                      (Φ.ofLp ((x, pA), q) *
                        star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp)
                          ((x, pA), q))) := by push_cast; ring
                _ = ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
                      (Φ.ofLp ((x, pA), q) *
                        star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp)
                          ((x, pA), q))) := by rw [hsc1]
                _ = (((Real.sqrt ((pY y).toReal * (qY y).toReal) *
                        (Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ)) *
                      (Φ.ofLp ((x, pA), q) *
                        star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp)
                          ((x, pA), q))) := by rw [hsc2]
                _ = ((Real.sqrt ((pY y).toReal * (qY y).toReal) : ℝ) : ℂ) *
                      ((((Real.sqrt (qY y).toReal)⁻¹ : ℝ) : ℂ) * Φ.ofLp ((x, pA), q) *
                        star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp)
                          ((x, pA), q))) := by push_cast; ring
            · have hy0 : (qY y).toReal = 0 := le_antisymm (not_lt.mp hypos) ENNReal.toReal_nonneg
              have hval0 : Φ.ofLp ((x, pA), q) = 0 := by
                have hsum0 : ∑ x' : X, qXY_fn (x', y) = 0 := by rw [← hqY_toReal, hy0]
                have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hqXY_nn (x', y))).mp hsum0
                  x (Finset.mem_univ _)
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg
                  (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 pA
                    (Finset.mem_univ _)
                have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
                  q.2 (Finset.mem_univ _)
                rw [← hqy] at h3
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
              simp [Γ₃, hqy, hval0, hy0]
          · have hx0 : (qX x).toReal = 0 := le_antisymm (not_lt.mp hxpos) ENNReal.toReal_nonneg
            have hval0 : Φ.ofLp ((x, pA), q) = 0 := by
              have hsum0 : ∑ y' : Y, qXY_fn (x, y') = 0 := by rw [← hqX_toReal, hx0]
              have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hqXY_nn (x, y'))).mp hsum0
                q.1 (Finset.mem_univ _)
              have h2 := (Finset.sum_eq_zero_iff_of_nonneg
                (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 pA
                  (Finset.mem_univ _)
              have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
                q.2 (Finset.mem_univ _)
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
            have hΦy_val : (Φ_y y).ofLp ((x, pA), q) = 0 := by
              dsimp only [Φ_y]; split_ifs <;> simp [hval0]
            simp [Γ₂, Γ₃, hx0, hval0, hΦy_val]
        · by_cases hypos : 0 < (qY y).toReal
          · simp [Γ₃, hqy, Φ_y, hypos]
          · have hy0 : (qY y).toReal = 0 := le_antisymm (not_lt.mp hypos) ENNReal.toReal_nonneg
            simp [Γ₃, hqy, hy0]
      have hfull_x :
          ∑ p : X × ιA, ∑ q : Y × ιB,
            Γ₃.ofLp ((x, y), (p, q)) * star (Γ₂.ofLp ((x, y), (p, q))) =
          ∑ pA : ιA, ∑ q : Y × ιB,
            Γ₃.ofLp ((x, y), ((x, pA), q)) * star (Γ₂.ofLp ((x, y), ((x, pA), q))) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun pA _ => Finset.sum_eq_zero fun q _ => ?_
          simp [Γ₃, hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ∑ pq : (X × ιA) × (Y × ιB),
              inner ℂ (Γ₂.ofLp ((x, y), pq)) (Γ₃.ofLp ((x, y), pq))
          = ∑ p : X × ιA, ∑ q : Y × ιB,
              Γ₃.ofLp ((x, y), (p, q)) * star (Γ₂.ofLp ((x, y), (p, q))) := by
            rw [Fintype.sum_prod_type]; rfl
        _ = ∑ pA : ιA, ∑ q : Y × ιB,
              ((Real.sqrt ((pY y).toReal * (qY y).toReal) : ℝ) : ℂ) *
                ((Φ_y y).ofLp ((x, pA), q) *
                  star ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp) ((x, pA), q))) :=
            hfull_x.trans hterm_x
        _ = ((Real.sqrt ((pY y).toReal * (qY y).toReal) : ℝ) : ℂ) *
              ∑ pA : ιA, ∑ q : Y × ιB,
                inner ℂ ((((1 : Matrix (X × ιA) (X × ιA) ℂ) ⊗ₖ V y) *ᵥ Φ.ofLp) ((x, pA), q))
                  ((Φ_y y).ofLp ((x, pA), q)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pA _ => ?_
            rw [Finset.mul_sum]; rfl
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hV_in y]
  -- Step 3: Norm bounds `‖Γ₁ - Γ₂‖ ≤ √D_A` and `‖Γ₂ - Γ₃‖ ≤ √D_B`.
  have h12_le : ‖Γ₁ - Γ₂‖ ≤
      Real.sqrt (relativeEntropyReal (classicalQuantumState qX ρB_of)
        (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ)))) := by
    have hsq : ‖Γ₁ - Γ₂‖ ^ 2 ≤
        relativeEntropyReal (classicalQuantumState qX ρB_of)
          (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ))) := by
      have hnorm : ‖Γ₁ - Γ₂‖ ^ 2 = 2 * (1 - (inner ℂ Γ₁ Γ₂).re) := by
        rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hΓ₁_norm, hΓ₂_norm]; ring
      rw [hnorm, hin12]
      exact two_mul_one_sub_sum_sqrt_rootFidelity_le qX pX hρB_dm hσB_dm hsuppX hS_B
    calc ‖Γ₁ - Γ₂‖ = Real.sqrt (‖Γ₁ - Γ₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
  have h23_le : ‖Γ₂ - Γ₃‖ ≤
      Real.sqrt (relativeEntropyReal (classicalQuantumState qY ρA_of)
        (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ)))) := by
    have hsq : ‖Γ₂ - Γ₃‖ ^ 2 ≤
        relativeEntropyReal (classicalQuantumState qY ρA_of)
          (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ))) := by
      have hnorm : ‖Γ₂ - Γ₃‖ ^ 2 = 2 * (1 - (inner ℂ Γ₂ Γ₃).re) := by
        rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hΓ₂_norm, hΓ₃_norm]; ring
      rw [hnorm, hin23]
      exact two_mul_one_sub_sum_sqrt_rootFidelity_le qY pY hρA_dm hσA_dm hsuppY hS_A
    calc ‖Γ₂ - Γ₃‖ = Real.sqrt (‖Γ₂ - Γ₃‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
  -- Step 4: Winning probability on `Γ₁` is `≤ G.quantumValue`, on `Γ₃` is `winProb Φ`.
  let WinSet : Finset ((X × Y) × ((X × ιA) × (Y × ιB))) :=
    Finset.univ.filter fun z => G.accepts z.1.1 z.1.2 (getA z.2.1.2) (getB z.2.2.2)
  have hΓ₃_win : ∑ z ∈ WinSet, POVM.basis.densityProb (pureState Γ₃) z =
      ∑ x : X, ∑ y : Y, ∑ pA : ιA, ∑ pB : ιB,
        if G.accepts x y (getA pA) (getB pB) then ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2 else 0 := by
    have hprob : ∀ z : (X × Y) × ((X × ιA) × (Y × ιB)),
        POVM.basis.densityProb (pureState Γ₃) z = ‖Γ₃.ofLp z‖ ^ 2 := fun z => by
      rw [POVM.densityProb_pureState, POVM.prob_basis]
    simp_rw [hprob]
    dsimp only [WinSet]
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun pA _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun pB _ => by simp [Γ₃]
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun pB _ => by simp [Γ₃, hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun pA _ => Finset.sum_eq_zero fun q _ => by simp [Γ₃, hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Build valid `QuantumStrategy` from `(Φ, U, V, getA, getB)` whose winning prob equals `Γ₁`!
  let MA : POVM A (X × ιA) := POVM.basis.map fun p => getA p.2
  let MB : POVM B (Y × ιB) := POVM.basis.map fun q => getB q.2
  let S : QuantumStrategy X Y A B (X × ιA) (Y × ιB) :=
    { state := Φ
      norm_state := hΦ
      alice := fun x => MA.comap (U x) (hU x)
      bob := fun y => MB.comap (V y) (hV y) }
  have hΓ₁_win : ∑ z ∈ WinSet, POVM.basis.densityProb (pureState Γ₁) z = G.quantumWinProb S := by
    have hprob : ∀ z : (X × Y) × ((X × ιA) × (Y × ιB)),
        POVM.basis.densityProb (pureState Γ₁) z = ‖Γ₁.ofLp z‖ ^ 2 := fun z => by
      rw [POVM.densityProb_pureState, POVM.prob_basis]
    simp_rw [hprob]
    dsimp only [WinSet]
    rw [Finset.sum_filter]
    rw [TwoProverGame.quantumWinProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hq_eq : (G.questions (x, y)).toReal = (pX x).toReal * (pY y).toReal := by
      rw [hG, Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    rw [hq_eq]
    have hterm : ∀ pq : (X × ιA) × (Y × ιB),
        ‖Γ₁.ofLp ((x, y), pq)‖ ^ 2 =
          (pX x).toReal * (pY y).toReal * ‖((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq‖ ^ 2 := fun pq => by
      dsimp only [Γ₁]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    simp_rw [hterm, ← mul_ite_zero, ← Finset.mul_sum]
    congr 1
    -- Show `∑ pq, if G.accepts x y (getA pq.1.2) (getB pq.2.2) then ‖((U x ⊗ₖ V y) *ᵥ Φ) pq‖² =
    --       ∑ a, ∑ b, if G.accepts x y a b then S.prob x y a b`.
    have hSprob : ∀ a b,
        (star S.state.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re =
          ∑ pq : (X × ιA) × (Y × ιB),
            if getA pq.1.2 = a ∧ getB pq.2.2 = b then
              ‖((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq‖ ^ 2
            else 0 := by
      intro a b
      change (star Φ.ofLp ⬝ᵥ (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ Φ.ofLp)).re = _
      have hconj : (S.alice x).effect a ⊗ₖ (S.bob y).effect b =
          (U x ⊗ₖ V y)ᴴ * (MA.effect a ⊗ₖ MB.effect b) * (U x ⊗ₖ V y) := by
        simp only [S, POVM.comap, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
      set w := (U x ⊗ₖ V y) *ᵥ Φ.ofLp
      have hMeff : ∀ (p q : (X × ιA) × (Y × ιB)),
          (MA.effect a ⊗ₖ MB.effect b) p q =
            if p = q ∧ getA p.1.2 = a ∧ getB p.2.2 = b then (1 : ℂ) else 0 := by
        intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
        have hMA : MA.effect a p₁ q₁ = if p₁ = q₁ ∧ getA p₁.2 = a then (1 : ℂ) else 0 := by
          simp only [MA, POVM.map_effect, Matrix.sum_apply, POVM.basis_effect, Matrix.single_apply]
          by_cases h : p₁ = q₁ ∧ getA p₁.2 = a
          · rcases h with ⟨rfl, hga⟩
            rw [Finset.sum_eq_single p₁]
            · simp [hga]
            · intro r _ hr; simp [hr]
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hga⟩) hmem
          · simp only [h, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hnot : ¬ (r = p₁ ∧ r = q₁) := by
              rintro ⟨rfl, rfl⟩
              exact h ⟨rfl, (Finset.mem_filter.mp hr).2⟩
            simp [hnot]
        have hMB : MB.effect b p₂ q₂ = if p₂ = q₂ ∧ getB p₂.2 = b then (1 : ℂ) else 0 := by
          simp only [MB, POVM.map_effect, Matrix.sum_apply, POVM.basis_effect, Matrix.single_apply]
          by_cases h : p₂ = q₂ ∧ getB p₂.2 = b
          · rcases h with ⟨rfl, hgb⟩
            rw [Finset.sum_eq_single p₂]
            · simp [hgb]
            · intro r _ hr; simp [hr]
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hgb⟩) hmem
          · simp only [h, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr => ?_
            have hnot : ¬ (r = p₂ ∧ r = q₂) := by
              rintro ⟨rfl, rfl⟩
              exact h ⟨rfl, (Finset.mem_filter.mp hr).2⟩
            simp [hnot]
        rw [Matrix.kroneckerMap_apply, hMA, hMB]
        by_cases hp : (p₁, p₂) = (q₁, q₂)
        · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          by_cases ha : getA p₁.2 = a <;> by_cases hb : getB p₂.2 = b <;> simp [ha, hb]
        · have hnot : ¬ (p₁ = q₁ ∧ p₂ = q₂) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
          by_cases h1 : p₁ = q₁
          · have h2 : p₂ ≠ q₂ := fun h2 => hnot ⟨h1, h2⟩
            simp [hp, h2]
          · simp [hp, h1]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [Finset.sum_eq_single pq]
      · rw [hMeff pq pq]
        by_cases h : getA pq.1.2 = a ∧ getB pq.2.2 = b
        · simp only [h, true_and, ↓reduceIte, one_mul]
          rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        · simp [h]
      · intro pq' _ hpq'
        rw [hMeff pq pq']
        simp [Ne.symm hpq']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hSprob]
    -- Collapse `∑ a, ∑ b, if G.accepts x y a b then ∑ pq, if getA = a ∧ getB = b ...`!
    trans (∑ pq : (X × ιA) × (Y × ιB), ∑ a : A, ∑ b : B,
      if G.accepts x y a b then
        if getA pq.1.2 = a ∧ getB pq.2.2 = b then ‖((U x ⊗ₖ V y) *ᵥ Φ.ofLp) pq‖ ^ 2 else 0
      else 0)
    · refine Finset.sum_congr rfl fun pq _ => ?_
      rw [Finset.sum_eq_single (getA pq.1.2)]
      · rw [Finset.sum_eq_single (getB pq.2.2)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hacc : G.accepts x y a b <;> simp [hacc]
  have htd := POVM.abs_sum_densityProb_sub_le_traceDistance POVM.basis WinSet
    (isDensityMatrix_pureState hΓ₃_norm) (isDensityMatrix_pureState hΓ₁_norm)
  rw [hΓ₃_win, hΓ₁_win] at htd
  have hsub : (∑ x : X, ∑ y : Y, ∑ pA : ιA, ∑ pB : ιB,
      if G.accepts x y (getA pA) (getB pB) then ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2 else 0) -
      G.quantumWinProb S ≤ traceDistance (pureState Γ₃) (pureState Γ₁) :=
    (le_abs_self _).trans htd
  calc (∑ x : X, ∑ y : Y, ∑ pA : ιA, ∑ pB : ιB,
          if G.accepts x y (getA pA) (getB pB) then ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2 else 0) -
        G.quantumValue
      ≤ (∑ x : X, ∑ y : Y, ∑ pA : ιA, ∑ pB : ιB,
          if G.accepts x y (getA pA) (getB pB) then ‖Φ.ofLp ((x, pA), (y, pB))‖ ^ 2 else 0) -
        G.quantumWinProb S := by linarith [G.quantumWinProb_le_quantumValue S]
    _ ≤ traceDistance (pureState Γ₃) (pureState Γ₁) := hsub
    _ ≤ traceDistance (pureState Γ₃) (pureState Γ₂) +
          traceDistance (pureState Γ₂) (pureState Γ₁) :=
        traceDistance_triangle _ _ _
    _ = traceDistance (pureState Γ₁) (pureState Γ₂) +
          traceDistance (pureState Γ₂) (pureState Γ₃) := by
        rw [traceDistance_comm (pureState Γ₃) (pureState Γ₂),
          traceDistance_comm (pureState Γ₂) (pureState Γ₁), add_comm]
    _ ≤ ‖Γ₁ - Γ₂‖ + ‖Γ₂ - Γ₃‖ :=
        add_le_add (traceDistance_pureState_le_norm_sub hΓ₁_norm hΓ₂_norm)
          (traceDistance_pureState_le_norm_sub hΓ₂_norm hΓ₃_norm)
    _ ≤ Real.sqrt (relativeEntropyReal (classicalQuantumState qX ρB_of)
          (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ)))) +
        Real.sqrt (relativeEntropyReal (classicalQuantumState qY ρA_of)
          (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ)))) :=
        add_le_add h12_le h23_le

end Papers.arxiv_2505_16457
