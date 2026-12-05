module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_08658.Problem

/-!
# Attack-Free Decentralized Online Resource Allocation (`arXiv:2508.08658`)

Formalizes the convergence analysis of Algorithm 1 (Section 5.1 and Appendix B) of Runhua Wang,
Qing Ling, Hoi-To Wai, and Zhi Tian, *Byzantine-Resilient Decentralized Online Resource
Allocation* (`arXiv:2508.08658`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

- `lemma_fourteen`, `alg1Dual_norm_le`: uniform dual norm bound (`\label{lemma7}`).
- `lemma_fifteen`, `lemma_fifteen_at`: dual consensus error bound (`\label{lemma8}`).
- `lemma_sixteen`: averaged dual drift inequality (`\label{lemma9}`, per `\label{proof-l9-5}`).
- `alg1_saddle_bound`, `alg1_regret_bound`, `alg1_violation_bound`: finite-horizon bounds.
- `theorem_one`: sublinear dynamic regret and constraint violation (`\label{t1}`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Algebraic and Norm Helpers -/

section Helpers

private theorem sum_Icc_sub_succ (f : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (f (t + 1) - f t) = f (T + 1) - f 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) : frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNorm_def]; open scoped Matrix.Norms.Frobenius in exact norm_smul c A

private theorem frobNorm_add_sq_le {m n : Type*} [Fintype m] [Fintype n]
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (A B : Matrix m n ℝ) :
    frobNorm (A + B) ^ 2 ≤ (1 - u)⁻¹ * frobNorm A ^ 2 + u⁻¹ * frobNorm B ^ 2 := by
  have htri : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
    rw [frobNorm_def, frobNorm_def, frobNorm_def]
    open scoped Matrix.Norms.Frobenius in exact norm_add_le A B
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hq : 0 ≤ (u * frobNorm A - (1 - u) * frobNorm B) ^ 2 / (u * (1 - u)) := by positivity
  linarith [show (1 - u)⁻¹ * frobNorm A ^ 2 + u⁻¹ * frobNorm B ^ 2 -
    (frobNorm A + frobNorm B) ^ 2 = (u * frobNorm A - (1 - u) * frobNorm B) ^ 2 /
      (u * (1 - u)) by field_simp [hu0.ne', h1u.ne']; ring]

private theorem mul_le_quarter_inv_add {α a b : ℝ} (hα : 0 < α) :
    a * b ≤ (4 * α)⁻¹ * a ^ 2 + α * b ^ 2 := by
  have h0 : 0 ≤ ((2 * α)⁻¹ * a - b) ^ 2 * α := by positivity
  linarith [show ((2 * α)⁻¹ * a - b) ^ 2 * α = ((4 * α)⁻¹ * a ^ 2 + α * b ^ 2) - a * b by
    field_simp [hα.ne']; ring]

private theorem norm_sub_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v w : E) :
    ‖u - w‖ ^ 2 - ‖w - v‖ ^ 2 = ⟪u - v, (u - w) + (v - w)⟫_ℝ := by
  conv_lhs => rw [show u - w = (u - v) + (v - w) by abel, norm_add_sq_real, norm_sub_rev w v]
  rw [show (u - w) + (v - w) = (u - v) + (2 : ℝ) • (v - w) by module,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring

private theorem avgVec_norm_le {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    {x : V → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hx : ∀ i, ‖x i‖ ≤ B) : ‖avgVec x‖ ≤ B := by
  have hM : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hx i))
    (inv_nonneg.mpr hM.le)).trans_eq (by simp [hM.ne'])

private theorem gtilde_alg1Primal_norm_le {V : Type*} [Fintype V] {d : ℕ}
    {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : ℕ → EuclideanSpace ℝ (Fin d)} {H : Finset V} {F R φ ψTilde ψ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (hD0 : D 0 = 0)
    (Etilde : Matrix V V ℝ) (α β θ : ℝ) (t : ℕ) (i : V) :
    ‖Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)‖ ≤ ψTilde := by
  cases t with
  | zero => simp [Gtilde_def, hD0, h1.ψTilde_pos.le]
  | succ k => exact h1.gtilde_bound i (k + 1) _ (alg1Primal_mem h1.omega_nonempty
      (fun j ↦ (h1.omega_compact j).isClosed) h1.omega_convex C D Etilde α β θ (Nat.succ_pos k) i)

private theorem sum_coe_eq {V α : Type*} [Fintype V] [AddCommMonoid α]
    (f : ↥(Finset.univ : Finset V) → α) (g : V → α) (h : ∀ i, f i = g i.1) :
    ∑ i : ↥(Finset.univ : Finset V), f i = ∑ i : V, g i :=
  Fintype.sum_equiv ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ f g h

private noncomputable def alg1Rhs {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d))) (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ) (R φ ψTilde κtilde α β θ : ℝ)
    (Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  (R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
      ‖Pstar t i - Pstar (t - 1) i‖ +
    (1 / (2 * α)) * ∑ i : ↥(Finset.univ : Finset V),
      ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 +
    φ ^ 2 * (Fintype.card V : ℝ) * α * (T : ℝ) +
    (4 * ψTilde ^ 2 * (Fintype.card V : ℝ) / ((1 - κtilde) * Real.sqrt (1 - κtilde)) +
      2 * ψTilde ^ 2 * (Fintype.card V : ℝ)) * β * (T : ℝ) +
    ψTilde ^ 2 / (Fintype.card V : ℝ) * (α * (T : ℝ) / θ ^ 2)

private theorem alg1Rhs_nonneg {V : Type*} [Fintype V] {d : ℕ}
    (Ω : V → Set (EuclideanSpace ℝ (Fin d))) (C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ℕ → EuclideanSpace ℝ (Fin d)) (Etilde : Matrix V V ℝ)
    {R φ ψTilde κtilde α β θ : ℝ} (hR : 0 ≤ R) (hκ : κtilde ≤ 1) (hα : 0 < α) (hβ : 0 ≤ β)
    (Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ alg1Rhs Ω C D Etilde R φ ψTilde κtilde α β θ Pstar T := by
  have h1κ := sub_nonneg.mpr hκ
  have hs1 := Finset.sum_nonneg (s := Finset.Icc 1 T) fun t _ ↦
    Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (Pstar t i - Pstar (t - 1) i)
  have hs2 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    sq_nonneg ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖
  dsimp only [alg1Rhs]; positivity

private theorem rpow_mul_le_rpow {x a b e : ℝ} (hx : 1 ≤ x) (hle : a + b ≤ e) :
    x ^ a * x ^ b ≤ x ^ e := by
  rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx hle

end Helpers

section AttackFreeAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {G : SimpleGraph V} {H : Finset V} {Ω : V → Set (EuclideanSpace ℝ (Fin d))}
  {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {D : ℕ → EuclideanSpace ℝ (Fin d)}
  {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ} {F R φ ψTilde ψ κtilde κ : ℝ}

/-! ### 2. Supporting Lemmas 7–9 (`lemma_fourteen`–`lemma_sixteen`) -/

/-- Lemma 7 (`\label{lemma7}`): uniform dual norm bound for Algorithm 1. -/
theorem lemma_fourteen {α β θ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1) (t : ℕ) (i : V) :
    ‖alg1DualHalf Ω C D Etilde α β θ t i‖ ≤ ψTilde / θ ∧
      ‖alg1Dual Ω C D Etilde α β θ (t + 1) i‖ ≤ ψTilde / θ := by
  have hnonneg : 0 ≤ ψTilde / θ := div_nonneg h1.ψTilde_pos.le hθ.le
  induction t generalizing i with
  | zero => simp [alg1DualHalf_def, Gtilde_def, hD0, alg1Dual_one Ω C hD0 Etilde α β θ i, hnonneg]
  | succ k ih =>
      have hhalf : ∀ j : V, ‖alg1DualHalf Ω C D Etilde α β θ (k + 1) j‖ ≤ ψTilde / θ := fun j ↦ by
        rw [show alg1DualHalf Ω C D Etilde α β θ (k + 1) j =
            (1 - β * θ) • alg1Dual Ω C D Etilde α β θ (k + 1) j +
              β • Gtilde V D (k + 1) (alg1Primal Ω C D Etilde α β θ (k + 1) j) by
          rw [alg1DualHalf_def]; module]
        have hg := gtilde_alg1Primal_norm_le h1 hD0 Etilde α β θ (k + 1) j; have hd := (ih j).2
        have htri : ‖(1 - β * θ) • alg1Dual Ω C D Etilde α β θ (k + 1) j +
              β • Gtilde V D (k + 1) (alg1Primal Ω C D Etilde α β θ (k + 1) j)‖ ≤
            (1 - β * θ) * (ψTilde / θ) + β * ψTilde := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβθ),
            Real.norm_of_nonneg hβ.le]; gcongr
        exact htri.trans_eq (by field_simp [hθ.ne']; ring)
      refine ⟨hhalf i, ?_⟩; rw [alg1Dual_succ]; have hds := h2.Etilde_doublyStochastic
      calc ‖∑ j : V, Etilde i j • alg1DualHalf Ω C D Etilde α β θ (k + 1) j‖
          ≤ ∑ j : V, Etilde i j * (ψTilde / θ) := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
              exact mul_le_mul_of_nonneg_left (hhalf j) (nonneg_of_mem_doublyStochastic hds))
        _ = ψTilde / θ := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hds i, one_mul]

/-- Companion bound to `lemma_fourteen` for `alg1Dual ... t i` at all times `t : ℕ`. -/
theorem alg1Dual_norm_le {α β θ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1) (t : ℕ) (i : V) :
    ‖alg1Dual Ω C D Etilde α β θ t i‖ ≤ ψTilde / θ := by
  cases t with
  | zero => simp [alg1Dual_zero, div_nonneg h1.ψTilde_pos.le hθ.le]
  | succ k => exact (lemma_fourteen h1 h2 hD0 hβ hθ hβθ k i).2

/-- General-time form of Lemma 8 (`\label{lemma8}`): dual consensus error at time `t`. -/
theorem lemma_fifteen_at {α β θ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1) (t : ℕ) :
    frobNorm (dualMat (alg1Dual Ω C D Etilde α β θ t) -
        avgMat V * dualMat (alg1Dual Ω C D Etilde α β θ t)) ^ 2 ≤
      4 * β ^ 2 * ψTilde ^ 2 * (Fintype.card V : ℝ) / (1 - κtilde) ^ 3 := by
  have hne : Nonempty V := h2.nonempty_V
  let M : ℝ := (Fintype.card V : ℝ); let epsTilde : ℝ := 1 - κtilde
  have hκ0 := h2.κtilde_nonneg; have heps_pos : 0 < epsTilde := sub_pos.mpr h2.κtilde_lt_one
  have heps_sq_le : epsTilde ^ 2 ≤ 1 := by nlinarith [sub_le_self (1 : ℝ) hκ0]
  have hJE := avgMat_mul_of_doublyStochastic h2.Etilde_doublyStochastic
  have hEJ := mul_avgMat_of_doublyStochastic h2.Etilde_doublyStochastic
  have hJJ : avgMat V * avgMat V = avgMat V := @avgMat_mul_self V _ hne
  have hdecomp : ∀ X : Matrix V (Fin d) ℝ,
      Etilde * X - avgMat V * (Etilde * X) = (Etilde - avgMat V) * (X - avgMat V * X) := fun X ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEJ, hJE, hJJ]; abel
  let u : ℝ := epsTilde / (1 + epsTilde)
  have hu0 : 0 < u := div_pos heps_pos (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let dseq : ℕ → ℝ := fun s ↦ frobNorm (dualMat (alg1Dual Ω C D Etilde α β θ s) -
      avgMat V * dualMat (alg1Dual Ω C D Etilde α β θ s)) ^ 2
  change dseq t ≤ 4 * β ^ 2 * ψTilde ^ 2 * M / epsTilde ^ 3
  induction t with
  | zero =>
      rw [show dseq 0 = 0 by simp [dseq, frobNorm_center_dualMat_sq, avgVec_def]]; positivity
  | succ k ih =>
      let Lam := dualMat (alg1Dual Ω C D Etilde α β θ k)
      let g : V → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ Gtilde V D k (alg1Primal Ω C D Etilde α β θ k i)
      let Gmat := dualMat g
      have hHalf : dualMat (alg1DualHalf Ω C D Etilde α β θ k) = (1 - β * θ) • Lam + β • Gmat := by
        rw [← dualMat_smul, ← dualMat_smul, ← dualMat_add]
        congr 1; funext i; rw [alg1DualHalf_def]; module
      have hsplit : dualMat (alg1Dual Ω C D Etilde α β θ (k + 1)) -
            avgMat V * dualMat (alg1Dual Ω C D Etilde α β θ (k + 1)) =
          (1 - β * θ) • ((Etilde - avgMat V) * (Lam - avgMat V * Lam)) +
            β • ((Etilde - avgMat V) * (Gmat - avgMat V * Gmat)) := by
        rw [show dualMat (alg1Dual Ω C D Etilde α β θ (k + 1)) =
            Etilde * dualMat (alg1DualHalf Ω C D Etilde α β θ k) by rw [mul_dualMat]; rfl,
          hHalf, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul, show (1 - β * θ) • (Etilde * Lam) + β • (Etilde * Gmat) -
            ((1 - β * θ) • (avgMat V * (Etilde * Lam)) + β • (avgMat V * (Etilde * Gmat))) =
            (1 - β * θ) • (Etilde * Lam - avgMat V * (Etilde * Lam)) +
              β • (Etilde * Gmat - avgMat V * (Etilde * Gmat)) by module, hdecomp Lam, hdecomp Gmat]
      have hop : l2OpNorm (Etilde - avgMat V) ^ 2 = κtilde := h2.κtilde_def.symm
      have hterm1 : frobNorm ((1 - β * θ) • ((Etilde - avgMat V) * (Lam - avgMat V * Lam))) ^ 2 ≤
          κtilde * dseq k := by
        have h1b_sq : (1 - β * θ) ^ 2 ≤ 1 := by nlinarith [mul_pos hβ hθ, sub_nonneg.mpr hβθ]
        rw [frobNorm_smul, abs_of_nonneg (sub_nonneg.mpr hβθ), mul_pow]
        have hmul := (frobNorm_mul_sq_le (Etilde - avgMat V) (Lam - avgMat V * Lam)).trans_eq
          (by rw [hop])
        exact (mul_le_mul h1b_sq hmul (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hG_frob : frobNorm (Gmat - avgMat V * Gmat) ^ 2 ≤ 4 * ψTilde ^ 2 * M := by
        dsimp only [Gmat]; rw [frobNorm_center_dualMat_sq]
        have hg_avg := @avgVec_norm_le V _ hne d g ψTilde
          (gtilde_alg1Primal_norm_le h1 hD0 Etilde α β θ k)
        refine (Finset.sum_le_sum (g := fun _ ↦ 4 * ψTilde ^ 2) fun i _ ↦ ?_).trans_eq
          (by simp [M]; ring)
        have hgi := gtilde_alg1Primal_norm_le h1 hD0 Etilde α β θ k i
        have htri : ‖g i - avgVec g‖ ≤ 2 * ψTilde := (norm_sub_le _ _).trans (by linarith)
        linarith [pow_le_pow_left₀ (norm_nonneg (g i - avgVec g)) htri 2]
      have hterm2 : frobNorm (β • ((Etilde - avgMat V) * (Gmat - avgMat V * Gmat))) ^ 2 ≤
          β ^ 2 * κtilde * (4 * ψTilde ^ 2 * M) := by
        rw [frobNorm_smul, abs_of_nonneg hβ.le, mul_pow]
        have hmul := (frobNorm_mul_sq_le (Etilde - avgMat V) (Gmat - avgMat V * Gmat)).trans_eq
          (by rw [hop])
        exact (mul_le_mul_of_nonneg_left (hmul.trans (mul_le_mul_of_nonneg_left hG_frob hκ0))
          (sq_nonneg _)).trans_eq (by ring)
      have hc1 : (1 - u)⁻¹ * κtilde = 1 - epsTilde ^ 2 := by
        dsimp only [u, epsTilde]; field_simp [show 1 + (1 - κtilde) ≠ 0 by linarith]; ring
      have hc2 : u⁻¹ * κtilde ≤ 1 / epsTilde := by
        rw [show u⁻¹ * κtilde = (1 - epsTilde ^ 2) / epsTilde by
          dsimp only [u, epsTilde]; field_simp [heps_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg epsTilde]) heps_pos.le
      have hs := frobNorm_add_sq_le hu0 hu1
        ((1 - β * θ) • ((Etilde - avgMat V) * (Lam - avgMat V * Lam)))
        (β • ((Etilde - avgMat V) * (Gmat - avgMat V * Gmat)))
      rw [← hsplit] at hs
      calc dseq (k + 1)
          ≤ ((1 - u)⁻¹ * κtilde) * dseq k + (u⁻¹ * κtilde) * (4 * β ^ 2 * ψTilde ^ 2 * M) :=
            hs.trans ((add_le_add
              (mul_le_mul_of_nonneg_left hterm1 (inv_nonneg.mpr (sub_nonneg.mpr hu1.le)))
              (mul_le_mul_of_nonneg_left hterm2 (inv_nonneg.mpr hu0.le))).trans_eq (by ring))
        _ ≤ (1 - epsTilde ^ 2) * (4 * β ^ 2 * ψTilde ^ 2 * M / epsTilde ^ 3) +
              (1 / epsTilde) * (4 * β ^ 2 * ψTilde ^ 2 * M) := by
            rw [hc1]; have h1e : 0 ≤ 1 - epsTilde ^ 2 := sub_nonneg.mpr heps_sq_le; gcongr
        _ = 4 * β ^ 2 * ψTilde ^ 2 * M / epsTilde ^ 3 := by field_simp [heps_pos.ne']; ring

/-- Lemma 8 (`\label{lemma8}`): dual consensus error bound at time `t + 1`. -/
theorem lemma_fifteen {α β θ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1) (t : ℕ) :
    frobNorm (dualMat (alg1Dual Ω C D Etilde α β θ (t + 1)) -
        avgMat V * dualMat (alg1Dual Ω C D Etilde α β θ (t + 1))) ^ 2 ≤
      4 * β ^ 2 * ψTilde ^ 2 * (Fintype.card V : ℝ) / (1 - κtilde) ^ 3 :=
  lemma_fifteen_at h1 h2 hD0 hβ hθ hβθ (t + 1)

/-- Lemma 9 (`\label{lemma9}`, using the averaged drift `Δ̃^t` from `\label{proof-l9-5}`). -/
theorem lemma_sixteen {α β θ : ℝ}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    (t : ℕ) (lam : EuclideanSpace ℝ (Fin d)) :
    ((Fintype.card V : ℝ) * ‖avgVec (alg1Dual Ω C D Etilde α β θ (t + 1)) - lam‖ ^ 2 -
      (Fintype.card V : ℝ) * ‖avgVec (alg1Dual Ω C D Etilde α β θ t) - lam‖ ^ 2) / (2 * β) ≤
      ∑ i : V, ⟪avgVec (alg1Dual Ω C D Etilde α β θ t),
          Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ -
        ∑ i : V, ⟪lam, Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ +
        2 * ψTilde ^ 2 * (Fintype.card V : ℝ) * β +
        (Fintype.card V : ℝ) * θ / 2 * ‖lam‖ ^ 2 := by
  have hne : Nonempty V := h2.nonempty_V
  let M : ℝ := (Fintype.card V : ℝ); have hM : 0 < M := Nat.cast_pos.mpr (@Fintype.card_pos V _ hne)
  let lamBar := fun s ↦ avgVec (alg1Dual Ω C D Etilde α β θ s)
  let g : V → EuclideanSpace ℝ (Fin d) := fun i ↦ Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)
  let r : V → EuclideanSpace ℝ (Fin d) := fun i ↦ g i - θ • alg1Dual Ω C D Etilde α β θ t i
  have hlamBar_succ : lamBar (t + 1) = lamBar t + (β * M⁻¹) • ∑ i : V, r i := by
    dsimp only [lamBar]; rw [avgVec_def, avgVec_def]
    have hsum_succ : ∑ i : V, alg1Dual Ω C D Etilde α β θ (t + 1) i =
        ∑ j : V, alg1DualHalf Ω C D Etilde α β θ t j := by
      simp_rw [alg1Dual_succ]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic h2.Etilde_doublyStochastic j, one_smul]
    have hhalf_sum : ∑ j : V, alg1DualHalf Ω C D Etilde α β θ t j =
        ∑ j : V, alg1Dual Ω C D Etilde α β θ t j + β • ∑ j : V, r j := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [alg1DualHalf_def]
    rw [hsum_succ, hhalf_sum, smul_add, smul_smul]; congr 1; rw [mul_comm]
  have hnorm_exp : M * ‖lamBar (t + 1) - lam‖ ^ 2 = M * ‖lamBar t - lam‖ ^ 2 +
      2 * β * ⟪lamBar t - lam, ∑ i : V, r i⟫_ℝ + M * β ^ 2 * (M⁻¹) ^ 2 * ‖∑ i : V, r i‖ ^ 2 := by
    rw [show lamBar (t + 1) - lam = (lamBar t - lam) + (β * M⁻¹) • ∑ i : V, r i by
        rw [hlamBar_succ]; abel, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hβ.le (inv_nonneg.mpr hM.le)), mul_add, mul_add, mul_pow]
    rw [show M * (2 * (β * M⁻¹ * ⟪lamBar t - lam, ∑ i : V, r i⟫_ℝ)) =
        2 * β * ⟪lamBar t - lam, ∑ i : V, r i⟫_ℝ by field_simp [hM.ne']]; ring
  have hinner_eq : ⟪lamBar t - lam, ∑ i : V, r i⟫_ℝ = ∑ i : V, ⟪lamBar t, g i⟫_ℝ -
      ∑ i : V, ⟪lam, g i⟫_ℝ - M * θ * ⟪lamBar t - lam, lamBar t⟫_ℝ := by
    have hsum_r : ∑ i : V, r i = (∑ i : V, g i) - (M * θ) • lamBar t := by
      dsimp only [r, lamBar]; rw [avgVec_def, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_smul,
        show M * θ * M⁻¹ = θ by field_simp [hM.ne']]
    rw [hsum_r, inner_sub_right, inner_sub_left, inner_smul_right, inner_sum, inner_sum]
  have hA1 : M * β ^ 2 * (M⁻¹) ^ 2 * ‖∑ i : V, r i‖ ^ 2 ≤ 4 * β ^ 2 * ψTilde ^ 2 * M := by
    have hcs : ‖∑ i : V, r i‖ ^ 2 ≤ M * ∑ i : V, ‖r i‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ r) 2).trans (by
        simpa [M] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖r i‖))
    have hsum_r_sq : ∑ i : V, ‖r i‖ ^ 2 ≤ 4 * ψTilde ^ 2 * M := by
      refine (Finset.sum_le_sum (g := fun _ ↦ 4 * ψTilde ^ 2) fun i _ ↦ ?_).trans_eq
        (by simp [M]; ring)
      have hgi := gtilde_alg1Primal_norm_le h1 hD0 Etilde α β θ t i
      have hdi := alg1Dual_norm_le h1 h2 hD0 hβ hθ hβθ (α := α) t i
      have hθd : ‖θ • alg1Dual Ω C D Etilde α β θ t i‖ ≤ ψTilde := by
        rw [norm_smul, Real.norm_of_nonneg hθ.le]
        exact (mul_le_mul_of_nonneg_left hdi hθ.le).trans_eq (mul_div_cancel₀ _ hθ.ne')
      have hri : ‖r i‖ ≤ 2 * ψTilde := (norm_sub_le _ _).trans (by linarith)
      linarith [pow_le_pow_left₀ (norm_nonneg (r i)) hri 2]
    calc M * β ^ 2 * (M⁻¹) ^ 2 * ‖∑ i : V, r i‖ ^ 2
        ≤ β ^ 2 * ∑ i : V, ‖r i‖ ^ 2 := (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
          (by field_simp [hM.ne'])
      _ ≤ 4 * β ^ 2 * ψTilde ^ 2 * M := by nlinarith [sq_nonneg β]
  have hA2 : -2 * ⟪lamBar t - lam, lamBar t⟫_ℝ ≤ ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 = ‖(lamBar t - lam) - lamBar t‖ ^ 2 := by
      rw [sub_sub_cancel_left, norm_neg]
    rw [norm_sub_sq_real] at hsq; linarith [sq_nonneg ‖lamBar t‖, sq_nonneg ‖lamBar t - lam‖]
  have hmain : M * ‖lamBar (t + 1) - lam‖ ^ 2 - M * ‖lamBar t - lam‖ ^ 2 ≤
      2 * β * (∑ i : V, ⟪lamBar t, g i⟫_ℝ - ∑ i : V, ⟪lam, g i⟫_ℝ) +
        4 * β ^ 2 * ψTilde ^ 2 * M + M * β * θ * ‖lam‖ ^ 2 := by
    have hA2' := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ M * β * θ)
    rw [hnorm_exp, hinner_eq]; linarith
  exact (div_le_div_of_nonneg_right hmain (by linarith : 0 ≤ 2 * β)).trans_eq
    (by field_simp [hβ.ne']; ring)

/-! ### 3. Finite-Horizon Saddle, Regret, and Violation Bounds -/

/-- Saddle-point inequality for Algorithm 1 (`\label{proof-t1-21}`). -/
theorem alg1_saddle_bound {α β θ : ℝ}
    {Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T)
    (hPstar : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal Finset.univ Ω C (Gtilde V D) t (Pstar t))
    (hPstar0 : ∀ i : ↥(Finset.univ : Finset V), Pstar 0 i ∈ Ω i.1)
    (lam : EuclideanSpace ℝ (Fin d)) :
    dynamicRegret Finset.univ C (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) Pstar T +
      ∑ t ∈ Finset.Icc 1 T, ∑ i : V,
        ⟪lam, Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ -
      ((Fintype.card V : ℝ) * θ * (T : ℝ) / 2 + (Fintype.card V : ℝ) / (2 * β)) *
        ‖lam‖ ^ 2 ≤
      (R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
          ‖Pstar t i - Pstar (t - 1) i‖ +
        (1 / (2 * α)) * ∑ i : ↥(Finset.univ : Finset V),
          ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 +
        φ ^ 2 * (Fintype.card V : ℝ) * α * (T : ℝ) +
        (4 * ψTilde ^ 2 * (Fintype.card V : ℝ) / ((1 - κtilde) * Real.sqrt (1 - κtilde)) +
          2 * ψTilde ^ 2 * (Fintype.card V : ℝ)) * β * (T : ℝ) +
        ψTilde ^ 2 / (Fintype.card V : ℝ) * (α * (T : ℝ) / θ ^ 2) := by
  have hne : Nonempty V := h2.nonempty_V; let M : ℝ := (Fintype.card V : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr (@Fintype.card_pos V _ hne)
  let p := alg1Primal Ω C D Etilde α β θ; let lam_seq := alg1Dual Ω C D Etilde α β θ
  let lamBar := fun s ↦ avgVec (lam_seq s)
  let ps : ℕ → V → EuclideanSpace ℝ (Fin d) := fun s i ↦ Pstar s ⟨i, Finset.mem_univ i⟩
  have hOmega_closed : ∀ i, IsClosed (Ω i) := fun i ↦ (h1.omega_compact i).isClosed
  have hp_mem : ∀ s ≥ 1, ∀ i, p s i ∈ Ω i := fun s hs i ↦
    alg1Primal_mem h1.omega_nonempty hOmega_closed h1.omega_convex C D Etilde α β θ hs i
  have hps_mem : ∀ s ≤ T, ∀ i, ps s i ∈ Ω i := fun s hs i ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hPstar0 ⟨i, Finset.mem_univ i⟩
    · exact (hPstar s (Finset.mem_Icc.mpr ⟨hs0, hs⟩)).1 ⟨i, Finset.mem_univ i⟩
  let epsTilde : ℝ := 1 - κtilde; have heps_pos : 0 < epsTilde := sub_pos.mpr h2.κtilde_lt_one
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      (M * ‖lamBar (t + 1) - lam‖ ^ 2 - M * ‖lamBar t - lam‖ ^ 2) / (2 * β) +
        (∑ i : V, C i t (p t i) - ∑ i : V, C i t (ps t i)) ≤
        (R / α) * ∑ i : V, ‖ps t i - ps (t - 1) i‖ +
          (1 / (2 * α)) * ∑ i : V, (‖p t i - ps (t - 1) i‖ ^ 2 - ‖p (t + 1) i - ps t i‖ ^ 2) +
          φ ^ 2 * M * α + (4 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) +
            2 * ψTilde ^ 2 * M) * β + ψTilde ^ 2 / M * (α / θ ^ 2) -
          ∑ i : V, ⟪lam, Gtilde V D t (p t i)⟫_ℝ + M * θ / 2 * ‖lam‖ ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1; have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have h_agent : ∀ i : V, C i t (p t i) - C i t (ps t i) ≤
        ⟪lam_seq t i - lamBar t, Gtilde V D t (ps t i)⟫_ℝ +
          ⟪lamBar t - lam_seq t i, Gtilde V D t (p (t + 1) i)⟫_ℝ +
          ⟪lamBar t, Gtilde V D t (ps t i)⟫_ℝ - ⟪lamBar t, Gtilde V D t (p (t + 1) i)⟫_ℝ +
          (R / α) * ‖ps t i - ps (t - 1) i‖ +
          (2 * α)⁻¹ * (‖p t i - ps (t - 1) i‖ ^ 2 - ‖p (t + 1) i - ps t i‖ ^ 2) +
          φ ^ 2 * α - (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 := fun i ↦ by
      have hsur := primalSurrogate_add_le (M := Fintype.card V) hα (h1.omega_nonempty i)
        (hOmega_closed i) (h1.omega_convex i) (C i t) (p t i) (lam_seq t i) (hps_mem t htT i)
      rw [← alg1Primal_succ Ω C D Etilde α β θ t i, primalSurrogate_def, primalSurrogate_def,
        inner_add_right, inner_add_right, norm_sub_rev (ps t i) _] at hsur
      change ⟪p (t + 1) i - p t i, gradient (C i t) (p t i)⟫_ℝ +
          ⟪p (t + 1) i - p t i, M⁻¹ • lam_seq t i⟫_ℝ +
          (2 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 + (2 * α)⁻¹ * ‖p (t + 1) i - ps t i‖ ^ 2 ≤
        ⟪ps t i - p t i, gradient (C i t) (p t i)⟫_ℝ +
          ⟪ps t i - p t i, M⁻¹ • lam_seq t i⟫_ℝ + (2 * α)⁻¹ * ‖ps t i - p t i‖ ^ 2 at hsur
      have htan := h1.cost_tangent i t (hp_mem t ht1 i) (hps_mem t htT i)
      rw [real_inner_comm] at htan
      have hlam_diff : ⟪ps t i - p t i, M⁻¹ • lam_seq t i⟫_ℝ -
          ⟪p (t + 1) i - p t i, M⁻¹ • lam_seq t i⟫_ℝ =
          ⟪lam_seq t i - lamBar t, Gtilde V D t (ps t i)⟫_ℝ +
            ⟪lamBar t - lam_seq t i, Gtilde V D t (p (t + 1) i)⟫_ℝ +
            ⟪lamBar t, Gtilde V D t (ps t i)⟫_ℝ - ⟪lamBar t, Gtilde V D t (p (t + 1) i)⟫_ℝ := by
        rw [← inner_sub_left, show (ps t i - p t i) - (p (t + 1) i - p t i) = ps t i - p (t + 1) i
            by abel, real_inner_smul_right, ← real_inner_smul_left, ← Gtilde_sub_Gtilde,
          real_inner_comm, inner_sub_right, inner_sub_left, inner_sub_left]; ring
      have hA2 : -⟪p (t + 1) i - p t i, gradient (C i t) (p t i)⟫_ℝ ≤
          (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 + φ ^ 2 * α := by
        have hcs : -⟪p (t + 1) i - p t i, gradient (C i t) (p t i)⟫_ℝ ≤
            ‖p (t + 1) i - p t i‖ * ‖gradient (C i t) (p t i)‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hy := mul_le_quarter_inv_add (a := ‖p (t + 1) i - p t i‖)
          (b := ‖gradient (C i t) (p t i)‖) hα
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h1.grad_bound i t (p t i) (hp_mem t ht1 i)) 2]
      have hA3 : (2 * α)⁻¹ * (‖ps t i - p t i‖ ^ 2 - ‖p (t + 1) i - ps t i‖ ^ 2) ≤
          (R / α) * ‖ps t i - ps (t - 1) i‖ +
            (2 * α)⁻¹ * (‖p t i - ps (t - 1) i‖ ^ 2 - ‖p (t + 1) i - ps t i‖ ^ 2) := by
        have hbd1 := h1.diam_bound i _ (hps_mem t htT i) _ (hp_mem t ht1 i)
        have hbd2 := h1.diam_bound i _ (hps_mem (t - 1) (by omega) i) _ (hp_mem t ht1 i)
        have hadd : ‖(ps t i - p t i) + (ps (t - 1) i - p t i)‖ ≤ 2 * R := by
          have := norm_add_le (ps t i - p t i) (ps (t - 1) i - p t i); linarith
        have hle : ‖ps t i - p t i‖ ^ 2 - ‖p t i - ps (t - 1) i‖ ^ 2 ≤
            2 * R * ‖ps t i - ps (t - 1) i‖ := by
          rw [norm_sub_sq_sub_norm_sub_sq]
          exact (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (ps t i - ps (t - 1) i)])
        have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith : 0 ≤ 2 * α))
        rw [show (2 * α)⁻¹ * (2 * R * ‖ps t i - ps (t - 1) i‖) =
          (R / α) * ‖ps t i - ps (t - 1) i‖ by field_simp [hα.ne']] at hdiv; linarith
      have hq : (2 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 - (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 =
          (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 := by field_simp [hα.ne']; ring
      simp only [mul_sub] at hA3 ⊢; linarith
    have hsum_opt : ∑ i : V, ⟪lamBar t, Gtilde V D t (ps t i)⟫_ℝ = 0 := by
      rw [← inner_sum, ← sum_coe_eq (fun i ↦ Gtilde V D t (Pstar t i)) _ (fun _ ↦ rfl),
        (hPstar t ht).2.1, inner_zero_right]
    have h_diff_sum : ∑ i : V, ‖lam_seq t i - lamBar t‖ ≤
        2 * β * ψTilde * M / (epsTilde * Real.sqrt epsTilde) := by
      have hcs : (∑ i : V, ‖lam_seq t i - lamBar t‖) ^ 2 ≤
          M * ∑ i : V, ‖lam_seq t i - lamBar t‖ ^ 2 := by
        simpa [M] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lam_seq t i - lamBar t‖)
      have hfrob := lemma_fifteen_at h1 h2 hD0 hβ hθ hβθ (α := α) t
      rw [frobNorm_center_dualMat_sq] at hfrob
      have hsq_bound : (∑ i : V, ‖lam_seq t i - lamBar t‖) ^ 2 ≤
          (2 * β * ψTilde * M / (epsTilde * Real.sqrt epsTilde)) ^ 2 := by
        rw [div_pow, show (epsTilde * Real.sqrt epsTilde) ^ 2 = epsTilde ^ 3 by
            rw [mul_pow, Real.sq_sqrt heps_pos.le]; ring,
          show (2 * β * ψTilde * M) ^ 2 / epsTilde ^ 3 =
            M * (4 * β ^ 2 * ψTilde ^ 2 * M / epsTilde ^ 3) by ring]
        exact hcs.trans (mul_le_mul_of_nonneg_left (by simpa [M] using hfrob) hM.le)
      have hψ := h1.ψTilde_pos; exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2
    have hcs_g : ∀ (a b : V → EuclideanSpace ℝ (Fin d)), (∀ i, ‖a i‖ = ‖lam_seq t i - lamBar t‖) →
        (∀ i, ‖b i‖ ≤ ψTilde) →
        ∑ i : V, ⟪a i, b i⟫_ℝ ≤ 2 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) * β :=
      fun a b ha hb ↦ (Finset.sum_le_sum fun i _ ↦ (real_inner_le_norm _ _).trans (by
        rw [ha i]; exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))).trans
        ((Finset.sum_mul _ _ _).symm.trans_le
          ((mul_le_mul_of_nonneg_right h_diff_sum h1.ψTilde_pos.le).trans_eq (by ring)))
    have hA4 := hcs_g (fun i ↦ lam_seq t i - lamBar t) (fun i ↦ Gtilde V D t (ps t i))
      (fun _ ↦ rfl) (fun i ↦ h1.gtilde_bound i t _ (hps_mem t htT i))
    have hA5 := hcs_g (fun i ↦ lamBar t - lam_seq t i) (fun i ↦ Gtilde V D t (p (t + 1) i))
      (fun i ↦ norm_sub_rev _ _) (fun i ↦ h1.gtilde_bound i t _ (hp_mem (t + 1) (by omega) i))
    have hlamBar_norm : ‖lamBar t‖ ≤ ψTilde / θ :=
      @avgVec_norm_le V _ hne d (lam_seq t) (ψTilde / θ) (alg1Dual_norm_le h1 h2 hD0 hβ hθ hβθ t)
    have hA6 : ∑ i : V, ⟪lamBar t, Gtilde V D t (p t i)⟫_ℝ -
          ∑ i : V, ⟪lamBar t, Gtilde V D t (p (t + 1) i)⟫_ℝ ≤
        (4 * α)⁻¹ * ∑ i : V, ‖p (t + 1) i - p t i‖ ^ 2 + ψTilde ^ 2 / M * (α / θ ^ 2) := by
      have hlam_sq : α * ‖M⁻¹ • lamBar t‖ ^ 2 ≤ ψTilde ^ 2 / M ^ 2 * (α / θ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
        have h1' := mul_le_mul_of_nonneg_left hlamBar_norm (inv_nonneg.mpr hM.le)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1' 2)
          hα.le).trans_eq (by ring)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum (g := fun i ↦ (4 * α)⁻¹ * ‖p (t + 1) i - p t i‖ ^ 2 +
          ψTilde ^ 2 / M ^ 2 * (α / θ ^ 2)) fun i _ ↦ ?_).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]; congr 1; dsimp only [M]; field_simp [hM.ne'])
      rw [← inner_sub_right, Gtilde_sub_Gtilde, real_inner_smul_right, ← real_inner_smul_left]
      change ⟪M⁻¹ • lamBar t, p t i - p (t + 1) i⟫_ℝ ≤ _
      have hcs : ⟪M⁻¹ • lamBar t, p t i - p (t + 1) i⟫_ℝ ≤
          ‖M⁻¹ • lamBar t‖ * ‖p (t + 1) i - p t i‖ := by
        rw [norm_sub_rev (p (t + 1) i) (p t i)]; exact real_inner_le_norm _ _
      have hy := mul_le_quarter_inv_add (a := ‖p (t + 1) i - p t i‖) (b := ‖M⁻¹ • lamBar t‖) hα
      linarith
    have hsum_agent := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h_agent i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_agent
    have h16 := lemma_sixteen h1 h2 hD0 hβ hθ hβθ (α := α) t lam
    rw [show (1 : ℝ) / (2 * α) = (2 * α)⁻¹ by rw [one_div], Finset.sum_sub_distrib, add_mul]
    dsimp only [M, epsTilde, p, ps, lamBar, lam_seq] at hsum_agent hsum_opt hA4 hA5 hA6 h16 ⊢
    linarith [show φ ^ 2 * ((Fintype.card V : ℝ) * α) = φ ^ 2 * (Fintype.card V : ℝ) * α by ring,
      show 2 * ψTilde ^ 2 * (Fintype.card V : ℝ) / (epsTilde * Real.sqrt epsTilde) * β +
        2 * ψTilde ^ 2 * (Fintype.card V : ℝ) / (epsTilde * Real.sqrt epsTilde) * β =
        4 * ψTilde ^ 2 * (Fintype.card V : ℝ) / (epsTilde * Real.sqrt epsTilde) * β by ring]
  have hsum := Finset.sum_le_sum hstep
  have hcard : (Finset.Icc 1 T : Finset ℕ).card = T := by simp [Nat.card_Icc]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hA7 : (1 / (2 * α)) * (∑ t ∈ Finset.Icc 1 T, ∑ i : V, ‖p t i - ps (t - 1) i‖ ^ 2 -
        ∑ t ∈ Finset.Icc 1 T, ∑ i : V, ‖p (t + 1) i - ps t i‖ ^ 2) ≤
      (1 / (2 * α)) * ∑ i : V, ‖p 1 i - ps 0 i‖ ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let f : ℕ → ℝ := fun s ↦ ‖p s i - ps (s - 1) i‖ ^ 2
    rw [show ∑ t ∈ Finset.Icc 1 T, (‖p t i - ps (t - 1) i‖ ^ 2 - ‖p (t + 1) i - ps t i‖ ^ 2) =
        -(∑ t ∈ Finset.Icc 1 T, (f (t + 1) - f t)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [f]; simp]
    rw [sum_Icc_sub_succ f hT]; have hf0 : 0 ≤ f (T + 1) := sq_nonneg _; linarith
  have hA8 : -(∑ t ∈ Finset.Icc 1 T,
        (M * ‖lamBar (t + 1) - lam‖ ^ 2 - M * ‖lamBar t - lam‖ ^ 2) / (2 * β)) ≤
      M / (2 * β) * ‖lam‖ ^ 2 := by
    have hlamBar1 : lamBar 1 = 0 := by
      dsimp only [lamBar, lam_seq]; rw [avgVec_def]; simp [alg1Dual_one Ω C hD0 Etilde α β θ]
    let g : ℕ → ℝ := fun s ↦ M * ‖lamBar s - lam‖ ^ 2
    have hg1 : g 1 = M * ‖lam‖ ^ 2 := by dsimp only [g]; rw [hlamBar1, zero_sub, norm_neg]
    have hgT : 0 ≤ g (T + 1) := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [show -(∑ t ∈ Finset.Icc 1 T,
          (M * ‖lamBar (t + 1) - lam‖ ^ 2 - M * ‖lamBar t - lam‖ ^ 2) / (2 * β)) =
        -(g (T + 1) - M * ‖lam‖ ^ 2) / (2 * β) by
      change -(∑ t ∈ Finset.Icc 1 T, (g (t + 1) - g t) / (2 * β)) = _
      rw [← Finset.sum_div, sum_Icc_sub_succ g hT, hg1]; ring]
    exact (div_le_div_of_nonneg_right
      (show -(g (T + 1) - M * ‖lam‖ ^ 2) ≤ M * ‖lam‖ ^ 2 by linarith)
      (by linarith)).trans_eq (by ring)
  have hreg : dynamicRegret Finset.univ C (fun t i ↦ p t i.1) Pstar T =
      ∑ t ∈ Finset.Icc 1 T, ∑ i : V, C i t (p t i) -
        ∑ t ∈ Finset.Icc 1 T, ∑ i : V, C i t (ps t i) := by
    rw [dynamicRegret_def]; congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦
      sum_coe_eq _ _ (fun _ ↦ rfl)
  have hvar_eq : ∑ t ∈ Finset.Icc 1 T, ∑ i : V, ‖ps t i - ps (t - 1) i‖ =
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V), ‖Pstar t i - Pstar (t - 1) i‖ :=
    Finset.sum_congr rfl fun t _ ↦ (sum_coe_eq _ _ (fun _ ↦ rfl)).symm
  have hinit_eq : ∑ i : V, ‖p 1 i - ps 0 i‖ ^ 2 =
      ∑ i : ↥(Finset.univ : Finset V), ‖p 1 i.1 - Pstar 0 i‖ ^ 2 :=
    (sum_coe_eq _ _ (fun _ ↦ rfl)).symm
  rw [hreg, ← hvar_eq, ← hinit_eq]
  have ha1 : φ ^ 2 * M * ((T : ℝ) * α) = φ ^ 2 * M * α * (T : ℝ) := by ring
  have ha2 : (4 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) + 2 * ψTilde ^ 2 * M) *
      ((T : ℝ) * β) = (4 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) +
        2 * ψTilde ^ 2 * M) * β * (T : ℝ) := by ring
  have ha3 : ψTilde ^ 2 / M * ((T : ℝ) * (α / θ ^ 2)) = ψTilde ^ 2 / M * (α * (T : ℝ) / θ ^ 2) :=
    by ring
  have ha4 : M * θ / 2 * ((T : ℝ) * ‖lam‖ ^ 2) = M * θ * (T : ℝ) / 2 * ‖lam‖ ^ 2 := by ring
  dsimp only [M, epsTilde] at hA8 ha1 ha2 ha3 ha4 ⊢; linarith

/-- Non-asymptotic dynamic regret bound for Algorithm 1 (`\label{proof-t1-22}`). -/
theorem alg1_regret_bound {α β θ : ℝ}
    {Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T)
    (hPstar : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal Finset.univ Ω C (Gtilde V D) t (Pstar t))
    (hPstar0 : ∀ i : ↥(Finset.univ : Finset V), Pstar 0 i ∈ Ω i.1) :
    dynamicRegret Finset.univ C (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) Pstar T ≤
      (R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
          ‖Pstar t i - Pstar (t - 1) i‖ +
        (1 / (2 * α)) * ∑ i : ↥(Finset.univ : Finset V),
          ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 +
        φ ^ 2 * (Fintype.card V : ℝ) * α * (T : ℝ) +
        (4 * ψTilde ^ 2 * (Fintype.card V : ℝ) / ((1 - κtilde) * Real.sqrt (1 - κtilde)) +
          2 * ψTilde ^ 2 * (Fintype.card V : ℝ)) * β * (T : ℝ) +
        ψTilde ^ 2 / (Fintype.card V : ℝ) * (α * (T : ℝ) / θ ^ 2) := by
  simpa using alg1_saddle_bound h1 h2 hD0 hα hβ hθ hβθ hT hPstar hPstar0 0

/-- Non-asymptotic accumulative constraint violation bound (`\label{proof-t1-23}`). -/
theorem alg1_violation_bound {α β θ : ℝ}
    {Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T)
    (hPstar : ∀ t ∈ Finset.Icc 1 T, IsInstOptimal Finset.univ Ω C (Gtilde V D) t (Pstar t))
    (hPstar0 : ∀ i : ↥(Finset.univ : Finset V), Pstar 0 i ∈ Ω i.1) :
    constraintViolation Finset.univ (Gtilde V D)
        (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T ^ 2 ≤
      (2 * (Fintype.card V : ℝ) * θ * (T : ℝ) + 2 * (Fintype.card V : ℝ) / β) *
        ((R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
            ‖Pstar t i - Pstar (t - 1) i‖ +
          (1 / (2 * α)) * ∑ i : ↥(Finset.univ : Finset V),
            ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 +
          φ ^ 2 * (Fintype.card V : ℝ) * α * (T : ℝ) +
          (4 * ψTilde ^ 2 * (Fintype.card V : ℝ) / ((1 - κtilde) * Real.sqrt (1 - κtilde)) +
            2 * ψTilde ^ 2 * (Fintype.card V : ℝ)) * β * (T : ℝ) +
          ψTilde ^ 2 / (Fintype.card V : ℝ) * (α * (T : ℝ) / θ ^ 2) +
          2 * (Fintype.card V : ℝ) * F * (T : ℝ)) := by
  have hne : Nonempty V := h2.nonempty_V; let M : ℝ := (Fintype.card V : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr (@Fintype.card_pos V _ hne)
  let S : EuclideanSpace ℝ (Fin d) :=
    ∑ t ∈ Finset.Icc 1 T, ∑ i : V, Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)
  have hviol_eq : constraintViolation Finset.univ (Gtilde V D)
      (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T = ‖S‖ := by
    rw [constraintViolation_def]; congr 1; exact Finset.sum_congr rfl fun t _ ↦
      sum_coe_eq _ _ (fun _ ↦ rfl)
  let c : ℝ := M * θ * (T : ℝ) / 2 + M / (2 * β)
  have hc : 0 < c := by have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  let lam : EuclideanSpace ℝ (Fin d) := (2 * c)⁻¹ • S
  let rhs := alg1Rhs Ω C D Etilde R φ ψTilde κtilde α β θ Pstar T
  have hs := alg1_saddle_bound h1 h2 hD0 hα hβ hθ hβθ hT hPstar hPstar0 lam
  have hinner : ∑ t ∈ Finset.Icc 1 T, ∑ i : V,
      ⟪lam, Gtilde V D t (alg1Primal Ω C D Etilde α β θ t i)⟫_ℝ = (2 * c)⁻¹ * ‖S‖ ^ 2 := by
    simp_rw [← inner_sum]; change ⟪lam, S⟫_ℝ = (2 * c)⁻¹ * ‖S‖ ^ 2
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm_lam : c * ‖lam‖ ^ 2 = (4 * c)⁻¹ * ‖S‖ ^ 2 := by
    dsimp only [lam]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    field_simp [hc.ne']; ring
  have hreg_neg := (abs_le.mp (abs_dynamicRegret_le (S := Finset.univ) (F := F) h1.cost_bound T
    (P := fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) (Pstar := Pstar)
    (fun t ht i ↦ alg1Primal_mem h1.omega_nonempty (fun j ↦ (h1.omega_compact j).isClosed)
      h1.omega_convex C D Etilde α β θ (Finset.mem_Icc.mp ht).1 i.1)
    (fun t ht i ↦ (hPstar t ht).1 i))).1
  simp only [Finset.card_univ] at hreg_neg
  have hquarter : (2 * c)⁻¹ * ‖S‖ ^ 2 - (4 * c)⁻¹ * ‖S‖ ^ 2 = (4 * c)⁻¹ * ‖S‖ ^ 2 := by
    field_simp [hc.ne']; ring
  have hS_bd : (4 * c)⁻¹ * ‖S‖ ^ 2 ≤ rhs + 2 * M * F * (T : ℝ) := by
    change _ ≤ rhs at hs; rw [hinner, hnorm_lam] at hs; linarith
  have hmul := mul_le_mul_of_nonneg_left hS_bd (by linarith : 0 ≤ 4 * c)
  rw [← mul_assoc, mul_inv_cancel₀ (by linarith : 4 * c ≠ 0), one_mul,
    show 4 * c = 2 * M * θ * (T : ℝ) + 2 * M / β by dsimp only [c]; ring] at hmul
  simpa [hviol_eq, rhs, alg1Rhs, M] using hmul

/-! ### 4. Main Asymptotic Result (`theorem_one`) -/

/-- Theorem 1 (`\label{t1}`): sublinear dynamic regret and accumulative constraint violation
of Algorithm 1 under Assumptions 1–2 (note `0 < c < (1 - γ) / 4` implies `γ < 1`). -/
theorem theorem_one {γ c : ℝ}
    {Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin d)}
    (h1 : AssumptionOne Ω C D H F R φ ψTilde ψ) (h2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hγ0 : 0 ≤ γ) (hc0 : 0 < c) (hc1 : c < (1 - γ) / 4)
    (hPstar : ∀ t : ℕ, 1 ≤ t → IsInstOptimal Finset.univ Ω C (Gtilde V D) t (Pstar t))
    (hPstar0 : ∀ i : ↥(Finset.univ : Finset V), Pstar 0 i ∈ Ω i.1)
    (hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
        ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ γ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
      let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
      let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
      let θ : ℝ := (T : ℝ) ^ (-c)
      dynamicRegret Finset.univ C (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) Pstar T ≤
          C₁ * (T : ℝ) ^ ((1 + γ) / 2 + 2 * c) ∧
        constraintViolation Finset.univ (Gtilde V D)
            (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T ≤
          C₂ * (T : ℝ) ^ max (1 - c / 2) ((3 + γ) / 4 + c / 2) := by
  have hne : Nonempty V := h2.nonempty_V; obtain ⟨C_v, hCv0, hCv⟩ := hVar
  let M : ℝ := (Fintype.card V : ℝ); have hM : 0 < M := Nat.cast_pos.mpr (@Fintype.card_pos V _ hne)
  let epsTilde : ℝ := 1 - κtilde; have heps_pos : 0 < epsTilde := sub_pos.mpr h2.κtilde_lt_one
  have hR := h1.R_pos; have hF := h1.F_pos; have hψ := h1.ψTilde_pos
  let C₁ : ℝ := R * C_v + M * R ^ 2 / 2 + φ ^ 2 * M +
    (4 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) + 2 * ψTilde ^ 2 * M) + ψTilde ^ 2 / M
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  let C₂ : ℝ := Real.sqrt (4 * M * (C₁ + 2 * M * F))
  refine ⟨C₁, hC₁_pos, C₂, Real.sqrt_pos.mpr (by positivity), fun T hT ↦ ?_⟩
  let tR : ℝ := (T : ℝ); have ht1 : (1 : ℝ) ≤ tR := Nat.one_le_cast.mpr hT
  have ht0 : 0 < tR := lt_of_lt_of_le zero_lt_one ht1
  let α : ℝ := tR ^ ((γ - 1) / 2); let β : ℝ := tR ^ (-(1 / 2 : ℝ)); let θ : ℝ := tR ^ (-c)
  have hα : 0 < α := Real.rpow_pos_of_pos ht0 _; have hβ : 0 < β := Real.rpow_pos_of_pos ht0 _
  have hθ : 0 < θ := Real.rpow_pos_of_pos ht0 _
  have hβθ : β * θ ≤ 1 := by
    dsimp only [β, θ]; rw [← Real.rpow_add ht0]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  let e_reg : ℝ := (1 + γ) / 2 + 2 * c
  have h_inv_α : α⁻¹ = tR ^ ((1 - γ) / 2) := by
    dsimp only [α]; rw [← Real.rpow_neg ht0.le]; congr 1; ring
  have hinit_sum : ∑ i : ↥(Finset.univ : Finset V),
      ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 ≤ M * R ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h1.diam_bound i.1 _
      (alg1Primal_mem h1.omega_nonempty (fun j ↦ (h1.omega_compact j).isClosed) h1.omega_convex
        C D Etilde α β θ le_rfl i.1) _ (hPstar0 i)) 2).trans_eq (by simp [M])
  have hm1 : ∀ a e : ℝ, a + 1 ≤ e → tR ^ a * tR ≤ tR ^ e := fun a e h ↦ by
    simpa [Real.rpow_one] using rpow_mul_le_rpow ht1 h
  let rhs := alg1Rhs Ω C D Etilde R φ ψTilde κtilde α β θ Pstar T
  have hrhs_bound : rhs ≤ C₁ * tR ^ e_reg := by
    have ht_var : (R / α) * ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥(Finset.univ : Finset V),
        ‖Pstar t i - Pstar (t - 1) i‖ ≤ (R * C_v) * tR ^ e_reg := by
      have hle := rpow_mul_le_rpow ht1 (a := (1 - γ) / 2) (b := γ) (e := e_reg)
        (by dsimp only [e_reg]; linarith)
      have hmul := mul_le_mul_of_nonneg_left (hCv T hT) (div_nonneg hR.le hα.le)
      calc (R / α) * _ ≤ (R * α⁻¹) * (C_v * tR ^ γ) := by simpa [div_eq_mul_inv] using hmul
        _ = (R * C_v) * (tR ^ ((1 - γ) / 2) * tR ^ γ) := by rw [h_inv_α]; ring
        _ ≤ (R * C_v) * tR ^ e_reg := mul_le_mul_of_nonneg_left hle (mul_nonneg hR.le hCv0)
    have ht_init : (1 / (2 * α)) * ∑ i : ↥(Finset.univ : Finset V),
        ‖alg1Primal Ω C D Etilde α β θ 1 i.1 - Pstar 0 i‖ ^ 2 ≤ (M * R ^ 2 / 2) * tR ^ e_reg :=
      ((mul_le_mul_of_nonneg_left hinit_sum (by positivity)).trans_eq
        (by rw [show 1 / (2 * α) = α⁻¹ / 2 by ring, h_inv_α]; ring)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
          (by dsimp only [e_reg]; linarith)) (by positivity))
    have hαT : α * tR ≤ tR ^ e_reg := hm1 ((γ - 1) / 2) e_reg (by dsimp only [e_reg]; linarith)
    have hβT : β * tR ≤ tR ^ e_reg := hm1 (-(1 / 2 : ℝ)) e_reg (by dsimp only [e_reg]; linarith)
    have hθ_pow : α * tR / θ ^ 2 = tR ^ e_reg := by
      have hθ2 : θ ^ 2 = tR ^ (-2 * c) := by
        dsimp only [θ]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
        congr 1; norm_num; ring
      rw [show α * tR = tR ^ ((γ - 1) / 2) * tR ^ (1 : ℝ) by rw [Real.rpow_one], hθ2,
        ← Real.rpow_add ht0, ← Real.rpow_sub ht0]; congr 1; dsimp only [e_reg]; ring
    calc rhs ≤ (R * C_v) * tR ^ e_reg + (M * R ^ 2 / 2) * tR ^ e_reg + (φ ^ 2 * M) * tR ^ e_reg +
          (4 * ψTilde ^ 2 * M / (epsTilde * Real.sqrt epsTilde) + 2 * ψTilde ^ 2 * M) *
            tR ^ e_reg + (ψTilde ^ 2 / M) * tR ^ e_reg := by
          dsimp only [rhs, alg1Rhs, epsTilde, tR] at ht_var ht_init ⊢
          rw [mul_assoc (φ ^ 2 * M) α tR, mul_assoc (_ + _) β tR, hθ_pow]; gcongr
      _ = C₁ * tR ^ e_reg := by dsimp only [C₁]; ring
  refine ⟨(alg1_regret_bound h1 h2 hD0 hα hβ hθ hβθ hT
    (fun t ht ↦ hPstar t (Finset.mem_Icc.mp ht).1) hPstar0).trans hrhs_bound, ?_⟩
  have hviol := alg1_violation_bound h1 h2 hD0 hα hβ hθ hβθ hT
    (fun t ht ↦ hPstar t (Finset.mem_Icc.mp ht).1) hPstar0
  have hfac1 : 2 * M * θ * tR + 2 * M / β ≤ 4 * M * tR ^ (1 - c) := by
    have hθT : θ * tR ≤ tR ^ (1 - c) := hm1 (-c) (1 - c) (by linarith)
    have hβ_inv : β⁻¹ ≤ tR ^ (1 - c) := by
      rw [show β⁻¹ = tR ^ (1 / 2 : ℝ) by dsimp only [β]; rw [← Real.rpow_neg ht0.le]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    nlinarith [show 2 * M * θ * tR + 2 * M / β = 2 * M * (θ * tR) + 2 * M * β⁻¹ by ring]
  let e_max : ℝ := max 1 e_reg
  have hfac2 : rhs + 2 * M * F * tR ≤ (C₁ + 2 * M * F) * tR ^ e_max := by
    have he1 := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right 1 e_reg)
    have he2 := (Real.rpow_one tR).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left 1 e_reg))
    nlinarith [mul_nonneg hM.le hF.le, hC₁_pos]
  have hrhs_nn : 0 ≤ rhs + 2 * M * F * tR := add_nonneg
    (alg1Rhs_nonneg Ω C D Etilde hR.le h2.κtilde_lt_one.le hα hβ.le Pstar T) (by positivity)
  let e_viol : ℝ := max (1 - c / 2) ((3 + γ) / 4 + c / 2)
  have hexp_eq : 2 * e_viol = 1 - c + e_max := by
    dsimp only [e_viol, e_max, e_reg]
    rw [mul_max_of_nonneg _ _ (by norm_num), add_max]; congr 1 <;> ring
  have hprod : constraintViolation Finset.univ (Gtilde V D)
        (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T ^ 2 ≤ (C₂ * tR ^ e_viol) ^ 2 := by
    refine ((by simpa [rhs, alg1Rhs, M, tR] using hviol : constraintViolation Finset.univ
      (Gtilde V D) (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T ^ 2 ≤
        (2 * M * θ * tR + 2 * M / β) * (rhs + 2 * M * F * tR)).trans
      (mul_le_mul hfac1 hfac2 hrhs_nn (by positivity))).trans_eq ?_
    rw [show (4 * M * tR ^ (1 - c)) * ((C₁ + 2 * M * F) * tR ^ e_max) =
        4 * M * (C₁ + 2 * M * F) * (tR ^ (1 - c) * tR ^ e_max) by ring, ← Real.rpow_add ht0,
      ← hexp_eq, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (tR ^ e_viol) 2,
      ← Real.rpow_mul ht0.le]; congr 2; norm_num; ring
  exact (abs_le_of_sq_le_sq' hprod (by positivity)).2

/-- Remark 1 (`\label{r1-t1}`): for `γ < 1` (in particular `γ ∈ [0, 1)`) and
`c ∈ (0, (1 - γ) / 4)`, both exponents in Theorem 1 are strictly below `1`, giving sublinear
regret and constraint violation. -/
theorem remark_one_sublinear_exponents {γ c : ℝ} (hγ1 : γ < 1) (hc0 : 0 < c)
    (hc1 : c < (1 - γ) / 4) :
    (1 + γ) / 2 + 2 * c < 1 ∧ max (1 - c / 2) ((3 + γ) / 4 + c / 2) < 1 :=
  ⟨by linarith only [hc1], max_lt (by linarith only [hc0]) (by linarith only [hγ1, hc1])⟩

end AttackFreeAnalysis

end Papers.arxiv_2508_08658
