module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2511.11997/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_11997.CanonicalEigenbasis
public import Papers.arxiv_2511_11997.ConvexSynthesis
public import Papers.arxiv_2511_11997.LyapunovStability
public import Papers.arxiv_2511_11997.TwoLayerTanhBlocks

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Layer `tanh` Stability Certification and $L^2(0, 1)$ Closed-Loop Bridge

Formalizes the small-gain Lyapunov LMI perturbation certificate, joint polyhedral and actuator-bound
scaling, linearized `SynthesisCertVars` recovery, and Hilbert-basis $L^2(0, 1)$ closed-loop
reconstruction for `twoLayerTanhController` from Section 5 of Biazetto, Fiacchini, Prieur, and
de Andrade (`arXiv:2511.11997v1`).

## Main declarations

- `quad_lb_of_left_inv_diag`: positive definiteness and quadratic lower bound for $P_0 = W^T W$
  from coordinate diagonalization $W V = I_{n_0}$.
- `twoLayerTanhController_coreLyapunovMatrix_negDef`: existence of $\varepsilon > 0$ certifying
  `(-coreLyapunovMatrix A B P₀ (fun _ ↦ 1) δ τ ...).PosDef` from a quadratic lower bound on the
  linear closed-loop Lyapunov matrix for $A + B K$.
- `twoLayerTanhController_certified_of_quad_lb`: joint scaling producing $P \succ 0$, $\lambda > 0$,
  and `SynthesisCertVars` satisfying `coreLyapunovMatrix`, `synthesisLMI`, `stateConstraintLMI`,
  `literalStateConstraintLMI`, `roaSet`, and $|u_\phi(Z)| \le u_{\max}$ on $\mathcal{E}(P)$.
- `exists_l2Solution_of_dirichlet_certificate`: lifts modal closed-loop stability
  (`theorem_lyapunov_stability_dirichlet_resolvent`) to full $L^2(0, 1)$ exponential stabilization
  in `L2UnitInterval` via `canonicalHilbertBasis`.
- `exists_l2Solution_of_bounded_spillover`: lifts bounded-spillover modal closed-loop stability
  (`theorem_lyapunov_stability_bounded_spillover`) to full $L^2(0, 1)$ exponential stabilization
  in `L2UnitInterval` via `canonicalHilbertBasis`.
- `pde_closedLoop_l2_stability_of_dirichlet_certificate`: end-to-end PDE closed-loop $L^2(0, 1)$
  exponential stabilization for classical solutions of `IsReactionDiffusionSol (fun _ ↦ 1) qc`
  under feedback boundary control `u(t) = nn.evalScalar Z_{n₀}(t)`.
-/

public section

namespace Papers.arxiv_2511_11997

open Filter Set
open scoped Matrix

private lemma sum_abs_sq_le_card_dot {m : ℕ} (v : Fin m → ℝ) :
    (∑ j : Fin m, |v j|) ^ 2 ≤ (m : ℝ) * dotProduct v v := by
  rw [sq, Finset.sum_mul_sum, dotProduct]
  have h2 : 2 * ∑ j : Fin m, ∑ k : Fin m, |v j| * |v k| ≤
      2 * ((m : ℝ) * ∑ j : Fin m, v j ^ 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin m, 2 * ∑ k : Fin m, |v j| * |v k|
          = ∑ j : Fin m, ∑ k : Fin m, 2 * |v j| * |v k| := by
            simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ j : Fin m, ∑ k : Fin m, (v j ^ 2 + v k ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            simpa only [sq_abs] using two_mul_le_add_sq |v j| |v k|
      _ = ∑ j : Fin m, ((m : ℝ) * v j ^ 2 + ∑ k : Fin m, v k ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * ((m : ℝ) * ∑ j : Fin m, v j ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hsq : ∑ j : Fin m, v j * v j = ∑ j : Fin m, v j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq (v j)).symm
  rw [hsq]
  linarith

/-- Given a modal change of coordinates $W V = I_{n_0}$ diagonalizing $A + B K$ to
$\mathrm{diag}(-\mu)$ with $2\mu_j > 2\delta + \tau$, the Gram matrix $P_0 = W^T W$ is positive
definite and yields a strict quadratic lower bound on
$-((A + B K)^T P_0 + P_0 (A + B K) + (2\delta + \tau) P_0)$. -/
theorem quad_lb_of_left_inv_diag {n₀ : ℕ} (hn₀ : 0 < n₀)
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) (W V : Matrix (Fin n₀) (Fin n₀) ℝ)
    (μ : Fin n₀ → ℝ) {δ τ : ℝ} (hμ : ∀ j, 2 * δ + τ < 2 * μ j)
    (hWV : W * V = 1) (hAV : (A + B * K) * V = V * Matrix.diagonal (fun j ↦ -μ j)) :
    let P₀ := Wᵀ * W
    P₀.PosDef ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ Z : Fin n₀ → ℝ,
        c₁ * dotProduct Z Z ≤
          -dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z) := by
  dsimp only
  set P₀ : Matrix (Fin n₀) (Fin n₀) ℝ := Wᵀ * W
  have hVW : V * W = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n₀))).mp hWV
  have hWA : W * (A + B * K) = Matrix.diagonal (fun j ↦ -μ j) * W := by
    calc W * (A + B * K) = W * ((A + B * K) * 1) := by rw [Matrix.mul_one]
      _ = W * ((A + B * K) * (V * W)) := by rw [hVW]
      _ = W * (((A + B * K) * V) * W) := by rw [Matrix.mul_assoc]
      _ = W * ((V * Matrix.diagonal (fun j ↦ -μ j)) * W) := by rw [hAV]
      _ = (W * V) * (Matrix.diagonal (fun j ↦ -μ j) * W) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ -μ j) * W := by rw [hWV, Matrix.one_mul]
  have hP₀ : P₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun Z hZ ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · have hWZ : W *ᵥ Z ≠ 0 := by
        intro hwz
        apply hZ
        have h1 : (V * W) *ᵥ Z = Z := by rw [hVW, Matrix.one_mulVec]
        rw [← h1, ← Matrix.mulVec_mulVec, hwz, Matrix.mulVec_zero]
      have hquad : star Z ⬝ᵥ P₀ *ᵥ Z = ∑ j : Fin n₀, ((W *ᵥ Z) j) ^ 2 := by
        rw [star_trivial, show P₀ = Wᵀ * W from rfl, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
      rw [hquad]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hWZ
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  refine ⟨hP₀, ?_⟩
  let g : Fin n₀ → ℝ := fun j ↦ 2 * μ j - (2 * δ + τ)
  let c₀ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn₀⟩⟩) g
  have hc₀_pos : 0 < c₀ := by
    rw [Finset.lt_inf'_iff]
    intro j _
    dsimp only [g]
    linarith [hμ j]
  have hc₀_le : ∀ j, c₀ ≤ g j := fun j ↦ Finset.inf'_le g (Finset.mem_univ j)
  let MV : ℝ := 1 + ∑ i : Fin n₀, ∑ j : Fin n₀, |V i j|
  have hMV_pos : 0 < MV := by
    have : 0 ≤ ∑ i : Fin n₀, ∑ j : Fin n₀, |V i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let denom : ℝ := (n₀ : ℝ) * MV ^ 2 * (n₀ : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  refine ⟨c₀ / denom, div_pos hc₀_pos hdenom_pos, fun Z ↦ ?_⟩
  let y : Fin n₀ → ℝ := W *ᵥ Z
  have hy_dot : -dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z) =
      ∑ j : Fin n₀, g j * (y j) ^ 2 := by
    have h1 : dotProduct Z (((A + B * K)ᵀ * P₀) *ᵥ Z) =
        dotProduct (Matrix.diagonal (fun j ↦ -μ j) *ᵥ y) y := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        show P₀ = Wᵀ * W from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hWA, ← Matrix.mulVec_mulVec]
    have h2 : dotProduct Z ((P₀ * (A + B * K)) *ᵥ Z) =
        dotProduct y (Matrix.diagonal (fun j ↦ -μ j) *ᵥ y) := by
      rw [show P₀ = Wᵀ * W from rfl, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hWA,
        ← Matrix.mulVec_mulVec]
    have h3 : dotProduct Z (((2 * δ + τ) • P₀) *ᵥ Z) = (2 * δ + τ) * dotProduct y y := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, show P₀ = Wᵀ * W from rfl,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, h1, h2, h3,
      dotProduct_comm (Matrix.diagonal (fun j ↦ -μ j) *ᵥ y) y]
    simp only [dotProduct, Matrix.mulVec_diagonal, g, neg_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hc₀_quad : c₀ * dotProduct y y ≤ ∑ j : Fin n₀, g j * (y j) ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq (y j)]
    exact mul_le_mul_of_nonneg_right (hc₀_le j) (sq_nonneg _)
  have hZ_eq : Z = V *ᵥ y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  have hZ_le : dotProduct Z Z ≤ denom * dotProduct y y := by
    have hrow : ∀ i : Fin n₀, (Z i) ^ 2 ≤ MV ^ 2 * (n₀ : ℝ) * dotProduct y y := by
      intro i
      have hZi : |Z i| ≤ MV * ∑ j : Fin n₀, |y j| := by
        rw [hZ_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have hVij : |V i j| ≤ MV := by
          have hs1 : |V i j| ≤ ∑ k : Fin n₀, |V i k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (V i k)) (Finset.mem_univ j)
          have hs2 : (∑ k : Fin n₀, |V i k|) ≤ ∑ r : Fin n₀, ∑ k : Fin n₀, |V r k| :=
            Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (V r k))
              (Finset.mem_univ i)
          dsimp only [MV]
          linarith
        exact mul_le_mul_of_nonneg_right hVij (abs_nonneg _)
      calc (Z i) ^ 2 = |Z i| ^ 2 := (sq_abs _).symm
        _ ≤ (MV * ∑ j : Fin n₀, |y j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hZi 2
        _ = MV ^ 2 * (∑ j : Fin n₀, |y j|) ^ 2 := by ring
        _ ≤ MV ^ 2 * ((n₀ : ℝ) * dotProduct y y) :=
            mul_le_mul_of_nonneg_left (sum_abs_sq_le_card_dot y) (sq_nonneg _)
        _ = MV ^ 2 * (n₀ : ℝ) * dotProduct y y := by ring
    calc dotProduct Z Z = ∑ i : Fin n₀, (Z i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq (Z i)).symm
      _ ≤ ∑ _ : Fin n₀, (MV ^ 2 * (n₀ : ℝ) * dotProduct y y) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((n₀ : ℝ) * MV ^ 2 * (n₀ : ℝ)) * dotProduct y y := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ denom * dotProduct y y := by
          have hy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          dsimp only [denom]
          nlinarith
  have h1 : (c₀ / denom) * dotProduct Z Z ≤ c₀ * dotProduct y y := by
    calc (c₀ / denom) * dotProduct Z Z ≤ (c₀ / denom) * (denom * dotProduct y y) :=
          mul_le_mul_of_nonneg_left hZ_le (div_pos hc₀_pos hdenom_pos).le
      _ = c₀ * dotProduct y y := by field_simp [hdenom_pos.ne']
  linarith [h1, hc₀_quad, hy_dot]

/-- Small-gain LMI perturbation theorem for `twoLayerTanhController`: given any closed-loop
quadratic lower bound `c₁ > 0` for `A + B * K` with `P₀.PosDef`, `τ < 1`, and
`1 ≤ n₀ ≤ 10`, there exists `ε > 0` such that `-coreLyapunovMatrix` is strictly positive definite
for `twoLayerTanhController K ε`. -/
theorem twoLayerTanhController_coreLyapunovMatrix_negDef {n₀ : ℕ}
    (hn₀1 : 1 ≤ n₀) (hn₀10 : n₀ ≤ 10)
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {P₀ : Matrix (Fin n₀) (Fin n₀) ℝ} (hP₀ : P₀.PosDef)
    (δ : ℝ) {τ : ℝ} (hτ1 : τ < 1)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 0 < zMax i)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hquad_lb : ∀ Z : Fin n₀ → ℝ, c₁ * dotProduct Z Z ≤
      -dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z)) :
    ∃ ε : ℝ, 0 < ε ∧
      (-coreLyapunovMatrix A B P₀ (fun _ ↦ 1) δ τ
        ((twoLayerTanhController K ε).toIsolated.tanhNormalizedBlock (-zMax) zMax)).PosDef := by
  let Bz : ℝ := ∑ c : Fin n₀, zMax c
  let Kmax : ℝ := ∑ c : Fin n₀, |K 0 c|
  let PB : Matrix (Fin n₀) (Fin 1) ℝ := P₀ * B
  let M_PB : ℝ := ∑ i : Fin n₀, |PB i 0|
  have hBz_nn : 0 ≤ Bz := Finset.sum_nonneg fun c _ ↦ (hzMax c).le
  have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun c _ ↦ abs_nonneg _
  have hMPB_nn : 0 ≤ M_PB := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let CZ : ℝ :=
    2 * M_PB * (Kmax * Bz ^ 2 / 3) * (n₀ : ℝ) +
      M_PB * (Kmax * Bz ^ 2 / 6) * 20 +
      40 * (n₀ : ℝ)
  let Cx : ℝ :=
    M_PB * (Kmax * Bz ^ 2 / 6) * (n₀ : ℝ) +
      800 * (Bz ^ 2 / 6) ^ 2
  have hCZ_nn : 0 ≤ CZ := by positivity
  have hCx_nn : 0 ≤ Cx := by positivity
  let ε : ℝ := min 1 (min (c₁ / (2 * (CZ + 1))) ((1 - τ) / (2 * (Cx + 1))))
  have hε_pos : 0 < ε := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hc₁ (by linarith)
    · exact div_pos (sub_pos.mpr hτ1) (by linarith)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_CZ : CZ * ε ≤ c₁ / 2 := by
    have h1 : ε ≤ c₁ / (2 * (CZ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (CZ + 1) * ε ≤ c₁ / 2 := by
      calc (CZ + 1) * ε ≤ (CZ + 1) * (c₁ / (2 * (CZ + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c₁ / 2 := by field_simp [show CZ + 1 ≠ 0 by linarith]
    nlinarith [hε_pos]
  have hε_Cx : Cx * ε ≤ (1 - τ) / 2 := by
    have h1 : ε ≤ (1 - τ) / (2 * (Cx + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (Cx + 1) * ε ≤ (1 - τ) / 2 := by
      calc (Cx + 1) * ε ≤ (Cx + 1) * ((1 - τ) / (2 * (Cx + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 - τ) / 2 := by field_simp [show Cx + 1 ≠ 0 by linarith]
    nlinarith [hε_pos]
  refine ⟨ε, hε_pos, ?_⟩
  set nn := twoLayerTanhController K ε
  set ic := nn.toIsolated
  set tildeN := ic.tanhNormalizedBlock (-zMax) zMax
  set lam : Fin nn.totalNeurons → ℝ := fun _ ↦ 1
  have hnφ_eq : nn.totalNeurons = 20 := twoLayerTanhController_totalNeurons K ε
  obtain ⟨hNuz, hNux, hNvz, hNvx⟩ := twoLayerTanhController_tildeN_bounds hn₀10 K hε_pos hzMax
  have hPsymm : P₀ᵀ = P₀ := hP₀.isHermitian.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact congrArg Neg.neg (isSymm_coreLyapunovMatrix hP₀.isHermitian.isSymm lam δ τ tildeN).eq
  · rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, ← Sum.elim_comp_inl_inr v]
    set Z : Fin n₀ → ℝ := v ∘ Sum.inl
    set x : Fin nn.totalNeurons → ℝ := v ∘ Sum.inr
    have hZ_nn : 0 ≤ dotProduct Z Z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hx_nn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hv_ne : dotProduct Z Z + dotProduct x x > 0 := by
      have hne : (∃ i, Z i ≠ 0) ∨ (∃ j, x j ≠ 0) := by
        by_contra hnone; push Not at hnone; apply hv; ext k
        rcases k with i | j
        · exact hnone.1 i
        · exact hnone.2 j
      rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hZ_pos : 0 < dotProduct Z Z := Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
          ⟨i, Finset.mem_univ i, by simpa only [← sq] using sq_pos_of_ne_zero hi⟩
        linarith
      · have hx_pos : 0 < dotProduct x x := Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
          ⟨j, Finset.mem_univ j, by simpa only [← sq] using sq_pos_of_ne_zero hj⟩
        linarith
    rw [coreLyapunovMatrix_quadForm_eq, lyapunovQ1Star_quadForm_eq, lyapunovQ1_quadForm_eq,
      normalizedSectorMatrix_quadForm_eq]
    dsimp only [lam]
    let dK : Matrix (Fin 1) (Fin n₀) ℝ := tildeN.tildeNuz - K
    let u_lin : Fin 1 → ℝ := K *ᵥ Z
    let u_err : Fin 1 → ℝ := dK *ᵥ Z + tildeN.tildeNux *ᵥ x
    have hu_split : tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x = u_lin + u_err := by
      ext r
      simp only [u_lin, u_err, dK, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.mulVec,
        dotProduct]
      ring
    have hQ1_split :
        dotProduct (A *ᵥ Z + B *ᵥ (tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x)) (P₀ *ᵥ Z) +
          dotProduct Z (P₀ *ᵥ (A *ᵥ Z + B *ᵥ (tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x))) +
          2 * δ * dotProduct Z (P₀ *ᵥ Z) + τ * dotProduct Z (P₀ *ᵥ Z) =
        dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z) +
          2 * dotProduct Z (PB *ᵥ u_err) := by
      have hABK : A *ᵥ Z + B *ᵥ u_lin = (A + B * K) *ᵥ Z := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      have hPsym : ∀ w : Fin n₀ → ℝ, dotProduct w (P₀ *ᵥ Z) = dotProduct Z (P₀ *ᵥ w) := fun w ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm, dotProduct_comm]
      have hABK_T : Z ⬝ᵥ (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z) =
          2 * dotProduct ((A + B * K) *ᵥ Z) (P₀ *ᵥ Z) + (2 * δ + τ) * dotProduct Z (P₀ *ᵥ Z) := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
          ← Matrix.mulVec_mulVec Z (A + B * K)ᵀ P₀, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec Z P₀ (A + B * K),
          ← hPsym ((A + B * K) *ᵥ Z), Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
      rw [hu_split, Matrix.mulVec_add B, ← add_assoc, hABK, Matrix.mulVec_add P₀, add_dotProduct,
        dotProduct_add, hPsym (B *ᵥ u_err), ← hPsym ((A + B * K) *ᵥ Z),
        Matrix.mulVec_mulVec u_err P₀ B, hABK_T]
      dsimp only [PB]
      ring
    have hPB_bound : ∀ i : Fin n₀, |PB i 0| ≤ M_PB := fun i ↦ by
      dsimp only [M_PB]
      exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (PB r 0)) (Finset.mem_univ i)
    have hdot_PB : ∀ w : Fin 1 → ℝ,
        |dotProduct Z (PB *ᵥ w)| ≤ M_PB * (∑ i : Fin n₀, |Z i|) * |w 0| := fun w ↦ by
      have hs : |dotProduct Z (PB *ᵥ w)| ≤ ∑ i : Fin n₀, |Z i| * |PB i 0| * |w 0| := by
        rw [dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        rw [abs_mul, abs_mul, mul_assoc]
      have hs2 : ∑ i : Fin n₀, |Z i| * |PB i 0| * |w 0| ≤
          ∑ i : Fin n₀, |Z i| * M_PB * |w 0| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPB_bound i) (abs_nonneg _)) (abs_nonneg _)
      exact hs.trans (hs2.trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring))
    have hdK_sum : |((dK *ᵥ Z) 0)| ≤ (Kmax * Bz ^ 2 / 3) * ε * ∑ c : Fin n₀, |Z c| := by
      have h1 : |(dK *ᵥ Z) 0| ≤ ∑ c : Fin n₀, |dK 0 c| * |Z c| := by
        rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul])
      have h2 : ∑ c : Fin n₀, |dK 0 c| * |Z c| ≤
          ∑ c : Fin n₀, ((Kmax * Bz ^ 2 / 3) * ε) * |Z c| := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hK_le : |K 0 c| ≤ Kmax := by
          dsimp only [Kmax]
          exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (K 0 r)) (Finset.mem_univ c)
        have hε_sq : ε ^ 2 ≤ ε := by
          rw [sq]; exact mul_le_of_le_one_left hε_pos.le hε_le_one
        have hdk : |dK 0 c| ≤ |K 0 c| * (ε * Bz) ^ 2 / 3 := by
          dsimp only [dK]; rw [Matrix.sub_apply]; exact hNuz c
        calc |dK 0 c| ≤ |K 0 c| * (ε * Bz) ^ 2 / 3 := hdk
          _ = |K 0 c| * Bz ^ 2 / 3 * ε ^ 2 := by ring
          _ ≤ Kmax * Bz ^ 2 / 3 * ε :=
              mul_le_mul (by gcongr) hε_sq (sq_nonneg _) (by positivity)
      rw [← Finset.mul_sum] at h2
      exact h1.trans h2
    have hux_sum : |((tildeN.tildeNux *ᵥ x) 0)| ≤
        (Kmax * Bz ^ 2 / 6 * ε) * ∑ col : Fin nn.totalNeurons, |x col| := by
      have h1 : |(tildeN.tildeNux *ᵥ x) 0| ≤
          ∑ col : Fin nn.totalNeurons, |tildeN.tildeNux 0 col| * |x col| := by
        rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun col _ ↦ by rw [abs_mul])
      have h2 : ∑ col : Fin nn.totalNeurons, |tildeN.tildeNux 0 col| * |x col| ≤
          ∑ col : Fin nn.totalNeurons, (Kmax * Bz ^ 2 / 6 * ε) * |x col| :=
        Finset.sum_le_sum fun col _ ↦ mul_le_mul_of_nonneg_right (hNux col) (abs_nonneg _)
      rw [← Finset.mul_sum] at h2
      exact h1.trans h2
    have hZ_cross : 2 * dotProduct Z (PB *ᵥ (dK *ᵥ Z)) ≤
        2 * M_PB * (Kmax * Bz ^ 2 / 3) * (n₀ : ℝ) * ε * dotProduct Z Z := by
      have hsq := sum_abs_sq_le_card_dot Z
      have hchain : 2 * |dotProduct Z (PB *ᵥ (dK *ᵥ Z))| ≤
          2 * M_PB * (Kmax * Bz ^ 2 / 3) * (n₀ : ℝ) * ε * dotProduct Z Z := by
        calc 2 * |dotProduct Z (PB *ᵥ (dK *ᵥ Z))|
            ≤ 2 * (M_PB * ∑ i : Fin n₀, |Z i|) * |(dK *ᵥ Z) 0| := by
              linarith [hdot_PB (dK *ᵥ Z)]
          _ ≤ 2 * (M_PB * ∑ i : Fin n₀, |Z i|) * ((Kmax * Bz ^ 2 / 3) * ε * ∑ c : Fin n₀, |Z c|) :=
              mul_le_mul_of_nonneg_left hdK_sum (by positivity)
          _ = 2 * M_PB * (Kmax * Bz ^ 2 / 3) * ε * (∑ i : Fin n₀, |Z i|) ^ 2 := by ring
          _ ≤ 2 * M_PB * (Kmax * Bz ^ 2 / 3) * ε * ((n₀ : ℝ) * dotProduct Z Z) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 * M_PB * (Kmax * Bz ^ 2 / 3) * (n₀ : ℝ) * ε * dotProduct Z Z := by ring
      linarith [le_abs_self (dotProduct Z (PB *ᵥ (dK *ᵥ Z))), hchain]
    have hcard : (nn.totalNeurons : ℝ) = 20 := by exact_mod_cast hnφ_eq
    have hx_cross : 2 * dotProduct Z (PB *ᵥ (tildeN.tildeNux *ᵥ x)) ≤
        M_PB * (Kmax * Bz ^ 2 / 6) * ε * (20 * dotProduct Z Z + (n₀ : ℝ) * dotProduct x x) := by
      have hprod_sum : 2 * (∑ i : Fin n₀, |Z i|) * (∑ col : Fin nn.totalNeurons, |x col|) ≤
          20 * dotProduct Z Z + (n₀ : ℝ) * dotProduct x x := by
        have hsqZ := sum_abs_sq_le_card_dot Z
        have hsqX := sum_abs_sq_le_card_dot x
        rw [hcard] at hsqX
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀1
        have hamgm : 20 * (n₀ : ℝ) * (2 * (∑ i : Fin n₀, |Z i|) *
            (∑ col : Fin nn.totalNeurons, |x col|)) ≤
            20 * (n₀ : ℝ) * (20 * dotProduct Z Z + (n₀ : ℝ) * dotProduct x x) := by
          have hsq0 : 0 ≤ (20 * (∑ i : Fin n₀, |Z i|) -
              (n₀ : ℝ) * (∑ col : Fin nn.totalNeurons, |x col|)) ^ 2 := sq_nonneg _
          have h400 : 400 * (∑ i : Fin n₀, |Z i|) ^ 2 ≤ 400 * ((n₀ : ℝ) * dotProduct Z Z) :=
            mul_le_mul_of_nonneg_left hsqZ (by norm_num)
          have hn0sq : (n₀ : ℝ) ^ 2 * (∑ col : Fin nn.totalNeurons, |x col|) ^ 2 ≤
              (n₀ : ℝ) ^ 2 * (20 * dotProduct x x) :=
            mul_le_mul_of_nonneg_left hsqX (sq_nonneg _)
          linarith only [hsq0, h400, hn0sq]
        exact le_of_mul_le_mul_left hamgm (by positivity)
      have hchain : 2 * |dotProduct Z (PB *ᵥ (tildeN.tildeNux *ᵥ x))| ≤
          M_PB * (Kmax * Bz ^ 2 / 6) * ε * (20 * dotProduct Z Z + (n₀ : ℝ) * dotProduct x x) := by
        calc 2 * |dotProduct Z (PB *ᵥ (tildeN.tildeNux *ᵥ x))|
            ≤ 2 * (M_PB * (∑ i : Fin n₀, |Z i|) * |(tildeN.tildeNux *ᵥ x) 0|) := by
              linarith [hdot_PB (tildeN.tildeNux *ᵥ x)]
          _ ≤ 2 * (M_PB * (∑ i : Fin n₀, |Z i|) *
                ((Kmax * Bz ^ 2 / 6 * ε) * ∑ col : Fin nn.totalNeurons, |x col|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hux_sum (by positivity)) zero_le_two
          _ = M_PB * (Kmax * Bz ^ 2 / 6) * ε *
                (2 * (∑ i : Fin n₀, |Z i|) * (∑ col : Fin nn.totalNeurons, |x col|)) := by ring
          _ ≤ M_PB * (Kmax * Bz ^ 2 / 6) * ε *
                (20 * dotProduct Z Z + (n₀ : ℝ) * dotProduct x x) :=
              mul_le_mul_of_nonneg_left hprod_sum (by positivity)
      linarith [le_abs_self (dotProduct Z (PB *ᵥ (tildeN.tildeNux *ᵥ x))), hchain]
    have hnu_bound :
        ∑ row : Fin nn.totalNeurons,
          ((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤
          40 * (n₀ : ℝ) * ε * dotProduct Z Z +
            800 * (Bz ^ 2 / 6) ^ 2 * ε * dotProduct x x := by
      have hrow_le : ∀ row : Fin nn.totalNeurons,
          ((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤
            2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z) +
              2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x) := by
        intro row
        have ha : ((tildeN.tildeNvz *ᵥ Z) row) ^ 2 ≤ ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z := by
          have habs : |(tildeN.tildeNvz *ᵥ Z) row| ≤ ε * ∑ c : Fin n₀, |Z c| := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hNvz row c) (abs_nonneg _)
          calc ((tildeN.tildeNvz *ᵥ Z) row) ^ 2 = |(tildeN.tildeNvz *ᵥ Z) row| ^ 2 :=
                (sq_abs _).symm
            _ ≤ (ε * ∑ c : Fin n₀, |Z c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = ε ^ 2 * (∑ c : Fin n₀, |Z c|) ^ 2 := by ring
            _ ≤ ε ^ 2 * ((n₀ : ℝ) * dotProduct Z Z) :=
                mul_le_mul_of_nonneg_left (sum_abs_sq_le_card_dot Z) (sq_nonneg _)
            _ = ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z := by ring
        have hb : ((tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤
            ((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x := by
          have habs : |(tildeN.tildeNvx *ᵥ x) row| ≤
              ((ε * Bz) ^ 2 / 6) * ∑ col : Fin nn.totalNeurons, |x col| := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun col _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hNvx row col) (abs_nonneg _)
          have hsqX := sum_abs_sq_le_card_dot x
          rw [hcard] at hsqX
          calc ((tildeN.tildeNvx *ᵥ x) row) ^ 2 = |(tildeN.tildeNvx *ᵥ x) row| ^ 2 :=
                (sq_abs _).symm
            _ ≤ (((ε * Bz) ^ 2 / 6) * ∑ col : Fin nn.totalNeurons, |x col|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = ((ε * Bz) ^ 2 / 6) ^ 2 * (∑ col : Fin nn.totalNeurons, |x col|) ^ 2 := by ring
            _ ≤ ((ε * Bz) ^ 2 / 6) ^ 2 * (20 * dotProduct x x) :=
                mul_le_mul_of_nonneg_left hsqX (sq_nonneg _)
            _ = ((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x := by ring
        have hsq_add : ((tildeN.tildeNvz *ᵥ Z) row + (tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤
            2 * ((tildeN.tildeNvz *ᵥ Z) row) ^ 2 + 2 * ((tildeN.tildeNvx *ᵥ x) row) ^ 2 := by
          nlinarith only [sq_nonneg ((tildeN.tildeNvz *ᵥ Z) row - (tildeN.tildeNvx *ᵥ x) row)]
        change ((tildeN.tildeNvz *ᵥ Z) row + (tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤ _
        linarith only [hsq_add, ha, hb]
      have hsum_le : ∑ row : Fin nn.totalNeurons,
            ((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) row) ^ 2 ≤
          20 * (2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z) +
            2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x)) := by
        calc _ ≤ ∑ _ : Fin nn.totalNeurons,
              (2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z) +
                2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x)) :=
              Finset.sum_le_sum fun row _ ↦ hrow_le row
          _ = 20 * _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hcard]
      have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε_pos.le hε_le_one
      have hε4 : ε ^ 4 ≤ ε := calc
        ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε * ε := mul_le_mul hε2 hε2 (sq_nonneg _) hε_pos.le
        _ = ε ^ 2 := (sq ε).symm
        _ ≤ ε := hε2
      have h1_le : 20 * (2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z)) ≤
          40 * (n₀ : ℝ) * ε * dotProduct Z Z := by
        calc 20 * (2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z))
            = 40 * (n₀ : ℝ) * ε ^ 2 * dotProduct Z Z := by ring
          _ ≤ 40 * (n₀ : ℝ) * ε * dotProduct Z Z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2 (by positivity)) hZ_nn
      have h2_le : 20 * (2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x)) ≤
          800 * (Bz ^ 2 / 6) ^ 2 * ε * dotProduct x x := by
        calc 20 * (2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x))
            = 800 * (Bz ^ 2 / 6) ^ 2 * ε ^ 4 * dotProduct x x := by ring
          _ ≤ 800 * (Bz ^ 2 / 6) ^ 2 * ε * dotProduct x x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε4 (by positivity)) hx_nn
      calc _ ≤ _ := hsum_le
        _ = 20 * (2 * (ε ^ 2 * (n₀ : ℝ) * dotProduct Z Z)) +
            20 * (2 * (((ε * Bz) ^ 2 / 6) ^ 2 * 20 * dotProduct x x)) := by ring
        _ ≤ _ := add_le_add h1_le h2_le
    have hsec_eq :
        (∑ i : Fin nn.totalNeurons,
          1 * (((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) i) ^ 2 - (x i) ^ 2)) +
          τ * ∑ i : Fin nn.totalNeurons, 1 * (x i) ^ 2 =
        (∑ i : Fin nn.totalNeurons, ((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) i) ^ 2) -
          (1 - τ) * dotProduct x x := by
      simp only [one_mul, Finset.sum_sub_distrib, dotProduct]
      have hxx : ∑ i : Fin nn.totalNeurons, x i * x i = ∑ i : Fin nn.totalNeurons, x i ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      rw [hxx]; ring
    have hu_err_eq : dotProduct Z (PB *ᵥ u_err) =
        dotProduct Z (PB *ᵥ (dK *ᵥ Z)) + dotProduct Z (PB *ᵥ (tildeN.tildeNux *ᵥ x)) := by
      dsimp only [u_err]; rw [Matrix.mulVec_add, dotProduct_add]
    have htot_le :
        dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z) +
          2 * dotProduct Z (PB *ᵥ u_err) +
          ((∑ i : Fin nn.totalNeurons,
            1 * (((tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) i) ^ 2 - (x i) ^ 2)) +
            τ * ∑ i : Fin nn.totalNeurons, 1 * (x i) ^ 2) ≤
        -(c₁ / 2) * dotProduct Z Z - ((1 - τ) / 2) * dotProduct x x := by
      have hlb := hquad_lb Z
      have hCZ_dot : CZ * ε * dotProduct Z Z ≤ (c₁ / 2) * dotProduct Z Z :=
        mul_le_mul_of_nonneg_right hε_CZ hZ_nn
      have hCx_dot : Cx * ε * dotProduct x x ≤ ((1 - τ) / 2) * dotProduct x x :=
        mul_le_mul_of_nonneg_right hε_Cx hx_nn
      rw [hsec_eq, hu_err_eq]
      dsimp only [CZ, Cx] at hCZ_dot hCx_dot
      linarith
    have hneg_pos : 0 < (c₁ / 2) * dotProduct Z Z + ((1 - τ) / 2) * dotProduct x x := by
      have hm : min (c₁ / 2) ((1 - τ) / 2) * (dotProduct Z Z + dotProduct x x) ≤
          (c₁ / 2) * dotProduct Z Z + ((1 - τ) / 2) * dotProduct x x := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (c₁ / 2) ((1 - τ) / 2)) hZ_nn
        have h2 := mul_le_mul_of_nonneg_right (min_le_right (c₁ / 2) ((1 - τ) / 2)) hx_nn
        linarith
      have hmin_pos : 0 < min (c₁ / 2) ((1 - τ) / 2) := lt_min (by linarith) (by linarith)
      linarith [mul_pos hmin_pos hv_ne, hm]
    linarith [hQ1_split, htot_le, hneg_pos]

private lemma coreLyapunovMatrix_smul {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ c : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    coreLyapunovMatrix A B (c • P) (c • lam) δ τ tildeN =
      c • coreLyapunovMatrix A B P lam δ τ tildeN := by
  have hQ1 : lyapunovQ1Star A B (c • P) δ = c • lyapunovQ1Star A B P δ := by
    rw [lyapunovQ1Star_def, lyapunovQ1Star_def, Matrix.fromBlocks_smul]
    congr 1 <;> simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm (2 * δ) c P,
      smul_zero]
  have hQ2 : normalizedSectorMatrix (c • lam) = c • normalizedSectorMatrix lam := by
    rw [normalizedSectorMatrix_def, normalizedSectorMatrix_def, Matrix.diagonal_smul,
      Matrix.fromBlocks_smul]
    congr 1 <;> simp only [smul_neg, smul_zero]
  have hQ3 : lyapunovQ3 (c • P) (c • lam) τ = c • lyapunovQ3 P lam τ := by
    rw [lyapunovQ3_def, lyapunovQ3_def, Matrix.diagonal_smul, Matrix.fromBlocks_smul]
    congr 1 <;> simp only [smul_comm τ c, smul_zero]
  rw [coreLyapunovMatrix_def, coreLyapunovMatrix_def, hQ1, hQ2, hQ3, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add]

private lemma exists_norm_sq_le_quadForm_posDef {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hP : P.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : Fin n₀ → ℝ, ‖Z‖ ^ 2 ≤ C * dotProduct Z (P *ᵥ Z) := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  let C : ℝ := (∑ j : Fin n₀, P⁻¹ j j) + 1
  have hdiag_nn : ∀ j : Fin n₀, 0 ≤ P⁻¹ j j := fun j ↦ (hP.inv.diag_pos (i := j)).le
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j : Fin n₀, P⁻¹ j j := Finset.sum_nonneg fun j _ ↦ hdiag_nn j
    linarith
  refine ⟨C, hC_pos, fun v ↦ ?_⟩
  have hv_nn : 0 ≤ dotProduct v (P *ᵥ v) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v
  have hcoord : ∀ j : Fin n₀, |v j| ≤ Real.sqrt (C * dotProduct v (P *ᵥ v)) := fun j ↦ by
    have hcs := hP.inv.star_dotProduct_mulVec_mul_le (Pi.single j 1) (P *ᵥ v)
    simp only [star_trivial] at hcs
    have h1 : dotProduct (Pi.single j 1) (P⁻¹ *ᵥ (P *ᵥ v)) = v j := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]; simp
    have h2 : dotProduct (Pi.single j 1) (P⁻¹ *ᵥ Pi.single j 1) = P⁻¹ j j := by
      rw [dotProduct, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
        Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    have h3 : dotProduct (P *ᵥ v) (P⁻¹ *ᵥ (P *ᵥ v)) = dotProduct v (P *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec, dotProduct_comm]
    rw [h1, h2, h3] at hcs
    have hj_le : P⁻¹ j j ≤ C := by
      have hle := Finset.single_le_sum (fun k _ ↦ hdiag_nn k) (Finset.mem_univ j); linarith
    exact Real.abs_le_sqrt
      ((sq (v j)).trans_le (hcs.trans (mul_le_mul_of_nonneg_right hj_le hv_nn)))
  have hnorm : ‖v‖ ≤ Real.sqrt (C * dotProduct v (P *ᵥ v)) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
      simpa only [Real.norm_eq_abs] using hcoord j
  exact (pow_le_pow_left₀ (norm_nonneg v) hnorm 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hC_pos.le hv_nn))

/-- Joint scaling certification for `twoLayerTanhController`: given any closed-loop quadratic
lower bound for `A + B * K`, produces `ε > 0`, `P ≻ 0`, `λ > 0`, and linearized synthesis
variables `v : SynthesisCertVars` certifying non-zero NN weights, `coreLyapunovMatrix` negativity,
both `stateConstraintLMI` and `literalStateConstraintLMI`, `synthesisLMI`, `roaSet` inclusion, and
actuator safety `|nn.evalScalar Z| ≤ uMax` on $\mathcal{E}(P)$. -/
theorem twoLayerTanhController_certified_of_quad_lb {n₀ : ℕ}
    (hn₀1 : 1 ≤ n₀) (hn₀10 : n₀ ≤ 10)
    (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) (hK : K ≠ 0)
    {P₀ : Matrix (Fin n₀) (Fin n₀) ℝ} (hP₀ : P₀.PosDef)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 1 ≤ zMax i)
    {uMax : ℝ} (huMax : 0 < uMax)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hquad_lb : ∀ Z : Fin n₀ → ℝ, c₁ * dotProduct Z Z ≤
      -dotProduct Z (((A + B * K)ᵀ * P₀ + P₀ * (A + B * K) + (2 * δ + τ) • P₀) *ᵥ Z)) :
    ∃ (ε : ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ)
      (lam : Fin (twoLayerTanhController K ε).totalNeurons → ℝ)
      (v : SynthesisCertVars n₀ 1 (twoLayerTanhController K ε).totalNeurons),
      0 < ε ∧
      let nn := twoLayerTanhController K ε
      let tildeN := nn.toIsolated.tanhNormalizedBlock (-zMax) zMax
      nn.W 0 ≠ 0 ∧ nn.W 1 ≠ 0 ∧ nn.WOut ≠ 0 ∧
      P.PosDef ∧ (∀ i, 0 < lam i) ∧
      (-coreLyapunovMatrix A B P lam δ τ tildeN).PosDef ∧
      (∀ i, (stateConstraintLMI P 1 zMax i).PosSemidef) ∧
      (∀ i, (literalStateConstraintLMI P 1 zMax i).PosSemidef) ∧
      ellipsoidSet P ⊆ symmetricPolytope 1 zMax ∧
      ellipsoidSet P ⊆ roaSet A B nn.toIsolated nn.isStrictLowerTriangular_toIsolated 1 zMax ∧
      (∀ Z ∈ ellipsoidSet P, |nn.evalScalar Z| ≤ uMax) ∧
      v.H1.PosDef ∧ (∀ i, 0 < v.h2 i) ∧ (synthesisLMI A B δ τ v).PosDef ∧
      tildeN = v.recoveredBlock ∧
      (∀ i, (stateConstraintLmiH1 v.H1 1 zMax i).PosSemidef) := by
  have hzMax_pos : ∀ i, 0 < zMax i := fun i ↦ lt_of_lt_of_le zero_lt_one (hzMax i)
  obtain ⟨ε, hε, hlmi₀⟩ := twoLayerTanhController_coreLyapunovMatrix_negDef
    hn₀1 hn₀10 A B K hP₀ δ hτ1 hzMax_pos hc₁ hquad_lb
  set nn := twoLayerTanhController K ε
  set tildeN := nn.toIsolated.tanhNormalizedBlock (-zMax) zMax
  obtain ⟨CP, hCP_pos, hCP⟩ := exists_norm_sq_le_quadForm_posDef hP₀
  have hφ : nn.φ = Real.tanh := twoLayerTanhController_φ K ε
  obtain ⟨Ku, hKu⟩ := nn.exists_lipschitzWith_eval (hφ ▸ lipschitzWith_one_tanh)
  let c : ℝ := max (CP + 1) (CP * (Ku : ℝ) ^ 2 / uMax ^ 2 + 1)
  have hc_pos : 0 < c := by positivity
  have hCP_le_c : CP ≤ c := by
    have : CP ≤ CP + 1 := by linarith
    exact this.trans (le_max_left _ _)
  have hKu_le_c : CP * (Ku : ℝ) ^ 2 / uMax ^ 2 ≤ c := by
    have : CP * (Ku : ℝ) ^ 2 / uMax ^ 2 ≤ CP * (Ku : ℝ) ^ 2 / uMax ^ 2 + 1 := by linarith
    exact this.trans (le_max_right _ _)
  let P : Matrix (Fin n₀) (Fin n₀) ℝ := c • P₀
  let lam : Fin nn.totalNeurons → ℝ := c • (fun _ ↦ 1)
  have hP : P.PosDef := hP₀.smul hc_pos
  have hlam : ∀ i, 0 < lam i := fun i ↦ by simp [lam, hc_pos]
  have hlmi_scaled : (-coreLyapunovMatrix A B P lam δ τ tildeN).PosDef := by
    change (-coreLyapunovMatrix A B (c • P₀) (c • fun _ ↦ 1) δ τ tildeN).PosDef
    rw [coreLyapunovMatrix_smul, ← smul_neg]
    exact hlmi₀.smul hc_pos
  have hZ_sqrt_sub : ∀ Z ∈ ellipsoidSet P, ∀ i : Fin n₀, |Z i| ≤ Real.sqrt (zMax i) := by
    intro Z hZ i
    rw [mem_ellipsoidSet_iff] at hZ
    have hZ0 : dotProduct Z (P₀ *ᵥ Z) ≤ 1 / c := by
      have : c * dotProduct Z (P₀ *ᵥ Z) ≤ 1 := by
        simpa only [P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hZ
      rw [le_div_iff₀ hc_pos]; linarith
    have hnorm_sq : ‖Z‖ ^ 2 ≤ 1 := by
      calc ‖Z‖ ^ 2 ≤ CP * dotProduct Z (P₀ *ᵥ Z) := hCP Z
        _ ≤ CP * (1 / c) := mul_le_mul_of_nonneg_left hZ0 hCP_pos.le
        _ ≤ 1 := by rw [mul_one_div, div_le_one hc_pos]; exact hCP_le_c
    have hZi_sq : |Z i| ^ 2 ≤ 1 := by
      have hpi : |Z i| ≤ ‖Z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm Z i
      exact (pow_le_pow_left₀ (abs_nonneg _) hpi 2).trans hnorm_sq
    have hZi_le1 : |Z i| ≤ 1 := by
      nlinarith [abs_nonneg (Z i), sq_nonneg (|Z i| - 1)]
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (zMax i) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hzMax i)
    exact hZi_le1.trans hsqrt1
  let sSqrt : Fin n₀ → ℝ := fun i ↦ Real.sqrt (zMax i)
  have hsSqrt_nn : ∀ i, 0 ≤ sSqrt i := fun i ↦ Real.sqrt_nonneg _
  have hSub_sqrt : ellipsoidSet P ⊆ symmetricPolytope 1 sSqrt := fun Z hZ ↦ by
    rw [mem_symmetricPolytope_iff]
    intro i
    simp only [Matrix.one_mulVec]
    exact abs_le.mp (hZ_sqrt_sub Z hZ i)
  have hlmi_sqrt : ∀ i, (stateConstraintLMI P 1 sSqrt i).PosSemidef :=
    (ellipsoidSet_subset_symmetricPolytope_iff hP 1 hsSqrt_nn).mp hSub_sqrt
  have hlmi4_lit : ∀ i, (literalStateConstraintLMI P 1 zMax i).PosSemidef := fun i ↦ by
    have heq : stateConstraintLMI P 1 sSqrt i = literalStateConstraintLMI P 1 zMax i := by
      rw [stateConstraintLMI_def, literalStateConstraintLMI_def]
      congr 1
      ext r c'
      simp [sSqrt, Real.sq_sqrt (hzMax_pos i).le]
    exact heq ▸ hlmi_sqrt i
  have hSub_poly : ellipsoidSet P ⊆ symmetricPolytope 1 zMax := fun Z hZ ↦ by
    rw [mem_symmetricPolytope_iff]
    intro i
    simp only [Matrix.one_mulVec]
    have hs1 : Real.sqrt (zMax i) ≤ zMax i := by
      have : (Real.sqrt (zMax i)) ^ 2 ≤ (zMax i) ^ 2 := by
        rw [Real.sq_sqrt (hzMax_pos i).le]
        nlinarith [hzMax i]
      exact le_of_sq_le_sq this (hzMax_pos i).le
    exact abs_le.mp ((hZ_sqrt_sub Z hZ i).trans hs1)
  have hlmi4 : ∀ i, (stateConstraintLMI P 1 zMax i).PosSemidef :=
    (ellipsoidSet_subset_symmetricPolytope_iff hP 1 fun i ↦ (hzMax_pos i).le).mp hSub_poly
  have hBox :
      symmetricPolytope (1 : Matrix (Fin n₀) (Fin n₀) ℝ) zMax ⊆ hypercubeSet (-zMax) zMax := by
    rw [symmetricPolytope_one_eq_hypercubeSet]
  obtain ⟨hub, hvb⟩ := nn.toIsolated_zero_biases (twoLayerTanhController_b K ε)
    (twoLayerTanhController_bOut K ε)
  have htrunc := nn.trunc_lyapunov_roa_certificate (twoLayerTanhController_φ K ε)
    (twoLayerTanhController_b K ε) (twoLayerTanhController_bOut K ε) A B 1
    (fun i ↦ (hzMax_pos i).le) (-zMax) zMax hBox hP (fun i ↦ (hlam i).le) hδ hτ0 hlmi_scaled hlmi4
  have hu_safe : ∀ Z ∈ ellipsoidSet P, |nn.evalScalar Z| ≤ uMax := by
    intro Z hZ
    rw [mem_ellipsoidSet_iff] at hZ
    have hZ0 : dotProduct Z (P₀ *ᵥ Z) ≤ 1 / c := by
      have : c * dotProduct Z (P₀ *ᵥ Z) ≤ 1 := by
        simpa only [P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hZ
      rw [le_div_iff₀ hc_pos]; linarith
    have hev0 : nn.eval 0 = 0 := nn.eval_zero_eq_zero (twoLayerTanhController_b K ε)
      (twoLayerTanhController_bOut K ε) (by rw [hφ]; exact Real.tanh_zero)
    have hlip : |nn.evalScalar Z| ≤ (Ku : ℝ) * ‖Z‖ := by
      have h0 : |nn.evalScalar Z| ≤ ‖nn.eval Z‖ := by
        simpa only [FeedforwardController.evalScalar_def, Real.norm_eq_abs] using
          norm_le_pi_norm (nn.eval Z) 0
      have hdist : ‖nn.eval Z‖ ≤ (Ku : ℝ) * ‖Z‖ := by
        simpa only [dist_zero_right, hev0] using hKu.dist_le_mul Z 0
      exact h0.trans hdist
    have hsq : |nn.evalScalar Z| ^ 2 ≤ uMax ^ 2 := by
      calc |nn.evalScalar Z| ^ 2 ≤ ((Ku : ℝ) * ‖Z‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlip 2
        _ = (Ku : ℝ) ^ 2 * ‖Z‖ ^ 2 := by ring
        _ ≤ (Ku : ℝ) ^ 2 * (CP * dotProduct Z (P₀ *ᵥ Z)) :=
            mul_le_mul_of_nonneg_left (hCP Z) (sq_nonneg _)
        _ ≤ (Ku : ℝ) ^ 2 * (CP * (1 / c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ0 hCP_pos.le) (sq_nonneg _)
        _ = (CP * (Ku : ℝ) ^ 2) / c := by ring
        _ ≤ uMax ^ 2 := by
            rw [div_le_iff₀ hc_pos]
            have hle : CP * (Ku : ℝ) ^ 2 ≤ uMax ^ 2 * c := by
              have hmul := mul_le_mul_of_nonneg_right hKu_le_c (sq_pos_of_pos huMax).le
              rw [div_mul_cancel₀ _ (sq_pos_of_pos huMax).ne'] at hmul
              exact hmul.trans_eq (mul_comm _ _)
            exact hle
    exact le_of_sq_le_sq hsq huMax.le
  let H1 : Matrix (Fin n₀) (Fin n₀) ℝ := P⁻¹
  let h2 : Fin nn.totalNeurons → ℝ := fun i ↦ (lam i)⁻¹
  let H2 : Matrix (Fin nn.totalNeurons) (Fin nn.totalNeurons) ℝ := Matrix.diagonal h2
  let v : SynthesisCertVars n₀ 1 nn.totalNeurons :=
    ⟨H1, h2, tildeN.tildeNuz * H1, tildeN.tildeNux * H2, tildeN.tildeNvz * H1, tildeN.tildeNvx * H2⟩
  have hH1 : v.H1.PosDef := hP.inv
  have hh2 : ∀ i, 0 < v.h2 i := fun i ↦ inv_pos.mpr (hlam i)
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hH1_det : IsUnit H1.det := (Matrix.isUnit_iff_isUnit_det H1).mp hH1.isUnit
  have hH1_inv : v.H1⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP_det
  have hh2_inv : (fun i ↦ (v.h2 i)⁻¹) = lam := funext fun i ↦ inv_inv (lam i)
  have hH2_pd : v.H2.PosDef := (SynthesisCertVars.H2_def v) ▸ Matrix.PosDef.diagonal hh2
  have hH2_det : IsUnit v.H2.det := (Matrix.isUnit_iff_isUnit_det v.H2).mp hH2_pd.isUnit
  have hH2_eq : v.H2 = H2 := by rw [SynthesisCertVars.H2_def v]
  have hL2 : v.L2 = tildeN.tildeNux * v.H2 := by dsimp only [v]; rw [hH2_eq]
  have hL4 : v.L4 = tildeN.tildeNvx * v.H2 := by dsimp only [v]; rw [hH2_eq]
  have hrec : tildeN = v.recoveredBlock := by
    ext r c'
    · rw [SynthesisCertVars.recoveredBlock_tildeNuz]
      dsimp only [v]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv H1 hH1_det, Matrix.mul_one]
    · rw [SynthesisCertVars.recoveredBlock_tildeNux, hL2, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv v.H2 hH2_det, Matrix.mul_one]
    · rw [SynthesisCertVars.recoveredBlock_tildeNvz]
      dsimp only [v]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv H1 hH1_det, Matrix.mul_one]
    · rw [SynthesisCertVars.recoveredBlock_tildeNvx, hL4, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv v.H2 hH2_det, Matrix.mul_one]
  have hSynth : (synthesisLMI A B δ τ v).PosDef := by
    rw [synthesisLMI_posDef_iff A B δ τ hH1 hh2, hH1_inv, hh2_inv, ← hrec]
    exact hlmi_scaled
  have hStateH1 : ∀ i, (stateConstraintLmiH1 v.H1 1 zMax i).PosSemidef := fun i ↦ by
    rw [stateConstraintLmiH1_posSemidef_iff hH1 1 zMax i, hH1_inv]
    exact hlmi4 i
  exact ⟨ε, P, lam, v, hε,
    twoLayerTanhController_W_zero_ne_zero hn₀1 K hε.ne',
    twoLayerTanhController_W_one_ne_zero hn₀1 K ε,
    twoLayerTanhController_WOut_ne_zero hn₀10 hK hε.ne',
    hP, hlam, hlmi_scaled, hlmi4, hlmi4_lit, hSub_poly, htrunc.2, hu_safe,
    hH1, hh2, hSynth, hrec, hStateH1⟩

/-- Full $L^2(0, 1)$ Hilbert-space closed-loop bridge for the Dirichlet resolvent-weighted stability
certificate: given any $z_0 \in L^2(0, 1)$ whose leading $n_0$ modal coordinates lie in
$\mathcal{E}(P)$, lifts `FeedforwardController.theorem_lyapunov_stability_dirichlet_resolvent` via
`canonicalHilbertBasis` to a global trajectory $z_{\mathrm{LP}} : \mathbb{R} \to L^2(0, 1)$ with
exact modal coordinates, forward invariance in $\mathcal{E}(P) \cap \mathcal{Z}$, exponential
$L^2(0, 1)$ decay $\|z_{\mathrm{LP}}(t)\|_{L^2}^2 \le C e^{-2\delta t}$, and convergence to $0$. -/
theorem exists_l2Solution_of_dirichlet_certificate {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0) (lamSys β : ℕ → ℝ) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (nn.toIsolated.tanhNormalizedBlock zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)
    (hstab : ∀ k ≥ n₀, -lamSys k + qc < -δ)
    (hres_sum : Summable (fun k : ℕ ↦ (β (k + n₀) / (lamSys (k + n₀) - qc - δ)) ^ 2))
    (z₀Lp : L2UnitInterval)
    (hz₀_ell : (fun i : Fin n₀ ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis i.val)) ∈
      ellipsoidSet P) :
    ∃ (z : ℕ → ℝ → ℝ) (zLp : ℝ → L2UnitInterval),
      zLp 0 = z₀Lp ∧
      IsModalClosedLoopSol n₀ lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated z ∧
      (∀ t ≥ 0, ∀ n : ℕ, @inner ℝ L2UnitInterval _ (zLp t) (canonicalHilbertBasis n) = z n t) ∧
      (∀ t ≥ 0, (fun i : Fin n₀ ↦ z i.val t) ∈ ellipsoidSet P ∧
        (fun i : Fin n₀ ↦ z i.val t) ∈ symmetricPolytope S s) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖zLp t‖ ^ 2 ≤ C * Real.exp (-2 * δ * t)) ∧
      Filter.Tendsto zLp Filter.atTop (nhds 0) := by
  let z₀ : ℕ → ℝ := fun n ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis n)
  have hz₀_sum : Summable (fun n : ℕ ↦ (z₀ n) ^ 2) :=
    (hasSum_sq_inner_canonicalHilbertBasis z₀Lp).summable
  have hLip : LipschitzWith 1 nn.toIsolated.φ := by
    rw [nn.toIsolated_φ, hφ]; exact lipschitzWith_one_tanh
  obtain ⟨z, hz_init, hz_sol⟩ := exists_isModalClosedLoopSol n₀ lamSys β qc nn.toIsolated
    nn.isStrictLowerTriangular_toIsolated hLip z₀
  obtain ⟨-, hmodal⟩ := nn.theorem_lyapunov_stability_dirichlet_resolvent hφ hb hbOut lamSys β qc S
    hs zMin zMax hBox hP hlam hδ hτ hlmi1 hlmi4 hstab hres_sum
  have hz₀_ell' : (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P := by
    simpa only [hz_init] using hz₀_ell
  have hz₀_sum' : Summable (fun n : ℕ ↦ (z n 0) ^ 2) := by
    simpa only [hz_init] using hz₀_sum
  obtain ⟨hZ_mem, hz_sum, ⟨C, hC_nn, hC_decay⟩, hz_tend⟩ := hmodal z hz_sol hz₀_ell' hz₀_sum'
  have h2_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hmem_lp : ∀ {t : ℝ} (ht : 0 ≤ t),
      Memℓp (fun n : ℕ ↦ z n t) (2 : ENNReal) := fun {t} ht ↦ by
    refine memℓp_gen ?_
    simpa only [h2_toReal, Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using hz_sum t ht
  let zLp : ℝ → L2UnitInterval := fun t ↦
    if ht : 0 ≤ t then canonicalHilbertBasis.repr.symm ⟨fun n ↦ z n t, hmem_lp ht⟩ else 0
  have hzLp_norm_sq : ∀ {t : ℝ} (ht : 0 ≤ t), ‖zLp t‖ ^ 2 = ∑' n : ℕ, (z n t) ^ 2 := by
    intro t ht
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ z n t, hmem_lp ht⟩
    have hv_norm : ‖zLp t‖ = ‖v‖ := by
      dsimp only [zLp]
      rw [dite_eq_left ht, canonicalHilbertBasis.repr.symm.norm_map]
    have hcoe : (v : ℕ → ℝ) = fun n ↦ z n t := rfl
    have hrpow := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
    rw [hv_norm]
    simpa only [h2_toReal, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, hcoe] using hrpow
  refine ⟨z, zLp, ?_, hz_sol, ?_, hZ_mem, ⟨C, hC_nn, fun t ht ↦ ?_⟩, ?_⟩
  · apply canonicalHilbertBasis.repr.injective
    dsimp only [zLp]
    rw [dite_eq_left le_rfl, canonicalHilbertBasis.repr.apply_symm_apply]
    ext n
    rw [canonicalHilbertBasis.repr_apply_apply, real_inner_comm]
    exact hz_init n
  · intro t ht n
    rw [real_inner_comm, ← canonicalHilbertBasis.repr_apply_apply]
    dsimp only [zLp]
    rw [dite_eq_left ht, canonicalHilbertBasis.repr.apply_symm_apply]
  · rw [hzLp_norm_sq ht]
    exact hC_decay t ht
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt_tend : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (∑' n : ℕ, (z n t) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hz_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← hzLp_norm_sq ht, Real.sqrt_sq (norm_nonneg (zLp t))]

/-- Full $L^2(0, 1)$ Hilbert-space closed-loop bridge for the bounded-spillover Lyapunov stability
certificate: given any $z_0 \in L^2(0, 1)$ whose leading $n_0$ modal coordinates lie in
$\mathcal{E}(P)$, lifts `theorem_lyapunov_stability_bounded_spillover` via `canonicalHilbertBasis`
to a global trajectory $z_{\mathrm{LP}} : \mathbb{R} \to L^2(0, 1)$ with exact modal coordinates,
forward invariance in $\mathcal{E}(P) \cap \mathcal{Z}$, exponential $L^2(0, 1)$ decay
$\|z_{\mathrm{LP}}(t)\|_{L^2}^2 \le C e^{-2\delta t}$, and convergence to $0$. -/
theorem exists_l2Solution_of_bounded_spillover {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0) (lamSys β : ℕ → ℝ) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ τ α γ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hα : 0 < α) (hγ : 0 < γ)
    (hβ_sum : Summable (fun k : ℕ ↦ (β (k + n₀)) ^ 2))
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
      P lam δ τ (nn.toIsolated.tanhNormalizedBlock zMin zMax)).PosDef)
    (hlmi2 : ∀ k : ℕ, 2 * (-lamSys (k + n₀) + qc + δ) + 1 / α ≤ 0)
    (hlmi3 : (lyapunovQ3 P lam τ -
      (α * γ * (∑' k : ℕ, (β (k + n₀)) ^ 2)) •
        ((tildeRu (nn.toIsolated.tanhNormalizedBlock zMin zMax))ᵀ *
         tildeRu (nn.toIsolated.tanhNormalizedBlock zMin zMax))).PosSemidef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)
    (z₀Lp : L2UnitInterval)
    (hz₀_ell : (fun i : Fin n₀ ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis i.val)) ∈
      ellipsoidSet P) :
    ∃ (z : ℕ → ℝ → ℝ) (zLp : ℝ → L2UnitInterval),
      zLp 0 = z₀Lp ∧
      IsModalClosedLoopSol n₀ lamSys β qc nn.toIsolated nn.isStrictLowerTriangular_toIsolated z ∧
      (∀ t ≥ 0, ∀ n : ℕ, @inner ℝ L2UnitInterval _ (zLp t) (canonicalHilbertBasis n) = z n t) ∧
      (∀ t ≥ 0, (fun i : Fin n₀ ↦ z i.val t) ∈ ellipsoidSet P ∧
        (fun i : Fin n₀ ↦ z i.val t) ∈ symmetricPolytope S s) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖zLp t‖ ^ 2 ≤ C * Real.exp (-2 * δ * t)) ∧
      Filter.Tendsto zLp Filter.atTop (nhds 0) := by
  let z₀ : ℕ → ℝ := fun n ↦ @inner ℝ L2UnitInterval _ z₀Lp (canonicalHilbertBasis n)
  have hz₀_sum : Summable (fun n : ℕ ↦ (z₀ n) ^ 2) :=
    (hasSum_sq_inner_canonicalHilbertBasis z₀Lp).summable
  have hLip : LipschitzWith 1 nn.toIsolated.φ := by
    rw [nn.toIsolated_φ, hφ]; exact lipschitzWith_one_tanh
  obtain ⟨z, hz_init, hz_sol⟩ := exists_isModalClosedLoopSol n₀ lamSys β qc nn.toIsolated
    nn.isStrictLowerTriangular_toIsolated hLip z₀
  obtain ⟨hub, hvb⟩ := nn.toIsolated_zero_biases hb hbOut
  obtain ⟨-, hmodal⟩ := theorem_lyapunov_stability_bounded_spillover lamSys β qc nn.toIsolated
    nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ) hub hvb S hs zMin zMax hBox
    hP hlam hδ hτ hα hγ hβ_sum hlmi1 hlmi2 hlmi3 hlmi4
  have hz₀_ell' : (fun i : Fin n₀ ↦ z i.val 0) ∈ ellipsoidSet P := by
    simpa only [hz_init] using hz₀_ell
  have hz₀_sum' : Summable (fun n : ℕ ↦ (z n 0) ^ 2) := by
    simpa only [hz_init] using hz₀_sum
  obtain ⟨hZ_mem, -, -, hsum_all, hV_decay, hz_tend⟩ := hmodal z hz_sol hz₀_ell' hz₀_sum'
  let Z : ℝ → Fin n₀ → ℝ := fun t i ↦ z i.val t
  obtain ⟨-, htrunc_traj, -⟩ := trunc_lyapunov_roa_certificate
    (truncStateMatrix n₀ lamSys qc) (truncInputMatrix n₀ β)
    nn.toIsolated nn.isStrictLowerTriangular_toIsolated (nn.toIsolated_φ.trans hφ)
    hub hvb S hs zMin zMax hBox hP hlam hδ hτ hlmi1 hlmi4
  obtain ⟨-, -, -, ⟨M, hM_nn, hM_bound⟩⟩ :=
    htrunc_traj Z hz₀_ell' fun t ht ↦ hz_sol.hasDerivAt_truncVec ht
  let V0 : ℝ := dotProduct (Z 0) (P *ᵥ Z 0) + γ * (∑' k : ℕ, (z (k + n₀) 0) ^ 2)
  have hV0_quad_nn : 0 ≤ dotProduct (Z 0) (P *ᵥ Z 0) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (Z 0)
  have hV0_nn : 0 ≤ V0 :=
    add_nonneg hV0_quad_nn (mul_nonneg hγ.le (tsum_nonneg fun _ ↦ sq_nonneg _))
  let C : ℝ := (n₀ : ℝ) * M ^ 2 + V0 / γ
  have hC_nn : 0 ≤ C := add_nonneg (by positivity) (div_nonneg hV0_nn hγ.le)
  have hC_decay : ∀ t ≥ 0, (∑' n : ℕ, (z n t) ^ 2) ≤ C * Real.exp (-2 * δ * t) := by
    intro t ht
    have hVt := hV_decay t ht
    have hVt_quad_nn : 0 ≤ dotProduct (Z t) (P *ᵥ Z t) := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (Z t)
    have hhead : ∑ i ∈ Finset.range n₀, (z i t) ^ 2 ≤
        ((n₀ : ℝ) * M ^ 2) * Real.exp (-2 * δ * t) := by
      have hi_le : ∀ i ∈ Finset.range n₀, (z i t) ^ 2 ≤ M ^ 2 * Real.exp (-2 * δ * t) := by
        intro i hi
        let idx : Fin n₀ := ⟨i, Finset.mem_range.mp hi⟩
        have hpi : |Z t idx| ≤ ‖Z t‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Z t) idx
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpi.trans (hM_bound t ht).1) 2
        rw [sq_abs, mul_pow, sq (Real.exp (-δ * t)), ← Real.exp_add] at hsq
        simpa only [show -δ * t + -δ * t = -2 * δ * t by ring] using hsq
      exact (Finset.sum_le_sum hi_le).trans_eq (by simp [mul_assoc])
    have htail_le : (∑' k : ℕ, (z (k + n₀) t) ^ 2) ≤ (V0 / γ) * Real.exp (-2 * δ * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      dsimp only [V0] at hVt ⊢; linarith
    rw [((hsum_all t ht).2.sum_add_tsum_nat_add n₀).symm]
    dsimp only [C]; linarith [hhead, htail_le]
  have h2_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hmem_lp : ∀ {t : ℝ} (ht : 0 ≤ t),
      Memℓp (fun n : ℕ ↦ z n t) (2 : ENNReal) := fun {t} ht ↦ by
    refine memℓp_gen ?_
    simpa only [h2_toReal, Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using (hsum_all t ht).2
  let zLp : ℝ → L2UnitInterval := fun t ↦
    if ht : 0 ≤ t then canonicalHilbertBasis.repr.symm ⟨fun n ↦ z n t, hmem_lp ht⟩ else 0
  have hzLp_norm_sq : ∀ {t : ℝ} (ht : 0 ≤ t), ‖zLp t‖ ^ 2 = ∑' n : ℕ, (z n t) ^ 2 := by
    intro t ht
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ z n t, hmem_lp ht⟩
    have hv_norm : ‖zLp t‖ = ‖v‖ := by
      dsimp only [zLp]
      rw [dite_eq_left ht, canonicalHilbertBasis.repr.symm.norm_map]
    have hcoe : (v : ℕ → ℝ) = fun n ↦ z n t := rfl
    have hrpow := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
    rw [hv_norm]
    simpa only [h2_toReal, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, hcoe] using hrpow
  refine ⟨z, zLp, ?_, hz_sol, ?_, hZ_mem, ⟨C, hC_nn, fun t ht ↦ ?_⟩, ?_⟩
  · apply canonicalHilbertBasis.repr.injective
    dsimp only [zLp]
    rw [dite_eq_left le_rfl, canonicalHilbertBasis.repr.apply_symm_apply]
    ext n
    rw [canonicalHilbertBasis.repr_apply_apply, real_inner_comm]
    exact hz_init n
  · intro t ht n
    rw [real_inner_comm, ← canonicalHilbertBasis.repr_apply_apply]
    dsimp only [zLp]
    rw [dite_eq_left ht, canonicalHilbertBasis.repr.apply_symm_apply]
  · rw [hzLp_norm_sq ht]
    exact hC_decay t ht
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt_tend : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (∑' n : ℕ, (z n t) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hz_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← hzLp_norm_sq ht, Real.sqrt_sq (norm_nonneg (zLp t))]

/-- End-to-end PDE closed-loop $L^2(0, 1)$ exponential stabilization under Dirichlet boundary
actuation: for any classical solution $z(t, x)$ of $z_t = z_{xx} + q_c z$ with $z_x(t, 0) = 0$ and
$z(t, 1) = u_\phi(Z_{n_0}(t))$, if the initial leading $n_0$ modal coordinates lie in
$\mathcal{E}(P)$, then $Z_{n_0}(t) \in \mathcal{E}(P) \cap \mathcal{Z}$ for all $t \ge 0$ and
$\int_0^1 z(t, x)^2\,dx \le C e^{-2\delta t} \to 0$ as $t \to \infty$. -/
theorem pde_closedLoop_l2_stability_of_dirichlet_certificate {n_z n₀ ℓ : ℕ}
    (nn : FeedforwardController n₀ 1 ℓ) (hφ : nn.φ = Real.tanh)
    (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0) (qc : ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) {s : Fin n_z → ℝ} (hs : ∀ i, 0 ≤ s i)
    (zMin zMax : Fin n₀ → ℝ) (hBox : symmetricPolytope S s ⊆ hypercubeSet zMin zMax)
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.PosDef)
    {lam : Fin nn.totalNeurons → ℝ} (hlam : ∀ i, 0 ≤ lam i) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hlmi1 : (-coreLyapunovMatrix (truncStateMatrix n₀ canonicalEigenval qc)
      (truncInputMatrix n₀ canonicalBeta) P lam δ τ
      (nn.toIsolated.tanhNormalizedBlock zMin zMax)).PosDef)
    (hlmi4 : ∀ i : Fin n_z, (stateConstraintLMI P S s i).PosSemidef)
    (hstab : ∀ k ≥ n₀, -canonicalEigenval k + qc < -δ)
    {z : ℝ → ℝ → ℝ} {u' : ℝ → ℝ}
    (hz : IsReactionDiffusionSol (fun _ ↦ 1) qc z
      (fun t ↦ nn.evalScalar (fun i : Fin n₀ ↦
        ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x)))
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      deriv (fun y ↦ (1 : ℝ) * deriv (z q.1) y) q.2 + qc * z q.1 q.2)
      (Ici 0 ×ˢ Icc 0 1))
    (hu : ∀ t ≥ 0, HasDerivAt
      (fun r ↦ nn.evalScalar (fun i : Fin n₀ ↦
        ∫ x in (0 : ℝ)..1, z r x * canonicalEigenfun i.val x)) (u' t) t)
    (hu' : ContinuousOn u' (Ici 0))
    (hModal0 : ∀ n : ℕ, HasDerivAt
      (fun r ↦ ∫ x in (0 : ℝ)..1, z r x * canonicalEigenfun n x)
      ((-canonicalEigenval n + qc) * (∫ x in (0 : ℝ)..1, z 0 x * canonicalEigenfun n x) +
        canonicalBeta n * nn.evalScalar (fun i : Fin n₀ ↦
          ∫ x in (0 : ℝ)..1, z 0 x * canonicalEigenfun i.val x)) 0)
    (hz₀_ell : (fun i : Fin n₀ ↦ ∫ x in (0 : ℝ)..1, z 0 x * canonicalEigenfun i.val x) ∈
      ellipsoidSet P) :
    (∀ t ≥ 0,
      (fun i : Fin n₀ ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈ ellipsoidSet P ∧
      (fun i : Fin n₀ ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun i.val x) ∈
        symmetricPolytope S s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, (∫ x in (0 : ℝ)..1, (z t x) ^ 2) ≤ C * Real.exp (-2 * δ * t)) ∧
    Filter.Tendsto (fun t ↦ ∫ x in (0 : ℝ)..1, (z t x) ^ 2) Filter.atTop (nhds 0) := by
  let zModal : ℕ → ℝ → ℝ := fun n t ↦ ∫ x in (0 : ℝ)..1, z t x * canonicalEigenfun n x
  have hzModal_sol : IsModalClosedLoopSol n₀ canonicalEigenval canonicalBeta qc
      nn.toIsolated nn.isStrictLowerTriangular_toIsolated zModal := by
    rw [isModalClosedLoopSol_iff]
    intro t ht u n
    have hu_eq :
        nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated
          (fun i : Fin n₀ ↦ zModal i.val t) 0 =
        nn.evalScalar (fun i : Fin n₀ ↦ zModal i.val t) := by
      rw [nn.toIsolated_eval_eq, FeedforwardController.evalScalar_def]
    dsimp only [u]
    rw [hu_eq]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hModal0 n
    · have hmod := hasDerivAt_modalCoeff_of_isReactionDiffusionSol
        (p := fun _ ↦ (1 : ℝ)) (Φ := canonicalEigenfun n)
        (u := fun r ↦ nn.evalScalar (fun i : Fin n₀ ↦ zModal i.val r))
        (u' := u') (z := z) (lam := canonicalEigenval n) (qc := qc) (t := t)
        contDiff_const hu hu' hz hz_cont ht_pos
        (inSystemDomain_canonicalEigenfun n)
        (fun x _ ↦ sturmLiouvilleOp_one_canonicalEigenfun n x)
      have hb_cd : ContDiff ℝ 2 canonicalLiftB := by
        rw [canonicalLiftB_def]; exact (contDiff_id.pow 2).neg
      have hb0 : deriv canonicalLiftB 0 = 0 := by
        have h0 : HasDerivAt (fun x : ℝ ↦ -(x * x)) (-(1 * 0 + 0 * 1)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).neg
        have hbeq : canonicalLiftB = fun x : ℝ ↦ -(x * x) := funext fun x ↦ by
          rw [canonicalLiftB_apply, sq]
        rw [hbeq]
        exact h0.deriv.trans (by norm_num)
      have hbeta : -((1 : ℝ)) * deriv (canonicalEigenfun n) 1 = canonicalBeta n := by
        rw [← modalControlCoeff_eq_boundary contDiff_const hb_cd hb0
          (by norm_num [canonicalLiftB_def]) (inSystemDomain_canonicalEigenfun n)
          (fun x _ ↦ sturmLiouvilleOp_one_canonicalEigenfun n x)]
        exact modalControlCoeff_canonical_eq qc n
      rwa [hbeta] at hmod
  have hzLp : ∀ {t : ℝ} (ht : 0 ≤ t),
      MeasureTheory.MemLp (z t) 2 unitIntervalMeasure := fun {t} ht ↦ by
    have hcont : Continuous (z t) := (isReactionDiffusionSol_iff.mp hz t ht).1.continuous
    rw [unitIntervalMeasure_def,
      MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    exact (hcont.pow 2).integrableOn_Icc
  have hhasSum : ∀ {t : ℝ} (ht : 0 ≤ t),
      HasSum (fun n : ℕ ↦ (zModal n t) ^ 2) (∫ x in (0 : ℝ)..1, (z t x) ^ 2) := by
    intro t ht
    have hhas := hasSum_sq_inner_canonicalHilbertBasis ((hzLp ht).toLp (z t))
    have hcoord : (fun n : ℕ ↦
        (@inner ℝ L2UnitInterval _ ((hzLp ht).toLp (z t)) (canonicalHilbertBasis n)) ^ 2) =
        fun n : ℕ ↦ (zModal n t) ^ 2 := funext fun n ↦ by
      rw [canonicalHilbertBasis_apply, canonicalEigenfunLp_def, inner_toLp_unitIntervalMeasure]
    have hnorm : ‖(hzLp ht).toLp (z t)‖ ^ 2 = ∫ x in (0 : ℝ)..1, (z t x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_unitIntervalMeasure]
      exact intervalIntegral.integral_congr fun x _ ↦ (sq (z t x)).symm
    rwa [hcoord, hnorm] at hhas
  obtain ⟨-, hmodal⟩ := nn.theorem_lyapunov_stability_dirichlet_resolvent hφ hb hbOut
    canonicalEigenval canonicalBeta qc S hs zMin zMax hBox hP hlam hδ hτ hlmi1 hlmi4 hstab
    (summable_canonicalBeta_div_eigenval_sq hstab)
  obtain ⟨hZ_mem, -, ⟨C, hC_nn, hC_decay⟩, hz_tend⟩ :=
    hmodal zModal hzModal_sol hz₀_ell (hhasSum le_rfl).summable
  refine ⟨hZ_mem, ⟨C, hC_nn, fun t ht ↦ ?_⟩, ?_⟩
  · rw [← (hhasSum ht).tsum_eq]
    exact hC_decay t ht
  · refine hz_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hhasSum ht).tsum_eq

end Papers.arxiv_2511_11997
