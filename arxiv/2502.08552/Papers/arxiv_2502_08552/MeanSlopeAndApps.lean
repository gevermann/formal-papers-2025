module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08552.AttackModels
public import Papers.arxiv_2502_08552.Perturbation
public import Papers.arxiv_2502_08552.TransverseReactivity
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mean-Slope Scaling Relation, Counterexamples, and Network Dynamics Applications

This module formalizes the mean-slope scaling law for unidirectional intruder attacks, associated
counterexamples, and the network dynamics applications of Nazerian et al., *Extreme vulnerability to
intruder attacks destabilizes network dynamics* (`arXiv:2502.08552v5`), under standard Lean axioms:

- `meanAttackSymm`, its entry formulas, $y^\top \bar{P} y = -y^\top y$ on $\mathbf{1}^\perp$, and
  $V^\top \bar{P} V = -I$.
- The general non-balanced unidirectional mean-slope limit $\langle df / dc \rangle = -1 / N$ and
  its weight-balanced specialization (`mean_slope_of_isBalanced`).
- Counterexamples for the difference-quotient sign (`erratum6_eq8_sign_counterexample`) and the
  $-1$-eigenspace claim on `meanAttackSymm` (`erratum6_meanAttackSymm_not_eigenvector`).
- Applications to coupled oscillator synchronization, power grid swing dynamics
  (`swing_antiphase_coupling_add_pi`, `swing_antiphase_coupling_sub_pi`,
  `swing_modal_unstable_root`), and distributed robot formation control, plus joint
  intended-domain non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix Filter Topology
open scoped BigOperators Kronecker

section MeanSlope

variable {ι : Type*}

/-- The summed symmetrized unit unidirectional attack matrix
$\bar{P} = \sum_i \frac{1}{2}(P_i^u + (P_i^u)^\top)$. -/
noncomputable def meanAttackSymm [Fintype ι] [DecidableEq ι] :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  ∑ i : ι, symPart (attackMatUni i)

lemma meanAttackSymm_def [Fintype ι] [DecidableEq ι] :
    meanAttackSymm (ι := ι) = ∑ i : ι, symPart (attackMatUni i) := by rfl

private lemma isSymm_meanAttackSymm [Fintype ι] [DecidableEq ι] :
    (meanAttackSymm (ι := ι)).IsSymm := by
  ext a b
  simp [meanAttackSymm_def, Matrix.transpose_apply, Matrix.sum_apply, symPart_apply, add_comm]

@[simp]
lemma meanAttackSymm_inl_inl [Fintype ι] [DecidableEq ι] (i j : ι) :
    meanAttackSymm (Sum.inl i) (Sum.inl j) = if i = j then -1 else 0 := by
  simp only [meanAttackSymm_def, Matrix.sum_apply, symPart_apply, attackMatUni_inl_inl]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [hij, Ne.symm hij]

@[simp]
lemma meanAttackSymm_inl_inr [Fintype ι] [DecidableEq ι] (i : ι) (u : Unit) :
    meanAttackSymm (Sum.inl i) (Sum.inr u) = (2 : ℝ)⁻¹ := by
  simp only [meanAttackSymm_def, Matrix.sum_apply, symPart_apply, attackMatUni_inl_inr,
    attackMatUni_inr_inl, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
lemma meanAttackSymm_inr_inl [Fintype ι] [DecidableEq ι] (u : Unit) (j : ι) :
    meanAttackSymm (Sum.inr u) (Sum.inl j) = (2 : ℝ)⁻¹ := by
  rw [isSymm_meanAttackSymm.apply (Sum.inl j) (Sum.inr u), meanAttackSymm_inl_inr]

@[simp]
lemma meanAttackSymm_inr_inr [Fintype ι] [DecidableEq ι] (u v : Unit) :
    meanAttackSymm (ι := ι) (Sum.inr u) (Sum.inr v) = 0 := by
  simp [meanAttackSymm_def, Matrix.sum_apply, symPart_apply]

/-- On the zero-sum subspace $\mathbf{1}^\perp$, `meanAttackSymm` has exact quadratic form
$y^\top \bar{P} y = -y^\top y$. -/
theorem dotProduct_meanAttackSymm_mulVec_eq_neg_dotProduct [Fintype ι] [DecidableEq ι]
    {y : ι ⊕ Unit → ℝ} (hy : ∑ k : ι ⊕ Unit, y k = 0) :
    y ⬝ᵥ (meanAttackSymm *ᵥ y) = -(y ⬝ᵥ y) := by
  have hsum_inl : ∑ i : ι, y (Sum.inl i) = -y (Sum.inr ()) := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hy; linarith
  have hquad : y ⬝ᵥ (meanAttackSymm *ᵥ y) = ∑ i : ι, y ⬝ᵥ (attackMatUni i *ᵥ y) := by
    rw [meanAttackSymm_def]
    simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_symPart_mulVec]
  rw [hquad]
  simp_rw [dotProduct_attackMatUni_mulVec]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_inl,
    dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, sq]
  ring

/-- Projection of `meanAttackSymm` onto any transverse orthonormal basis `V` of $\mathbf{1}^\perp$
equals $-I$. -/
theorem transverse_conj_meanAttackSymm_eq_neg_one {m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {V : Matrix (ι ⊕ Unit) m ℝ} (hV : IsTransverseBasis V) :
    Vᵀ * meanAttackSymm * V = -(1 : Matrix m m ℝ) := by
  set B : Matrix m m ℝ := Vᵀ * meanAttackSymm * V + 1
  have hB_symm : B.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, isSymm_meanAttackSymm.eq,
      ← Matrix.mul_assoc]
  have hB_zero : ∀ z : m → ℝ, z ⬝ᵥ (B *ᵥ z) = 0 := fun z ↦ by
    have hconj : z ⬝ᵥ ((Vᵀ * meanAttackSymm * V) *ᵥ z) =
        (V *ᵥ z) ⬝ᵥ (meanAttackSymm *ᵥ (V *ᵥ z)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [Matrix.add_mulVec, dotProduct_add, hconj,
      dotProduct_meanAttackSymm_mulVec_eq_neg_dotProduct (hV.sum_mulVec z),
      hV.dotProduct_mulVec z z, Matrix.one_mulVec, neg_add_cancel]
  have hB_eq : B = 0 := by
    ext i j
    have h1 := hB_zero (Pi.single i 1)
    have h2 := hB_zero (Pi.single j 1)
    have h12 := hB_zero (Pi.single i 1 + Pi.single j 1)
    have hsym : B j i = B i j := hB_symm.apply i j
    have hsingle : ∀ a b : m, Pi.single a (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single b 1) = B a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsingle, hsym] at h1 h2 h12
    simp only [Matrix.zero_apply]; linarith
  exact eq_neg_of_add_eq_zero_left hB_eq

/-- First-order right-derivative of `algConn` under a single-node unidirectional attack at node `i`
around a simple lowest transverse eigenvalue `lam0` of `padLaplacian L`. -/
theorem uni_node_slope_tendsto [Fintype ι] [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ)
    {u₀ : ι ⊕ Unit → ℝ} {lam0 Δ : ℝ} (hu₀_unit : u₀ ⬝ᵥ u₀ = 1)
    (hu₀_sum : ∑ k : ι ⊕ Unit, u₀ k = 0) (hu₀_val : u₀ ⬝ᵥ (padLaplacian L *ᵥ u₀) = lam0)
    (hu₀_orth : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      u₀ ⬝ᵥ (symPart (padLaplacian L) *ᵥ w) = 0)
    (hΔ : 0 < Δ)
    (hgap : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      (lam0 + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (padLaplacian L *ᵥ w))
    (i : ι) :
    Tendsto (fun c : ℝ ↦ (algConn (augUni L (singleAttackVec i c)) - lam0) / c)
      (𝓝[>] 0) (𝓝 (u₀ ⬝ᵥ (attackMatUni i *ᵥ u₀))) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl (Classical.arbitrary ι), Sum.inr (), Sum.inl_ne_inr⟩⟩
  simpa only [augUni_single] using
    tendsto_algConn_add_smul_sub_div_nhdsGT (padLaplacian L) (attackMatUni i)
      hu₀_unit hu₀_sum hu₀_val hu₀_orth hΔ hgap

/-- Exact algebraic mean-slope identity: for any unit zero-sum mode `u₀`, the average of the
single-node unidirectional slopes equals $-1 / N$. -/
theorem mean_slope_eq_neg_inv_card [Fintype ι] [DecidableEq ι] {u₀ : ι ⊕ Unit → ℝ}
    (hu₀_unit : u₀ ⬝ᵥ u₀ = 1) (hu₀_sum : ∑ k : ι ⊕ Unit, u₀ k = 0) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, u₀ ⬝ᵥ (attackMatUni i *ᵥ u₀) =
      -((Fintype.card ι : ℝ)⁻¹) := by
  have hsum : ∑ i : ι, u₀ ⬝ᵥ (attackMatUni i *ᵥ u₀) = u₀ ⬝ᵥ (meanAttackSymm *ᵥ u₀) := by
    rw [meanAttackSymm_def]
    simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_symPart_mulVec]
  rw [hsum, dotProduct_meanAttackSymm_mulVec_eq_neg_dotProduct hu₀_sum, hu₀_unit, mul_neg_one]

/-- General non-balanced mean-slope scaling theorem: around any simple lowest transverse eigenvalue
of `padLaplacian L`, the node-averaged right-derivative of `algConn` converges to $-1 / N$. -/
theorem mean_slope_tendsto_neg_inv_card [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L : Matrix ι ι ℝ) {u₀ : ι ⊕ Unit → ℝ} {lam0 Δ : ℝ} (hu₀_unit : u₀ ⬝ᵥ u₀ = 1)
    (hu₀_sum : ∑ k : ι ⊕ Unit, u₀ k = 0) (hu₀_val : u₀ ⬝ᵥ (padLaplacian L *ᵥ u₀) = lam0)
    (hu₀_orth : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      u₀ ⬝ᵥ (symPart (padLaplacian L) *ᵥ w) = 0)
    (hΔ : 0 < Δ)
    (hgap : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      (lam0 + Δ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (padLaplacian L *ᵥ w)) :
    Tendsto
      (fun c : ℝ ↦ (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (algConn (augUni L (singleAttackVec i c)) - lam0) / c)
      (𝓝[>] 0) (𝓝 (-((Fintype.card ι : ℝ)⁻¹))) := by
  have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    uni_node_slope_tendsto L hu₀_unit hu₀_sum hu₀_val hu₀_orth hΔ hgap i
  simpa only [mean_slope_eq_neg_inv_card hu₀_unit hu₀_sum] using
    hsum.const_mul (Fintype.card ι : ℝ)⁻¹

private lemma symPart_padLaplacian (L : Matrix ι ι ℝ) :
    symPart (padLaplacian L) = padLaplacian (symPart L) := by
  ext a b; cases a <;> cases b <;> simp [symPart_apply]

/-- Mean-slope scaling theorem for any weight-balanced Laplacian `L` with strictly positive
algebraic connectivity. -/
theorem mean_slope_of_isBalanced [Fintype ι] [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ}
    (hBal : IsBalanced L) (hpos : 0 < algConn L) :
    Tendsto
      (fun c : ℝ ↦ (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, algConn (augUni L (singleAttackVec i c)) / c)
      (𝓝[>] 0) (𝓝 (-((Fintype.card ι : ℝ)⁻¹))) := by
  obtain ⟨hZero, _⟩ := (isBalanced_def L).mp hBal
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_pos : 0 < N * (N + 1) := by positivity
  set s : ℝ := (Real.sqrt (N * (N + 1)))⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hnorm_pos)
  let u₀ : ι ⊕ Unit → ℝ := Sum.elim (fun _ ↦ s) (fun _ ↦ -(s * N))
  have hu₀_unit : u₀ ⬝ᵥ u₀ = 1 := by
    have hexp : u₀ ⬝ᵥ u₀ = s ^ 2 * (N * (N + 1)) := by
      simp only [u₀, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hexp, inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hu₀_sum : ∑ k : ι ⊕ Unit, u₀ k = 0 := by
    simp only [u₀, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hu₀_val : u₀ ⬝ᵥ (padLaplacian L *ᵥ u₀) = 0 := by
    rw [dotProduct_padLaplacian_mulVec]
    change (fun _ : ι ↦ s) ⬝ᵥ (L *ᵥ fun _ : ι ↦ s) = 0
    rw [hZero.mulVec_const s, dotProduct_zero]
  have hu₀_orth : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      u₀ ⬝ᵥ (symPart (padLaplacian L) *ᵥ w) = 0 := fun w _ _ ↦ by
    have hsym_u₀ : symPart (padLaplacian L) *ᵥ u₀ = 0 := by
      ext a; rw [symPart_padLaplacian]
      cases a with
      | inl i =>
        simpa [u₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congr_fun (hBal.symPart_mulVec_const s) i
      | inr u => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_symPart _).eq, hsym_u₀,
      zero_dotProduct]
  have hgap : ∀ w : ι ⊕ Unit → ℝ, ∑ k : ι ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      (0 + algConn L) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (padLaplacian L *ᵥ w) := fun w hw_sum hw_orth ↦ by
    have hsum1 : (∑ i : ι, w (Sum.inl i)) + w (Sum.inr ()) = 0 := by
      simpa [Fintype.sum_sum_type] using hw_sum
    have horth1 : s * ((∑ i : ι, w (Sum.inl i)) - N * w (Sum.inr ())) = 0 := by
      have h := hw_orth
      simp only [u₀, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at h
      linarith
    have horth2 : (∑ i : ι, w (Sum.inl i)) - N * w (Sum.inr ()) = 0 :=
      (mul_eq_zero.mp horth1).resolve_left hs_ne
    have hwinr : w (Sum.inr ()) = 0 :=
      (mul_eq_zero.mp (show (N + 1) * w (Sum.inr ()) = 0 by linarith)).resolve_left (by linarith)
    have hw_dot : w ⬝ᵥ w = (fun i ↦ w (Sum.inl i)) ⬝ᵥ (fun i ↦ w (Sum.inl i)) := by
      simp [dotProduct, Fintype.sum_sum_type, hwinr]
    rw [zero_add, hw_dot, dotProduct_padLaplacian_mulVec]
    exact algConn_mul_dotProduct_le L (by linarith)
  simpa only [sub_zero] using
    mean_slope_tendsto_neg_inv_card L hu₀_unit hu₀_sum hu₀_val hu₀_orth hpos hgap

end MeanSlope

section Erratum6Counterexamples

/-- On the 1-node network `L = 0`, $(\tilde{f} - f_{\mathrm{new}}) / c = 1 \neq -1 = -1/N$ for
every $c \neq 0$, and hence in both one-sided limits $c \to 0^+$ and $c \to 0^-$. -/
theorem erratum6_eq8_sign_counterexample :
    let L : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsZeroRowSum L ∧ algConn (padLaplacian L) = 0 ∧
      (∀ c : ℝ, c ≠ 0 →
        (algConn (padLaplacian L) - algConn (augUni L (singleAttackVec (0 : Fin 1) c))) / c = 1) ∧
      Tendsto
        (fun c : ℝ ↦
          (algConn (padLaplacian L) - algConn (augUni L (singleAttackVec (0 : Fin 1) c))) / c)
        (𝓝[>] 0) (𝓝 (1 : ℝ)) ∧
      Tendsto
        (fun c : ℝ ↦
          (algConn (padLaplacian L) - algConn (augUni L (singleAttackVec (0 : Fin 1) c))) / c)
        (𝓝[<] 0) (𝓝 (1 : ℝ)) ∧
      (1 : ℝ) ≠ -((Fintype.card (Fin 1) : ℝ)⁻¹) := by
  dsimp only
  set L : Matrix (Fin 1) (Fin 1) ℝ := 0
  have : Nontrivial (Fin 1 ⊕ Unit) := ⟨⟨Sum.inl 0, Sum.inr (), Sum.inl_ne_inr⟩⟩
  have hpad : algConn (padLaplacian L) = 0 := by
    obtain ⟨x, _, _, hxval⟩ := exists_unit_zeroSum_eq_algConn (padLaplacian L)
    rw [← hxval, dotProduct_padLaplacian_mulVec]; simp [L]
  have haug : ∀ c : ℝ, algConn (augUni L (singleAttackVec (0 : Fin 1) c)) = -c := fun c ↦ by
    obtain ⟨x, hx1, hx0, hxval⟩ :=
      exists_unit_zeroSum_eq_algConn (augUni L (singleAttackVec (0 : Fin 1) c))
    have hsum : x (Sum.inl 0) + x (Sum.inr ()) = 0 := by simpa [Fintype.sum_sum_type] using hx0
    have hdot : x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inr ()) * x (Sum.inr ()) = 1 := by
      simpa [dotProduct, Fintype.sum_sum_type] using hx1
    have hinr : x (Sum.inr ()) = -x (Sum.inl 0) := by linarith
    rw [hinr] at hdot
    have hsq : 2 * x (Sum.inl 0) ^ 2 = 1 := by
      linarith [show x (Sum.inl 0) ^ 2 = x (Sum.inl 0) * x (Sum.inl 0) by ring,
        show (-x (Sum.inl 0)) * (-x (Sum.inl 0)) = x (Sum.inl 0) ^ 2 by ring]
    rw [← hxval, augUni_single, Matrix.add_mulVec, dotProduct_add, dotProduct_padLaplacian_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_attackMatUni_mulVec]
    simp only [L, Matrix.zero_mulVec, dotProduct_zero, zero_add, hinr]
    have hquad : -(x (Sum.inl 0) ^ 2) + x (Sum.inl 0) * -x (Sum.inl 0) = -1 := by
      linarith [show x (Sum.inl 0) * -x (Sum.inl 0) = -(x (Sum.inl 0) ^ 2) by ring]
    rw [hquad]; ring
  have hquot : ∀ c : ℝ, c ≠ 0 →
      (algConn (padLaplacian L) - algConn (augUni L (singleAttackVec (0 : Fin 1) c))) / c = 1 :=
    fun c hc ↦ by rw [hpad, haug c, zero_sub, neg_neg, div_self hc]
  refine ⟨(isZeroRowSum_def L).mpr fun i ↦ by simp [L], hpad, hquot,
    tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, by norm_num⟩
  · filter_upwards [self_mem_nhdsWithin] with c hc using (hquot c (ne_of_gt hc)).symm
  · filter_upwards [self_mem_nhdsWithin] with c hc using (hquot c (ne_of_lt hc)).symm

/-- For $N = 2$, `y₀ = [1, 1, -2]ᵀ` lies in $\mathbf{1}^\perp \setminus \{0\}$, yet is neither a
$-1$-eigenvector of `meanAttackSymm` nor in the span of its $-1$-eigenvectors in
$\mathbf{1}^\perp$. -/
theorem erratum6_meanAttackSymm_not_eigenvector :
    let y₀ : Fin 2 ⊕ Unit → ℝ := Sum.elim ![1, 1] (fun _ ↦ (-2 : ℝ))
    (∑ k : Fin 2 ⊕ Unit, y₀ k = 0) ∧ y₀ ≠ 0 ∧ meanAttackSymm *ᵥ y₀ ≠ (-1 : ℝ) • y₀ ∧
      (∀ v : Fin 2 ⊕ Unit → ℝ,
        meanAttackSymm *ᵥ v = (-1 : ℝ) • v → ∑ k : Fin 2 ⊕ Unit, v k = 0 → y₀ ⬝ᵥ v = 0) := by
  dsimp only
  set y₀ : Fin 2 ⊕ Unit → ℝ := Sum.elim ![1, 1] (fun _ ↦ (-2 : ℝ))
  refine ⟨by simp [y₀, Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num,
    fun h0 ↦ by have := congr_fun h0 (Sum.inr ()); simp [y₀] at this,
    fun heq ↦ by
      have hinr := congr_fun heq (Sum.inr ())
      simp [y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] at hinr
      norm_num at hinr,
    fun v hv _ ↦ ?_⟩
  have h0 := congr_fun hv (Sum.inl 0)
  have h2 := congr_fun hv (Sum.inr ())
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] at h0 h2
  have hvinr : v (Sum.inr ()) = 0 := by linarith
  have hvinl : v (Sum.inl 0) + v (Sum.inl 1) = 0 := by linarith
  simp [y₀, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; linarith

end Erratum6Counterexamples

section Applications

/-- Local vector field of the Lorenz chaotic oscillator. -/
def lorenzVecField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 2 * x 2]

lemma lorenzVecField_def (x : Fin 3 → ℝ) :
    lorenzVecField x = ![10 * (x 1 - x 0), x 0 * (28 - x 2) - x 1, x 0 * x 1 - 2 * x 2] := by rfl

/-- Output coupling function of the coupled Lorenz oscillator network. -/
def lorenzCoupling (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, x 1, 0]

lemma lorenzCoupling_def (x : Fin 3 → ℝ) : lorenzCoupling x = ![0, x 1, 0] := by rfl

/-- Synchronization manifold invariance for any zero-row-sum Laplacian `L`. -/
theorem sync_manifold_invariance {ι : Type*} [Fintype ι] {d : ℕ} {L : Matrix ι ι ℝ}
    (hL : IsZeroRowSum L) (F H : (Fin d → ℝ) → (Fin d → ℝ)) (σ : ℝ)
    {s : ℝ → Fin d → ℝ} {t : ℝ} (hs : HasDerivAt s (F (s t)) t) :
    let x : ℝ → ι → Fin d → ℝ := fun τ _ ↦ s τ
    ∀ i : ι, HasDerivAt (fun τ ↦ x τ i) (F (x t i) - σ • ∑ j : ι, L i j • H (x t j)) t := by
  intro x i
  have hsum : ∑ j : ι, L i j • H (s t) = 0 := by
    rw [← Finset.sum_smul, (isZeroRowSum_def L).mp hL i, zero_smul]
  simpa only [x, hsum, smul_zero, sub_zero] using hs

private lemma nonempty_of_transverseBasis_sum {ι m : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] [Nonempty m] {V : Matrix (ι ⊕ Unit) m ℝ} (hV : IsTransverseBasis V) :
    Nonempty ι := by
  have h := ((isTransverseBasis_def V).mp hV).2.2
  simp [Fintype.card_sum] at h
  exact Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)

/-- Positive transverse reactivity lower bound $\frac{N+1}{N} c$ under bidirectional attacks. -/
theorem attack_transverse_reactivity_pos_bi {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {L : Matrix ι ι ℝ} {V : Matrix (ι ⊕ Unit) m ℝ}
    {c : ℝ} {b : ι → ℝ} (hL : IsZeroRowSum L) (hc : 0 < c) (hb : IsFeasibleAttack c b)
    (hV : IsTransverseBasis V) :
    ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) * c ≤
        (-transverseMatrix V (augBi L b)).reactivity ∧
      0 < (-transverseMatrix V (augBi L b)).reactivity := by
  have : Nonempty ι := nonempty_of_transverseBasis_sum hV
  rw [reactivity_neg_transverseMatrix_eq_neg_algConn (augBi L b) hV]
  have hle := prop2_bi_le_neg_ratio hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_pos : 0 < ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) * c := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Positive transverse reactivity lower bound $c / N$ under unidirectional attacks. -/
theorem attack_transverse_reactivity_pos_uni {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {L : Matrix ι ι ℝ} {V : Matrix (ι ⊕ Unit) m ℝ}
    {c : ℝ} {b : ι → ℝ} (hL : IsZeroRowSum L) (hc : 0 < c) (hb : IsFeasibleAttack c b)
    (hV : IsTransverseBasis V) :
    c / (Fintype.card ι : ℝ) ≤ (-transverseMatrix V (augUni L b)).reactivity ∧
      0 < (-transverseMatrix V (augUni L b)).reactivity := by
  have : Nonempty ι := nonempty_of_transverseBasis_sum hV
  rw [reactivity_neg_transverseMatrix_eq_neg_algConn (augUni L b) hV]
  have hle := prop4_uni_le_neg_div hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_pos : 0 < c / (Fintype.card ι : ℝ) := div_pos hc hN_pos
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic transverse instability for symmetric `L` under positive-budget bidirectional
attacks: spectral abscissa is at least $\frac{N + 1}{N} c > 0$ (not Hurwitz stable). -/
theorem attack_asymptotic_instability_bi_of_isSymm {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {L : Matrix ι ι ℝ} {V : Matrix (ι ⊕ Unit) m ℝ}
    {c : ℝ} {b : ι → ℝ} (hSymm : L.IsSymm) (hL : IsZeroRowSum L) (hc : 0 < c)
    (hb : IsFeasibleAttack c b) (hV : IsTransverseBasis V) :
    ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) * c ≤
        (-transverseMatrix V (augBi L b)).spectralAbscissa ∧
      0 < (-transverseMatrix V (augBi L b)).spectralAbscissa ∧
      ¬ (-transverseMatrix V (augBi L b)).IsHurwitzStable := by
  have htrans_symm : (-transverseMatrix V (augBi L b)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, transverseMatrix_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_augBi hSymm b).eq,
      Matrix.mul_assoc]
  rw [spectralAbscissa_eq_reactivity_of_isSymm htrans_symm]
  obtain ⟨hle, hpos⟩ := attack_transverse_reactivity_pos_bi hL hc hb hV
  refine ⟨hle, hpos, ?_⟩
  rw [isHurwitzStable_iff_spectralAbscissa_lt_zero',
    spectralAbscissa_eq_reactivity_of_isSymm htrans_symm]
  exact not_lt.mpr hpos.le

/-- Asymptotic transverse instability for symmetric `L` under positive-budget unidirectional
attacks: spectral abscissa is at least $c / N > 0$ (not Hurwitz stable). -/
theorem attack_asymptotic_instability_uni_of_isSymm {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {L : Matrix ι ι ℝ} {V : Matrix (ι ⊕ Unit) m ℝ}
    {c : ℝ} {b : ι → ℝ} (hSymm : L.IsSymm) (hL : IsZeroRowSum L) (hc : 0 < c)
    (hb : IsFeasibleAttack c b) (hV : IsTransverseBasis V) :
    c / (Fintype.card ι : ℝ) ≤ (-transverseMatrix V (augUni L b)).spectralAbscissa ∧
      0 < (-transverseMatrix V (augUni L b)).spectralAbscissa ∧
      ¬ (-transverseMatrix V (augUni L b)).IsHurwitzStable := by
  have : Nonempty ι := nonempty_of_transverseBasis_sum hV
  obtain ⟨_, hsum_b⟩ := (isFeasibleAttack_def c b).mp hb
  set A : Matrix ι ι ℝ := L + Matrix.diagonal b
  have hneg_aug : -augUni L b = Matrix.fromBlocks (-A) (Matrix.of fun i _ ↦ b i) 0 0 := by
    ext a d; cases a with
    | inl i => cases d with
      | inl j => simp [A, Matrix.diagonal_apply]; split_ifs <;> ring
      | inr u => simp
    | inr u => cases d <;> simp
  have hchar_blocks : (-augUni L b).charpoly = (-A).charpoly * Polynomial.X := by
    have hchar_zero : (0 : Matrix Unit Unit ℝ).charpoly = Polynomial.X := by
      rw [Matrix.charpoly, Matrix.det_unique]; simp [Matrix.charmatrix]
    rw [hneg_aug, Matrix.charpoly_fromBlocks_zero₂₁, hchar_zero]
  have hzero_neg : IsZeroRowSum (-augUni L b) :=
    (isZeroRowSum_def _).mpr fun a ↦ by
      simp [Finset.sum_neg_distrib, (isZeroRowSum_def _).mp (isZeroRowSum_augUni hL b) a]
  have hchar_trans :
      (-augUni L b).charpoly = Polynomial.X * (-transverseMatrix V (augUni L b)).charpoly := by
    have htrans_neg : transverseMatrix V (-augUni L b) = -transverseMatrix V (augUni L b) := by
      simp [transverseMatrix_def, Matrix.mul_neg, Matrix.neg_mul]
    simpa [htrans_neg] using remark_2_charpoly_eq_X_mul_transverse hzero_neg hV
  have hchar_eq : (-transverseMatrix V (augUni L b)).charpoly = (-A).charpoly :=
    mul_left_cancel₀ Polynomial.X_ne_zero (by rw [← hchar_trans, hchar_blocks, mul_comm])
  have habs_eq : (-transverseMatrix V (augUni L b)).spectralAbscissa = (-A).spectralAbscissa := by
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly,
      Matrix.spectralAbscissa_real_eq_sSup_charpoly, hchar_eq]
  have hnegA_symm : (-A).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.add_apply,
      Matrix.diagonal_apply, hSymm.apply j i]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hreac_le : c / (Fintype.card ι : ℝ) ≤ (-A).reactivity := by
    rw [reactivity_eq_maxEigenvalue_symPart (-A), div_le_iff₀ hN_pos]
    have hle := (isHermitian_symPart (-A)).dotProduct_le_maxEigenvalue_mul (fun _ : ι ↦ (1 : ℝ))
    rw [dotProduct_symPart_mulVec] at hle
    have hones : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) = (Fintype.card ι : ℝ) := by
      simp [dotProduct]
    have hquad : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ ((-A) *ᵥ fun _ : ι ↦ (1 : ℝ)) = c := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      simp [A, Matrix.add_mulVec, hL.mulVec_const 1, dotProduct, Matrix.mulVec_diagonal, hsum_b]
    rwa [hones, hquad] at hle
  have hle : c / (Fintype.card ι : ℝ) ≤ (-transverseMatrix V (augUni L b)).spectralAbscissa := by
    rwa [habs_eq, spectralAbscissa_eq_reactivity_of_isSymm hnegA_symm]
  have hpos : 0 < (-transverseMatrix V (augUni L b)).spectralAbscissa :=
    lt_of_lt_of_le (div_pos hc hN_pos) hle
  exact ⟨hle, hpos, by rw [isHurwitzStable_iff_spectralAbscissa_lt_zero']; exact not_lt.mpr hpos.le⟩

/-- Anti-phase phase-shift identity $+\pi$ for the swing-equation sinusoidal coupling kernel. -/
theorem swing_antiphase_coupling_add_pi (θ₁ θ₂ : ℝ) :
    Real.sin (θ₁ - θ₂ + Real.pi) = -Real.sin (θ₁ - θ₂) :=
  Real.sin_add_pi (θ₁ - θ₂)

/-- Anti-phase phase-shift identity $-\pi$ for the swing-equation sinusoidal coupling kernel. -/
theorem swing_antiphase_coupling_sub_pi (θ₁ θ₂ : ℝ) :
    Real.sin (θ₁ - θ₂ - Real.pi) = -Real.sin (θ₁ - θ₂) :=
  Real.sin_sub_pi (θ₁ - θ₂)

/-- Modal instability of the linearized swing equation: for `γ > 0` and `lam < 0`,
$r^2 + \gamma r + \lambda = 0$ admits a strictly positive real root. -/
theorem swing_modal_unstable_root {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam < 0) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 + γ * r + lam = 0 := by
  have hdisc_pos : 0 < γ ^ 2 - 4 * lam := by nlinarith
  have hsqrt_gt : γ < Real.sqrt (γ ^ 2 - 4 * lam) :=
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ < Real.sqrt (γ ^ 2 - 4 * lam) := Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith)
  refine ⟨(-γ + Real.sqrt (γ ^ 2 - 4 * lam)) / 2, by linarith, ?_⟩
  have hsq : Real.sqrt (γ ^ 2 - 4 * lam) ^ 2 = γ ^ 2 - 4 * lam := Real.sq_sqrt hdisc_pos.le
  nlinarith

/-- The Morbidi matrix function $F(L) = I - \exp(-3 L)$ used in shape-based formation control. -/
noncomputable def morbidiMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  1 - NormedSpace.exp ((-3 : ℝ) • L)

lemma morbidiMatrix_def {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) :
    morbidiMatrix L = 1 - NormedSpace.exp ((-3 : ℝ) • L) := by rfl

/-- The planar closed-loop formation control matrix $(-F(L)) \otimes I_2$. -/
noncomputable def formationControlMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℝ) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  (-morbidiMatrix L) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma formationControlMatrix_def {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ) :
    formationControlMatrix L = (-morbidiMatrix L) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

private lemma exp_mulVec_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} {v : κ → ℝ} {α : ℝ} (h : A *ᵥ v = α • v) :
    NormedSpace.exp A *ᵥ v = Real.exp α • v := by
  let T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let x : EuclideanSpace ℝ κ := WithLp.toLp 2 v
  have hTx : T x = α • x := by
    ext i
    simpa [T, x, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using congr_fun h i
  have hTpow : ∀ n : ℕ, (T ^ n) x = α ^ n • x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T ((T ^ n) x) = _
      rw [ih, map_smul, hTx, smul_smul, pow_succ]
  have hsum1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * α ^ n) • x) (NormedSpace.exp T x) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ κ) x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T)).congr_fun fun n ↦ by
        simp [hTpow n, smul_smul]
  have hsum2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * α ^ n) • x) (Real.exp α • x) := by
    have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * α ^ n) (Real.exp α) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) α
    exact hreal.smul_const x
  ext i
  have hi := congr_arg (fun y : EuclideanSpace ℝ κ ↦ y i) (hsum1.unique hsum2)
  simpa [T, x, ← Matrix.toEuclideanCLM_exp_rclike, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mulVec, dotProduct] using hi

/-- Real eigenvector mapping for `exp (-3 L)` and `morbidiMatrix L`. -/
theorem morbidiMatrix_mulVec_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : Matrix κ κ ℝ} {v : κ → ℝ} {μ : ℝ} (hv : L *ᵥ v = μ • v) :
    NormedSpace.exp ((-3 : ℝ) • L) *ᵥ v = Real.exp (-3 * μ) • v ∧
      morbidiMatrix L *ᵥ v = (1 - Real.exp (-3 * μ)) • v := by
  have hexp : NormedSpace.exp ((-3 : ℝ) • L) *ᵥ v = Real.exp (-3 * μ) • v :=
    exp_mulVec_of_eigenvector (by rw [Matrix.smul_mulVec, hv, smul_smul])
  exact ⟨hexp, by rw [morbidiMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, hexp, sub_smul,
    one_smul]⟩

/-- The Morbidi matrix preserves the zero-row-sum Laplacian property. -/
theorem morbidiMatrix_isZeroRowSum {κ : Type*} [Fintype κ] [DecidableEq κ] {L : Matrix κ κ ℝ}
    (hL : IsZeroRowSum L) : IsZeroRowSum (morbidiMatrix L) := by
  rw [isZeroRowSum_iff_mulVec_one] at hL ⊢
  simpa using (morbidiMatrix_mulVec_of_eigenvector (μ := 0) (by simpa using hL)).2

/-- Kronecker lifting of eigenvectors to `formationControlMatrix L`. -/
theorem formationControlMatrix_mulVec_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : Matrix κ κ ℝ} {v : κ → ℝ} {μ : ℝ} (hv : L *ᵥ v = μ • v) (w : Fin 2 → ℝ) :
    formationControlMatrix L *ᵥ (fun p : κ × Fin 2 ↦ v p.1 * w p.2) =
      (Real.exp (-3 * μ) - 1) • (fun p : κ × Fin 2 ↦ v p.1 * w p.2) := by
  have hm := (morbidiMatrix_mulVec_of_eigenvector hv).2
  ext ⟨i, j⟩
  simp only [formationControlMatrix_def, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    Matrix.neg_apply, Matrix.one_apply, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
  have hinner : ∀ k : κ,
      ∑ l : Fin 2, (-morbidiMatrix L i k) * (if j = l then (1 : ℝ) else 0) * (v k * w l) =
        -(morbidiMatrix L i k * v k) * w j := fun k ↦ by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [hinner, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [show ∑ k : κ, morbidiMatrix L i k * v k = (1 - Real.exp (-3 * μ)) * v i from congr_fun hm i]
  ring

/-- For a symmetric zero-row-sum Laplacian `L`, any positive-budget feasible bidirectional attack
produces a strictly positive eigenvalue of `formationControlMatrix (augBi L b)`. -/
theorem formationControl_attack_instability {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ} (hSymm : L.IsSymm) (hL : IsZeroRowSum L)
    (hc : 0 < c) (hb : IsFeasibleAttack c b) :
    0 < (formationControlMatrix (augBi L b)).spectralAbscissa := by
  have hbi_symm : (augBi L b).IsSymm := isSymm_augBi hSymm b
  have hneg_symm : (-augBi L b).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, hbi_symm.eq]
  have hfc_symm : (formationControlMatrix (augBi L b)).IsSymm := by
    have hexp_symm : (NormedSpace.exp ((-3 : ℝ) • augBi L b)).IsSymm :=
      Matrix.IsSymm.exp (by rw [Matrix.IsSymm, Matrix.transpose_smul, hbi_symm.eq])
    have hm_symm : (-morbidiMatrix (augBi L b)).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, morbidiMatrix_def, Matrix.sub_apply,
        Matrix.one_apply, eq_comm, hexp_symm.apply j i]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.transpose_apply, formationControlMatrix_def, Matrix.kronecker_apply,
      Matrix.one_apply, hm_symm.apply k i, eq_comm]
  obtain ⟨v, hv1, hveig, _⟩ := exists_eigenvector_symPart_eq_reactivity (-augBi L b)
  rw [symPart_eq_self_of_isSymm hneg_symm] at hveig
  set r : ℝ := (-augBi L b).reactivity
  have hveig_bi : augBi L b *ᵥ v = (-r) • v := by
    simpa [Matrix.neg_mulVec, neg_smul] using congr_arg Neg.neg hveig
  have hr_pos : 0 < r := by
    have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : 0 < intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec := by
      rw [dotProduct_intruderTestVec]; positivity
    have hle := (isHermitian_symPart (-augBi L b)).dotProduct_le_maxEigenvalue_mul
      (intruderTestVec (ι := ι))
    rw [dotProduct_symPart_mulVec, ← reactivity_eq_maxEigenvalue_symPart] at hle
    have hquad : intruderTestVec ⬝ᵥ ((-augBi L b) *ᵥ intruderTestVec) =
        ((Fintype.card ι : ℝ) + 1) ^ 2 * c := by
      rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_augBi_mulVec_sq]
      simp only [intruderTestVec_inl, intruderTestVec_inr, hL.mulVec_const (-1), dotProduct_zero,
        zero_add, ← Finset.sum_mul, ((isFeasibleAttack_def c b).mp hb).2]
      ring
    have hpos_num : 0 < ((Fintype.card ι : ℝ) + 1) ^ 2 * c := by positivity
    nlinarith [hle, hquad]
  set lam : ℝ := Real.exp (-3 * (-r)) - 1
  have hlam_pos : 0 < lam := by
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < -3 * (-r) by linarith)]
  let u : (ι ⊕ Unit) × Fin 2 → ℝ := fun p ↦ v p.1 * (![(1 : ℝ), 0] p.2)
  have hu_eig : formationControlMatrix (augBi L b) *ᵥ u = lam • u :=
    formationControlMatrix_mulVec_of_eigenvector hveig_bi ![(1 : ℝ), 0]
  have hu_dot : u ⬝ᵥ u = 1 := by
    simpa [u, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using hv1
  have hle :=
    (isHermitian_symPart (formationControlMatrix (augBi L b))).dotProduct_le_maxEigenvalue_mul u
  rw [dotProduct_symPart_mulVec, hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, mul_one,
    ← reactivity_eq_maxEigenvalue_symPart, ← spectralAbscissa_eq_reactivity_of_isSymm hfc_symm]
    at hle
  exact lt_of_lt_of_le hlam_pos hle

/-- Equidistant target robot positions around the unit circle for the 5-robot formation example. -/
noncomputable def circularTarget (k : Fin 5) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * (k : ℝ) / 5), Real.cos (2 * Real.pi * (k : ℝ) / 5)]

lemma circularTarget_def (k : Fin 5) :
    circularTarget k =
      ![Real.sin (2 * Real.pi * (k : ℝ) / 5), Real.cos (2 * Real.pi * (k : ℝ) / 5)] := by rfl

/-- Every circular formation target lies on the unit circle. -/
theorem circularTarget_dotProduct (k : Fin 5) :
    circularTarget k ⬝ᵥ circularTarget k = 1 := by
  simp only [circularTarget_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
  exact Real.sin_sq_add_cos_sq _

end Applications

section NonVacuityWitnesses

/-- Joint non-vacuity witness on a genuine non-symmetric, weight-balanced, strongly connected
directed 3-cycle realizing `mean_slope_of_isBalanced`. -/
theorem directedCycle3_balanced_nonvacuity :
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.directedCycle3.outLaplacian
    IsZeroRowSum L ∧ IsBalanced L ∧ ¬ L.IsSymm ∧ algConn L = 3 / 2 ∧
      Tendsto
        (fun c : ℝ ↦ (Fintype.card (Fin 3) : ℝ)⁻¹ *
          ∑ i : Fin 3, algConn (augUni L (singleAttackVec i c)) / c)
        (𝓝[>] 0) (𝓝 (-(3 : ℝ)⁻¹)) := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.directedCycle3.outLaplacian
  have hbal : IsBalanced L :=
    (isBalanced_outLaplacian_iff Matrix.directedCycle3).mpr Matrix.directedCycle3_properties.2.1
  have halg : algConn L = 3 / 2 := by
    obtain ⟨x, hx1, hx0, hxval⟩ := exists_unit_zeroSum_eq_algConn L
    rw [← hxval]
    have hsum : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hx0
    have hdot : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hx1
    have hquad : x ⬝ᵥ (L *ᵥ x) =
        x 0 * (x 0 - x 1) + x 1 * (x 1 - x 2) + x 2 * (x 2 - x 0) := by
      simp [L, dotProduct, Fin.sum_univ_three, Matrix.outLaplacian_mulVec_apply,
        Matrix.directedCycle3_apply]
    nlinarith
  exact ⟨isZeroRowSum_outLaplacian _, hbal,
    by rw [Matrix.isSymm_outLaplacian_iff]; exact Matrix.directedCycle3_properties.2.2.2.1,
    halg, by simpa using mean_slope_of_isBalanced hbal (by linarith)⟩

/-- Joint non-vacuity witness on the symmetric complete graph $K_3$ realizing symmetric asymptotic
and formation-control instability under a positive-budget attack. -/
theorem undirectedCycle3_symm_nonvacuity :
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.undirectedCycle3.outLaplacian
    L.IsSymm ∧ IsZeroRowSum L ∧ IsBalanced L ∧ algConn L = 3 ∧
      0 < (formationControlMatrix (augBi L (singleAttackVec (0 : Fin 3) 1))).spectralAbscissa := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.undirectedCycle3.outLaplacian
  have hsym : L.IsSymm :=
    (Matrix.isSymm_outLaplacian_iff Matrix.undirectedCycle3).mpr
      Matrix.undirectedCycle3_properties.2.1
  have hzero : IsZeroRowSum L := isZeroRowSum_outLaplacian Matrix.undirectedCycle3
  have halg : algConn L = 3 := by
    obtain ⟨x, hx1, hx0, hxval⟩ := exists_unit_zeroSum_eq_algConn L
    rw [← hxval]
    have hsum : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three] using hx0
    have hdot : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hx1
    have hquad : x ⬝ᵥ (L *ᵥ x) =
        x 0 * ((x 0 - x 1) + (x 0 - x 2)) + x 1 * ((x 1 - x 0) + (x 1 - x 2)) +
          x 2 * ((x 2 - x 0) + (x 2 - x 1)) := by
      simp [L, dotProduct, Fin.sum_univ_three, Matrix.outLaplacian_mulVec_apply,
        Matrix.undirectedCycle3_apply]
    nlinarith
  exact ⟨hsym, hzero, isBalanced_of_isSymm hsym hzero, halg,
    formationControl_attack_instability hsym hzero (by norm_num : (0 : ℝ) < 1)
      (isFeasibleAttack_singleAttackVec (0 : Fin 3) (by norm_num : (0 : ℝ) ≤ 1))⟩

/-- Joint non-vacuity witness for the general non-balanced mean-slope theorem on the strongly
connected unbalanced 2-node directed graph with arc weights $11$ and $2$. -/
theorem nonBalancedDigraph_meanSlope_nonvacuity :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 11], ![2, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := A.outLaplacian
    IsZeroRowSum L ∧ ¬ IsBalanced L ∧ algConn L = 13 ∧
      Tendsto
        (fun c : ℝ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ *
          ∑ i : Fin 2, (algConn (augUni L (singleAttackVec i c)) - (-2⁻¹ : ℝ)) / c)
        (𝓝[>] 0) (𝓝 (-(2 : ℝ)⁻¹)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 11], ![2, 0]]
  set L : Matrix (Fin 2) (Fin 2) ℝ := A.outLaplacian
  have hL_eq : L = ![![11, -11], ![-2, 2]] := by
    ext i j
    rw [show L i j = A.outLaplacian i j from rfl, Matrix.outLaplacian_apply, Matrix.outWeight_def]
    fin_cases i <;> fin_cases j <;> simp [A, Fin.sum_univ_two]
  have halg : algConn L = 13 := by
    obtain ⟨x, hx1, hx0, hxval⟩ := exists_unit_zeroSum_eq_algConn L
    rw [← hxval]
    have hsum : x 1 = -x 0 := by linarith [show x 0 + x 1 = 0 by simpa [Fin.sum_univ_two] using hx0]
    have hdot : x 0 * x 0 + x 1 * x 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hx1
    have hquad : x ⬝ᵥ (L *ᵥ x) = 11 * x 0 * (x 0 - x 1) + 2 * x 1 * (x 1 - x 0) := by
      simp [hL_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad, hsum] at *; nlinarith
  set s : ℝ := (Real.sqrt 14)⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs2 : s ^ 2 = (14 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  let u₀ : Fin 2 ⊕ Unit → ℝ := Sum.elim ![-s, -(2 * s)] (fun _ ↦ 3 * s)
  have hu₀_unit : u₀ ⬝ᵥ u₀ = 1 := by
    rw [show u₀ ⬝ᵥ u₀ = s ^ 2 * 14 by
      simp [u₀, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring, hs2]; norm_num
  have hu₀_sum : ∑ k : Fin 2 ⊕ Unit, u₀ k = 0 := by
    simp [u₀, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  have hu₀_val : u₀ ⬝ᵥ (padLaplacian L *ᵥ u₀) = -2⁻¹ := by
    rw [dotProduct_padLaplacian_mulVec,
      show (fun i : Fin 2 ↦ u₀ (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i : Fin 2 ↦ u₀ (Sum.inl i)) =
        s ^ 2 * (-7) by simp [u₀, hL_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring, hs2]
    norm_num
  have hw_param : ∀ w : Fin 2 ⊕ Unit → ℝ, ∑ k : Fin 2 ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      w (Sum.inl 0) = -5 * w (Sum.inr ()) ∧ w (Sum.inl 1) = 4 * w (Sum.inr ()) := fun w hws hwo ↦ by
    have h1 : w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inr ()) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using hws
    have h2 : s * (-w (Sum.inl 0) - 2 * w (Sum.inl 1) + 3 * w (Sum.inr ())) = 0 := by
      have h := hwo; simp [u₀, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] at h; linarith
    have h3 : -w (Sum.inl 0) - 2 * w (Sum.inl 1) + 3 * w (Sum.inr ()) = 0 :=
      (mul_eq_zero.mp h2).resolve_left hs_ne
    exact ⟨by linarith, by linarith⟩
  have hu₀_orth : ∀ w : Fin 2 ⊕ Unit → ℝ, ∑ k : Fin 2 ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      u₀ ⬝ᵥ (symPart (padLaplacian L) *ᵥ w) = 0 := fun w hws hwo ↦ by
    obtain ⟨hw0, hw1⟩ := hw_param w hws hwo
    have hbilin : ∀ a b : Fin 2 ⊕ Unit → ℝ,
        a ⬝ᵥ (padLaplacian L *ᵥ b) =
          (fun i ↦ a (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ b (Sum.inl i)) := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    have hT : u₀ ⬝ᵥ ((padLaplacian L)ᵀ *ᵥ w) = w ⬝ᵥ (padLaplacian L *ᵥ u₀) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [symPart_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, hT,
      hbilin u₀ w, hbilin w u₀]
    simp [u₀, hL_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hw0, hw1]
    ring
  have hgap : ∀ w : Fin 2 ⊕ Unit → ℝ, ∑ k : Fin 2 ⊕ Unit, w k = 0 → u₀ ⬝ᵥ w = 0 →
      (-2⁻¹ + 14) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (padLaplacian L *ᵥ w) := fun w hws hwo ↦ by
    obtain ⟨hw0, hw1⟩ := hw_param w hws hwo
    rw [dotProduct_padLaplacian_mulVec,
      show w ⬝ᵥ w = 42 * w (Sum.inr ()) ^ 2 by
        simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hw0, hw1]; ring,
      show (fun i : Fin 2 ↦ w (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i : Fin 2 ↦ w (Sum.inl i)) =
        567 * w (Sum.inr ()) ^ 2 by
        simp [hL_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hw0, hw1]; ring]
    linarith
  have htend := mean_slope_tendsto_neg_inv_card L hu₀_unit hu₀_sum hu₀_val hu₀_orth
    (by norm_num : (0 : ℝ) < 14) hgap
  exact ⟨isZeroRowSum_outLaplacian A, fun hbal ↦ by
    have hcol := ((isBalanced_def L).mp hbal).2 0
    simp [hL_eq, Fin.sum_univ_two] at hcol; norm_num at hcol,
    halg, by simpa only [Fintype.card_fin, Nat.cast_ofNat] using htend⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_08552
