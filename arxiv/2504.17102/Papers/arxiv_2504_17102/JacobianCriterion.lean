module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2504_17102.Defs

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2504_17102.AdmissibleCurves

/-!
# Smooth Jacobian Contraction Criterion (`arXiv:2504.17102`)

Formalizes the Jacobian matrix $\frac{\partial f}{\partial x}(x)$, the scaled Jacobian
$F(x) = \Theta(f(x))\frac{\partial f}{\partial x}(x)\Theta(x)^{-1}$, the smooth matrix-inequality
contraction criterion on open connected forward-invariant sets, and a smooth counterexample on a
disconnected open bounded forward-invariant set from Haoyu Li, Xiangru Zhong, Bin Hu, and Huan
Zhang, *Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical
Systems* (`arXiv:2504.17102v1`, `sections/notations.tex`).

## Main declarations

- **Jacobian and scaled Jacobian matrices**: `Papers.arxiv_2504_17102.jacobianMatrix`,
  `Papers.arxiv_2504_17102.jacobianMatrix_def`, `Papers.arxiv_2504_17102.jacobianMatrix_apply`,
  `Papers.arxiv_2504_17102.mulVec_jacobianMatrix`, `Papers.arxiv_2504_17102.scaledJacobian`,
  `Papers.arxiv_2504_17102.scaledJacobian_def`, `Papers.arxiv_2504_17102.scaledJacobian_apply`,
  `Papers.arxiv_2504_17102.isUnit_of_pos_of_posSemidef_transpose_mul_self_sub`,
  `Papers.arxiv_2504_17102.scaledJacobian_mulVec_mulVec`.
- **Smooth Jacobian contraction criterion**:
  `Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality`.
- **Disconnected-domain counterexample**:
  `Papers.arxiv_2504_17102.exists_disconnected_counterexample_jacobianMatrixInequality`.

## Source correspondence

In `sections/notations.tex` (`arXiv:2504.17102v1`, lines 23–33):
- Section 2, Theorem 1 (lines 25–31, summarizing Tran, Rüffer, and Kellett 2018):
  `Papers.arxiv_2504_17102.jacobianMatrix`, `Papers.arxiv_2504_17102.scaledJacobian`,
  `Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality`,
  `Papers.arxiv_2504_17102.exists_disconnected_counterexample_jacobianMatrixInequality`.

## Formalization notes

In summarizing Tran, Rüffer, and Kellett (2018), Theorem 1 (`sections/notations.tex`, lines 25–31
of `arXiv:2504.17102v1`) omits the openness and connectedness hypotheses on the forward-invariant
set $\mathcal{X}$ that are explicitly stated in Theorem 2 (`sections/main_theory.tex`, line 5).
Without connectedness, a smooth system with distinct fixed points on disconnected components of an
open bounded forward-invariant set $\mathcal{X}$ satisfies all matrix inequalities of Theorem 1
while failing contraction in every metric on $\mathcal{X}$, as witnessed by
`Papers.arxiv_2504_17102.exists_disconnected_counterexample_jacobianMatrixInequality`. Restoring
`IsOpen 𝒳` and `IsPreconnected 𝒳` yields
`Papers.arxiv_2504_17102.isContractingOn_of_jacobianMatrixInequality` (with no continuity or
measurability assumption needed on $\Theta$).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2504_17102

/-! ### Jacobian matrix and scaled Jacobian -/

section Jacobian

/-- Jacobian matrix `(∂f/∂x)(x)` of `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at
`x`, whose `(i, j)` entry is the `i`-th coordinate of `fderiv ℝ f x (EuclideanSpace.single j 1)`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional characterization of `Dynamics.jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x =
      Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Entrywise evaluation of `Dynamics.jacobianMatrix`. -/
@[simp, grind =]
lemma jacobianMatrix_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix f x i j = (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Multiplying `Dynamics.jacobianMatrix f x` by `v.ofLp` computes the coordinate representation of
`fderiv ℝ f x v`. -/
theorem mulVec_jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x *ᵥ v.ofLp = (fderiv ℝ f x v).ofLp := by
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Scaled Jacobian matrix `F(x) = Θ(f(x)) (∂f/∂x)(x) (Θ(x))⁻¹` associated with a matrix field
`Θ` and map `f` at `x`. -/
noncomputable def scaledJacobian {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Θ (f x) * jacobianMatrix f x * (Θ x)⁻¹

/-- Definitional characterization of `Dynamics.scaledJacobian`. -/
theorem scaledJacobian_def {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledJacobian Θ f x = Θ (f x) * jacobianMatrix f x * (Θ x)⁻¹ := rfl

/-- Entrywise evaluation of `Dynamics.scaledJacobian`. -/
@[simp, grind =]
lemma scaledJacobian_apply {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    scaledJacobian Θ f x i j = (Θ (f x) * jacobianMatrix f x * (Θ x)⁻¹) i j := rfl

/-- Any square real matrix `A` satisfying a positive uniform Loewner lower bound `η I ⪯ Aᵀ A`
(`0 < η`) is invertible (`IsUnit A`). -/
theorem isUnit_of_pos_of_posSemidef_transpose_mul_self_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    (hA : (Aᵀ * A - η • 1).PosSemidef) :
    IsUnit A := by
  have hpd : (Aᵀ * A).PosDef := posDef_of_pos_of_posSemidef_sub hη hA
  have hdet : (Aᵀ * A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdet).1)

/-- Under a positive lower Loewner bound `η I ⪯ Θ(x)ᵀ Θ(x)` (`0 < η`), `scaledJacobian Θ f x`
intertwines `Θ x *ᵥ v.ofLp` with `Θ (f x) *ᵥ (fderiv ℝ f x v).ofLp`. -/
theorem scaledJacobian_mulVec_mulVec {n : ℕ}
    {Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 < η)
    (hlb : ((Θ x)ᵀ * Θ x - η • 1).PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    scaledJacobian Θ f x *ᵥ (Θ x *ᵥ v.ofLp) = Θ (f x) *ᵥ (fderiv ℝ f x v).ofLp := by
  have hdet : IsUnit (Θ x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_of_pos_of_posSemidef_transpose_mul_self_sub hη hlb)
  rw [scaledJacobian_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    mul_one, ← Matrix.mulVec_mulVec, mulVec_jacobianMatrix]

end Jacobian

/-! ### Smooth Jacobian contraction criterion -/

section SmoothContraction

private def isPiecewiseC1On {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) 𝒳 ∧
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
      t 0 = a ∧ t (Fin.last N) = b ∧ (∀ i : Fin N, t i.castSucc < t i.succ) ∧
      ∀ i : Fin N, ContDiffOn ℝ 1 γ (Set.Icc (t i.castSucc) (t i.succ))

private lemma piece_subset_Icc {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : ∀ i : Fin N, t i.castSucc < t i.succ) (i : Fin N) :
    Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc (t 0) (t (Fin.last N)) := by
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr ht
  exact Set.Icc_subset_Icc (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.le_last _))

private lemma isPiecewiseC1On_of_admissible {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : IsAdmissibleCurveOn 𝒳 a b γ) :
    isPiecewiseC1On 𝒳 a b γ := by
  rw [isAdmissibleCurveOn_iff] at h
  rcases h with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  exact ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, fun i ↦ (hpiece i).1⟩

private lemma isPiecewiseC1On_congr {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : isPiecewiseC1On 𝒳 a b γ₁) (heq : Set.EqOn γ₁ γ₂ (Set.Icc a b)) :
    isPiecewiseC1On 𝒳 a b γ₂ := by
  rcases h with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  refine ⟨ha, hab, hcont.congr heq.symm, heq.mapsTo_iff.mp hmaps, N, t, ht0, htN, ht, fun i ↦ ?_⟩
  have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
    rw [← ht0, ← htN]
    exact piece_subset_Icc ht i
  exact (hpiece i).congr fun s hs ↦ (heq (hsub hs)).symm

private lemma isPiecewiseC1On_reverse {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h : isPiecewiseC1On 𝒳 a b γ) :
    isPiecewiseC1On 𝒳 a b (reverseCurve a b γ) := by
  rcases h with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  let φ : ℝ → ℝ := fun s ↦ a + b - s
  have hφ_maps : Set.MapsTo φ (Set.Icc a b) (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hφ_diff : ContDiff ℝ 1 φ := contDiff_const.sub contDiff_id
  let t' : Fin (N + 1) → ℝ := fun k ↦ a + b - t k.rev
  refine ⟨ha, hab, hcont.comp hφ_diff.continuous.continuousOn hφ_maps, hmaps.comp hφ_maps,
    N, t', by simp [t', htN], by simp [t', ht0], ?_, ?_⟩
  · intro i
    dsimp [t']
    rw [Fin.rev_castSucc, Fin.rev_succ]
    linarith [ht i.rev]
  · intro i
    have hmaps_i : Set.MapsTo φ (Set.Icc (t' i.castSucc) (t' i.succ))
        (Set.Icc (t i.rev.castSucc) (t i.rev.succ)) := by
      intro s hs
      dsimp [t', φ] at hs ⊢
      rw [Fin.rev_castSucc, Fin.rev_succ] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ((hpiece i.rev).comp hφ_diff.contDiffOn hmaps_i).congr fun s _ ↦
      (reverseCurve_apply a b γ s).symm

private lemma isPiecewiseC1On_shift {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : isPiecewiseC1On 𝒳 a b γ) (hc : 0 ≤ a - c) :
    isPiecewiseC1On 𝒳 (a - c) (b - c) (shiftCurve c γ) := by
  rcases h with ⟨_, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  let φ : ℝ → ℝ := fun s ↦ s + c
  have hφ_maps : Set.MapsTo φ (Set.Icc (a - c) (b - c)) (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφ_diff : ContDiff ℝ 1 φ := contDiff_id.add contDiff_const
  let t' : Fin (N + 1) → ℝ := fun k ↦ t k - c
  refine ⟨hc, sub_le_sub_right hab c, hcont.comp hφ_diff.continuous.continuousOn hφ_maps,
    hmaps.comp hφ_maps, N, t', by simp [t', ht0], by simp [t', htN],
    fun i ↦ sub_lt_sub_right (ht i) c, fun i ↦ ?_⟩
  have hmaps_i : Set.MapsTo φ (Set.Icc (t' i.castSucc) (t' i.succ))
      (Set.Icc (t i.castSucc) (t i.succ)) := fun s hs ↦
    ⟨by dsimp [t', φ] at hs ⊢; linarith [hs.1],
     by dsimp [t', φ] at hs ⊢; linarith [hs.2]⟩
  exact ((hpiece i).comp hφ_diff.contDiffOn hmaps_i).congr fun s _ ↦
    (shiftCurve_apply c γ s).symm

private lemma concatCurve_eq_right_of_join {n : ℕ} {b t : ℝ}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hjoin : γ₁ b = γ₂ b) (ht : b ≤ t) :
    concatCurve b γ₁ γ₂ t = γ₂ t := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [concatCurve_of_le γ₁ γ₂ le_rfl, hjoin]
  · exact concatCurve_of_lt γ₁ γ₂ hlt

private lemma isPiecewiseC1On_concat {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a b c : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h₁ : isPiecewiseC1On 𝒳 a b γ₁) (h₂ : isPiecewiseC1On 𝒳 b c γ₂)
    (hjoin : γ₁ b = γ₂ b) :
    isPiecewiseC1On 𝒳 a c (concatCurve b γ₁ γ₂) := by
  rcases h₁ with ⟨ha, hab, hcont₁, hmaps₁, N₁, t₁, ht₁0, ht₁N, ht₁, hpiece₁⟩
  rcases h₂ with ⟨_, hbc, hcont₂, hmaps₂, N₂, t₂, ht₂0, ht₂N, ht₂, hpiece₂⟩
  by_cases hN₁ : N₁ = 0
  · subst hN₁
    have hab_eq : a = b := by rw [← ht₁0, ← ht₁N]; rfl
    subst hab_eq
    exact isPiecewiseC1On_congr ⟨ha, hbc, hcont₂, hmaps₂, N₂, t₂, ht₂0, ht₂N, ht₂, hpiece₂⟩
      fun s hs ↦ (concatCurve_eq_right_of_join hjoin hs.1).symm
  by_cases hN₂ : N₂ = 0
  · subst hN₂
    have hbc_eq : b = c := by rw [← ht₂0, ← ht₂N]; rfl
    subst hbc_eq
    exact isPiecewiseC1On_congr ⟨ha, hab, hcont₁, hmaps₁, N₁, t₁, ht₁0, ht₁N, ht₁, hpiece₁⟩
      fun s hs ↦ (concatCurve_of_le γ₁ γ₂ hs.2).symm
  have hN₂pos : 0 < N₂ := Nat.pos_of_ne_zero hN₂
  have hac : a ≤ c := hab.trans hbc
  have hcont_left : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc a b) :=
    hcont₁.congr fun s hs ↦ concatCurve_of_le γ₁ γ₂ hs.2
  have hcont_right : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc b c) :=
    hcont₂.congr fun s hs ↦ concatCurve_eq_right_of_join hjoin hs.1
  have hcont : ContinuousOn (concatCurve b γ₁ γ₂) (Set.Icc a c) := by
    rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have hmaps : Set.MapsTo (concatCurve b γ₁ γ₂) (Set.Icc a c) 𝒳 := fun s hs ↦ by
    by_cases hsb : s ≤ b
    · rw [concatCurve_of_le γ₁ γ₂ hsb]; exact hmaps₁ ⟨hs.1, hsb⟩
    · have hbs : b < s := lt_of_not_ge hsb
      rw [concatCurve_of_lt γ₁ γ₂ hbs]; exact hmaps₂ ⟨hbs.le, hs.2⟩
  let t : Fin (N₁ + N₂ + 1) → ℝ := fun k ↦
    if hk : k.val ≤ N₁ then t₁ ⟨k.val, Nat.lt_succ_of_le hk⟩
    else t₂ ⟨k.val - N₁, by omega⟩
  have ht0 : t 0 = a := by simp [t, ht₁0]
  have htN : t (Fin.last (N₁ + N₂)) = c := by
    have hnot : ¬ (N₁ + N₂ ≤ N₁) := by omega
    simp [t, Fin.last, hnot, ← ht₂N]
  have ht_strict : ∀ i : Fin (N₁ + N₂), t i.castSucc < t i.succ := fun i ↦ by
    by_cases hi : i.val < N₁
    · have h1 : i.castSucc.val ≤ N₁ := by simp [hi.le]
      have h2 : i.succ.val ≤ N₁ := by simp [hi]
      simp only [t, dite_eq_left h1, dite_eq_left h2]
      exact ht₁ ⟨i.val, hi⟩
    · have hi' : N₁ ≤ i.val := Nat.le_of_not_lt hi
      have h2 : ¬ (i.succ.val ≤ N₁) := by simp; omega
      by_cases heq : i.val = N₁
      · have h1 : i.castSucc.val ≤ N₁ := by simp [heq]
        simp only [t, dite_eq_left h1, dite_eq_right h2, Fin.val_castSucc, heq, Fin.val_succ,
          Nat.add_sub_cancel_left]
        have hlast : (⟨N₁, Nat.lt_succ_of_le le_rfl⟩ : Fin (N₁ + 1)) = Fin.last N₁ := rfl
        rw [hlast, ht₁N, ← ht₂0]
        exact ht₂ ⟨0, hN₂pos⟩
      · have h1 : ¬ (i.castSucc.val ≤ N₁) := by simp; omega
        simp only [t, dite_eq_right h1, dite_eq_right h2, Fin.val_castSucc, Fin.val_succ]
        have hsub : i.val + 1 - N₁ = (i.val - N₁) + 1 := by omega
        simp only [hsub]
        exact ht₂ ⟨i.val - N₁, by omega⟩
  refine ⟨ha, hac, hcont, hmaps, N₁ + N₂, t, ht0, htN, ht_strict, fun i ↦ ?_⟩
  by_cases hi : i.val < N₁
  · have h1 : i.castSucc.val ≤ N₁ := by simp [hi.le]
    have h2 : i.succ.val ≤ N₁ := by simp [hi]
    let i₁ : Fin N₁ := ⟨i.val, hi⟩
    have hsub : Set.Icc (t i.castSucc) (t i.succ) = Set.Icc (t₁ i₁.castSucc) (t₁ i₁.succ) := by
      simp [t, dite_eq_left h1, dite_eq_left h2, i₁]
    have hmono₁ : StrictMono t₁ := Fin.strictMono_iff_lt_succ.mpr ht₁
    have hle_b : t₁ i₁.succ ≤ b := ht₁N ▸ hmono₁.monotone (Fin.le_last _)
    rw [hsub]
    exact (hpiece₁ i₁).congr fun s hs ↦ concatCurve_of_le γ₁ γ₂ (hs.2.trans hle_b)
  · have hi' : N₁ ≤ i.val := Nat.le_of_not_lt hi
    let j : Fin N₂ := ⟨i.val - N₁, by omega⟩
    have h2 : ¬ (i.succ.val ≤ N₁) := by simp; omega
    have hleft_eq : t i.castSucc = t₂ j.castSucc := by
      by_cases heq : i.val = N₁
      · have h1 : i.castSucc.val ≤ N₁ := by simp [heq]
        simp only [t, dite_eq_left h1, Fin.val_castSucc, heq, j, Nat.sub_self]
        have hlast : (⟨N₁, Nat.lt_succ_of_le le_rfl⟩ : Fin (N₁ + 1)) = Fin.last N₁ := rfl
        rw [hlast, ht₁N, ← ht₂0]; rfl
      · have h1 : ¬ (i.castSucc.val ≤ N₁) := by simp; omega
        simp [t, dite_eq_right h1, j]
    have hright_eq : t i.succ = t₂ j.succ := by
      simp only [t, dite_eq_right h2, Fin.val_succ, j]
      congr 1; ext; simp only [Fin.val_succ]; omega
    have hsub : Set.Icc (t i.castSucc) (t i.succ) = Set.Icc (t₂ j.castSucc) (t₂ j.succ) := by
      rw [hleft_eq, hright_eq]
    have hmono₂ : StrictMono t₂ := Fin.strictMono_iff_lt_succ.mpr ht₂
    have hge_b : b ≤ t₂ j.castSucc := ht₂0 ▸ hmono₂.monotone (Fin.zero_le _)
    rw [hsub]
    exact (hpiece₂ j).congr fun s hs ↦ concatCurve_eq_right_of_join hjoin (hge_b.trans hs.1)

private lemma isPiecewiseC1On_comp {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : Set.MapsTo f 𝒳 𝒳) (hf : ContDiffOn ℝ 1 f 𝒳)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : isPiecewiseC1On 𝒳 a b γ) :
    isPiecewiseC1On 𝒳 a b (f ∘ γ) := by
  rcases hγ with ⟨ha, hab, hcont, hmaps, N, t, ht0, htN, ht, hpiece⟩
  refine ⟨ha, hab, hf.continuousOn.comp hcont hmaps, hinv.comp hmaps, N, t, ht0, htN, ht,
    fun i ↦ ?_⟩
  have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
    rw [← ht0, ← htN]
    exact piece_subset_Icc ht i
  exact hf.comp (hpiece i) (hmaps.mono_left hsub)

private noncomputable def eUpperLength {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc a b,
    ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ t) *ᵥ (deriv γ t).ofLp) : EuclideanSpace ℝ (Fin n))‖

private noncomputable def upperLength {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (eUpperLength Θ a b γ).toReal

private lemma eUpperLength_self {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    eUpperLength Θ a a γ = 0 := by
  simp [eUpperLength]

private lemma eUpperLength_congr {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (heq : Set.EqOn γ₁ γ₂ (Set.Icc a b)) :
    eUpperLength Θ a b γ₁ = eUpperLength Θ a b γ₂ := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [eUpperLength, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with t ht
    have hev : γ₁ =ᶠ[nhds t] γ₂ :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ heq hs
    rw [heq ⟨ht.1.le, ht.2.le⟩, hev.deriv_eq]
  · simp [eUpperLength]
  · simp [eUpperLength, Set.Icc_eq_empty_of_lt hgt]

private lemma eUpperLength_shift {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a b c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    eUpperLength Θ (a - c) (b - c) (shiftCurve c γ) = eUpperLength Θ a b γ := by
  let g : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ u) *ᵥ (deriv γ u).ofLp) : EuclideanSpace ℝ (Fin n))‖
  have hderiv : ∀ t : ℝ, deriv (shiftCurve c γ) t = deriv γ (t + c) := fun t ↦
    deriv_comp_add_const γ c t
  have h1 : eUpperLength Θ (a - c) (b - c) (shiftCurve c γ) =
      ∫⁻ t in Set.Icc (a - c) (b - c), g (t + c) := by
    simp only [eUpperLength, g, shiftCurve_apply, hderiv]
  rw [h1, ← MeasureTheory.lintegral_indicator measurableSet_Icc,
    show eUpperLength Θ a b γ = ∫⁻ u in Set.Icc a b, g u from rfl,
    ← MeasureTheory.lintegral_indicator measurableSet_Icc]
  have hind : (Set.Icc (a - c) (b - c)).indicator (fun t ↦ g (t + c)) =
      fun t ↦ (Set.Icc a b).indicator g (t + c) := by
    ext t
    have hmem : t ∈ Set.Icc (a - c) (b - c) ↔ t + c ∈ Set.Icc a b :=
      ⟨fun ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
       fun ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    by_cases ht : t ∈ Set.Icc (a - c) (b - c)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
  rw [hind, MeasureTheory.lintegral_add_right_eq_self]

private lemma eUpperLength_reverse {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    eUpperLength Θ a b (reverseCurve a b γ) = eUpperLength Θ a b γ := by
  let g : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ u) *ᵥ (deriv γ u).ofLp) : EuclideanSpace ℝ (Fin n))‖
  have hderiv : ∀ t : ℝ, deriv (reverseCurve a b γ) t = -deriv γ (a + b - t) := fun t ↦
    deriv_comp_const_sub γ (a + b) t
  have h1 : eUpperLength Θ a b (reverseCurve a b γ) =
      ∫⁻ t in Set.Icc a b, g ((a + b) - t) := by
    simp only [eUpperLength, g, reverseCurve_apply, hderiv, WithLp.ofLp_neg, Matrix.mulVec_neg,
      WithLp.toLp_neg, norm_neg]
  rw [h1, ← MeasureTheory.lintegral_indicator measurableSet_Icc,
    show eUpperLength Θ a b γ = ∫⁻ u in Set.Icc a b, g u from rfl,
    ← MeasureTheory.lintegral_indicator measurableSet_Icc]
  have hind : (Set.Icc a b).indicator (fun t ↦ g ((a + b) - t)) =
      fun t ↦ (Set.Icc a b).indicator g ((a + b) - t) := by
    ext t
    have hmem : t ∈ Set.Icc a b ↔ (a + b) - t ∈ Set.Icc a b :=
      ⟨fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
       fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]
  rw [hind, MeasureTheory.lintegral_sub_left_eq_self]

private lemma lintegral_Icc_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Icc a c, g t = (∫⁻ t in Set.Icc a b, g t) + (∫⁻ t in Set.Icc b c, g t) := by
  have hunion : Set.Icc a b ∪ Set.Ioc b c = Set.Icc a c := Set.Icc_union_Ioc_eq_Icc hab hbc
  have hdisj : Disjoint (Set.Icc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
  rw [← hunion, MeasureTheory.lintegral_union measurableSet_Ioc hdisj,
    MeasureTheory.restrict_Ioc_eq_restrict_Icc]

private lemma eUpperLength_concat {n : ℕ}
    (Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hjoin : γ₁ b = γ₂ b) :
    eUpperLength Θ a c (concatCurve b γ₁ γ₂) =
      eUpperLength Θ a b γ₁ + eUpperLength Θ b c γ₂ := by
  rw [eUpperLength, lintegral_Icc_split hab hbc]
  change eUpperLength Θ a b (concatCurve b γ₁ γ₂) +
      eUpperLength Θ b c (concatCurve b γ₁ γ₂) = _
  rw [eUpperLength_congr Θ (fun s hs ↦ concatCurve_of_le γ₁ γ₂ hs.2),
    eUpperLength_congr Θ (fun s hs ↦ concatCurve_eq_right_of_join hjoin hs.1)]

private lemma lintegral_Icc_partition : ∀ {N : ℕ} {t : Fin (N + 1) → ℝ},
    (∀ i : Fin N, t i.castSucc ≤ t i.succ) → ∀ g : ℝ → ℝ≥0∞,
    ∫⁻ s in Set.Icc (t 0) (t (Fin.last N)), g s =
      ∑ i : Fin N, ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ), g s
  | 0, t, _, g => by
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp [h0]
  | M + 1, t, ht, g => by
    let t' : Fin (M + 1) → ℝ := fun j ↦ t j.castSucc
    have ht' : ∀ j : Fin M, t' j.castSucc ≤ t' j.succ := fun j ↦ ht j.castSucc
    have hmono' : Monotone t' := Fin.monotone_iff_le_succ.mpr ht'
    have hle1 : t 0 ≤ t (Fin.last M).castSucc := hmono' (Fin.zero_le (Fin.last M))
    have hle2 : t (Fin.last M).castSucc ≤ t (Fin.last M).succ := ht (Fin.last M)
    have hlast : (Fin.last M).succ = Fin.last (M + 1) := Fin.succ_last M
    rw [← hlast, lintegral_Icc_split hle1 hle2, Fin.sum_univ_castSucc]
    congr 1
    exact lintegral_Icc_partition ht' g

private lemma telescoping_enorm_sub {E : Type*} [SeminormedAddCommGroup E] :
    ∀ {N : ℕ} (v : Fin (N + 1) → E),
    ‖v (Fin.last N) - v 0‖ₑ ≤ ∑ i : Fin N, ‖v i.succ - v i.castSucc‖ₑ
  | 0, v => by
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp [h0]
  | M + 1, v => by
    let v' : Fin (M + 1) → E := fun j ↦ v j.castSucc
    have hdecomp : v (Fin.last (M + 1)) - v 0 =
        (v' (Fin.last M) - v' 0) + (v (Fin.last M).succ - v (Fin.last M).castSucc) := by
      simp [v', Fin.succ_last]
    calc
      ‖v (Fin.last (M + 1)) - v 0‖ₑ
        = ‖(v' (Fin.last M) - v' 0) + (v (Fin.last M).succ - v (Fin.last M).castSucc)‖ₑ := by
            rw [hdecomp]
      _ ≤ ‖v' (Fin.last M) - v' 0‖ₑ + ‖v (Fin.last M).succ - v (Fin.last M).castSucc‖ₑ :=
          eNorm_add_le _ _
      _ ≤ (∑ j : Fin M, ‖v' j.succ - v' j.castSucc‖ₑ) +
            ‖v (Fin.last M).succ - v (Fin.last M).castSucc‖ₑ := by
          gcongr
          exact telescoping_enorm_sub v'
      _ = ∑ i : Fin (M + 1), ‖v i.succ - v i.castSucc‖ₑ := by
          rw [Fin.sum_univ_castSucc]
          rfl

private lemma norm_toLp_mulVec_le_of_posSemidef_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hA : (ρ • 1 - Aᵀ * A).PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ √ρ * ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      (√ρ * ‖v‖) ^ 2 := by
    rw [← quadForm_transpose_mul_self, mul_pow, Real.sq_sqrt hρ.le]
    exact quadForm_le_mul_norm_sq_of_posSemidef_sub hA v
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

private lemma sqrt_mul_norm_le_norm_toLp_mulVec_of_posSemidef_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    (hA : (Aᵀ * A - η • 1).PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    √η * ‖v‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ := by
  have hsq : (√η * ‖v‖) ^ 2 ≤
      ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [← quadForm_transpose_mul_self, mul_pow, Real.sq_sqrt hη.le]
    exact mul_norm_sq_le_quadForm_of_posSemidef_sub hA v
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hsq

private lemma eUpperLength_lt_top {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hub : ∀ x ∈ 𝒳, (ρ • 1 - (Θ x)ᵀ * Θ x).PosSemidef)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : isPiecewiseC1On 𝒳 a b γ) :
    eUpperLength Θ a b γ < ⊤ := by
  rcases hγ with ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩
  rw [← ht0, ← htN, eUpperLength, lintegral_Icc_partition (fun i ↦ (ht i).le)]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
    rw [← ht0, ← htN]
    exact piece_subset_Icc ht i
  have hd_cont : ContinuousOn (derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)))
      (Set.Icc (t i.castSucc) (t i.succ)) :=
    ((hpiece i).derivWithin (m := 0) (uniqueDiffOn_Icc (ht i)) (by simp)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  let B : ℝ := max M 0
  have hbound : ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ),
      ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ s) *ᵥ (deriv γ s).ofLp) :
        EuclideanSpace ℝ (Fin n))‖ ≤
      ∫⁻ _s in Set.Icc (t i.castSucc) (t i.succ), ENNReal.ofReal (√ρ * B) := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with s hs
    have hs_cc : s ∈ Set.Icc (t i.castSucc) (t i.succ) := ⟨hs.1.le, hs.2.le⟩
    have hderiv_eq : deriv γ s = derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s :=
      (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
    have hnorm_d : ‖deriv γ s‖ ≤ B := by
      rw [hderiv_eq]
      exact (hM s hs_cc).trans (le_max_left M 0)
    have hθ := norm_toLp_mulVec_le_of_posSemidef_sub hρ (hub (γ s) (hmaps (hsub hs_cc)))
      (deriv γ s)
    exact ENNReal.ofReal_le_ofReal
      (hθ.trans (mul_le_mul_of_nonneg_left hnorm_d (Real.sqrt_nonneg ρ)))
  refine lt_of_le_of_lt hbound ?_
  rw [MeasureTheory.setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma sqrt_mul_norm_sub_le_upperLength {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hlb : ∀ x ∈ 𝒳, ((Θ x)ᵀ * Θ x - η • 1).PosSemidef)
    (hub : ∀ x ∈ 𝒳, (ρ • 1 - (Θ x)ᵀ * Θ x).PosSemidef)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : isPiecewiseC1On 𝒳 a b γ) :
    √η * ‖γ b - γ a‖ ≤ upperLength Θ a b γ := by
  have hfin : eUpperLength Θ a b γ < ⊤ := eUpperLength_lt_top hρ hub hγ
  rcases hγ with ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩
  have he : ENNReal.ofReal √η * ‖γ b - γ a‖ₑ ≤ eUpperLength Θ a b γ := by
    calc
      ENNReal.ofReal √η * ‖γ b - γ a‖ₑ
        = ENNReal.ofReal √η * ‖γ (t (Fin.last N)) - γ (t 0)‖ₑ := by rw [ht0, htN]
      _ ≤ ENNReal.ofReal √η * ∑ i : Fin N, ‖γ (t i.succ) - γ (t i.castSucc)‖ₑ := by
          gcongr
          exact telescoping_enorm_sub (fun k ↦ γ (t k))
      _ = ∑ i : Fin N, ENNReal.ofReal √η * ‖γ (t i.succ) - γ (t i.castSucc)‖ₑ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin N, ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ),
            ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ s) *ᵥ (deriv γ s).ofLp) :
              EuclideanSpace ℝ (Fin n))‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
            rw [← ht0, ← htN]
            exact piece_subset_Icc ht i
          calc
            ENNReal.ofReal √η * ‖γ (t i.succ) - γ (t i.castSucc)‖ₑ
              ≤ ENNReal.ofReal √η * ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ), ‖deriv γ s‖ₑ := by
                  gcongr
                  exact eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hpiece i) (ht i).le
            _ = ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ), ENNReal.ofReal √η * ‖deriv γ s‖ₑ :=
                (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            _ ≤ ∫⁻ s in Set.Icc (t i.castSucc) (t i.succ),
                  ENNReal.ofReal ‖(WithLp.toLp 2 (Θ (γ s) *ᵥ (deriv γ s).ofLp) :
                    EuclideanSpace ℝ (Fin n))‖ := by
                rw [← MeasureTheory.lintegral_indicator measurableSet_Icc,
                  ← MeasureTheory.lintegral_indicator measurableSet_Icc]
                refine MeasureTheory.lintegral_mono fun s ↦ ?_
                by_cases hs : s ∈ Set.Icc (t i.castSucc) (t i.succ)
                · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs,
                    ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg η)]
                  exact ENNReal.ofReal_le_ofReal
                    (sqrt_mul_norm_le_norm_toLp_mulVec_of_posSemidef_sub hη
                      (hlb (γ s) (hmaps (hsub hs))) (deriv γ s))
                · simp [hs]
      _ = eUpperLength Θ a b γ := by
          rw [eUpperLength, ← ht0, ← htN, lintegral_Icc_partition (fun i ↦ (ht i).le)]
  have htr := ENNReal.toReal_mono hfin.ne he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg η), toReal_eNorm] at htr

private lemma upperLength_comp_le {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen 𝒳)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f 𝒳)
    {Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {η ρ μ r : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hr : 0 < r) (hr2 : 1 - μ ≤ r ^ 2)
    (hlb : ∀ x ∈ 𝒳, ((Θ x)ᵀ * Θ x - η • 1).PosSemidef)
    (hub : ∀ x ∈ 𝒳, (ρ • 1 - (Θ x)ᵀ * Θ x).PosSemidef)
    (hF : ∀ x ∈ 𝒳,
      (-μ • 1 - ((scaledJacobian Θ f x)ᵀ * scaledJacobian Θ f x - 1)).PosSemidef)
    {a b : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : isPiecewiseC1On 𝒳 a b γ) :
    upperLength Θ a b (f ∘ γ) ≤ r * upperLength Θ a b γ := by
  have hfin : eUpperLength Θ a b γ < ⊤ := eUpperLength_lt_top hρ hub hγ
  rcases hγ with ⟨_, _, _, hmaps, N, t, ht0, htN, ht, hpiece⟩
  have he : eUpperLength Θ a b (f ∘ γ) ≤ ENNReal.ofReal r * eUpperLength Θ a b γ := by
    rw [eUpperLength, eUpperLength, ← ht0, ← htN,
      lintegral_Icc_partition (fun i ↦ (ht i).le),
      lintegral_Icc_partition (fun i ↦ (ht i).le), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioo] with s hs
    have hs_cc : s ∈ Set.Icc (t i.castSucc) (t i.succ) := ⟨hs.1.le, hs.2.le⟩
    have hsub : Set.Icc (t i.castSucc) (t i.succ) ⊆ Set.Icc a b := by
      rw [← ht0, ← htN]
      exact piece_subset_Icc ht i
    have hγs_mem : γ s ∈ 𝒳 := hmaps (hsub hs_cc)
    have hγ_diff : DifferentiableAt ℝ γ s :=
      ((hpiece i s hs_cc).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
    have hf_diff : DifferentiableAt ℝ f (γ s) :=
      ((hf (γ s) hγs_mem).contDiffAt (hopen.mem_nhds hγs_mem)).differentiableAt one_ne_zero
    have hchain : deriv (f ∘ γ) s = fderiv ℝ f (γ s) (deriv γ s) :=
      (hf_diff.hasFDerivAt.comp_hasDerivAt s hγ_diff.hasDerivAt).deriv
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Θ (γ s) *ᵥ (deriv γ s).ofLp)
    have hw_eq : WithLp.toLp 2 (Θ ((f ∘ γ) s) *ᵥ (deriv (f ∘ γ) s).ofLp) =
        (WithLp.toLp 2 (scaledJacobian Θ f (γ s) *ᵥ w.ofLp) : EuclideanSpace ℝ (Fin n)) := by
      simp only [Function.comp_apply, hchain, w]
      rw [scaledJacobian_mulVec_mulVec f hη (hlb (γ s) hγs_mem)]
    have hmat_eq : (1 - μ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (scaledJacobian Θ f (γ s))ᵀ * scaledJacobian Θ f (γ s) =
        -μ • 1 - ((scaledJacobian Θ f (γ s))ᵀ * scaledJacobian Θ f (γ s) - 1) := by
      module
    have hpsd : ((1 - μ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (scaledJacobian Θ f (γ s))ᵀ * scaledJacobian Θ f (γ s)).PosSemidef := by
      rw [hmat_eq]
      exact hF (γ s) hγs_mem
    have hsq : ‖(WithLp.toLp 2 (scaledJacobian Θ f (γ s) *ᵥ w.ofLp) :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (r * ‖w‖) ^ 2 := by
      calc
        ‖(WithLp.toLp 2 (scaledJacobian Θ f (γ s) *ᵥ w.ofLp) :
            EuclideanSpace ℝ (Fin n))‖ ^ 2
          = quadForm ((scaledJacobian Θ f (γ s))ᵀ * scaledJacobian Θ f (γ s)) w :=
              (quadForm_transpose_mul_self _ w).symm
        _ ≤ (1 - μ) * ‖w‖ ^ 2 := quadForm_le_mul_norm_sq_of_posSemidef_sub hpsd w
        _ ≤ r ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg ‖w‖)
        _ = (r * ‖w‖) ^ 2 := (mul_pow r ‖w‖ 2).symm
    have hnorm : ‖(WithLp.toLp 2 (Θ ((f ∘ γ) s) *ᵥ (deriv (f ∘ γ) s).ofLp) :
        EuclideanSpace ℝ (Fin n))‖ ≤ r * ‖w‖ := by
      rw [hw_eq]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg w))).mp hsq
    rw [← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hrfin : ENNReal.ofReal r * eUpperLength Θ a b γ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have htr := ENNReal.toReal_mono hrfin.ne he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] at htr

/-- Smooth Jacobian matrix-inequality criterion for discrete-time contraction on an open
preconnected forward-invariant subset `𝒳 ⊆ EuclideanSpace ℝ (Fin n)`: if `f` is `C¹` on `𝒳` and
`Θ` satisfies uniform positive Loewner bounds `η I ⪯ Θ(x)ᵀ Θ(x) ⪯ ρ I` together with
`F(x)ᵀ F(x) - I ⪯ -μ I` (`μ, η, ρ > 0`) for `F(x) = scaledJacobian Θ f x` across `x ∈ 𝒳` (without
requiring continuity or measurability of `Θ`), then `f` is contracting on `𝒳`. -/
theorem isContractingOn_of_jacobianMatrixInequality {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen 𝒳) (hconn : IsPreconnected 𝒳)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : Set.MapsTo f 𝒳 𝒳) (hf : ContDiffOn ℝ 1 f 𝒳)
    {Θ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {μ η ρ : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hρ : 0 < ρ)
    (hlb : ∀ x ∈ 𝒳, ((Θ x)ᵀ * Θ x - η • 1).PosSemidef)
    (hub : ∀ x ∈ 𝒳, (ρ • 1 - (Θ x)ᵀ * Θ x).PosSemidef)
    (hF : ∀ x ∈ 𝒳,
      (-μ • 1 - ((scaledJacobian Θ f x)ᵀ * scaledJacobian Θ f x - 1)).PosSemidef) :
    IsContractingOn f 𝒳 := by
  let r : ℝ := max √(max (1 - μ) 0) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt_one : r < 1 := by
    refine max_lt ?_ (by norm_num)
    calc
      √(max (1 - μ) 0) < √1 :=
        Real.sqrt_lt_sqrt (le_max_right _ _) (max_lt (by linarith) zero_lt_one)
      _ = 1 := Real.sqrt_one
  have hr2 : 1 - μ ≤ r ^ 2 := by
    calc
      1 - μ ≤ max (1 - μ) 0 := le_max_left _ _
      _ = √(max (1 - μ) 0) ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
      _ ≤ r ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hr_pos.le).mpr (le_max_left _ _)
  let lenSet : 𝒳 → 𝒳 → Set ℝ := fun x y ↦
    {L : ℝ | ∃ (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      isPiecewiseC1On 𝒳 a b γ ∧ γ a = x ∧ γ b = y ∧ L = upperLength Θ a b γ}
  let d : 𝒳 → 𝒳 → ℝ := fun x y ↦ sInf (lenSet x y)
  have hne : ∀ x y : 𝒳, (lenSet x y).Nonempty := fun x y ↦ by
    obtain ⟨c⟩ := nonempty_admissibleCurveBetween hopen hconn x.2 y.2
    exact ⟨upperLength Θ c.startTime c.endTime c.curve, c.startTime, c.endTime, c.curve,
      isPiecewiseC1On_of_admissible c.is_admissible, c.map_startTime, c.map_endTime, rfl⟩
  have hlower_mem : ∀ x y : 𝒳, ∀ L ∈ lenSet x y,
      √η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ L := by
    rintro x y L ⟨a, b, γ, hγ, hxa, hyb, rfl⟩
    have h := sqrt_mul_norm_sub_le_upperLength hη hρ hlb hub hγ
    rwa [hxa, hyb, norm_sub_rev] at h
  have hbdd : ∀ x y : 𝒳, BddBelow (lenSet x y) := fun x y ↦
    ⟨√η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖, fun L hL ↦ hlower_mem x y L hL⟩
  have hlower : ∀ x y : 𝒳, √η * ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ ≤ d x y := fun x y ↦
    le_csInf (hne x y) (hlower_mem x y)
  have hd_self : ∀ x : 𝒳, d x x = 0 := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine csInf_le (hbdd x x) ⟨0, 0, fun _ ↦ x, ?_, rfl, rfl, ?_⟩
      · exact isPiecewiseC1On_of_admissible (isAdmissibleCurveOn_refl le_rfl x.2)
      · simp [upperLength, eUpperLength_self]
    · simpa using hlower x x
  have hd_eq : ∀ x y : 𝒳, d x y = 0 → x = y := fun x y h0 ↦ by
    have hle := hlower x y
    rw [h0] at hle
    have hnorm0 : ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (Real.sqrt_pos.mpr hη)) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  have hd_symm_le : ∀ x y : 𝒳, d y x ≤ d x y := fun x y ↦ by
    refine le_csInf (hne x y) ?_
    rintro L ⟨a, b, γ, hγ, hxa, hyb, rfl⟩
    refine csInf_le (hbdd y x) ⟨a, b, reverseCurve a b γ, isPiecewiseC1On_reverse hγ, ?_, ?_, ?_⟩
    · simp [reverseCurve_apply, hyb]
    · simp [reverseCurve_apply, hxa]
    · simp [upperLength, eUpperLength_reverse]
  have hd_symm : ∀ x y : 𝒳, d x y = d y x := fun x y ↦
    le_antisymm (hd_symm_le y x) (hd_symm_le x y)
  have hd_tri : ∀ x y z : 𝒳, d x z ≤ d x y + d y z := fun x y z ↦ by
    have hpair : ∀ L₁ ∈ lenSet x y, ∀ L₂ ∈ lenSet y z, d x z ≤ L₁ + L₂ := by
      rintro L₁ ⟨a₁, b₁, γ₁, hγ₁, hx₁, hy₁, rfl⟩ L₂ ⟨a₂, b₂, γ₂, hγ₂, hy₂, hz₂, rfl⟩
      let γ₂' := shiftCurve (a₂ - b₁) γ₂
      have hb₁_nonneg : 0 ≤ b₁ := hγ₁.1.trans hγ₁.2.1
      have hγ₂'_adm : isPiecewiseC1On 𝒳 b₁ (b₁ + (b₂ - a₂)) γ₂' := by
        have h0 : 0 ≤ a₂ - (a₂ - b₁) := by linarith
        simpa [γ₂', show b₂ - (a₂ - b₁) = b₁ + (b₂ - a₂) by ring] using
          isPiecewiseC1On_shift hγ₂ h0
      have hjoin : γ₁ b₁ = γ₂' b₁ := by
        simp [γ₂', shiftCurve_apply, hy₁, hy₂]
      let γ := concatCurve b₁ γ₁ γ₂'
      have hγ_adm : isPiecewiseC1On 𝒳 a₁ (b₁ + (b₂ - a₂)) γ :=
        isPiecewiseC1On_concat hγ₁ hγ₂'_adm hjoin
      have hγ_start : γ a₁ = x := by
        dsimp only [γ]
        rw [concatCurve_of_le _ _ hγ₁.2.1, hx₁]
      have hγ_end : γ (b₁ + (b₂ - a₂)) = z := by
        dsimp only [γ]
        rw [concatCurve_eq_right_of_join hjoin (by linarith [hγ₂.2.1])]
        simp [γ₂', shiftCurve_apply, show b₁ + (b₂ - a₂) + (a₂ - b₁) = b₂ by ring, hz₂]
      have hlen : upperLength Θ a₁ (b₁ + (b₂ - a₂)) γ =
          upperLength Θ a₁ b₁ γ₁ + upperLength Θ a₂ b₂ γ₂ := by
        have heq : eUpperLength Θ a₁ (b₁ + (b₂ - a₂)) γ =
            eUpperLength Θ a₁ b₁ γ₁ + eUpperLength Θ a₂ b₂ γ₂ := by
          rw [eUpperLength_concat Θ hγ₁.2.1 (by linarith [hγ₂.2.1]) hjoin]
          congr 1
          simpa [γ₂', show b₂ - (a₂ - b₁) = b₁ + (b₂ - a₂) by ring] using
            eUpperLength_shift Θ a₂ b₂ (a₂ - b₁) γ₂
        simp only [upperLength, heq]
        exact ENNReal.toReal_add (eUpperLength_lt_top hρ hub hγ₁).ne
          (eUpperLength_lt_top hρ hub hγ₂).ne
      exact csInf_le (hbdd x z)
        ⟨a₁, b₁ + (b₂ - a₂), γ, hγ_adm, hγ_start, hγ_end, hlen.symm⟩
    have hstep1 : ∀ L₁ ∈ lenSet x y, d x z - d y z ≤ L₁ := fun L₁ hL₁ ↦ by
      have hle2 : d x z - L₁ ≤ d y z :=
        le_csInf (hne y z) fun L₂ hL₂ ↦ sub_le_iff_le_add'.mpr (hpair L₁ hL₁ L₂ hL₂)
      linarith
    have hstep2 : d x z - d y z ≤ d x y := le_csInf (hne x y) hstep1
    linarith
  have hd_metric : IsMetric d := isMetric_iff.mpr ⟨hd_self, hd_symm, hd_tri, hd_eq⟩
  have hd_contract : ∀ x y : 𝒳, d ⟨f x, hinv x.2⟩ ⟨f y, hinv y.2⟩ ≤ r * d x y := fun x y ↦ by
    let fx : 𝒳 := ⟨f x, hinv x.2⟩
    let fy : 𝒳 := ⟨f y, hinv y.2⟩
    rw [← div_le_iff₀' hr_pos]
    refine le_csInf (hne x y) ?_
    rintro L ⟨a, b, γ, hγ, hxa, hyb, rfl⟩
    rw [div_le_iff₀' hr_pos]
    have hcomp_mem : upperLength Θ a b (f ∘ γ) ∈ lenSet fx fy :=
      ⟨a, b, f ∘ γ, isPiecewiseC1On_comp hinv hf hγ,
        by simp [fx, hxa], by simp [fy, hyb], rfl⟩
    exact (csInf_le (hbdd fx fy) hcomp_mem).trans
      (upperLength_comp_le hopen hf hη hρ hr_pos hr2 hlb hub hF hγ)
  exact
    (isContractionMetric_iff.mpr ⟨hinv, hd_metric, hr_pos, hr_lt_one, hd_contract⟩).isContractingOn

end SmoothContraction

/-! ### Disconnected-domain counterexample -/

section Counterexample

/-- On `EuclideanSpace ℝ (Fin 1)`, there exist a nonempty open bounded (disconnected) subset `𝒳`,
an infinitely smooth map `f` leaving `𝒳` forward invariant, a constant nonsingular matrix field `Θ`,
and positive scalars `μ, η, ρ > 0` satisfying `η I ⪯ Θ(x)ᵀ Θ(x) ⪯ ρ I` and
`F(x)ᵀ F(x) - I ⪯ -μ I` everywhere on `𝒳`, while `f` is not contracting on `𝒳` with respect to any
metric. -/
theorem exists_disconnected_counterexample_jacobianMatrixInequality :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Θ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (μ η ρ : ℝ),
      𝒳.Nonempty ∧ IsOpen 𝒳 ∧ Bornology.IsBounded 𝒳 ∧
      Set.MapsTo f 𝒳 𝒳 ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ 𝒳, IsUnit (Θ x)) ∧
      0 < μ ∧ 0 < η ∧ 0 < ρ ∧
      (∀ x ∈ 𝒳, ((Θ x)ᵀ * Θ x - η • 1).PosSemidef) ∧
      (∀ x ∈ 𝒳, (ρ • 1 - (Θ x)ᵀ * Θ x).PosSemidef) ∧
      (∀ x ∈ 𝒳,
        (-μ • 1 - ((scaledJacobian Θ f x)ᵀ * scaledJacobian Θ f x - 1)).PosSemidef) ∧
      ¬ IsContractingOn f 𝒳 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x 0 ∈ Set.Ioo (-3 : ℝ) (-1) ∪ Set.Ioo 1 3}
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (-2 + 4 * Real.smoothTransition ((EuclideanSpace.proj 0 x + 1) / 2)) • e₀
  let Θ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let xm : EuclideanSpace ℝ (Fin 1) := (-2 : ℝ) • e₀
  let xp : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hxm0 : xm 0 = -2 := by simp [xm, he₀]
  have hxp0 : xp 0 = 2 := by simp [xp, he₀]
  have hxm_mem : xm ∈ 𝒳 := Or.inl ⟨by linarith, by linarith⟩
  have hxp_mem : xp ∈ 𝒳 := Or.inr ⟨by linarith, by linarith⟩
  have hf_neg : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 ≤ -1 → f y = xm := fun y hy ↦ by
    have h0 : Real.smoothTransition ((EuclideanSpace.proj 0 y + 1) / 2) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      change (y 0 + 1) / 2 ≤ 0
      linarith
    simp only [f, xm, h0]
    norm_num
  have hf_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ y 0 → f y = xp := fun y hy ↦ by
    have h1 : Real.smoothTransition ((EuclideanSpace.proj 0 y + 1) / 2) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      change 1 ≤ (y 0 + 1) / 2
      linarith
    simp only [f, xp, h1]
    norm_num
  have hf_fderiv_zero : ∀ x ∈ 𝒳, fderiv ℝ f x = 0 := fun x hx ↦ by
    rcases hx with hx_left | hx_right
    · have hopen_neg : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < -1} :=
        isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
      have hev : f =ᶠ[nhds x] fun _ ↦ xm :=
        Filter.eventually_of_mem (hopen_neg.mem_nhds hx_left.2) fun y hy ↦ hf_neg y hy.le
      exact ((hasFDerivAt_const xm x).congr_of_eventuallyEq hev).fderiv
    · have hopen_pos : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 1 < y 0} :=
        isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      have hev : f =ᶠ[nhds x] fun _ ↦ xp :=
        Filter.eventually_of_mem (hopen_pos.mem_nhds hx_right.1) fun y hy ↦ hf_pos y hy.le
      exact ((hasFDerivAt_const xp x).congr_of_eventuallyEq hev).fderiv
  have hf_scaled_zero : ∀ x ∈ 𝒳, scaledJacobian Θ f x = 0 := fun x hx ↦ by
    have hjac : jacobianMatrix f x = 0 := by
      ext i j
      simp [hf_fderiv_zero x hx]
    simp [scaledJacobian_def, hjac]
  refine ⟨𝒳, f, Θ, 1 / 2, 1 / 2, 2, ⟨xm, hxm_mem⟩, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.union isOpen_Ioo).preimage (PiLp.continuous_apply 2 _ 0)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 3)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |x 0| ≤ 3 := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) habs
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq
  · intro x hx
    rcases hx with hx_left | hx_right
    · rw [hf_neg x hx_left.2.le]; exact hxm_mem
    · rw [hf_pos x hx_right.1.le]; exact hxp_mem
  · have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.proj 0 x + 1) / 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.add contDiff_const).div_const 2
    have hsc : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          -2 + 4 * Real.smoothTransition ((EuclideanSpace.proj 0 x + 1) / 2)) :=
      contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp hlin))
    exact hsc.smul contDiff_const
  · intro x _
    exact isUnit_one
  · intro x _
    have heq : (Θ x)ᵀ * Θ x - (1 / 2 : ℝ) • 1 =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [Θ]
      rw [Matrix.transpose_one, mul_one]
      ext i j
      fin_cases i; fin_cases j
      norm_num
    rw [heq]
    exact (posDef_of_pos_of_posSemidef_sub (μ := 1 / 2) (by norm_num)
      (by simp [Matrix.PosSemidef.zero])).posSemidef
  · intro x _
    have heq : (2 : ℝ) • 1 - (Θ x)ᵀ * Θ x =
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [Θ]
      rw [Matrix.transpose_one, mul_one]
      ext i j
      fin_cases i; fin_cases j
      norm_num
    rw [heq]
    exact (posDef_of_pos_of_posSemidef_sub (μ := 1) zero_lt_one
      (by simp [Matrix.PosSemidef.zero])).posSemidef
  · intro x hx
    have heq : -(1 / 2 : ℝ) • 1 - ((scaledJacobian Θ f x)ᵀ * scaledJacobian Θ f x - 1) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hf_scaled_zero x hx, Matrix.transpose_zero, zero_mul]
      ext i j
      fin_cases i; fin_cases j
      norm_num
    rw [heq]
    exact (posDef_of_pos_of_posSemidef_sub (μ := 1 / 2) (by norm_num)
      (by simp [Matrix.PosSemidef.zero])).posSemidef
  · intro hcontr
    have hfix_neg : f xm = xm := hf_neg xm (by linarith)
    have hfix_pos : f xp = xp := hf_pos xp (by linarith)
    have heq : xm = xp := hcontr.eq_of_isFixedPt hxm_mem hxp_mem hfix_neg hfix_pos
    have hcoord : xm 0 = xp 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    linarith

end Counterexample

end Papers.arxiv_2504_17102
