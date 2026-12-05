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

public import Papers.arxiv_2506_17990.KrasnoselskijIteration
public import Papers.arxiv_2506_17990.MonotoneOperatorsAndSystems
public import Papers.arxiv_2506_17990.NormsAndMajorants
public import Papers.arxiv_2506_17990.RademacherJacobian

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Zero-Finding Algorithms, Affine Operators, and Diagonal-Affine Neural Operators

This module formalizes Section 3.C (Corollary 4 for monotone dynamical systems) and Section 4
(zero-finding via the forward-step method, affine operators in Section 4.A, and compositions of
nonlinear diagonal operators with affine operators in Section 4.B) of Deplano, Grammatico, and
Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Sec. 3.C**: `cor_nonlin_bene_mono_part_a`,
  `cor_nonlin_bene_mono_part_b`, `cor_nonlin_bene_mono_part_a_of_monotone`,
  `cor_nonlin_bene_mono_part_b_of_monotone`, `cor_nonlin_bene_mono_neg_diagL_nonvacuous_fin_two`.
- **Sec. 4**: `forwardStepOp`,
  `forwardStepOp_def`, `forwardStepOp_apply`, `forwardStepOp_eq_krasnoselskiiAvg_sub`,
  `fixedPoints_forwardStepOp_eq_zerSet`, `thm_fsm`, `thm_fsm_diagL_max_zero_counterexample`,
  `thm_fsm_nonvacuous_fin_two`.
- **Sec. 4.A**: `diagL_mulVec_const`, `sec_aff_example`.
- **Sec. 4.B**: `IsNonlinearDiagonalSector`,
  `isNonlinearDiagonalSector_def`, `isNonlinearDiagonalSector_iff`, `leakyRelu`, `leakyRelu_def`,
  `leakyRelu_apply`, `leakyRelu_of_nonneg`, `leakyRelu_of_nonpos`,
  `isNonlinearDiagonalSector_leakyRelu`,
  `isWeightedInfEnrichedWeaklyContractive_comp_affine_of_sector`, `sec_dnl_example`.
-/

public section

noncomputable section

open Complementarity Filter Matrix MeasureTheory Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Corollary 4: Monotone Dynamical Systems (Section 3.C) -/

private theorem diagL_le_of_ae {n : ℕ} [NeZero n] {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K S) {L : ℝ}
    (hL : ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L) :
    diagL S ≤ L := by
  obtain ⟨K, hK⟩ := hLip
  rw [diagL_def]
  refine csInf_le ⟨-(K : ℝ), ?_⟩ hL
  rintro M (hM : ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ M)
  obtain ⟨x, hx⟩ := hM.exists
  let e₀ : Fin n → ℝ := Pi.single 0 1
  have h4 : ‖e₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    by_cases hk : k = 0 <;> simp [e₀, hk]
  have h_le : |jacobianMatrix S x 0 0| ≤ (K : ℝ) := by
    rw [jacobianMatrix_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ S x e₀ 0‖ ≤ ‖fderiv ℝ S x e₀‖ := norm_le_pi_norm _ 0
      _ ≤ ‖fderiv ℝ S x‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ e₀
      _ ≤ (K : ℝ) * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK) h4
          (norm_nonneg _) K.coe_nonneg
      _ = (K : ℝ) := mul_one _
  linarith [hx 0, (abs_le.mp h_le).1]

private theorem diagL_affine {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    diagL (fun x ↦ M *ᵥ x + q) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ M i i) := by
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ M i i)
  let U : Set ℝ :=
    {L : ℝ | ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix (fun y ↦ M *ᵥ y + q) x i i ≤ L}
  have hm_mem : m ∈ U := by
    change ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix (fun y ↦ M *ᵥ y + q) x i i ≤ m
    exact Eventually.of_forall fun x i ↦ by
      rw [jacobianMatrix_affine]
      exact Finset.le_sup' (fun j : Fin n ↦ M j j) (Finset.mem_univ i)
  have hm_le : ∀ L ∈ U, m ≤ L := fun L hL ↦ by
    change ∀ᵐ x ∂volume, ∀ i : Fin n, jacobianMatrix (fun y ↦ M *ᵥ y + q) x i i ≤ L at hL
    obtain ⟨x, hx⟩ := hL.exists
    exact Finset.sup'_le _ _ fun i _ ↦ by have hi := hx i; rwa [jacobianMatrix_affine] at hi
  rw [diagL_def]
  exact le_antisymm (csInf_le ⟨m, hm_le⟩ hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_le)

private theorem lipschitzWith_krasnoselskiiAvg {n : ℕ} (β : ℝ)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    ∃ K', LipschitzWith K' (krasnoselskiiAvg β T) := by
  obtain ⟨K, hK⟩ := hLip
  refine ⟨‖1 - β‖₊ + ‖β‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, krasnoselskiiAvg_sub_krasnoselskiiAvg]
  calc ‖(1 - β) • (x - y) + β • (T x - T y)‖
      ≤ ‖(1 - β) • (x - y)‖ + ‖β • (T x - T y)‖ := norm_add_le _ _
    _ = ‖1 - β‖ * ‖x - y‖ + ‖β‖ * ‖T x - T y‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖1 - β‖ * ‖x - y‖ + ‖β‖ * ((K : ℝ) * ‖x - y‖) := by
        gcongr; simpa [dist_eq_norm] using hK.dist_le_mul x y
    _ = ((‖1 - β‖₊ + ‖β‖₊ * K : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

private theorem krasnoselskiiAvg_neg_diagL_ewc {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {c : ℝ} (hc0 : 0 ≤ c) {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hMetz : ∀ᵐ x ∂volume, (jacobianMatrix T x).IsMetzler)
    (hSub : IsStrictlySubhomogeneous η c T)
    (h1L : 0 < 1 + diagL (fun y ↦ -T y)) (hcL : c ≤ 1 + diagL (fun y ↦ -T y)) :
    IsWeightedInfEnrichedWeaklyContractive η 0 ((1 / (1 + diagL (fun y ↦ -T y))) * c)
      (krasnoselskiiAvg (1 / (1 + diagL (fun y ↦ -T y))) T) := by
  set L : ℝ := diagL (fun y ↦ -T y)
  set β : ℝ := 1 / (1 + L)
  have hβ_pos : 0 < β := one_div_pos.mpr h1L
  have hβc_mem : β * c ∈ Set.Icc (0 : ℝ) (0 + 1) :=
    ⟨mul_nonneg hβ_pos.le hc0, by rw [zero_add, one_div_mul_eq_div, div_le_one h1L]; exact hcL⟩
  rw [thm_inf_coenex hη (le_refl 0) hβc_mem (lipschitzWith_krasnoselskiiAvg β hLip)]
  have ⟨K, hK⟩ := hLip
  have h_ae_sub := (isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η hc0 hLip).mp hSub
  filter_upwards [hK.ae_differentiableAt, hMetz, ae_neg_jacobianMatrix_diag_le_diagL_neg ⟨K, hK⟩,
    h_ae_sub] with x hx hxMetz hxDiag hxSub
  have h1 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (1 - β) • y) x :=
    differentiableAt_id.const_smul (1 - β)
  have h2 : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ β • T y) x := hx.const_smul β
  have hjacS : jacobianMatrix (krasnoselskiiAvg β T) x =
      (1 - β) • (1 : Matrix (Fin n) (Fin n) ℝ) + β • jacobianMatrix T x := by
    rw [krasnoselskiiAvg_def β T, jacobianMatrix_add h1 h2, jacobianMatrix_const_smul,
      jacobianMatrix_const_smul, jacobianMatrix_fun_id]
  have hS_nonneg : (jacobianMatrix (krasnoselskiiAvg β T) x).IsEntrywiseNonneg := by
    rw [hjacS, Matrix.isEntrywiseNonneg_iff]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h1β : 1 - β = β * L := by
        calc 1 - β = (1 + L) / (1 + L) - 1 / (1 + L) := by rw [div_self h1L.ne']
          _ = β * L := by dsimp [β]; ring
      rw [h1β, ← mul_add]
      exact mul_nonneg hβ_pos.le (by linarith [hxDiag i])
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, zero_add]
      exact mul_nonneg hβ_pos.le (hxMetz.offDiag hij)
  have h_abs_eq : absMajorant ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      jacobianMatrix (krasnoselskiiAvg β T) x) = jacobianMatrix (krasnoselskiiAvg β T) x := by
    rw [zero_smul, zero_add]; ext i j
    simp only [absMajorant_apply, abs_of_nonneg (hS_nonneg.apply i j)]
  rw [h_abs_eq, hjacS]
  intro i
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  calc (1 - β) * η i + β * (jacobianMatrix T x *ᵥ η) i
      ≤ (1 - β) * η i + β * ((1 - c) * η i) := by gcongr; exact hxSub i
    _ = (0 - β * c + 1) * η i := by ring

/-- **Corollary 4(a)**: let $\boldsymbol{\eta} \in
\mathbb{R}^n_+$, let $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ be a Lipschitz operator whose
Jacobian matrix is Metzler almost everywhere and which is $\boldsymbol{\eta}$-subhomogeneous, and
set $L = \mathrm{diagL}(-\mathsf{T})$. If $\mathrm{fix}(\mathsf{T}) \ne \emptyset$, then for
every $\theta \in (0, 1 / (1 + L))$ and every initial state $\boldsymbol{x}(0) \in \mathbb{R}^n$,
the Krasnoselskij iteration $\mathsf{T}_\theta^k(\boldsymbol{x}(0))$ converges to some fixed point
$\bar{\boldsymbol{x}} \in \mathrm{fix}(\mathsf{T})$. -/
theorem cor_nonlin_bene_mono_part_a {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hMetz : ∀ᵐ x ∂volume, (jacobianMatrix T x).IsMetzler) (hSub : IsSubhomogeneous η T)
    (hfix : (Function.fixedPoints T).Nonempty) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / (1 + diagL (fun y ↦ -T y))))
    (x₀ : Fin n → ℝ) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xBar) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨xBar, hxBar⟩ := hfix
    refine ⟨xBar, hxBar, ?_⟩
    have hconst : (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) = fun _ ↦ xBar :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  · have : NeZero n := ⟨hn.ne'⟩
    set L : ℝ := diagL (fun y ↦ -T y)
    have h1L_pos : 0 < 1 + L := by
      by_contra! hle
      have hdiv : 1 / (1 + L) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      linarith [hθ.1, hθ.2]
    rcases le_or_gt 0 L with hL0 | hLneg
    · have hmax : max 0 (diagL (fun y ↦ -T y)) ≤ L := max_le hL0 le_rfl
      have hSub' : IsStrictlySubhomogeneous η 0 T := by rwa [← isSubhomogeneous_def]
      have hT : IsWeightedInfEnrichedWeaklyContractive η L 0 T :=
        (thm_monoKSPC hη hLip hMetz hmax).mpr hSub'
      have hθ' : θ ∈ Set.Ioo (0 : ℝ) (1 / (L + 1)) := by simpa [add_comm] using hθ
      exact thm_nonlin_bene_part_a hη hT hfix hθ' x₀
    · set β : ℝ := 1 / (1 + L)
      let S : (Fin n → ℝ) → (Fin n → ℝ) := krasnoselskiiAvg β T
      have hβ_pos : 0 < β := one_div_pos.mpr h1L_pos
      have hSub' : IsStrictlySubhomogeneous η 0 T := by rwa [← isSubhomogeneous_def]
      have hS_ewc : IsWeightedInfEnrichedWeaklyContractive η 0 0 S := by
        have h := krasnoselskiiAvg_neg_diagL_ewc hη le_rfl hLip hMetz hSub' h1L_pos h1L_pos.le
        rwa [mul_zero] at h
      have hS_fix : (Function.fixedPoints S).Nonempty := by
        rwa [fixedPoints_krasnoselskiiAvg hβ_pos.ne' T]
      set α : ℝ := θ * (1 + L)
      have hα : α ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by
        rw [zero_add, div_one]
        exact ⟨mul_pos hθ.1 h1L_pos, (lt_div_iff₀ h1L_pos).mp hθ.2⟩
      obtain ⟨xBar, hxBar, h_tendsto⟩ := thm_nonlin_bene_part_a hη hS_ewc hS_fix hα x₀
      refine ⟨xBar, ?_, ?_⟩
      · rwa [fixedPoints_krasnoselskiiAvg hβ_pos.ne' T] at hxBar
      · have h_eq : krasnoselskiiAvg α S = krasnoselskiiAvg θ T := by
          rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div (θ := θ) (b := L) (by linarith) T]
          dsimp only [α, S, β]; rw [add_comm 1 L]
        rwa [h_eq] at h_tendsto

/-- **Corollary 4(b)**: let $\boldsymbol{\eta} \in
\mathbb{R}^n_+$ (`[NeZero n]`), let $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ be a Lipschitz
operator whose Jacobian matrix is Metzler almost everywhere and which is $c$-strictly
$\boldsymbol{\eta}$-subhomogeneous with $c > 0$, and set $L = \mathrm{diagL}(-\mathsf{T})$. Then
for every $\theta \in (0, 1 / (1 + L)]$, $\mathsf{T}$ admits a unique fixed point
$\boldsymbol{x}^\star \in \mathrm{fix}(\mathsf{T})$, every Krasnoselskij trajectory converges to
$\boldsymbol{x}^\star$ with linear rate $1 - \theta c$, and this rate factor is minimized over
$(0, 1 / (1 + L)]$ at $\theta = 1 / (1 + L)$. -/
theorem cor_nonlin_bene_mono_part_b {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {c : ℝ} (hc_pos : 0 < c) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T)
    (hMetz : ∀ᵐ x ∂volume, (jacobianMatrix T x).IsMetzler)
    (hSub : IsStrictlySubhomogeneous η c T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / (1 + diagL (fun y ↦ -T y)))) :
    (∃! xStar : Fin n → ℝ, xStar ∈ Function.fixedPoints T) ∧
      (∀ (xStar : Fin n → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin n → ℝ),
        (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
          (1 - θ * c) * Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
        Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar)) ∧
      1 - (1 / (1 + diagL (fun y ↦ -T y))) * c ≤ 1 - θ * c := by
  set L : ℝ := diagL (fun y ↦ -T y)
  have h_ae_sub :=
    (isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η hc_pos.le hLip).mp hSub
  obtain ⟨x, hxSub, hxMetz, hxDiag⟩ :=
    (h_ae_sub.and (hMetz.and (ae_neg_jacobianMatrix_diag_le_diagL_neg hLip))).exists
  have h0_le : jacobianMatrix T x 0 0 * η 0 ≤ (1 - c) * η 0 := by
    have h_single : jacobianMatrix T x 0 0 * η 0 ≤ (jacobianMatrix T x *ᵥ η) 0 := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
      have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin n),
          jacobianMatrix T x 0 j * η j := Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hxMetz.offDiag (Finset.ne_of_mem_erase hj).symm) (hη.nonneg j)
      linarith
    exact h_single.trans (hxSub 0)
  have h0_cancel : jacobianMatrix T x 0 0 ≤ 1 - c := le_of_mul_le_mul_right h0_le (hη.pos 0)
  have hdiag0 : -jacobianMatrix T x 0 0 ≤ L := hxDiag 0
  have hcL : c ≤ 1 + L := by linarith
  have h1L_pos : 0 < 1 + L := lt_of_lt_of_le hc_pos hcL
  have h_opt : 1 - (1 / (1 + L)) * c ≤ 1 - θ * c := by
    have hmul : θ * c ≤ (1 / (1 + L)) * c := mul_le_mul_of_nonneg_right hθ.2 hc_pos.le
    linarith
  rcases le_or_gt 0 L with hL0 | hLneg
  · have hT : IsWeightedInfEnrichedWeaklyContractive η L c T :=
      (thm_monoKSPC hη hLip hMetz (max_le hL0 le_rfl)).mpr hSub
    have hθ' : θ ∈ Set.Ioc (0 : ℝ) (1 / (L + 1)) := by simpa [add_comm] using hθ
    obtain ⟨h_uniq, h_conv⟩ := thm_nonlin_bene_part_b hη hT hc_pos hθ'
    exact ⟨h_uniq, h_conv, h_opt⟩
  · set β : ℝ := 1 / (1 + L)
    let S : (Fin n → ℝ) → (Fin n → ℝ) := krasnoselskiiAvg β T
    have hβ_pos : 0 < β := one_div_pos.mpr h1L_pos
    have hS_ewc : IsWeightedInfEnrichedWeaklyContractive η 0 (β * c) S :=
      krasnoselskiiAvg_neg_diagL_ewc hη hc_pos.le hLip hMetz hSub h1L_pos hcL
    have hβc_pos : 0 < β * c := mul_pos hβ_pos hc_pos
    set α : ℝ := θ * (1 + L)
    have hα : α ∈ Set.Ioc (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by
      rw [zero_add, div_one]
      exact ⟨mul_pos hθ.1 h1L_pos, (le_div_iff₀ h1L_pos).mp hθ.2⟩
    obtain ⟨h_uniq_S, h_conv_S⟩ := thm_nonlin_bene_part_b hη hS_ewc hβc_pos hα
    have h_fix_eq : Function.fixedPoints S = Function.fixedPoints T :=
      fixedPoints_krasnoselskiiAvg hβ_pos.ne' T
    have h_avg_eq : krasnoselskiiAvg α S = krasnoselskiiAvg θ T := by
      rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div (θ := θ) (b := L) (by linarith) T]
      dsimp only [α, S, β]; rw [add_comm 1 L]
    have h_rate_eq : α * (β * c) = θ * c := by dsimp [α, β]; field_simp [h1L_pos.ne']
    refine ⟨?_, fun xStar hxStar x₀ ↦ ?_, h_opt⟩
    · rwa [← h_fix_eq]
    · have hxStar_S : xStar ∈ Function.fixedPoints S := by rwa [h_fix_eq]
      simpa only [h_avg_eq, h_rate_eq] using h_conv_S xStar hxStar_S x₀

private theorem ae_isMetzler_of_isMonotoneSystem {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) (hMono : IsMonotoneSystem T) :
    ∀ᵐ x ∂volume, (jacobianMatrix T x).IsMetzler :=
  ((isOrderPreserving_iff_ae_jacobianMatrix_nonneg hLip).mp
    ((isMonotoneSystem_iff).mp hMono)).mono fun _ hx ↦ hx.isMetzler

/-- **Corollary 4(a)** specialized to Lipschitz monotone dynamical
systems (`IsMonotoneSystem T`). -/
theorem cor_nonlin_bene_mono_part_a_of_monotone {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hMono : IsMonotoneSystem T) (hSub : IsSubhomogeneous η T)
    (hfix : (Function.fixedPoints T).Nonempty) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / (1 + diagL (fun y ↦ -T y))))
    (x₀ : Fin n → ℝ) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xBar) :=
  cor_nonlin_bene_mono_part_a hη hLip (ae_isMetzler_of_isMonotoneSystem hLip hMono) hSub hfix hθ
    x₀

/-- **Corollary 4(b)** specialized to Lipschitz monotone dynamical
systems (`IsMonotoneSystem T`). -/
theorem cor_nonlin_bene_mono_part_b_of_monotone {n : ℕ} [NeZero n] {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {c : ℝ} (hc_pos : 0 < c) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K T) (hMono : IsMonotoneSystem T)
    (hSub : IsStrictlySubhomogeneous η c T) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / (1 + diagL (fun y ↦ -T y)))) :
    (∃! xStar : Fin n → ℝ, xStar ∈ Function.fixedPoints T) ∧
      (∀ (xStar : Fin n → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin n → ℝ),
        (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
          (1 - θ * c) * Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
        Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar)) ∧
      1 - (1 / (1 + diagL (fun y ↦ -T y))) * c ≤ 1 - θ * c :=
  cor_nonlin_bene_mono_part_b hη hc_pos hLip (ae_isMetzler_of_isMonotoneSystem hLip hMono) hSub hθ

/-- Non-vacuity witness for **Corollary 4** with negative diagonal parameter
$L = \mathrm{diagL}(-\mathsf{T}) = -1/2 < 0$ on $\mathbb{R}^2$, showing that over-relaxation step
sizes $\theta = 3 / 2 \in (1, 1 / (1 + L)) = (1, 2)$ yield unique fixed-point convergence. -/
theorem cor_nonlin_bene_mono_neg_diagL_nonvacuous_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 2]]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x
    let η : Fin 2 → ℝ := ![1, 1]
    let L : ℝ := diagL (fun y ↦ -T y)
    let c : ℝ := 1 / 4
    let θ : ℝ := 3 / 2
    A 0 1 ≠ 0 ∧ IsPositiveVec η ∧ IsMonotoneSystem T ∧ IsStrictlySubhomogeneous η c T ∧
      L = -1 / 2 ∧ L < 0 ∧ θ ∈ Set.Ioo (1 : ℝ) (1 / (1 + L)) ∧
      (∃! xStar : Fin 2 → ℝ, xStar ∈ Function.fixedPoints T) ∧
      ∀ (xStar : Fin 2 → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin 2 → ℝ),
        (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
          (1 - θ * c) * Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
        Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar) := by
  intro A T η L c θ
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  let Lin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hLip : ∃ K, LipschitzWith K T := ⟨‖Lin‖₊, Lin.lipschitzWith⟩
  have hA_nonneg : A.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hMono : IsMonotoneSystem T := by
    rw [isMonotoneSystem_iff, isOrderPreserving_iff_ae_jacobianMatrix_nonneg hLip]
    exact Eventually.of_forall fun x ↦ by rw [jacobianMatrix_mulVec_const]; exact hA_nonneg
  have hSub : IsStrictlySubhomogeneous η c T := by
    rw [isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η (by norm_num) hLip]
    refine Eventually.of_forall fun x i ↦ ?_
    rw [jacobianMatrix_mulVec_const]
    fin_cases i <;> simp [A, η, c, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hneg_aff : (fun y ↦ -T y) = fun y ↦ (-A) *ᵥ y + 0 := by
    ext y i; simp [T, Matrix.neg_mulVec]
  have hL_eq : L = -1 / 2 := by
    change diagL (fun y ↦ -T y) = -1 / 2
    rw [hneg_aff, diagL_affine]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A] <;> norm_num
    · have h0 := Finset.le_sup' (fun j : Fin 2 ↦ (-A) j j) (Finset.mem_univ (0 : Fin 2))
      have hA00 : (-A) 0 0 = -1 / 2 := by simp [A]; norm_num
      linarith
  have hθ_Ioo : θ ∈ Set.Ioo (1 : ℝ) (1 / (1 + L)) := by rw [hL_eq]; norm_num [θ]
  obtain ⟨h_uniq, h_conv, _⟩ := cor_nonlin_bene_mono_part_b_of_monotone hη (by norm_num) hLip
    hMono hSub ⟨by linarith [hθ_Ioo.1], hθ_Ioo.2.le⟩
  exact ⟨hA01, hη, hMono, hSub, hL_eq, by linarith, hθ_Ioo, h_uniq, h_conv⟩

/-! ### 2. Forward-Step Method for Zero-Finding (Section 4) -/

/-- The forward-step operator $\mathsf{S}_{\theta \mathsf{F}}(x) = x - \theta \mathsf{F}(x)$ in
Eq. (30). -/
def forwardStepOp {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (F : E → E) (x : E) : E :=
  x - θ • F x

/-- Definitional expansion of `forwardStepOp`. -/
theorem forwardStepOp_def {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (F : E → E) :
    forwardStepOp θ F = fun x ↦ x - θ • F x := by rfl

/-- Pointwise evaluation of `forwardStepOp`. -/
@[simp, grind =]
theorem forwardStepOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (F : E → E)
    (x : E) : forwardStepOp θ F x = x - θ • F x := by rfl

/-- The forward-step operator $\mathsf{S}_{\theta \mathsf{F}}$ coincides with the Krasnoselskij
averaged operator $(\mathsf{I} - \mathsf{F})_\theta$. -/
theorem forwardStepOp_eq_krasnoselskiiAvg_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (F : E → E) :
    forwardStepOp θ F = krasnoselskiiAvg θ (fun x ↦ x - F x) := by
  ext x
  simp only [forwardStepOp_apply, krasnoselskiiAvg_apply, smul_sub, sub_smul, one_smul]
  abel

/-- For every $\theta \ne 0$, the fixed-point set of $\mathsf{S}_{\theta \mathsf{F}}$ coincides
with $\mathrm{zer}(\mathsf{F})$. -/
theorem fixedPoints_forwardStepOp_eq_zerSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {θ : ℝ} (hθ : θ ≠ 0) (F : E → E) :
    Function.fixedPoints (forwardStepOp θ F) = zerSet F := by
  rw [forwardStepOp_eq_krasnoselskiiAvg_sub, fixedPoints_krasnoselskiiAvg hθ,
    ← zerSet_eq_fixedPoints_sub]

/-- **Theorem 5**: let $\boldsymbol{\eta} \in \mathbb{R}^n_+$ (`[NeZero n]`)
and let $\mathsf{F} : \mathbb{R}^n \to \mathbb{R}^n$ be a Lipschitz operator with
$\mathrm{zer}(\mathsf{F}) \ne \emptyset$ that is $c$-strongly monotone with respect to
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ ($c \ge 0$). Setting $b^\star = \mathrm{bStar}\
\boldsymbol{\eta}\ 0\ (\mathsf{I} - \mathsf{F})$, we have $0 \le b^\star \le \max(0,
\mathrm{diagL}(\mathsf{F}) - 1)$, $b^\star$ is the least $b \ge 0$ satisfying $|(b + 1)I -
D\mathsf{F}(\boldsymbol{x})|\boldsymbol{\eta} \le (b + 1)\boldsymbol{\eta}$ almost everywhere,
and for every $\theta \in (0, 1 / (b^\star + 1))$ and every $\boldsymbol{x}(0) \in \mathbb{R}^n$,
the forward-step iteration $\mathsf{S}_{\theta \mathsf{F}}^k(\boldsymbol{x}(0))$ converges to a
zero $\bar{\boldsymbol{x}} \in \mathrm{zer}(\mathsf{F})$. -/
theorem thm_fsm {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η) {c : ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K F)
    (hzer : (zerSet F).Nonempty) (hF : IsWeightedInfStronglyMonotone η c F) :
    let bStar_val := bStar η 0 (fun y ↦ y - F y)
    0 ≤ bStar_val ∧ bStar_val ≤ max 0 (diagL F - 1) ∧
      IsLeast {b : ℝ | 0 ≤ b ∧ ∀ᵐ x ∂volume,
        absMajorant ((b + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - jacobianMatrix F x) *ᵥ η ≤
          (b + 1) • η} bStar_val ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (1 / (bStar_val + 1)) → ∀ (x₀ : Fin n → ℝ),
        ∃ xBar ∈ zerSet F,
          Tendsto (fun k ↦ (forwardStepOp θ F)^[k] x₀) atTop (nhds xBar) := by
  intro bStar_val
  obtain ⟨K, hK⟩ := hLip
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ y - F y
  have hLip_T : ∃ K', LipschitzWith K' T := ⟨1 + K, LipschitzWith.id.sub hK⟩
  have hfix_T : (Function.fixedPoints T).Nonempty := by rwa [← zerSet_eq_fixedPoints_sub F]
  have hF0 : IsWeightedInfStronglyMonotone η 0 (fun y ↦ y - T y) := by
    have heq : (fun y : Fin n → ℝ ↦ y - T y) = F := by ext y; simp [T]
    rw [heq]; exact (isWeightedInfMonotone_def η F).mp hF.isWeightedInfMonotone
  have h_ae_diag_T :
      ∀ᵐ x ∂volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ diagL F - 1 := by
    filter_upwards [hK.ae_differentiableAt, ae_jacobianMatrix_diag_le_diagL ⟨K, hK⟩] with
      x hx hdiag i
    have hid : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y) x := differentiableAt_id
    have hT_jac : jacobianMatrix T x = 1 - jacobianMatrix F x := by
      dsimp only [T]; rw [jacobianMatrix_sub hid hx, jacobianMatrix_fun_id]
    rw [hT_jac]; simp only [Matrix.sub_apply, Matrix.one_apply_eq]; linarith [hdiag i]
  have hLip_negT : ∃ K', LipschitzWith K' (fun y ↦ -T y) :=
    ⟨1 + K, LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_neg_neg]; exact (LipschitzWith.id.sub hK).dist_le_mul a b⟩
  have h_diagL_le : max 0 (diagL (fun y ↦ -T y)) ≤ max 0 (diagL F - 1) := by
    refine max_le_max_left 0 (diagL_le_of_ae hLip_negT ?_)
    filter_upwards [h_ae_diag_T] with x hx i; simpa [jacobianMatrix_neg] using hx i
  have hT_ewc : IsWeightedInfEnrichedWeaklyContractive η (max 0 (diagL F - 1)) 0 T :=
    thm_mono_ene_mpr_of_neZero hη hLip_T hF0 h_diagL_le
  obtain ⟨hb0, hb_le⟩ :=
    bStar_bounds_of_isWeightedInfEnrichedWeaklyContractive hη hLip_T h_ae_diag_T hT_ewc
  have h_least_ewc := bStar_isLeast hη hLip_T hT_ewc
  have h_set_eq : {b : ℝ | 0 ≤ b ∧ IsWeightedInfEnrichedWeaklyContractive η b 0 T} =
      {b : ℝ | 0 ≤ b ∧ ∀ᵐ x ∂volume,
        absMajorant ((b + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - jacobianMatrix F x) *ᵥ η ≤
          (b + 1) • η} := by
    ext b
    refine and_congr_right fun hb ↦ ?_
    rw [thm_inf_coenex hη hb ⟨le_rfl, by linarith⟩ hLip_T]
    refine eventually_congr ?_
    filter_upwards [hK.ae_differentiableAt] with x hx
    have hid : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y) x := differentiableAt_id
    have hT_jac : jacobianMatrix T x = 1 - jacobianMatrix F x := by
      dsimp only [T]; rw [jacobianMatrix_sub hid hx, jacobianMatrix_fun_id]
    have hjac : b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x =
        (b + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - jacobianMatrix F x := by
      rw [hT_jac]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hjac, show (b - 0 + 1 : ℝ) • η = (b + 1) • η by simp]
  refine ⟨hb0, hb_le, by rwa [← h_set_eq], fun {θ} hθ x₀ ↦ ?_⟩
  have hT_bStar := isWeightedInfEnrichedWeaklyContractive_bStar hη hLip_T hT_ewc
  obtain ⟨xBar, hxBar, h_tendsto⟩ := thm_nonlin_bene_part_a hη hT_bStar hfix_T hθ x₀
  exact ⟨xBar, by rwa [zerSet_eq_fixedPoints_sub F],
    by simpa only [forwardStepOp_eq_krasnoselskiiAvg_sub] using h_tendsto⟩

/-- Counterexample showing that in **Theorem 5**, the inequality
$b^\star \le \max(0, \mathrm{diagL}(\mathsf{F}) - 1)$ cannot be strengthened to the literal print
formula $b^\star \le \mathrm{diagL}(\mathsf{F}) - 1$ without $\max(0, \cdot)$: on $\mathbb{R}^1$
with $\mathsf{F}(x) = \frac{1}{2} x$ and $\eta_0 = 1$, $\mathsf{F}$ is Lipschitz and
$\frac{1}{2}$-strongly monotone with $\mathrm{zer}(\mathsf{F}) = \{0\}$ and $b^\star = 0$, yet
$\mathrm{diagL}(\mathsf{F}) - 1 = -1/2 < 0 = b^\star$. -/
theorem thm_fsm_diagL_max_zero_counterexample :
    let η : Fin 1 → ℝ := fun _ ↦ 1
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ (1 / 2 : ℝ) • x
    IsPositiveVec η ∧ (∃ K, LipschitzWith K F) ∧ zerSet F = {0} ∧
      IsWeightedInfStronglyMonotone η (1 / 2) F ∧
      diagL F - 1 = -1 / 2 ∧ bStar η 0 (fun y ↦ y - F y) = 0 ∧
      diagL F - 1 < bStar η 0 (fun y ↦ y - F y) := by
  intro η F
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun _ ↦ zero_lt_one
  have hLip : ∃ K, LipschitzWith K F := by
    refine ⟨1 / 2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num
  have hzer : zerSet F = {0} := by
    ext x; simp only [mem_zerSet_iff, F, smul_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.resolve_left (by norm_num), fun h ↦ Or.inr h⟩
  have hMono : IsWeightedInfStronglyMonotone η (1 / 2) F := by
    rw [isWeightedInfStronglyMonotone_def]
    refine ⟨by norm_num, fun x y i hi ↦ ?_⟩
    fin_cases i; rw [← hi]
    simp only [F, η, Pi.smul_apply, smul_eq_mul, div_one, one_pow, sq_abs]
    ring_nf; exact le_rfl
  have hdiag : diagL F - 1 = -1 / 2 := by
    let M : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hF_aff : F = fun x ↦ M *ᵥ x + 0 := by
      ext x i; fin_cases i; simp [F, M, mulVec, dotProduct]
    have hdiag_F : diagL F = 1 / 2 := by
      rw [hF_aff, diagL_affine]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i; simp [M]
      · have h0 := Finset.le_sup' (fun j : Fin 1 ↦ M j j) (Finset.mem_univ (0 : Fin 1))
        simp [M] at h0 ⊢
    linarith
  have hbStar : bStar η 0 (fun y ↦ y - F y) = 0 := by
    let T : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y ↦ y - F y
    have h0_ewc : IsWeightedInfEnrichedWeaklyContractive η 0 0 T := by
      rw [isWeightedInfEnrichedWeaklyContractive_def]
      refine ⟨le_refl 0, ⟨le_refl 0, by norm_num⟩, fun x y ↦ ?_⟩
      have hsub : (0 : ℝ) • (x - y) + (T x - T y) = (1 / 2 : ℝ) • (x - y) := by
        ext i; simp [T, F]; ring
      rw [hsub, Matrix.weightedInfNorm_smul, abs_of_nonneg (by norm_num), sub_zero, zero_add,
        one_mul]
      linarith [Matrix.weightedInfNorm_nonneg η (x - y)]
    rw [bStar_def]
    exact le_antisymm (csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨le_refl 0, h0_ewc⟩)
      (le_csInf ⟨0, ⟨le_refl 0, h0_ewc⟩⟩ fun _ hb ↦ hb.1)
  exact ⟨hη, hLip, hzer, hMono, hdiag, hbStar, by linarith⟩

/-- Coupled `Fin 2` non-vacuity witness for **Theorem 5** (`thm_fsm`) on
$\mathsf{F}(\boldsymbol{x}) = M\boldsymbol{x} - \mathbf{1}_2$ with
$M = \bigl[\begin{smallmatrix} 2 & -1/4 \\ 0 & 2 \end{smallmatrix}\bigr]$ and
$\boldsymbol{\eta} = (1, 1)$, where $b^\star = 1/8 < 1 = \max(0, \mathrm{diagL}(\mathsf{F}) - 1)$
strictly enlarges the admissible step-size range $(0, 8/9)$ beyond $(0, 1/2)$. -/
theorem thm_fsm_nonvacuous_fin_two :
    let η : Fin 2 → ℝ := ![1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1 / 4], ![0, 2]]
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ M *ᵥ x - ![1, 1]
    M 0 1 ≠ 0 ∧ IsPositiveVec η ∧ (∃ K, LipschitzWith K F) ∧ (zerSet F).Nonempty ∧
      IsWeightedInfStronglyMonotone η (7 / 4) F ∧
      diagL F = 2 ∧ bStar η 0 (fun y ↦ y - F y) = 1 / 8 ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (8 / 9) → ∀ (x₀ : Fin 2 → ℝ),
        ∃ xBar ∈ zerSet F,
          Tendsto (fun k ↦ (forwardStepOp θ F)^[k] x₀) atTop (nhds xBar) := by
  intro η M F
  have hM01 : M 0 1 ≠ 0 := by simp [M]
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  let Lin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hLip : ∃ K, LipschitzWith K F := by
    refine ⟨‖Lin‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hdiff : F x - F y = Lin x - Lin y := by
      change (M *ᵥ x - ![1, 1]) - (M *ᵥ y - ![1, 1]) = M *ᵥ x - M *ᵥ y; abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, ← dist_eq_norm, ← dist_eq_norm]
    exact Lin.lipschitzWith.dist_le_mul x y
  have hzer : (zerSet F).Nonempty := by
    refine ⟨![9 / 16, 1 / 2], ?_⟩
    rw [mem_zerSet_iff]; ext i
    (fin_cases i <;> simp [F, M, dotProduct, Fin.sum_univ_two]); norm_num
  have hF_aff : F = fun x ↦ M *ᵥ x + (-![1, 1]) := by
    funext x; dsimp only [F]; rw [sub_eq_add_neg]
  have hMono : IsWeightedInfStronglyMonotone η (7 / 4) F := by
    rw [isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant hη (by norm_num) hLip]
    refine Eventually.of_forall fun x i ↦ ?_
    rw [hF_aff, jacobianMatrix_affine]
    fin_cases i <;>
      simp [M, η, mulVec, dotProduct, Fin.sum_univ_two, metzlerMajorant_apply] <;> norm_num
  have hdiag : diagL F = 2 := by
    rw [hF_aff, diagL_affine]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [M]
    · have h0 := Finset.le_sup' (fun j : Fin 2 ↦ M j j) (Finset.mem_univ (0 : Fin 2))
      simp [M] at h0 ⊢
  obtain ⟨_, _, h_least, h_conv⟩ := thm_fsm hη hLip hzer hMono
  have h_lb : ∀ b : ℝ,
      (absMajorant ((b + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) *ᵥ η) 0 ≤ (b + 1) * η 0 →
      1 / 8 ≤ b := by
    intro b hb
    simp only [mulVec, dotProduct, absMajorant_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, M, η, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    norm_num at hb; linarith [neg_le_abs (b + 1 - 2)]
  have hb_eq : bStar η 0 (fun y ↦ y - F y) = 1 / 8 := by
    refine le_antisymm (h_least.2 ⟨by norm_num, Eventually.of_forall fun x i ↦ ?_⟩) ?_
    · rw [hF_aff, jacobianMatrix_affine]
      fin_cases i <;>
        simp [M, η, mulVec, dotProduct, Fin.sum_univ_two, absMajorant_apply] <;> norm_num
    · obtain ⟨_, h_ae⟩ := h_least.1; obtain ⟨x, hx⟩ := h_ae.exists
      have hx0 := hx 0; rw [hF_aff, jacobianMatrix_affine] at hx0; exact h_lb _ hx0
  refine ⟨hM01, hη, hLip, hzer, hMono, hdiag, hb_eq, fun {θ} hθ x₀ ↦ ?_⟩
  exact h_conv (by rw [hb_eq]; norm_num at hθ ⊢; exact hθ) x₀

/-! ### 3. Section 4.A: Affine Operators -/

/-- For a constant square matrix $M \in \mathbb{R}^{n \times n}$ (`[NeZero n]`), the essential
diagonal bound $\mathrm{diagL}(\boldsymbol{x} \mapsto M\boldsymbol{x})$ equals $\max_i M_{ii}$. -/
theorem diagL_mulVec_const {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    diagL (fun x ↦ M *ᵥ x) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ M i i) := by
  have h_eq : (fun x ↦ M *ᵥ x) = fun x ↦ M *ᵥ x + 0 := by ext x; simp
  rw [h_eq, diagL_affine]

/-- **Section 4.A Example** (Eq. (32)): for the $4 \times 4$ matrix $A$ in Eq.
(32) and $\boldsymbol{b} = \mathbf{1}_4$, setting $\mathsf{T}(\boldsymbol{x}) = A\boldsymbol{x}
+ \boldsymbol{b}$ yields $\mathrm{diagL}(-\mathsf{T}) = 107 / 100$ and
$\mathrm{diagL}(\mathsf{I} - \mathsf{T}) = 207 / 100$; with $\boldsymbol{\eta} = \mathbf{1}_4$,
$\mathsf{T}$ is $(55 / 100, 0)$- and $(695 / 1000, 29 / 100)$-enriched weakly contractive, admits a
unique fixed point $\boldsymbol{x}^\star$, and converges under Krasnoselskij iteration at $\theta =
1 / (695 / 1000 + 1)$ with linear contraction factor at most $83 / 100$. -/
theorem sec_aff_example :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of
        ![![-107 / 100, -17 / 100, -53 / 100, -33 / 100],
          ![7 / 100, 42 / 100, -7 / 100, 15 / 100],
          ![-13 / 100, -10 / 100, -6 / 100, -30 / 100],
          ![4 / 100, 5 / 100, -21 / 100, 40 / 100]]
    let bVec : Fin 4 → ℝ := fun _ ↦ 1
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x ↦ A *ᵥ x + bVec
    let η : Fin 4 → ℝ := fun _ ↦ 1
    let θ : ℝ := 1 / (695 / 1000 + 1)
    diagL (-T) = 107 / 100 ∧
      diagL (id - T) = 207 / 100 ∧
      IsWeightedInfEnrichedWeaklyContractive η (55 / 100) 0 T ∧
      IsWeightedInfEnrichedWeaklyContractive η (695 / 1000) (29 / 100) T ∧
      (∃! xStar : Fin 4 → ℝ, xStar ∈ Function.fixedPoints T) ∧
      (1 - θ * (29 / 100) ≤ 83 / 100) ∧
      ∀ (xStar : Fin 4 → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin 4 → ℝ),
        (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
          (1 - θ * (29 / 100)) *
            Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
        Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar) := by
  intro A bVec T η θ
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun _ ↦ zero_lt_one
  let Lin : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hLip : ∃ K, LipschitzWith K T := by
    refine ⟨‖Lin‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hdiff : T x - T y = Lin x - Lin y := by
      change (A *ᵥ x + bVec) - (A *ᵥ y + bVec) = A *ᵥ x - A *ᵥ y; abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, ← dist_eq_norm, ← dist_eq_norm]
    exact Lin.lipschitzWith.dist_le_mul x y
  have hDiff : Differentiable ℝ T := fun x ↦
    ((Lin.hasFDerivAt (x := x)).add_const bVec).differentiableAt
  have h_diag1 : diagL (-T) = 107 / 100 := by
    have hneg_aff : -T = fun y ↦ (-A) *ᵥ y + (-bVec) := by
      ext y i; simp [T, Matrix.neg_mulVec]; ring
    rw [hneg_aff, diagL_affine]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A] <;> norm_num
    · have h0 := Finset.le_sup' (fun j : Fin 4 ↦ (-A) j j) (Finset.mem_univ (0 : Fin 4))
      have hA00 : (-A) 0 0 = 107 / 100 := by simp [A]; norm_num
      linarith
  have h_diag2 : diagL (id - T) = 207 / 100 := by
    have hsub_aff : id - T = fun y ↦ (1 - A) *ᵥ y + (-bVec) := by
      ext y; simp [T, Matrix.sub_mulVec]; abel
    rw [hsub_aff, diagL_affine]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A] <;> norm_num
    · have h0 := Finset.le_sup' (fun j : Fin 4 ↦ ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) j j)
        (Finset.mem_univ (0 : Fin 4))
      have hA00 : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - A) 0 0 = 207 / 100 := by simp [A]; norm_num
      linarith
  have h_ewc1 : IsWeightedInfEnrichedWeaklyContractive η (55 / 100) 0 T := by
    rw [thm_inf_coenex_of_differentiable hη (by norm_num) ⟨by norm_num, by norm_num⟩ hLip hDiff]
    intro x i; dsimp only [T]; rw [jacobianMatrix_affine]
    fin_cases i <;>
      simp [mulVec, dotProduct, absMajorant_apply, Fin.sum_univ_four, η, A] <;> norm_num
  have h_ewc2 : IsWeightedInfEnrichedWeaklyContractive η (695 / 1000) (29 / 100) T := by
    rw [thm_inf_coenex_of_differentiable hη (by norm_num) ⟨by norm_num, by norm_num⟩ hLip hDiff]
    intro x i; dsimp only [T]; rw [jacobianMatrix_affine]
    fin_cases i <;>
      simp [mulVec, dotProduct, absMajorant_apply, Fin.sum_univ_four, η, A] <;> norm_num
  obtain ⟨h_uniq, h_conv⟩ :=
    thm_nonlin_bene_part_b hη h_ewc2 (by norm_num) (θ := θ) ⟨by norm_num [θ], le_rfl⟩
  exact ⟨h_diag1, h_diag2, h_ewc1, h_ewc2, h_uniq, by norm_num [θ], h_conv⟩

/-! ### 4. Section 4.B: Nonlinear Diagonal Operators -/

/-- **Assumption 1**: a nonlinear diagonal operator
$\Phi(\boldsymbol{x}) = [\phi_1(x_1), \dots, \phi_n(x_n)]^\top$ satisfies the $[d_1, d_2]$
slope-sector condition if $d_1 \le d_2$ and every component $\phi_i : \mathbb{R} \to \mathbb{R}$
has difference quotients $(\phi_i(s) - \phi_i(t)) / (s - t) \in [d_1, d_2]$ for all $s \ne t$. -/
def IsNonlinearDiagonalSector {n : Type*} (d₁ d₂ : ℝ) (Φ : (n → ℝ) → (n → ℝ)) : Prop :=
  d₁ ≤ d₂ ∧ ∃ φ : n → ℝ → ℝ, (∀ x i, Φ x i = φ i (x i)) ∧
    ∀ i (s t : ℝ), s ≠ t → (φ i s - φ i t) / (s - t) ∈ Set.Icc d₁ d₂

/-- Definitional expansion of `IsNonlinearDiagonalSector`. -/
theorem isNonlinearDiagonalSector_def {n : Type*} (d₁ d₂ : ℝ) (Φ : (n → ℝ) → (n → ℝ)) :
    IsNonlinearDiagonalSector d₁ d₂ Φ ↔
      d₁ ≤ d₂ ∧ ∃ φ : n → ℝ → ℝ, (∀ x i, Φ x i = φ i (x i)) ∧
        ∀ i (s t : ℝ), s ≠ t → (φ i s - φ i t) / (s - t) ∈ Set.Icc d₁ d₂ := Iff.rfl

/-- Equivalence expansion of `IsNonlinearDiagonalSector`. -/
theorem isNonlinearDiagonalSector_iff {n : Type*} {d₁ d₂ : ℝ} {Φ : (n → ℝ) → (n → ℝ)} :
    IsNonlinearDiagonalSector d₁ d₂ Φ ↔
      d₁ ≤ d₂ ∧ ∃ φ : n → ℝ → ℝ, (∀ x i, Φ x i = φ i (x i)) ∧
        ∀ i (s t : ℝ), s ≠ t → (φ i s - φ i t) / (s - t) ∈ Set.Icc d₁ d₂ := Iff.rfl

/-- The Leaky ReLU activation function $\mathrm{LReLU}(x, \alpha) = \max(\alpha x, x)$. -/
def leakyRelu (α x : ℝ) : ℝ := max (α * x) x

/-- Definitional expansion of `leakyRelu`. -/
theorem leakyRelu_def (α x : ℝ) : leakyRelu α x = max (α * x) x := by rfl

/-- Pointwise evaluation of `leakyRelu`. -/
@[simp, grind =]
theorem leakyRelu_apply (α x : ℝ) : leakyRelu α x = max (α * x) x := by rfl

/-- For $\alpha \le 1$ and $x \ge 0$, $\mathrm{LReLU}(x, \alpha) = x$. -/
theorem leakyRelu_of_nonneg {α x : ℝ} (hα : α ≤ 1) (hx : 0 ≤ x) : leakyRelu α x = x := by
  rw [leakyRelu_apply, max_eq_right]; nlinarith

/-- For $\alpha \le 1$ and $x \le 0$, $\mathrm{LReLU}(x, \alpha) = \alpha x$. -/
theorem leakyRelu_of_nonpos {α x : ℝ} (hα : α ≤ 1) (hx : x ≤ 0) : leakyRelu α x = α * x := by
  rw [leakyRelu_apply, max_eq_left]; nlinarith

/-- Coordinatewise Leaky ReLU with parameter $\alpha \in [0, 1]$ satisfies Assumption 1
(`IsNonlinearDiagonalSector`) with sector bounds $d_1 = \alpha$ and $d_2 = 1$. -/
theorem isNonlinearDiagonalSector_leakyRelu {n : Type*} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsNonlinearDiagonalSector α 1 (fun x : n → ℝ ↦ fun i ↦ leakyRelu α (x i)) := by
  refine (isNonlinearDiagonalSector_def _ _ _).mpr
    ⟨hα.2, fun _ s ↦ leakyRelu α s, fun _ _ ↦ rfl, fun _ s t hst ↦ ?_⟩
  have h_quot : ∀ u v : ℝ, v < u → (leakyRelu α u - leakyRelu α v) / (u - v) ∈ Set.Icc α 1 := by
    intro u v hvu
    have huv : 0 < u - v := sub_pos.mpr hvu
    by_cases hu : 0 ≤ u
    · rw [leakyRelu_of_nonneg hα.2 hu]
      by_cases hv : 0 ≤ v
      · rw [leakyRelu_of_nonneg hα.2 hv, div_self huv.ne']; exact ⟨hα.2, le_refl 1⟩
      · push Not at hv
        rw [leakyRelu_of_nonpos hα.2 hv.le]
        refine ⟨(le_div_iff₀ huv).mpr ?_, (div_le_iff₀ huv).mpr ?_⟩ <;> nlinarith [hα.2]
    · push Not at hu
      have hv : v ≤ 0 := by linarith
      rw [leakyRelu_of_nonpos hα.2 hu.le, leakyRelu_of_nonpos hα.2 hv]
      have h_eq : (α * u - α * v) / (u - v) = α := by
        have : α * u - α * v = α * (u - v) := by ring
        rw [this, mul_div_cancel_right₀ α huv.ne']
      rw [h_eq]; exact ⟨le_refl α, hα.2⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact h_quot s t hlt
  · exact absurd rfl hst
  · have h_symm :
        (leakyRelu α s - leakyRelu α t) / (s - t) = (leakyRelu α t - leakyRelu α s) / (t - s) := by
      rw [← neg_sub t s, ← neg_sub (leakyRelu α t) (leakyRelu α s), neg_div_neg_eq]
    rw [h_symm]; exact h_quot t s hgt

/-- **Section 4.B Sufficient Condition** (Eq. (34)): if $\Phi$ is a nonlinear diagonal operator
satisfying `IsNonlinearDiagonalSector d₁ d₂ Φ`, $\boldsymbol{\eta} \in \mathbb{R}^n_+$, $b \ge
0$, $c \in [0, b + 1]$, and both $|b I + d_1 A|\boldsymbol{\eta} \le (b - c + 1)\boldsymbol{\eta}$
and $|b I + d_2 A|\boldsymbol{\eta} \le (b - c + 1)\boldsymbol{\eta}$ hold, then the composition
$\boldsymbol{x} \mapsto \Phi(A\boldsymbol{x} + \boldsymbol{v})$ is $(b, c)$-enriched weakly
contractive with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem isWeightedInfEnrichedWeaklyContractive_comp_affine_of_sector
    {n : Type*} [Fintype n] [DecidableEq n] {d₁ d₂ : ℝ} {Φ : (n → ℝ) → (n → ℝ)}
    (hΦ : IsNonlinearDiagonalSector d₁ d₂ Φ) {η : n → ℝ} (hη : IsPositiveVec η)
    {b c : ℝ} (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1))
    (A : Matrix n n ℝ) (v : n → ℝ)
    (h1 : absMajorant (b • (1 : Matrix n n ℝ) + d₁ • A) *ᵥ η ≤ (b - c + 1) • η)
    (h2 : absMajorant (b • (1 : Matrix n n ℝ) + d₂ • A) *ᵥ η ≤ (b - c + 1) • η) :
    IsWeightedInfEnrichedWeaklyContractive η b c (fun x ↦ Φ (A *ᵥ x + v)) := by
  rcases (isNonlinearDiagonalSector_def d₁ d₂ Φ).mp hΦ with ⟨hd, φ, hΦ_eq, hΦ_sec⟩
  have hbc : 0 ≤ b - c + 1 := by linarith [hc.2]
  rw [isWeightedInfEnrichedWeaklyContractive_def]
  refine ⟨hb, hc, fun x y ↦ ?_⟩
  set r : ℝ := Matrix.weightedInfNorm η (x - y)
  have hr_nonneg : 0 ≤ r := Matrix.weightedInfNorm_nonneg η (x - y)
  have hxy_le : ∀ j : n, |x j - y j| ≤ r * η j := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y)
  rw [weightedInfNorm_le_iff_mul hη (mul_nonneg hbc hr_nonneg)]
  intro i
  set s : ℝ := (A *ᵥ x + v) i
  set t : ℝ := (A *ᵥ y + v) i
  have hst_eq : s - t = (A *ᵥ (x - y)) i := by
    simp only [s, t, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]; ring
  let δ : ℝ := if s = t then d₁ else (φ i s - φ i t) / (s - t)
  have hδ_mem : δ ∈ Set.Icc d₁ d₂ := by
    dsimp only [δ]; split_ifs with hst
    · exact ⟨le_refl d₁, hd⟩
    · exact hΦ_sec i s t hst
  have hφ_diff : φ i s - φ i t = δ * (A *ᵥ (x - y)) i := by
    rw [← hst_eq]; dsimp only [δ]; split_ifs with hst
    · rw [hst, sub_self, sub_self, mul_zero]
    · exact (div_mul_cancel₀ (φ i s - φ i t) (sub_ne_zero.mpr hst)).symm
  let g : ℝ → ℝ := fun q ↦ b * (x i - y i) + q * (A *ᵥ (x - y)) i
  have hg_eval : b * (x i - y i) + (Φ (A *ᵥ x + v) i - Φ (A *ᵥ y + v) i) = g δ := by
    rw [hΦ_eq (A *ᵥ x + v) i, hΦ_eq (A *ᵥ y + v) i]
    change b * (x i - y i) + (φ i s - φ i t) = g δ
    rw [hφ_diff]
  have hg_bound : ∀ q : ℝ, |g q| ≤ r * (absMajorant (b • (1 : Matrix n n ℝ) + q • A) *ᵥ η) i := by
    intro q
    have hg_mat : g q = ((b • (1 : Matrix n n ℝ) + q • A) *ᵥ (x - y)) i := by
      dsimp only [g]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hg_mat]
    calc |((b • (1 : Matrix n n ℝ) + q • A) *ᵥ (x - y)) i|
        = |∑ j : n, (b • (1 : Matrix n n ℝ) + q • A) i j * (x j - y j)| := rfl
      _ ≤ ∑ j : n, |(b • (1 : Matrix n n ℝ) + q • A) i j * (x j - y j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : n, absMajorant (b • (1 : Matrix n n ℝ) + q • A) i j * (r * η j) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, absMajorant_apply]
            exact mul_le_mul_of_nonneg_left (hxy_le j) (abs_nonneg _)
      _ = r * (absMajorant (b • (1 : Matrix n n ℝ) + q • A) *ᵥ η) i := by
          simp only [mulVec, dotProduct, absMajorant_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgd1 : |g d₁| ≤ (b - c + 1) * r * η i := by
    have hmul := mul_le_mul_of_nonneg_left (h1 i) hr_nonneg
    dsimp only [Pi.smul_apply, smul_eq_mul] at hmul; linarith [hg_bound d₁]
  have hgd2 : |g d₂| ≤ (b - c + 1) * r * η i := by
    have hmul := mul_le_mul_of_nonneg_left (h2 i) hr_nonneg
    dsimp only [Pi.smul_apply, smul_eq_mul] at hmul; linarith [hg_bound d₂]
  have hgδ_abs : |g δ| ≤ max |g d₁| |g d₂| := by
    rcases le_total 0 ((A *ᵥ (x - y)) i) with hpos | hneg
    · have hlo : g d₁ ≤ g δ := add_le_add_right (mul_le_mul_of_nonneg_right hδ_mem.1 hpos) _
      have hhi : g δ ≤ g d₂ := add_le_add_right (mul_le_mul_of_nonneg_right hδ_mem.2 hpos) _
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (g d₁), neg_le_neg (le_max_left |g d₁| |g d₂|)],
        by linarith [le_abs_self (g d₂), le_max_right |g d₁| |g d₂|]⟩
    · have hlo : g d₂ ≤ g δ := add_le_add_right (mul_le_mul_of_nonpos_right hδ_mem.2 hneg) _
      have hhi : g δ ≤ g d₁ := add_le_add_right (mul_le_mul_of_nonpos_right hδ_mem.1 hneg) _
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (g d₂), neg_le_neg (le_max_right |g d₁| |g d₂|)],
        by linarith [le_abs_self (g d₁), le_max_left |g d₁| |g d₂|]⟩
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, smul_eq_mul, hg_eval]
  exact hgδ_abs.trans (max_le hgd1 hgd2)

private theorem sec_dnl_ewc_aux
    {A : Matrix (Fin 5) (Fin 5) ℝ} {η : Fin 5 → ℝ}
    (hA : A = (1 / 2 : ℝ) • Matrix.of
      ![![278 / 1000, 111 / 1000, -280 / 1000, -134 / 1000, -98 / 1000],
        ![-189 / 1000, -739 / 1000, -207 / 1000, -105 / 1000, -66 / 1000],
        ![-408 / 1000, -355 / 1000, -203 / 1000, 301 / 1000, 39 / 1000],
        ![252 / 1000, 246 / 1000, -225 / 1000, -537 / 1000, -46 / 1000],
        ![144 / 1000, 253 / 1000, 288 / 1000, 225 / 1000, -395 / 1000]])
    (hη_eq : η = ![2673 / 1000, 1181 / 1000, 2215 / 1000, 1261 / 1000, 1498 / 1000])
    (hη : IsPositiveVec η) {Φ : (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    (hΦ : IsNonlinearDiagonalSector (1 / 10) 1 Φ) (v : Fin 5 → ℝ) :
    IsWeightedInfEnrichedWeaklyContractive η (537 / 1000) (324 / 1000)
      (fun x ↦ Φ (A *ᵥ x + v)) := by
  subst hA; subst hη_eq
  refine isWeightedInfEnrichedWeaklyContractive_comp_affine_of_sector hΦ hη (by norm_num)
    ⟨by norm_num, by norm_num⟩ _ v ?_ ?_ <;>
  · intro i; fin_cases i <;>
      simp [mulVec, dotProduct, absMajorant_apply, Fin.sum_univ_five] <;> norm_num

/-- **Section 4.B Example** (Eq. (35)): for the $5 \times 5$ weight matrix $A$ in Eq. (35),
positive weight vector $\boldsymbol{\eta} = [2.673, 1.181, 2.215, 1.261, 1.498]^\top$, $b =
537 / 1000$, $c = 324 / 1000$, and any nonlinear diagonal operator $\Phi$ in the $[1/10, 1]$
slope sector (including coordinatewise Leaky ReLU with $\alpha = 1/10$), the operator
$\boldsymbol{x} \mapsto \Phi(A\boldsymbol{x} + \boldsymbol{v})$ is $(b, c)$-enriched weakly
contractive with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$, admits a unique fixed
point $\boldsymbol{x}^\star$, and converges under Krasnoselskij iteration for all $\theta \in (0,
1 / (b + 1)]$. -/
theorem sec_dnl_example :
    let A : Matrix (Fin 5) (Fin 5) ℝ :=
      (1 / 2 : ℝ) • Matrix.of
        ![![278 / 1000, 111 / 1000, -280 / 1000, -134 / 1000, -98 / 1000],
          ![-189 / 1000, -739 / 1000, -207 / 1000, -105 / 1000, -66 / 1000],
          ![-408 / 1000, -355 / 1000, -203 / 1000, 301 / 1000, 39 / 1000],
          ![252 / 1000, 246 / 1000, -225 / 1000, -537 / 1000, -46 / 1000],
          ![144 / 1000, 253 / 1000, 288 / 1000, 225 / 1000, -395 / 1000]]
    let η : Fin 5 → ℝ :=
      ![2673 / 1000, 1181 / 1000, 2215 / 1000, 1261 / 1000, 1498 / 1000]
    let leakyΦ : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun x i ↦ leakyRelu (1 / 10) (x i)
    IsPositiveVec η ∧
      (∀ {Φ : (Fin 5 → ℝ) → (Fin 5 → ℝ)}, IsNonlinearDiagonalSector (1 / 10) 1 Φ →
        ∀ v : Fin 5 → ℝ,
          let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun x ↦ Φ (A *ᵥ x + v)
          IsWeightedInfEnrichedWeaklyContractive η (537 / 1000) (324 / 1000) T ∧
          (∃! xStar : Fin 5 → ℝ, xStar ∈ Function.fixedPoints T) ∧
          ∀ {θ : ℝ}, θ ∈ Set.Ioc (0 : ℝ) (1 / (537 / 1000 + 1)) →
            ∀ (xStar : Fin 5 → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin 5 → ℝ),
              (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
                (1 - θ * (324 / 1000)) *
                  Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
              Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar)) ∧
      IsNonlinearDiagonalSector (1 / 10) 1 leakyΦ ∧
      (∀ v : Fin 5 → ℝ,
        let T : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun x ↦ leakyΦ (A *ᵥ x + v)
        IsWeightedInfEnrichedWeaklyContractive η (537 / 1000) (324 / 1000) T ∧
        (∃! xStar : Fin 5 → ℝ, xStar ∈ Function.fixedPoints T) ∧
        ∀ {θ : ℝ}, θ ∈ Set.Ioc (0 : ℝ) (1 / (537 / 1000 + 1)) →
          ∀ (xStar : Fin 5 → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin 5 → ℝ),
            (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
              (1 - θ * (324 / 1000)) *
                Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
            Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar)) := by
  intro A η leakyΦ
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  have h_leaky : IsNonlinearDiagonalSector (1 / 10) 1 leakyΦ :=
    isNonlinearDiagonalSector_leakyRelu ⟨by norm_num, by norm_num⟩
  refine ⟨hη, fun {Φ} hΦ v ↦ ?_, h_leaky, fun v ↦ ?_⟩
  · have hEWC := sec_dnl_ewc_aux rfl rfl hη hΦ v
    obtain ⟨h_uniq, _⟩ := thm_nonlin_bene_part_b hη hEWC (by norm_num)
      (θ := 1 / (537 / 1000 + 1)) ⟨by norm_num, le_rfl⟩
    exact ⟨hEWC, h_uniq, fun hθ ↦ (thm_nonlin_bene_part_b hη hEWC (by norm_num) hθ).2⟩
  · have hEWC := sec_dnl_ewc_aux rfl rfl hη h_leaky v
    obtain ⟨h_uniq, _⟩ := thm_nonlin_bene_part_b hη hEWC (by norm_num)
      (θ := 1 / (537 / 1000 + 1)) ⟨by norm_num, le_rfl⟩
    exact ⟨hEWC, h_uniq, fun hθ ↦ (thm_nonlin_bene_part_b hη hEWC (by norm_num) hθ).2⟩

end Papers.arxiv_2506_17990
