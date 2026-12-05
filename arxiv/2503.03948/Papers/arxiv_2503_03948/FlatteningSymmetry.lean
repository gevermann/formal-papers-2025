module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.LoewnerGapBounds
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral Flattening Symmetry, Resolvent Integral Representation, and Commutator Bounds

This module formalizes $\rho$-invariance of the continuous functional calculus and real powers
$Q^r$, the spectral flattening path $(X_t, Y_t, H_t)$ preserving $C_2\mathcal{T}$ symmetry,
the resolvent integral representation of $Q^{-s}$, and the basic commutator norm bound
$\lVert [Q^{-s}, M] \rVert \le c^{-s-1} \lVert [Q, M] \rVert$ from Supplementary Section SI.F
(Eqs. L1109–L1131) of Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile Topology
Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Eqs. (L1109–L1122): `IsRealInvolutiveUnitary.l2_opNorm_rhoInvolution`,
  `IsRealInvolutiveUnitary.continuous_rhoInvolution`,
  `IsRealInvolutiveUnitary.rhoInvolution_cfc_of_continuousOn`,
  `IsRealInvolutiveUnitary.rhoInvolution_rpow`,
  `IsRealInvolutiveUnitary.rhoInvolution_rpow_of_posSemidef`, `spectralFlattenTriple`,
  `continuous_spectralFlattenTriple`, `spectralFlattenTriple_zero`,
  `isC2TSymmetricTriple_spectralFlattenTriple`.
* Eqs. (L1123–L1131): `quadraticOperator_commutator_X`, `quadraticOperator_commutator_Y`,
  `quadraticOperator_commutator_H`, `rpow_neg_eq_integral_resolvent`,
  `l2_opNorm_rpow_neg_commutator_le`.
-/

namespace Papers.arxiv_2503_03948

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

public section

/-! ### Continuity and $\rho$-invariance of `cfc` and $Q^{-t/4}$ -/

private lemma l2_opNorm_transpose_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    ‖Mᵀ‖ ≤ ‖M‖ := by
  set T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Mᵀ
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg M) fun x ↦ ?_
  let xbar : EuclideanSpace ℂ n := WithLp.toLp 2 (star x.ofLp)
  have hxbar_norm : ‖xbar‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [xbar, EuclideanSpace.norm_sq_eq]
  have hT_eq : ‖T x‖ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Mᴴ xbar‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstar : (Mᵀ *ᵥ x.ofLp) i = star ((Mᴴ *ᵥ xbar.ofLp) i) := by
      simp [xbar, Matrix.mulVec, dotProduct]
    rw [hstar, norm_star]
  rw [hT_eq]
  calc
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Mᴴ xbar‖
        ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Mᴴ‖ * ‖xbar‖ :=
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Mᴴ).le_opNorm xbar
    _ = ‖M‖ * ‖x‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose, hxbar_norm]

/-- The $\rho$-involution $M \mapsto C_2 M^\top C_2$ is an isometry for the `L2Operator` norm. -/
theorem IsRealInvolutiveUnitary.l2_opNorm_rhoInvolution {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (M : Matrix n n ℂ) :
    ‖rhoInvolution C₂ M‖ = ‖M‖ := by
  have hC₂_unit : C₂ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact ((isRealInvolutiveUnitary_iff C₂).mp hC₂).2.1
  have hC₂_conj : C₂ᴴ = C₂ := hC₂.isHermitian.eq
  have hnorm_trans : ‖Mᵀ‖ = ‖M‖ := by
    refine le_antisymm (l2_opNorm_transpose_le M) ?_
    simpa [Matrix.transpose_transpose] using l2_opNorm_transpose_le Mᵀ
  have hlhs : ‖rhoInvolution C₂ M‖ = ‖C₂ * Mᵀ * C₂ᴴ‖ := by
    rw [rhoInvolution_def, hC₂_conj]
  rw [hlhs, l2_opNorm_unitary_conj hC₂_unit, hnorm_trans]

/-- The $\rho$-involution $M \mapsto C_2 M^\top C_2$ is continuous on `Matrix n n ℂ`. -/
theorem IsRealInvolutiveUnitary.continuous_rhoInvolution {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) :
    Continuous (rhoInvolution C₂) := by
  have hisom : Isometry (rhoInvolution C₂) := by
    refine AddMonoidHomClass.isometry_of_norm
      ({ toFun := rhoInvolution C₂
         map_zero' := rhoInvolution_zero C₂
         map_add' := rhoInvolution_add C₂ } : Matrix n n ℂ →+ Matrix n n ℂ)
      hC₂.l2_opNorm_rhoInvolution
  exact hisom.continuous

/-- Via Weierstrass polynomial approximation on $[a, b] \supseteq \mathrm{spec}(Q)$, the
continuous functional calculus preserves $\rho$-invariance: $(f(Q))^\rho = f(Q)$. -/
theorem IsRealInvolutiveUnitary.rhoInvolution_cfc_of_continuousOn {n : Type*} [Fintype n]
    [DecidableEq n] {C₂ Q : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (hQ : Q.IsHermitian) (hQrho : rhoInvolution C₂ Q = Q)
    {a b : ℝ} (hspec : spectrum ℝ Q ⊆ Set.Icc a b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    rhoInvolution C₂ (cfc f Q) = cfc f Q := by
  have hnorm_lt : ∀ ε : ℝ, 0 < ε → ‖rhoInvolution C₂ (cfc f Q) - cfc f Q‖ < ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / 3) (by linarith)
    have hp_cont : ContinuousOn (fun x : ℝ ↦ p.eval x) (spectrum ℝ Q) := p.continuous.continuousOn
    have hf_cont : ContinuousOn f (spectrum ℝ Q) := hf.mono hspec
    have hsub_eq : cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q =
        cfc (fun x : ℝ ↦ p.eval x - f x) Q :=
      (cfc_sub (fun x : ℝ ↦ p.eval x) f Q hp_cont hf_cont).symm
    have hcfc_bound : ‖cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q‖ ≤ ε / 3 := by
      rw [hsub_eq]
      refine norm_cfc_le (by linarith) fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      exact (hp x (hspec hx)).le
    have hpoly_rho : rhoInvolution C₂ (cfc (fun x : ℝ ↦ p.eval x) Q) =
        cfc (fun x : ℝ ↦ p.eval x) Q := by
      rw [cfc_polynomial p Q hQ.isSelfAdjoint]
      exact hC₂.rhoInvolution_aeval_real hQrho p
    have hsplit : rhoInvolution C₂ (cfc f Q) - cfc f Q =
        rhoInvolution C₂ (cfc f Q - cfc (fun x : ℝ ↦ p.eval x) Q) +
          (cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q) := by
      have hlin : rhoInvolution C₂ (cfc f Q - cfc (fun x : ℝ ↦ p.eval x) Q) =
          rhoInvolution C₂ (cfc f Q) - rhoInvolution C₂ (cfc (fun x : ℝ ↦ p.eval x) Q) := by
        rw [sub_eq_add_neg, rhoInvolution_add, rhoInvolution_neg, ← sub_eq_add_neg]
      rw [hlin, hpoly_rho]
      abel
    calc
      ‖rhoInvolution C₂ (cfc f Q) - cfc f Q‖
          ≤ ‖rhoInvolution C₂ (cfc f Q - cfc (fun x : ℝ ↦ p.eval x) Q)‖ +
              ‖cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ = ‖cfc f Q - cfc (fun x : ℝ ↦ p.eval x) Q‖ +
              ‖cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q‖ := by
            rw [hC₂.l2_opNorm_rhoInvolution]
      _ = 2 * ‖cfc (fun x : ℝ ↦ p.eval x) Q - cfc f Q‖ := by
            rw [norm_sub_rev (cfc f Q), two_mul]
      _ ≤ 2 * (ε / 3) := by linarith
      _ < ε := by linarith
  have hzero : ‖rhoInvolution C₂ (cfc f Q) - cfc f Q‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa using (hnorm_lt ε hε).le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- For a positive definite $\rho$-invariant matrix $Q$, every real power $Q^r$ is
$\rho$-invariant: $(Q^r)^\rho = Q^r$. -/
theorem IsRealInvolutiveUnitary.rhoInvolution_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ Q : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (hQ : Q.PosDef)
    (hQrho : rhoInvolution C₂ Q = Q) (r : ℝ) :
    rhoInvolution C₂ (Q ^ r) = Q ^ r := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    let s := Finset.univ.image hQ.isHermitian.eigenvalues
    have hs : s.Nonempty :=
      ⟨hQ.isHermitian.eigenvalues i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let c := s.min' hs
    let C := s.max' hs
    have hc_pos : 0 < c := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
      dsimp only [c]
      rw [← hj]
      exact hQ.eigenvalues_pos j
    have hspec : spectrum ℝ Q ⊆ Set.Icc c C := by
      rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      have hi : hQ.isHermitian.eigenvalues i ∈ s :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact ⟨Finset.min'_le s _ hi, Finset.le_max' s _ hi⟩
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc c C) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hc_pos hx.1).ne'
    rw [CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg]
    exact hC₂.rhoInvolution_cfc_of_continuousOn hQ.isHermitian hQrho hspec hcont
  · ext i j
    exact (hn ⟨i⟩).elim

/-- For any positive semidefinite $\rho$-invariant matrix $Q$, every real power $Q^r$ is
$\rho$-invariant: $(Q^r)^\rho = Q^r$. -/
theorem IsRealInvolutiveUnitary.rhoInvolution_rpow_of_posSemidef {n : Type*} [Fintype n]
    [DecidableEq n] {C₂ Q : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (hQ : Q.PosSemidef) (hQrho : rhoInvolution C₂ Q = Q) (r : ℝ) :
    rhoInvolution C₂ (Q ^ r) = Q ^ r := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    let C := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ hQ.isHermitian.eigenvalues
    have hspec : spectrum ℝ Q ⊆ Set.Icc 0 C := by
      rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      exact ⟨hQ.eigenvalues_nonneg i,
        Finset.le_sup' hQ.isHermitian.eigenvalues (Finset.mem_univ i)⟩
    rw [CFC.rpow_eq_cfc_real hQ.nonneg]
    by_cases hr : 0 ≤ r
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc 0 C) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr
      exact hC₂.rhoInvolution_cfc_of_continuousOn hQ.isHermitian hQrho hspec hcont
    · let posEigs := Finset.univ.filter fun i : n ↦ 0 < hQ.isHermitian.eigenvalues i
      by_cases hpos : posEigs.Nonempty
      · let s₀ := posEigs.image hQ.isHermitian.eigenvalues
        have hs₀ : s₀.Nonempty := hpos.image _
        let c₀ := s₀.min' hs₀
        have hc₀_pos : 0 < c₀ := by
          obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem s₀ hs₀)
          dsimp only [c₀]
          rw [← hj_eq]
          exact (Finset.mem_filter.mp hj_mem).2
        let g : ℝ → ℝ := fun x ↦ min (x / c₀) 1 * (max x c₀) ^ r
        have hcfc_eq : cfc (fun x : ℝ ↦ x ^ r) Q = cfc g Q := by
          refine cfc_congr fun x hx ↦ ?_
          rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i, rfl⟩ := hx
          rcases lt_or_ge 0 (hQ.isHermitian.eigenvalues i) with hi_pos | hi_nonpos
          · have hi_mem : hQ.isHermitian.eigenvalues i ∈ s₀ :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩)
            have hc₀_le : c₀ ≤ hQ.isHermitian.eigenvalues i := Finset.min'_le s₀ _ hi_mem
            have hdiv : 1 ≤ hQ.isHermitian.eigenvalues i / c₀ :=
              (one_le_div hc₀_pos).mpr hc₀_le
            simp [g, min_eq_right hdiv, max_eq_left hc₀_le]
          · have hi0 : hQ.isHermitian.eigenvalues i = 0 :=
              le_antisymm hi_nonpos (hQ.eigenvalues_nonneg i)
            have hr_ne : r ≠ 0 := fun h0 ↦ hr (h0 ▸ le_rfl)
            simp [g, hi0, Real.zero_rpow hr_ne]
        have hg_cont : ContinuousOn g (Set.Icc 0 C) := by
          have h1 : Continuous fun x : ℝ ↦ min (x / c₀) 1 :=
            (continuous_id.div_const c₀).min continuous_const
          have h2 : Continuous fun x : ℝ ↦ (max x c₀) ^ r :=
            (continuous_id.max continuous_const).rpow_const fun x ↦
              Or.inl (lt_of_lt_of_le hc₀_pos (le_max_right x c₀)).ne'
          exact (h1.mul h2).continuousOn
        rw [hcfc_eq]
        exact hC₂.rhoInvolution_cfc_of_continuousOn hQ.isHermitian hQrho hspec hg_cont
      · have hQ0 : Q = 0 := by
          rw [← hQ.isHermitian.eigenvalues_eq_zero_iff]
          ext i
          have hnot : ¬ 0 < hQ.isHermitian.eigenvalues i := fun hi ↦
            hpos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          exact le_antisymm (not_lt.mp hnot) (hQ.eigenvalues_nonneg i)
        have hcfc0 : cfc (fun x : ℝ ↦ x ^ r) Q = 0 := by
          have hr_ne : r ≠ 0 := fun h0 ↦ hr (h0 ▸ le_rfl)
          let : Nontrivial (Matrix n n ℂ) :=
            ⟨⟨1, 0, fun h ↦ by simpa using congrFun (congrFun h i₀) i₀⟩⟩
          rw [hQ0, cfc_congr (f := fun x : ℝ ↦ x ^ r) (g := (0 : ℝ → ℝ)), cfc_zero ℝ]
          intro x hx
          have hx0 : x = 0 := by
            simpa [spectrum.zero_eq] using hx
          simp [hx0, Real.zero_rpow hr_ne]
        rw [hcfc0, rhoInvolution_zero]
  · ext i j
    exact (hn ⟨i⟩).elim

/-- The spectrally flattened path $(X_t, Y_t, H_t) = (Q^{-t/4} X Q^{-t/4}, Q^{-t/4} Y Q^{-t/4},
Q^{-t/4} H Q^{-t/4})$ where $Q = X^2 + Y^2 + H^2$. -/
noncomputable def spectralFlattenTriple {n : Type*} [Fintype n] [DecidableEq n]
    (X Y H : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ :=
  let P := (quadraticOperator X Y H) ^ (-t / 4)
  (P * X * P, P * Y * P, P * H * P)

theorem spectralFlattenTriple_def {n : Type*} [Fintype n] [DecidableEq n]
    (X Y H : Matrix n n ℂ) (t : ℝ) :
    spectralFlattenTriple X Y H t =
      ((quadraticOperator X Y H) ^ (-t / 4) * X * (quadraticOperator X Y H) ^ (-t / 4),
       (quadraticOperator X Y H) ^ (-t / 4) * Y * (quadraticOperator X Y H) ^ (-t / 4),
       (quadraticOperator X Y H) ^ (-t / 4) * H * (quadraticOperator X Y H) ^ (-t / 4)) := by
  unfold spectralFlattenTriple
  rfl

/-- When $Q(X, Y, H)$ is positive definite, $t \mapsto (X_t, Y_t, H_t)$ is a continuous path. -/
theorem continuous_spectralFlattenTriple {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} (hQ : (quadraticOperator X Y H).PosDef) :
    Continuous (spectralFlattenTriple X Y H) := by
  have hP : Continuous fun t : ℝ ↦ (quadraticOperator X Y H) ^ (-t / 4) :=
    hQ.continuous_const_rpow.comp (continuous_neg.div_const 4)
  change Continuous fun t ↦ spectralFlattenTriple X Y H t
  simp_rw [spectralFlattenTriple_def]
  exact ((hP.mul continuous_const).mul hP).prodMk
    (((hP.mul continuous_const).mul hP).prodMk ((hP.mul continuous_const).mul hP))

/-- At $t = 0$, spectral flattening reproduces the original triple $(X, Y, H)$. -/
theorem spectralFlattenTriple_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    spectralFlattenTriple X Y H 0 = (X, Y, H) := by
  have hQ : (quadraticOperator X Y H).PosSemidef := quadraticOperator_posSemidef hX hY hH
  rw [spectralFlattenTriple_def]
  have h0 : (-0 / 4 : ℝ) = 0 := by norm_num
  rw [h0, CFC.rpow_zero _ hQ.nonneg]
  simp

/-- Eq. (L1119–L1122): the flattened triple $(X_t, Y_t, H_t)$ preserves $C_2\mathcal{T}$-symmetry
for every $t \in \mathbb{R}$. -/
theorem isC2TSymmetricTriple_spectralFlattenTriple {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ X Y H : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) (t : ℝ) :
    IsC2TSymmetricTriple C₂
      (spectralFlattenTriple X Y H t).1
      (spectralFlattenTriple X Y H t).2.1
      (spectralFlattenTriple X Y H t).2.2 := by
  rcases (isC2TSymmetricTriple_iff C₂ X Y H).mp hSymm with ⟨hX, hY, hH, _, _, _⟩
  have hQ_psd : (quadraticOperator X Y H).PosSemidef := quadraticOperator_posSemidef hX hY hH
  have hQ_rho : rhoInvolution C₂ (quadraticOperator X Y H) = quadraticOperator X Y H :=
    hSymm.rhoInvolution_quadraticOperator hC₂
  have hP_herm : ((quadraticOperator X Y H) ^ (-t / 4)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg : 0 ≤ (quadraticOperator X Y H) ^ (-t / 4))).isHermitian
  have hP_rho : rhoInvolution C₂ ((quadraticOperator X Y H) ^ (-t / 4)) =
      (quadraticOperator X Y H) ^ (-t / 4) :=
    hC₂.rhoInvolution_rpow_of_posSemidef hQ_psd hQ_rho (-t / 4)
  rw [spectralFlattenTriple_def]
  exact hSymm.conj_of_isHermitian_rhoInvolution_eq hC₂ hP_herm hP_rho

/-! ### Integral representation and dimension-independent commutator estimates (L1123–L1145) -/

/-- Exact commutator identity for $[Q(X, Y, H), X]$. -/
theorem quadraticOperator_commutator_X {n : Type*} [Fintype n] (X Y H : Matrix n n ℂ) :
    quadraticOperator X Y H * X - X * quadraticOperator X Y H =
      Y * (Y * X - X * Y) + (Y * X - X * Y) * Y +
        H * (H * X - X * H) + (H * X - X * H) * H := by
  rw [quadraticOperator_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Exact commutator identity for $[Q(X, Y, H), Y]$. -/
theorem quadraticOperator_commutator_Y {n : Type*} [Fintype n] (X Y H : Matrix n n ℂ) :
    quadraticOperator X Y H * Y - Y * quadraticOperator X Y H =
      X * (X * Y - Y * X) + (X * Y - Y * X) * X +
        H * (H * Y - Y * H) + (H * Y - Y * H) * H := by
  rw [quadraticOperator_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Exact commutator identity for $[Q(X, Y, H), H]$. -/
theorem quadraticOperator_commutator_H {n : Type*} [Fintype n] (X Y H : Matrix n n ℂ) :
    quadraticOperator X Y H * H - H * quadraticOperator X Y H =
      X * (X * H - H * X) + (X * H - H * X) * X +
        Y * (Y * H - H * Y) + (Y * H - H * Y) * Y := by
  rw [quadraticOperator_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Integrability and closed-form beta-type integral for $u^{-s} / (u + a)$ on $(0, \infty)$. -/
theorem rpow_neg_inv_add_integral {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ (-s) / (u + a)) (Set.Ioi 0) ∧
      (Real.sin (Real.pi * s) / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + a) = a ^ (-s) := by
  have hp : 0 < 1 - s := sub_pos.mpr hs1
  have hp1 : 1 - s < 1 := sub_lt_self 1 hs
  have hint_on := TauCeti.integrableOn_rpow_div_add (1 - s) a hp hp1 ha
  have hint_val := TauCeti.integral_rpow_div_add (1 - s) a hp hp1 ha
  have hsub : (1 - s) - 1 = -s := by ring
  have hsin_eq : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs)
      ((mul_lt_iff_lt_one_right Real.pi_pos).mpr hs1)
  rw [hsub] at hint_on hint_val
  rw [hsin_eq] at hint_val
  refine ⟨hint_on, ?_⟩
  rw [hint_val]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsin_ne : Real.sin (Real.pi * s) ≠ 0 := hsin_pos.ne'
  field_simp

private lemma notMem_spectrum_neg_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (-(u : ℂ)) ∉ spectrum ℂ Q := by
  rw [hQ.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, hi⟩
  have hi_eq : hQ.isHermitian.eigenvalues i = -u :=
    Complex.ofReal_injective (by simpa using hi)
  linarith [hQ.eigenvalues_pos i]

private lemma isUnit_add_smul_one_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    IsUnit (Q + (u : ℂ) • 1) := by
  have hpos : (Q + (u : ℂ) • 1).PosDef := by
    refine hQ.add_posSemidef (Matrix.PosSemidef.one.smul ?_)
    rw [RCLike.nonneg_iff]
    exact ⟨hu, rfl⟩
  exact hpos.isUnit

private lemma real_smul_eq_coe_smul {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    r • M = (r : ℂ) • M := rfl

private lemma spectral_sum_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal fun j ↦ (d j : ℂ)) =
      ∑ j : n, (d j : ℝ) •
        Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal (Pi.single j (1 : ℂ))) := by
  have hdiag : (Matrix.diagonal fun j ↦ (d j : ℂ)) =
      ∑ j : n, (d j : ℂ) • Matrix.diagonal (Pi.single j (1 : ℂ)) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp [Pi.single_apply]
    · simp [hab]
  rw [hdiag, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  rfl

/-- Integral representation of $Q^{-s}$ for positive definite $Q$ and $0 < s < 1$:
$Q^{-s} = \frac{\sin(\pi s)}{\pi} \int_0^\infty u^{-s} (Q + u I)^{-1}\,du$. -/
theorem rpow_neg_eq_integral_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) (Set.Ioi 0) ∧
      Q ^ (-s) = ((Real.sin (Real.pi * s) / Real.pi : ℝ) : ℂ) •
        ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let U := hQ.isHermitian.eigenvectorUnitary
  let ev := hQ.isHermitian.eigenvalues
  let E : n → Matrix n n ℂ :=
    fun j ↦ Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal (Pi.single j (1 : ℂ)))
  have hterm_int : ∀ j : n,
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (u ^ (-s) / (u + ev j)) • E j) (Set.Ioi 0) :=
    fun j ↦ (rpow_neg_inv_add_integral hs hs1 (hQ.eigenvalues_pos j)).1.smul_const (E j)
  have hsum_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
      ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ =
        ∑ j : n, (u ^ (-s) / (u + ev j)) • E j := by
    intro u hu
    have hnot : (-(u : ℂ)) ∉ spectrum ℂ Q := notMem_spectrum_neg_of_posDef hQ (le_of_lt hu)
    have hres := hQ.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hnot
    have hsub : Q - (-(u : ℂ)) • 1 = Q + (u : ℂ) • 1 := by simp [sub_neg_eq_add]
    rw [hsub] at hres
    rw [hres, ← map_smul]
    have hdiag_eq :
        ((u ^ (-s) : ℝ) : ℂ) • (Matrix.diagonal fun j ↦ ((ev j : ℂ) - -(u : ℂ))⁻¹) =
          Matrix.diagonal fun j ↦ ((u ^ (-s) / (u + ev j) : ℝ) : ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [sub_neg_eq_add, div_eq_mul_inv, add_comm]
      · simp [hab]
    change ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ)) U)
      (((u ^ (-s) : ℝ) : ℂ) • (Matrix.diagonal fun j ↦ ((ev j : ℂ) - -(u : ℂ))⁻¹)) = _
    rw [hdiag_eq]
    exact spectral_sum_diagonal U (fun j ↦ u ^ (-s) / (u + ev j))
  have hint_sum : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ∑ j : n, (u ^ (-s) / (u + ev j)) • E j) (Set.Ioi 0) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j
  have hint : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) (Set.Ioi 0) := by
    refine hint_sum.congr_fun (fun u hu ↦ (hsum_eq u hu).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have hint_eq :
      ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ =
        ∫ u in Set.Ioi (0 : ℝ), ∑ j : n, (u ^ (-s) / (u + ev j)) • E j :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsum_eq
  rw [hint_eq, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  have hterm_val : ∀ j : n,
      (∫ u in Set.Ioi (0 : ℝ), (u ^ (-s) / (u + ev j)) • E j) =
        (∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + ev j)) • E j :=
    fun j ↦ integral_smul_const (fun u : ℝ ↦ u ^ (-s) / (u + ev j)) (E j)
  simp_rw [hterm_val]
  have hsmul_sum :
      ((Real.sin (Real.pi * s) / Real.pi : ℝ) : ℂ) •
          ∑ j : n, (∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + ev j)) • E j =
        ∑ j : n, ((ev j) ^ (-s) : ℝ) • E j := by
    change (Real.sin (Real.pi * s) / Real.pi : ℝ) •
        ∑ j : n, (∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + ev j)) • E j =
      ∑ j : n, ((ev j) ^ (-s) : ℝ) • E j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, (rpow_neg_inv_add_integral hs hs1 (hQ.eigenvalues_pos j)).2]
  rw [hsmul_sum, ← spectral_sum_diagonal U (fun j ↦ (ev j) ^ (-s)),
    CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg, hQ.isHermitian.cfc_eq]
  rfl

/-- Resolvent operator-norm bound $\lVert (Q + u I)^{-1} \rVert \le (u + c)^{-1}$ for $u \ge 0$
when every eigenvalue of $Q$ is at least $c > 0$. -/
theorem l2_opNorm_inv_add_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ i : n, c ≤ hQ.isHermitian.eigenvalues i) {u : ℝ} (hu : 0 ≤ u) :
    ‖(Q + (u : ℂ) • 1)⁻¹‖ ≤ (u + c)⁻¹ := by
  have hnot := notMem_spectrum_neg_of_posDef hQ hu
  have hnorm := hQ.isHermitian.l2_opNorm_inv_sub_smul_one hnot
  have hsub : Q - (-(u : ℂ)) • 1 = Q + (u : ℂ) • 1 := by simp [sub_neg_eq_add]
  rw [hsub] at hnorm
  rw [hnorm, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (by linarith))]
  intro i
  have hi_pos : 0 < u + c := by linarith
  have hi_le : u + c ≤ hQ.isHermitian.eigenvalues i + u := by linarith [hlow i]
  have hcast : ((hQ.isHermitian.eigenvalues i : ℂ) - -(u : ℂ)) =
      ((hQ.isHermitian.eigenvalues i + u : ℝ) : ℂ) := by push_cast; ring
  change ‖((hQ.isHermitian.eigenvalues i : ℂ) - -(u : ℂ))⁻¹‖ ≤ (u + c)⁻¹
  rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact inv_anti₀ hi_pos hi_le

/-- Resolvent commutator identity: $[(Q + u I)^{-1}, M] = (Q + u I)^{-1} [M, Q] (Q + u I)^{-1}$. -/
theorem commutator_resolvent_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) (M : Matrix n n ℂ) {u : ℝ} (hu : 0 ≤ u) :
    (Q + (u : ℂ) • 1)⁻¹ * M - M * (Q + (u : ℂ) • 1)⁻¹ =
      (Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹ := by
  have hunit := isUnit_add_smul_one_of_posDef hQ hu
  let R := (Q + (u : ℂ) • 1)⁻¹
  have hLR : R * (Q + (u : ℂ) • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hRL : (Q + (u : ℂ) • 1) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hcomm : M * (Q + (u : ℂ) • 1) - (Q + (u : ℂ) • 1) * M = M * Q - Q * M := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  calc
    R * M - M * R = R * M * ((Q + (u : ℂ) • 1) * R) - (R * (Q + (u : ℂ) • 1)) * M * R := by
      rw [hRL, hLR, Matrix.mul_one, Matrix.one_mul]
    _ = R * (M * (Q + (u : ℂ) • 1) - (Q + (u : ℂ) • 1) * M) * R := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = R * (M * Q - Q * M) * R := by rw [hcomm]

/-- Dimension-independent norm bound for $[Q^{-s}, M]$ ($0 \le s < 1$) from a Loewner lower
bound $c I \le Q$ ($c > 0$). -/
theorem l2_opNorm_rpow_neg_commutator_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c)
    (hlow : ((c : ℝ) : ℂ) • 1 ≤ Q) (M : Matrix n n ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖Q ^ (-s) * M - M * Q ^ (-s)‖ ≤ c ^ (-s - 1) * ‖Q * M - M * Q‖ := by
  by_cases hs : s = 0
  · subst hs
    simp only [neg_zero, CFC.rpow_zero _ hQ.posSemidef.nonneg, Matrix.one_mul, Matrix.mul_one,
      sub_self, norm_zero, zero_sub]
    exact mul_nonneg (Real.rpow_nonneg hc.le _) (norm_nonneg _)
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    obtain ⟨hint, hQ_int⟩ := rpow_neg_eq_integral_resolvent hQ hs_pos hs1
    let commM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ A * M - M * A
          map_add' := fun A B ↦ by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
          map_smul' := fun r A ↦ by
            change (r • A) * M - M * (r • A) = r • (A * M - M * A)
            simp only [real_smul_eq_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub] }
        (2 * ‖M‖)
        (fun A ↦ by
          calc
            ‖A * M - M * A‖ ≤ ‖A * M‖ + ‖M * A‖ := norm_sub_le _ _
            _ ≤ ‖A‖ * ‖M‖ + ‖M‖ * ‖A‖ :=
              add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
            _ = (2 * ‖M‖) * ‖A‖ := by ring)
    have hcomm_eq : Q ^ (-s) * M - M * Q ^ (-s) =
        (Real.sin (Real.pi * s) / Real.pi : ℝ) •
          ∫ u in Set.Ioi (0 : ℝ),
            commM (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) := by
      change commM (Q ^ (-s)) = _
      rw [hQ_int]
      have hsmul_real : ((Real.sin (Real.pi * s) / Real.pi : ℝ) : ℂ) •
            ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ =
          (Real.sin (Real.pi * s) / Real.pi : ℝ) •
            ∫ u in Set.Ioi (0 : ℝ), ((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹ := rfl
      rw [hsmul_real, commM.map_smul, ← commM.integral_comp_comm hint]
    have heig := (isHermitian_smul_one_le_iff hQ.isHermitian c).mp hlow
    have hsin_pos : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs_pos)
        ((mul_lt_iff_lt_one_right Real.pi_pos).mpr hs1)
    have hcoef_nonneg : 0 ≤ Real.sin (Real.pi * s) / Real.pi :=
      div_nonneg hsin_pos.le Real.pi_pos.le
    have hint_g : MeasureTheory.IntegrableOn
        (fun u : ℝ ↦ (c⁻¹ * ‖Q * M - M * Q‖) * (u ^ (-s) / (u + c))) (Set.Ioi 0) :=
      (rpow_neg_inv_add_integral hs_pos hs1 hc).1.const_mul _
    have hnorm_ae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ‖commM (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹)‖ ≤
          (c⁻¹ * ‖Q * M - M * Q‖) * (u ^ (-s) / (u + c)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hu_nonneg : 0 ≤ u := le_of_lt hu
      have hR_norm : ‖(Q + (u : ℂ) • 1)⁻¹‖ ≤ (u + c)⁻¹ :=
        l2_opNorm_inv_add_smul_one_le hQ hc heig hu_nonneg
      have hcomm_u : commM (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) =
          (u ^ (-s) : ℝ) •
            ((Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹) := by
        change (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) * M -
            M * (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, commutator_resolvent_eq hQ M hu_nonneg]
        rfl
      rw [hcomm_u, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hu_nonneg (-s))]
      have hmul_norm :
          ‖(Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹‖ ≤
            (u + c)⁻¹ * (u + c)⁻¹ * ‖Q * M - M * Q‖ := by
        calc
          ‖(Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹‖
              ≤ ‖(Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M)‖ * ‖(Q + (u : ℂ) • 1)⁻¹‖ :=
                Matrix.l2_opNorm_mul _ _
          _ ≤ (‖(Q + (u : ℂ) • 1)⁻¹‖ * ‖M * Q - Q * M‖) * ‖(Q + (u : ℂ) • 1)⁻¹‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ ((u + c)⁻¹ * ‖Q * M - M * Q‖) * (u + c)⁻¹ := by
                rw [norm_sub_rev (M * Q)]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)) hR_norm
                  (norm_nonneg _) (by positivity)
          _ = (u + c)⁻¹ * (u + c)⁻¹ * ‖Q * M - M * Q‖ := by ring
      have hinv_le : (u + c)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
      calc
        u ^ (-s) * ‖(Q + (u : ℂ) • 1)⁻¹ * (M * Q - Q * M) * (Q + (u : ℂ) • 1)⁻¹‖
            ≤ u ^ (-s) * ((u + c)⁻¹ * (u + c)⁻¹ * ‖Q * M - M * Q‖) :=
              mul_le_mul_of_nonneg_left hmul_norm (Real.rpow_nonneg hu_nonneg _)
        _ ≤ u ^ (-s) * (c⁻¹ * (u + c)⁻¹ * ‖Q * M - M * Q‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu_nonneg _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (by linarith)))
                (norm_nonneg _)
        _ = (c⁻¹ * ‖Q * M - M * Q‖) * (u ^ (-s) / (u + c)) := by
              rw [div_eq_mul_inv]; ring
    have hint_norm := MeasureTheory.norm_integral_le_of_norm_le hint_g hnorm_ae
    calc
      ‖Q ^ (-s) * M - M * Q ^ (-s)‖
          = (Real.sin (Real.pi * s) / Real.pi) *
              ‖∫ u in Set.Ioi (0 : ℝ),
                commM (((u ^ (-s) : ℝ) : ℂ) • (Q + (u : ℂ) • 1)⁻¹)‖ := by
            rw [hcomm_eq, norm_smul, Real.norm_of_nonneg hcoef_nonneg]
      _ ≤ (Real.sin (Real.pi * s) / Real.pi) *
            ∫ u in Set.Ioi (0 : ℝ), (c⁻¹ * ‖Q * M - M * Q‖) * (u ^ (-s) / (u + c)) :=
            mul_le_mul_of_nonneg_left hint_norm hcoef_nonneg
      _ = (c⁻¹ * ‖Q * M - M * Q‖) *
            ((Real.sin (Real.pi * s) / Real.pi) *
              ∫ u in Set.Ioi (0 : ℝ), u ^ (-s) / (u + c)) := by
            rw [MeasureTheory.integral_const_mul]; ring
      _ = (c⁻¹ * ‖Q * M - M * Q‖) * c ^ (-s) := by
            rw [(rpow_neg_inv_add_integral hs_pos hs1 hc).2]
      _ = c ^ (-s - 1) * ‖Q * M - M * Q‖ := by
            have hpow : c ^ (-s - 1) = c ^ (-s) * c⁻¹ := by
              rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_neg_one]
            rw [hpow]; ring

end

end Papers.arxiv_2503_03948
