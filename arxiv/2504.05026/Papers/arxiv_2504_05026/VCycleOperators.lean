module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.MultilevelGalerkin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Resolution U-Net Composition, Galerkin Iteration, and V-Cycle Grid-Transfer Operators

This module provides the multi-resolution U-Net composition/iteration theorems and the 9-channel
V-cycle restriction and prolongation-addition operators (`main.tex` lines 840–869) used to prove
`Remark \ref{theorem: CNN for V-Cycle}` in `MultilevelExpressivity.lean`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Compact composition and iteration for `MultilevelUNet` (`exists_unet_approx_comp_le`,
   `exists_unet_approx_iter`)**:
   * Hypercube uniform-continuity composition and `m`-fold iteration approximation for
     multi-resolution U-Nets (`MultilevelUNet`).
2. **Galerkin Richardson iteration (`richStateStep_iter_eq_of_galerkin`,
   `exists_unet_approx_richStateStep_iter`)**:
   * Equivalence between `k`-fold `richStateStep ω` iteration on any symmetric Galerkin
     triangle-integral field `υ` and `projectedRichardsonStep A`, plus resolution-independent
     `MultilevelUNet` approximation.
3. **V-cycle restriction and prolongation-addition operators (`vcmrRestrictStateOp`,
   `exists_unet_approx_vcmrRestrictStateOp`, `vcmrProlongateAddOp`, `selectCoarseCh0Layer`,
   `prolongateAddOutLayer`)**:
   * Exact 9-channel fine-to-coarse state restriction (`[u₁, υ, f, obs] ↦ [0, υ_c, r_c, obs_c]`)
     and its resolution-independent `MultilevelUNet` approximation, together with the 1x1 channel
     selection and skip-addition layers for coarse-grid correction.
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Multi-Resolution U-Net Composition and Galerkin Richardson Iteration -/

section UNetComposition

/-- Compact hypercube composition approximation for `MultilevelUNet`: if `f` and `g` on compact
hypercubes are approximated arbitrarily closely by `MultilevelUNet`s of bounded parameter counts,
then `g ∘ f` is approximated within `ε` by `.comp Ψ_g Ψ_f` with parameter count `≤ C_g + C_f`. -/
theorem exists_unet_approx_comp_le {τ : ℝ → ℝ}
    {cIn cMid cOut H₁ W₁ H₂ W₂ H₃ W₃ : ℕ} {M M_f : ℝ} (_hM : 0 < M) (_hMf : 0 < M_f)
    {f : GridTensor cIn H₁ W₁ → GridTensor cMid H₂ W₂}
    {g : GridTensor cMid H₂ W₂ → GridTensor cOut H₃ W₃}
    (hf_box : ∀ x, x.inBox M → (f x).inBox M_f)
    (hg_cont : ContinuousOn g {y : GridTensor cMid H₂ W₂ | y.inBox (M_f + 1)})
    {C_f C_g : ℕ}
    (hf_approx : ∀ δ > 0, ∃ Ψ_f : MultilevelUNet cIn cMid H₁ W₁ H₂ W₂,
      Ψ_f.paramCount ≤ C_f ∧ ∀ x, x.inBox M → (Ψ_f.realize τ x - f x).supNorm ≤ δ)
    (hg_approx : ∀ δ > 0, ∃ Ψ_g : MultilevelUNet cMid cOut H₂ W₂ H₃ W₃,
      Ψ_g.paramCount ≤ C_g ∧ ∀ y, y.inBox (M_f + 1) → (Ψ_g.realize τ y - g y).supNorm ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Ψ : MultilevelUNet cIn cOut H₁ W₁ H₃ W₃,
      Ψ.paramCount ≤ C_g + C_f ∧
      ∀ x, x.inBox M → (Ψ.realize τ x - g (f x)).supNorm ≤ ε := by
  have hK_comp : IsCompact {y : GridTensor cMid H₂ W₂ | y.inBox (M_f + 1)} :=
    GridTensor.isCompact_inBox (M_f + 1)
  have hg_uc : UniformContinuousOn g {y : GridTensor cMid H₂ W₂ | y.inBox (M_f + 1)} :=
    hK_comp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ₀, hδ₀, huc⟩ := hg_uc (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  obtain ⟨Ψ_f, hf_param, hΨ_f⟩ := hf_approx δ hδ
  obtain ⟨Ψ_g, hg_param, hΨ_g⟩ := hg_approx (ε / 2) (half_pos hε)
  refine ⟨.comp Ψ_g Ψ_f, Nat.add_le_add hg_param hf_param, fun x hx ↦ ?_⟩
  rw [MultilevelUNet.realize_comp]
  set y_f := Ψ_f.realize τ x
  have hyf_close : (y_f - f x).supNorm ≤ δ := hΨ_f x hx
  have hfx_box : (f x).inBox M_f := hf_box x hx
  have hyf_box : y_f.inBox (M_f + 1) := by
    intro c i j
    have h1 : |y_f c i j - f x c i j| ≤ δ :=
      (GridTensor.supNorm_sub_le_iff hδ.le y_f (f x)).mp hyf_close c i j
    have h2 : |f x c i j| ≤ M_f := hfx_box c i j
    have h3 : δ ≤ 1 := min_le_right _ _
    calc
      |y_f c i j| = |(y_f c i j - f x c i j) + f x c i j| := by ring_nf
      _ ≤ |y_f c i j - f x c i j| + |f x c i j| := abs_add_le _ _
      _ ≤ δ + M_f := add_le_add h1 h2
      _ ≤ M_f + 1 := by linarith
  have hfx_box1 : (f x).inBox (M_f + 1) := fun c i j ↦ (hfx_box c i j).trans (by linarith)
  have hdist_lt : dist y_f (f x) < δ₀ := by
    rw [dist_eq_norm]
    exact hyf_close.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hg_uc_bound : (g y_f - g (f x)).supNorm ≤ ε / 2 := by
    have h := huc y_f hyf_box (f x) hfx_box1 hdist_lt
    rw [dist_eq_norm] at h
    exact h.le
  have hg_approx_bound : (Ψ_g.realize τ y_f - g y_f).supNorm ≤ ε / 2 := hΨ_g y_f hyf_box
  calc
    (Ψ_g.realize τ y_f - g (f x)).supNorm
      = ((Ψ_g.realize τ y_f - g y_f) + (g y_f - g (f x))).supNorm := by ring_nf
    _ ≤ (Ψ_g.realize τ y_f - g y_f).supNorm + (g y_f - g (f x)).supNorm :=
        GridTensor.supNorm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hg_approx_bound hg_uc_bound
    _ = ε := add_halves ε

private def idUNetLayer (c : ℕ) : Conv2DLayer c c 1 1 1 0 where
  weight co ci _ _ := if co = ci then 1 else 0
  bias _ := 0

private lemma eval_idUNetLayer {c H W : ℕ} (x : GridTensor c H W) :
    (idUNetLayer c).eval (hOut := H) (wOut := W) x = x := by
  ext co i j
  have hbias : (idUNetLayer c).bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add, Finset.sum_eq_single co]
  · simp [idUNetLayer]
  · intro ci _ hne
    simp [idUNetLayer, hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `m`-fold iteration approximation for `MultilevelUNet` (`0 ≤ m`) on compact hypercubes, with
parameter count `≤ C_step * m + (c * c + c)`. -/
theorem exists_unet_approx_iter {τ : ℝ → ℝ}
    {c H W : ℕ} {g : GridTensor c H W → GridTensor c H W} (hg_cont : Continuous g)
    {C_step : ℕ}
    (hg_approx : ∀ (R δ : ℝ), 0 < R → 0 < δ → ∃ Ψ_step : MultilevelUNet c c H W H W,
      Ψ_step.paramCount ≤ C_step ∧
      ∀ y : GridTensor c H W, y.inBox R → (Ψ_step.realize τ y - g y).supNorm ≤ δ)
    (M_bound : ℕ → ℝ) (hM_pos : ∀ k, 0 < M_bound k)
    (hstep_box : ∀ k (x : GridTensor c H W), x.inBox (M_bound 0) →
      (g^[k] x).inBox (M_bound k)) :
    ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ Ψ : MultilevelUNet c c H W H W,
      Ψ.paramCount ≤ C_step * m + (c * c + c) ∧
      ∀ x : GridTensor c H W, x.inBox (M_bound 0) →
        (Ψ.realize τ x - g^[m] x).supNorm ≤ ε := by
  intro m
  induction m with
  | zero =>
    intro ε hε
    refine ⟨.conv1 (.linear (idUNetLayer c)), ?_, fun x _ ↦ ?_⟩
    · simp [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq]
    · rw [MultilevelUNet.realize_conv1, Conv2DNet.realize_linear, eval_idUNetLayer,
        Function.iterate_zero, id_eq, sub_self, GridTensor.supNorm_zero]
      exact hε.le
  | succ k ih =>
    intro ε hε
    obtain ⟨Ψ, hparam, happrox⟩ := exists_unet_approx_comp_le (hM_pos 0) (hM_pos k)
      (f := g^[k]) (g := g) (hstep_box k) hg_cont.continuousOn
      (fun δ hδ ↦ ih δ hδ)
      (fun δ hδ ↦ hg_approx (M_bound k + 1) δ (by linarith [hM_pos k]) hδ)
      ε hε
    refine ⟨Ψ, hparam.trans ?_, fun x hx ↦ ?_⟩
    · have hmul : C_step * (k + 1) = C_step + C_step * k := by ring
      omega
    · simpa only [Function.iterate_succ_apply'] using happrox x hx

/-- Iteration of `richStateStep ω` on `u₀.concat (υ.concat (f.concat φ))` reproduces
`projectedRichardsonStep A (gridToVec f) (gridToVec φ) ω` in channel `0` for any Galerkin
triangle-integral field `IsGalerkinTriangleField υ A`. -/
theorem richStateStep_iter_eq_of_galerkin {n : ℕ} (ω : ℝ)
    {υ : GridTensor 6 n n} {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hgal : IsGalerkinTriangleField υ A) (u₀ f φ : GridTensor 1 n n) (m : ℕ) :
    let s₀ := u₀.concat (υ.concat (f.concat φ))
    let r := (richStateStep ω)^[m] s₀
    (∀ i j : Fin n, r 0 i j =
      ((fun v ↦ projectedRichardsonStep A (gridToVec f) (gridToVec φ) ω v)^[m]
        (gridToVec u₀)) (finProdFinEquiv (i, j))) ∧
    (∀ c : Fin 6, ∀ i j : Fin n, r ⟨c.1 + 1, by omega⟩ i j = υ c i j) ∧
    (∀ i j : Fin n, r 7 i j = f 0 i j) ∧
    (∀ i j : Fin n, r 8 i j = φ 0 i j) := by
  intro s₀
  induction m with
  | zero =>
    have h0 : ∀ i j : Fin n, s₀ 0 i j = u₀ 0 i j := fun i j ↦ GridTensor.concat_inl _ _ 0 i j
    have hmid : ∀ (c : Fin 6) (i j : Fin n), s₀ ⟨c.1 + 1, by omega⟩ i j = υ c i j := by
      intro c i j
      have hidx : (⟨c.1 + 1, by omega⟩ : Fin 9) = Fin.natAdd 1 (Fin.castAdd 2 c) := by
        ext; simp [Fin.natAdd]; omega
      dsimp only [s₀]
      rw [hidx, GridTensor.concat_inr, GridTensor.concat_inl]
    have h7 : ∀ i j : Fin n, s₀ 7 i j = f 0 i j := by
      intro i j
      have hidx : (7 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.castAdd 1 (0 : Fin 1))) := by
        decide
      dsimp only [s₀]
      rw [hidx, GridTensor.concat_inr, GridTensor.concat_inr, GridTensor.concat_inl]
    have h8 : ∀ i j : Fin n, s₀ 8 i j = φ 0 i j := by
      intro i j
      have hidx : (8 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.natAdd 1 (0 : Fin 1))) := by
        decide
      dsimp only [s₀]
      rw [hidx, GridTensor.concat_inr, GridTensor.concat_inr, GridTensor.concat_inr]
    refine ⟨fun i j ↦ ?_, hmid, h7, h8⟩
    refine (h0 i j).trans ?_
    simp only [Function.iterate_zero, id_eq, gridToVec_apply, Equiv.symm_apply_apply]
  | succ k ih =>
    obtain ⟨ih0, ihmid, ih7, ih8⟩ := ih
    set r := (richStateStep ω)^[k] s₀
    have hw : (fun (c : Fin 7) (p q : Fin n) ↦ r ⟨c.1, by omega⟩ p q) =
        (vecToGrid (gridToVec (fun (_ : Fin 1) p q ↦ r 0 p q))).concat υ := by
      ext c p q
      refine Fin.addCases (m := 1) (n := 6) (fun c1 ↦ ?_) (fun c6 ↦ ?_) c
      · have hc1 : c1 = 0 := Subsingleton.elim c1 0
        subst hc1
        rw [GridTensor.concat_inl, vecToGrid_gridToVec]
        rfl
      · rw [GridTensor.concat_inr]
        have hidx : (Fin.natAdd 1 c6 : Fin 7) = ⟨c6.1 + 1, by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hidx]
        exact ihmid c6 p q
    refine ⟨fun i j ↦ ?_, fun c i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', richStateStep_def]
      dsimp only
      simp only [Fin.val_zero, ↓reduceIte]
      rw [hw, ← hgal.vecToGrid_mulVec_eq (vecToGrid (gridToVec (fun (_ : Fin 1) p q ↦ r 0 p q))),
        vecToGrid_apply, gridToVec_vecToGrid, projectedRichardsonStep_apply]
      have hvec : gridToVec (fun (_ : Fin 1) p q ↦ r 0 p q) =
          (fun v ↦ projectedRichardsonStep A (gridToVec f) (gridToVec φ) ω v)^[k]
            (gridToVec u₀) := by
        ext idx
        rw [gridToVec_apply, ih0, Prod.mk.eta, Equiv.apply_symm_apply]
      have hr_def : (richStateStep ω)^[k] s₀ = r := rfl
      rw [hr_def, ih0 i j, ih7 i j, ih8 i j, gridToVec_apply, gridToVec_apply,
        Equiv.symm_apply_apply, hvec]
    · rw [Function.iterate_succ_apply', richStateStep_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
      exact ihmid c i j
    · rw [Function.iterate_succ_apply', richStateStep_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      exact ih7 i j
    · rw [Function.iterate_succ_apply', richStateStep_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      exact ih8 i j

/-- Resolution-independent hypercube growth bound `richStateBoxBound ω M k` for `k` steps of
`richStateStep ω`. -/
def richStateBoxBound (ω M : ℝ) : ℕ → ℝ
  | 0 => M
  | k + 1 =>
      let B := richStateBoxBound ω M k
      max B (B + ω * (B + 8 * B ^ 2))

theorem richStateBoxBound_pos {ω M : ℝ} (_hω : 0 < ω) (hM : 0 < M) (k : ℕ) :
    0 < richStateBoxBound ω M k := by
  induction k with
  | zero => exact hM
  | succ k ih => exact lt_of_lt_of_le ih (le_max_left _ _)

theorem inBox_richStateStep_iter {n : ℕ} {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M)
    {s : GridTensor 9 n n} (hs : s.inBox M) (k : ℕ) :
    ((richStateStep ω)^[k] s).inBox (richStateBoxBound ω M k) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine GridTensor.inBox_mono ?_
      (inBox_richStateStep hω (richStateBoxBound_pos hω hM k) ((richStateStep ω)^[k] s) ih)
    dsimp only [richStateBoxBound]
    have heq :
        (1 + ω + 8 * ω * richStateBoxBound ω M k) * richStateBoxBound ω M k =
          richStateBoxBound ω M k +
            ω * (richStateBoxBound ω M k + 8 * richStateBoxBound ω M k ^ 2) := by
      ring
    rw [heq]
    exact le_max_right _ _

/-- `MultilevelUNet 9 9 n n n n` approximation of `k` projected Richardson state steps
`(richStateStep ω)^[k]` with parameter count `≤ C * (k + 1)` independent of `n, M, δ`. -/
theorem exists_unet_approx_richStateStep_iter {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_rich_iter : ℕ, ∀ {ω : ℝ}, 0 < ω → ∀ (M δ : ℝ), 0 < M → 0 < δ → ∀ (k n : ℕ),
      ∃ Ψ : MultilevelUNet 9 9 n n n n,
        Ψ.paramCount ≤ C_rich_iter * (k + 1) ∧
        ∀ s : GridTensor 9 n n, s.inBox M →
          (Ψ.realize τ s - (richStateStep ω)^[k] s).supNorm ≤ δ := by
  obtain ⟨C_step, hstep⟩ := exists_cnn_approx_richStateStep hτ
  refine ⟨C_step + 90, fun {ω} hω M δ hM hδ k n ↦ ?_⟩
  obtain ⟨Ψ, hparam, happrox⟩ := exists_unet_approx_iter (continuous_richStateStep ω)
    (fun R η hR hη ↦ by
      obtain ⟨Ψ_s, hsp, hsapp⟩ := hstep ω hω R η hR hη n
      exact ⟨.conv1 Ψ_s, hsp, fun y hy ↦ by simpa using hsapp y hy⟩)
    (richStateBoxBound ω M) (richStateBoxBound_pos hω hM)
    (fun j s hs ↦ inBox_richStateStep_iter hω hM hs j)
    k δ hδ
  refine ⟨Ψ, hparam.trans ?_, happrox⟩
  have h1 : (C_step + 90) * (k + 1) = C_step * k + 90 + (C_step + 90 * k) := by ring
  omega

end UNetComposition

/-! ### 2. V-Cycle Restriction and Prolongation-Addition Operators -/

section VCycleOperators

/-- Extract the coarse 9-channel V-cycle state `[0, υ_c, r_c, obs_c]` from the pre-smoothed fine
9-channel state `s₁ = [u₁, υ, f, obs]` (`main.tex` lines 840–864). -/
noncomputable def vcmrRestrictStateOp {n_c : ℕ}
    (s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1)) : GridTensor 9 n_c n_c :=
  let u₁ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ s₁ 0 i j
  let υ : GridTensor 6 (2 * n_c + 1) (2 * n_c + 1) := fun c i j ↦ s₁ ⟨c.1 + 1, by omega⟩ i j
  let obs : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ s₁ 8 i j
  let r_f : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fineResidualOp s₁
  let obs_diff : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1) := fun _ i j ↦ obs 0 i j - u₁ 0 i j
  let u_c : GridTensor 1 n_c n_c := 0
  let υ_c : GridTensor 6 n_c n_c := coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ
  let r_c : GridTensor 1 n_c n_c := restrictResidualLayer.eval (hOut := n_c) (wOut := n_c) r_f
  let obs_c : GridTensor 1 n_c n_c :=
    kuhnMax7PatchOp (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) obs_diff)
  u_c.concat (υ_c.concat (r_c.concat obs_c))

/-- Definitional unfolding of `vcmrRestrictStateOp`. -/
theorem vcmrRestrictStateOp_def {n_c : ℕ}
    (s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1)) :
    vcmrRestrictStateOp s₁ =
      (0 : GridTensor 1 n_c n_c).concat
        ((coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c)
            (fun c i j ↦ s₁ ⟨c.1 + 1, by omega⟩ i j)).concat
          ((restrictResidualLayer.eval (hOut := n_c) (wOut := n_c) (fineResidualOp s₁)).concat
            (kuhnMax7PatchOp (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c)
              (fun _ i j ↦ s₁ 8 i j - s₁ 0 i j))))) := by
  rfl

private lemma continuous_sum_fin {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hgen : ∀ S : Finset ι, Continuous fun x ↦ ∑ i ∈ S, f i x := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

/-- Continuity of `vcmrRestrictStateOp`. -/
theorem continuous_vcmrRestrictStateOp {n_c : ℕ} :
    Continuous (vcmrRestrictStateOp (n_c := n_c)) := by
  have heval {m : ℕ} (k : Fin m) (a b : Fin n_c) :
      Continuous fun t : GridTensor m n_c n_c ↦ t k a b :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply k))
  have hcomp (k : Fin 9) (i j : Fin (2 * n_c + 1)) :
      Continuous fun s : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦ s k i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  have hυ_cont : Continuous fun s : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
      (fun (c : Fin 6) i j ↦ s ⟨c.1 + 1, by omega⟩ i j) :=
    continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ hcomp _ i j
  have hdiff_cont : Continuous fun s : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) ↦
      (fun (_ : Fin 1) i j ↦ s 8 i j - s 0 i j) :=
    continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
      (hcomp 8 i j).sub (hcomp 0 i j)
  refine continuous_pi fun co ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
  dsimp only [vcmrRestrictStateOp]
  refine Fin.addCases (m := 1) (n := 8) (fun c1 ↦ ?_) (fun c8 ↦ ?_) co
  · simp only [GridTensor.concat_inl]; exact continuous_const
  · simp only [GridTensor.concat_inr]
    refine Fin.addCases (m := 6) (n := 2) (fun c6 ↦ ?_) (fun c2 ↦ ?_) c8
    · simp only [GridTensor.concat_inl]
      exact (heval c6 oh ow).comp ((Conv2DLayer.continuous_eval coarsenTriangleKernel).comp hυ_cont)
    · simp only [GridTensor.concat_inr]
      refine Fin.addCases (m := 1) (n := 1) (fun c1' ↦ ?_) (fun c1'' ↦ ?_) c2
      · simp only [GridTensor.concat_inl]
        exact (heval c1' oh ow).comp
          ((Conv2DLayer.continuous_eval restrictResidualLayer).comp continuous_fineResidualOp)
      · simp only [GridTensor.concat_inr]
        exact (heval c1'' oh ow).comp
          (continuous_kuhnMax7PatchOp.comp
            ((Conv2DLayer.continuous_eval monotonePatchKernel).comp hdiff_cont))

/-- Hypercube bound preservation for `vcmrRestrictStateOp`. -/
theorem inBox_vcmrRestrictStateOp {n_c : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1)} (hs₁ : s₁.inBox M) :
    (vcmrRestrictStateOp s₁).inBox (4 * M + 32 * M ^ 2) := by
  have hM_nonneg : 0 ≤ 4 * M + 32 * M ^ 2 := by positivity
  have hυ_box : GridTensor.inBox M (fun (c : Fin 6) i j ↦ s₁ ⟨c.1 + 1, by omega⟩ i j) :=
    fun c i j ↦ hs₁ ⟨c.1 + 1, by omega⟩ i j
  have hυc_box := GridTensor.inBox_mono (by nlinarith : M ≤ 4 * M + 32 * M ^ 2)
    (inBox_eval_coarsenTriangleKernel (n_c := n_c) hM hυ_box)
  have hresi_box := inBox_fineResidualOp hM s₁ hs₁
  have hrc_box := GridTensor.inBox_mono (by linarith : 4 * (M + 8 * M ^ 2) ≤ 4 * M + 32 * M ^ 2)
    (inBox_eval_restrictResidualLayer (n_c := n_c) (by positivity) hresi_box)
  have hdiff_box : GridTensor.inBox (2 * M)
      (fun (_ : Fin 1) i j ↦ s₁ 8 i j - s₁ 0 i j) := by
    intro _ i j
    calc
      |s₁ 8 i j - s₁ 0 i j| ≤ |s₁ 8 i j| + |s₁ 0 i j| := abs_sub _ _
      _ ≤ M + M := add_le_add (hs₁ 8 i j) (hs₁ 0 i j)
      _ = 2 * M := by ring
  have hobsc_box := GridTensor.inBox_mono (by nlinarith : 2 * M ≤ 4 * M + 32 * M ^ 2)
    (inBox_kuhnMax7PatchOp (inBox_eval_monotonePatchKernel hdiff_box))
  have huc_box : (0 : GridTensor 1 n_c n_c).inBox (4 * M + 32 * M ^ 2) := by
    intro _ _ _; simpa using hM_nonneg
  exact GridTensor.inBox_concat huc_box
    (GridTensor.inBox_concat hυc_box (GridTensor.inBox_concat hrc_box hobsc_box))

private def restrictPre1x1Layer : Conv2DLayer (9 + 1) 9 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 < 7 then (if ci.1 = co.1 then 1 else 0)
    else if co.1 = 7 then (if ci.1 = 9 then 1 else 0)
    else (if ci.1 = 8 then 1 else if ci.1 = 0 then -1 else 0)
  bias _ := 0

private lemma eval_restrictPre1x1Layer {n : ℕ}
    (s : GridTensor 9 n n) (r : GridTensor 1 n n) :
    restrictPre1x1Layer.eval (hOut := n) (wOut := n) (s.concat r) = fun co i j ↦
      if co.1 < 7 then s ⟨co.1, by omega⟩ i j
      else if co.1 = 7 then r 0 i j
      else s 8 i j - s 0 i j := by
  ext co i j
  have hbias : restrictPre1x1Layer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  split_ifs with h7 h8
  · rw [Finset.sum_eq_single ⟨co.1, by omega⟩]
    · have hidx : (⟨co.1, by omega⟩ : Fin (9 + 1)) = Fin.castAdd 1 ⟨co.1, by omega⟩ := by
        ext; simp
      rw [hidx, GridTensor.concat_inl]
      simp [restrictPre1x1Layer, h7]
    · intro ci _ hne
      have h1 : ci.1 ≠ co.1 := fun h ↦ hne (Fin.ext h)
      simp [restrictPre1x1Layer, h7, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (9 : Fin (9 + 1))]
    · have hidx : (9 : Fin (9 + 1)) = Fin.natAdd 9 (0 : Fin 1) := by decide
      rw [hidx, GridTensor.concat_inr]
      simp [restrictPre1x1Layer, h8]
    · intro ci _ hne
      have h1 : ci.1 ≠ 9 := fun h ↦ hne (Fin.ext h)
      simp [restrictPre1x1Layer, h8, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hsub : ({0, 8} : Finset (Fin 10)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub ?_]
    · rw [Finset.sum_pair (by decide : (0 : Fin 10) ≠ 8)]
      have hc0 : (s.concat r) (0 : Fin 10) i j = s 0 i j := GridTensor.concat_inl s r 0 i j
      have hc8 : (s.concat r) (8 : Fin 10) i j = s 8 i j := GridTensor.concat_inl s r 8 i j
      rw [hc0, hc8]
      simp [restrictPre1x1Layer, h7, h8]
      ring
    · intro ci _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hc0 : ci.1 ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have hc8 : ci.1 ≠ 8 := fun h ↦ hnot.2 (Fin.ext h)
      dsimp only [restrictPre1x1Layer]
      rw [ite_eq_right h7, ite_eq_right h8, ite_eq_right hc8, ite_eq_right hc0, zero_mul]

private noncomputable def restrictDown3x3s2Layer : Conv2DLayer 9 (6 + (1 + 9)) 3 3 2 0 where
  weight co ci kh kw :=
    if h6 : co.1 < 6 then
      if hci : 1 ≤ ci.1 ∧ ci.1 ≤ 6 then
        coarsenTriangleKernel.weight ⟨co.1, h6⟩ ⟨ci.1 - 1, by omega⟩ kh kw
      else 0
    else if co.1 = 6 then
      if ci.1 = 7 then restrictResidualLayer.weight 0 0 kh kw else 0
    else
      if ci.1 = 8 then monotonePatchKernel.weight ⟨co.1 - 7, by omega⟩ 0 kh kw else 0
  bias _ := 0

private lemma restrictResidualLayer_bias_zero (c : Fin 1) :
    restrictResidualLayer.bias c = 0 := by
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have h := congrFun (congrFun (congrFun (eval_restrictResidualLayer (n_c := 1) 0) 0) 0) 0
  have h0 : ((kuhnProlongationMatrix 1)ᵀ *ᵥ gridToVec (0 : GridTensor 1 3 3)) = 0 := by
    have hg : gridToVec (0 : GridTensor 1 3 3) = 0 := by
      ext idx; rw [gridToVec_apply]; rfl
    rw [hg, Matrix.mulVec_zero]
  rw [Conv2DLayer.eval_apply, vecToGrid_apply, h0, Pi.zero_apply] at h
  simp only [Fin.val_zero] at h
  have hsum : (∑ ci : Fin 1, ∑ kh : Fin 3, ∑ kw : Fin 3,
      restrictResidualLayer.weight 0 ci kh kw *
        Conv2DLayer.samplePadded 2 0 (0 : GridTensor 1 3 3) ci 0 kh.1 0 kw.1) = 0 := by
    refine Finset.sum_eq_zero fun ci _ ↦ Finset.sum_eq_zero fun kh _ ↦
      Finset.sum_eq_zero fun kw _ ↦ ?_
    have hs0 : Conv2DLayer.samplePadded 2 0 (0 : GridTensor 1 3 3) ci 0 kh.1 0 kw.1 = 0 := by
      rw [Conv2DLayer.samplePadded_def]; dsimp only; split_ifs <;> rfl
    rw [hs0, mul_zero]
  linarith

private lemma monotonePatchKernel_bias_zero (c : Fin 9) :
    monotonePatchKernel.bias c = 0 := by
  have h := eval_monotonePatchKernel (n_c := 1) 0 c 0 0
  rw [Conv2DLayer.eval_apply] at h
  simp only [Fin.val_zero] at h
  have hsum : (∑ ci : Fin 1, ∑ kh : Fin 3, ∑ kw : Fin 3,
      monotonePatchKernel.weight c ci kh kw *
        Conv2DLayer.samplePadded 2 0 (0 : GridTensor 1 3 3) ci 0 kh.1 0 kw.1) = 0 := by
    refine Finset.sum_eq_zero fun ci _ ↦ Finset.sum_eq_zero fun kh _ ↦
      Finset.sum_eq_zero fun kw _ ↦ ?_
    have hs0 : Conv2DLayer.samplePadded 2 0 (0 : GridTensor 1 3 3) ci 0 kh.1 0 kw.1 = 0 := by
      rw [Conv2DLayer.samplePadded_def]; dsimp only; split_ifs <;> rfl
    rw [hs0, mul_zero]
  have hr : (0 : GridTensor 1 3 3) 0
      ⟨2 * (0 : Fin 1).1 + c.1 / 3, by omega⟩ ⟨2 * (0 : Fin 1).1 + c.1 % 3, by omega⟩ =
      0 := rfl
  rw [hsum, add_zero, hr] at h
  exact h

private lemma eval_restrictDown3x3s2Layer {n_c : ℕ}
    (w : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1)) :
    restrictDown3x3s2Layer.eval (hOut := n_c) (wOut := n_c) w =
      (coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c)
        (fun (c : Fin 6) i j ↦ w ⟨c.1 + 1, by omega⟩ i j)).concat
      ((restrictResidualLayer.eval (hOut := n_c) (wOut := n_c)
        (fun (_ : Fin 1) i j ↦ w 7 i j)).concat
        (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c)
          (fun (_ : Fin 1) i j ↦ w 8 i j))) := by
  ext co oh ow
  have hbias : restrictDown3x3s2Layer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_apply, hbias, zero_add]
  have hs (ci : Fin 9) (kh kw : Fin 3) :
      Conv2DLayer.samplePadded 2 0 w ci oh.1 kh.1 ow.1 kw.1 =
        w ci ⟨2 * oh.1 + kh.1, by omega⟩ ⟨2 * ow.1 + kw.1, by omega⟩ := by
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 w ci (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> (ext; simp; omega)
  have hs6 (ci : Fin 6) (kh kw : Fin 3) :
      Conv2DLayer.samplePadded 2 0 (fun (c : Fin 6) i j ↦ w ⟨c.1 + 1, by omega⟩ i j)
          ci oh.1 kh.1 ow.1 kw.1 =
        w ⟨ci.1 + 1, by omega⟩ ⟨2 * oh.1 + kh.1, by omega⟩ ⟨2 * ow.1 + kw.1, by omega⟩ := by
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 _ ci (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> (ext; simp; omega)
  have hs1 (k : Fin 9) (kh kw : Fin 3) :
      Conv2DLayer.samplePadded 2 0 (fun (_ : Fin 1) i j ↦ w k i j) 0 oh.1 kh.1 ow.1 kw.1 =
        w k ⟨2 * oh.1 + kh.1, by omega⟩ ⟨2 * ow.1 + kw.1, by omega⟩ := by
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 _ 0 (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> (ext; simp; omega)
  refine Fin.addCases (fun c6 ↦ ?_) (fun c10 ↦ ?_) co
  · rw [GridTensor.concat_inl, Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply, zero_add]
    rw [Fin.sum_univ_add (a := 1) (b := 8), Fin.sum_univ_one]
    have h0 : (∑ kh : Fin 3, ∑ kw : Fin 3,
        restrictDown3x3s2Layer.weight (Fin.castAdd 10 c6) (Fin.castAdd 8 0) kh kw *
          Conv2DLayer.samplePadded 2 0 w (Fin.castAdd 8 0) oh.1 kh.1 ow.1 kw.1) = 0 := by
      refine Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ ?_
      simp [restrictDown3x3s2Layer, c6.2]
    rw [h0, zero_add, Fin.sum_univ_add (a := 6) (b := 2)]
    have hhi : (∑ c2 : Fin 2, ∑ kh : Fin 3, ∑ kw : Fin 3,
        restrictDown3x3s2Layer.weight (Fin.castAdd 10 c6) (Fin.natAdd 1 (Fin.natAdd 6 c2)) kh kw *
          Conv2DLayer.samplePadded 2 0 w (Fin.natAdd 1 (Fin.natAdd 6 c2))
            oh.1 kh.1 ow.1 kw.1) = 0 := by
      refine Finset.sum_eq_zero fun c2 _ ↦ Finset.sum_eq_zero fun kh _ ↦
        Finset.sum_eq_zero fun kw _ ↦ ?_
      have hc6 : (Fin.castAdd 10 c6 : Fin 16).1 < 6 := c6.2
      have hnot : ¬ (1 ≤ (Fin.natAdd 1 (Fin.natAdd 6 c2) : Fin 9).1 ∧
          (Fin.natAdd 1 (Fin.natAdd 6 c2) : Fin 9).1 ≤ 6) := by
        simp [Fin.val_natAdd]; omega
      dsimp only [restrictDown3x3s2Layer]
      rw [dite_eq_left hc6, dite_eq_right hnot, zero_mul]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun ci _ ↦ Finset.sum_congr rfl fun kh _ ↦
      Finset.sum_congr rfl fun kw _ ↦ ?_
    rw [hs, hs6]
    have hc6 : (Fin.castAdd 10 c6 : Fin 16).1 < 6 := c6.2
    have hlo1 : 1 ≤ (Fin.natAdd 1 (Fin.castAdd 2 ci) : Fin 9).1 ∧
        (Fin.natAdd 1 (Fin.castAdd 2 ci) : Fin 9).1 ≤ 6 := by
      simp [Fin.val_natAdd, Fin.val_castAdd]; omega
    have hco_eq : (⟨(Fin.castAdd 10 c6 : Fin 16).1, hc6⟩ : Fin 6) = c6 := Fin.ext rfl
    have hci_eq : (⟨(Fin.natAdd 1 (Fin.castAdd 2 ci) : Fin 9).1 - 1, by omega⟩ : Fin 6) = ci :=
      Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd])
    have hw_eq : (Fin.natAdd 1 (Fin.castAdd 2 ci) : Fin 9) = ⟨ci.1 + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
    dsimp only [restrictDown3x3s2Layer]
    rw [dite_eq_left hc6, dite_eq_left hlo1, hco_eq, hci_eq, hw_eq]
  · rw [GridTensor.concat_inr]
    refine Fin.addCases (fun c1 ↦ ?_) (fun c9 ↦ ?_) c10
    · have hc1 : c1 = 0 := Subsingleton.elim c1 0
      subst hc1
      rw [GridTensor.concat_inl, Conv2DLayer.eval_apply, restrictResidualLayer_bias_zero 0,
        zero_add, Finset.sum_eq_single (7 : Fin 9), Fin.sum_univ_one]
      · refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦ ?_
        rw [hs, hs1]
        have hnot6 : ¬ ((Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1)) : Fin 16).1 < 6) := by decide
        have heq6 : (Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1)) : Fin 16).1 = 6 := rfl
        have h7 : (7 : Fin 9).1 = 7 := rfl
        dsimp only [restrictDown3x3s2Layer]
        rw [dite_eq_right hnot6, ite_eq_left heq6, ite_eq_left h7]
      · intro ci _ hne
        have hc : ci.1 ≠ 7 := fun h ↦ hne (Fin.ext h)
        have hnot6 : ¬ ((Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1)) : Fin 16).1 < 6) := by decide
        have heq6 : (Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1)) : Fin 16).1 = 6 := rfl
        refine Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ ?_
        dsimp only [restrictDown3x3s2Layer]
        rw [dite_eq_right hnot6, ite_eq_left heq6, ite_eq_right hc, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [GridTensor.concat_inr, Conv2DLayer.eval_apply, monotonePatchKernel_bias_zero c9,
        zero_add, Finset.sum_eq_single (8 : Fin 9), Fin.sum_univ_one]
      · refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦ ?_
        rw [hs, hs1]
        have hval : (Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 = 6 + (1 + c9.1) := by
          simp [Fin.val_natAdd]
        have hnot6 : ¬ ((Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 < 6) := by omega
        have hnot6' : (Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 ≠ 6 := by omega
        have hc_eq : (⟨(Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 - 7, by omega⟩ : Fin 9) = c9 :=
          Fin.ext (by dsimp; omega)
        have h8 : (8 : Fin 9).1 = 8 := rfl
        dsimp only [restrictDown3x3s2Layer]
        rw [dite_eq_right hnot6, ite_eq_right hnot6', ite_eq_left h8, hc_eq]
      · intro ci _ hne
        have hc : ci.1 ≠ 8 := fun h ↦ hne (Fin.ext h)
        have hval : (Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 = 6 + (1 + c9.1) := by
          simp [Fin.val_natAdd]
        have hnot6 : ¬ ((Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 < 6) := by omega
        have hnot6' : (Fin.natAdd 6 (Fin.natAdd 1 c9) : Fin 16).1 ≠ 6 := by omega
        refine Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ ?_
        dsimp only [restrictDown3x3s2Layer]
        rw [dite_eq_right hnot6, ite_eq_right hnot6', ite_eq_right hc, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private def drop7ChannelsLayer : Conv2DLayer (6 + (1 + 9)) 9 1 1 1 0 where
  weight co ci _ _ := if ci.1 = co.1 + 7 then 1 else 0
  bias _ := 0

private lemma drop7ChannelsLayer_bias_zero (c : Fin 9) :
    drop7ChannelsLayer.bias c = 0 := rfl

private lemma eval_drop7ChannelsLayer {n : ℕ}
    (υ_c : GridTensor 6 n n) (r_c : GridTensor 1 n n) (p_c : GridTensor 9 n n) :
    drop7ChannelsLayer.eval (hOut := n) (wOut := n) (υ_c.concat (r_c.concat p_c)) = p_c := by
  ext co i j
  have hbias : drop7ChannelsLayer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add, Finset.sum_eq_single ⟨co.1 + 7, by omega⟩]
  · have hidx : (⟨co.1 + 7, by omega⟩ : Fin (6 + (1 + 9))) =
        Fin.natAdd 6 (Fin.natAdd 1 co) := by ext; simp; omega
    rw [hidx, GridTensor.concat_inr, GridTensor.concat_inr]
    dsimp only [drop7ChannelsLayer]
    have heq : (Fin.natAdd 6 (Fin.natAdd 1 co) : Fin (6 + (1 + 9))).1 = co.1 + 7 := by
      simp; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), one_mul]
  · intro ci _ hne
    have h1 : ci.1 ≠ co.1 + 7 := fun h ↦ hne (Fin.ext h)
    simp [drop7ChannelsLayer, h1]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def restrictOut1x1Layer : Conv2DLayer ((6 + (1 + 9)) + 1) 9 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 = 0 then 0
    else if co.1 < 8 then (if ci.1 + 1 = co.1 then 1 else 0)
    else (if ci.1 = 16 then 1 else 0)
  bias _ := 0

private lemma eval_restrictOut1x1Layer {n : ℕ}
    (υ_c : GridTensor 6 n n) (r_c : GridTensor 1 n n) (p_c : GridTensor 9 n n)
    (obs_c : GridTensor 1 n n) :
    restrictOut1x1Layer.eval (hOut := n) (wOut := n)
      ((υ_c.concat (r_c.concat p_c)).concat obs_c) =
      (0 : GridTensor 1 n n).concat (υ_c.concat (r_c.concat obs_c)) := by
  ext co i j
  have hbias : restrictOut1x1Layer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  refine Fin.addCases (m := 1) (n := 8) (fun c1 ↦ ?_) (fun c8 ↦ ?_) co
  · have hc1 : c1 = 0 := Subsingleton.elim c1 0
    subst hc1
    rw [GridTensor.concat_inl]
    simp [restrictOut1x1Layer]
  · rw [GridTensor.concat_inr]
    refine Fin.addCases (m := 6) (n := 2) (fun c6 ↦ ?_) (fun c2 ↦ ?_) c8
    · have hco : (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9).1 = 1 + c6.1 := by
        simp [Fin.val_natAdd, Fin.val_castAdd]
      rw [GridTensor.concat_inl, Finset.sum_eq_single ⟨c6.1, by omega⟩]
      · have hidx : (⟨c6.1, by omega⟩ : Fin ((6 + (1 + 9)) + 1)) =
            Fin.castAdd 1 (Fin.castAdd (1 + 9) c6) := by ext; simp
        rw [hidx, GridTensor.concat_inl, GridTensor.concat_inl]
        have hci : (Fin.castAdd 1 (Fin.castAdd (1 + 9) c6) : Fin 17).1 + 1 =
            (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9).1 := by
          simp [Fin.val_natAdd, Fin.val_castAdd]; omega
        dsimp only [restrictOut1x1Layer]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hci, one_mul]
      · intro ci _ hne
        have h1 : ci.1 + 1 ≠ (Fin.natAdd 1 (Fin.castAdd 2 c6) : Fin 9).1 :=
          fun h ↦ hne (Fin.ext (by rw [hco] at h; dsimp; omega))
        dsimp only [restrictOut1x1Layer]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h1, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [GridTensor.concat_inr]
      refine Fin.addCases (m := 1) (n := 1) (fun c1' ↦ ?_) (fun c1'' ↦ ?_) c2
      · have hc1' : c1' = 0 := Subsingleton.elim c1' 0
        subst hc1'
        have hco : (Fin.natAdd 1 (Fin.natAdd 6 (Fin.castAdd 1 (0 : Fin 1))) : Fin 9).1 = 7 := rfl
        rw [GridTensor.concat_inl, Finset.sum_eq_single (6 : Fin 17)]
        · have hidx : (6 : Fin 17) =
              Fin.castAdd 1 (Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1))) := by decide
          rw [hidx, GridTensor.concat_inl, GridTensor.concat_inr, GridTensor.concat_inl]
          have h6 : (Fin.castAdd 1 (Fin.natAdd 6 (Fin.castAdd 9 (0 : Fin 1))) : Fin 17).1 + 1 =
              7 := rfl
          dsimp only [restrictOut1x1Layer]
          rw [hco, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left h6, one_mul]
        · intro ci _ hne
          have h1 : ci.1 + 1 ≠ 7 := fun h ↦ hne (Fin.ext (by omega))
          dsimp only [restrictOut1x1Layer]
          rw [hco, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right h1, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hc1'' : c1'' = 0 := Subsingleton.elim c1'' 0
        subst hc1''
        have hco : (Fin.natAdd 1 (Fin.natAdd 6 (Fin.natAdd 1 (0 : Fin 1))) : Fin 9).1 = 8 := rfl
        rw [GridTensor.concat_inr, Finset.sum_eq_single (16 : Fin 17)]
        · have hidx : (16 : Fin 17) = Fin.natAdd (6 + (1 + 9)) (0 : Fin 1) := by decide
          rw [hidx, GridTensor.concat_inr]
          have h16 : (Fin.natAdd (6 + (1 + 9)) (0 : Fin 1) : Fin 17).1 = 16 := rfl
          dsimp only [restrictOut1x1Layer]
          rw [hco, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left h16, one_mul]
        · intro ci _ hne
          have h1 : ci.1 ≠ 16 := fun h ↦ hne (Fin.ext h)
          dsimp only [restrictOut1x1Layer]
          rw [hco, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right h1, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Multi-resolution U-Net approximation of `vcmrRestrictStateOp` with constant parameter bound
`C_rest` independent of `M, ε, n_c`. -/
theorem exists_unet_approx_vcmrRestrictStateOp {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_rest : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n_c : ℕ),
      ∃ Ψ : MultilevelUNet 9 9 (2 * n_c + 1) (2 * n_c + 1) n_c n_c,
        Ψ.paramCount ≤ C_rest ∧
        ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1), s₁.inBox M →
          (Ψ.realize τ s₁ - vcmrRestrictStateOp s₁).supNorm ≤ ε := by
  obtain ⟨C_resi, hresi⟩ := exists_cnn_approx_fineResidual hτ
  obtain ⟨C_patch, hpatch⟩ := exists_cnn_approx_kuhnMax7PatchOp hτ
  let C_mid : ℕ := 17 * C_patch + 1700
  let C_top : ℕ := C_mid + 1312
  refine ⟨C_top + C_resi + 100, fun M ε hM hε n_c ↦ ?_⟩
  let M_res : ℝ := max (2 * M) (M + 8 * M ^ 2)
  have hM_res : 0 < M_res := by positivity
  let M_mid : ℝ := max (4 * (M_res + 1)) (2 * M)
  have hM_mid : 0 < M_mid := by positivity
  let f_s1 : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) →
      GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) :=
    fun s₁ ↦ restrictPre1x1Layer.eval (hOut := 2 * n_c + 1) (wOut := 2 * n_c + 1)
      (s₁.concat (fineResidualOp s₁))
  let f_down : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) → GridTensor (6 + (1 + 9)) n_c n_c :=
    fun w ↦ restrictDown3x3s2Layer.eval (hOut := n_c) (wOut := n_c) w
  let f_s3 : GridTensor (6 + (1 + 9)) n_c n_c → GridTensor 9 n_c n_c :=
    fun z ↦ restrictOut1x1Layer.eval (hOut := n_c) (wOut := n_c)
      (z.concat (kuhnMax7PatchOp (drop7ChannelsLayer.eval (hOut := n_c) (wOut := n_c) z)))
  have hdecomp : ∀ s₁, vcmrRestrictStateOp s₁ = f_s3 (f_down (f_s1 s₁)) := by
    intro s₁
    dsimp only [f_s1, f_down, f_s3, vcmrRestrictStateOp]
    rw [eval_restrictPre1x1Layer, eval_restrictDown3x3s2Layer, eval_drop7ChannelsLayer,
      eval_restrictOut1x1Layer]
    rfl
  have hf1_box : ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1),
      s₁.inBox M → (f_s1 s₁).inBox M_res := by
    intro s₁ hs₁ co i j
    dsimp only [f_s1]
    rw [eval_restrictPre1x1Layer]
    dsimp only
    split_ifs with h7 h8
    · exact (hs₁ ⟨co.1, by omega⟩ i j).trans
        ((by nlinarith : M ≤ M + 8 * M ^ 2).trans (le_max_right _ _))
    · exact (inBox_fineResidualOp hM.le s₁ hs₁ 0 i j).trans (le_max_right _ _)
    · calc
        |s₁ 8 i j - s₁ 0 i j| ≤ |s₁ 8 i j| + |s₁ 0 i j| := abs_sub _ _
        _ ≤ M + M := add_le_add (hs₁ 8 i j) (hs₁ 0 i j)
        _ = 2 * M := by ring
        _ ≤ M_res := le_max_left _ _
  have hf1_approx : ∀ δ > 0, ∃ Ψ₁ : MultilevelUNet 9 9 (2 * n_c + 1) (2 * n_c + 1)
      (2 * n_c + 1) (2 * n_c + 1),
      Ψ₁.paramCount ≤ C_resi + 100 ∧
      ∀ s₁ : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1), s₁.inBox M →
        (Ψ₁.realize τ s₁ - f_s1 s₁).supNorm ≤ δ := by
    intro δ hδ
    obtain ⟨Ψ_r, hrp, hrapp⟩ := hresi M δ hM hδ (2 * n_c + 1)
    let Ψ₁ : MultilevelUNet 9 9 (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) (2 * n_c + 1) :=
      .comp (.conv1 (.linear restrictPre1x1Layer)) (.skipConcat (.conv1 Ψ_r))
    refine ⟨Ψ₁, ?_, fun s₁ hs₁ ↦ ?_⟩
    · simp only [Ψ₁, MultilevelUNet.paramCount_comp, MultilevelUNet.paramCount_conv1,
        MultilevelUNet.paramCount_skipConcat, Conv2DNet.paramCount_linear,
        Conv2DLayer.paramCount_eq]
      omega
    · simp only [Ψ₁, MultilevelUNet.realize_comp, MultilevelUNet.realize_conv1,
        MultilevelUNet.realize_skipConcat, Conv2DNet.realize_linear, f_s1,
        eval_restrictPre1x1Layer, GridTensor.supNorm_sub_le_iff hδ.le]
      intro co i j
      split_ifs with h7 h8
      · rw [sub_self, abs_zero]; exact hδ.le
      · simpa using (GridTensor.supNorm_sub_le_iff hδ.le _ _).mp (hrapp s₁ hs₁) 0 i j
      · rw [sub_self, abs_zero]; exact hδ.le
  have hfdown_box : ∀ w : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1),
      w.inBox (M_res + 1) → (f_down w).inBox M_mid := by
    intro w hw
    dsimp only [f_down]
    rw [eval_restrictDown3x3s2Layer]
    have hυ : GridTensor.inBox (M_res + 1) (fun (c : Fin 6) i j ↦ w ⟨c.1 + 1, by omega⟩ i j) :=
      fun c i j ↦ hw ⟨c.1 + 1, by omega⟩ i j
    have hm1 : M_res + 1 ≤ M_mid := by
      dsimp [M_mid]; linarith [le_max_left (4 * (M_res + 1)) (2 * M)]
    have hm2 : 4 * (M_res + 1) ≤ M_mid := le_max_left _ _
    have h1 := GridTensor.inBox_mono hm1
      (inBox_eval_coarsenTriangleKernel (n_c := n_c) (by positivity) hυ)
    have h2 := GridTensor.inBox_mono hm2
      (inBox_eval_restrictResidualLayer (n_c := n_c) (by positivity) (fun _ i j ↦ hw 7 i j))
    have h3 := GridTensor.inBox_mono hm1
      (inBox_eval_monotonePatchKernel (n_c := n_c) (fun _ i j ↦ hw 8 i j))
    exact GridTensor.inBox_concat h1 (GridTensor.inBox_concat h2 h3)
  have hfs3_cont : Continuous f_s3 := by
    have heval {m : ℕ} (k : Fin m) (a b : Fin n_c) :
        Continuous fun t : GridTensor m n_c n_c ↦ t k a b :=
      (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply k))
    refine continuous_pi fun co ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
    dsimp only [f_s3]
    simp_rw [Conv2DLayer.eval_1x1]
    refine continuous_const.add (continuous_sum_fin _ fun ci ↦ continuous_const.mul ?_)
    refine Fin.addCases (m := 16) (n := 1) (fun c16 ↦ ?_) (fun c1 ↦ ?_) ci
    · simp only [GridTensor.concat_inl]
      exact heval c16 oh ow
    · simp only [GridTensor.concat_inr]
      exact (heval c1 oh ow).comp
        (continuous_kuhnMax7PatchOp.comp (Conv2DLayer.continuous_eval drop7ChannelsLayer))
  have hfs3_approx : ∀ δ > 0, ∃ Ψ₃ : MultilevelUNet (6 + (1 + 9)) 9 n_c n_c n_c n_c,
      Ψ₃.paramCount ≤ C_mid ∧
      ∀ z : GridTensor (6 + (1 + 9)) n_c n_c, z.inBox (M_mid + 1) →
        (Ψ₃.realize τ z - f_s3 z).supNorm ≤ δ := by
    intro δ hδ
    obtain ⟨Ψ_p, hpp, hpapp⟩ := hpatch (M_mid + 1) δ (by positivity) hδ n_c
    let Ψ_branch := Conv2DNet.prependRight1x1ZeroBias drop7ChannelsLayer Ψ_p
    let Ψ₃ : MultilevelUNet (6 + (1 + 9)) 9 n_c n_c n_c n_c :=
      .comp (.conv1 (.linear restrictOut1x1Layer)) (.skipConcat (.conv1 Ψ_branch))
    refine ⟨Ψ₃, ?_, fun z hz ↦ ?_⟩
    · have hpre := Conv2DNet.paramCount_prependRight1x1ZeroBias_le_mul (by omega)
        drop7ChannelsLayer Ψ_p
      simp only [Ψ₃, Ψ_branch, MultilevelUNet.paramCount_comp, MultilevelUNet.paramCount_conv1,
        MultilevelUNet.paramCount_skipConcat, Conv2DNet.paramCount_linear,
        Conv2DLayer.paramCount_eq, C_mid]
      omega
    · simp only [Ψ₃, Ψ_branch, MultilevelUNet.realize_comp, MultilevelUNet.realize_conv1,
        MultilevelUNet.realize_skipConcat, Conv2DNet.realize_linear,
        Conv2DNet.realize_prependRight1x1ZeroBias _ _ drop7ChannelsLayer_bias_zero,
        f_s3, GridTensor.supNorm_sub_le_iff hδ.le]
      intro co oh ow
      rw [Conv2DLayer.eval_1x1, Conv2DLayer.eval_1x1]
      have hb : restrictOut1x1Layer.bias co = 0 := rfl
      rw [hb, zero_add, zero_add, Fin.sum_univ_add (a := 16) (b := 1),
        Fin.sum_univ_add (a := 16) (b := 1), Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [GridTensor.concat_inl, GridTensor.concat_inr]
      have hw16 : restrictOut1x1Layer.weight co (Fin.natAdd 16 0) 0 0 =
          if co.1 = 0 then 0 else if co.1 < 8 then 0 else 1 := by
        dsimp only [restrictOut1x1Layer]
        have hval : (Fin.natAdd 16 (0 : Fin 1) : Fin ((6 + (1 + 9)) + 1)).1 = 16 := rfl
        rw [hval]
        split_ifs <;> first | rfl | omega
      rw [hw16]
      have hdrop_box :
          (drop7ChannelsLayer.eval (hOut := n_c) (wOut := n_c) z).inBox (M_mid + 1) := by
        intro c9 i j
        have hdb : drop7ChannelsLayer.bias c9 = 0 := rfl
        rw [Conv2DLayer.eval_1x1, hdb, zero_add, Finset.sum_eq_single ⟨c9.1 + 7, by omega⟩]
        · simp only [drop7ChannelsLayer, ↓reduceIte, one_mul]
          exact hz _ i j
        · intro ci _ hne
          have h1 : ci.1 ≠ c9.1 + 7 := fun h ↦ hne (Fin.ext h)
          simp [drop7ChannelsLayer, h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hp_err := (GridTensor.supNorm_sub_le_iff hδ.le _ _).mp
        (hpapp _ hdrop_box) 0 oh ow
      split_ifs with h0 h8
      · simp only [zero_mul, add_zero, sub_self, abs_zero]; exact hδ.le
      · simp only [zero_mul, add_zero, sub_self, abs_zero]; exact hδ.le
      · ring_nf at hp_err ⊢
        simpa using hp_err
  have hfdown_cont : Continuous f_down := Conv2DLayer.continuous_eval restrictDown3x3s2Layer
  have htop_approx : ∀ δ > 0, ∃ Ψ_top : MultilevelUNet 9 9
      (2 * n_c + 1) (2 * n_c + 1) n_c n_c,
      Ψ_top.paramCount ≤ C_top ∧
      ∀ w : GridTensor 9 (2 * n_c + 1) (2 * n_c + 1), w.inBox (M_res + 1) →
        (Ψ_top.realize τ w - f_s3 (f_down w)).supNorm ≤ δ := by
    intro δ hδ
    obtain ⟨Ψ_t, htp, htapp⟩ := exists_unet_approx_comp_le (C_f := 1312)
      (by positivity : 0 < M_res + 1) hM_mid
      hfdown_box hfs3_cont.continuousOn
      (fun _ hη ↦ ⟨.down3x3s2 restrictDown3x3s2Layer,
        by simp [Conv2DLayer.paramCount_eq],
        fun w _ ↦ by
          simp only [MultilevelUNet.realize_down3x3s2, f_down, sub_self, GridTensor.supNorm_zero]
          exact hη.le⟩)
      hfs3_approx δ hδ
    exact ⟨Ψ_t, htp.trans (by dsimp [C_top]; omega), htapp⟩
  obtain ⟨Ψ, hparam, happrox⟩ := exists_unet_approx_comp_le hM hM_res
    hf1_box (hfs3_cont.comp hfdown_cont).continuousOn
    hf1_approx htop_approx ε hε
  refine ⟨Ψ, hparam, fun s₁ hs₁ ↦ ?_⟩
  rw [hdecomp]
  exact happrox s₁ hs₁

/-- Exact fine-grid prolongation + skip-addition operator
`s₁.concat s_c' ↦ [u₁ + P *ᵥ e_c, υ, f, obs]` (`main.tex` line 867). -/
noncomputable def vcmrProlongateAddOp {n_c : ℕ}
    (z : GridTensor (9 + 9) (2 * n_c + 1) (2 * n_c + 1)) :
    GridTensor 9 (2 * n_c + 1) (2 * n_c + 1) :=
  fun co i j ↦ if co.1 = 0 then z 0 i j + z 9 i j else z ⟨co.1, by omega⟩ i j

/-- 1x1 convolutional layer extracting channel `0` from a 9-channel grid tensor. -/
def selectCoarseCh0Layer : Conv2DLayer 9 1 1 1 1 0 where
  weight _ ci _ _ := if ci.1 = 0 then 1 else 0
  bias _ := 0

lemma eval_selectCoarseCh0Layer {n_c : ℕ} (s_c : GridTensor 9 n_c n_c) :
    selectCoarseCh0Layer.eval (hOut := n_c) (wOut := n_c) s_c = fun _ i j ↦ s_c 0 i j := by
  ext c oh ow
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hbias : selectCoarseCh0Layer.bias 0 = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add, Finset.sum_eq_single (0 : Fin 9)]
  · simp [selectCoarseCh0Layer]
  · intro ci _ hne
    simp [selectCoarseCh0Layer, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- 1x1 convolutional layer adding the 1-channel prolonged coarse-grid correction `p_f` into
channel `0` of the 9-channel fine state `s₁`. -/
def prolongateAddOutLayer : Conv2DLayer (9 + 1) 9 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 = 0 then (if ci.1 = 0 ∨ ci.1 = 9 then 1 else 0)
    else (if ci.1 = co.1 then 1 else 0)
  bias _ := 0

lemma eval_prolongateAddOutLayer {n : ℕ}
    (s₁ : GridTensor 9 n n) (p_f : GridTensor 1 n n) :
    prolongateAddOutLayer.eval (hOut := n) (wOut := n) (s₁.concat p_f) =
      fun co i j ↦ if co.1 = 0 then s₁ 0 i j + p_f 0 i j else s₁ ⟨co.1, by omega⟩ i j := by
  ext co i j
  have hbias : prolongateAddOutLayer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  split_ifs with h0
  · rw [Fin.sum_univ_add (a := 9) (b := 1), Fin.sum_univ_one]
    have hfirst : (∑ ci : Fin 9, prolongateAddOutLayer.weight co (Fin.castAdd 1 ci) 0 0 *
        (s₁.concat p_f) (Fin.castAdd 1 ci) i j) = s₁ 0 i j := by
      rw [Finset.sum_eq_single (0 : Fin 9)]
      · rw [GridTensor.concat_inl]
        simp [prolongateAddOutLayer, h0]
      · intro ci _ hne
        have hci0 : ci.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hci9 : ci.1 ≠ 9 := by omega
        dsimp only [prolongateAddOutLayer]
        simp [h0, hci0, hci9]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlast : prolongateAddOutLayer.weight co (Fin.natAdd 9 0) 0 0 *
        (s₁.concat p_f) (Fin.natAdd 9 0) i j = p_f 0 i j := by
      rw [GridTensor.concat_inr]
      dsimp only [prolongateAddOutLayer]
      have h9 : (Fin.natAdd 9 (0 : Fin 1) : Fin (9 + 1)).1 = 9 := rfl
      rw [h0, h9]
      simp
    rw [hfirst, hlast]
  · rw [Finset.sum_eq_single (Fin.castAdd 1 co)]
    · rw [GridTensor.concat_inl]
      dsimp only [prolongateAddOutLayer]
      have hco : (Fin.castAdd 1 co : Fin (9 + 1)).1 = co.1 := rfl
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hco,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    · intro ci _ hne
      have h1 : ci.1 ≠ co.1 := fun h ↦ hne (Fin.ext (by simp_all))
      dsimp only [prolongateAddOutLayer]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm

end VCycleOperators

end Papers.arxiv_2504_05026
