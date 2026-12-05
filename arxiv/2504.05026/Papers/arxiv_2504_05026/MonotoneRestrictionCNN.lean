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

public import Papers.arxiv_2504_05026.CNNBuildingBlocks
public import Papers.arxiv_2504_05026.Expressivity
public import Papers.arxiv_2504_05026.KuhnMultigrid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CNN Expressivity for the Monotone Restriction Operator

This module formalizes `Theorem \ref{theorem: CNN for monotone restriction}` (`main.tex`
Appendix A, lines 771–814) of Martin Eigel, Cosmas Heiß, and Janina E. Schütte,
*Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `monotonePatchKernel`: exact `3 × 3` stride-`2`, padding-`0` patch-extraction kernel
  `K ∈ ℝ^{1 × 9 × 3 × 3}` (`81 + 9 = 90` parameters) mapping a fine grid tensor
  `φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)` to its `9` surrounding fine-grid values on the
  coarse grid `GridTensor 9 n_c n_c`.
* `eval_monotonePatchKernel` and `inBox_eval_monotonePatchKernel`: exact coordinate formula and
  hypercube bound preservation.
* `exists_cnn_approx_monotoneRestriction`: `Theorem \ref{theorem: CNN for monotone restriction}` —
  there exists a universal constant `C : ℕ` (independent of `M, ε, n_c`) such that for every
  `M > 0`, `ε > 0`, and `n_c ∈ ℕ`, there exist a pointwise `Conv2DNet 9 1` `Ψ` and kernel
  `K = monotonePatchKernel` with `Ψ.paramCount + K.paramCount ≤ C` satisfying
  `‖(Ψ ∘ *^{2s}_K)(φ) - R_ℓ^{\max}(φ)‖_{L^∞([-M, M]^{(2 n_c + 1) × (2 n_c + 1)})} ≤ ε`.
* `exists_cnn_approx_kuhnHierarchy_restriction`: direct instantiation on `kuhnGridHierarchy n₀ L`
  for every level `ℓ = 0, …, L - 1`.
-/

public section

namespace Papers.arxiv_2504_05026

/-! ### 1. Two-Strided `3 × 3` Patch Extraction Kernel `K ∈ ℝ^{1 × 9 × 3 × 3}` -/

section PatchKernel

/-- Two-strided `3 × 3` patch-extraction kernel `K : Conv2DLayer 1 9 3 3 2 0` (`main.tex` line
780): output channel `3 * a + b` (`a, b ∈ {0, 1, 2}`) places weight `1` at `(a, b)` and `0`
elsewhere, mapping `GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)` to `GridTensor 9 n_c n_c`. -/
def monotonePatchKernel : Conv2DLayer 1 9 3 3 2 0 where
  weight co _ kh kw := if co.1 = 3 * kh.1 + kw.1 then 1 else 0
  bias _ := 0

/-- Exact parameter count `90` (`81` weights + `9` zero biases) of `monotonePatchKernel`. -/
theorem monotonePatchKernel_paramCount : monotonePatchKernel.paramCount = 90 := by
  simp [Conv2DLayer.paramCount_eq]

/-- Exact evaluation of `monotonePatchKernel`: channel `co` at coarse node `(oh, ow)` equals
`φ 0 (2 * oh + co / 3) (2 * ow + co % 3)`. -/
theorem eval_monotonePatchKernel {n_c : ℕ}
    (φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1))
    (co : Fin 9) (oh ow : Fin n_c) :
    monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) φ co oh ow =
      φ 0 ⟨2 * oh.1 + co.1 / 3, by omega⟩ ⟨2 * ow.1 + co.1 % 3, by omega⟩ := by
  let kh₀ : Fin 3 := ⟨co.1 / 3, by omega⟩
  let kw₀ : Fin 3 := ⟨co.1 % 3, by omega⟩
  have hbias : monotonePatchKernel.bias co = 0 := rfl
  rw [Conv2DLayer.eval_apply, hbias, zero_add, Fin.sum_univ_one]
  rw [Finset.sum_eq_single kh₀, Finset.sum_eq_single kw₀]
  · have hco_eq : co.1 = 3 * kh₀.1 + kw₀.1 := by dsimp [kh₀, kw₀]; omega
    simp only [monotonePatchKernel, hco_eq, ↓reduceIte, one_mul]
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 φ 0 (by omega)
      (by dsimp [kh₀]; omega) (by omega) (by dsimp [kw₀]; omega)]
    congr 1 <;> (ext; dsimp [kh₀, kw₀]; omega)
  · intro kw _ hne
    have hneq : co.1 ≠ 3 * kh₀.1 + kw.1 := by
      intro heq
      apply hne
      ext
      dsimp [kh₀, kw₀] at heq ⊢
      omega
    simp [monotonePatchKernel, hneq]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro kh _ hne
    refine Finset.sum_eq_zero fun kw _ ↦ ?_
    have hneq : co.1 ≠ 3 * kh.1 + kw.1 := by
      intro heq
      apply hne
      ext
      dsimp [kh₀] at heq ⊢
      omega
    simp [monotonePatchKernel, hneq]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `monotonePatchKernel.eval` preserves compact hypercube bounds `inBox M`. -/
theorem inBox_eval_monotonePatchKernel {n_c : ℕ} {M : ℝ}
    {φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)} (hφ : φ.inBox M) :
    (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) φ).inBox M := by
  intro co oh ow
  rw [eval_monotonePatchKernel]
  exact hφ 0 _ _

end PatchKernel

/-! ### 2. Binary-Tree Maximum Reduction over the 7 Kuhn-Support Channels -/

section Max7Reduction

/-- Zero-bias `1 × 1` selector `9 → 8` routing the `7` Kuhn-support channels
`{(0,0), (0,1), (1,0), (1,1), (1,2), (2,1), (2,2)}` (`co ∈ {0, 1, 3, 4, 5, 7, 8}`, excluding the
anti-diagonal channels `2 = (0, 2)` and `6 = (2, 0)`) into `8` channels `(0, 1, 3, 4, 5, 7, 8, 8)`
for a balanced `8 → 4 → 2 → 1` pairwise `max` tree. -/
private def kuhnSelect8Layer : Conv2DLayer 9 8 1 1 1 0 where
  weight co ci _ _ :=
    let target : ℕ :=
      if co.1 = 0 then 0
      else if co.1 = 1 then 1
      else if co.1 = 2 then 3
      else if co.1 = 3 then 4
      else if co.1 = 4 then 5
      else if co.1 = 5 then 7
      else 8
    if ci.1 = target then 1 else 0
  bias _ := 0

private lemma kuhnSelect8Layer_bias_zero (c : Fin 8) : kuhnSelect8Layer.bias c = 0 := rfl

private lemma eval_kuhnSelect8Layer {n_c : ℕ} (z : GridTensor 9 n_c n_c)
    (co : Fin 8) (oh ow : Fin n_c) :
    kuhnSelect8Layer.eval (hOut := n_c) (wOut := n_c) z co oh ow =
      if co.1 = 0 then z 0 oh ow
      else if co.1 = 1 then z 1 oh ow
      else if co.1 = 2 then z 3 oh ow
      else if co.1 = 3 then z 4 oh ow
      else if co.1 = 4 then z 5 oh ow
      else if co.1 = 5 then z 7 oh ow
      else z 8 oh ow := by
  rw [Conv2DLayer.eval_1x1, kuhnSelect8Layer_bias_zero, zero_add]
  fin_cases co <;> dsimp only
  · rw [Finset.sum_eq_single (0 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (1 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 1 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (3 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 3 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (4 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 4 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (5 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 5 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (7 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 7 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (8 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 8 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single (8 : Fin 9)]
    · simp [kuhnSelect8Layer]
    · intro b _ hne; have : b.1 ≠ 8 := fun h ↦ hne (Fin.ext h); simp [kuhnSelect8Layer, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma inBox_eval_kuhnSelect8Layer {n_c : ℕ} {M : ℝ} {z : GridTensor 9 n_c n_c}
    (hz : z.inBox M) :
    (kuhnSelect8Layer.eval (hOut := n_c) (wOut := n_c) z).inBox M := by
  intro co oh ow
  rw [eval_kuhnSelect8Layer]
  split_ifs
  · exact hz 0 oh ow
  · exact hz 1 oh ow
  · exact hz 3 oh ow
  · exact hz 4 oh ow
  · exact hz 5 oh ow
  · exact hz 7 oh ow
  · exact hz 8 oh ow

/-- Pairwise maximum map `GridTensor (2 + 2) H W → GridTensor (1 + 1) H W`. -/
private def pairMax4To2 {H W : ℕ} (x : GridTensor (2 + 2) H W) : GridTensor (1 + 1) H W :=
  GridTensor.concat
    (fun _ i j ↦ max (x 0 i j) (x 1 i j))
    (fun _ i j ↦ max (x 2 i j) (x 3 i j))

private lemma abs_max_le_of_abs_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |max a b| ≤ M := by
  rw [abs_le] at ha hb ⊢
  exact ⟨ha.1.trans (le_max_left a b), max_le ha.2 hb.2⟩

private lemma inBox_pairMax4To2 {H W : ℕ} {M : ℝ} {x : GridTensor (2 + 2) H W}
    (hx : x.inBox M) : (pairMax4To2 x).inBox M := by
  refine GridTensor.inBox_concat (fun _ i j ↦ ?_) (fun _ i j ↦ ?_)
  · exact abs_max_le_of_abs_le (hx 0 i j) (hx 1 i j)
  · exact abs_max_le_of_abs_le (hx 2 i j) (hx 3 i j)

private lemma continuous_pairMax4To2 {H W : ℕ} :
    Continuous (pairMax4To2 (H := H) (W := W)) := by
  refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hx : ∀ k : Fin 4, Continuous fun x : GridTensor 4 H W ↦ x k i j :=
    fun k ↦ (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  refine Fin.addCases (fun c0 ↦ ?_) (fun c1 ↦ ?_) c
  · simp only [pairMax4To2, GridTensor.concat_inl]; exact (hx 0).max (hx 1)
  · simp only [pairMax4To2, GridTensor.concat_inr]; exact (hx 2).max (hx 3)

private lemma exists_cnn_approx_pairMax4To2 {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C₄₂ : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n_c : ℕ),
      ∃ Ψ : Conv2DNet (2 + 2) (1 + 1),
        Ψ.paramCount ≤ C₄₂ ∧
        Ψ.depth = 2 ∧
        Ψ.IsPointwise ∧
        ∀ x : GridTensor (2 + 2) n_c n_c, x.inBox M →
          (Ψ.realize τ x - pairMax4To2 x).supNorm ≤ ε := by
  refine ⟨(4 + 9 + 9 + 2) * (9 + 9), fun M ε hM hε n_c ↦ ?_⟩
  obtain ⟨Ψ₁, hp₁, hpt₁, hd₁, happ₁⟩ := exists_cnn_approx_max hτ hε hM n_c
  have hd_eq : Ψ₁.depth = Ψ₁.depth := rfl
  let Ψ := Conv2DNet.parallelPointwise hpt₁ hpt₁ hd_eq
  have hparam : Ψ.paramCount ≤ (4 + 9 + 9 + 2) * (9 + 9) := by
    have h1 := Conv2DNet.paramCount_parallelPointwise_le hpt₁ hpt₁ hd_eq
    rw [hp₁] at h1
    exact h1
  refine ⟨Ψ, hparam, (Conv2DNet.depth_parallelPointwise hpt₁ hpt₁ hd_eq).trans hd₁,
    Conv2DNet.isPointwise_parallelPointwise hpt₁ hpt₁ hd_eq, fun x hx ↦ ?_⟩
  let xL : GridTensor 2 n_c n_c := fun c i j ↦ x (Fin.castAdd 2 c) i j
  let xR : GridTensor 2 n_c n_c := fun c i j ↦ x (Fin.natAdd 2 c) i j
  have hx_eq : x = xL.concat xR := by
    ext c i j
    refine Fin.addCases (fun c2 ↦ ?_) (fun c2 ↦ ?_) c
    · simp [xL, GridTensor.concat_inl]
    · rw [GridTensor.concat_inr]
  rw [hx_eq, Conv2DNet.realize_parallelPointwise, GridTensor.supNorm_sub_le_iff hε.le]
  intro co i j
  refine Fin.addCases (fun c0 ↦ ?_) (fun c1 ↦ ?_) co
  · have hc0 : c0 = 0 := Subsingleton.elim c0 0
    subst hc0
    rw [ ← hx_eq, pairMax4To2, GridTensor.concat_inl, GridTensor.concat_inl]
    let u0 : GridTensor 1 n_c n_c := fun _ p q ↦ x 0 p q
    let u1 : GridTensor 1 n_c n_c := fun _ p q ↦ x 1 p q
    have hcat : xL = u0.concat u1 := by
      ext c p q; fin_cases c <;> rfl
    rw [hcat]
    exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
      (happ₁ u0 u1 (fun _ p q ↦ hx 0 p q) (fun _ p q ↦ hx 1 p q)) 0 i j
  · have hc1 : c1 = 0 := Subsingleton.elim c1 0
    subst hc1
    rw [← hx_eq, pairMax4To2, GridTensor.concat_inr, GridTensor.concat_inr]
    let u2 : GridTensor 1 n_c n_c := fun _ p q ↦ x 2 p q
    let u3 : GridTensor 1 n_c n_c := fun _ p q ↦ x 3 p q
    have hcat : xR = u2.concat u3 := by
      ext c p q; fin_cases c <;> rfl
    rw [hcat]
    exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
      (happ₁ u2 u3 (fun _ p q ↦ hx 2 p q) (fun _ p q ↦ hx 3 p q)) 0 i j

/-- Pairwise maximum map `GridTensor (4 + 4) H W → GridTensor (2 + 2) H W`. -/
private def pairMax8To4 {H W : ℕ} (x : GridTensor (4 + 4) H W) : GridTensor (2 + 2) H W :=
  GridTensor.concat
    (pairMax4To2 (fun c i j ↦ x (Fin.castAdd 4 c) i j))
    (pairMax4To2 (fun c i j ↦ x (Fin.natAdd 4 c) i j))

private lemma inBox_pairMax8To4 {H W : ℕ} {M : ℝ} {x : GridTensor (4 + 4) H W}
    (hx : x.inBox M) : (pairMax8To4 x).inBox M :=
  GridTensor.inBox_concat
    (inBox_pairMax4To2 fun c i j ↦ hx (Fin.castAdd 4 c) i j)
    (inBox_pairMax4To2 fun c i j ↦ hx (Fin.natAdd 4 c) i j)

private lemma exists_cnn_approx_pairMax8To4 {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C₈₄ : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n_c : ℕ),
      ∃ Ψ : Conv2DNet (4 + 4) (2 + 2),
        Ψ.paramCount ≤ C₈₄ ∧
        ∀ x : GridTensor (4 + 4) n_c n_c, x.inBox M →
          (Ψ.realize τ x - pairMax8To4 x).supNorm ≤ ε := by
  obtain ⟨C₄₂, h42⟩ := exists_cnn_approx_pairMax4To2 hτ
  refine ⟨(8 + C₄₂ + C₄₂ + 4) * (C₄₂ + C₄₂), fun M ε hM hε n_c ↦ ?_⟩
  obtain ⟨Ψ₄₂, hp, hd, hpt, happ⟩ := h42 M ε hM hε n_c
  have hd_eq : Ψ₄₂.depth = Ψ₄₂.depth := rfl
  let Ψ := Conv2DNet.parallelPointwise hpt hpt hd_eq
  have hparam : Ψ.paramCount ≤ (8 + C₄₂ + C₄₂ + 4) * (C₄₂ + C₄₂) := by
    have h1 := Conv2DNet.paramCount_parallelPointwise_le hpt hpt hd_eq
    have hsum : Ψ₄₂.paramCount + Ψ₄₂.paramCount ≤ C₄₂ + C₄₂ := add_le_add hp hp
    have hleft : (2 + 2) + (2 + 2) + Ψ₄₂.paramCount + Ψ₄₂.paramCount + 2 ≤
        8 + C₄₂ + C₄₂ + 4 := by omega
    exact h1.trans (Nat.mul_le_mul hleft hsum)
  refine ⟨Ψ, hparam, fun x hx ↦ ?_⟩
  let xL : GridTensor 4 n_c n_c := fun c i j ↦ x (Fin.castAdd 4 c) i j
  let xR : GridTensor 4 n_c n_c := fun c i j ↦ x (Fin.natAdd 4 c) i j
  have hx_eq : x = xL.concat xR := by
    ext c i j
    refine Fin.addCases (fun c4 ↦ ?_) (fun c4 ↦ ?_) c
    · simp [xL, GridTensor.concat_inl]
    · rw [GridTensor.concat_inr]
  rw [hx_eq, Conv2DNet.realize_parallelPointwise, GridTensor.supNorm_sub_le_iff hε.le]
  intro co i j
  refine Fin.addCases (fun c2 ↦ ?_) (fun c2 ↦ ?_) co
  · rw [← hx_eq, pairMax8To4, GridTensor.concat_inl, GridTensor.concat_inl]
    exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
      (happ xL fun c p q ↦ hx (Fin.castAdd 4 c) p q) c2 i j
  · rw [← hx_eq, pairMax8To4, GridTensor.concat_inr, GridTensor.concat_inr]
    exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
      (happ xR fun c p q ↦ hx (Fin.natAdd 4 c) p q) c2 i j

/-- Exact 7-channel Kuhn maximum operator `GridTensor 9 n_c n_c → GridTensor 1 n_c n_c`
computing `max {z 0, z 1, z 3, z 4, z 5, z 7, z 8}` coordinatewise. -/
def kuhnMax7PatchOp {n_c : ℕ} (z : GridTensor 9 n_c n_c) : GridTensor 1 n_c n_c :=
  fun _ oh ow ↦
    max (z 0 oh ow)
      (max (z 1 oh ow)
        (max (z 3 oh ow)
          (max (z 4 oh ow)
            (max (z 5 oh ow)
              (max (z 7 oh ow) (z 8 oh ow))))))

/-- Coordinatewise unfolding of `kuhnMax7PatchOp`. -/
theorem kuhnMax7PatchOp_apply {n_c : ℕ} (z : GridTensor 9 n_c n_c)
    (c : Fin 1) (oh ow : Fin n_c) :
    kuhnMax7PatchOp z c oh ow =
      max (z 0 oh ow)
        (max (z 1 oh ow)
          (max (z 3 oh ow)
            (max (z 4 oh ow)
              (max (z 5 oh ow)
                (max (z 7 oh ow) (z 8 oh ow)))))) := by
  rw [kuhnMax7PatchOp]

/-- Continuity of `kuhnMax7PatchOp`. -/
theorem continuous_kuhnMax7PatchOp {n_c : ℕ} :
    Continuous (kuhnMax7PatchOp (n_c := n_c)) := by
  refine continuous_pi fun _ ↦ continuous_pi fun oh ↦ continuous_pi fun ow ↦ ?_
  have hz : ∀ k : Fin 9, Continuous fun z : GridTensor 9 n_c n_c ↦ z k oh ow :=
    fun k ↦ (continuous_apply ow).comp ((continuous_apply oh).comp (continuous_apply k))
  dsimp only [kuhnMax7PatchOp]
  exact (hz 0).max ((hz 1).max ((hz 3).max ((hz 4).max ((hz 5).max ((hz 7).max (hz 8))))))

/-- `kuhnMax7PatchOp` preserves compact hypercube bounds `inBox M`. -/
theorem inBox_kuhnMax7PatchOp {n_c : ℕ} {M : ℝ} {z : GridTensor 9 n_c n_c}
    (hz : z.inBox M) : (kuhnMax7PatchOp z).inBox M := by
  intro _ oh ow
  dsimp only [kuhnMax7PatchOp]
  exact abs_max_le_of_abs_le (hz 0 oh ow)
    (abs_max_le_of_abs_le (hz 1 oh ow)
      (abs_max_le_of_abs_le (hz 3 oh ow)
        (abs_max_le_of_abs_le (hz 4 oh ow)
          (abs_max_le_of_abs_le (hz 5 oh ow)
            (abs_max_le_of_abs_le (hz 7 oh ow) (hz 8 oh ow))))))

/-- Exact tree-reduction identity: applying `kuhnSelect8Layer`, `pairMax8To4`, `pairMax4To2`, and
binary `max` equals `kuhnMax7PatchOp`. -/
private lemma treeMax8_eq_kuhnMax7PatchOp {n_c : ℕ} (z : GridTensor 9 n_c n_c) :
    let z8 := kuhnSelect8Layer.eval (hOut := n_c) (wOut := n_c) z
    let z4 := pairMax8To4 z8
    let z2 := pairMax4To2 z4
    (fun (_ : Fin 1) oh ow ↦ max (z2 0 oh ow) (z2 1 oh ow)) = kuhnMax7PatchOp z := by
  intro z8 z4 z2
  ext c oh ow
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  have hz8_0 : z8 0 oh ow = z 0 oh ow := eval_kuhnSelect8Layer z 0 oh ow
  have hz8_1 : z8 1 oh ow = z 1 oh ow := eval_kuhnSelect8Layer z 1 oh ow
  have hz8_2 : z8 2 oh ow = z 3 oh ow := eval_kuhnSelect8Layer z 2 oh ow
  have hz8_3 : z8 3 oh ow = z 4 oh ow := eval_kuhnSelect8Layer z 3 oh ow
  have hz8_4 : z8 4 oh ow = z 5 oh ow := eval_kuhnSelect8Layer z 4 oh ow
  have hz8_5 : z8 5 oh ow = z 7 oh ow := eval_kuhnSelect8Layer z 5 oh ow
  have hz8_6 : z8 6 oh ow = z 8 oh ow := eval_kuhnSelect8Layer z 6 oh ow
  have hz8_7 : z8 7 oh ow = z 8 oh ow := eval_kuhnSelect8Layer z 7 oh ow
  have hz4_0 : z4 0 oh ow = max (z 0 oh ow) (z 1 oh ow) := by
    change (pairMax8To4 z8) (Fin.castAdd 2 (Fin.castAdd 1 (0 : Fin 1))) oh ow = _
    rw [pairMax8To4, GridTensor.concat_inl, pairMax4To2, GridTensor.concat_inl]
    exact congrArg₂ max hz8_0 hz8_1
  have hz4_1 : z4 1 oh ow = max (z 3 oh ow) (z 4 oh ow) := by
    change (pairMax8To4 z8) (Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1))) oh ow = _
    rw [pairMax8To4, GridTensor.concat_inl, pairMax4To2, GridTensor.concat_inr]
    exact congrArg₂ max hz8_2 hz8_3
  have hz4_2 : z4 2 oh ow = max (z 5 oh ow) (z 7 oh ow) := by
    change (pairMax8To4 z8) (Fin.natAdd 2 (Fin.castAdd 1 (0 : Fin 1))) oh ow = _
    rw [pairMax8To4, GridTensor.concat_inr, pairMax4To2, GridTensor.concat_inl]
    exact congrArg₂ max hz8_4 hz8_5
  have hz4_3 : z4 3 oh ow = max (z 8 oh ow) (z 8 oh ow) := by
    change (pairMax8To4 z8) (Fin.natAdd 2 (Fin.natAdd 1 (0 : Fin 1))) oh ow = _
    rw [pairMax8To4, GridTensor.concat_inr, pairMax4To2, GridTensor.concat_inr]
    exact congrArg₂ max hz8_6 hz8_7
  have hz2_0 : z2 0 oh ow = max (max (z 0 oh ow) (z 1 oh ow)) (max (z 3 oh ow) (z 4 oh ow)) := by
    change (pairMax4To2 z4) (Fin.castAdd 1 (0 : Fin 1)) oh ow = _
    rw [pairMax4To2, GridTensor.concat_inl, hz4_0, hz4_1]
  have hz2_1 : z2 1 oh ow = max (max (z 5 oh ow) (z 7 oh ow)) (max (z 8 oh ow) (z 8 oh ow)) := by
    change (pairMax4To2 z4) (Fin.natAdd 1 (0 : Fin 1)) oh ow = _
    rw [pairMax4To2, GridTensor.concat_inr, hz4_2, hz4_3]
  dsimp only [kuhnMax7PatchOp]
  rw [hz2_0, hz2_1, max_self]
  simp only [max_assoc]

/-- Exact composition `kuhnMax7PatchOp (monotonePatchKernel.eval φ) =
vecToGrid (kuhnMonotoneRestriction n_c (gridToVec φ))`. -/
theorem kuhnMax7PatchOp_eval_monotonePatchKernel {n_c : ℕ}
    (φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1)) :
    kuhnMax7PatchOp (monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) φ) =
      vecToGrid (kuhnMonotoneRestriction n_c (gridToVec φ)) := by
  ext c oh ow
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc
  rw [vecToGrid_apply, kuhnMonotoneRestriction_eq_max7]
  dsimp only [kuhnMax7PatchOp]
  have hp : ∀ (co : Fin 9) (kh kw : ℕ) (hkh : kh = co.1 / 3) (hkw : kw = co.1 % 3),
      monotonePatchKernel.eval (hOut := n_c) (wOut := n_c) φ co oh ow =
        gridToVec φ (finProdFinEquiv
          (⟨2 * oh.1 + kh, by omega⟩, ⟨2 * ow.1 + kw, by omega⟩)) := by
    intro co kh kw hkh hkw
    rw [eval_monotonePatchKernel, gridToVec_apply, Equiv.symm_apply_apply]
    congr 1 <;> (ext; dsimp; omega)
  rw [hp 0 0 0 rfl rfl, hp 1 0 1 rfl rfl, hp 3 1 0 rfl rfl, hp 4 1 1 rfl rfl,
    hp 5 1 2 rfl rfl, hp 7 2 1 rfl rfl, hp 8 2 2 rfl rfl]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]

/-- Pointwise CNN approximation of `kuhnMax7PatchOp : GridTensor 9 n_c n_c → GridTensor 1 n_c n_c`
with constant parameter bound `C_patch` independent of `M, ε, n_c`. -/
theorem exists_cnn_approx_kuhnMax7PatchOp {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_patch : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n_c : ℕ),
      ∃ Ψ : Conv2DNet 9 1,
        Ψ.paramCount ≤ C_patch ∧
        ∀ z : GridTensor 9 n_c n_c, z.inBox M →
          (Ψ.realize τ z - kuhnMax7PatchOp z).supNorm ≤ ε := by
  obtain ⟨C₈₄, h84⟩ := exists_cnn_approx_pairMax8To4 hτ
  obtain ⟨C₄₂, h42⟩ := exists_cnn_approx_pairMax4To2 hτ
  let C_mid : ℕ := C₄₂ + (C₄₂ + C₈₄) + C₈₄
  let C_tree : ℕ := 9 + (9 + C_mid) + C_mid
  refine ⟨10 * C_tree, fun M ε hM hε n_c ↦ ?_⟩
  have hmid_approx : ∀ δ > 0, ∃ Ψ_m : Conv2DNet 8 2,
      Ψ_m.paramCount ≤ C_mid ∧
      ∀ x : GridTensor 8 n_c n_c, x.inBox M →
        (Ψ_m.realize τ x - pairMax4To2 (pairMax8To4 x)).supNorm ≤ δ := by
    intro δ hδ
    exact exists_cnn_approx_comp_le hτ hM hM
      (fun _ hx ↦ inBox_pairMax8To4 hx)
      continuous_pairMax4To2.continuousOn
      (fun η hη ↦ h84 M η hM hη n_c)
      (fun η hη ↦ by
        obtain ⟨Ψ₂, hp₂, _, _, happ₂⟩ := h42 (M + 1) η (by linarith) hη n_c
        exact ⟨Ψ₂, hp₂, happ₂⟩)
      δ hδ
  have htop_cont : ContinuousOn (fun y : GridTensor 2 n_c n_c ↦
      (fun (_ : Fin 1) i j ↦ max (y 0 i j) (y 1 i j)))
      {y : GridTensor 2 n_c n_c | y.inBox (M + 1)} := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun _ ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hy0 : Continuous fun y : GridTensor 2 n_c n_c ↦ y 0 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 2)))
    have hy1 : Continuous fun y : GridTensor 2 n_c n_c ↦ y 1 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (1 : Fin 2)))
    exact hy0.max hy1
  have htop_approx : ∀ δ > 0, ∃ Ψ_t : Conv2DNet 2 1,
      Ψ_t.paramCount ≤ 9 ∧
      ∀ y : GridTensor 2 n_c n_c, y.inBox (M + 1) →
        (Ψ_t.realize τ y - (fun (_ : Fin 1) i j ↦ max (y 0 i j) (y 1 i j))).supNorm ≤ δ := by
    intro δ hδ
    obtain ⟨Ψ_t, hpt, _, _, happt⟩ := exists_cnn_approx_max hτ hδ (show 0 < M + 1 by linarith) n_c
    refine ⟨Ψ_t, hpt.le, fun y hy ↦ ?_⟩
    let y0 : GridTensor 1 n_c n_c := fun _ i j ↦ y 0 i j
    let y1 : GridTensor 1 n_c n_c := fun _ i j ↦ y 1 i j
    have hy_eq : y = y0.concat y1 := by
      ext c i j; fin_cases c <;> rfl
    rw [hy_eq]
    exact happt y0 y1 (fun _ i j ↦ hy 0 i j) (fun _ i j ↦ hy 1 i j)
  obtain ⟨Ψ_tree, htree_param, htree_approx⟩ := exists_cnn_approx_comp_le hτ hM hM
    (fun _ hx ↦ inBox_pairMax4To2 (inBox_pairMax8To4 hx))
    htop_cont hmid_approx htop_approx ε hε
  let Ψ := Conv2DNet.prependRight1x1ZeroBias kuhnSelect8Layer Ψ_tree
  have hΨ_param : Ψ.paramCount ≤ 10 * C_tree := by
    have hpre := Conv2DNet.paramCount_prependRight1x1ZeroBias_le_mul (by decide)
      kuhnSelect8Layer Ψ_tree
    exact hpre.trans (Nat.mul_le_mul_left 10 htree_param)
  refine ⟨Ψ, hΨ_param, fun z hz ↦ ?_⟩
  rw [Conv2DNet.realize_prependRight1x1ZeroBias _ _ kuhnSelect8Layer_bias_zero]
  rw [← treeMax8_eq_kuhnMax7PatchOp z]
  exact htree_approx _ (inBox_eval_kuhnSelect8Layer hz)

/-- **Theorem 2 (`\label{theorem: CNN for monotone restriction}`, `main.tex` lines 771–814)**:
There exists a universal constant `C : ℕ` (independent of `M, ε, n_c`) such that for every
`M > 0`, `ε > 0`, and `n_c ∈ ℕ`, there exist a `Conv2DNet 9 1` `Ψ` and two-strided `3 × 3` kernel
`K : Conv2DLayer 1 9 3 3 2 0` satisfying:
1. `‖Ψ.realize τ (K.eval φ) - vecToGrid (kuhnMonotoneRestriction n_c (gridToVec φ))‖_∞ ≤ ε`
   for all `φ ∈ [-M, M]^{1 × (2 * n_c + 1) × (2 * n_c + 1)}`, and
2. `Ψ.paramCount + K.paramCount ≤ C`. -/
theorem exists_cnn_approx_monotoneRestriction {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (M ε : ℝ), 0 < M → 0 < ε → ∀ (n_c : ℕ),
      ∃ (Ψ : Conv2DNet 9 1) (K : Conv2DLayer 1 9 3 3 2 0),
        Ψ.paramCount + K.paramCount ≤ C ∧
        ∀ φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1), φ.inBox M →
          (Ψ.realize τ (K.eval (hOut := n_c) (wOut := n_c) φ) -
            vecToGrid (kuhnMonotoneRestriction n_c (gridToVec φ))).supNorm ≤ ε := by
  obtain ⟨C_patch, hpatch⟩ := exists_cnn_approx_kuhnMax7PatchOp hτ
  refine ⟨C_patch + 90, fun M ε hM hε n_c ↦ ?_⟩
  obtain ⟨Ψ, hparam, happrox⟩ := hpatch M ε hM hε n_c
  refine ⟨Ψ, monotonePatchKernel, ?_, fun φ hφ ↦ ?_⟩
  · rw [monotonePatchKernel_paramCount]
    exact Nat.add_le_add_right hparam 90
  · rw [← kuhnMax7PatchOp_eval_monotonePatchKernel φ]
    exact happrox _ (inBox_eval_monotonePatchKernel hφ)

/-- Direct instantiation of `Theorem \ref{theorem: CNN for monotone restriction}` on any pair of
consecutive nested levels `ℓ, ℓ + 1` (`ℓ : Fin L`) of `kuhnGridHierarchy n₀ L`. -/
theorem exists_cnn_approx_kuhnHierarchy_restriction {τ : ℝ → ℝ}
    (hτ : SatisfiesActivationAssump τ) :
    ∃ C : ℕ, ∀ (n₀ L : ℕ) (ℓ : Fin L) (M ε : ℝ), 0 < M → 0 < ε →
      let n_c := kuhnLevelDim n₀ ℓ.1
      ∃ (Ψ : Conv2DNet 9 1) (K : Conv2DLayer 1 9 3 3 2 0),
        Ψ.paramCount + K.paramCount ≤ C ∧
        ∀ φ : GridTensor 1 (2 * n_c + 1) (2 * n_c + 1), φ.inBox M →
          (Ψ.realize τ (K.eval (hOut := n_c) (wOut := n_c) φ) -
            vecToGrid (kuhnMonotoneRestriction n_c (gridToVec φ))).supNorm ≤ ε := by
  obtain ⟨C, hthm⟩ := exists_cnn_approx_monotoneRestriction hτ
  exact ⟨C, fun n₀ _ ℓ M ε hM hε ↦ hthm M ε hM hε (kuhnLevelDim n₀ ℓ.1)⟩

end Max7Reduction

end Papers.arxiv_2504_05026
