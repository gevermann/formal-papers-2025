module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import Papers.arxiv_2511_11901.LensSupport

import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Block Mixed-Volume Tuples, Alexandrov–Fenchel Telescoping, and Planar Counterexample

Block mixed-volume tuples $(\mathscr{K}_a, \mathscr{L}_b, \mathscr{B}_{n-a-b})$, unconditional
Alexandrov–Fenchel step-ratio monotonicity and telescoping reduction, and an explicit planar
equilateral $1$-convex polytope counterexample at inradius $r = 1 / 25$ for K. Drach and
K. Tatarko, *A solution to Bezdek's conjecture* (`arXiv:2511.11901`,
`BezdekConjecture.tex`, Sections 5.1–5.2) under standard Lean axioms.

## Main declarations

- `mixedBlockTuple`, `mixedVolume_mixedBlockTuple_pos`, `mixedVolume_mixedBlockTuple_zero_left`,
  `mixedVolume_mixedBlockTuple_zero_right`, `mixedVolume_mixedBlockTuple_one_left`.
- `alexandrovFenchel_mixedBlockTuple_sq_ge`, `claim_one_alexandrovFenchel_step`,
  `claim_one_ratio_le_top_step`, `mixedVolume_step_le_of_top_step_le`,
  `mixedVolume_step_lt_of_top_step_lt`, `quermassintegralMixed_le_of_top_mixedVolume_le`,
  `intrinsicVolume_le_of_top_mixedVolume_le`, `intrinsicVolume_lt_of_top_mixedVolume_lt`.
- `equilateralDir`, `equilateralTouchSet`, `equilateralCounterexamplePolytope`,
  `equilateralCounterexampleLens`, `equilateralThirdTurn`,
  `equilateral_claim_one_counterexample_finTwo`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (`arXiv:2511.11901`,
Section 5.1–5.2, `\label{ThmCProof}`, `\label{Claim:1}`, `\label{Eq:Step1}`, `\label{Eq:Go}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "MV" => ConvexBody.mixedVolume

/-! ### Section 1: Block Mixed-Volume Tuples -/

/-- Block tuple $(\mathscr{K}_a, \mathscr{L}_b, \mathscr{B}_{n-a-b})$ on `Fin n`. -/
def mixedBlockTuple (K L : ConvexBody E) (a b : ℕ) : Fin n → ConvexBody E :=
  fun i ↦ if i.1 < a then K else if i.1 < a + b then L else ConvexBody.unitBall n
/-- Definitional unfolding of `mixedBlockTuple`. -/
theorem mixedBlockTuple_def (K L : ConvexBody E) (a b : ℕ) : mixedBlockTuple K L a b =
    fun i ↦ if i.1 < a then K else if i.1 < a + b then L else ConvexBody.unitBall n := by rfl
/-- Coordinate evaluation of `mixedBlockTuple`. -/
@[simp, grind =] theorem mixedBlockTuple_apply (K L : ConvexBody E) (a b : ℕ) (i : Fin n) :
    mixedBlockTuple K L a b i =
      if i.1 < a then K else if i.1 < a + b then L else ConvexBody.unitBall n := by rfl

/-- Mixed volumes of `mixedBlockTuple K L a b` are positive when `K, L` have nonempty interiors. -/
theorem mixedVolume_mixedBlockTuple_pos {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) (a b : ℕ) :
    0 < ConvexBody.mixedVolume (mixedBlockTuple K L a b) := by
  refine ConvexBody.mixedVolume_pos_of_nonempty_interior fun i ↦ ?_; rw [mixedBlockTuple_apply]
  split_ifs
  · exact hK
  · exact hL
  · have hsub : Metric.closedBall (0 : E) 1 ⊆ (ConvexBody.unitBall n : Set E) := fun x hx ↦ by
      change x ∈ ConvexBody.unitBall n; rw [ConvexBody.mem_unitBall]
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact ⟨0, interior_mono hsub (mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds 0 zero_lt_one))⟩

/-- When `a = 0` and `j ≤ n`, `V(K₀, Lⱼ, B_{n-j})` equals `L.quermassintegralMixed (n - j)`. -/
theorem mixedVolume_mixedBlockTuple_zero_left (K L : ConvexBody E) {j : ℕ} (hj : j ≤ n) :
    ConvexBody.mixedVolume (mixedBlockTuple K L 0 j) = L.quermassintegralMixed (n - j) := by
  rw [ConvexBody.quermassintegralMixed_def]; congr 1; funext r
  simp [mixedBlockTuple_apply, show r.1 + (n - j) < n ↔ r.1 < j by omega]

/-- When `b = 0` and `j ≤ n`, `V(Kⱼ, L₀, B_{n-j})` equals `K.quermassintegralMixed (n - j)`. -/
theorem mixedVolume_mixedBlockTuple_zero_right (K L : ConvexBody E) {j : ℕ} (hj : j ≤ n) :
    ConvexBody.mixedVolume (mixedBlockTuple K L j 0) = K.quermassintegralMixed (n - j) := by
  rw [ConvexBody.quermassintegralMixed_def]; congr 1; funext r
  simp only [mixedBlockTuple_apply, add_zero, show r.1 + (n - j) < n ↔ r.1 < j by omega]
  split_ifs <;> rfl

private lemma mixedVolume_mixedBlockTuple_self_right (hn : 1 ≤ n) (K L : ConvexBody E) :
    MV (mixedBlockTuple K L 0 n) = (volume : Measure E).real (L : Set E) := by
  rw [mixedVolume_mixedBlockTuple_zero_left K L le_rfl, Nat.sub_self,
    ConvexBody.quermassintegralMixed_zero hn]

/-- For `1 ≤ s`, `V(K₁, L_{s-1}, B_{n-s})` equals `V(consBody K (L_{s-1}, B_{n-s}))`. -/
theorem mixedVolume_mixedBlockTuple_one_left (K L : ConvexBody E) {s : ℕ} (hs1 : 1 ≤ s) :
    ConvexBody.mixedVolume (mixedBlockTuple K L 1 (s - 1)) = ConvexBody.mixedVolume
      (ConvexBody.consBody K (fun j : Fin (n - 1) ↦ if j.1 < s - 1 then L else
        ConvexBody.unitBall n)) := by
  congr 1; funext r; rw [mixedBlockTuple_apply, ConvexBody.consBody_def]; by_cases hr0 : r.1 = 0
  · simp [hr0]
  · simp [hr0, show ¬ r.1 < 1 by omega, show (r.1 < 1 + (s - 1)) ↔ (r.1 - 1 < s - 1) by omega]

/-! ### Section 2: Unconditional Alexandrov–Fenchel Reduction -/

private lemma mixedVolume_update_pair_sq_ge_mul (hn : 2 ≤ n) (K L : ConvexBody E)
    (C : Fin n → ConvexBody E) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    MV (Function.update (Function.update C i₀ K) i₁ K) *
      MV (Function.update (Function.update C i₀ L) i₁ L) ≤
        MV (Function.update (Function.update C i₀ K) i₁ L) ^ 2 := by
  let z₀ : Fin n := ⟨0, by omega⟩; let z₁ : Fin n := ⟨1, by omega⟩
  have hz01 : z₀ ≠ z₁ := fun h ↦ by simpa [z₀, z₁] using congrArg Fin.val h
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap z₀ i₀
  have hτ₁_ne : τ₁.symm i₁ ≠ z₀ := fun h ↦ hne (by simpa [τ₁] using (congrArg τ₁ h).symm)
  let σ : Equiv.Perm (Fin n) := (Equiv.swap z₁ (τ₁.symm i₁)).trans τ₁
  have hσ0 : σ z₀ = i₀ := by
    change τ₁ (Equiv.swap z₁ (τ₁.symm i₁) z₀) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne hz01 hτ₁_ne.symm]; exact Equiv.swap_apply_left z₀ i₀
  have hσ1 : σ z₁ = i₁ := by
    change τ₁ (Equiv.swap z₁ (τ₁.symm i₁) z₁) = i₁
    rw [Equiv.swap_apply_left]; exact τ₁.apply_symm_apply i₁
  have hcomp (X Y : ConvexBody E) : (Function.update (Function.update C i₀ X) i₁ Y) ∘ σ =
      Function.update (Function.update (C ∘ σ) z₀ X) z₁ Y := by
    funext r
    simp only [Function.comp_apply, Function.update_apply, ← hσ0, ← hσ1, σ.injective.eq_iff]
  rw [← ConvexBody.mixedVolume_comp_perm (Function.update (Function.update C i₀ K) i₁ K) σ,
    ← ConvexBody.mixedVolume_comp_perm (Function.update (Function.update C i₀ L) i₁ L) σ,
    ← ConvexBody.mixedVolume_comp_perm (Function.update (Function.update C i₀ K) i₁ L) σ,
    hcomp K K, hcomp L L, hcomp K L]
  exact ConvexBody.mixedVolume_update_sq_ge_mul hn K L (C ∘ σ)

/-- **Alexandrov–Fenchel inequality on block mixed-volume tuples**. -/
theorem alexandrovFenchel_mixedBlockTuple_sq_ge (hn : 2 ≤ n) (K L : ConvexBody E) {s t : ℕ}
    (hsn : s ≤ n) (ht : t + 2 ≤ s) :
    ConvexBody.mixedVolume (mixedBlockTuple K L (s - t) t) *
        ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 2) (t + 2)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) ^ 2 := by
  set a := s - t - 2; let C := mixedBlockTuple K L a (t + 2)
  let i₀ : Fin n := ⟨a, by omega⟩; let i₁ : Fin n := ⟨a + 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hKK : Function.update (Function.update C i₀ K) i₁ K = mixedBlockTuple K L (a + 2) t := by
    funext r; simp only [C, Function.update_apply, mixedBlockTuple_apply, Fin.ext_iff, i₀, i₁]
    split_ifs <;> first | rfl | omega
  have hLL : Function.update (Function.update C i₀ L) i₁ L = C := by
    funext r; simp only [C, Function.update_apply, mixedBlockTuple_apply, Fin.ext_iff, i₀, i₁]
    split_ifs <;> first | rfl | omega
  have hKL : Function.update (Function.update C i₀ K) i₁ L =
      mixedBlockTuple K L (a + 1) (t + 1) := by
    funext r; simp only [C, Function.update_apply, mixedBlockTuple_apply, Fin.ext_iff, i₀, i₁]
    split_ifs <;> first | rfl | omega
  rw [show s - t - 1 = a + 1 by omega, show s - t = a + 2 by omega, ← hKK, ← hKL]
  simpa only [hLL] using mixedVolume_update_pair_sq_ge_mul hn K L C hne

/-- **Single-step Alexandrov–Fenchel ratio inequality** on block mixed-volume tuples. -/
theorem claim_one_alexandrovFenchel_step (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) {s t : ℕ}
    (hsn : s ≤ n) (ht : t + 2 ≤ s) :
    ConvexBody.mixedVolume (mixedBlockTuple K L (s - t) t) /
        ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) /
        ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 2) (t + 2)) := by
  rw [div_le_div_iff₀ (mixedVolume_mixedBlockTuple_pos hK hL (s - t - 1) (t + 1))
    (mixedVolume_mixedBlockTuple_pos hK hL (s - t - 2) (t + 2)), ← sq]
  exact alexandrovFenchel_mixedBlockTuple_sq_ge hn K L hsn ht

/-- **Reduction of all intermediate mixed-volume ratios to the top step $t = s - 1$**. -/
theorem claim_one_ratio_le_top_step (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) {s t : ℕ}
    (hsn : s ≤ n) (ht : t < s) :
    ConvexBody.mixedVolume (mixedBlockTuple K L (s - t) t) /
        ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L 1 (s - 1)) /
        ConvexBody.mixedVolume (mixedBlockTuple K L 0 s) := by
  suffices h : ∀ k t : ℕ, t < s → s - 1 - t = k →
      MV (mixedBlockTuple K L (s - t) t) / MV (mixedBlockTuple K L (s - t - 1) (t + 1)) ≤
        MV (mixedBlockTuple K L 1 (s - 1)) / MV (mixedBlockTuple K L 0 s) from
    h (s - 1 - t) t ht rfl
  intro k; induction k with
  | zero =>
    intro t hts hk; obtain rfl : t = s - 1 := by omega
    rw [show s - (s - 1) = 1 by omega, show 1 - 1 = 0 from rfl, show s - 1 + 1 = s by omega]
  | succ k ih =>
    intro t hts hk
    have hstep := claim_one_alexandrovFenchel_step hn hK hL hsn (by omega : t + 2 ≤ s)
    have hih := ih (t + 1) (by omega) (by omega)
    rw [show s - (t + 1) = s - t - 1 by omega, show s - t - 1 - 1 = s - t - 2 by omega,
      show t + 1 + 1 = t + 2 from rfl] at hih; exact hstep.trans hih

/-- Top-step inequality $V(K_1, L_{s-1}, B_{n-s}) \le V(L_s, B_{n-s})$ propagates to all $t < s$. -/
theorem mixedVolume_step_le_of_top_step_le (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) {s t : ℕ}
    (hsn : s ≤ n) (ht : t < s) (htop : ConvexBody.mixedVolume (mixedBlockTuple K L 1 (s - 1)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 s)) :
    ConvexBody.mixedVolume (mixedBlockTuple K L (s - t) t) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) :=
  (div_le_one (mixedVolume_mixedBlockTuple_pos hK hL (s - t - 1) (t + 1))).mp
    ((claim_one_ratio_le_top_step hn hK hL hsn ht).trans
      ((div_le_one (mixedVolume_mixedBlockTuple_pos hK hL 0 s)).mpr htop))

/-- Strict top-step inequality propagates to all $t < s$. -/
theorem mixedVolume_step_lt_of_top_step_lt (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) {s t : ℕ}
    (hsn : s ≤ n) (ht : t < s) (htop : ConvexBody.mixedVolume (mixedBlockTuple K L 1 (s - 1)) <
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 s)) :
    ConvexBody.mixedVolume (mixedBlockTuple K L (s - t) t) <
      ConvexBody.mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) :=
  (div_lt_one (mixedVolume_mixedBlockTuple_pos hK hL (s - t - 1) (t + 1))).mp
    ((claim_one_ratio_le_top_step hn hK hL hsn ht).trans_lt
      ((div_lt_one (mixedVolume_mixedBlockTuple_pos hK hL 0 s)).mpr htop))

/-! ### Section 3: Unconditional Telescoping to Quermassintegrals and Intrinsic Volumes -/

/-- **Quermassintegral telescoping bound**. -/
theorem quermassintegralMixed_le_of_top_mixedVolume_le (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) {K L : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (hL : (interior (L : Set E)).Nonempty)
    (htop : ConvexBody.mixedVolume (mixedBlockTuple K L 1 (j - 1)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 j)) :
    K.quermassintegralMixed (n - j) ≤ ConvexBody.mixedVolume (mixedBlockTuple K L 1 (j - 1)) ∧
      K.quermassintegralMixed (n - j) ≤ L.quermassintegralMixed (n - j) := by
  have hchain : ∀ m : ℕ, m ≤ j - 1 → MV (mixedBlockTuple K L j 0) ≤
      MV (mixedBlockTuple K L (j - m) m) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := mixedVolume_step_le_of_top_step_le hn hK hL hjn (t := m) (by omega) htop
      rw [show j - m - 1 = j - (m + 1) by omega] at hstep; exact (ih (by omega)).trans hstep
  have h1 : K.quermassintegralMixed (n - j) ≤ MV (mixedBlockTuple K L 1 (j - 1)) := by
    rw [← mixedVolume_mixedBlockTuple_zero_right K L hjn]
    simpa only [show j - (j - 1) = 1 by omega] using hchain (j - 1) le_rfl
  exact ⟨h1, by rw [← mixedVolume_mixedBlockTuple_zero_left K L hjn]; exact h1.trans htop⟩

/-- **Unconditional telescoping reduction for intrinsic volumes**. -/
theorem intrinsicVolume_le_of_top_mixedVolume_le (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {K L : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (hL : (interior (L : Set E)).Nonempty)
    (htop : ConvexBody.mixedVolume (mixedBlockTuple K L 1 (j - 1)) ≤
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 j)) :
    K.intrinsicVolume j ≤ L.intrinsicVolume j ∧ (K.intrinsicVolume j = L.intrinsicVolume j →
      ConvexBody.mixedVolume (mixedBlockTuple K L 1 (j - 1)) =
        ConvexBody.mixedVolume (mixedBlockTuple K L 0 j)) := by
  obtain ⟨hW_mid, hW_le⟩ := quermassintegralMixed_le_of_top_mixedVolume_le hn hj1 hjn hK hL htop
  set c : ℝ := (Nat.choose n j : ℝ) / ConvexBody.unitBallVol (n - j)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn))
    (ConvexBody.unitBallVol_pos (n - j))
  rw [ConvexBody.intrinsicVolume_def, ConvexBody.intrinsicVolume_def]
  refine ⟨mul_le_mul_of_nonneg_left hW_le hc_pos.le, fun heq ↦ ?_⟩
  have hW_eq := mul_left_cancel₀ hc_pos.ne' heq
  rw [← mixedVolume_mixedBlockTuple_zero_left K L hjn] at hW_eq; linarith

/-- Strict top-step mixed-volume inequality implies $V_j(K) < V_j(L)$. -/
theorem intrinsicVolume_lt_of_top_mixedVolume_lt (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {K L : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (hL : (interior (L : Set E)).Nonempty)
    (htop : ConvexBody.mixedVolume (mixedBlockTuple K L 1 (j - 1)) <
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 j)) :
    K.intrinsicVolume j < L.intrinsicVolume j := by
  obtain ⟨hle, heq_imp⟩ := intrinsicVolume_le_of_top_mixedVolume_le hn hj1 hjn hK hL htop.le
  exact lt_of_le_of_ne hle fun heq ↦ htop.ne (heq_imp heq)

end WithDim

/-! ### Section 4: Planar Equilateral Counterexample at Inradius $r = 1 / 25$ -/

section PlanarCounterexample
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
local notation "MV₂" => ConvexBody.mixedVolume

private lemma norm_toLp_finTwo {a b : ℝ} : ‖(WithLp.toLp 2 ![a, b] : E₂)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_toLp_finTwo_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : E₂)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_finTwo, h, one_pow])

/-- Unit vectors $(1, 0)$, $(-1/2, \sqrt{3}/2)$, $(-1/2, -\sqrt{3}/2)$ on $S^1$. -/
def equilateralDir (i : Fin 3) : S¹ := match i with
  | ⟨0, _⟩ => ⟨WithLp.toLp 2 ![1, 0], mem_sphere_zero_iff_norm.mpr
      (norm_toLp_finTwo_eq_one (by norm_num))⟩
  | ⟨1, _⟩ => ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2], mem_sphere_zero_iff_norm.mpr
      (norm_toLp_finTwo_eq_one (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]))⟩
  | ⟨2, _⟩ => ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)], mem_sphere_zero_iff_norm.mpr
      (norm_toLp_finTwo_eq_one (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]))⟩
/-- `equilateralDir` is injective on `Fin 3`. -/
theorem equilateralDir_injective : Function.Injective equilateralDir := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro i j hij; have hval : (equilateralDir i).1 = (equilateralDir j).1 := congrArg Subtype.val hij
  have h0 := congrArg (fun v : E₂ ↦ v 0) hval; have h1 := congrArg (fun v : E₂ ↦ v 1) hval
  fin_cases i <;> fin_cases j <;> simp [equilateralDir] at h0 h1 ⊢ <;> linarith

/-- Explicit coordinate vector of `equilateralDir 0`. -/
@[simp, grind =] theorem equilateralDir_apply_zero :
    (equilateralDir 0).1 = WithLp.toLp 2 ![1, 0] := by rfl
/-- Explicit coordinate vector of `equilateralDir 1`. -/
@[simp, grind =] theorem equilateralDir_apply_one :
    (equilateralDir 1).1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] := by rfl
/-- Explicit coordinate vector of `equilateralDir 2`. -/
@[simp, grind =] theorem equilateralDir_apply_two :
    (equilateralDir 2).1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)] := by rfl

/-- The three-point equilateral touching set $\{u_0, u_1, u_2\} \subset S^1$. -/
def equilateralTouchSet : Finset S¹ := Finset.univ.map ⟨equilateralDir, equilateralDir_injective⟩
/-- Definitional unfolding of `equilateralTouchSet`. -/
theorem equilateralTouchSet_def :
    equilateralTouchSet = Finset.univ.map ⟨equilateralDir, equilateralDir_injective⟩ := by rfl
/-- Membership characterization of `equilateralTouchSet`. -/
@[simp, grind =] theorem mem_equilateralTouchSet {q : S¹} :
    q ∈ equilateralTouchSet ↔ ∃ i : Fin 3, equilateralDir i = q := by simp [equilateralTouchSet_def]
/-- Cardinality of `equilateralTouchSet`. -/
@[simp] theorem card_equilateralTouchSet : equilateralTouchSet.card = 3 := by
  simp [equilateralTouchSet_def]

private abbrev uDir : Fin 3 → S¹ := equilateralDir
private lemma sum_equilateralDir_eq_zero : (uDir 0).1 + (uDir 1).1 + (uDir 2).1 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [uDir, equilateralDir]; ring

/-- Equilateral $1$-convex triangle circumscribed around the disk of radius $r = 1 / 25$. -/
def equilateralCounterexamplePolytope : ConvexBody E₂ where
  carrier := ⋂ q ∈ equilateralTouchSet, Metric.closedBall (-(24 / 25 : ℝ) • q.1) 1
  convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
  isCompact' := (isCompact_closedBall _ 1).of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
    (Set.iInter₂_subset (uDir 0) (by simp [uDir]))
  nonempty' := ⟨0, by
    simp only [Set.mem_iInter, Metric.mem_closedBall, dist_zero_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 25)]
    intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; norm_num⟩
/-- Definitional unfolding of `equilateralCounterexamplePolytope`. -/
theorem equilateralCounterexamplePolytope_def : (equilateralCounterexamplePolytope : Set E₂) =
    ⋂ q ∈ equilateralTouchSet, Metric.closedBall (-(24 / 25 : ℝ) • q.1) 1 := by rfl
/-- Carrier coercion of `equilateralCounterexamplePolytope`. -/
@[simp, grind =] theorem coe_equilateralCounterexamplePolytope :
    (equilateralCounterexamplePolytope : Set E₂) =
      ⋂ q ∈ equilateralTouchSet, Metric.closedBall (-(24 / 25 : ℝ) • q.1) 1 := by rfl

/-- Origin-centered $1$-convex lens of inradius $r = 1 / 25$ aligned with $u_0 = (1, 0)$. -/
def equilateralCounterexampleLens : ConvexBody E₂ :=
  lensBody 1 0 (equilateralDir 0) (1 / 25) zero_lt_one (by norm_num) (by norm_num)
/-- Definitional unfolding of `equilateralCounterexampleLens`. -/
theorem equilateralCounterexampleLens_def : equilateralCounterexampleLens =
    lensBody 1 0 (equilateralDir 0) (1 / 25) zero_lt_one (by norm_num) (by norm_num) := by rfl

private abbrev K₀ : ConvexBody E₂ := equilateralCounterexamplePolytope
private abbrev L₀ : ConvexBody E₂ := equilateralCounterexampleLens

private def thirdTurnLinearEquiv : E₂ ≃ₗ[ℝ] E₂ where
  toFun x := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1, (Real.sqrt 3 / 2) * x 0 - (1 / 2 : ℝ) * x 1]
  map_add' x y := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
  invFun y := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * y 0 + (Real.sqrt 3 / 2) * y 1, -(Real.sqrt 3 / 2) * y 0 - (1 / 2 : ℝ) * y 1]
  left_inv x := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> (simp; ring_nf; rw [hs3]; ring)
  right_inv y := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> (simp; ring_nf; rw [hs3]; ring)

/-- Counterclockwise rotation of $\mathbb{R}^2$ by $2\pi / 3$ permuting `equilateralDir`. -/
def equilateralThirdTurn : E₂ ≃ₗᵢ[ℝ] E₂ := thirdTurnLinearEquiv.isometryOfInner fun x y ↦ by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [thirdTurnLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring_nf; rw [hs3]; ring

private lemma mem_equilateralPolytope_coords {a b : ℝ} (h0 : (a + 24 / 25) ^ 2 + b ^ 2 ≤ 1)
    (h1 : (a - 12 / 25) ^ 2 + (b + 12 / 25 * Real.sqrt 3) ^ 2 ≤ 1)
    (h2 : (a - 12 / 25) ^ 2 + (b - 12 / 25 * Real.sqrt 3) ^ 2 ≤ 1) :
    (WithLp.toLp 2 ![a, b] : E₂) ∈ K₀ := by
  change (WithLp.toLp 2 ![a, b] : E₂) ∈ (K₀ : Set E₂)
  simp only [K₀, coe_equilateralCounterexamplePolytope, Set.mem_iInter, mem_equilateralTouchSet,
    forall_exists_index, forall_apply_eq_imp_iff, Metric.mem_closedBall, dist_eq_norm, neg_smul,
    sub_neg_eq_add]; intro i; refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [show (WithLp.toLp 2 ![a, b] : E₂) + (24 / 25 : ℝ) • (uDir i).1 = WithLp.toLp 2
      ![a + (24 / 25 : ℝ) * (uDir i).1 0, b + (24 / 25 : ℝ) * (uDir i).1 1] by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp, norm_toLp_finTwo, one_pow]
  fin_cases i <;> simp only [uDir, equilateralDir, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith

private lemma closedBall_subset_equilateralPolytope :
    Metric.closedBall (0 : E₂) (1 / 25) ⊆ (K₀ : Set E₂) := by
  intro x hx; simp only [K₀, coe_equilateralCounterexamplePolytope, Set.mem_iInter,
    Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add]; intro q _
  have hx' : ‖x‖ ≤ 1 / 25 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hq' : ‖(24 / 25 : ℝ) • q.1‖ = 24 / 25 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere q, mul_one]
  exact (norm_add_le x _).trans (by linarith)

/-- Inradius and inscribed-ball inclusion for `equilateralCounterexamplePolytope`. -/
theorem inradius_equilateralCounterexamplePolytope :
    inradius equilateralCounterexamplePolytope = 1 / 25 ∧
      Metric.closedBall (0 : E₂) (1 / 25) ⊆ (equilateralCounterexamplePolytope : Set E₂) := by
  refine ⟨?_, closedBall_subset_equilateralPolytope⟩; rw [inradius_def]
  refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset (by norm_num)
    closedBall_subset_equilateralPolytope (SpaceForm.bddAbove_inradius_set_of_ne_univ
      K₀.isCompact.isBounded (z₀ := (2 : ℝ) • (uDir 0).1) fun hmem ↦ by
        have h0 := (Set.mem_iInter₂.mp hmem) (uDir 0) (by simp [uDir])
        rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
          norm_eq_of_mem_sphere (uDir 0), mul_one, Real.norm_of_nonneg (by norm_num)] at h0
        norm_num at h0))
  rw [SpaceForm.inradius_def]
  refine csSup_le ⟨0, le_rfl, 0, fun x hx ↦ closedBall_subset_equilateralPolytope
    (Metric.closedBall_subset_closedBall (by norm_num) hx)⟩ fun r ⟨hr0, x, hxs⟩ ↦ ?_
  have hdot (i : Fin 3) : ⟪x, (uDir i).1⟫ + r ≤ 1 / 25 := by
    let q := uDir i
    have hm := (Set.mem_iInter₂.mp (hxs (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere q, mul_one] :
      x + r • q.1 ∈ Metric.closedBall x r))) q (by simp [q, uDir])
    rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
      show x + r • q.1 + (24 / 25 : ℝ) • q.1 = x + (r + 24 / 25) • q.1 by module] at hm
    have hcs := real_inner_le_norm (x + (r + 24 / 25) • q.1) q.1
    rw [norm_eq_of_mem_sphere q, mul_one, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, mul_one] at hcs; linarith
  have hsum0 : ⟪x, (uDir 0).1⟫ + ⟪x, (uDir 1).1⟫ + ⟪x, (uDir 2).1⟫ = 0 := by
    rw [← inner_add_right, ← inner_add_right, sum_equilateralDir_eq_zero, inner_zero_right]
  linarith [hdot 0, hdot 1, hdot 2]

/-- Inball-touching set and open-hemisphere blocking of `equilateralCounterexamplePolytope`. -/
theorem inballTouchingSet_equilateralCounterexamplePolytope :
    frontier (equilateralCounterexamplePolytope : Set E₂) ∩ Metric.closedBall 0 (1 / 25) =
        Set.range (fun i : Fin 3 ↦ (1 / 25 : ℝ) • (equilateralDir i).1) ∧
      ∀ v : S¹, ¬ (equilateralTouchSet : Set S¹) ⊆ Metric.openHemisphere v.1 := by
  have hcoe : (K₀ : Set E₂) = ⋂ i : Fin 3, Metric.closedBall (-(24 / 25 : ℝ) • (uDir i).1) 1 := by
    ext x; simp [K₀, uDir, coe_equilateralCounterexamplePolytope]
  have hint_eq : interior (K₀ : Set E₂) =
      ⋂ i : Fin 3, Metric.ball (-(24 / 25 : ℝ) • (uDir i).1) 1 := by
    rw [hcoe, interior_iInter_of_finite]
    exact Set.iInter_congr fun i ↦ interior_closedBall _ one_ne_zero
  refine ⟨Subset.antisymm ?_ ?_, fun v hv ↦ ?_⟩
  · rintro x ⟨hxfr, hxball⟩; rw [K₀.isClosed.frontier_eq, Set.mem_sdiff, hint_eq, hcoe] at hxfr
    rcases hxfr with ⟨hxK, hxnot⟩
    simp only [Set.mem_iInter, Metric.mem_ball, not_forall, not_lt] at hxnot
    obtain ⟨i, hge1⟩ := hxnot
    have heq1 : ‖x + (24 / 25 : ℝ) • (uDir i).1‖ ^ 2 = 1 := by
      have hn1 := le_antisymm ((Set.mem_iInter.mp hxK) i) hge1
      rw [dist_eq_norm, neg_smul, sub_neg_eq_add] at hn1; rw [hn1, one_pow]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_eq_of_mem_sphere (uDir i), mul_one, real_inner_smul_right] at heq1
    have hx_le : ‖x‖ ≤ 1 / 25 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxball
    have hcs : ⟪x, (uDir i).1⟫ ≤ 1 / 25 := by
      have h := real_inner_le_norm x (uDir i).1
      rw [norm_eq_of_mem_sphere (uDir i), mul_one] at h; linarith
    have hexp : ‖x - (1 / 25 : ℝ) • (uDir i).1‖ ^ 2 =
        ‖x‖ ^ 2 - (2 / 25 : ℝ) * ⟪x, (uDir i).1⟫ + 1 / 625 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_eq_of_mem_sphere (uDir i), mul_one, real_inner_smul_right]; ring
    have hdiff : ‖x - (1 / 25 : ℝ) • (uDir i).1‖ ^ 2 = 0 := by
      nlinarith [norm_nonneg x, norm_nonneg (x - (1 / 25 : ℝ) • (uDir i).1)]
    exact ⟨i, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm⟩
  · rintro _ ⟨i, rfl⟩; let x : E₂ := (1 / 25 : ℝ) • (uDir i).1
    have hx_ball : x ∈ Metric.closedBall (0 : E₂) (1 / 25) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_eq_of_mem_sphere (uDir i), mul_one]
    refine ⟨?_, hx_ball⟩; rw [K₀.isClosed.frontier_eq, Set.mem_sdiff, hint_eq]
    refine ⟨closedBall_subset_equilateralPolytope hx_ball, fun hint ↦ lt_irrefl (1 : ℝ) ?_⟩
    have hlt := Metric.mem_ball.mp ((Set.mem_iInter.mp hint) i)
    rwa [dist_eq_norm, neg_smul, sub_neg_eq_add, show x + (24 / 25 : ℝ) • (uDir i).1 = (uDir i).1 by
      simp [x]; module, norm_eq_of_mem_sphere (uDir i)] at hlt
  · have hmem (i : Fin 3) : 0 < ⟪(uDir i).1, v.1⟫ :=
      Metric.mem_openHemisphere.mp (hv (Finset.mem_coe.mpr (by simp [uDir])))
    have hsum : ⟪(uDir 0).1, v.1⟫ + ⟪(uDir 1).1, v.1⟫ + ⟪(uDir 2).1, v.1⟫ = 0 := by
      rw [← inner_add_left, ← inner_add_left, sum_equilateralDir_eq_zero, inner_zero_left]
    linarith [hmem 0, hmem 1, hmem 2]

/-- Rotational symmetry of `equilateralThirdTurn` and stabilizer invariance of the polytope. -/
theorem equilateralThirdTurn_symmetries :
    LinearMap.det equilateralThirdTurn.toLinearIsometry.toLinearMap = 1 ∧
      (∀ i : Fin 3, equilateralThirdTurn (equilateralDir i).1 = (equilateralDir (i + 1)).1) ∧
      equilateralCounterexamplePolytope.map
          equilateralThirdTurn.toLinearIsometry.toContinuousLinearMap =
        equilateralCounterexamplePolytope ∧
      ∀ τ : E₂ ≃ₗᵢ[ℝ] E₂,
        τ '' (frontier (equilateralCounterexamplePolytope : Set E₂) ∩
            Metric.closedBall 0 (1 / 25)) =
          frontier (equilateralCounterexamplePolytope : Set E₂) ∩ Metric.closedBall 0 (1 / 25) →
        equilateralCounterexamplePolytope.map τ.toLinearIsometry.toContinuousLinearMap =
          equilateralCounterexamplePolytope := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet : LinearMap.det equilateralThirdTurn.toLinearIsometry.toLinearMap = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hM (i j : Fin 2) :
        LinearMap.toMatrix b b equilateralThirdTurn.toLinearIsometry.toLinearMap i j =
          (thirdTurnLinearEquiv (EuclideanSpace.single j 1)) i := by
      simp [b, LinearMap.toMatrix_apply, equilateralThirdTurn]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]
    simp [thirdTurnLinearEquiv, EuclideanSpace.single]; nlinarith [hs3]
  have hperm (i : Fin 3) : equilateralThirdTurn (uDir i).1 = (uDir (i + 1)).1 := by
    change thirdTurnLinearEquiv (uDir i).1 = (uDir (i + 1)).1
    apply WithLp.ofLp_injective 2; ext j; fin_cases i <;> fin_cases j <;>
      · simp only [thirdTurnLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, uDir,
          equilateralDir, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hs3]
  let iK := frontier (K₀ : Set E₂) ∩ Metric.closedBall 0 (1 / 25)
  have hKi (x : E₂) : x ∈ (K₀ : Set E₂) ↔ ∀ z ∈ iK, dist x ((-24 : ℝ) • z) ≤ 1 := by
    rw [show iK = Set.range (fun i : Fin 3 ↦ (1 / 25 : ℝ) • (uDir i).1) from
      inballTouchingSet_equilateralCounterexamplePolytope.1]
    simp only [K₀, uDir, coe_equilateralCounterexamplePolytope, Set.mem_iInter,
      mem_equilateralTouchSet, forall_exists_index, forall_apply_eq_imp_iff, Metric.mem_closedBall,
      Set.mem_range, smul_smul]; norm_num
  have hstab : ∀ τ : E₂ ≃ₗᵢ[ℝ] E₂, τ '' iK = iK →
      K₀.map τ.toLinearIsometry.toContinuousLinearMap = K₀ := by
    intro τ hτ; apply SetLike.coe_injective; ext x; rw [ConvexBody.coe_map]
    change (∃ y ∈ K₀, τ y = x) ↔ x ∈ (K₀ : Set E₂)
    rw [show (∃ y ∈ K₀, τ y = x) ↔ τ.symm x ∈ (K₀ : Set E₂) from
      ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (τ.symm_apply_apply y).symm ▸ hy,
       fun h ↦ ⟨τ.symm x, h, τ.apply_symm_apply x⟩⟩, hKi, hKi]
    have hdist (z : E₂) : dist x ((-24 : ℝ) • τ z) = dist (τ.symm x) ((-24 : ℝ) • z) := by
      rw [← τ.dist_map (τ.symm x), τ.apply_symm_apply, map_smul]
    refine ⟨fun h w hw ↦ ?_, fun h z hz ↦ (hdist z).symm.trans_le (h (τ z) (hτ ▸ ⟨z, hz, rfl⟩))⟩
    rw [← hτ] at hw; rcases hw with ⟨z, hz, rfl⟩; exact (hdist z).trans_le (h z hz)
  refine ⟨hdet, hperm, hstab equilateralThirdTurn ?_, hstab⟩
  dsimp only [iK]; rw [inballTouchingSet_equilateralCounterexamplePolytope.1]; ext x
  simp only [Set.mem_image, Set.mem_range]
  refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i + 1, by rw [← hx, map_smul, hperm]⟩,
    fun ⟨j, hj⟩ ↦ ⟨(1 / 25 : ℝ) • (uDir (j - 1)).1, ⟨j - 1, rfl⟩, ?_⟩⟩
  rw [map_smul, hperm, sub_add_cancel]; exact hj

/-- `equilateralCounterexamplePolytope` is a $1$-convex polytope and is not a $1$-convex lens. -/
theorem isLambdaPolytope_equilateralCounterexamplePolytope :
    IsLambdaPolytope 1 equilateralCounterexamplePolytope ∧
      ¬ IsLambdaLens 1 equilateralCounterexamplePolytope := by
  classical
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hint : (interior (K₀ : Set E₂)).Nonempty := ⟨0, interior_mono
    closedBall_subset_equilateralPolytope (mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds 0 (by norm_num)))⟩
  have hbody : IsLambdaConvexBody 1 K₀ := isLambdaConvexBody_of_eq_sInter_closedBalls zero_lt_one
    hint (ℱ := (fun q : S¹ ↦ Metric.closedBall (-(24 / 25 : ℝ) • q.1) (1 / 1)) ''
      (equilateralTouchSet : Set S¹)) (fun _ ⟨q, _, hB⟩ ↦ ⟨-(24 / 25 : ℝ) • q.1, hB.symm⟩)
    (by ext x; simp [K₀, coe_equilateralCounterexamplePolytope])
  refine ⟨⟨hbody, equilateralTouchSet.image (fun q : S¹ ↦ -(24 / 25 : ℝ) • q.1),
      ⟨_, Finset.mem_image_of_mem _ (by simp [uDir] : uDir 0 ∈ equilateralTouchSet)⟩,
      by ext x; simp [coe_equilateralCounterexamplePolytope]⟩, fun hlens ↦ ?_⟩
  obtain ⟨hrK0, hrK1, o, e, hK_lens⟩ :=
    exists_lensBody_of_isLambdaLens (by decide) zero_lt_one hlens
  have hinr := inradius_equilateralCounterexamplePolytope.1
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_inscribed_ball_of_isLambdaConvexBody (by decide) zero_lt_one hbody
  have hsub_o : Metric.closedBall o (inradius K₀) ⊆ (K₀ : Set E₂) := by
    conv_rhs => rw [K₀, hK_lens]
    exact closedBall_subset_lensBody zero_lt_one hrK0 hrK1 o e
  have ho : o = 0 :=
    (huniq o hsub_o).trans (huniq 0 (hinr ▸ closedBall_subset_equilateralPolytope)).symm
  have hK_eq0 : K₀ = lensBody 1 0 e (1 / 25) zero_lt_one (by norm_num) (by norm_num) := by
    rw [K₀, hK_lens]; apply SetLike.coe_injective; simp [coe_lensBody, ho, hinr]
  let x₀ : E₂ := (1 / 20 : ℝ) • (uDir 0).1
  have hnx₀ : -x₀ ∈ K₀ := by
    rw [show -x₀ = WithLp.toLp 2 ![-(1 / 20 : ℝ), 0] by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [x₀, uDir, equilateralDir]]
    exact mem_equilateralPolytope_coords (by norm_num) (by nlinarith [hs3]) (by nlinarith [hs3])
  have hx₀_mem : x₀ ∈ K₀ := by
    rw [hK_eq0, mem_lensBody, zero_add, zero_sub, dist_eq_norm, dist_eq_norm]
    have h := mem_lensBody.mp (hK_eq0 ▸ hnx₀)
    rw [zero_add, zero_sub, dist_eq_norm, dist_eq_norm] at h
    exact ⟨(by rw [← norm_neg]; congr 1; module : ‖x₀ - _‖ = _).trans_le h.2,
      (by rw [← norm_neg]; congr 1; module : ‖x₀ - _‖ = _).trans_le h.1⟩
  have hcontra := (Set.mem_iInter₂.mp hx₀_mem) (uDir 0) (by simp [uDir])
  rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
    show x₀ + (24 / 25 : ℝ) • (uDir 0).1 = (101 / 100 : ℝ) • (uDir 0).1 by dsimp only [x₀]; module,
    norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere (uDir 0), mul_one]
    at hcontra; norm_num at hcontra

private lemma volume_rect_finTwo {a₁ b₁ a₂ b₂ : ℝ} :
    (volume : Measure E₂) {x : E₂ | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂} =
      ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  rw [show {x : E₂ | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂} = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a₁ b₁ else Icc a₂ b₂) by
    ext x; simp [Fin.forall_fin_two],
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv]
  change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_two]; simp [Real.volume_Icc]

private lemma mixedVolume_orth_symmSegments_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MV₂ (mixedBlockTuple (ConvexBody.symmSegment (WithLp.toLp 2 ![a, 0] : E₂))
      (ConvexBody.symmSegment (WithLp.toLp 2 ![0, b] : E₂)) 1 1) = 2 * a * b := by
  let Sx : ConvexBody E₂ := ConvexBody.symmSegment (WithLp.toLp 2 ![a, 0])
  let Sy : ConvexBody E₂ := ConvexBody.symmSegment (WithLp.toLp 2 ![0, b])
  have hSx0 : (volume : Measure E₂).real (Sx : Set E₂) = 0 := by
    have hsub : (Sx : Set E₂) ⊆ {x : E₂ | x 0 ∈ Icc (-a) a ∧ x 1 ∈ Icc 0 0} := by
      intro x hx; rw [ConvexBody.coe_symmSegment] at hx; rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, by simp⟩
    simp [Measure.real, measure_mono_null hsub (by rw [volume_rect_finTwo]; simp)]
  have hSy0 : (volume : Measure E₂).real (Sy : Set E₂) = 0 := by
    have hsub : (Sy : Set E₂) ⊆ {x : E₂ | x 0 ∈ Icc 0 0 ∧ x 1 ∈ Icc (-b) b} := by
      intro x hx; rw [ConvexBody.coe_symmSegment] at hx; rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨by simp, ⟨by simp; nlinarith, by simp; nlinarith⟩⟩
    simp [Measure.real, measure_mono_null hsub (by rw [volume_rect_finTwo]; simp)]
  have hSxy : ((Sx + Sy : ConvexBody E₂) : Set E₂) =
      {x : E₂ | x 0 ∈ Icc (-a) a ∧ x 1 ∈ Icc (-b) b} := by
    ext x; rw [ConvexBody.coe_add]; simp only [Sx, Sy, ConvexBody.coe_symmSegment, Set.mem_add,
      Set.mem_image, Set.mem_Icc, mem_ofPred_eq]
    refine ⟨?_, fun ⟨⟨hx0a, hx0b⟩, hx1a, hx1b⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨s₁, ⟨h1a, h1b⟩, rfl⟩, _, ⟨s₂, ⟨h2a, h2b⟩, rfl⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · refine ⟨_, ⟨x 0 / a, ⟨(le_div_iff₀ ha).mpr (by linarith),
          (div_le_iff₀ ha).mpr (by linarith)⟩, rfl⟩, _, ⟨x 1 / b, ⟨(le_div_iff₀ hb).mpr
          (by linarith), (div_le_iff₀ hb).mpr (by linarith)⟩, rfl⟩, ?_⟩
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> [simp [div_mul_cancel₀ _ ha.ne']; simp [div_mul_cancel₀ _ hb.ne']]
  rw [ConvexBody.mixedVolume_def,
    show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Finset.card_empty, Finset.card_singleton, Finset.sum_empty,
    show ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 by decide,
    show (∅ : Finset (Fin 2)) ≠ {0} by decide, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide, show ({(0 : Fin 2)} : Finset _) ≠ {1} by decide,
    show ({(0 : Fin 2)} : Finset _) ≠ {0, 1} by decide,
    show ({(1 : Fin 2)} : Finset _) ≠ {0, 1} by decide, show (0 : Fin 2) ≠ 1 by decide,
    not_false_eq_true, or_self, mixedBlockTuple_apply, Fin.val_zero, Fin.val_one, Nat.lt_one_iff,
    one_ne_zero, ite_true, ite_false, Nat.reduceAdd, Nat.one_lt_ofNat]
  have h0vol : (volume : Measure E₂).real ((0 : ConvexBody E₂) : Set E₂) = 0 := by
    rw [ConvexBody.coe_zero, ← Set.singleton_zero, Measure.real, measure_singleton,
      ENNReal.toReal_zero]
  rw [h0vol, hSx0, hSy0, hSxy, Measure.real, volume_rect_finTwo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [Nat.factorial_two, Nat.cast_ofNat]; ring

/-- Explicit rational lower bound $161 / 5000 \le V(K, L)$ via orthogonal segment inscription. -/
theorem mixedVolume_equilateralCounterexample_lower :
    161 / 5000 ≤ ConvexBody.mixedVolume (mixedBlockTuple
      equilateralCounterexamplePolytope equilateralCounterexampleLens 1 1) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let cI : E₂ := WithLp.toLp 2 ![-(7 / 400 : ℝ), 0]; let vI : E₂ := WithLp.toLp 2 ![23 / 400, 0]
  let vJ : E₂ := WithLp.toLp 2 ![0, 7 / 25]
  let Ibody : ConvexBody E₂ := cI +ᵥ ConvexBody.symmSegment vI
  let Jbody : ConvexBody E₂ := ConvexBody.symmSegment vJ
  have hIK : Ibody ≤ K₀ := by
    let pL : E₂ := WithLp.toLp 2 ![-(3 / 40 : ℝ), 0]; let pR : E₂ := WithLp.toLp 2 ![1 / 25, 0]
    have hpL : pL ∈ K₀ := mem_equilateralPolytope_coords
      (by norm_num) (by nlinarith [hs3]) (by nlinarith [hs3])
    have hpR : pR ∈ K₀ := closedBall_subset_equilateralPolytope (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_toLp_finTwo]; norm_num))
    intro x hx; change x ∈ (Ibody : Set E₂) at hx
    rw [ConvexBody.coe_vadd, ConvexBody.coe_symmSegment] at hx
    rcases hx with ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, rfl⟩; dsimp only
    rw [← show ((1 - s) / 2) • pL + ((1 + s) / 2) • pR = cI +ᵥ s • vI by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [pL, pR, cI, vI]; ring]
    exact K₀.convex hpL hpR (by linarith) (by linarith) (by ring)
  have hJL : Jbody ≤ L₀ := by
    intro x hx; change x ∈ Jbody at hx; rw [ConvexBody.mem_symmSegment] at hx
    rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩; have hs_sq : s ^ 2 ≤ 1 := by nlinarith
    rw [L₀, equilateralCounterexampleLens_def, mem_lensBody, zero_add, zero_sub, div_one,
      dist_eq_norm, dist_eq_norm]
    have hside (c : ℝ) (hc : c ^ 2 = (24 / 25) ^ 2) :
        ‖s • vJ - c • (uDir 0).1‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [show s • vJ - c • (uDir 0).1 = WithLp.toLp 2 ![-c, (7 / 25 : ℝ) * s] by
        apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [vJ, uDir, equilateralDir]; ring,
        norm_toLp_finTwo]; nlinarith)
    refine ⟨hside (1 - 1 / 25) (by norm_num), ?_⟩
    rw [← neg_smul]; exact hside (-(1 - 1 / 25)) (by norm_num)
  have hmono : MV₂ (mixedBlockTuple Ibody Jbody 1 1) ≤ MV₂ (mixedBlockTuple K₀ L₀ 1 1) :=
    ConvexBody.mixedVolume_mono fun i ↦ by
      fin_cases i <;> simp only [mixedBlockTuple_apply] <;> [exact hIK; exact hJL]
  have hvadd : mixedBlockTuple Ibody Jbody 1 1 = fun i : Fin 2 ↦ (if i.1 < 1 then cI else 0) +ᵥ
      mixedBlockTuple (ConvexBody.symmSegment vI) Jbody 1 1 i := by
    funext i; fin_cases i <;> simp [Ibody]
  have heval : MV₂ (mixedBlockTuple Ibody Jbody 1 1) = 161 / 5000 := by
    rw [hvadd, ConvexBody.mixedVolume_vadd,
      mixedVolume_orth_symmSegments_finTwo (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Explicit rational upper bound $V(L, L) \le 77 / 2400$ via a $28$-strip cover. -/
theorem mixedVolume_equilateralCounterexampleLens_upper :
    ConvexBody.mixedVolume (mixedBlockTuple
      equilateralCounterexamplePolytope equilateralCounterexampleLens 0 2) ≤ 77 / 2400 := by
  rw [mixedVolume_mixedBlockTuple_self_right (by decide)]
  let w (k : Fin 14) : ℝ := (196 - (k.1 : ℝ) ^ 2) / 4800
  let strip (p : Fin 14 × Bool) : Set E₂ :=
    if p.2 then {x : E₂ | x 0 ∈ Icc (-w p.1) (w p.1) ∧
      x 1 ∈ Icc ((p.1.1 : ℝ) / 50) (((p.1.1 : ℝ) + 1) / 50)}
    else {x : E₂ | x 0 ∈ Icc (-w p.1) (w p.1) ∧
      x 1 ∈ Icc (-(((p.1.1 : ℝ) + 1) / 50)) (-((p.1.1 : ℝ) / 50))}
  have hw_nn (k : Fin 14) : 0 ≤ w k := by
    have hk : (k.1 : ℝ) ≤ 13 := by exact_mod_cast Nat.le_of_lt_succ k.2
    dsimp only [w]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hcover : (L₀ : Set E₂) ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin 14 × Bool)), strip p := by
    intro x hx; change x ∈ L₀ at hx
    rw [L₀, equilateralCounterexampleLens_def, mem_lensBody, zero_add, zero_sub, div_one,
      dist_eq_norm, dist_eq_norm, ← neg_smul] at hx
    have hsq (c : ℝ) (hc : ‖x - c • (uDir 0).1‖ ≤ 1) : (x 0 - c) ^ 2 + x 1 ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hc
      rwa [show x - c • (uDir 0).1 = WithLp.toLp 2 ![x 0 - c, x 1] by
        apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp [uDir, equilateralDir],
        norm_toLp_finTwo, one_pow] at h
    have habs_sq : (|x 0| + 24 / 25) ^ 2 + x 1 ^ 2 ≤ 1 := by
      rcases le_total 0 (x 0) with hx0 | hx0
      · rw [abs_of_nonneg hx0]; linarith [hsq (-(1 - 1 / 25)) hx.2]
      · rw [abs_of_nonpos hx0]; linarith [hsq (1 - 1 / 25) hx.1]
    have hy_abs : |x 1| ≤ 7 / 25 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      (by rw [sq_abs]; nlinarith [abs_nonneg (x 0)])
    have hx_bound : |x 0| ≤ (196 - (50 * x 1) ^ 2) / 4800 := by nlinarith [sq_nonneg |x 0|]
    have hbin (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 7 / 25) :
        ∃ k : Fin 14, t ∈ Icc ((k.1 : ℝ) / 50) (((k.1 : ℝ) + 1) / 50) ∧
          (k.1 : ℝ) ^ 2 ≤ (50 * t) ^ 2 := by
      let m : ℕ := min 13 ⌊50 * t⌋₊
      have hm_lo : (m : ℝ) ≤ 50 * t := by
        dsimp only [m]; push_cast; exact min_le_of_right_le (Nat.floor_le (by positivity))
      have hm_hi : 50 * t ≤ (m : ℝ) + 1 := by
        rcases le_total 13 ⌊50 * t⌋₊ with h13 | h13
        · rw [show m = 13 from min_eq_left h13]; push_cast; linarith
        · rw [show m = ⌊50 * t⌋₊ from min_eq_right h13]; exact (Nat.lt_floor_add_one (50 * t)).le
      exact ⟨⟨m, lt_of_le_of_lt (min_le_left _ _) (by decide)⟩, ⟨by linarith, by linarith⟩,
        by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩
    rw [Set.mem_iUnion₂]; rcases le_total 0 (x 1) with hy0 | hy0
    · obtain ⟨k, hkI, hksq⟩ := hbin (x 1) hy0 ((le_abs_self _).trans hy_abs)
      exact ⟨(k, true), Finset.mem_univ _,
        abs_le.mp (hx_bound.trans (by dsimp only [w]; linarith)), hkI⟩
    · obtain ⟨k, hkI, hksq⟩ := hbin (-x 1) (by linarith) ((neg_le_abs _).trans hy_abs)
      have hsq_neg : (50 * (-x 1)) ^ 2 = (50 * x 1) ^ 2 := by ring
      exact ⟨(k, false), Finset.mem_univ _,
        abs_le.mp (hx_bound.trans (by dsimp only [w]; linarith)),
        by linarith [hkI.2], by linarith [hkI.1]⟩
  have hstrip_vol (p : Fin 14 × Bool) :
      (volume : Measure E₂) (strip p) = ENNReal.ofReal ((196 - (p.1.1 : ℝ) ^ 2) / 120000) := by
    have hwn := hw_nn p.1
    rcases p with ⟨k, _ | _⟩ <;> simp only [strip, Bool.false_eq_true, ite_false, ite_true] <;>
      · rw [volume_rect_finTwo, ← ENNReal.ofReal_mul (by linarith)]; congr 1; dsimp only [w]; ring
  have hmeas_le : (volume : Measure E₂) (L₀ : Set E₂) ≤
      ∑ p : Fin 14 × Bool, ENNReal.ofReal ((196 - (p.1.1 : ℝ) ^ 2) / 120000) :=
    ((measure_mono hcover).trans (measure_biUnion_finset_le Finset.univ strip)).trans_eq
      (by simp_rw [hstrip_vol])
  have htoReal := ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne hmeas_le
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top] at htoReal
  have hsum_eq : (∑ p : Fin 14 × Bool,
      (ENNReal.ofReal ((196 - (p.1.1 : ℝ) ^ 2) / 120000)).toReal) = 77 / 2400 := by
    simp_rw [show ∀ p : Fin 14 × Bool, (ENNReal.ofReal ((196 - (p.1.1 : ℝ) ^ 2) / 120000)).toReal =
      (196 - (p.1.1 : ℝ) ^ 2) / 120000 from fun p ↦ ENNReal.toReal_ofReal
        (by have := hw_nn p.1; dsimp only [w] at this; linarith)]
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, ← two_mul]
    norm_num [Fin.sum_univ_succ]
  rw [Measure.real]; linarith

/-- **Planar counterexample to the fixed-orientation mixed-volume step inequality**. -/
theorem equilateral_claim_one_counterexample_finTwo :
    let K := equilateralCounterexamplePolytope; let L := equilateralCounterexampleLens
    IsLambdaPolytope 1 K ∧ ¬ IsLambdaLens 1 K ∧ IsLambdaLens 1 L ∧
      inradius K = 1 / 25 ∧ inradius L = 1 / 25 ∧
      Metric.closedBall (0 : E₂) (1 / 25) ⊆ (K : Set E₂) ∧
      Metric.closedBall (0 : E₂) (1 / 25) ⊆ (L : Set E₂) ∧ equilateralTouchSet.card ≤ 2 + 1 ∧
      ConvexBody.mixedVolume (mixedBlockTuple K L 0 2) <
        ConvexBody.mixedVolume (mixedBlockTuple K L 1 1) ∧
      1 < ConvexBody.mixedVolume (mixedBlockTuple K L 1 1) /
        ConvexBody.mixedVolume (mixedBlockTuple K L 0 2) := by
  dsimp only
  obtain ⟨hpoly, hnot_lens⟩ := isLambdaPolytope_equilateralCounterexamplePolytope
  obtain ⟨hinrK, hballK⟩ := inradius_equilateralCounterexamplePolytope
  have hL_lens : IsLambdaLens 1 L₀ :=
    isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 (uDir 0)
  have hinrL : inradius L₀ = 1 / 25 :=
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 (uDir 0)
  have hballL : Metric.closedBall (0 : E₂) (1 / 25) ⊆ (L₀ : Set E₂) :=
    closedBall_subset_lensBody zero_lt_one (by norm_num) (by norm_num) 0 (uDir 0)
  have hlt : MV₂ (mixedBlockTuple K₀ L₀ 0 2) < MV₂ (mixedBlockTuple K₀ L₀ 1 1) := by
    linarith [mixedVolume_equilateralCounterexample_lower,
      mixedVolume_equilateralCounterexampleLens_upper]
  have hpos := mixedVolume_mixedBlockTuple_pos hpoly.1.1 hL_lens.1.1 0 2
  exact ⟨hpoly, hnot_lens, hL_lens, hinrK, hinrL, hballK, hballL,
    by rw [card_equilateralTouchSet], hlt, (one_lt_div hpos).mpr hlt⟩

end PlanarCounterexample

end Papers.arxiv_2511_11901
end
