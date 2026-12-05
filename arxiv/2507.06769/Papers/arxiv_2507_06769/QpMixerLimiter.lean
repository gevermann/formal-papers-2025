module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuancheng Luo, Dmitriy Yamkovoy, Guillermo
   Garcia, "Constraint Optimized Multichannel Mixer-limiter Design", arXiv:2507.06769 (v3),
   https://arxiv.org/abs/2507.06769, DOI: https://doi.org/10.1109/ICASSP55912.2026.11462289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Program Mixer-Limiter and COLA Gain Envelopes

Formalizes Section II (`\label{SEC:QPL}`) of Luo, Yamkovoy, and Garcia (`arXiv:2507.06769v3`):
single-frame and look-ahead quadratic programming (QP) mixer-limiters, constant overlap-add
(COLA) gain envelopes, truncated Toeplitz finite-difference operators, positive semi-definiteness
of the squared-acceleration smoothness kernel matrix, and feasibility of attack-hold-release COLA
windows.

## Main declarations

- `qpObjective`: quadratic polynomial objective `(1 / 2) xᵀ Q x + cᵀ x + d` (`\eqref{EQ:QPL:OBJ}`).
- `convexOn_qpObjective`: convexity of `qpObjective Q c d` whenever `Q.PosSemidef`.
- `frameFeasibleSet`, `augmentedFrame`, `frameConstraintSet`: single-frame and look-ahead sample
  and gain box constraint sets (`\eqref{EQ:QPL:CONSTR_SAMP}`–`\eqref{EQ:QPL:QPFRAME}`).
- `IsColaWindow`, `gainEnvelope`, `envelopedMixture`: COLA window conditions and time-domain
  enveloped output mixture (`\eqref{EQ:QPL:ENVELOPE}`–`\eqref{EQ:QPL:WINDOW}`).
- `gainEnvelope_mem_Icc`, `abs_envelopedMixture_le`: gain envelope bounds `0 ≤ v_n(t) ≤ 1` and
  mixture threshold bound `|y(t)| ≤ τ` for a shared COLA window across channels.
- `exists_channel_dependent_cola_violation`: counterexample showing channel-dependent COLA
  windows `W_n` can violate `|y(t)| ≤ τ`.
- `velocityKernel`, `accelKernel`, `smoothnessKernel`, `truncToeplitz`: finite-difference kernels
  and truncated Toeplitz operator (`\eqref{EQ:QPL:FINITE_DIFF_KER}`–`\eqref{EQ:QPL:TOP}`).
- `truncToeplitz_smoothness_eq`, `truncToeplitz_smoothness_posSemidef`: exact decomposition
  `T_0^M(ν_R) = (T_0^M(ν_a))² + e_0 e_0ᵀ + e_{M-1} e_{M-1}ᵀ` and positive semi-definiteness.
- `exists_feasible_cola_window`: existence of a feasible attack-hold-release COLA window for
  `T_R - T_A < M` when `M = K * F` (`\eqref{EQ:QPL:WIN_DYN}`–`\eqref{EQ:QPL:WIN_OPT}`).

## Source correspondence

- `\label{EQ:QPL:CONSTR_SAMP}`–`\label{EQ:QPL:QPFRAME}` (`flexlim_icassp_v3.tex:159-234`)
- `\label{EQ:QPL:ENVELOPE}`–`\label{EQ:QPL:WINDOW}` (`flexlim_icassp_v3.tex:236-267`)
- `\label{EQ:QPL:WIN_DYN}`–`\label{EQ:QPL:TOP}` (`flexlim_icassp_v3.tex:289-350`)
-/

public section

namespace Papers.arxiv_2507_06769

open scoped BigOperators Matrix

section QpObjective

/-- Quadratic polynomial objective `f(x) = (1 / 2) xᵀ Q x + cᵀ x + d` (`\eqref{EQ:QPL:OBJ}`). -/
@[expose] noncomputable def qpObjective {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (c : Fin N → ℝ) (d : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + (c ⬝ᵥ x) + d

/-- Unfolding lemma for `qpObjective`. -/
lemma qpObjective_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (d : ℝ) :
    qpObjective Q c d = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + (c ⬝ᵥ x) + d :=
  rfl

/-- Evaluation lemma for `qpObjective`. -/
@[simp]
lemma qpObjective_apply {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (d : ℝ)
    (x : Fin N → ℝ) :
    qpObjective Q c d x = (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + (c ⬝ᵥ x) + d := by
  simp [qpObjective]

private lemma symm_dotProduct_mulVec_comm {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsSymm) (x y : Fin N → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  calc
    x ⬝ᵥ (Q *ᵥ y) = (x ᵥ* Q) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (Qᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = (Q *ᵥ x) ⬝ᵥ y := by rw [hQ.eq]
    _ = y ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _

private lemma quadForm_convex_identity {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsSymm) (x y : Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) +
        a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) =
      a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) := by
  have hxy : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := symm_dotProduct_mulVec_comm hQ x y
  have h1 : (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a * a * (x ⬝ᵥ (Q *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Q *ᵥ y)) +
        b * b * (y ⬝ᵥ (Q *ᵥ y)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
    ring
  have h2 : (x - y) ⬝ᵥ (Q *ᵥ (x - y)) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ y)) + y ⬝ᵥ (Q *ᵥ y) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hxy]
    ring
  rw [h1, h2]
  have ha : a * a + a * b = a := by
    calc
      a * a + a * b = a * (a + b) := by ring
      _ = a := by rw [hab, mul_one]
  have hb : b * b + a * b = b := by
    calc
      b * b + a * b = b * (a + b) := by ring
      _ = b := by rw [hab, mul_one]
  calc
    a * a * (x ⬝ᵥ (Q *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Q *ᵥ y)) + b * b * (y ⬝ᵥ (Q *ᵥ y)) +
        a * b * (x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ y)) + y ⬝ᵥ (Q *ᵥ y))
      = (a * a + a * b) * (x ⬝ᵥ (Q *ᵥ x)) + (b * b + a * b) * (y ⬝ᵥ (Q *ᵥ y)) := by ring
    _ = a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) := by rw [ha, hb]

/-- When `Q` is positive semi-definite, `qpObjective Q c d` is convex on `ℝ^N`. -/
theorem convexOn_qpObjective {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosSemidef)
    (c : Fin N → ℝ) (d : ℝ) :
    ConvexOn ℝ Set.univ (qpObjective Q c d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : Q.IsSymm := hQ.isHermitian
  have hnonneg : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := by
    simpa using hQ.dotProduct_mulVec_nonneg (x - y)
  have hid := quadForm_convex_identity hsymm x y hab
  have hlin : c ⬝ᵥ (a • x + b • y) = a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) := by
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hd : d = a * d + b * d := by
    calc
      d = (a + b) * d := by rw [hab, one_mul]
      _ = a * d + b * d := by ring
  simp only [qpObjective_apply, smul_eq_mul, hlin]
  have hprod : 0 ≤ (1 / 2 : ℝ) * (a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hb) hnonneg)
  linarith

end QpObjective

section FrameConstraints

/-- Feasible gain set for a single frame matrix `S`, mixture bound `τ`, and box bounds `l, u`
(`\eqref{EQ:QPL:CONSTR_SAMP}`–`\eqref{EQ:QPL:CONSTR}`). -/
def frameFeasibleSet {F N : ℕ} (S : Matrix (Fin F) (Fin N) ℝ) (τ : ℝ)
    (l u : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ m : Fin F, -τ ≤ (S *ᵥ x) m ∧ (S *ᵥ x) m ≤ τ) ∧
    (∀ n : Fin N, l n ≤ x n ∧ x n ≤ u n)}

/-- Membership characterization for `frameFeasibleSet`. -/
@[simp]
lemma mem_frameFeasibleSet_iff {F N : ℕ} {S : Matrix (Fin F) (Fin N) ℝ} {τ : ℝ}
    {l u x : Fin N → ℝ} :
    x ∈ frameFeasibleSet S τ l u ↔
      (∀ m : Fin F, -τ ≤ (S *ᵥ x) m ∧ (S *ᵥ x) m ≤ τ) ∧
        (∀ n : Fin N, l n ≤ x n ∧ x n ≤ u n) := by
  simp [frameFeasibleSet]

/-- `frameFeasibleSet` is convex. -/
theorem convex_frameFeasibleSet {F N : ℕ} (S : Matrix (Fin F) (Fin N) ℝ) (τ : ℝ)
    (l u : Fin N → ℝ) :
    Convex ℝ (frameFeasibleSet S τ l u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_frameFeasibleSet_iff] at hx hy ⊢
  refine ⟨fun m ↦ ?_, fun n ↦ ?_⟩
  · have hmul : (S *ᵥ (a • x + b • y)) m = a * (S *ᵥ x) m + b * (S *ᵥ y) m := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul]
    constructor
    · calc
        -τ = a * (-τ) + b * (-τ) := by
          calc
            -τ = (a + b) * (-τ) := by rw [hab, one_mul]
            _ = a * (-τ) + b * (-τ) := by ring
        _ ≤ a * (S *ᵥ x) m + b * (S *ᵥ y) m :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 m).1 ha)
            (mul_le_mul_of_nonneg_left (hy.1 m).1 hb)
    · calc
        a * (S *ᵥ x) m + b * (S *ᵥ y) m ≤ a * τ + b * τ :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 m).2 ha)
            (mul_le_mul_of_nonneg_left (hy.1 m).2 hb)
        _ = τ := by
          calc
            a * τ + b * τ = (a + b) * τ := by ring
            _ = τ := by rw [hab, one_mul]
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · calc
        l n = a * l n + b * l n := by
          calc
            l n = (a + b) * l n := by rw [hab, one_mul]
            _ = a * l n + b * l n := by ring
        _ ≤ a * x n + b * y n :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 n).1 ha)
            (mul_le_mul_of_nonneg_left (hy.2 n).1 hb)
    · calc
        a * x n + b * y n ≤ a * u n + b * u n :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 n).2 ha)
            (mul_le_mul_of_nonneg_left (hy.2 n).2 hb)
        _ = u n := by
          calc
            a * u n + b * u n = (a + b) * u n := by ring
            _ = u n := by rw [hab, one_mul]

/-- The zero vector is feasible whenever `τ ≥ 0` and `l ≤ 0 ≤ u`. -/
theorem zero_mem_frameFeasibleSet {F N : ℕ} (S : Matrix (Fin F) (Fin N) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) {l u : Fin N → ℝ} (hl : ∀ n, l n ≤ 0) (hu : ∀ n, 0 ≤ u n) :
    (0 : Fin N → ℝ) ∈ frameFeasibleSet S τ l u := by
  rw [mem_frameFeasibleSet_iff]
  refine ⟨fun m ↦ ?_, fun n ↦ ⟨hl n, hu n⟩⟩
  simp only [Matrix.mulVec_zero, Pi.zero_apply]
  exact ⟨neg_nonpos.mpr hτ, hτ⟩

/-- The `(k + 1)`-th augmented frame `S^{k+1} ∈ ℝ^{(F+L) × N}` extracted from an audio stream `Y`
with frame size `F` and look-ahead `L` (`\eqref{EQ:QPL:STREAM}`). -/
def augmentedFrame {N : ℕ} (Y : ℤ → Fin N → ℝ) (F L : ℕ) (k : ℕ) :
    Matrix (Fin (F + L)) (Fin N) ℝ :=
  Matrix.of fun m n ↦ Y ((m.val + 1 : ℤ) + (k : ℤ) * (F : ℤ)) n

/-- Evaluation of `augmentedFrame`. -/
@[simp]
lemma augmentedFrame_apply {N : ℕ} (Y : ℤ → Fin N → ℝ) (F L k : ℕ)
    (m : Fin (F + L)) (n : Fin N) :
    augmentedFrame Y F L k m n = Y ((m.val + 1 : ℤ) + (k : ℤ) * (F : ℤ)) n := by
  simp [augmentedFrame]

/-- Constraint set `ξ^{k+1}` for the `(k + 1)`-th augmented frame (`\eqref{EQ:QPL:QPFRAME}`). -/
def frameConstraintSet {N : ℕ} (Y : ℤ → Fin N → ℝ) (F L : ℕ) (τ : ℝ)
    (u : Fin N → ℝ) (k : ℕ) : Set (Fin N → ℝ) :=
  frameFeasibleSet (augmentedFrame Y F L k) τ 0 u

/-- Membership characterization for `frameConstraintSet`. -/
@[simp]
lemma mem_frameConstraintSet_iff {N : ℕ} {Y : ℤ → Fin N → ℝ} {F L : ℕ} {τ : ℝ}
    {u x : Fin N → ℝ} {k : ℕ} :
    x ∈ frameConstraintSet Y F L τ u k ↔
      (∀ m : Fin (F + L), -τ ≤ (augmentedFrame Y F L k *ᵥ x) m ∧
        (augmentedFrame Y F L k *ᵥ x) m ≤ τ) ∧
      (∀ n : Fin N, 0 ≤ x n ∧ x n ≤ u n) := by
  simp [frameConstraintSet]

end FrameConstraints

section ColaEnvelope

/-- Discrete constant overlap-add (COLA) window property on support `{1, ..., F + L}` with hop
size `F` (`\eqref{EQ:QPL:WINDOW}`). -/
def IsColaWindow (F L : ℕ) (W : ℤ → ℝ) : Prop :=
  (∀ s : ℤ, 1 ≤ s → s ≤ (F + L : ℤ) → 0 ≤ W s ∧ W s ≤ 1) ∧
  (∀ s : ℤ, s < 1 ∨ (F + L : ℤ) < s → W s = 0) ∧
  (∀ t : ℤ, ∑ k ∈ Finset.Icc ((t - (F + L : ℤ)) / (F : ℤ)) ((t - 1) / (F : ℤ)),
    W (t - k * (F : ℤ)) = 1)

/-- Every sample of a COLA window is non-negative. -/
lemma IsColaWindow.nonneg {F L : ℕ} {W : ℤ → ℝ} (hW : IsColaWindow F L W) (s : ℤ) :
    0 ≤ W s := by
  by_cases hs : 1 ≤ s ∧ s ≤ (F + L : ℤ)
  · exact (hW.1 s hs.1 hs.2).1
  · push Not at hs
    have hor : s < 1 ∨ (F + L : ℤ) < s := by
      by_cases h1 : 1 ≤ s
      · exact Or.inr (hs h1)
      · exact Or.inl (by linarith)
    rw [hW.2.1 s hor]

/-- COLA weighted gain envelope `v_n(t) = ∑_{k=0}^{kMax} W_n(t - kF) x_{k+1,n}`
(`\eqref{EQ:QPL:ENVELOPE}`). -/
def gainEnvelope {N : ℕ} (F : ℕ) (W : Fin N → ℤ → ℝ) (x : ℕ → Fin N → ℝ)
    (kMax : ℕ) (t : ℤ) (n : Fin N) : ℝ :=
  ∑ k ∈ Finset.range (kMax + 1), W n (t - (k : ℤ) * (F : ℤ)) * x k n

/-- Enveloped output mixture `y(t) = ∑_{n} Y(t, n) v_n(t)` (`\eqref{EQ:QPL:ENVELOPE}`). -/
def envelopedMixture {N : ℕ} (Y : ℤ → Fin N → ℝ) (F : ℕ) (W : Fin N → ℤ → ℝ)
    (x : ℕ → Fin N → ℝ) (kMax : ℕ) (t : ℤ) : ℝ :=
  ∑ n : Fin N, Y t n * gainEnvelope F W x kMax t n

private lemma cola_range_sum_le_one {F L : ℕ} (hF : 0 < F) {W : ℤ → ℝ}
    (hW : IsColaWindow F L W) (kMax : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.range (kMax + 1), W (t - (k : ℤ) * (F : ℤ)) ≤ 1 := by
  have hF_pos : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF
  let a : ℤ := (t - (F + L : ℤ)) / (F : ℤ)
  let b : ℤ := (t - 1) / (F : ℤ)
  let S_cast : Finset ℤ := (Finset.range (kMax + 1)).image Nat.cast
  have h_eq_cast :
      ∑ k ∈ Finset.range (kMax + 1), W (t - (k : ℤ) * (F : ℤ)) =
        ∑ z ∈ S_cast, W (t - z * (F : ℤ)) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Nat.cast_injective hij
  rw [h_eq_cast]
  let S_act : Finset ℤ :=
    S_cast.filter fun z ↦ 1 ≤ t - z * (F : ℤ) ∧ t - z * (F : ℤ) ≤ (F + L : ℤ)
  have h_act_eq : ∑ z ∈ S_cast, W (t - z * (F : ℤ)) = ∑ z ∈ S_act, W (t - z * (F : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz_not ↦ ?_
    simp only [S_act, Finset.mem_filter, not_and_or, not_le] at hz_not
    apply hW.2.1
    rcases hz_not with hnot_mem | hlt | hgt
    · contradiction
    · exact Or.inl hlt
    · exact Or.inr hgt
  rw [h_act_eq]
  have h_sub_act : S_act ⊆ Finset.Icc a b := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
    simp only [Finset.mem_Icc, a, b]
    refine ⟨?_, ?_⟩
    · have hdiv : (t - (F + L : ℤ)) / (F : ℤ) ≤ (z * (F : ℤ)) / (F : ℤ) :=
        Int.ediv_le_ediv hF_pos (by linarith)
      rwa [Int.mul_ediv_cancel _ (ne_of_gt hF_pos)] at hdiv
    · exact (Int.le_ediv_iff_mul_le hF_pos).mpr (by linarith)
  calc
    ∑ z ∈ S_act, W (t - z * (F : ℤ))
      ≤ ∑ z ∈ Finset.Icc a b, W (t - z * (F : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub_act (fun z _ _ ↦ hW.nonneg _)
    _ = 1 := hW.2.2 t

/-- Each channel gain envelope satisfies `0 ≤ v_n(t) ≤ 1` (`\eqref{EQ:QPL:ENVELOPE}`). -/
theorem gainEnvelope_mem_Icc {N : ℕ} {F L : ℕ} (hF : 0 < F) {W : Fin N → ℤ → ℝ}
    (hW : ∀ n, IsColaWindow F L (W n)) {x : ℕ → Fin N → ℝ} {kMax : ℕ}
    (hx : ∀ k ≤ kMax, ∀ n, 0 ≤ x k n ∧ x k n ≤ 1) (t : ℤ) (n : Fin N) :
    0 ≤ gainEnvelope F W x kMax t n ∧ gainEnvelope F W x kMax t n ≤ 1 := by
  dsimp only [gainEnvelope]
  constructor
  · refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_nonneg ((hW n).nonneg _) (hx k hk_le n).1
  · calc
      ∑ k ∈ Finset.range (kMax + 1), W n (t - (k : ℤ) * (F : ℤ)) * x k n
        ≤ ∑ k ∈ Finset.range (kMax + 1), W n (t - (k : ℤ) * (F : ℤ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact mul_le_of_le_one_right ((hW n).nonneg _) (hx k hk_le n).2
      _ ≤ 1 := cola_range_sum_le_one hF (hW n) kMax t

/-- When all channels use a shared COLA window `W` and each frame solution `x k` satisfies the
augmented frame constraints `frameConstraintSet Y F L τ u k` with `u ≤ 1`, the enveloped output
mixture satisfies `|y(t)| ≤ τ` at every time `t`. -/
theorem abs_envelopedMixture_le {N : ℕ} {Y : ℤ → Fin N → ℝ} {F L : ℕ} (hF : 0 < F)
    {τ : ℝ} (hτ : 0 ≤ τ) {u : Fin N → ℝ} {W : ℤ → ℝ} (hW : IsColaWindow F L W)
    {x : ℕ → Fin N → ℝ} {kMax : ℕ}
    (hx : ∀ k ≤ kMax, x k ∈ frameConstraintSet Y F L τ u k) (t : ℤ) :
    |envelopedMixture Y F (fun _ ↦ W) x kMax t| ≤ τ := by
  have hswap :
      envelopedMixture Y F (fun _ ↦ W) x kMax t =
        ∑ k ∈ Finset.range (kMax + 1),
          W (t - (k : ℤ) * (F : ℤ)) * (∑ n : Fin N, Y t n * x k n) := by
    dsimp only [envelopedMixture, gainEnvelope]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  have hterm : ∀ k ∈ Finset.range (kMax + 1),
      |W (t - (k : ℤ) * (F : ℤ)) * (∑ n : Fin N, Y t n * x k n)| ≤
        W (t - (k : ℤ) * (F : ℤ)) * τ := by
    intro k hk
    have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [abs_mul, abs_of_nonneg (hW.nonneg _)]
    by_cases h_supp : 1 ≤ t - (k : ℤ) * (F : ℤ) ∧ t - (k : ℤ) * (F : ℤ) ≤ (F + L : ℤ)
    · have hm_lt : (t - (k : ℤ) * (F : ℤ) - 1).toNat < F + L := by omega
      let m : Fin (F + L) := ⟨(t - (k : ℤ) * (F : ℤ) - 1).toNat, hm_lt⟩
      have hm_idx : (m.val + 1 : ℤ) + (k : ℤ) * (F : ℤ) = t := by
        dsimp only [m]
        omega
      have hfeas := ((mem_frameConstraintSet_iff.mp (hx k hk_le)).1 m)
      have hdot : (augmentedFrame Y F L k *ᵥ x k) m = ∑ n : Fin N, Y t n * x k n := by
        simp only [Matrix.mulVec, dotProduct, augmentedFrame_apply, hm_idx]
      rw [hdot] at hfeas
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hfeas) (hW.nonneg _)
    · push Not at h_supp
      have hor : t - (k : ℤ) * (F : ℤ) < 1 ∨ (F + L : ℤ) < t - (k : ℤ) * (F : ℤ) := by
        by_cases h1 : 1 ≤ t - (k : ℤ) * (F : ℤ)
        · exact Or.inr (h_supp h1)
        · exact Or.inl (by linarith)
      rw [hW.2.1 _ hor]
      simp
  calc
    |∑ k ∈ Finset.range (kMax + 1),
        W (t - (k : ℤ) * (F : ℤ)) * (∑ n : Fin N, Y t n * x k n)|
      ≤ ∑ k ∈ Finset.range (kMax + 1),
          |W (t - (k : ℤ) * (F : ℤ)) * (∑ n : Fin N, Y t n * x k n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (kMax + 1), W (t - (k : ℤ) * (F : ℤ)) * τ :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (kMax + 1), W (t - (k : ℤ) * (F : ℤ))) * τ := by
        rw [Finset.sum_mul]
    _ ≤ 1 * τ := mul_le_mul_of_nonneg_right (cola_range_sum_le_one hF hW kMax t) hτ
    _ = τ := one_mul τ

private def counterexampleStream (_t : ℤ) (n : Fin 2) : ℝ :=
  if n = 0 then 1 else -1

private def counterexampleWin (n : Fin 2) (s : ℤ) : ℝ :=
  if n = 0 then (if s = 1 then 1 else 0) else (if s = 2 then 1 else 0)

private def counterexampleGains (k : ℕ) (_n : Fin 2) : ℝ :=
  if k = 0 then 1 else 0

private lemma counterexampleWin_isCola (n : Fin 2) : IsColaWindow 1 1 (counterexampleWin n) := by
  refine ⟨fun s hs1 hs2 ↦ ?_, fun s hor ↦ ?_, fun t ↦ ?_⟩
  · fin_cases n <;> dsimp only [counterexampleWin] <;> split_ifs <;> norm_num
  · fin_cases n <;> dsimp only [counterexampleWin] <;> split_ifs <;> first | rfl | omega
  · simp only [Nat.cast_one, mul_one]
    have h_int : (t - (1 + 1 : ℤ)) / 1 = t - 2 := by simp
    have h_int2 : (t - 1) / 1 = t - 1 := by simp
    rw [h_int, h_int2]
    have h_icc : Finset.Icc (t - 2) (t - 1) = {t - 2, t - 1} := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [h_icc, Finset.sum_pair (by omega)]
    fin_cases n <;> simp [counterexampleWin]

/-- Counterexample to `\eqref{EQ:QPL:ENVELOPE}`–`\eqref{EQ:QPL:WINDOW}` when windows `W_n` depend
on the channel index `n`: with `N = 2`, `F = 1`, `L = 1`, `τ = 1/4`, `u = (1, 1)`, valid COLA
windows `W_0, W_1`, and feasible frame solutions `x_k ∈ ξ^{k+1}`, the output mixture at `t = 2`
satisfies `y(2) = -1`, violating `-τ ≤ y(2) ≤ τ`. -/
theorem exists_channel_dependent_cola_violation :
    ∃ (Y : ℤ → Fin 2 → ℝ) (W : Fin 2 → ℤ → ℝ) (x : ℕ → Fin 2 → ℝ),
      (∀ n, IsColaWindow 1 1 (W n)) ∧
      (∀ k, x k ∈ frameConstraintSet Y 1 1 (1 / 4) (fun _ ↦ 1) k) ∧
      envelopedMixture Y 1 W x 2 2 = -1 ∧
      ¬ (-(1 / 4 : ℝ) ≤ envelopedMixture Y 1 W x 2 2 ∧
          envelopedMixture Y 1 W x 2 2 ≤ (1 / 4 : ℝ)) := by
  refine ⟨counterexampleStream, counterexampleWin, counterexampleGains,
    counterexampleWin_isCola, fun k ↦ ?_, ?_, ?_⟩
  · rw [mem_frameConstraintSet_iff]
    refine ⟨fun m ↦ ?_, fun n ↦ ?_⟩
    · fin_cases m <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augmentedFrame_apply,
          counterexampleStream, counterexampleGains]
    · fin_cases n <;> dsimp only [counterexampleGains] <;> split_ifs <;> norm_num
  · simp [envelopedMixture, gainEnvelope, Fin.sum_univ_two, counterexampleStream,
      counterexampleWin, counterexampleGains]
  · simp only [envelopedMixture, gainEnvelope, Fin.sum_univ_two, Finset.sum_range_succ,
      Finset.sum_range_zero, counterexampleStream, counterexampleWin, counterexampleGains]
    norm_num

end ColaEnvelope

section ToeplitzKernels

/-- First-order forward velocity finite-difference kernel `ν_v`
(`\eqref{EQ:QPL:FINITE_DIFF_KER}`). -/
def velocityKernel (t : ℤ) : ℝ :=
  if t = 1 then 1 else if t = 0 then -1 else 0

/-- Second-order central acceleration finite-difference kernel `ν_a`
(`\eqref{EQ:QPL:FINITE_DIFF_KER}`). -/
def accelKernel (t : ℤ) : ℝ :=
  if t = 1 ∨ t = -1 then 1 else if t = 0 then -2 else 0

/-- Squared-acceleration smoothness kernel `ν_R = ν_a * ν_a`
(`\eqref{EQ:QPL:FINITE_DIFF}`–`\eqref{EQ:QPL:FINITE_DIFF_KER}`). -/
def smoothnessKernel (t : ℤ) : ℝ :=
  if t = 0 then 6 else if t = 1 ∨ t = -1 then -4 else if t = 2 ∨ t = -2 then 1 else 0

/-- Verification that `smoothnessKernel` equals the discrete self-convolution `ν_a * ν_a`. -/
theorem smoothnessKernel_eq_conv (t : ℤ) :
    smoothnessKernel t = ∑ s ∈ Finset.Icc (-1 : ℤ) 1, accelKernel s * accelKernel (t - s) := by
  have h_icc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h_icc]
  have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  by_cases hfar : 2 < t ∨ t < -2
  · have hs : smoothnessKernel t = 0 := by
      dsimp only [smoothnessKernel]; split_ifs <;> first | rfl | omega
    have ha1 : accelKernel (t - -1) = 0 := by
      dsimp only [accelKernel]; split_ifs <;> first | rfl | omega
    have ha0 : accelKernel (t - 0) = 0 := by
      dsimp only [accelKernel]; split_ifs <;> first | rfl | omega
    have hap1 : accelKernel (t - 1) = 0 := by
      dsimp only [accelKernel]; split_ifs <;> first | rfl | omega
    rw [hs, ha1, ha0, hap1]
    ring
  · have ht : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [smoothnessKernel, accelKernel] <;>
      norm_num

/-- Truncated Toeplitz operator `T_a^b(ν) ∈ ℝ^{(b - a) × M}` (`\eqref{EQ:QPL:TOP}`). -/
def truncToeplitz (ν : ℤ → ℝ) (a b M : ℕ) : Matrix (Fin (b - a)) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if (j.val : ℤ) - (i.val : ℤ) ≤ (b : ℤ) then
      ν ((j.val : ℤ) - (i.val : ℤ) - (a : ℤ))
    else
      0

/-- Evaluation of `truncToeplitz`. -/
@[simp]
lemma truncToeplitz_apply (ν : ℤ → ℝ) (a b M : ℕ) (i : Fin (b - a)) (j : Fin M) :
    truncToeplitz ν a b M i j =
      if (j.val : ℤ) - (i.val : ℤ) ≤ (b : ℤ) then
        ν ((j.val : ℤ) - (i.val : ℤ) - (a : ℤ))
      else
        0 := by
  simp [truncToeplitz]

private lemma truncToeplitz_zero_M_apply (ν : ℤ → ℝ) (M : ℕ) (i j : Fin M) :
    truncToeplitz ν 0 M M i j = ν ((j.val : ℤ) - (i.val : ℤ)) := by
  have hle : (j.val : ℤ) - (i.val : ℤ) ≤ (M : ℤ) := by omega
  simp [truncToeplitz_apply, hle]

private lemma accelKernel_sq_row_sum (M : ℕ) (i j : Fin (M + 1)) :
    (∑ k : Fin (M + 1), accelKernel ((k.val : ℤ) - (i.val : ℤ)) *
        accelKernel ((j.val : ℤ) - (k.val : ℤ))) =
      (if 0 < i.val then accelKernel ((j.val : ℤ) - (i.val : ℤ) + 1) else 0) +
      (-2) * accelKernel ((j.val : ℤ) - (i.val : ℤ)) +
      (if i.val < M then accelKernel ((j.val : ℤ) - (i.val : ℤ) - 1) else 0) := by
  let S : Finset (Fin (M + 1)) :=
    (if h0 : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅) ∪
    {i} ∪
    (if hM : i.val < M then {⟨i.val + 1, by omega⟩} else ∅)
  have h_outside : ∀ k ∈ Finset.univ, k ∉ S →
      accelKernel ((k.val : ℤ) - (i.val : ℤ)) *
        accelKernel ((j.val : ℤ) - (k.val : ℤ)) = 0 := by
    intro k _ hk
    simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hk
    have hne : (k.val : ℤ) - (i.val : ℤ) ≠ 1 ∧
        (k.val : ℤ) - (i.val : ℤ) ≠ -1 ∧
        (k.val : ℤ) - (i.val : ℤ) ≠ 0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro h1
        have hM : i.val < M := by omega
        apply hk.2
        simp only [hM, ↓reduceDIte, Finset.mem_singleton]
        ext; dsimp only; omega
      · intro hm1
        have h0 : 0 < i.val := by omega
        apply hk.1.1
        simp only [h0, ↓reduceDIte, Finset.mem_singleton]
        ext; dsimp only; omega
      · intro h0
        apply hk.1.2
        ext; omega
    have ha0 : accelKernel ((k.val : ℤ) - (i.val : ℤ)) = 0 := by
      dsimp only [accelKernel]
      simp [hne.1, hne.2.1, hne.2.2]
    rw [ha0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) h_outside]
  have hdisj1 : Disjoint
      ((if h0 : 0 < i.val then ({⟨i.val - 1, by omega⟩} : Finset (Fin (M + 1))) else ∅) ∪ {i})
      (if hM : i.val < M then ({⟨i.val + 1, by omega⟩} : Finset (Fin (M + 1))) else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    by_cases hM : i.val < M
    · simp only [hM, ↓reduceDIte, Finset.mem_singleton] at hx2
      subst hx2
      simp only [Finset.mem_union, Finset.mem_singleton] at hx1
      rcases hx1 with hleft | hmid
      · by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte, Finset.mem_singleton] at hleft
          have := congrArg Fin.val hleft; dsimp only at this; omega
        · simp only [h0, ↓reduceDIte, Finset.notMem_empty] at hleft
      · have := congrArg Fin.val hmid; dsimp only at this; omega
    · simp only [hM, ↓reduceDIte, Finset.notMem_empty] at hx2
  have hdisj2 : Disjoint
      (if h0 : 0 < i.val then ({⟨i.val - 1, by omega⟩} : Finset (Fin (M + 1))) else ∅)
      ({i} : Finset (Fin (M + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_singleton] at hx2
    subst hx2
    by_cases h0 : 0 < x.val
    · simp only [h0, ↓reduceDIte, Finset.mem_singleton] at hx1
      have := congrArg Fin.val hx1; dsimp only at this; omega
    · simp only [h0, ↓reduceDIte, Finset.notMem_empty] at hx1
  dsimp only [S]
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hmid :
      accelKernel ((i.val : ℤ) - (i.val : ℤ)) * accelKernel ((j.val : ℤ) - (i.val : ℤ)) =
        (-2) * accelKernel ((j.val : ℤ) - (i.val : ℤ)) := by
    have ha0 : accelKernel 0 = -2 := by simp [accelKernel]
    simp [ha0]
  rw [hmid]
  congr 1
  · congr 1
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte, Finset.sum_singleton, ↓reduceIte]
      have h1 : (((⟨i.val - 1, by omega⟩ : Fin (M + 1)).val : ℤ) - (i.val : ℤ)) = -1 := by
        dsimp only; omega
      have h2 : ((j.val : ℤ) - ((⟨i.val - 1, by omega⟩ : Fin (M + 1)).val : ℤ)) =
          (j.val : ℤ) - (i.val : ℤ) + 1 := by
        dsimp only; omega
      have ham1 : accelKernel (-1) = 1 := by simp [accelKernel]
      rw [h1, h2, ham1, one_mul]
    · simp only [h0, ↓reduceDIte, Finset.sum_empty, ↓reduceIte]
  · by_cases hM : i.val < M
    · simp only [hM, ↓reduceDIte, Finset.sum_singleton, ↓reduceIte]
      have h1 : (((⟨i.val + 1, by omega⟩ : Fin (M + 1)).val : ℤ) - (i.val : ℤ)) = 1 := by
        dsimp only; omega
      have h2 : ((j.val : ℤ) - ((⟨i.val + 1, by omega⟩ : Fin (M + 1)).val : ℤ)) =
          (j.val : ℤ) - (i.val : ℤ) - 1 := by
        dsimp only; omega
      have ha1 : accelKernel 1 = 1 := by simp [accelKernel]
      rw [h1, h2, ha1, one_mul]
    · simp only [hM, ↓reduceDIte, Finset.sum_empty, ↓reduceIte]

/-- Exact positive semi-definite decomposition
`T_0^{M+1}(ν_R) = (T_0^{M+1}(ν_a))² + e_0 e_0ᵀ + e_M e_Mᵀ` (`\eqref{EQ:QPL:WIN_OPT}`). -/
theorem truncToeplitz_smoothness_eq (M : ℕ) :
    truncToeplitz smoothnessKernel 0 (M + 1) (M + 1) =
      (truncToeplitz accelKernel 0 (M + 1) (M + 1)) ^ 2 +
        Matrix.vecMulVec (Pi.single (0 : Fin (M + 1)) (1 : ℝ))
          (Pi.single (0 : Fin (M + 1)) (1 : ℝ)) +
        Matrix.vecMulVec (Pi.single (Fin.last M) (1 : ℝ))
          (Pi.single (Fin.last M) (1 : ℝ)) := by
  ext i j
  rw [sq, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply,
    truncToeplitz_zero_M_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  simp only [truncToeplitz_zero_M_apply]
  rw [accelKernel_sq_row_sum]
  have hi0 : (i = 0) ↔ (i.val = 0) := Fin.ext_iff
  have hj0 : (j = 0) ↔ (j.val = 0) := Fin.ext_iff
  have hiM : (i = Fin.last M) ↔ (i.val = M) :=
    ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have hjM : (j = Fin.last M) ↔ (j.val = M) :=
    ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have hi_le : i.val ≤ M := by have := i.isLt; omega
  have hj_le : j.val ≤ M := by have := j.isLt; omega
  have hfl1 : (Fin.last M : Fin (M + 1)).val = M := rfl
  have hfl2 : (Fin.last M : Fin (M + 1 - 0)).val = M := rfl
  simp only [Pi.single_apply, hi0, hj0, hiM, hjM]
  generalize hd : (j.val : ℤ) - (i.val : ℤ) = d
  by_cases hd_far : 2 < d ∨ d < -2
  · have hs0 : smoothnessKernel d = 0 := by
      unfold smoothnessKernel; split_ifs <;> first | rfl | omega
    have ha0 : accelKernel d = 0 := by
      unfold accelKernel; split_ifs <;> first | rfl | omega
    have hap0 : accelKernel (d + 1) = 0 := by
      unfold accelKernel; split_ifs <;> first | rfl | omega
    have ham0 : accelKernel (d - 1) = 0 := by
      unfold accelKernel; split_ifs <;> first | rfl | omega
    rw [hs0, ha0, hap0, ham0]
    split_ifs <;> norm_num <;> omega
  · have hd_range : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_range with rfl | rfl | rfl | rfl | rfl
    · have hs : smoothnessKernel (-2) = 1 := by simp [smoothnessKernel]
      have ha : accelKernel (-2) = 0 := by simp [accelKernel]
      have hap : accelKernel (-2 + 1) = 1 := by simp [accelKernel]
      have ham : accelKernel (-2 - 1) = 0 := by simp [accelKernel]
      rw [hs, ha, hap, ham]
      split_ifs <;> norm_num <;> omega
    · have hs : smoothnessKernel (-1) = -4 := by simp [smoothnessKernel]
      have ha : accelKernel (-1) = 1 := by simp [accelKernel]
      have hap : accelKernel (-1 + 1) = -2 := by simp [accelKernel]
      have ham : accelKernel (-1 - 1) = 0 := by simp [accelKernel]
      rw [hs, ha, hap, ham]
      split_ifs <;> norm_num <;> omega
    · have hs : smoothnessKernel 0 = 6 := by simp [smoothnessKernel]
      have ha : accelKernel 0 = -2 := by simp [accelKernel]
      have hap : accelKernel (0 + 1) = 1 := by simp [accelKernel]
      have ham : accelKernel (0 - 1) = 1 := by simp [accelKernel]
      rw [hs, ha, hap, ham]
      split_ifs <;> norm_num <;> omega
    · have hs : smoothnessKernel 1 = -4 := by simp [smoothnessKernel]
      have ha : accelKernel 1 = 1 := by simp [accelKernel]
      have hap : accelKernel (1 + 1) = 0 := by simp [accelKernel]
      have ham : accelKernel (1 - 1) = -2 := by simp [accelKernel]
      rw [hs, ha, hap, ham]
      split_ifs <;> norm_num <;> omega
    · have hs : smoothnessKernel 2 = 1 := by simp [smoothnessKernel]
      have ha : accelKernel 2 = 0 := by simp [accelKernel]
      have hap : accelKernel (2 + 1) = 0 := by simp [accelKernel]
      have ham : accelKernel (2 - 1) = 1 := by simp [accelKernel]
      rw [hs, ha, hap, ham]
      split_ifs <;> norm_num <;> omega

/-- The squared-acceleration truncated Toeplitz matrix `T_0^M(ν_R)` is positive semi-definite
for every window size `M` (`\eqref{EQ:QPL:WIN_OPT}`). -/
theorem truncToeplitz_smoothness_posSemidef (M : ℕ) :
    (truncToeplitz smoothnessKernel 0 M M).PosSemidef := by
  cases M with
  | zero =>
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i
      exact Fin.elim0 i
    · simp
  | succ M' =>
    rw [truncToeplitz_smoothness_eq M']
    have hsymm : (truncToeplitz accelKernel 0 (M' + 1) (M' + 1))ᵀ =
        truncToeplitz accelKernel 0 (M' + 1) (M' + 1) := by
      ext i j
      simp only [Matrix.transpose_apply, truncToeplitz_zero_M_apply]
      dsimp only [accelKernel]
      split_ifs <;> first | rfl | omega
    have hsq : ((truncToeplitz accelKernel 0 (M' + 1) (M' + 1)) ^ 2).PosSemidef := by
      rw [sq]
      nth_rw 1 [← hsymm]
      simpa using Matrix.posSemidef_conjTranspose_mul_self
        (truncToeplitz accelKernel 0 (M' + 1) (M' + 1))
    have he0 : (Matrix.vecMulVec (Pi.single (0 : Fin (M' + 1)) (1 : ℝ))
        (Pi.single (0 : Fin (M' + 1)) (1 : ℝ))).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (Pi.single (0 : Fin (M' + 1)) (1 : ℝ))
    have heM : (Matrix.vecMulVec (Pi.single (Fin.last M') (1 : ℝ))
        (Pi.single (Fin.last M') (1 : ℝ))).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (Pi.single (Fin.last M') (1 : ℝ))
    exact (hsq.add he0).add heM

/-- Attack-hold-release dynamics and COLA feasibility conditions on a discrete window
`ω : Fin M → ℝ` with zero Dirichlet boundary extensions (`\eqref{EQ:QPL:WIN_DYN}`–
`\eqref{EQ:QPL:WIN_OPT}`). -/
def IsFeasibleColaWindowVec (F M T_A T_R : ℕ) (ω : Fin M → ℝ) : Prop :=
  let W : ℤ → ℝ := fun s ↦ if h : 1 ≤ s ∧ s ≤ (M : ℤ) then ω ⟨(s - 1).toNat, by omega⟩ else 0
  (∀ i : Fin M, 0 ≤ ω i) ∧
  IsColaWindow F (M - F) W ∧
  (∀ s : ℤ, 1 ≤ s → s < (T_A : ℤ) → 0 ≤ W (s + 1) - W s) ∧
  (∀ s : ℤ, (T_A : ℤ) ≤ s → s < (T_R : ℤ) → W (s + 1) - W s = 0) ∧
  (∀ s : ℤ, (T_R : ℤ) ≤ s → s ≤ (M : ℤ) → W (s + 1) - W s ≤ 0)

private lemma card_filter_residue_block (F r a : ℕ) (hF : 0 < F) (t : ℤ) :
    by classical exact ((Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1)).filter
      (fun s : ℤ ↦ ∃ k : ℤ, s = t - k * (F : ℤ))).card = r := by
  classical
  induction r with
  | zero =>
    have hempty : Finset.Icc (a : ℤ) ((a + 0 * F : ℕ) - 1) = ∅ := by
      ext z
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]
    simp
  | succ r ih =>
    have hsplit :
        Finset.Icc (a : ℤ) ((a + (r + 1) * F : ℕ) - 1) =
          Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1) ∪
            Finset.Icc ((a + r * F : ℕ) : ℤ) ((a + (r + 1) * F : ℕ) - 1) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hmul : a + (r + 1) * F = a + r * F + F := by ring
      omega
    have hdisj : Disjoint
        (Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1))
        (Finset.Icc ((a + r * F : ℕ) : ℤ) ((a + (r + 1) * F : ℕ) - 1)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_Icc] at hz1 hz2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), ih]
    have hlast_one :
        ((Finset.Icc ((a + r * F : ℕ) : ℤ) ((a + (r + 1) * F : ℕ) - 1)).filter
          (fun s : ℤ ↦ ∃ k : ℤ, s = t - k * (F : ℤ))).card = 1 := by
      have hF_pos : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF
      let base : ℤ := (a + r * F : ℕ)
      let k0 : ℤ := (t - base) / (F : ℤ)
      let s0 : ℤ := t - k0 * (F : ℤ)
      have hmul : ((a + (r + 1) * F : ℕ) : ℤ) = base + (F : ℤ) := by
        dsimp only [base]
        push_cast
        ring
      have hs0_mem : s0 ∈ (Finset.Icc base ((a + (r + 1) * F : ℕ) - 1)).filter
          (fun s : ℤ ↦ ∃ k : ℤ, s = t - k * (F : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ⟨k0, rfl⟩⟩
        · have h1 : k0 * (F : ℤ) ≤ t - base := Int.ediv_mul_le _ (ne_of_gt hF_pos)
          dsimp only [s0]
          linarith
        · have h2 : t - base < (k0 + 1) * (F : ℤ) := by
            have := Int.lt_ediv_add_one_mul_self (t - base) hF_pos
            dsimp only [k0]
            linarith
          dsimp only [s0]
          linarith
      rw [Finset.card_eq_one]
      refine ⟨s0, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, ⟨k, rfl⟩⟩
        have hk_eq : k = k0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hk1 : k ≤ k0 - 1 := by omega
            have hm : k * (F : ℤ) ≤ (k0 - 1) * (F : ℤ) :=
              mul_le_mul_of_nonneg_right hk1 (le_of_lt hF_pos)
            have h1 : k0 * (F : ℤ) ≤ t - base := Int.ediv_mul_le _ (ne_of_gt hF_pos)
            have hsub_mul : (k0 - 1) * (F : ℤ) = k0 * (F : ℤ) - (F : ℤ) := by ring
            linarith
          · have hk1 : k0 + 1 ≤ k := by omega
            have hm : (k0 + 1) * (F : ℤ) ≤ k * (F : ℤ) :=
              mul_le_mul_of_nonneg_right hk1 (le_of_lt hF_pos)
            have h2 : t - base < (k0 + 1) * (F : ℤ) := by
              have := Int.lt_ediv_add_one_mul_self (t - base) hF_pos
              dsimp only [k0]
              linarith
            linarith
        rw [hk_eq]
      · rintro rfl
        simpa only [Finset.mem_filter, Finset.mem_Icc] using hs0_mem
    rw [hlast_one]

/-- Feasibility of the dynamics-constrained COLA window problem (`\eqref{EQ:QPL:WIN_DYN}`–
`\eqref{EQ:QPL:WIN_OPT}`): when `M = K * F` (`F, K ≥ 1`) and `1 ≤ T_A ≤ T_R ≤ M` with
`T_R - T_A < M`, a shifted rectangular COLA window provides a feasible solution. -/
theorem exists_feasible_cola_window {F K T_A T_R : ℕ} (hF : 0 < F) (hK : 1 ≤ K)
    (hTA : 1 ≤ T_A) (hTAR : T_A ≤ T_R) (hTR : T_R ≤ K * F) (hhold : T_R - T_A < K * F) :
    ∃ ω : Fin (K * F) → ℝ, IsFeasibleColaWindowVec F (K * F) T_A T_R ω := by
  classical
  let M : ℕ := K * F
  let r : ℕ := (T_R - T_A) / F + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_cast_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hr_le_K : r ≤ K := by
    have hdiv : (T_R - T_A) / F < K := (Nat.div_lt_iff_lt_mul hF).mpr hhold
    omega
  have hrF_le_M : r * F ≤ M := Nat.mul_le_mul_right F hr_le_K
  have hspan : T_R - T_A + 1 ≤ r * F := by
    have hmod := Nat.div_add_mod (T_R - T_A) F
    have hrem : (T_R - T_A) % F < F := Nat.mod_lt _ hF
    have hmul : r * F = F * ((T_R - T_A) / F) + F := by
      dsimp only [r]
      ring
    omega
  let a : ℕ := min (max 1 (T_R + 1 - r * F)) (M + 1 - r * F)
  have ha_ge_one : 1 ≤ a := by
    dsimp only [a]
    omega
  have ha_end_le_M : a + r * F - 1 ≤ M := by
    dsimp only [a]
    omega
  have ha_le_TA : a ≤ T_A := by
    dsimp only [a]
    omega
  have hTR_le_end : T_R ≤ a + r * F - 1 := by
    dsimp only [a]
    omega
  let ω : Fin M → ℝ := fun i ↦
    if a ≤ i.val + 1 ∧ i.val + 1 ≤ a + r * F - 1 then (1 : ℝ) / (r : ℝ) else 0
  let W_rect : ℤ → ℝ := fun s ↦
    if (a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ) then (1 : ℝ) / (r : ℝ) else 0
  have ha_le_TA_z : (a : ℤ) ≤ (T_A : ℤ) := Int.ofNat_le.mpr ha_le_TA
  have hTR_le_end_z : (T_R : ℤ) ≤ ((a + r * F - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hTR_le_end
  have hTAR_z : (T_A : ℤ) ≤ (T_R : ℤ) := Int.ofNat_le.mpr hTAR
  have hW_eq : ∀ s : ℤ,
      (if h : 1 ≤ s ∧ s ≤ (M : ℤ) then ω ⟨(s - 1).toNat, by omega⟩ else 0) = W_rect s := by
    intro s
    by_cases hM : 1 ≤ s ∧ s ≤ (M : ℤ)
    · simp only [hM, and_self, ↓reduceDIte]
      dsimp only [ω, W_rect]
      by_cases hR : (a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ)
      · have hR1 : a ≤ (s - 1).toNat + 1 ∧ (s - 1).toNat + 1 ≤ a + r * F - 1 := by omega
        simp only [hR, hR1, and_self, ↓reduceIte]
      · have hR1 : ¬ (a ≤ (s - 1).toNat + 1 ∧ (s - 1).toNat + 1 ≤ a + r * F - 1) := by omega
        simp only [hR, hR1, ↓reduceIte]
    · simp only [hM, ↓reduceDIte]
      dsimp only [W_rect]
      have hR : ¬ ((a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ)) := by omega
      simp only [hR, ↓reduceIte]
  refine ⟨ω, fun i ↦ ?_, ?_, fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_⟩
  · dsimp only [ω]
    split_ifs
    · positivity
    · exact le_refl 0
  · refine ⟨fun s hs1 hs2 ↦ ?_, fun s hor ↦ ?_, fun t ↦ ?_⟩
    · dsimp only
      rw [hW_eq s]
      dsimp only [W_rect]
      split_ifs
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hr_cast_pos]
        exact Nat.one_le_cast.mpr hr_pos
      · exact ⟨le_refl 0, zero_le_one⟩
    · dsimp only
      rw [hW_eq s]
      dsimp only [W_rect]
      have hFM : F + (K * F - F) = M := Nat.add_sub_of_le (Nat.le_mul_of_pos_left F hK)
      have hnotR : ¬ ((a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ)) := by omega
      simp only [hnotR, ↓reduceIte]
    · dsimp only
      have hFM : F + (K * F - F) = M := Nat.add_sub_of_le (Nat.le_mul_of_pos_left F hK)
      have hF_pos : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF
      let kLo : ℤ := (t - ((F : ℤ) + ((K * F - F : ℕ) : ℤ))) / (F : ℤ)
      let kHi : ℤ := (t - 1) / (F : ℤ)
      refine (Finset.sum_congr rfl fun k _ ↦ hW_eq (t - k * (F : ℤ))).trans ?_
      let f_shift : ℤ → ℤ := fun k ↦ t - k * (F : ℤ)
      have hf_inj : Set.InjOn f_shift (Set.univ : Set ℤ) := by
        intro k1 _ k2 _ h_eq
        dsimp only [f_shift] at h_eq
        have : (k1 - k2) * (F : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp this with hsub | hFz
        · linarith
        · omega
      have h_img_eq :
          (Finset.Icc kLo kHi).filter
              (fun k ↦ (a : ℤ) ≤ t - k * (F : ℤ) ∧ t - k * (F : ℤ) ≤ ((a + r * F - 1 : ℕ) : ℤ)) =
            ((Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1)).filter
              (fun s : ℤ ↦ ∃ k : ℤ, s = t - k * (F : ℤ))).preimage f_shift
              (hf_inj.mono (Set.subset_univ _)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_preimage, f_shift]
        constructor
        · rintro ⟨_, hlo, hhi⟩
          refine ⟨⟨hlo, by omega⟩, ⟨k, rfl⟩⟩
        · rintro ⟨⟨hlo, hhi⟩, _⟩
          refine ⟨⟨?_, ?_⟩, hlo, by omega⟩
          · have h1 :
                (t - ((F : ℤ) + ((K * F - F : ℕ) : ℤ))) / (F : ℤ) ≤ (k * (F : ℤ)) / (F : ℤ) :=
              Int.ediv_le_ediv hF_pos (by omega)
            rwa [Int.mul_ediv_cancel _ (ne_of_gt hF_pos)] at h1
          · exact (Int.le_ediv_iff_mul_le hF_pos).mpr (by omega)
      dsimp only [W_rect]
      dsimp only [kLo, kHi] at h_img_eq
      have h_filter_range :
          ({s ∈ Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1) |
              ∃ k : ℤ, s = t - k * (F : ℤ)}.filter (fun x ↦ x ∈ Set.range f_shift)) =
            {s ∈ Finset.Icc (a : ℤ) ((a + r * F : ℕ) - 1) |
              ∃ k : ℤ, s = t - k * (F : ℤ)} := by
        apply Finset.filter_true_of_mem
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_img_eq, Finset.card_preimage,
        h_filter_range, card_filter_residue_block F r a hF t]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos)]
  · change 0 ≤ (if h : 1 ≤ s + 1 ∧ s + 1 ≤ (M : ℤ) then ω ⟨(s + 1 - 1).toNat, by omega⟩ else 0) -
      (if h : 1 ≤ s ∧ s ≤ (M : ℤ) then ω ⟨(s - 1).toNat, by omega⟩ else 0)
    rw [hW_eq (s + 1), hW_eq s]
    dsimp only [W_rect]
    by_cases hR0 : (a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ)
    · have hR1 : (a : ℤ) ≤ s + 1 ∧ s + 1 ≤ ((a + r * F - 1 : ℕ) : ℤ) := by omega
      simp only [hR1, hR0, and_self, ↓reduceIte, sub_self, le_refl]
    · simp only [hR0, ↓reduceIte, sub_zero]
      split_ifs
      · positivity
      · exact le_refl 0
  · change (if h : 1 ≤ s + 1 ∧ s + 1 ≤ (M : ℤ) then ω ⟨(s + 1 - 1).toNat, by omega⟩ else 0) -
      (if h : 1 ≤ s ∧ s ≤ (M : ℤ) then ω ⟨(s - 1).toNat, by omega⟩ else 0) = 0
    rw [hW_eq (s + 1), hW_eq s]
    dsimp only [W_rect]
    have hR1 : (a : ℤ) ≤ s + 1 ∧ s + 1 ≤ ((a + r * F - 1 : ℕ) : ℤ) := by omega
    have hR0 : (a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ) := by omega
    simp only [hR1, hR0, and_self, ↓reduceIte, sub_self]
  · change (if h : 1 ≤ s + 1 ∧ s + 1 ≤ (M : ℤ) then ω ⟨(s + 1 - 1).toNat, by omega⟩ else 0) -
      (if h : 1 ≤ s ∧ s ≤ (M : ℤ) then ω ⟨(s - 1).toNat, by omega⟩ else 0) ≤ 0
    rw [hW_eq (s + 1), hW_eq s]
    dsimp only [W_rect]
    by_cases hR1 : (a : ℤ) ≤ s + 1 ∧ s + 1 ≤ ((a + r * F - 1 : ℕ) : ℤ)
    · have hR0 : (a : ℤ) ≤ s ∧ s ≤ ((a + r * F - 1 : ℕ) : ℤ) := by omega
      simp only [hR1, hR0, and_self, ↓reduceIte, sub_self, le_refl]
    · simp only [hR1, ↓reduceIte, zero_sub, neg_nonpos]
      split_ifs
      · positivity
      · exact le_refl 0

end ToeplitzKernels

end Papers.arxiv_2507_06769

end
