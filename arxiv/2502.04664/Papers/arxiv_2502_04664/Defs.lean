module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixLPDuality
public import PaperLib.Analysis.SpecialFunctions.Softmax
public import PaperLib.Optimization.FirstOrder.NormedLMO

import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for `arXiv:2502.04664v1`

Multiclass linear classification setup, entrywise and Schatten `p`-norms (`1 ≤ p ≤ ∞`), maximum
margin `γ`, cross-entropy / exponential / PairLogLoss objectives and proxy functions, NSD / NMD /
Adam update relations, canonical algorithm realizations (`SignGD`, `NGD`, `SpectralGD`, `Signum`,
`NMDGD`, `Muon`), and standing assumptions (including both verbatim and repaired `AssLR2`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_04664

/-! ### 1. Multiclass Dataset, Logits, and Margins -/

/-- A multiclass classification dataset with `n` sample feature vectors in `ℝ^d` and class labels
in `Fin k`. -/
@[ext]
structure Dataset (n k d : ℕ) where
  /-- Feature vector `h_i ∈ ℝ^d` for sample `i : Fin n`. -/
  h : Fin n → Fin d → ℝ
  /-- Ground-truth class label `y_i ∈ Fin k` for sample `i : Fin n`. -/
  y : Fin n → Fin k

section DatasetMargins

variable {n k d : ℕ}

/-- Logit vector `W h_i ∈ ℝ^k` of sample `i` under weight matrix `W`. -/
def logit (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) : Fin k → ℝ :=
  W *ᵥ data.h i

/-- Definitional expansion of `logit`. -/
theorem logit_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) :
    logit data W i = W *ᵥ data.h i := (rfl)

/-- Coordinate evaluation of `logit`. -/
@[simp]
theorem logit_apply (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    logit data W i c = (W *ᵥ data.h i) c := (rfl)

/-- Margin difference `(e_{y_i} - e_c)^T W h_i` for sample `i` and class `c`. -/
def logitDiff (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) : ℝ :=
  (W *ᵥ data.h i) (data.y i) - (W *ᵥ data.h i) c

/-- Definitional expansion of `logitDiff`. -/
theorem logitDiff_def (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    logitDiff data W i c = (W *ᵥ data.h i) (data.y i) - (W *ᵥ data.h i) c := (rfl)

/-- Basis-vector inner-product identity `(e_{y_i} - e_c) ⬝ᵥ (W *ᵥ h_i) = logitDiff data W i c`. -/
theorem logitDiff_eq_dotProduct (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) ⬝ᵥ (W *ᵥ data.h i) =
      logitDiff data W i c := by
  classical
  simp [logitDiff_def, dotProduct, Pi.sub_apply, Pi.single_apply, sub_mul]

/-- Frobenius inner-product identity `⟪(e_{y_i} - e_c) h_i^T, W⟫ = logitDiff data W i c`. -/
theorem logitDiff_eq_frobeniusInner (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin n) (c : Fin k) :
    logitDiff data W i c =
      ((Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ))
        (data.h i))ᵀ * W).trace := by
  open scoped Matrix.Norms.Frobenius in
  classical
  have htr := Matrix.frobeniusBilin_eq_trace_transpose_mul
    (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)) W
  have hbil : Matrix.frobeniusBilin (Fin k) (Fin d)
      (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - Pi.single c (1 : ℝ)) (data.h i)) W =
      logitDiff data W i c := by
    rw [Matrix.frobeniusBilin_apply, ← logitDiff_eq_dotProduct data W i c, dotProduct]
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Pi.sub_apply]; ring
  rw [← hbil, htr]

/-- Nonemptiness of off-diagonal `(i, c)` pairs with `c ≠ y_i` whenever `0 < n` and `2 ≤ k`. -/
theorem offDiagPairs_nonempty {n k d : ℕ} (data : Dataset n k d) (hn : 0 < n) (hk : 2 ≤ k) :
    (Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  let c₀ : Fin k := ⟨0, by omega⟩
  let c₁ : Fin k := ⟨1, by omega⟩
  by_cases h0 : c₀ = data.y i₀
  · refine ⟨(i₀, c₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h1
    have h01 : c₀ = c₁ := h0.trans h1.symm
    have hv : c₀.val = c₁.val := congrArg Fin.val h01
    simp [c₀, c₁] at hv
  · exact ⟨(i₀, c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩

/-- Unnormalized multiclass margin `min_{i ∈ [n], c ≠ y_i} (e_{y_i} - e_c)^T W h_i`, totalized
to `0` when the off-diagonal pair set is empty (`n = 0` or `k ≤ 1`). -/
def unnormMargin (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  if h : (Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).Nonempty then
    ((Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).image
      fun p ↦ logitDiff data W p.1 p.2).min' (h.image _)
  else 0

/-- Definitional formula for `unnormMargin` when `0 < n` and `2 ≤ k`. -/
theorem unnormMargin_eq_min' (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data W =
      ((Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).image
        fun p ↦ logitDiff data W p.1 p.2).min' ((offDiagPairs_nonempty data hn hk).image _) := by
  rw [unnormMargin]
  split_ifs with h
  · rfl
  · exact absurd (offDiagPairs_nonempty data hn hk) h

/-- Lower bound characterization of `unnormMargin` for `0 < n` and `2 ≤ k`. -/
theorem le_unnormMargin_iff (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) {r : ℝ} :
    r ≤ unnormMargin data W ↔
      ∀ i : Fin n, ∀ c : Fin k, c ≠ data.y i → r ≤ logitDiff data W i c := by
  rw [unnormMargin_eq_min' data W hn hk, Finset.le_min'_iff]
  constructor
  · intro h i c hc
    exact h _ (Finset.mem_image.mpr ⟨(i, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
  · rintro h _ hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, c⟩, hic, rfl⟩
    exact h i c (Finset.mem_filter.mp hic).2

/-- Pointwise margin upper bound: `unnormMargin data W ≤ logitDiff data W i c` for `c ≠ y_i`. -/
theorem unnormMargin_le (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) {i : Fin n} {c : Fin k} (hc : c ≠ data.y i) :
    unnormMargin data W ≤ logitDiff data W i c :=
  (le_unnormMargin_iff data W hn hk).mp le_rfl i c hc

/-- Attainment of `unnormMargin` at some `(i, c)` with `c ≠ y_i`. -/
theorem exists_eq_unnormMargin (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ (i : Fin n) (c : Fin k), c ≠ data.y i ∧ unnormMargin data W = logitDiff data W i c := by
  rw [unnormMargin_eq_min' data W hn hk]
  have hmem := Finset.min'_mem _ ((offDiagPairs_nonempty data hn hk).image
    fun p ↦ logitDiff data W p.1 p.2)
  rcases Finset.mem_image.mp hmem with ⟨⟨i, c⟩, hic, heq⟩
  exact ⟨i, c, (Finset.mem_filter.mp hic).2, heq.symm⟩

/-- Nonnegative scaling of `unnormMargin`: `unnormMargin data (a • W) = a * unnormMargin data W`. -/
theorem unnormMargin_smul_of_nonneg (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data (a • W) = a * unnormMargin data W := by
  have hld (i : Fin n) (c : Fin k) : logitDiff data (a • W) i c = a * logitDiff data W i c := by
    simp [logitDiff_def, Matrix.smul_mulVec, smul_eq_mul]; ring
  refine le_antisymm ?_ ?_
  · obtain ⟨i, c, hc, heq⟩ := exists_eq_unnormMargin data W hn hk
    calc unnormMargin data (a • W)
        ≤ logitDiff data (a • W) i c := unnormMargin_le data (a • W) hn hk hc
      _ = a * logitDiff data W i c := hld i c
      _ = a * unnormMargin data W := by rw [← heq]
  · rw [le_unnormMargin_iff data (a • W) hn hk]
    intro i c hc
    rw [hld i c]
    exact mul_le_mul_of_nonneg_left (unnormMargin_le data W hn hk hc) ha

/-- Continuity of `W ↦ unnormMargin data W`. -/
theorem continuous_unnormMargin (data : Dataset n k d) :
    Continuous (unnormMargin data : Matrix (Fin k) (Fin d) ℝ → ℝ) := by
  have hcont_elem (p : Fin n × Fin k) :
      Continuous fun W : Matrix (Fin k) (Fin d) ℝ ↦ logitDiff data W p.1 p.2 := by
    have hmulVec (c : Fin k) :
        Continuous fun W : Matrix (Fin k) (Fin d) ℝ ↦ (W *ᵥ data.h p.1) c := by
      have hof : Continuous (fun W : Matrix (Fin k) (Fin d) ℝ ↦ (W : Fin k → Fin d → ℝ)) :=
        continuous_matrixOf.mp continuous_id
      have hsum (s : Finset (Fin d)) :
          Continuous fun W : Matrix (Fin k) (Fin d) ℝ ↦ ∑ j ∈ s, W c j * data.h p.1 j := by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have hjc : Continuous fun W : Matrix (Fin k) (Fin d) ℝ ↦ W c j * data.h p.1 j :=
            ((continuous_apply j).comp ((continuous_apply c).comp hof)).mul continuous_const
          exact hjc.add ih
      simpa only [Matrix.mulVec, dotProduct] using hsum Finset.univ
    simp_rw [logitDiff_def]
    exact (hmulVec (data.y p.1)).sub (hmulVec p.2)
  have hcont_min (T : Finset (Fin n × Fin k)) (hT : T.Nonempty) :
      Continuous fun W : Matrix (Fin k) (Fin d) ℝ ↦
        (T.image fun p ↦ logitDiff data W p.1 p.2).min' (hT.image _) := by
    induction T using Finset.induction_on with
    | empty => exact absurd hT Finset.not_nonempty_empty
    | @insert a s has ih =>
      by_cases hs : s.Nonempty
      · have hstep : (fun W : Matrix (Fin k) (Fin d) ℝ ↦
            ((insert a s).image fun p ↦ logitDiff data W p.1 p.2).min' (hT.image _)) =
            fun W ↦ min (logitDiff data W a.1 a.2)
              ((s.image fun p ↦ logitDiff data W p.1 p.2).min' (hs.image _)) := by
          ext W
          simp only [Finset.image_insert]
          exact Finset.min'_insert _ _ (hs.image _)
        rw [hstep]
        exact (hcont_elem a).min (ih hs)
      · have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have hstep : (fun W : Matrix (Fin k) (Fin d) ℝ ↦
            ((insert a s).image fun p ↦ logitDiff data W p.1 p.2).min' (hT.image _)) =
            fun W ↦ logitDiff data W a.1 a.2 := by
          ext W; simp [hs_emp]
        rw [hstep]
        exact hcont_elem a
  by_cases hne : (Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).Nonempty
  · have hfn : (unnormMargin data : Matrix (Fin k) (Fin d) ℝ → ℝ) =
        fun W ↦ ((Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).image
          fun p ↦ logitDiff data W p.1 p.2).min' (hne.image _) := by
      ext W; rw [unnormMargin]; split_ifs; rfl
    rw [hfn]
    exact hcont_min _ hne
  · have hfn : (unnormMargin data : Matrix (Fin k) (Fin d) ℝ → ℝ) = fun _ ↦ 0 := by
      ext W; rw [unnormMargin]; split_ifs; rfl
    rw [hfn]; exact continuous_const

end DatasetMargins

/-! ### 2. Entrywise and Schatten Matrix Norms and Maximum Margin -/

/-- The family of matrix norms unified in `arXiv:2502.04664v1`: entrywise `L^p` norms and
Schatten `p`-norms with `1 ≤ p ≤ ∞`. -/
inductive MatrixNormKind where
  | entrywise (p : ℝ≥0∞) (hp : 1 ≤ p)
  | schatten (p : ℝ≥0∞) (hp : 1 ≤ p)

namespace MatrixNormKind

/-- Extended Hölder conjugate exponent `q ∈ [1, ∞]` satisfying `p⁻¹ + q⁻¹ = 1`. -/
def conjExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 1 then ⊤ else if p = ⊤ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))

/-- Definitional expansion of `conjExp`. -/
theorem conjExp_def (p : ℝ≥0∞) :
    conjExp p =
      if p = 1 then ⊤ else if p = ⊤ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1)) :=
  (rfl)

@[simp]
theorem conjExp_one : conjExp 1 = ⊤ := by simp [conjExp_def]

@[simp]
theorem conjExp_top : conjExp ⊤ = 1 := by simp [conjExp_def]

@[simp]
theorem conjExp_two : conjExp 2 = 2 := by
  have h21 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  simp [conjExp_def, h21, h2t]
  norm_num

/-- Proof that `conjExp p` is the Hölder conjugate of `p` whenever `1 ≤ p`. -/
theorem holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : p.HolderConjugate (conjExp p) := by
  refine ⟨?_⟩
  by_cases hp1 : p = 1
  · subst hp1; simp [conjExp]
  · by_cases hpt : p = ⊤
    · subst hpt; simp [conjExp]
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have hp_real_gt1 : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp_gt1
      have hconj : conjExp p = ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
        simp [conjExp, hp1, hpt]
      have hsub_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_real_gt1
      have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real_gt1
      have hq_pos : 0 < p.toReal / (p.toReal - 1) := div_pos hp_pos hsub_pos
      rw [hconj]
      conv_lhs =>
        arg 1
        rw [← ENNReal.ofReal_toReal hpt]
      rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le)]
      have hid : (p.toReal)⁻¹ + (p.toReal / (p.toReal - 1))⁻¹ = 1 := by
        field_simp [hp_pos.ne', hsub_pos.ne']
        ring
      rw [hid, ENNReal.ofReal_one, inv_one]

/-- Lower bound `1 ≤ conjExp p` whenever `1 ≤ p`. -/
theorem one_le_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ conjExp p :=
  let _ : p.HolderConjugate (conjExp p) := holderConjugate_conjExp hp
  ENNReal.HolderConjugate.one_le (conjExp p) p

/-- Evaluate a `MatrixNormKind` on `Matrix (Fin k) (Fin d) ℝ`. -/
def eval {k d : ℕ} : MatrixNormKind → Matrix (Fin k) (Fin d) ℝ → ℝ
  | .entrywise p _ => Matrix.entryLPNorm p
  | .schatten p _ => Matrix.schattenLPNorm p

/-- The dual `MatrixNormKind` under the Frobenius inner product. -/
def dual : MatrixNormKind → MatrixNormKind
  | .entrywise p hp => .entrywise (conjExp p) (one_le_conjExp hp)
  | .schatten p hp => .schatten (conjExp p) (one_le_conjExp hp)

/-- SignGD norm (`‖·‖_∞ = entryMaxNorm`). -/
def signGDNorm : MatrixNormKind := .entrywise ⊤ le_top
/-- Coordinate-descent norm (`‖·‖_1 = entryL1Norm`). -/
def coordDescentNorm : MatrixNormKind := .entrywise 1 le_rfl
/-- Normalized GD norm (`‖·‖_2 = ‖·‖_F`). -/
def ngdNorm : MatrixNormKind := .entrywise 2 (by norm_num)
/-- Spectral-GD / Muon norm (`‖·‖_{S_∞} = spectralNorm`). -/
def spectralGDNorm : MatrixNormKind := .schatten ⊤ le_top
/-- Nuclear-GD norm (`‖·‖_{S_1} = nuclearNorm`). -/
def nuclearGDNorm : MatrixNormKind := .schatten 1 le_rfl

section EvalProps

variable {k d : ℕ}

/-- Nonnegativity of `nk.eval A`. -/
theorem eval_nonneg (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) : 0 ≤ nk.eval A := by
  cases nk with
  | entrywise p _ => exact Matrix.entryLPNorm_nonneg p A
  | schatten p _ => exact Matrix.schattenLPNorm_nonneg p A

/-- Evaluation on zero matrix. -/
@[simp]
theorem eval_zero (nk : MatrixNormKind) : nk.eval (0 : Matrix (Fin k) (Fin d) ℝ) = 0 := by
  cases nk with
  | entrywise p _ => exact Matrix.entryLPNorm_zero p
  | schatten p _ => exact Matrix.schattenLPNorm_zero p

/-- Definiteness `nk.eval A = 0 ↔ A = 0`. -/
@[simp]
theorem eval_eq_zero_iff (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    nk.eval A = 0 ↔ A = 0 := by
  cases nk with
  | entrywise p hp => exact Matrix.entryLPNorm_eq_zero_iff hp
  | schatten p hp => exact Matrix.schattenLPNorm_eq_zero_iff hp

/-- Sign symmetry `nk.eval (-A) = nk.eval A`. -/
@[simp]
theorem eval_neg (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    nk.eval (-A) = nk.eval A := by
  cases nk with
  | entrywise p _ => exact Matrix.entryLPNorm_neg p A
  | schatten p _ => exact Matrix.schattenLPNorm_neg p A

/-- Absolute homogeneity `nk.eval (c • A) = |c| * nk.eval A`. -/
@[simp]
theorem eval_smul (nk : MatrixNormKind) (c : ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    nk.eval (c • A) = |c| * nk.eval A := by
  cases nk with
  | entrywise p hp => exact Matrix.entryLPNorm_smul hp c A
  | schatten p hp => exact Matrix.schattenLPNorm_smul hp c A

/-- Triangle inequality for `nk.eval`. -/
theorem eval_add_le (nk : MatrixNormKind) (A B : Matrix (Fin k) (Fin d) ℝ) :
    nk.eval (A + B) ≤ nk.eval A + nk.eval B := by
  cases nk with
  | entrywise p hp => exact Matrix.entryLPNorm_add_le hp A B
  | schatten p hp => exact Matrix.schattenLPNorm_add_le hp A B

/-- Reverse triangle inequality for `nk.eval`. -/
theorem abs_eval_sub_le (nk : MatrixNormKind) (A B : Matrix (Fin k) (Fin d) ℝ) :
    |nk.eval A - nk.eval B| ≤ nk.eval (A - B) := by
  cases nk with
  | entrywise p hp => exact Matrix.abs_entryLPNorm_sub_entryLPNorm_le hp A B
  | schatten p hp => exact Matrix.abs_schattenLPNorm_sub_schattenLPNorm_le hp A B

/-- Continuity of `nk.eval`. -/
theorem continuous_eval (nk : MatrixNormKind) :
    Continuous (nk.eval (k := k) (d := d)) := by
  cases nk with
  | entrywise p hp => exact Matrix.continuous_entryLPNorm hp
  | schatten p hp => exact Matrix.continuous_schattenLPNorm hp

section DualPair

open scoped Matrix.Norms.Frobenius

/-- Frobenius duality `(nk.eval, nk.dual.eval)` for every `MatrixNormKind`. -/
theorem isDualNormPair (nk : MatrixNormKind) :
    TauCeti.IsDualNormPair (nk.eval (k := k) (d := d)) (nk.dual.eval (k := k) (d := d)) := by
  cases nk with
  | entrywise p hp => exact Matrix.isDualNormPair_entryLPNorm (holderConjugate_conjExp hp)
  | schatten p hp => exact Matrix.isDualNormPair_schattenLPNorm (holderConjugate_conjExp hp)

end DualPair

/-- Lower bound of Eq. (5) (`lem:snorm dominate`): `entryMaxNorm A ≤ nk.eval A`. -/
theorem entryMaxNorm_le_eval (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.entryMaxNorm A ≤ nk.eval A := by
  cases nk with
  | entrywise p hp => exact Matrix.entryMaxNorm_le_entryLPNorm hp A
  | schatten p hp => exact Matrix.entryMaxNorm_le_schattenLPNorm hp A

/-- Upper bound of Eq. (5) (`lem:snorm dominate`): `nk.eval A ≤ entryL1Norm A`. -/
theorem eval_le_entryL1Norm (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    nk.eval A ≤ Matrix.entryL1Norm A := by
  cases nk with
  | entrywise p hp => exact Matrix.entryLPNorm_le_entryL1Norm hp A
  | schatten p hp => exact Matrix.schattenLPNorm_le_entryL1Norm hp A

/-- Dual norm lower bound: `entryMaxNorm A ≤ nk.dual.eval A`. -/
theorem dual_entryMaxNorm_le_eval (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.entryMaxNorm A ≤ nk.dual.eval A :=
  nk.dual.entryMaxNorm_le_eval A

/-- Dual norm upper bound: `nk.dual.eval A ≤ entryL1Norm A`. -/
theorem dual_eval_le_entryL1Norm (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    nk.dual.eval A ≤ Matrix.entryL1Norm A :=
  nk.dual.eval_le_entryL1Norm A

/-- Specialized evaluation `signGDNorm.eval A = entryMaxNorm A`. -/
@[simp]
theorem signGDNorm_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    signGDNorm.eval A = Matrix.entryMaxNorm A :=
  Matrix.entryLPNorm_top_eq_entryMaxNorm A

/-- Specialized evaluation `coordDescentNorm.eval A = entryL1Norm A`. -/
@[simp]
theorem coordDescentNorm_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    coordDescentNorm.eval A = Matrix.entryL1Norm A :=
  Matrix.entryLPNorm_one_eq_entryL1Norm A

section NGDNormEval

open scoped Matrix.Norms.Frobenius

/-- Specialized evaluation `ngdNorm.eval A = ‖A‖_F`. -/
theorem ngdNorm_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    ngdNorm.eval A = ‖A‖ :=
  Matrix.entryLPNorm_two_eq_frobenius_norm A

/-- Dual norm evaluation at `ngdNorm` is `‖·‖_F`. -/
theorem ngdNorm_dual_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    ngdNorm.dual.eval A = ‖A‖ := by
  change Matrix.entryLPNorm (conjExp 2) A = _
  rw [conjExp_two, Matrix.entryLPNorm_two_eq_frobenius_norm]

end NGDNormEval

/-- Specialized evaluation `spectralGDNorm.eval A = spectralNorm A`. -/
@[simp]
theorem spectralGDNorm_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    spectralGDNorm.eval A = Matrix.spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
  change Matrix.schattenLPNorm ⊤ A = Matrix.spectralNorm A
  rw [Matrix.schattenLPNorm_top_eq_l2_opNorm, Matrix.spectralNorm_eq_l2OpNorm]

/-- Specialized evaluation `nuclearGDNorm.eval A = nuclearNorm A`. -/
@[simp]
theorem nuclearGDNorm_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    nuclearGDNorm.eval A = Matrix.nuclearNorm A :=
  Matrix.schattenLPNorm_one_eq_nuclearNorm A

/-- Dual norm evaluation at `signGDNorm` is `entryL1Norm`. -/
@[simp]
theorem signGDNorm_dual_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    signGDNorm.dual.eval A = Matrix.entryL1Norm A := by
  change Matrix.entryLPNorm (conjExp ⊤) A = _
  rw [conjExp_top, Matrix.entryLPNorm_one_eq_entryL1Norm]

/-- Dual norm evaluation at `spectralGDNorm` is `nuclearNorm`. -/
@[simp]
theorem spectralGDNorm_dual_eval (A : Matrix (Fin k) (Fin d) ℝ) :
    spectralGDNorm.dual.eval A = Matrix.nuclearNorm A := by
  change Matrix.schattenLPNorm (conjExp ⊤) A = _
  rw [conjExp_top, Matrix.schattenLPNorm_one_eq_nuclearNorm]

/-- Rank-one outer-product bound used in `lem: hessian_bound_ready`:
`nk.eval (vecMulVec (Δ *ᵥ h) (Δ *ᵥ h)) ≤ (nk.eval Δ) ^ 2 * ‖WithLp.toLp 1 h‖ ^ 2`. -/
theorem rankOne_mulVec_sq_le (nk : MatrixNormKind)
    (Δ : Matrix (Fin k) (Fin d) ℝ) (h : Fin d → ℝ) :
    nk.eval (Matrix.vecMulVec (Δ *ᵥ h) (Δ *ᵥ h)) ≤
      (nk.eval Δ) ^ 2 * ‖WithLp.toLp 1 h‖ ^ 2 := by
  cases nk with
  | entrywise p hp =>
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    let q := conjExp p
    have hpq : p.HolderConjugate q := holderConjugate_conjExp hp
    have hq1 : 1 ≤ q := one_le_conjExp hp
    rw [eval, Matrix.entryLPNorm_vecMulVec hp, ← sq]
    have hvec : ‖WithLp.toLp p (Δ *ᵥ h)‖ ≤ Matrix.entryLPNorm p Δ * ‖WithLp.toLp 1 h‖ :=
      (Matrix.norm_toLp_mulVec_le_entryLPNorm_mul hpq Δ h).trans
        (mul_le_mul_of_nonneg_left (Matrix.piLp_norm_anti_left le_rfl hq1 h)
          (Matrix.entryLPNorm_nonneg p Δ))
    have hsq := pow_le_pow_left₀ (norm_nonneg (WithLp.toLp p (Δ *ᵥ h))) hvec 2
    rwa [mul_pow] at hsq
  | schatten p hp =>
    rw [eval, Matrix.schattenLPNorm_vecMulVec hp, ← sq]
    have hvec : ‖WithLp.toLp 2 (Δ *ᵥ h)‖ ≤ Matrix.schattenLPNorm p Δ * ‖WithLp.toLp 1 h‖ :=
      (Matrix.norm_toLp_two_mulVec_le_schattenLPNorm_mul hp Δ h).trans
        (mul_le_mul_of_nonneg_left (Matrix.l2_le_l1 h) (Matrix.schattenLPNorm_nonneg p Δ))
    have hsq := pow_le_pow_left₀ (norm_nonneg (WithLp.toLp 2 (Δ *ᵥ h))) hvec 2
    rwa [mul_pow] at hsq

end EvalProps

end MatrixNormKind

section MaxMargin

variable {n k d : ℕ}

/-- Maximum multiclass margin `γ := max_{‖W‖ ≤ 1} min_{i ∈ [n], c ≠ y_i} (e_{y_i} - e_c)^T W h_i`
with respect to `nk : MatrixNormKind`. -/
def maxMargin (data : Dataset n k d) (nk : MatrixNormKind) : ℝ :=
  sSup {m : ℝ | ∃ W : Matrix (Fin k) (Fin d) ℝ, nk.eval W ≤ 1 ∧ m = unnormMargin data W}

/-- Definitional expansion of `maxMargin`. -/
theorem maxMargin_def (data : Dataset n k d) (nk : MatrixNormKind) :
    maxMargin data nk =
      sSup {m : ℝ | ∃ W : Matrix (Fin k) (Fin d) ℝ, nk.eval W ≤ 1 ∧ m = unnormMargin data W} :=
  (rfl)

private theorem isCompact_unitBall (nk : MatrixNormKind) (k d : ℕ) :
    IsCompact {W : Matrix (Fin k) (Fin d) ℝ | nk.eval W ≤ 1} := by
  have hclosed : IsClosed {W : Matrix (Fin k) (Fin d) ℝ | nk.eval W ≤ 1} :=
    isClosed_le nk.continuous_eval continuous_const
  have hbox : IsCompact (Set.univ.pi fun _ : Fin k ↦ Set.univ.pi fun _ : Fin d ↦
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {W : Matrix (Fin k) (Fin d) ℝ | nk.eval W ≤ 1} ⊆
      Set.univ.pi fun _ : Fin k ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 := by
    intro W hW i _ j _
    exact abs_le.mp ((Matrix.abs_entry_le_entryMaxNorm W i j).trans
      ((nk.entryMaxNorm_le_eval W).trans hW))
  exact hbox.of_isClosed_subset hclosed hsub

/-- Attainment of `maxMargin` on the closed unit norm ball `{W | nk.eval W ≤ 1}`. -/
theorem exists_isMax_maxMargin (data : Dataset n k d) (nk : MatrixNormKind) :
    ∃ W : Matrix (Fin k) (Fin d) ℝ, nk.eval W ≤ 1 ∧ unnormMargin data W = maxMargin data nk := by
  let B : Set (Matrix (Fin k) (Fin d) ℝ) := {W | nk.eval W ≤ 1}
  have hne : B.Nonempty := ⟨0, by simp [B]⟩
  obtain ⟨W, hW_mem, hW_max⟩ := (isCompact_unitBall nk k d).exists_isMaxOn hne
    (continuous_unnormMargin data).continuousOn
  refine ⟨W, hW_mem, le_antisymm (le_csSup ?_ ⟨W, hW_mem, rfl⟩) (csSup_le ?_ ?_)⟩
  · refine ⟨unnormMargin data W, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact hW_max hU
  · exact ⟨unnormMargin data W, W, hW_mem, rfl⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact hW_max hU

/-- Nonnegativity of `maxMargin`. -/
theorem maxMargin_nonneg (data : Dataset n k d) (nk : MatrixNormKind) :
    0 ≤ maxMargin data nk := by
  obtain ⟨W, _, hmax⟩ := exists_isMax_maxMargin data nk
  rw [← hmax]
  by_cases hne : (Finset.univ.filter fun p : Fin n × Fin k ↦ p.2 ≠ data.y p.1).Nonempty
  · have h0 : unnormMargin data (0 : Matrix (Fin k) (Fin d) ℝ) = 0 := by
      have hld : ∀ p : Fin n × Fin k, logitDiff data (0 : Matrix (Fin k) (Fin d) ℝ) p.1 p.2 = 0 :=
        fun p ↦ by simp [logitDiff_def]
      rw [unnormMargin]
      split_ifs
      rw [Finset.min'_eq_iff]
      exact ⟨Finset.mem_image.mpr ⟨hne.choose, hne.choose_spec, hld _⟩,
        fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩; simp [hld]⟩
    have hcomp : IsCompact (unnormMargin data '' {U : Matrix (Fin k) (Fin d) ℝ | nk.eval U ≤ 1}) :=
      (isCompact_unitBall nk k d).image (continuous_unnormMargin data)
    have hset :
        {m : ℝ | ∃ U : Matrix (Fin k) (Fin d) ℝ, nk.eval U ≤ 1 ∧ m = unnormMargin data U} =
          unnormMargin data '' {U : Matrix (Fin k) (Fin d) ℝ | nk.eval U ≤ 1} := by
      ext m; simp [eq_comm]
    have h0mem : (0 : ℝ) ∈ unnormMargin data '' {U : Matrix (Fin k) (Fin d) ℝ | nk.eval U ≤ 1} :=
      ⟨0, by simp, h0⟩
    have hle : (0 : ℝ) ≤ maxMargin data nk := by
      rw [maxMargin_def, hset]
      exact le_csSup hcomp.bddAbove h0mem
    exact hmax ▸ hle
  · have hW0 : unnormMargin data W = 0 := by
      rw [unnormMargin]; split_ifs; rfl
    rw [hW0]

/-- Unnormalized margin upper bound: `unnormMargin data W ≤ maxMargin data nk * nk.eval W`. -/
theorem unnormMargin_le_maxMargin_mul (data : Dataset n k d) (nk : MatrixNormKind)
    (W : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data W ≤ maxMargin data nk * nk.eval W := by
  rcases (nk.eval_nonneg W).eq_or_lt with h0 | hpos
  · have hW0 : W = 0 := (nk.eval_eq_zero_iff W).mp h0.symm
    subst hW0
    have h0' : unnormMargin data (0 : Matrix (Fin k) (Fin d) ℝ) = 0 := by
      obtain ⟨i, c, _, heq⟩ := exists_eq_unnormMargin data 0 hn hk
      simpa [logitDiff_def] using heq
    rw [h0', nk.eval_zero, mul_zero]
  · let W' := (nk.eval W)⁻¹ • W
    have hW'_norm : nk.eval W' ≤ 1 := by
      rw [nk.eval_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hW'_le : unnormMargin data W' ≤ maxMargin data nk := by
      have hcomp : IsCompact
          (unnormMargin data '' {U : Matrix (Fin k) (Fin d) ℝ | nk.eval U ≤ 1}) :=
        (isCompact_unitBall nk k d).image (continuous_unnormMargin data)
      have hset :
          {m : ℝ | ∃ U : Matrix (Fin k) (Fin d) ℝ, nk.eval U ≤ 1 ∧ m = unnormMargin data U} =
            unnormMargin data '' {U : Matrix (Fin k) (Fin d) ℝ | nk.eval U ≤ 1} := by
        ext m
        simp [eq_comm]
      rw [maxMargin_def, hset]
      exact le_csSup hcomp.bddAbove ⟨W', hW'_norm, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hW'_le hpos.le
    have hscaled : unnormMargin data W' * nk.eval W = unnormMargin data W := by
      rw [show W' = (nk.eval W)⁻¹ • W from rfl,
        unnormMargin_smul_of_nonneg data W (inv_nonneg.mpr hpos.le) hn hk,
        mul_assoc, mul_comm (unnormMargin data W) (nk.eval W), ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    linarith

end MaxMargin

end Papers.arxiv_2502_04664
