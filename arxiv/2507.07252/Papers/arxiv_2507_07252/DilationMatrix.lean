module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Every expansive $ m
   $-concave operator has $ m $-isometric dilation", arXiv:2507.07252,
   https://arxiv.org/abs/2507.07252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorDilation.ConcaveOperator
public import PaperLib.Analysis.OperatorDilation.WeightedShift
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Block Matrix Representation and $m$-Isometricity of the Dilation Operator

Formalization of the block matrix dilation operator `W` from Section 3 of Michał Buchała's paper
*"Every expansive $m$-concave operator has $m$-isometric dilation"* (`arXiv:2507.07252`),
specifically formula `(3.1)` (`FormDilationMatrix`), the explicit coordinate formulas for powers
`W ^ m` (`LemMatrixRepresentationOfPowers`), the dilation property along the first-coordinate
embedding, the orthogonality decomposition for `‖(W ^ m) (h₀, f)‖ ^ 2`, and the characterization
of when `W` is $m$-isometric (`LemMIsometricityOfDilation`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_07252.singleZeroCLM`: isometric embedding of `H'` into the `0`-th slot of
  `lp (fun _ : ℕ ↦ H') 2`, with `singleZeroCLM_def`, `singleZeroCLM_apply`,
  `singleZeroCLM_apply_zero`, and `singleZeroCLM_apply_succ`.
* `Papers.arxiv_2507_07252.dilationMatrixOp`: the block operator matrix `(3.1)` on
  `WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)`, with `dilationMatrixOp_def`,
  `dilationMatrixOp_apply_fst`, `dilationMatrixOp_apply_snd_zero`,
  `dilationMatrixOp_apply_snd_succ`, `dilationMatrixOp_inlLi`, and `dilationMatrixOp_inrLi`.
* `Papers.arxiv_2507_07252.pow_dilationMatrixOp_fst`,
  `Papers.arxiv_2507_07252.pow_dilationMatrixOp_snd_lt`,
  `Papers.arxiv_2507_07252.pow_dilationMatrixOp_snd_ge`,
  `Papers.arxiv_2507_07252.pow_dilationMatrixOp_inrLi`, and
  `Papers.arxiv_2507_07252.LemMatrixRepresentationOfPowers`: coordinate power formulas `(3.2)`.
* `Papers.arxiv_2507_07252.isDilation_dilationMatrixOp`: `W` dilates `T` along `WithLp.inlLi`.
* `Papers.arxiv_2507_07252.norm_sq_pow_dilationMatrixOp`: orthogonal norm-squared splitting.
* `Papers.arxiv_2507_07252.isMIsometric_dilationMatrixOp_iff_re` and
  `Papers.arxiv_2507_07252.LemMIsometricityOfDilation`: real and complex characterizations of
  $m$-isometricity of `W`.

## Source correspondence

Corresponds to `arXiv:2507.07252` (`dilations.tex` lines 1–50, `preliminaries.tex` lines 28–54):
* `FormDilationMatrix` (`dilations.tex:7-18`, `(3.1)`): `dilationMatrixOp`.
* `LemMatrixRepresentationOfPowers` (`dilations.tex:21-33`, `(3.2)`):
  `LemMatrixRepresentationOfPowers`, `pow_dilationMatrixOp_fst`,
  `pow_dilationMatrixOp_snd_lt`, `pow_dilationMatrixOp_snd_ge`, `pow_dilationMatrixOp_inrLi`
  (with the typographical $\ell^{2}(\mathbb{Z}, H^{\prime})$ at `dilations.tex:23` read as
  $\ell^{2}(\mathbb{N}, H^{\prime})$ per the first sentence of the lemma and
  `preliminaries.tex:28-35`).
* `LemMIsometricityOfDilation` (`dilations.tex:35-47`, `(3.3)`):
  `LemMIsometricityOfDilation`, `isMIsometric_dilationMatrixOp_iff_re`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_07252

open ContinuousLinearMap Finset
open scoped ENNReal InnerProductSpace InnerProduct

section SingleZero

/-- Continuous linear isometric inclusion of `H'` into the `0`-th coordinate of
`lp (fun _ : ℕ ↦ H') 2`. -/
noncomputable def singleZeroCLM (H' : Type*) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] :
    H' →L[ℂ] lp (fun _ : ℕ ↦ H') 2 :=
  ({ toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : ℕ ↦ H') 2 0
     norm_map' := fun x ↦ by
       exact lp.norm_single (E := fun _ : ℕ ↦ H') (p := 2) (by norm_num) 0 x } :
    H' →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H') 2).toContinuousLinearMap

/-- Definitional formula for `singleZeroCLM`. -/
theorem singleZeroCLM_def (H' : Type*) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] :
    singleZeroCLM H' =
      ({ toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : ℕ ↦ H') 2 0
         norm_map' := fun x ↦ by
           exact lp.norm_single (E := fun _ : ℕ ↦ H') (p := 2) (by norm_num) 0 x } :
        H' →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H') 2).toContinuousLinearMap := by
  rfl

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- `singleZeroCLM H'` evaluates to `lp.single 2 0`. -/
@[simp, grind =]
theorem singleZeroCLM_apply (x : H') :
    singleZeroCLM H' x = lp.single 2 0 x := by
  rfl

/-- The `0`-th coordinate of `singleZeroCLM H' x` is `x`. -/
@[grind =]
theorem singleZeroCLM_apply_zero (x : H') :
    (singleZeroCLM H' x) 0 = x := by
  simp

/-- Every positive coordinate of `singleZeroCLM H' x` vanishes. -/
@[grind =]
theorem singleZeroCLM_apply_succ (x : H') (n : ℕ) :
    (singleZeroCLM H' x) (n + 1) = 0 := by
  simp

end SingleZero

section DilationMatrix

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The block dilation matrix operator `W` of `(3.1)` on `WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)`,
built from `T : H →L[ℂ] H`, `U : H →L[ℂ] H'`, and the unilateral weighted shift with uniformly
bounded weights `w : ℕ → H' →L[ℂ] H'`. -/
noncomputable def dilationMatrixOp (T : H →L[ℂ] H) (U : H →L[ℂ] H')
    (w : ℕ → H' →L[ℂ] H') (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2) →L[ℂ] WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2) :=
  ContinuousLinearMap.blockOp T 0 (singleZeroCLM H' ∘L U) (OperatorDilation.weightedShift w hw)

variable (T : H →L[ℂ] H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
  (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖))

/-- Definitional formula for `dilationMatrixOp`. -/
theorem dilationMatrixOp_def :
    dilationMatrixOp T U w hw =
      ContinuousLinearMap.blockOp T 0 (singleZeroCLM H' ∘L U)
        (OperatorDilation.weightedShift w hw) := by
  rfl

/-- First coordinate of `dilationMatrixOp T U w hw h`. -/
@[simp, grind =]
theorem dilationMatrixOp_apply_fst (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    (dilationMatrixOp T U w hw h).fst = T h.fst := by
  simp [dilationMatrixOp_def]

/-- Entry `0` of the second coordinate of `dilationMatrixOp T U w hw h`. -/
@[simp, grind =]
theorem dilationMatrixOp_apply_snd_zero (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    (dilationMatrixOp T U w hw h).snd 0 = U h.fst := by
  simp [dilationMatrixOp_def]

/-- Entry `n + 1` of the second coordinate of `dilationMatrixOp T U w hw h`. -/
@[simp, grind =]
theorem dilationMatrixOp_apply_snd_succ (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) (n : ℕ) :
    (dilationMatrixOp T U w hw h).snd (n + 1) = w n (h.snd n) := by
  simp [dilationMatrixOp_def]

/-- Action of `dilationMatrixOp T U w hw` on the first-factor inclusion `WithLp.inlLi`. -/
theorem dilationMatrixOp_inlLi (h₀ : H) :
    dilationMatrixOp T U w hw (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀) =
      WithLp.toLp 2 (T h₀, singleZeroCLM H' (U h₀)) := by
  simp [dilationMatrixOp_def]

/-- Action of `dilationMatrixOp T U w hw` on the second-factor inclusion `WithLp.inrLi`. -/
theorem dilationMatrixOp_inrLi (f : lp (fun _ : ℕ ↦ H') 2) :
    dilationMatrixOp T U w hw (WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) f) =
      WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) (OperatorDilation.weightedShift w hw f) := by
  simp [dilationMatrixOp_def]

/-! ### Power formulas `(3.2)` -/

/-- First coordinate of `(dilationMatrixOp T U w hw ^ m) h`. -/
@[simp, grind =]
theorem pow_dilationMatrixOp_fst (m : ℕ) (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    ((dilationMatrixOp T U w hw ^ m) h).fst = (T ^ m) h.fst := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, dilationMatrixOp_apply_fst, ih,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]

private theorem pow_dilationMatrixOp_snd_pair (m : ℕ) (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    (∀ j : ℕ, j < m →
      ((dilationMatrixOp T U w hw ^ m) h).snd j =
        OperatorDilation.partialWeightProd w j (U ((T ^ (m - 1 - j)) h.fst))) ∧
    (∀ j : ℕ, m ≤ j →
      ((dilationMatrixOp T U w hw ^ m) h).snd j =
        OperatorDilation.shiftBlock w (j - m) m (h.snd (j - m))) := by
  induction m with
  | zero =>
    refine ⟨fun j hj ↦ by omega, fun j _ ↦ ?_⟩
    simp
  | succ m ih =>
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      rcases j with _ | j
      · rw [dilationMatrixOp_apply_snd_zero, pow_dilationMatrixOp_fst]
        simp
      · rw [dilationMatrixOp_apply_snd_succ, ih.1 j (by omega),
          ← comp_apply (w j) (OperatorDilation.partialWeightProd w j),
          ← OperatorDilation.partialWeightProd_succ,
          show (m + 1) - 1 - (j + 1) = m - 1 - j by omega]
    · rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      rcases j with _ | j
      · omega
      · have hshift :
            w j ∘L OperatorDilation.shiftBlock w (j - m) m =
              OperatorDilation.shiftBlock w (j - m) (m + 1) := by
          rw [OperatorDilation.shiftBlock_succ, show (j - m) + m = j by omega]
        rw [dilationMatrixOp_apply_snd_succ, ih.2 j (by omega),
          ← comp_apply (w j) (OperatorDilation.shiftBlock w (j - m) m), hshift,
          show (j + 1) - (m + 1) = j - m by omega]

/-- Sub-diagonal second-coordinate entries (`j < m`) of `(dilationMatrixOp T U w hw ^ m) h`. -/
theorem pow_dilationMatrixOp_snd_lt (m j : ℕ) (hj : j < m)
    (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    ((dilationMatrixOp T U w hw ^ m) h).snd j =
      OperatorDilation.partialWeightProd w j (U ((T ^ (m - 1 - j)) h.fst)) :=
  (pow_dilationMatrixOp_snd_pair T U w hw m h).1 j hj

/-- Tail second-coordinate entries (`m ≤ j`) of `(dilationMatrixOp T U w hw ^ m) h`. -/
theorem pow_dilationMatrixOp_snd_ge (m j : ℕ) (hj : m ≤ j)
    (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    ((dilationMatrixOp T U w hw ^ m) h).snd j =
      OperatorDilation.shiftBlock w (j - m) m (h.snd (j - m)) :=
  (pow_dilationMatrixOp_snd_pair T U w hw m h).2 j hj

/-- Powers of `dilationMatrixOp T U w hw` restrict on the second summand to powers of
`OperatorDilation.weightedShift w hw`. -/
theorem pow_dilationMatrixOp_inrLi (m : ℕ) (f : lp (fun _ : ℕ ↦ H') 2) :
    (dilationMatrixOp T U w hw ^ m) (WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) f) =
      WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2)
        ((OperatorDilation.weightedShift w hw ^ m) f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, dilationMatrixOp_inrLi,
      ← comp_apply (OperatorDilation.weightedShift w hw), ← ContinuousLinearMap.mul_def,
      ← pow_succ']

/-- Lemma 3.2 (`LemMatrixRepresentationOfPowers`): explicit 4-branch coordinate formula for
powers `(W ^ m) h` of the block dilation matrix `W = dilationMatrixOp T U w hw` when `1 ≤ m`. -/
theorem LemMatrixRepresentationOfPowers {m : ℕ} (hm : 1 ≤ m)
    (h : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)) :
    ((dilationMatrixOp T U w hw ^ m) h).fst = (T ^ m) h.fst ∧
      ((dilationMatrixOp T U w hw ^ m) h).snd 0 = U ((T ^ (m - 1)) h.fst) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ m →
        ((dilationMatrixOp T U w hw ^ m) h).snd (k - 1) =
          OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (m - k)) h.fst))) ∧
      (∀ k : ℕ, m < k →
        ((dilationMatrixOp T U w hw ^ m) h).snd (k - 1) =
          OperatorDilation.shiftBlock w (k - 1 - m) m (h.snd (k - 1 - m))) := by
  refine ⟨pow_dilationMatrixOp_fst T U w hw m h, ?_, fun k hk₂ hkm ↦ ?_, fun k hmk ↦ ?_⟩
  · simpa using pow_dilationMatrixOp_snd_lt T U w hw m 0 hm h
  · have hlt : k - 1 < m := by omega
    have heq := pow_dilationMatrixOp_snd_lt T U w hw m (k - 1) hlt h
    rwa [show m - 1 - (k - 1) = m - k by omega] at heq
  · exact pow_dilationMatrixOp_snd_ge T U w hw m (k - 1) (by omega) h

/-! ### Dilation property and orthogonal norm-squared splitting -/

/-- `dilationMatrixOp T U w hw` is a dilation of `T` along the first-coordinate isometric
embedding `WithLp.inlLi`. -/
theorem isDilation_dilationMatrixOp [CompleteSpace H] [CompleteSpace H'] :
    OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
      (dilationMatrixOp T U w hw) := by
  rw [OperatorDilation.isDilation_iff]
  intro n
  ext h
  rw [ContinuousLinearMap.compression_apply, WithLp.toContinuousLinearMap_inlLi,
    WithLp.adjoint_inlL, WithLp.inlL_apply]
  change ((dilationMatrixOp T U w hw ^ n) (WithLp.toLp 2 (h, 0))).fst = (T ^ n) h
  rw [pow_dilationMatrixOp_fst, WithLp.toLp_fst]

/-- Orthogonal norm-squared decomposition of `(W ^ m) (WithLp.toLp 2 (h₀, f))`. -/
theorem norm_sq_pow_dilationMatrixOp (m : ℕ) (h₀ : H) (f : lp (fun _ : ℕ ↦ H') 2) :
    ‖(dilationMatrixOp T U w hw ^ m) (WithLp.toLp 2 (h₀, f))‖ ^ 2 =
      ‖(dilationMatrixOp T U w hw ^ m) (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀)‖ ^ 2 +
        ‖(OperatorDilation.weightedShift w hw ^ m) f‖ ^ 2 := by
  set W := dilationMatrixOp T U w hw
  set S := OperatorDilation.weightedShift w hw
  let u : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2) :=
    (W ^ m) (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀)
  let v : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2) :=
    (W ^ m) (WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) f)
  have hsplit : WithLp.toLp 2 (h₀, f) =
      WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀ +
        WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) f :=
    WithLp.ofLp_injective 2 <| Prod.ext (add_zero h₀).symm (zero_add f).symm
  have hv_eq : v = WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) ((S ^ m) f) :=
    pow_dilationMatrixOp_inrLi T U w hw m f
  have hv_norm : ‖v‖ = ‖(S ^ m) f‖ := by
    rw [hv_eq, (WithLp.inrLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2)).norm_map]
  have horth : ⟪u, v⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ = 0
    have hfst : v.fst = 0 := by rw [hv_eq, WithLp.fst_inrLi]
    have hsnd : ⟪u.snd, v.snd⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum]
      have hzero : (fun j : ℕ ↦ ⟪u.snd j, v.snd j⟫_ℂ) = fun _ ↦ 0 := funext fun j ↦ by
        by_cases hj : j < m
        · have hvj : v.snd j = 0 := by
            rw [hv_eq, WithLp.snd_inrLi]
            exact OperatorDilation.pow_weightedShift_apply_of_lt w hw hj f
          rw [hvj, inner_zero_right]
        · have huj : u.snd j = 0 := by
            dsimp [u]
            rw [pow_dilationMatrixOp_snd_ge T U w hw m j (Nat.le_of_not_lt hj)]
            simp
          rw [huj, inner_zero_left]
      rw [hzero, tsum_zero]
    rw [hfst, inner_zero_right, zero_add, hsnd]
  rw [hsplit, map_add]
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖(S ^ m) f‖ ^ 2
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v horth, hv_norm]

/-! ### Characterization of $m$-isometricity (`LemMIsometricityOfDilation`) -/

private theorem norm_sq_pow_dilationMatrixOp_inlLi (m : ℕ) (h₀ : H) :
    ‖(dilationMatrixOp T U w hw ^ m) (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀)‖ ^ 2 =
      ‖(T ^ m) h₀‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 m,
          ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (m - k)) h₀))‖ ^ 2 := by
  let u : WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2) :=
    (dilationMatrixOp T U w hw ^ m) (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h₀)
  change ‖u‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hfst : u.fst = (T ^ m) h₀ := by
    dsimp [u]
    rw [pow_dilationMatrixOp_fst, WithLp.toLp_fst]
  have hsnd_tsum : ‖u.snd‖ ^ 2 = ∑' j : ℕ, ‖u.snd j‖ ^ 2 := by
    have hts := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u.snd
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hts
  have hsnd_vanish : ∀ j ∉ Finset.range m, ‖u.snd j‖ ^ 2 = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    dsimp [u]
    rw [pow_dilationMatrixOp_snd_ge T U w hw m j hj]
    simp
  have hsnd_sum : ‖u.snd‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 m,
        ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (m - k)) h₀))‖ ^ 2 := by
    rw [hsnd_tsum, tsum_eq_sum hsnd_vanish]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro a₁ _ a₂ _ h
      exact Nat.succ.inj h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      dsimp [u]
      rw [pow_dilationMatrixOp_snd_lt T U w hw m j hj, show m - (j + 1) = m - 1 - j by omega]
      rfl
  rw [hfst, hsnd_sum]

private theorem re_inner_betaOp_dilationMatrixOp [CompleteSpace H] [CompleteSpace H']
    (m : ℕ) (h₀ : H) (f : lp (fun _ : ℕ ↦ H') 2) :
    RCLike.re ⟪(dilationMatrixOp T U w hw).betaOp m (WithLp.toLp 2 (h₀, f)),
        WithLp.toLp 2 (h₀, f)⟫_ℂ =
      RCLike.re ⟪T.betaOp m h₀, h₀⟫_ℂ +
        (∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          ∑ k ∈ Finset.Icc 1 l,
            ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h₀))‖ ^ 2) +
        RCLike.re ⟪(OperatorDilation.weightedShift w hw).betaOp m f, f⟫_ℂ := by
  let c (l : ℕ) : ℝ := (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ)
  let tail (l : ℕ) : ℝ :=
    ∑ k ∈ Finset.Icc 1 l,
      ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h₀))‖ ^ 2
  rw [ContinuousLinearMap.re_inner_betaOp_apply]
  have hterm :
      (∑ l ∈ Finset.range (m + 1),
          c l * ‖(dilationMatrixOp T U w hw ^ l) (WithLp.toLp 2 (h₀, f))‖ ^ 2) =
        (∑ l ∈ Finset.range (m + 1), c l * ‖(T ^ l) h₀‖ ^ 2) +
          (∑ l ∈ Finset.range (m + 1), c l * tail l) +
          (∑ l ∈ Finset.range (m + 1),
            c l * ‖(OperatorDilation.weightedShift w hw ^ l) f‖ ^ 2) := by
    have hsplit : ∀ l ∈ Finset.range (m + 1),
        c l * ‖(dilationMatrixOp T U w hw ^ l) (WithLp.toLp 2 (h₀, f))‖ ^ 2 =
          (c l * ‖(T ^ l) h₀‖ ^ 2 + c l * tail l) +
            c l * ‖(OperatorDilation.weightedShift w hw ^ l) f‖ ^ 2 := by
      intro l _
      rw [norm_sq_pow_dilationMatrixOp, norm_sq_pow_dilationMatrixOp_inlLi, mul_add, mul_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hT : (∑ l ∈ Finset.range (m + 1), c l * ‖(T ^ l) h₀‖ ^ 2) =
      RCLike.re ⟪T.betaOp m h₀, h₀⟫_ℂ :=
    (ContinuousLinearMap.re_inner_betaOp_apply T m h₀).symm
  have hS : (∑ l ∈ Finset.range (m + 1),
        c l * ‖(OperatorDilation.weightedShift w hw ^ l) f‖ ^ 2) =
      RCLike.re ⟪(OperatorDilation.weightedShift w hw).betaOp m f, f⟫_ℂ :=
    (ContinuousLinearMap.re_inner_betaOp_apply (OperatorDilation.weightedShift w hw) m f).symm
  have htail : (∑ l ∈ Finset.range (m + 1), c l * tail l) =
      ∑ l ∈ Finset.Icc 1 m, c l * tail l := by
    rw [Finset.sum_range_succ']
    have h0 : c 0 * tail 0 = 0 := by simp [tail]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc]
      omega
    · intro a₁ _ a₂ _ h
      exact Nat.succ.inj h
    · intro l hl
      rw [Finset.mem_Icc] at hl
      exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _
      rfl
  exact hterm.trans (by rw [hT, hS, htail])

/-- Real quadratic-form criterion for `dilationMatrixOp T U w hw` to be $m$-isometric. -/
theorem isMIsometric_dilationMatrixOp_iff_re [CompleteSpace H] [CompleteSpace H']
    {m : ℕ} (hm : 1 ≤ m) :
    (dilationMatrixOp T U w hw).IsMIsometric m ↔
      (OperatorDilation.weightedShift w hw).IsMIsometric m ∧
        ∀ h : H,
          RCLike.re ⟪T.betaOp m h, h⟫_ℂ +
            ∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
              ∑ k ∈ Finset.Icc 1 l,
                ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
              0 := by
  have hQ0 :
      RCLike.re ⟪T.betaOp m 0, 0⟫_ℂ +
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
          ∑ k ∈ Finset.Icc 1 l,
            ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) 0))‖ ^ 2 = 0 := by
    simp
  rw [ContinuousLinearMap.isMIsometric_iff, ContinuousLinearMap.isMIsometric_iff,
    and_iff_right hm, and_iff_right hm, ContinuousLinearMap.betaOp_eq_zero_iff,
    ContinuousLinearMap.betaOp_eq_zero_iff]
  constructor
  · intro hW
    refine ⟨fun f ↦ ?_, fun h ↦ ?_⟩
    · have h0 := hW (WithLp.toLp 2 (0, f))
      rw [re_inner_betaOp_dilationMatrixOp, hQ0, zero_add] at h0
      exact h0
    · have hf := hW (WithLp.toLp 2 (h, 0))
      rw [re_inner_betaOp_dilationMatrixOp] at hf
      simpa only [map_zero, inner_zero_right, add_zero] using hf
  · rintro ⟨hS, hQ⟩ x
    have hx : x = WithLp.toLp 2 (x.fst, x.snd) := rfl
    rw [hx, re_inner_betaOp_dilationMatrixOp, hQ x.fst, hS x.snd, add_zero]

/-- Lemma 3.3 (`LemMIsometricityOfDilation`): `W = dilationMatrixOp T U w hw` is $m$-isometric
(`1 ≤ m`) if and only if the unilateral weighted shift `weightedShift w hw` is $m$-isometric and
equation `(3.3)` holds for every `h : H`. -/
theorem LemMIsometricityOfDilation [CompleteSpace H] [CompleteSpace H']
    {m : ℕ} (hm : 1 ≤ m) :
    (dilationMatrixOp T U w hw).IsMIsometric m ↔
      (OperatorDilation.weightedShift w hw).IsMIsometric m ∧
        ∀ h : H,
          ⟪T.betaOp m h, h⟫_ℂ +
            ((∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
              ∑ k ∈ Finset.Icc 1 l,
                ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 : ℝ) :
              ℂ) = 0 := by
  rw [isMIsometric_dilationMatrixOp_iff_re T U w hw hm]
  refine and_congr_right fun _ ↦ forall_congr' fun h ↦ ?_
  have hconj : starRingEnd ℂ ⟪T.betaOp m h, h⟫_ℂ = ⟪T.betaOp m h, h⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      (ContinuousLinearMap.isSelfAdjoint_betaOp T m).adjoint_eq]
  have him : (⟪T.betaOp m h, h⟫_ℂ).im = 0 := by
    have him' := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him'
    linarith
  have hreal : ⟪T.betaOp m h, h⟫_ℂ = ((RCLike.re ⟪T.betaOp m h, h⟫_ℂ : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa [Complex.ofReal_im] using him)
  constructor
  · intro hre
    rw [hreal, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
    exact hre
  · intro hcx
    rwa [hreal, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hcx

end DilationMatrix

end Papers.arxiv_2507_07252
