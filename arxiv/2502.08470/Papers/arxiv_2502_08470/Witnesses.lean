module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08470.PolyApproxError
public import Papers.arxiv_2502_08470.PolyInterpScheme

/-!
# Concrete Non-Vacuity Witnesses (`Papers.arxiv_2502_08470.Witnesses`)

Instantiates every headline result of Cass, Piatti, and Pei (*Numerical Schemes for Signature
Kernels*, `arXiv:2502.08470`) on genuine, non-degenerate domain objects:

* A two-dimensional (`EuclideanSpace ℝ (Fin 2)`), $2 \times 2$ piecewise-linear path pair whose
  four grid-cell slope inner products $C_{ij}$ take both positive and negative nonzero values
  ($1, -1, -1, 2$), jointly satisfying the hypotheses of Theorem 3.2 (global truncation error and
  convergence), Proposition 3.3 (multi-step grid recursion), and Definition 3.7 (polynomial
  interpolation corner consistency and endpoint symmetry).
* Non-constant smooth nonlinear 2D paths $x(s) = (s, s^2)$ and $y(t) = (t^2, -t)$ on $[0, 1]$
  instantiating Theorem 1.1 (the signature kernel Goursat PDE).
* Non-degenerate constant-slope linear 2D paths establishing the exact single-segment modified
  Bessel identity $k_{x,y}(s, t) = I_0(2 \sqrt{2 s t})$ via Theorem 3.1.
* Non-constant boundary polynomials $\sigma(s) = 1 + s$, $\tau(t) = 1 - t$ instantiating
  Proposition 3.4 (local truncation error for negative $C = -1$) and Proposition 3.5
  (polynomial Goursat representation in terms of $I_0$ and ${}_0F_1$).
-/

public section

namespace Papers.arxiv_2502_08470

open scoped BigOperators ContDiff InnerProductSpace Nat RealInnerProductSpace Topology
open Filter MeasureTheory Set

/-! ### Section 1: Concrete 2D $2 \times 2$ mixed-sign piecewise-linear witness -/

/-- Uniform two-subinterval subdivision $\{0, 1, 2\}$ of $[0, 2]$. -/
noncomputable def witnessGrid : IntervalSubdivision (0 : ℝ) 2 where
  n := 2
  hn := by omega
  pts := fun k ↦ (k.1 : ℝ)
  monotone := fun _ _ hij ↦ Nat.cast_le.mpr hij
  pts_zero := by simp
  pts_last := by simp

private lemma strictMono_witnessGrid : StrictMono witnessGrid.pts :=
  fun _ _ hij ↦ by simpa [witnessGrid] using (Nat.cast_lt (α := ℝ)).mpr hij

private lemma mesh_witnessGrid : witnessGrid.mesh = 1 := by
  rw [IntervalSubdivision.mesh_def]
  have hmem : ∀ i : Fin witnessGrid.n, witnessGrid.pts i.succ - witnessGrid.pts i.castSucc = 1 :=
    fun i ↦ by
      change ((i.1 + 1 : ℕ) : ℝ) - (i.1 : ℝ) = 1
      push_cast
      ring
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [hmem i]
  · refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin witnessGrid.n ↦
      witnessGrid.pts i.succ - witnessGrid.pts i.castSucc) (Finset.mem_univ ⟨0, witnessGrid.hn⟩))
    rw [hmem ⟨0, witnessGrid.hn⟩]

/-- Helper constructing a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec2, dotProduct, Fin.sum_univ_two, mul_comm]

/-- First witness path on $[0, 2]$ with breakpoints $(0,0) \to (1,0) \to (1,1)$ (slopes $(1,0)$ and
$(0,1)$). -/
noncomputable def witnessPathX (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if s ≤ 0 then vec2 0 0 else if s ≤ 1 then vec2 1 0 else vec2 1 1

/-- Second witness path on $[0, 2]$ with breakpoints $(0,0) \to (1,-1) \to (0,1)$ (slopes $(1,-1)$
and $(-1,2)$). -/
noncomputable def witnessPathY (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 0 then vec2 0 0 else if t ≤ 1 then vec2 1 (-1) else vec2 0 1

private lemma slope_witnessX (i : Fin witnessGrid.n) :
    piecewiseLinearSlope witnessGrid witnessPathX i =
      if i.1 = 0 then vec2 1 0 else vec2 0 1 := by
  fin_cases i
  · ext k
    fin_cases k <;>
      simp [piecewiseLinearSlope_def, witnessGrid, witnessPathX, vec2] <;> norm_num
  · ext k
    fin_cases k <;>
      simp [piecewiseLinearSlope_def, witnessGrid, witnessPathX, vec2] <;> norm_num

private lemma slope_witnessY (j : Fin witnessGrid.n) :
    piecewiseLinearSlope witnessGrid witnessPathY j =
      if j.1 = 0 then vec2 1 (-1) else vec2 (-1) 2 := by
  fin_cases j
  · ext k
    fin_cases k <;>
      simp [piecewiseLinearSlope_def, witnessGrid, witnessPathY, vec2] <;> norm_num
  · ext k
    fin_cases k <;>
      simp [piecewiseLinearSlope_def, witnessGrid, witnessPathY, vec2] <;> norm_num

/-- Cell inner products $C_{ij} = \langle \dot{x}_i, \dot{y}_j \rangle$ for the $2 \times 2$ witness
pair, taking mixed signs $1, -1, -1, 2$. -/
noncomputable def witnessC (i j : Fin witnessGrid.n) : ℝ :=
  ⟪piecewiseLinearSlope witnessGrid witnessPathX i,
    piecewiseLinearSlope witnessGrid witnessPathY j⟫_ℝ

/-- The four cell inner products of the $2 \times 2$ witness take both positive and negative
nonzero values: $C_{00} = 1$, $C_{01} = -1$, $C_{10} = -1$, and $C_{11} = 2$. -/
theorem witnessC_values :
    witnessC ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
      witnessC ⟨0, by decide⟩ ⟨1, by decide⟩ = -1 ∧
      witnessC ⟨1, by decide⟩ ⟨0, by decide⟩ = -1 ∧
      witnessC ⟨1, by decide⟩ ⟨1, by decide⟩ = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [witnessC, slope_witnessX, slope_witnessY, inner_vec2]

private lemma abs_witnessC_le_two (i j : Fin witnessGrid.n) : |witnessC i j| ≤ 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [witnessC, slope_witnessX, slope_witnessY, inner_vec2]

/-- Non-vacuity witness for **Theorem 3.2** (global truncation error and convergence) on a
non-degenerate 2D, $2 \times 2$ mixed-sign piecewise-linear path pair. -/
theorem witness_global_truncation_error (N : ℕ) :
    |signatureKernel (witnessGrid.piecewiseLinear witnessPathX)
          (witnessGrid.piecewiseLinear witnessPathY) 0 0 2 2 -
        polyApproxEndpoint N witnessGrid witnessGrid witnessC| ≤
      multiStepBound 2 1 3 * ((2 : ℝ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
        (((3 : ℝ) ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) + (3 : ℝ) ^ (N + 1)) := by
  have h := global_truncation_error_signatureKernel witnessGrid witnessGrid
    strictMono_witnessGrid strictMono_witnessGrid witnessPathX witnessPathY
    (show (0 : ℝ) ≤ 2 by norm_num) abs_witnessC_le_two N
  have hC_eq : (fun i j ↦ ⟪piecewiseLinearSlope witnessGrid witnessPathX i,
      piecewiseLinearSlope witnessGrid witnessPathY j⟫_ℝ) = witnessC := rfl
  have hL : witnessGrid.n + witnessGrid.n - 1 = 3 := rfl
  simpa only [hC_eq, mesh_witnessGrid, max_self, hL, one_pow, mul_one, Nat.cast_ofNat] using h

/-- Non-vacuity witness for convergence of `polyApproxEndpoint` to `signatureKernel` on the
non-degenerate 2D, $2 \times 2$ mixed-sign witness pair. -/
theorem witness_polyApprox_converges :
    Tendsto (fun N : ℕ ↦ polyApproxEndpoint N witnessGrid witnessGrid witnessC) atTop
      (𝓝 (signatureKernel (witnessGrid.piecewiseLinear witnessPathX)
        (witnessGrid.piecewiseLinear witnessPathY) 0 0 2 2)) :=
  tendsto_polyApproxEndpoint_signatureKernel witnessGrid witnessGrid
    strictMono_witnessGrid strictMono_witnessGrid witnessPathX witnessPathY

/-- Single-subinterval subdivision $\{0, 1\}$ of $[0, 1]$. -/
noncomputable def unitGrid : IntervalSubdivision (0 : ℝ) 1 where
  n := 1
  hn := by omega
  pts := fun k ↦ (k.1 : ℝ)
  monotone := fun _ _ hij ↦ Nat.cast_le.mpr hij
  pts_zero := by simp
  pts_last := by simp

private lemma unitGrid_step :
    unitGrid.pts (⟨0, by decide⟩ : Fin unitGrid.n).succ -
      unitGrid.pts (⟨0, by decide⟩ : Fin unitGrid.n).castSucc = 1 := by
  change ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1
  norm_num

private lemma witnessGrid_step0 :
    witnessGrid.pts (⟨0, by decide⟩ : Fin witnessGrid.n).succ -
      witnessGrid.pts (⟨0, by decide⟩ : Fin witnessGrid.n).castSucc = 1 := by
  change ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1
  norm_num

private lemma witnessGrid_step1 :
    witnessGrid.pts (⟨1, by decide⟩ : Fin witnessGrid.n).succ -
      witnessGrid.pts (⟨1, by decide⟩ : Fin witnessGrid.n).castSucc = 1 := by
  change ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 1
  norm_num

/-- Non-vacuity witness for **Remark 3.5**: unlike the untruncated
propagator (Remark 3.3), endpoint symmetry generally fails for the order-$N$ polynomial
approximation scheme ($N = 2$ on a $1 \times 2$ unit-step grid with $C = 1$, where the top-edge
polynomial evaluates to $4$ while the right-edge polynomial evaluates to $401 / 96$). -/
theorem witness_polyApprox_not_symm :
    let C : Fin unitGrid.n → Fin witnessGrid.n → ℝ := fun _ _ ↦ 1
    (∑ n ∈ Finset.range 3, polyApproxP 2 unitGrid witnessGrid C 0 2 n *
        (unitGrid.pts (Fin.last unitGrid.n) - unitGrid.pts ⟨0, by decide⟩) ^ n) ≠
      (∑ n ∈ Finset.range 3, polyApproxQ 2 unitGrid witnessGrid C 1 1 n *
        (witnessGrid.pts (Fin.last witnessGrid.n) - witnessGrid.pts ⟨1, by decide⟩) ^ n) := by
  intro C
  have hp01 : ∀ n : ℕ, polyApproxP 2 unitGrid witnessGrid C 0 1 n =
      if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 4 else 0 := by
    intro n
    rw [polyApproxP_succ_right 2 unitGrid witnessGrid C ⟨0, by decide⟩ ⟨0, by decide⟩,
      polyApproxP_zero_right, polyApproxQ_zero_left, witnessGrid_step0]
    simp only [C, seqTruncLE_def, goursatTopCoeff_unitSeq]
    rcases n with _ | _ | _ | n <;> norm_num
  have hq10 : ∀ n : ℕ, polyApproxQ 2 unitGrid witnessGrid C 1 0 n =
      if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 1 / 4 else 0 := by
    intro n
    rw [polyApproxQ_succ_left 2 unitGrid witnessGrid C ⟨0, by decide⟩ ⟨0, by decide⟩,
      polyApproxP_zero_right, polyApproxQ_zero_left, unitGrid_step]
    simp only [C, seqTruncLE_def, goursatTopCoeff_unitSeq]
    rcases n with _ | _ | _ | n <;> norm_num
  have hp02 : ∀ n ≤ 2, polyApproxP 2 unitGrid witnessGrid C 0 2 n =
      if n = 0 then 1 else if n = 1 then 2 else 1 := by
    intro n hn
    rw [polyApproxP_succ_right 2 unitGrid witnessGrid C ⟨0, by decide⟩ ⟨1, by decide⟩,
      witnessGrid_step1]
    have hq01 : polyApproxQ 2 unitGrid witnessGrid C 0 1 = unitSeq :=
      polyApproxQ_zero_left _ _ _ _ _
    simp only [seqTruncLE_def, hn, ite_true, goursatTopCoeff_def]
    have hts : (∑' k : ℕ, unitSeq (k + 1) * ((C ⟨0, by decide⟩ ⟨1, by decide⟩) ^ n *
        (1 : ℝ) ^ (n + (k + 1)) * ((k + 1)! : ℝ) / (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) = 0 := by
      simp
    rw [hq01, hts, add_zero]
    have hC1 : C ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
    rw [hC1]
    rcases n with _ | _ | _ | n
    · simp only [hp01]; norm_num
    · simp only [Finset.sum_range_succ, hp01]; norm_num
    · simp only [Finset.sum_range_succ, hp01]; norm_num
    · omega
  have hq11 : ∀ n ≤ 2, polyApproxQ 2 unitGrid witnessGrid C 1 1 n =
      if n = 0 then 9 / 4 else if n = 1 then 19 / 12 else 11 / 32 := by
    intro n hn
    rw [polyApproxQ_succ_left 2 unitGrid witnessGrid C ⟨0, by decide⟩ ⟨1, by decide⟩,
      unitGrid_step]
    have hp01_mem : polyApproxP 2 unitGrid witnessGrid C 0 1 ∈ truncSubspace 2 :=
      polyApproxP_mem_truncSubspace 2 unitGrid witnessGrid C 0 1
    simp only [seqTruncLE_def, hn, ite_true, goursatTopCoeff_def]
    have hC1 : C ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := rfl
    rw [hC1]
    have hts : (∑' k : ℕ, polyApproxP 2 unitGrid witnessGrid C 0 1 (k + 1) *
        ((1 : ℝ) ^ n * (1 : ℝ) ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
          (((n + (k + 1))! : ℝ) * (n ! : ℝ)))) =
        ∑ k ∈ Finset.range 2, polyApproxP 2 unitGrid witnessGrid C 0 1 (k + 1) *
          ((1 : ℝ) ^ n * (1 : ℝ) ^ (n + (k + 1)) * ((k + 1)! : ℝ) /
            (((n + (k + 1))! : ℝ) * (n ! : ℝ))) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk
      rw [mem_truncSubspace_iff.mp hp01_mem (k + 1) (by omega), zero_mul]
    rw [hts]
    rcases n with _ | _ | _ | n
    · simp only [Finset.sum_range_succ, hp01]; norm_num
    · simp only [Finset.sum_range_succ, hp01]; norm_num
    · simp only [Finset.sum_range_succ, hp01]; norm_num
    · omega
  have hdiffI : unitGrid.pts (Fin.last unitGrid.n) - unitGrid.pts ⟨0, by decide⟩ = 1 := by
    change ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1
    norm_num
  have hdiffJ : witnessGrid.pts (Fin.last witnessGrid.n) - witnessGrid.pts ⟨1, by decide⟩ = 1 := by
    change ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 1
    norm_num
  have hsumP : (∑ n ∈ Finset.range 3, polyApproxP 2 unitGrid witnessGrid C 0 2 n *
      (unitGrid.pts (Fin.last unitGrid.n) - unitGrid.pts ⟨0, by decide⟩) ^ n) = 4 := by
    rw [hdiffI]
    simp only [one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hp02 0 (by omega), hp02 1 (by omega), hp02 2 (by omega)]
    norm_num
  have hsumQ : (∑ n ∈ Finset.range 3, polyApproxQ 2 unitGrid witnessGrid C 1 1 n *
      (witnessGrid.pts (Fin.last witnessGrid.n) - witnessGrid.pts ⟨1, by decide⟩) ^ n) =
      401 / 96 := by
    rw [hdiffJ]
    simp only [one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hq11 0 (by omega), hq11 1 (by omega), hq11 2 (by omega)]
    norm_num
  rw [hsumP, hsumQ]
  norm_num

/-- Non-vacuity witness for **Definition 3.7** corner consistency and endpoint symmetry of the
polynomial interpolation scheme at order $N = 2$ on the $2 \times 2$ mixed-sign 2D grid. -/
theorem witness_polyInterp_scheme :
    (∀ (i j : Fin witnessGrid.n),
      polyInterpSigma witnessGrid witnessGrid witnessPathX witnessPathY 2 i.1 j.1
          (witnessGrid.pts i.castSucc) =
        polyInterpTau witnessGrid witnessGrid witnessPathX witnessPathY 2 i.1 j.1
          (witnessGrid.pts j.castSucc)) ∧
    polyInterpSigma witnessGrid witnessGrid witnessPathX witnessPathY 2 1 2 2 =
      polyInterpEndpoint witnessGrid witnessGrid witnessPathX witnessPathY 2 := by
  refine ⟨fun i j ↦ (polyInterp_corner_match strictMono_witnessGrid strictMono_witnessGrid
    witnessPathX witnessPathY (show 1 ≤ 2 by omega) i j).1, ?_⟩
  have hsym := (polyInterp_endpoint_symm witnessGrid witnessGrid witnessPathX witnessPathY 2).2
  simpa [witnessGrid] using hsym

/-! ### Section 2: Nonlinear 2D witness for Theorem 1.1 and single-segment Bessel identity -/

/-- Smooth nonlinear 2D path $x(s) = (s, s^2)$. -/
noncomputable def nonlinearPathX (s : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 s (s ^ 2)

/-- Smooth nonlinear 2D path $y(t) = (t^2, -t)$. -/
noncomputable def nonlinearPathY (t : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (t ^ 2) (-t)

private lemma contDiff_vec2 {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun s ↦ vec2 (f s) (g s)) := by
  have heq : (fun s ↦ vec2 (f s) (g s)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
        (fun s ↦ ![f s, g s]) := rfl
  rw [heq]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff).comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Non-vacuity witness for **Theorem 1.1** (signature kernel Goursat PDE) on smooth nonlinear 2D
paths $x(s) = (s, s^2)$ and $y(t) = (t^2, -t)$ on $[0, 1]^2$. -/
theorem witness_signatureKernel_pde :
    let k : ℝ × ℝ → ℝ := fun p ↦ signatureKernel nonlinearPathX nonlinearPathY 0 0 p.1 p.2
    (∀ t ∈ Icc (0 : ℝ) 1, k (0, t) = 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = 1) ∧
    ContinuousOn k (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      partialSnd (partialFst k) (s, t) =
        ⟪deriv nonlinearPathX s, deriv nonlinearPathY t⟫_ℝ * k (s, t) := by
  have hx : ContDiffOn ℝ 1 nonlinearPathX (Icc 0 1) :=
    (contDiff_vec2 contDiff_id (contDiff_id.pow 2)).contDiffOn
  have hy : ContDiffOn ℝ 1 nonlinearPathY (Icc 0 1) :=
    (contDiff_vec2 (contDiff_id.pow 2) contDiff_id.neg).contDiffOn
  obtain ⟨h1, h2, h3, _, h5⟩ :=
    signatureKernel_pde (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num) hx hy
  exact ⟨h1, h2, h3, fun s hs t ht ↦ (h5 s hs t ht).2⟩

/-- Exact single-segment signature kernel evaluation via **Theorem 3.1**: for constant-slope linear
paths $x(s) = (s, 0)$ and $y(t) = (2t, 0)$ on $[0, 1]^2$ with inner product
$\langle \dot{x}, \dot{y} \rangle = 2$, $k_{x,y}(s, t) = I_0(2 \sqrt{2 s t})$. -/
theorem witness_single_segment_besselI {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    signatureKernel (fun r ↦ vec2 r 0) (fun r ↦ vec2 (2 * r) 0) 0 0 s t =
      Real.besselI 0 (2 * Real.sqrt (2 * s * t)) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ vec2 r 0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ vec2 (2 * r) 0
  have hx_smul : x = fun r : ℝ ↦ r • vec2 1 0 := by
    funext r; ext i; fin_cases i <;> simp [x, vec2]
  have hy_smul : y = fun r : ℝ ↦ (2 * r) • vec2 1 0 := by
    funext r; ext i; fin_cases i <;> simp [y, vec2]
  have hx : ContDiffOn ℝ 1 x (Icc 0 1) := (contDiff_vec2 contDiff_id contDiff_const).contDiffOn
  have hy : ContDiffOn ℝ 1 y (Icc 0 1) :=
    (contDiff_vec2 (contDiff_const.mul contDiff_id) contDiff_const).contDiffOn
  have hdx : ∀ r : ℝ, deriv x r = vec2 1 0 := fun r ↦ by
    rw [hx_smul]
    simpa using ((hasDerivAt_id r).smul_const (vec2 1 0)).deriv
  have hdy : ∀ r : ℝ, deriv y r = (2 : ℝ) • vec2 1 0 := fun r ↦ by
    rw [hy_smul]
    simpa using (((hasDerivAt_id r).const_mul (2 : ℝ)).smul_const (vec2 1 0)).deriv
  have hinner : ∀ r w : ℝ, ⟪deriv x r, deriv y w⟫_ℝ = 2 := fun r w ↦ by
    rw [hdx r, hdy w, inner_smul_right, inner_vec2]
    ring
  have hx_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [show deriv x = fun _ ↦ vec2 1 0 from funext hdx]
    exact aestronglyMeasurable_const
  have hy_meas : AEStronglyMeasurable (deriv y) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [show deriv y = fun _ ↦ (2 : ℝ) • vec2 1 0 from funext hdy]
    exact aestronglyMeasurable_const
  have hx_bdd : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), ‖deriv x r‖ ≤ ‖vec2 1 0‖ :=
    ae_of_all _ fun r ↦ by rw [hdx r]
  have hy_bdd : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), ‖deriv y r‖ ≤ ‖(2 : ℝ) • vec2 1 0‖ :=
    ae_of_all _ fun r ↦ by rw [hdy r]
  let k : ℝ × ℝ → ℝ := fun p ↦ signatureKernel x y 0 0 p.1 p.2
  have hk_cont : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1) :=
    (signatureKernel_pde (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num) hx hy).2.2.1
  have hk_int : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      k (s', t') = (1 : ℝ) + 1 - 1 +
        2 * ∫ r in (0 : ℝ)..s', ∫ w in (0 : ℝ)..t', k (r, w) := by
    intro s' hs' t' ht'
    have hrect := signatureKernel_rect_integral_eq
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      (norm_nonneg _) (norm_nonneg _) hx_meas hy_meas hx_bdd hy_bdd
      (left_mem_Icc.mpr (by norm_num)) hs' (left_mem_Icc.mpr (by norm_num)) ht'
    have hcongr : (∫ r in (0 : ℝ)..s', ∫ w in (0 : ℝ)..t', ⟪deriv x r, deriv y w⟫_ℝ * k (r, w)) =
        2 * ∫ r in (0 : ℝ)..s', ∫ w in (0 : ℝ)..t', k (r, w) := by
      simp_rw [hinner, intervalIntegral.integral_const_mul]
    simpa only [k, signatureKernel_bottom, signatureKernel_left, hcongr] using hrect
  have hsol := goursat_eq_riemannSol_of_integral_eq (C := 2) (a := 0) (b := 1) (c := 0) (d := 1)
    (by norm_num) (by norm_num) (σ := fun _ ↦ 1) (τ := fun _ ↦ 1)
    contDiffOn_const contDiffOn_const rfl hk_cont hk_int s hs t ht
  rw [show signatureKernel x y 0 0 s t = k (s, t) from rfl, hsol]
  rw [goursatRiemannSol_def, sub_zero, sub_zero]
  simp only [deriv_const', zero_mul, intervalIntegral.integral_zero, add_zero, one_mul]
  exact riemannKernel_eq_besselI_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) ht.1)

/-! ### Section 3: Non-constant polynomial witnesses for Propositions 3.2, 3.4, and 3.5 -/

/-- Non-vacuity witness for **Proposition 3.2** (operator norm bound on the one-step Goursat
propagator) at negative $C = -1$, $\Delta = 1$, and $\gamma = 2$. -/
theorem witness_opNorm_propagator :
    ‖goursatPropagatorCLM (C := -1) (a := 0) (b := 1) (c := 0) (d := 1) (γ := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)‖ ≤
      Real.besselI 0 (2 * Real.sqrt 2) := by
  have h := opNorm_goursatPropagatorCLM_le (C := -1) (a := 0) (b := 1) (c := 0) (d := 1) (γ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  simpa using h

/-- Non-vacuity witness for **Proposition 3.4** (local truncation error) with negative $C = -1$
and non-constant linear boundary conditions $\sigma(s) = 1 + s$, $\tau(t) = 1 - t$ on $[0, 1]^2$. -/
theorem witness_local_truncation_error (N : ℕ) :
    let p : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 0
    let q : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then -1 else 0
    |goursatRiemannSol (-1) 0 0 (fun s ↦ 1 + s) (fun t ↦ 1 - t) 1 1 -
        localTruncApprox N (-1) 0 1 0 1 p q| ≤
      2 * weightedPairNorm 2 (p, q) * Real.besselI 0 (2 * Real.sqrt 2) *
        Real.besselI 0 (2 * Real.sqrt 3) * ((3 : ℝ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) := by
  intro p q
  have hp_mem : p ∈ truncSubspace 1 := by
    rw [mem_truncSubspace_iff]
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [p, h0, h1]
  have hq_mem : q ∈ truncSubspace 1 := by
    rw [mem_truncSubspace_iff]
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [q, h0, h1]
  have hp_bdd : IsWeightedBounded ((2 : ℕ) * |(-1 : ℝ)| * max (1 - 0) (1 - 0)) p :=
    isWeightedBounded_of_mem_truncSubspace hp_mem
  have hq_bdd : IsWeightedBounded ((2 : ℕ) * |(-1 : ℝ)| * max (1 - 0) (1 - 0)) q :=
    isWeightedBounded_of_mem_truncSubspace hq_mem
  have hσ_eq : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ p n * (r - 0) ^ n) (1 + r) := by
    intro r _
    have hfin : ∀ n ∉ Finset.range 2, p n * (r - 0) ^ n = 0 := by
      intro n hn; simp only [Finset.mem_range, not_lt] at hn
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [p, h0, h1]
    have hsum : ∑ n ∈ Finset.range 2, p n * (r - 0) ^ n = 1 + r := by
      simp [Finset.sum_range_succ, p]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hfin
  have hτ_eq : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ q n * (r - 0) ^ n) (1 - r) := by
    intro r _
    have hfin : ∀ n ∉ Finset.range 2, q n * (r - 0) ^ n = 0 := by
      intro n hn; simp only [Finset.mem_range, not_lt] at hn
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [q, h0, h1]
    have hsum : ∑ n ∈ Finset.range 2, q n * (r - 0) ^ n = 1 - r := by
      simp [Finset.sum_range_succ, q]; ring
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hfin
  have h := local_truncation_error_bound (C := -1) (a := 0) (b := 1) (c := 0) (d := 1)
    (γ := 2) (N := N) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (contDiffOn_const.add contDiffOn_id) (contDiffOn_const.sub contDiffOn_id)
    (by norm_num) hp_bdd hq_bdd hσ_eq hτ_eq
  simpa using h

/-- Non-vacuity witness for **Proposition 3.5** (closed-form polynomial Goursat formula in terms of
$I_0$ and ${}_0F_1$) on non-constant linear boundary polynomials $\sigma(s) = 1 + s$,
$\tau(t) = 1 - t$ with $C = 2$. -/
theorem witness_poly_interp_formula {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    goursatRiemannSol 2 0 0 (fun r ↦ 1 + r) (fun r ↦ 1 - r) s t =
      Real.besselI 0 (2 * Real.sqrt (2 * s * t)) +
        (s - t) * (Complex.hypergeometric0F1 (2 : ℂ) ((2 * s * t : ℝ) : ℂ)).re := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 0
  let h : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then -1 else 0
  have hres := goursat_poly_interp_formula_besselI (C := 2) (a := 0) (b := 1) (c := 0) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) 1 (g := g) (h := h) rfl hs ht
  have hg_eq : (fun r ↦ ∑ n ∈ Finset.range 2, g n * (r - 0) ^ n) = fun r ↦ 1 + r := by
    funext r; simp [Finset.sum_range_succ, g]
  have hh_eq : (fun r ↦ ∑ n ∈ Finset.range 2, h n * (r - 0) ^ n) = fun r ↦ 1 - r := by
    funext r; simp [Finset.sum_range_succ, h]; ring
  rw [hg_eq, hh_eq] at hres
  rw [hres]
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  simp only [hIcc, Finset.sum_singleton, sub_zero, pow_one, g, h]
  norm_num
  left
  ring

end Papers.arxiv_2502_08470
