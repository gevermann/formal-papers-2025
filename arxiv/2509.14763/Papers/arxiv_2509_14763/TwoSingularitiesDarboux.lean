module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesKernels
public import Papers.arxiv_2509_14763.TwoSingularitiesOuterODE

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Singulant-Coordinate Taylor Recurrence from `tsCoeff` (`arXiv:2509.14763`, Section 5)

Establishes the exact finite-truncation bridge from the inner recurrence `tsCoeff_recurrence`
(`\eqref{ex5:rec}`) via `TwoSingularitiesOuterODE` to the `z`-plane Taylor sequences
`(tsU b c m j, tsY b c m j)` of the normalized outer functions `u_m(z) = ϕ_m(X(z)) / H_0(z)` and
`y_m(z) = P_2(z) u_m'(z)`, proving:
1. `u_0(z) = 1` to all Taylor orders (`tsU_zero_m`, `tsY_zero_m`),
2. `(tsEigenvalue b c (m + 1) : ℂ) = -tsY b c m 0` for all `m ≥ 1`,
3. `(tsEigenvalue b c 1 : ℂ) = -tsA0Coeff b c 0`,
4. `tsY_one_eq` (`m = 1` base case `Y_{1, j} = a_{0, j+1} + ω_1 p_{j+1}`), and
5. `tsY_recurrence` (`m ≥ 2` exact `z`-Taylor transport-convolution recurrence).
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Normalized `z`-plane outer functions `tsH0`, `tsUTrunc`, `tsYTrunc`, and `(tsU, tsY)` -/

/-- Open neighborhood of `0` on which `S(X(z)) / (b^2 + c^2)` stays in `Complex.slitPlane`. -/
def tsH0Domain (b c : ℝ) : Set ℂ :=
  {z ∈ tsShrunkPacMan b c |
    tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane}

/-- Leading outer prefactor `H_0(z) = (S(X(z)) / (b^2 + c^2))^{1/2}` near `z = 0`. -/
def tsH0 (b c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) *
    Complex.log (tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)))

/-- Normalized `m`-th outer polynomial pullback `U_{m, J}(z) = Φ_{m, J}(X(z)) / H_0(z)`. -/
def tsUTrunc (b c : ℝ) (m J : ℕ) (z : ℂ) : ℂ :=
  tsPhiTrunc b c m J (tsInvSingulant b c z) / tsH0 b c z

/-- Branch-regularized `z`-derivative `Y_{m, J}(z) = P_2(z) U'_{m, J}(z)`. -/
def tsYTrunc (b c : ℝ) (m J : ℕ) (z : ℂ) : ℂ :=
  tsP2 b c z * deriv (tsUTrunc b c m J) z

/-- Stabilized `z`-Taylor coefficients `u_{m, j} = [z^j] u_m(z)` at `z = 0`. -/
def tsU (b c : ℝ) (m j : ℕ) : ℂ :=
  tsTaylorCoeff (tsUTrunc b c m (j + 2)) j

/-- Stabilized `z`-Taylor coefficients `y_{m, j} = [z^j] (P_2(z) u'_m(z))` at `z = 0`. -/
def tsY (b c : ℝ) (m j : ℕ) : ℂ :=
  tsTaylorCoeff (tsYTrunc b c m (j + 3)) j

theorem tsH0Domain_def (b c : ℝ) :
    tsH0Domain b c =
      {z ∈ tsShrunkPacMan b c |
        tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane} := by
  rw [tsH0Domain]

theorem tsH0_def (b c : ℝ) (z : ℂ) :
    tsH0 b c z =
      Complex.exp ((1 / 2 : ℂ) *
        Complex.log (tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ))) := by
  rw [tsH0]

theorem tsUTrunc_def (b c : ℝ) (m J : ℕ) (z : ℂ) :
    tsUTrunc b c m J z = tsPhiTrunc b c m J (tsInvSingulant b c z) / tsH0 b c z := by
  rw [tsUTrunc]

theorem tsYTrunc_def (b c : ℝ) (m J : ℕ) (z : ℂ) :
    tsYTrunc b c m J z = tsP2 b c z * deriv (tsUTrunc b c m J) z := by
  rw [tsYTrunc]

theorem tsU_def (b c : ℝ) (m j : ℕ) :
    tsU b c m j = tsTaylorCoeff (tsUTrunc b c m (j + 2)) j := by
  rw [tsU]

theorem tsY_def (b c : ℝ) (m j : ℕ) :
    tsY b c m j = tsTaylorCoeff (tsYTrunc b c m (j + 3)) j := by
  rw [tsY]

theorem isOpen_tsH0Domain {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsOpen (tsH0Domain b c) := by
  rw [tsH0Domain_def]
  have hcont : ContinuousOn
      (fun z ↦ tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ))
      (tsShrunkPacMan b c) :=
    (differentiableOn_tsS_invSingulant hb hc).continuousOn.div_const _
  exact hcont.isOpen_inter_preimage (isOpen_tsShrunkPacMan hb hc) Complex.isOpen_slitPlane

theorem zero_mem_tsH0Domain {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (0 : ℂ) ∈ tsH0Domain b c := by
  rw [tsH0Domain_def]
  refine ⟨zero_mem_tsShrunkPacMan hb hc, ?_⟩
  rw [tsInvSingulant_zero hb hc]
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hS0, div_self hbc]
  exact Complex.one_mem_slitPlane

theorem conj_mem_tsH0Domain {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ tsH0Domain b c) :
    starRingEnd ℂ z ∈ tsH0Domain b c := by
  rw [tsH0Domain_def] at hz ⊢
  refine ⟨conj_mem_tsShrunkPacMan hz.1, ?_⟩
  have hcz_big := tsShrunkPacMan_subset hb hc hz.1
  have hconj_q : tsS b c (tsInvSingulant b c (starRingEnd ℂ z)) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) := by
    rw [tsInvSingulant_conj hb hc hcz_big, tsS_def, tsS_def]
    simp
  rw [hconj_q, Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.mp hz.2 with hre | him
  · exact Or.inl (by rw [Complex.conj_re]; exact hre)
  · exact Or.inr (by rw [Complex.conj_im]; exact neg_ne_zero.mpr him)

theorem tsH0_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : tsH0 b c 0 = 1 := by
  rw [tsH0_def, tsInvSingulant_zero hb hc]
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hS0, div_self hbc, Complex.log_one, mul_zero, Complex.exp_zero]

theorem tsH0_ne_zero (b c : ℝ) (z : ℂ) : tsH0 b c z ≠ 0 := by
  rw [tsH0_def]; exact Complex.exp_ne_zero _

theorem hasDerivAt_tsH0 {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsH0Domain b c) :
    HasDerivAt (tsH0 b c)
      (-(((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
          tsS b c (tsInvSingulant b c z) ^ 2) * tsH0 b c z) z := by
  rw [tsH0Domain_def] at hz
  have hz_big := tsShrunkPacMan_subset hb hc hz.1
  have hdX := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hz_big).2
  have hS_ne := tsS_invSingulant_ne_zero hb hc hz.1
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hdS : HasDerivAt (fun w ↦ tsS b c (tsInvSingulant b c w) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ))
      ((2 * ((c : ℂ) + tsInvSingulant b c z) *
        (-tsD b c (tsInvSingulant b c z) / tsS b c (tsInvSingulant b c z))) /
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) z := by
    have hfun : (fun w ↦ tsS b c (tsInvSingulant b c w) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) =
        fun w ↦ ((b : ℂ) ^ 2 + ((c : ℂ) + tsInvSingulant b c w) ^ 2) /
          ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      ext w; rw [tsS_def]
    rw [hfun]
    have h1 := (hdX.const_add (c : ℂ)).pow 2
    exact ((h1.const_add ((b : ℂ) ^ 2)).div_const _).congr_deriv (by ring)
  have hd_log := ((Complex.hasDerivAt_log hz.2).comp z hdS).const_mul (1 / 2 : ℂ)
  have hd_exp := (Complex.hasDerivAt_exp _).comp z hd_log
  have hfun_H0 : (Complex.exp ∘ fun y ↦ (1 / 2 : ℂ) *
      (Complex.log ∘ fun w ↦ tsS b c (tsInvSingulant b c w) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) y) =
      tsH0 b c := by
    ext w; simp [tsH0_def]
  rw [hfun_H0] at hd_exp
  refine hd_exp.congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [← tsH0_def]
  field_simp [hS_ne, hbc]

theorem differentiableOn_tsH0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsH0 b c) (tsH0Domain b c) :=
  fun _ hz ↦ (hasDerivAt_tsH0 hb hc hz).differentiableAt.differentiableWithinAt

theorem analyticAt_tsH0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    AnalyticAt ℂ (tsH0 b c) 0 :=
  (differentiableOn_tsH0 hb hc).analyticAt
    ((isOpen_tsH0Domain hb hc).mem_nhds (zero_mem_tsH0Domain hb hc))

theorem tsH0_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsH0Domain b c) :
    tsH0 b c (starRingEnd ℂ z) = starRingEnd ℂ (tsH0 b c z) := by
  have hz_dom := hz
  rw [tsH0Domain_def] at hz_dom
  have hcz_big := tsShrunkPacMan_subset hb hc hz_dom.1
  have hconj_q : tsS b c (tsInvSingulant b c (starRingEnd ℂ z)) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)) := by
    rw [tsInvSingulant_conj hb hc hcz_big, tsS_def, tsS_def]
    simp
  have harg_ne : (tsS b c (tsInvSingulant b c z) / ((b ^ 2 + c ^ 2 : ℝ) : ℂ)).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi hz_dom.2
  rw [tsH0_def, tsH0_def, hconj_q, Complex.log_conj _ harg_ne, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_one, map_ofNat]

theorem differentiableOn_tsUTrunc {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m J : ℕ) :
    DifferentiableOn ℂ (tsUTrunc b c m J) (tsH0Domain b c) := by
  rw [funext (tsUTrunc_def b c m J)]
  have hX : DifferentiableOn ℂ (tsInvSingulant b c) (tsH0Domain b c) :=
    (differentiableOn_tsInvSingulant hb hc).mono fun z hz ↦
      tsShrunkPacMan_subset hb hc (by rw [tsH0Domain_def] at hz; exact hz.1)
  have hphi : DifferentiableOn ℂ (fun z ↦ tsPhiTrunc b c m J (tsInvSingulant b c z))
      (tsH0Domain b c) :=
    (differentiable_tsPhiTrunc b c m J).comp_differentiableOn hX
  exact hphi.div (differentiableOn_tsH0 hb hc) fun z _ ↦ tsH0_ne_zero b c z

theorem analyticAt_tsUTrunc {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m J : ℕ) :
    AnalyticAt ℂ (tsUTrunc b c m J) 0 :=
  (differentiableOn_tsUTrunc hb hc m J).analyticAt
    ((isOpen_tsH0Domain hb hc).mem_nhds (zero_mem_tsH0Domain hb hc))

theorem differentiableOn_tsYTrunc {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m J : ℕ) :
    DifferentiableOn ℂ (tsYTrunc b c m J) (tsH0Domain b c) := by
  rw [funext (tsYTrunc_def b c m J)]
  refine (differentiableOn_tsP2 b c _).mul fun z hz ↦ ?_
  have han : AnalyticAt ℂ (tsUTrunc b c m J) z :=
    (differentiableOn_tsUTrunc hb hc m J).analyticAt ((isOpen_tsH0Domain hb hc).mem_nhds hz)
  exact han.deriv.differentiableAt.differentiableWithinAt

theorem analyticAt_tsYTrunc {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m J : ℕ) :
    AnalyticAt ℂ (tsYTrunc b c m J) 0 :=
  (differentiableOn_tsYTrunc hb hc m J).analyticAt
    ((isOpen_tsH0Domain hb hc).mem_nhds (zero_mem_tsH0Domain hb hc))

theorem tsUTrunc_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (m J : ℕ)
    (hz : z ∈ tsH0Domain b c) :
    tsUTrunc b c m J (starRingEnd ℂ z) = starRingEnd ℂ (tsUTrunc b c m J z) := by
  have hz_dom := hz; rw [tsH0Domain_def] at hz_dom
  have hcz_big := tsShrunkPacMan_subset hb hc hz_dom.1
  rw [tsUTrunc_def, tsUTrunc_def, tsH0_conj hb hc hz, tsInvSingulant_conj hb hc hcz_big,
    tsPhiTrunc_def, tsPhiTrunc_def, map_div₀]
  congr 1
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-! ### Stabilization, reality, `m = 0` exact solution, and `U`/`Y`/`ω` identities -/

theorem tsTaylorCoeff_tsUTrunc_eq_tsU {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) {j N : ℕ} (hj : j ≤ N) :
    tsTaylorCoeff (tsUTrunc b c m N) j = tsU b c m j := by
  have hstep : ∀ K : ℕ, j ≤ K →
      tsTaylorCoeff (tsUTrunc b c m (K + 1)) j = tsTaylorCoeff (tsUTrunc b c m K) j := by
    intro K hK
    set q : ℂ → ℂ := fun z ↦
      (tsCoeff b c (m + (K + 1)) (K + 1) : ℂ) * tsXoZ b c z ^ (K + 1) / tsH0 b c z
    have hq_an : AnalyticAt ℂ q 0 := by
      have hXoZ_an : AnalyticAt ℂ (tsXoZ b c) 0 :=
        (differentiableOn_tsXoZ hb hc).analyticAt
          ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
      exact (analyticAt_const.mul (hXoZ_an.pow (K + 1))).div
        (analyticAt_tsH0 hb hc) (tsH0_ne_zero b c 0)
    have hdiff : ∀ z : ℂ, tsUTrunc b c m (K + 1) z = tsUTrunc b c m K z + z ^ (K + 1) * q z := by
      intro z
      rw [tsUTrunc_def, tsUTrunc_def, tsPhiTrunc_def, tsPhiTrunc_def,
        Finset.sum_range_succ (n := K + 1), add_div]
      congr 1
      dsimp only [q]
      rw [← mul_tsXoZ_eq hb hc z, mul_pow]
      ring
    have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
    have hzp_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (K + 1)) 0 := hid_an.pow (K + 1)
    have hprod_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (K + 1) * q z) 0 := hzp_an.mul hq_an
    rw [funext hdiff, tsTaylorCoeff_add (analyticAt_tsUTrunc hb hc m K) hprod_an]
    have hvan : tsTaylorCoeff (fun z ↦ z ^ (K + 1) * q z) j = 0 := by
      rw [tsTaylorCoeff_mul hzp_an hq_an]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < K + 1 := by
        have := Finset.mem_range.mp hr; omega
      rw [tsTaylorCoeff_pow_vanish hid_an rfl (K + 1) r hr_lt, zero_mul]
    rw [hvan, add_zero]
  have h_from_j : ∀ d : ℕ, tsTaylorCoeff (tsUTrunc b c m (j + d)) j =
      tsTaylorCoeff (tsUTrunc b c m j) j := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.add_succ, hstep (j + d) (by omega), ih]
  rw [tsU_def, show N = j + (N - j) by omega, h_from_j (N - j), h_from_j 2]

theorem tsYTrunc_coeff_formula {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) {j N : ℕ} (hj : j + 1 ≤ N) :
    tsTaylorCoeff (tsYTrunc b c m N) j =
      ∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsP2 b c) r * (((j - r + 1 : ℕ) : ℂ) * tsU b c m (j - r + 1)) := by
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hdU_an : AnalyticAt ℂ (deriv (tsUTrunc b c m N)) 0 :=
    (analyticAt_tsUTrunc hb hc m N).deriv
  rw [funext (tsYTrunc_def b c m N), tsTaylorCoeff_mul hP2_an hdU_an]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < j + 1 := Finset.mem_range.mp hr
  rw [tsTaylorCoeff_deriv, tsTaylorCoeff_tsUTrunc_eq_tsU hb hc m (by omega)]

theorem tsTaylorCoeff_tsYTrunc_eq_tsY {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) {j N : ℕ} (hj : j + 1 ≤ N) :
    tsTaylorCoeff (tsYTrunc b c m N) j = tsY b c m j := by
  rw [tsY_def, tsYTrunc_coeff_formula hb hc m hj,
    tsYTrunc_coeff_formula hb hc m (by omega : j + 1 ≤ j + 3)]

theorem tsU_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m j : ℕ) :
    (tsU b c m j).im = 0 := by
  rw [tsU_def]
  exact tsTaylorCoeff_im_zero_of_conj (isOpen_tsH0Domain hb hc) (zero_mem_tsH0Domain hb hc)
    (fun _ hz ↦ conj_mem_tsH0Domain hb hc hz) (differentiableOn_tsUTrunc hb hc m (j + 2))
    (fun _ hz ↦ tsUTrunc_conj hb hc m (j + 2) hz) j

theorem tsY_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m j : ℕ) :
    (tsY b c m j).im = 0 := by
  rw [tsY_def, tsYTrunc_coeff_formula hb hc m (by omega : j + 1 ≤ j + 3)]
  have hP2_im : ∀ r : ℕ, (tsTaylorCoeff (tsP2 b c) r).im = 0 := fun r ↦
    tsTaylorCoeff_im_zero_of_conj isOpen_univ (Set.mem_univ 0) (fun _ _ ↦ Set.mem_univ _)
      (differentiableOn_tsP2 b c Set.univ) (fun z _ ↦ tsP2_conj b c z) r
  have hterm_im : ∀ r ∈ Finset.range (j + 1),
      (tsTaylorCoeff (tsP2 b c) r * (((j - r + 1 : ℕ) : ℂ) * tsU b c m (j - r + 1))).im = 0 := by
    intro r _
    have h1 := hP2_im r
    have h2 := tsU_im_zero hb hc m (j - r + 1)
    simp [Complex.mul_im, h1, h2]
  have him_sum : ∀ s : Finset ℕ,
      (∀ r ∈ s, (tsTaylorCoeff (tsP2 b c) r *
        (((j - r + 1 : ℕ) : ℂ) * tsU b c m (j - r + 1))).im = 0) →
      (∑ r ∈ s, tsTaylorCoeff (tsP2 b c) r *
        (((j - r + 1 : ℕ) : ℂ) * tsU b c m (j - r + 1))).im = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Complex.add_im, hs a (Finset.mem_insert_self a s),
        ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)), add_zero]
  exact him_sum _ hterm_im

theorem tsU_zero_idx {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    tsU b c m 0 = if m = 0 then 1 else 0 := by
  rw [tsU_def, tsTaylorCoeff_zero_idx, tsUTrunc_def, tsH0_zero hb hc, div_one,
    tsInvSingulant_zero hb hc, tsPhiTrunc_def]
  rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_zero]
  have htail : ∑ k ∈ Finset.range 2, (tsCoeff b c (m + (k + 1)) (k + 1) : ℂ) * (0 : ℂ) ^ (k + 1) =
      0 := Finset.sum_eq_zero fun k _ ↦ by simp
  rw [htail, zero_add]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp [hm0, tsCoeff_of_ne_zero_zero b c hm0]

/-- Chain-rule identity `S(X) Φ'_{m, N}(X) - (c + X) Φ_{m, N}(X) = -(S^2 / D) H_0 U'_{m, N}(z)`. -/
private lemma hasDerivAt_tsUTrunc_pullback {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (m N : ℕ) (hz : z ∈ tsH0Domain b c) :
    let X := tsInvSingulant b c z
    HasDerivAt (tsUTrunc b c m N)
      (-tsD b c X / (tsS b c X ^ 2 * tsH0 b c z) *
        (tsS b c X * tsPhiTruncDeriv b c m N X - ((c : ℂ) + X) * tsPhiTrunc b c m N X)) z ∧
      tsS b c X * tsPhiTruncDeriv b c m N X - ((c : ℂ) + X) * tsPhiTrunc b c m N X =
        -(tsS b c X ^ 2 / tsD b c X) * tsH0 b c z * deriv (tsUTrunc b c m N) z := by
  intro X
  have hz_dom := hz; rw [tsH0Domain_def] at hz_dom
  have hz_big := tsShrunkPacMan_subset hb hc hz_dom.1
  have hdX := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hz_big).2
  have hdPhi := (hasDerivAt_tsPhiTrunc b c m N X).comp z hdX
  have hdH0 := hasDerivAt_tsH0 hb hc hz
  have hH0_ne := tsH0_ne_zero b c z
  have hS_ne := tsS_invSingulant_ne_zero hb hc hz_dom.1
  have hD_ne : tsD b c X ≠ 0 := by
    have hge := tsMinD_le_norm_tsD hb hc hz_big
    have hpos : 0 < tsMinD b c := tsMinD_pos hb hc
    rw [← norm_pos_iff]; exact hpos.trans_le hge
  have hdU_raw := hdPhi.div hdH0 hH0_ne
  have hfun : ((tsPhiTrunc b c m N ∘ tsInvSingulant b c) / tsH0 b c) = tsUTrunc b c m N := by
    ext w; exact (tsUTrunc_def b c m N w).symm
  rw [hfun] at hdU_raw
  have hdU : HasDerivAt (tsUTrunc b c m N)
      (-tsD b c X / (tsS b c X ^ 2 * tsH0 b c z) *
        (tsS b c X * tsPhiTruncDeriv b c m N X - ((c : ℂ) + X) * tsPhiTrunc b c m N X)) z := by
    refine hdU_raw.congr_deriv ?_
    dsimp only [X, Function.comp_apply] at hS_ne hD_ne ⊢
    field_simp [hH0_ne, hS_ne]
    ring
  refine ⟨hdU, ?_⟩
  rw [hdU.deriv]
  dsimp only [X] at hS_ne hD_ne ⊢
  field_simp [hH0_ne, hS_ne, hD_ne]

theorem tsU_zero_m {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (j : ℕ) :
    tsU b c 0 j = if j = 0 then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using tsU_zero_idx hb hc 0
  · simp only [hj0, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨R₀, hR₀_diff, hode⟩ := tsPhiTrunc_zero_ode hb hc (k + 1)
    set q : ℂ → ℂ := fun z ↦
      -tsD b c (tsInvSingulant b c z) /
        (tsS b c (tsInvSingulant b c z) ^ 2 * tsH0 b c z) *
        (tsXoZ b c z ^ (k + 2) * R₀ (tsInvSingulant b c z))
    have hq_an : AnalyticAt ℂ q 0 := by
      have hU_open := isOpen_tsH0Domain hb hc
      have h0_mem := zero_mem_tsH0Domain hb hc
      have hD_d : DifferentiableOn ℂ (fun z ↦ tsD b c (tsInvSingulant b c z)) (tsH0Domain b c) :=
        (differentiableOn_tsD_invSingulant hb hc).mono fun z hz ↦
          by rw [tsH0Domain_def] at hz; exact hz.1
      have hS_d : DifferentiableOn ℂ (fun z ↦ tsS b c (tsInvSingulant b c z)) (tsH0Domain b c) :=
        (differentiableOn_tsS_invSingulant hb hc).mono fun z hz ↦
          by rw [tsH0Domain_def] at hz; exact hz.1
      have hXoZ_d : DifferentiableOn ℂ (tsXoZ b c) (tsH0Domain b c) :=
        (differentiableOn_tsXoZ hb hc).mono fun z hz ↦
          by rw [tsH0Domain_def] at hz; exact hz.1
      have hX_d : DifferentiableOn ℂ (tsInvSingulant b c) (tsH0Domain b c) :=
        (differentiableOn_tsInvSingulant hb hc).mono fun z hz ↦
          tsShrunkPacMan_subset hb hc (by rw [tsH0Domain_def] at hz; exact hz.1)
      have hq_diff : DifferentiableOn ℂ q (tsH0Domain b c) := by
        dsimp only [q]
        refine (hD_d.neg.div ((hS_d.pow 2).mul (differentiableOn_tsH0 hb hc)) fun z hz ↦ ?_).mul
          ((hXoZ_d.pow (k + 2)).mul (hR₀_diff.comp_differentiableOn hX_d))
        rw [tsH0Domain_def] at hz
        exact mul_ne_zero (pow_ne_zero 2 (tsS_invSingulant_ne_zero hb hc hz.1)) (tsH0_ne_zero b c z)
      exact hq_diff.analyticAt (hU_open.mem_nhds h0_mem)
    have hev : deriv (tsUTrunc b c 0 (k + 2)) =ᶠ[𝓝 0] fun z ↦ z ^ (k + 2) * q z := by
      filter_upwards [(isOpen_tsH0Domain hb hc).mem_nhds (zero_mem_tsH0Domain hb hc)] with z hz
      have hpow_eq : tsInvSingulant b c z ^ (k + 2) = z ^ (k + 2) * tsXoZ b c z ^ (k + 2) := by
        rw [← mul_tsXoZ_eq hb hc z, mul_pow]
      rw [(hasDerivAt_tsUTrunc_pullback hb hc 0 (k + 2) hz).1.deriv,
        hode (tsInvSingulant b c z), hpow_eq]
      dsimp only [q]; ring
    have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
    have hzp_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (k + 2)) 0 := hid_an.pow (k + 2)
    have hcoeff := (tsTaylorCoeff_deriv (tsUTrunc b c 0 (k + 2)) k).symm
    rw [tsTaylorCoeff_tsUTrunc_eq_tsU hb hc 0 (by omega : k + 1 ≤ k + 2),
      tsTaylorCoeff_congr_nhds hev, tsTaylorCoeff_mul hzp_an hq_an] at hcoeff
    have hzero : ∑ r ∈ Finset.range (k + 1),
        tsTaylorCoeff (fun z ↦ z ^ (k + 2)) r * tsTaylorCoeff q (k - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr_lt : r < k + 2 := by have := Finset.mem_range.mp hr; omega
        rw [tsTaylorCoeff_pow_vanish hid_an rfl (k + 2) r hr_lt, zero_mul]
    rw [hzero] at hcoeff
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact mul_left_cancel₀ hk1_ne (hcoeff.trans (mul_zero _).symm)

theorem tsY_zero_m {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (j : ℕ) :
    tsY b c 0 j = 0 := by
  rw [tsY_def, tsYTrunc_coeff_formula hb hc 0 (by omega : j + 1 ≤ j + 3)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [tsU_zero_m hb hc (j - r + 1)]
  simp

theorem tsU_succ_eq_conv {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * tsU b c m (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * tsY b c m (r - s) := by
  have hev : deriv (tsUTrunc b c m (r + 3)) =ᶠ[𝓝 0]
      fun z ↦ (tsP2 b c z)⁻¹ * tsYTrunc b c m (r + 3) z := by
    filter_upwards [(isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)]
      with z hz
    rw [tsYTrunc_def, inv_mul_cancel_left₀ (tsP2_ne_zero hb hc hz)]
  have hP2_inv_an : AnalyticAt ℂ (fun z ↦ (tsP2 b c z)⁻¹) 0 := by
    have hd : DifferentiableOn ℂ (fun z ↦ (tsP2 b c z)⁻¹) (tsShrunkPacMan b c) :=
      (differentiableOn_tsP2 b c _).inv fun z hz ↦ tsP2_ne_zero hb hc hz
    exact hd.analyticAt ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
  have hlhs := (tsTaylorCoeff_deriv (tsUTrunc b c m (r + 3)) r).symm
  rw [tsTaylorCoeff_tsUTrunc_eq_tsU hb hc m (by omega : r + 1 ≤ r + 3),
    tsTaylorCoeff_congr_nhds hev,
    tsTaylorCoeff_mul hP2_inv_an (analyticAt_tsYTrunc hb hc m (r + 3))] at hlhs
  rw [hlhs]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [← tsP2InvCoeff_def, tsTaylorCoeff_tsYTrunc_eq_tsY hb hc m (by omega : r - s + 1 ≤ r + 3)]

theorem tsEigenvalue_eq_neg_tsY_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    (tsEigenvalue b c (m + 1) : ℂ) = -tsY b c m 0 := by
  rw [tsY_def, tsTaylorCoeff_zero_idx, tsYTrunc_def]
  have hP2_0 : tsP2 b c 0 = 1 := by rw [tsP2_def]; simp
  have hd0 := (hasDerivAt_tsUTrunc_pullback hb hc m 3 (zero_mem_tsH0Domain hb hc)).1.deriv
  rw [hP2_0, one_mul, hd0, tsInvSingulant_zero hb hc, tsH0_zero hb hc, mul_one]
  have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hphi0 : tsPhiTrunc b c m 3 0 = 0 := by
    rw [tsPhiTrunc_def, Finset.sum_range_succ', pow_zero, mul_one, Nat.add_zero,
      tsCoeff_of_ne_zero_zero b c (by omega : m ≠ 0), Complex.ofReal_zero, add_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hphi'0 : tsPhiTruncDeriv b c m 3 0 = (tsEigenvalue b c (m + 1) : ℂ) := by
    rw [tsPhiTruncDeriv_def]
    have hsp : Finset.Icc 1 3 = insert 1 (Finset.Icc 2 3) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      ← tsEigenvalue_of_ne_zero b c (by omega : m + 1 ≠ 0)]
    have h0 : ∑ x ∈ Finset.Icc (2 : ℕ) 3,
        (x : ℂ) * (tsCoeff b c (m + x) x : ℂ) * (0 : ℂ) ^ (x - 1) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [zero_pow (by omega), mul_zero]
    rw [h0, add_zero]
  rw [hD0, hS0, hphi0, hphi'0, mul_zero, sub_zero]
  field_simp [hbc]

theorem tsEigenvalue_eq_neg_tsY_zero_re {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    tsEigenvalue b c (m + 1) = -(tsY b c m 0).re := by
  have h := congr_arg Complex.re (tsEigenvalue_eq_neg_tsY_zero hb hc hm)
  simpa using h

/-! ### Punctured-neighborhood `z`-ODE pullback and exact Taylor recurrences (`m = 1` & `m ≥ 2`) -/

private lemma eventuallyEq_zero_of_punctured {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (heq : ∀ z ∈ U, z ≠ 0 → F z = G z) :
    F =ᶠ[𝓝 0] G := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hF0 : F 0 = G 0 := by
    set seq : ℕ → ℂ := fun n ↦ (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [seq, Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hseq_eq : ∀ n : ℕ, F (seq n) = G (seq n) := by
      intro n
      have hpos : 0 < (r / 2) / ((n : ℝ) + 1) := div_pos (half_pos hr) (by positivity)
      have hle : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 :=
        div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem : seq n ∈ U := hball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hpos.le]
        linarith)
      exact heq (seq n) hmem (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hFc := (hF.differentiableAt (hU.mem_nhds h0)).continuousAt.tendsto.comp hseq_tend
    have hGc := (hG.differentiableAt (hU.mem_nhds h0)).continuousAt.tendsto.comp hseq_tend
    exact tendsto_nhds_unique (hFc.congr fun n ↦ hseq_eq n) hGc
  filter_upwards [hU.mem_nhds h0] with z hz
  rcases eq_or_ne z 0 with rfl | hne
  · exact hF0
  · exact heq z hz hne

/-- Second-order `z`-pullback identity at punctured points `z ∈ tsH0Domain b c \ {0}`. -/
private lemma second_order_z_pullback_ne_zero {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (n N : ℕ) (hz : z ∈ tsH0Domain b c) (hz_ne : z ≠ 0) :
    let X := tsInvSingulant b c z;
    -tsD b c X * tsXPhiSecond b c n N X =
      (tsS b c X * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
        (deriv (fun w ↦ w * tsYTrunc b c n N w) z +
          z * tsA1Tilde b c z * tsYTrunc b c n N z +
          tsP2 b c z * tsA0 b c z * tsUTrunc b c n N z) := by
  intro X
  have hz_dom := hz; rw [tsH0Domain_def] at hz_dom
  have hz_big := tsShrunkPacMan_subset hb hc hz_dom.1
  have hS_ne := tsS_invSingulant_ne_zero hb hc hz_dom.1
  have hD_ne : tsD b c X ≠ 0 := by
    rw [← norm_pos_iff]
    exact (tsMinD_pos hb hc).trans_le (tsMinD_le_norm_tsD hb hc hz_big)
  have hH0_ne := tsH0_ne_zero b c z
  have hP2_ne := tsP2_ne_zero hb hc hz_dom.1
  have hXoZ_ne := tsXoZ_ne_zero hb hc hz_dom.1
  have hX_eq : X = z * tsXoZ b c z := (mul_tsXoZ_eq hb hc z).symm
  have hX_ne : X ≠ 0 := hX_eq ▸ mul_ne_zero hz_ne hXoZ_ne
  have hPsi_ne : tsPsi b c z ≠ 0 := by
    rw [tsPsi_def]
    exact div_ne_zero (neg_ne_zero.mpr hD_ne) (mul_ne_zero hXoZ_ne hS_ne)
  -- Express `w ↦ w * tsPhiTruncDeriv` composed with `X(w)` on `tsH0Domain b c`
  set U := tsUTrunc b c n N
  set Y := tsYTrunc b c n N
  set K : ℂ → ℂ := fun w ↦
    -tsInvSingulant b c w * tsS b c (tsInvSingulant b c w) /
        (tsD b c (tsInvSingulant b c w) * tsP2 b c w) * Y w +
      tsInvSingulant b c w * ((c : ℂ) + tsInvSingulant b c w) /
        tsS b c (tsInvSingulant b c w) * U w
  have hev_XF : (fun w ↦ tsInvSingulant b c w * tsPhiTruncDeriv b c n N (tsInvSingulant b c w))
      =ᶠ[𝓝 z] fun w ↦ tsH0 b c w * K w := by
    filter_upwards [(isOpen_tsH0Domain hb hc).mem_nhds hz] with w hw
    have hw_dom := hw; rw [tsH0Domain_def] at hw_dom
    have hSw := tsS_invSingulant_ne_zero hb hc hw_dom.1
    have hP2w := tsP2_ne_zero hb hc hw_dom.1
    have hH0w := tsH0_ne_zero b c w
    have hDw : tsD b c (tsInvSingulant b c w) ≠ 0 := by
      rw [← norm_pos_iff]
      exact (tsMinD_pos hb hc).trans_le
        (tsMinD_le_norm_tsD hb hc (tsShrunkPacMan_subset hb hc hw_dom.1))
    have hpull := (hasDerivAt_tsUTrunc_pullback hb hc n N hw).2
    have hYw : deriv U w = Y w / tsP2 b c w := by
      dsimp only [Y, U]; rw [tsYTrunc_def]; field_simp [hP2w]
    have hPhiw : tsPhiTrunc b c n N (tsInvSingulant b c w) = tsH0 b c w * U w := by
      dsimp only [U]; rw [tsUTrunc_def, mul_div_cancel₀ _ hH0w]
    rw [hPhiw, hYw] at hpull
    dsimp only [K]
    -- Solve `hpull` linearly for `tsPhiTruncDeriv` and multiply by `tsInvSingulant`
    have hsolve : tsPhiTruncDeriv b c n N (tsInvSingulant b c w) =
        tsH0 b c w * (-tsS b c (tsInvSingulant b c w) /
          (tsD b c (tsInvSingulant b c w) * tsP2 b c w) * Y w +
          ((c : ℂ) + tsInvSingulant b c w) / tsS b c (tsInvSingulant b c w) * U w) := by
      apply mul_left_cancel₀ hSw
      field_simp [hSw, hDw, hP2w] at hpull ⊢
      linear_combination hpull
    rw [hsolve]; ring
  -- Differentiate both sides at `z`
  have hdX := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hz_big).2
  have hd_lhs := (hasDerivAt_mul_tsPhiTruncDeriv b c n N X).comp z hdX
  have hdH0 := hasDerivAt_tsH0 hb hc hz
  have hdS : HasDerivAt (fun w ↦ tsS b c (tsInvSingulant b c w))
      (2 * ((c : ℂ) + X) * (-tsD b c X / tsS b c X)) z := by
    have hfun : (fun w ↦ tsS b c (tsInvSingulant b c w)) =
        fun w ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsInvSingulant b c w) ^ 2 := by
      ext w; rw [tsS_def]
    rw [hfun]
    exact (((hdX.const_add (c : ℂ)).pow 2).const_add ((b : ℂ) ^ 2)).congr_deriv (by dsimp [X]; ring)
  have hdD : HasDerivAt (fun w ↦ tsD b c (tsInvSingulant b c w))
      ((c : ℂ) * (-tsD b c X / tsS b c X)) z := by
    have hfun : (fun w ↦ tsD b c (tsInvSingulant b c w)) =
        fun w ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsInvSingulant b c w) := by
      ext w; rw [tsD_def]
    rw [hfun]
    exact (((hdX.const_add (c : ℂ)).const_mul (c : ℂ)).const_add ((b : ℂ) ^ 2)).congr_deriv
      (by dsimp [X])
  set Q_pole : ℂ := 1 / (tsSingulant₀ b c - z) + 1 / (starRingEnd ℂ (tsSingulant₀ b c) - z)
  have hdP2 : HasDerivAt (tsP2 b c) (-Q_pole * tsP2 b c z) z := by
    have hχ : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
    have hχb : starRingEnd ℂ (tsSingulant₀ b c) ≠ 0 := star_ne_zero.mpr hχ
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz_dom.1
    have hfun : tsP2 b c = fun w ↦
        (1 - w * (tsSingulant₀ b c)⁻¹) * (1 - w * (starRingEnd ℂ (tsSingulant₀ b c))⁻¹) := by
      ext w; simp [tsP2_def, div_eq_mul_inv]
    have hd_raw : HasDerivAt
        (fun w ↦ (1 - w * (tsSingulant₀ b c)⁻¹) *
          (1 - w * (starRingEnd ℂ (tsSingulant₀ b c))⁻¹))
        ((0 - 1 * (tsSingulant₀ b c)⁻¹) * (1 - z * (starRingEnd ℂ (tsSingulant₀ b c))⁻¹) +
          (1 - z * (tsSingulant₀ b c)⁻¹) * (0 - 1 * (starRingEnd ℂ (tsSingulant₀ b c))⁻¹)) z :=
      (((hasDerivAt_const z (1 : ℂ)).sub
        ((hasDerivAt_id' z).mul_const _)).mul
        ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id' z).mul_const _)))
    rw [← hfun] at hd_raw
    refine hd_raw.congr_deriv ?_
    dsimp only [Q_pole]
    rw [tsP2_def]
    field_simp [hχ, hχb, hd1_ne, hd2_ne]
    ring
  have hdU_z : HasDerivAt U (Y z / tsP2 b c z) z := by
    have han := (differentiableOn_tsUTrunc hb hc n N).analyticAt
      ((isOpen_tsH0Domain hb hc).mem_nhds hz)
    refine han.differentiableAt.hasDerivAt.congr_deriv ?_
    dsimp only [Y, U]; rw [tsYTrunc_def]; field_simp [hP2_ne]
  have hdY_z : HasDerivAt Y (deriv Y z) z :=
    ((differentiableOn_tsYTrunc hb hc n N).analyticAt
      ((isOpen_tsH0Domain hb hc).mem_nhds hz)).differentiableAt.hasDerivAt
  have hd_wY : deriv (fun w ↦ w * Y w) z = Y z + z * deriv Y z := by
    have hd := (hasDerivAt_id' z).mul hdY_z
    have hfun : (fun w : ℂ ↦ w) * Y = fun w ↦ w * Y w := rfl
    rw [hfun] at hd
    simpa [one_mul] using hd.deriv
  have hdK1 := ((hdX.neg.mul hdS).div (hdD.mul hdP2) (mul_ne_zero hD_ne hP2_ne)).mul hdY_z
  have hdK2 := ((hdX.mul (hdX.const_add (c : ℂ))).div hdS hS_ne).mul hdU_z
  have hdK := hdK1.add hdK2
  have hd_rhs_raw := hdH0.mul hdK
  have hfun_HK : tsH0 b c *
      ((-tsInvSingulant b c * fun w ↦ tsS b c (tsInvSingulant b c w)) /
        ((fun w ↦ tsD b c (tsInvSingulant b c w)) * tsP2 b c) * Y +
      ((tsInvSingulant b c * fun x ↦ (c : ℂ) + tsInvSingulant b c x) /
        fun w ↦ tsS b c (tsInvSingulant b c w)) * U) =
      fun w ↦ tsH0 b c w * K w := by
    ext w
    dsimp only [K, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply]
  rw [hfun_HK] at hd_rhs_raw
  have hderiv_eq := (hd_lhs.congr_of_eventuallyEq hev_XF.symm).unique hd_rhs_raw
  -- Multiply `hderiv_eq` by `tsS b c X` and verify rational algebraic equality!
  have hXoZ_val : tsXoZ b c z = X / z := by rw [hX_eq, mul_div_cancel_left₀ _ hz_ne]
  have hPsi_val : tsPsi b c z = -z * tsD b c X / (X * tsS b c X) := by
    have hS_ne' : tsS b c (z * tsXoZ b c z) ≠ 0 := by rwa [mul_tsXoZ_eq hb hc z]
    rw [tsPsi_def]
    dsimp only [X]
    rw [← mul_tsXoZ_eq hb hc z,
      div_eq_div_iff (mul_ne_zero hXoZ_ne hS_ne')
        (mul_ne_zero (mul_ne_zero hz_ne hXoZ_ne) hS_ne')]
    ring
  have hdslope_Psi : dslope (tsPsi b c) 0 z =
      (-z * tsD b c X / (X * tsS b c X) - 1) / z := by
    rw [dslope_of_ne _ hz_ne, slope_def_field, tsPsi_zero hb hc, sub_zero, hPsi_val]
  have hA1T_val : tsA1Tilde b c z =
      (-z * tsD b c X / (X * tsS b c X) - 1) / z -
        (4 * ((c : ℂ) + X) * tsD b c X - (c : ℂ) * tsS b c X) / tsS b c X ^ 2 + Q_pole := by
    rw [tsA1Tilde_def, tsA1_def, hdslope_Psi]
    dsimp only [Q_pole, X]; ring
  have hA0_val : tsA0 b c z =
      z * tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) /
        (X * tsS b c X ^ 4) := by
    rw [tsA0_def, hXoZ_val]
    dsimp only [X]; field_simp [hz_ne, hX_ne, hS_ne]
  have hmul_S : -tsD b c (tsInvSingulant b c z) * tsXPhiSecond b c n N (tsInvSingulant b c z) =
      tsS b c (tsInvSingulant b c z) *
        (tsXPhiSecond b c n N (tsInvSingulant b c z) *
          (-tsD b c (tsInvSingulant b c z) / tsS b c (tsInvSingulant b c z))) := by
    field_simp [hS_ne]
  dsimp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, X] at hderiv_eq hPsi_val
  dsimp only [X] at hA1T_val hA0_val hD_ne hX_ne ⊢
  change -tsD b c (tsInvSingulant b c z) * tsXPhiSecond b c n N (tsInvSingulant b c z) =
    (tsS b c (tsInvSingulant b c z) * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
      (deriv (fun w ↦ w * Y w) z + z * tsA1Tilde b c z * Y z + tsP2 b c z * tsA0 b c z * U z)
  rw [hmul_S, hderiv_eq, hd_wY, hA1T_val, hA0_val, hPsi_val]
  have hS_def_X : tsS b c (tsInvSingulant b c z) =
      (b : ℂ) ^ 2 + ((c : ℂ) + tsInvSingulant b c z) ^ 2 := tsS_def b c _
  have hD_def_X : tsD b c (tsInvSingulant b c z) =
      (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsInvSingulant b c z) := tsD_def b c _
  generalize tsP2 b c z = P2v at hP2_ne ⊢
  generalize tsH0 b c z = H0v, Y z = Yv, deriv Y z = dYv, U z = Uv, Q_pole = Qv
  generalize tsInvSingulant b c z = Xv at hX_ne hS_ne hD_ne hS_def_X hD_def_X ⊢
  generalize tsS b c Xv = Sv at hS_ne hS_def_X ⊢
  generalize tsD b c Xv = Dv at hD_ne hD_def_X ⊢
  field_simp [hz_ne, hX_ne, hS_ne, hD_ne, hP2_ne]
  rw [hS_def_X, hD_def_X]
  ring

/-- Complete `z`-plane ODE modulo `z ^ N` (`N = J + 2`) on a neighborhood of `0` for `m ≥ 1`. -/
private lemma tsYTrunc_pos_ode_nhds {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (J : ℕ) :
    ∃ R_z : ℂ → ℂ, AnalyticAt ℂ R_z 0 ∧
      (fun z ↦ z * tsYTrunc b c m (J + 2) z) =ᶠ[𝓝 0]
        fun z ↦ deriv (fun w ↦ w * tsYTrunc b c (m - 1) (J + 2) w) z +
          z * tsA1Tilde b c z * tsYTrunc b c (m - 1) (J + 2) z +
          tsP2 b c z * tsA0 b c z * tsUTrunc b c (m - 1) (J + 2) z +
          tsP2 b c z * tsPsi b c z *
            (∑ k ∈ Finset.Icc 1 m,
              (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) (J + 2) z) +
          z ^ (J + 2) * R_z z := by
  obtain ⟨R_m, hRm_diff, hode_X⟩ := tsPhiTrunc_pos_ode hb hc hm J
  set N := J + 2
  set R_z : ℂ → ℂ := fun z ↦
    (tsP2 b c z * tsPsi b c z / (tsS b c (tsInvSingulant b c z) * tsH0 b c z)) *
      (tsXoZ b c z ^ N * R_m (tsInvSingulant b c z))
  have hU_open := isOpen_tsH0Domain hb hc
  have h0_mem := zero_mem_tsH0Domain hb hc
  have hsub_pac : ∀ z ∈ tsH0Domain b c, z ∈ tsShrunkPacMan b c := by
    intro z hz; rw [tsH0Domain_def] at hz; exact hz.1
  have hR_diff : DifferentiableOn ℂ R_z (tsH0Domain b c) := by
    dsimp only [R_z]
    have hS_d := (differentiableOn_tsS_invSingulant hb hc).mono hsub_pac
    have hPsi_d := (differentiableOn_tsPsi hb hc).mono hsub_pac
    have hXoZ_d := (differentiableOn_tsXoZ hb hc).mono hsub_pac
    have hX_d : DifferentiableOn ℂ (tsInvSingulant b c) (tsH0Domain b c) :=
      (differentiableOn_tsInvSingulant hb hc).mono fun z hz ↦
        tsShrunkPacMan_subset hb hc (hsub_pac z hz)
    refine (((differentiableOn_tsP2 b c _).mul hPsi_d).div
      (hS_d.mul (differentiableOn_tsH0 hb hc)) fun z hz ↦
        mul_ne_zero (tsS_invSingulant_ne_zero hb hc (hsub_pac z hz))
          (tsH0_ne_zero b c z)).mul
      ((hXoZ_d.pow N).mul (hRm_diff.comp_differentiableOn hX_d))
  refine ⟨R_z, hR_diff.analyticAt (hU_open.mem_nhds h0_mem), ?_⟩
  -- Apply `eventuallyEq_zero_of_punctured` on `tsH0Domain b c`
  have hF_diff : DifferentiableOn ℂ (fun z ↦ z * tsYTrunc b c m N z) (tsH0Domain b c) :=
    differentiableOn_id.mul (differentiableOn_tsYTrunc hb hc m N)
  have hG_diff : DifferentiableOn ℂ
      (fun z ↦ deriv (fun w ↦ w * tsYTrunc b c (m - 1) N w) z +
        z * tsA1Tilde b c z * tsYTrunc b c (m - 1) N z +
        tsP2 b c z * tsA0 b c z * tsUTrunc b c (m - 1) N z +
        tsP2 b c z * tsPsi b c z *
          (∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) N z) +
        z ^ N * R_z z) (tsH0Domain b c) := by
    have hwY_d : DifferentiableOn ℂ (fun z ↦ deriv (fun w ↦ w * tsYTrunc b c (m - 1) N w) z)
        (tsH0Domain b c) := by
      intro z hz
      have han : AnalyticAt ℂ (fun w ↦ w * tsYTrunc b c (m - 1) N w) z :=
        analyticAt_id.mul ((differentiableOn_tsYTrunc hb hc (m - 1) N).analyticAt
          (hU_open.mem_nhds hz))
      exact han.deriv.differentiableAt.differentiableWithinAt
    have hA1T_d := (differentiableOn_tsA1Tilde hb hc).mono hsub_pac
    have hA0_d := (differentiableOn_tsA0 hb hc).mono hsub_pac
    have hPsi_d := (differentiableOn_tsPsi hb hc).mono hsub_pac
    have hsum_d : DifferentiableOn ℂ
        (fun z ↦ ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) N z)
        (tsH0Domain b c) := by
      intro z hz
      exact DifferentiableWithinAt.fun_sum fun k _ ↦
        ((differentiableOn_tsUTrunc hb hc (m - k) N z hz).const_mul _)
    exact ((((hwY_d.add
      ((differentiableOn_id.mul hA1T_d).mul (differentiableOn_tsYTrunc hb hc (m - 1) N))).add
      (((differentiableOn_tsP2 b c _).mul hA0_d).mul
        (differentiableOn_tsUTrunc hb hc (m - 1) N))).add
      (((differentiableOn_tsP2 b c _).mul hPsi_d).mul hsum_d)).add
      ((differentiableOn_id.pow N).mul hR_diff))
  refine eventuallyEq_zero_of_punctured hU_open h0_mem hF_diff hG_diff fun z hz hz_ne ↦ ?_
  set X := tsInvSingulant b c z
  have hz_pac := hsub_pac z hz
  have hz_big := tsShrunkPacMan_subset hb hc hz_pac
  have hS_ne := tsS_invSingulant_ne_zero hb hc hz_pac
  have hD_ne : tsD b c X ≠ 0 := by
    rw [← norm_pos_iff]
    exact (tsMinD_pos hb hc).trans_le (tsMinD_le_norm_tsD hb hc hz_big)
  have hH0_ne := tsH0_ne_zero b c z
  have hP2_ne := tsP2_ne_zero hb hc hz_pac
  have hXoZ_ne := tsXoZ_ne_zero hb hc hz_pac
  have hX_eq : X = z * tsXoZ b c z := (mul_tsXoZ_eq hb hc z).symm
  have hX_ne : X ≠ 0 := hX_eq ▸ mul_ne_zero hz_ne hXoZ_ne
  have hPsi_ne : tsPsi b c z ≠ 0 := by
    rw [tsPsi_def]; exact div_ne_zero (neg_ne_zero.mpr hD_ne) (mul_ne_zero hXoZ_ne hS_ne)
  -- LHS of `hode_X` in `z`:
  have hlhs_z : X * (tsS b c X * tsPhiTruncDeriv b c m N X - ((c : ℂ) + X) * tsPhiTrunc b c m N X) =
      (tsS b c X * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) * (z * tsYTrunc b c m N z) := by
    have hp := (hasDerivAt_tsUTrunc_pullback hb hc m N hz).2
    have hY_eq : deriv (tsUTrunc b c m N) z = tsYTrunc b c m N z / tsP2 b c z := by
      rw [tsYTrunc_def]; field_simp [hP2_ne]
    have hPsi_eq : tsPsi b c z = -z * tsD b c X / (X * tsS b c X) := by
      have hS_ne' : tsS b c (z * tsXoZ b c z) ≠ 0 := by rwa [mul_tsXoZ_eq hb hc z]
      rw [tsPsi_def]
      dsimp only [X]
      rw [← mul_tsXoZ_eq hb hc z,
        div_eq_div_iff (mul_ne_zero hXoZ_ne hS_ne')
          (mul_ne_zero (mul_ne_zero hz_ne hXoZ_ne) hS_ne')]
      ring
    dsimp only [X] at hp hPsi_eq hX_ne hS_ne hD_ne ⊢
    rw [hp, hY_eq, hPsi_eq]
    field_simp [hz_ne, hX_ne, hS_ne, hD_ne, hP2_ne]
  have hsec_z := second_order_z_pullback_ne_zero hb hc (m - 1) N hz hz_ne
  have hsum_z : tsS b c X * (∑ k ∈ Finset.Icc 1 m,
      (tsEigenvalue b c k : ℂ) * tsPhiTrunc b c (m - k) N X) =
      tsS b c X * tsH0 b c z * (∑ k ∈ Finset.Icc 1 m,
        (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) N z) := by
    rw [mul_assoc (tsS b c X) (tsH0 b c z), Finset.mul_sum (s := Finset.Icc 1 m) (a := tsH0 b c z)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [X]; rw [tsUTrunc_def]; field_simp [hH0_ne]
  have hrem_z : X ^ N * R_m X =
      (tsS b c X * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) * (z ^ N * R_z z) := by
    have hpow_eq : X ^ N = z ^ N * tsXoZ b c z ^ N := by
      dsimp only [X]; rw [← mul_tsXoZ_eq hb hc z, mul_pow]
    rw [hpow_eq]
    dsimp only [R_z, X]
    field_simp [hS_ne, hH0_ne, hP2_ne, hPsi_ne]
  have hode_at_X := hode_X X
  dsimp only [N] at hlhs_z hsec_z hsum_z hrem_z ⊢
  rw [hlhs_z, hsec_z, hsum_z, hrem_z] at hode_at_X
  -- Cancel the nonzero factor `tsS * tsH0 / (tsP2 * tsPsi)`!
  have hfac_ne : tsS b c X * tsH0 b c z / (tsP2 b c z * tsPsi b c z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hS_ne hH0_ne) (mul_ne_zero hP2_ne hPsi_ne)
  apply mul_left_cancel₀ hfac_ne
  dsimp only [X] at hode_at_X ⊢
  calc
    (tsS b c (tsInvSingulant b c z) * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
        (z * tsYTrunc b c m (J + 2) z)
      = (tsS b c (tsInvSingulant b c z) * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
          (deriv (fun w ↦ w * tsYTrunc b c (m - 1) (J + 2) w) z +
            z * tsA1Tilde b c z * tsYTrunc b c (m - 1) (J + 2) z +
            tsP2 b c z * tsA0 b c z * tsUTrunc b c (m - 1) (J + 2) z) +
        tsS b c (tsInvSingulant b c z) * tsH0 b c z *
          (∑ k ∈ Finset.Icc 1 m,
            (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) (J + 2) z) +
        (tsS b c (tsInvSingulant b c z) * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
          (z ^ (J + 2) * R_z z) := hode_at_X
    _ = (tsS b c (tsInvSingulant b c z) * tsH0 b c z / (tsP2 b c z * tsPsi b c z)) *
          (deriv (fun w ↦ w * tsYTrunc b c (m - 1) (J + 2) w) z +
            z * tsA1Tilde b c z * tsYTrunc b c (m - 1) (J + 2) z +
            tsP2 b c z * tsA0 b c z * tsUTrunc b c (m - 1) (J + 2) z +
            tsP2 b c z * tsPsi b c z *
              (∑ k ∈ Finset.Icc 1 m,
                (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) (J + 2) z) +
            z ^ (J + 2) * R_z z) := by
          field_simp [hP2_ne, hPsi_ne]


/-- General `[z^M]` Taylor coefficient extraction from `tsYTrunc_pos_ode_nhds` (`N = M + 2`). -/
private lemma tsYTrunc_pos_ode_coeff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (M : ℕ) :
    tsTaylorCoeff (fun z ↦ z * tsYTrunc b c m (M + 2) z) M =
      ((M + 1 : ℕ) : ℂ) * tsY b c (m - 1) M +
        tsTaylorCoeff (fun z ↦ z * (tsA1Tilde b c z * tsYTrunc b c (m - 1) (M + 2) z)) M +
        (∑ r ∈ Finset.range (M + 1), tsA0Coeff b c r * tsU b c (m - 1) (M - r)) +
        ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (M + 1), tsPCoeff b c r * tsU b c (m - k) (M - r) := by
  obtain ⟨R_z, hRz_an, hev⟩ := tsYTrunc_pos_ode_nhds hb hc hm M
  set N := M + 2
  have hpac_nhds := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac_nhds
  have hA0_an : AnalyticAt ℂ (tsA0 b c) 0 :=
    (differentiableOn_tsA0 hb hc).analyticAt hpac_nhds
  have hPsi_an : AnalyticAt ℂ (tsPsi b c) 0 :=
    (differentiableOn_tsPsi hb hc).analyticAt hpac_nhds
  have hPA0_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsA0 b c z) 0 := hP2_an.mul hA0_an
  have hPPsi_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsPsi b c z) 0 := hP2_an.mul hPsi_an
  have hY_an : AnalyticAt ℂ (tsYTrunc b c (m - 1) N) 0 := analyticAt_tsYTrunc hb hc (m - 1) N
  have hU_an : AnalyticAt ℂ (tsUTrunc b c (m - 1) N) 0 := analyticAt_tsUTrunc hb hc (m - 1) N
  have hwY_an : AnalyticAt ℂ (fun w ↦ w * tsYTrunc b c (m - 1) N w) 0 := hid_an.mul hY_an
  set T₁ : ℂ → ℂ := fun z ↦ deriv (fun w ↦ w * tsYTrunc b c (m - 1) N w) z
  set T₂ : ℂ → ℂ := fun z ↦ z * (tsA1Tilde b c z * tsYTrunc b c (m - 1) N z)
  set T₃ : ℂ → ℂ := fun z ↦ (tsP2 b c z * tsA0 b c z) * tsUTrunc b c (m - 1) N z
  set S_eig : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) N z
  set T₄ : ℂ → ℂ := fun z ↦ (tsP2 b c z * tsPsi b c z) * S_eig z
  set T₅ : ℂ → ℂ := fun z ↦ z ^ N * R_z z
  have hT₁_an : AnalyticAt ℂ T₁ 0 := hwY_an.deriv
  have hT₂_an : AnalyticAt ℂ T₂ 0 := hid_an.mul (hA1T_an.mul hY_an)
  have hT₃_an : AnalyticAt ℂ T₃ 0 := hPA0_an.mul hU_an
  have hSeig_an : AnalyticAt ℂ S_eig 0 := by
    dsimp only [S_eig]
    have hd : DifferentiableOn ℂ
        (fun z ↦ ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * tsUTrunc b c (m - k) N z)
        (tsH0Domain b c) := fun z hz ↦
      DifferentiableWithinAt.fun_sum fun k _ ↦
        (differentiableOn_tsUTrunc hb hc (m - k) N z hz).const_mul _
    exact hd.analyticAt ((isOpen_tsH0Domain hb hc).mem_nhds (zero_mem_tsH0Domain hb hc))
  have hT₄_an : AnalyticAt ℂ T₄ 0 := hPPsi_an.mul hSeig_an
  have hzp_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ N) 0 := hid_an.pow N
  have hT₅_an : AnalyticAt ℂ T₅ 0 := hzp_an.mul hRz_an
  have hev' : (fun z ↦ z * tsYTrunc b c m N z) =ᶠ[𝓝 0]
      fun z ↦ (((T₁ z + T₂ z) + T₃ z) + T₄ z) + T₅ z := by
    filter_upwards [hev] with z hz
    dsimp only [T₁, T₂, T₃, T₄, T₅, S_eig, N] at hz ⊢
    linear_combination hz
  have h12_an : AnalyticAt ℂ (fun z ↦ T₁ z + T₂ z) 0 := hT₁_an.add hT₂_an
  have h123_an : AnalyticAt ℂ (fun z ↦ (T₁ z + T₂ z) + T₃ z) 0 := h12_an.add hT₃_an
  have h1234_an : AnalyticAt ℂ (fun z ↦ ((T₁ z + T₂ z) + T₃ z) + T₄ z) 0 := h123_an.add hT₄_an
  rw [tsTaylorCoeff_congr_nhds hev',
    tsTaylorCoeff_add h1234_an hT₅_an,
    tsTaylorCoeff_add h123_an hT₄_an,
    tsTaylorCoeff_add h12_an hT₃_an,
    tsTaylorCoeff_add hT₁_an hT₂_an]
  have hc1 : tsTaylorCoeff T₁ M = ((M + 1 : ℕ) : ℂ) * tsY b c (m - 1) M := by
    dsimp only [T₁]
    rw [tsTaylorCoeff_deriv, tsTaylorCoeff_mul_id hY_an M,
      tsTaylorCoeff_tsYTrunc_eq_tsY hb hc (m - 1) (by omega : M + 1 ≤ N)]
  have hc3 : tsTaylorCoeff T₃ M =
      ∑ r ∈ Finset.range (M + 1), tsA0Coeff b c r * tsU b c (m - 1) (M - r) := by
    dsimp only [T₃]
    rw [tsTaylorCoeff_mul hPA0_an hU_an M]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < M + 1 := Finset.mem_range.mp hr
    rw [← tsA0Coeff_def, tsTaylorCoeff_tsUTrunc_eq_tsU hb hc (m - 1) (by omega : M - r ≤ N)]
  have hc4 : tsTaylorCoeff T₄ M =
      ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (M + 1), tsPCoeff b c r * tsU b c (m - k) (M - r) := by
    have hT₄_sum : T₄ = fun z ↦ ∑ k ∈ Finset.Icc 1 m,
        (tsEigenvalue b c k : ℂ) * ((tsP2 b c z * tsPsi b c z) * tsUTrunc b c (m - k) N z) := by
      ext z; dsimp only [T₄, S_eig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm_an : ∀ k ∈ Finset.Icc 1 m, AnalyticAt ℂ
        (fun z ↦ (tsEigenvalue b c k : ℂ) *
          ((tsP2 b c z * tsPsi b c z) * tsUTrunc b c (m - k) N z)) 0 :=
      fun k _ ↦ analyticAt_const.mul (hPPsi_an.mul (analyticAt_tsUTrunc hb hc (m - k) N))
    rw [hT₄_sum, tsTaylorCoeff_finset_sum _ _ hterm_an M]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_in : AnalyticAt ℂ
        (fun z ↦ (tsP2 b c z * tsPsi b c z) * tsUTrunc b c (m - k) N z) 0 :=
      hPPsi_an.mul (analyticAt_tsUTrunc hb hc (m - k) N)
    rw [tsTaylorCoeff_const_mul _ hk_in M,
      tsTaylorCoeff_mul hPPsi_an (analyticAt_tsUTrunc hb hc (m - k) N) M]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < M + 1 := Finset.mem_range.mp hr
    rw [← tsPCoeff_def, tsTaylorCoeff_tsUTrunc_eq_tsU hb hc (m - k) (by omega : M - r ≤ N)]
  have hc5 : tsTaylorCoeff T₅ M = 0 := by
    dsimp only [T₅]
    rw [tsTaylorCoeff_mul hzp_an hRz_an M]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < N := by have := Finset.mem_range.mp hr; omega
    rw [tsTaylorCoeff_pow_vanish hid_an rfl N r hr_lt, zero_mul]
  rw [hc1, hc3, hc4, hc5, add_zero]

/-- Leading perturbation shift `ω_1 = -a_{0, 0}` (`(tsEigenvalue b c 1 : ℂ) = -tsA0Coeff b c 0`). -/
theorem tsEigenvalue_one_eq_neg_tsA0Coeff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (tsEigenvalue b c 1 : ℂ) = -tsA0Coeff b c 0 := by
  have h0 := tsYTrunc_pos_ode_coeff hb hc le_rfl 0
  have hlhs : tsTaylorCoeff (fun z ↦ z * tsYTrunc b c 1 2 z) 0 = 0 := by
    rw [tsTaylorCoeff_zero_idx, zero_mul]
  have ht2 : tsTaylorCoeff (fun z ↦ z * (tsA1Tilde b c z * tsYTrunc b c 0 2 z)) 0 = 0 := by
    rw [tsTaylorCoeff_zero_idx, zero_mul]
  have hP0 : tsPCoeff b c 0 = 1 := by
    rw [tsPCoeff_def, tsTaylorCoeff_zero_idx, tsP2_def, tsPsi_zero hb hc]
    simp
  simp only [Nat.zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton,
    Finset.Icc_self] at h0
  rw [hlhs, ht2, tsY_zero_m hb hc 0, tsU_zero_m hb hc 0, hP0] at h0
  simp only [↓reduceIte, mul_zero, add_zero, zero_add, mul_one] at h0
  linear_combination -h0

/-- Base case `m = 1` of the `z`-plane Taylor sequence `tsY`:
`tsY b c 1 j = tsA0Coeff b c (j + 1) + (tsEigenvalue b c 1 : ℂ) * tsPCoeff b c (j + 1)`. -/
theorem tsY_one_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (j : ℕ) :
    tsY b c 1 j = tsA0Coeff b c (j + 1) + (tsEigenvalue b c 1 : ℂ) * tsPCoeff b c (j + 1) := by
  have h := tsYTrunc_pos_ode_coeff hb hc le_rfl (j + 1)
  have hlhs : tsTaylorCoeff (fun z ↦ z * tsYTrunc b c 1 (j + 3) z) (j + 1) = tsY b c 1 j := by
    rw [tsTaylorCoeff_mul_id (analyticAt_tsYTrunc hb hc 1 (j + 3)) j,
      tsTaylorCoeff_tsYTrunc_eq_tsY hb hc 1 (by omega : j + 1 ≤ j + 3)]
  have ht2 : tsTaylorCoeff (fun z ↦ z * (tsA1Tilde b c z * tsYTrunc b c 0 (j + 3) z)) (j + 1) =
      0 := by
    have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
      (differentiableOn_tsA1Tilde hb hc).analyticAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
    have hY0_an := analyticAt_tsYTrunc hb hc 0 (j + 3)
    have hprod_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsYTrunc b c 0 (j + 3) z) 0 :=
      hA1T_an.mul hY0_an
    rw [tsTaylorCoeff_mul_id hprod_an j, tsTaylorCoeff_mul hA1T_an hY0_an j]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < j + 1 := Finset.mem_range.mp hr
    rw [tsTaylorCoeff_tsYTrunc_eq_tsY hb hc 0 (by omega : j - r + 1 ≤ j + 3),
      tsY_zero_m hb hc (j - r), mul_zero]
  have ht3 : ∑ r ∈ Finset.range (j + 2), tsA0Coeff b c r * tsU b c 0 (j + 1 - r) =
      tsA0Coeff b c (j + 1) := by
    rw [Finset.sum_range_succ (n := j + 1), Nat.sub_self, tsU_zero_m hb hc 0]
    simp only [↓reduceIte, mul_one]
    have hzero : ∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsU b c 0 (j + 1 - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr_lt : r < j + 1 := Finset.mem_range.mp hr
        rw [tsU_zero_m hb hc (j + 1 - r)]
        simp [show j + 1 - r ≠ 0 by omega]
    rw [hzero, zero_add]
  have ht4 : ∑ r ∈ Finset.range (j + 2), tsPCoeff b c r * tsU b c 0 (j + 1 - r) =
      tsPCoeff b c (j + 1) := by
    rw [Finset.sum_range_succ (n := j + 1), Nat.sub_self, tsU_zero_m hb hc 0]
    simp only [↓reduceIte, mul_one]
    have hzero : ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c 0 (j + 1 - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr_lt : r < j + 1 := Finset.mem_range.mp hr
        rw [tsU_zero_m hb hc (j + 1 - r)]
        simp [show j + 1 - r ≠ 0 by omega]
    rw [hzero, zero_add]
  simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton,
    show j + 1 + 2 = j + 3 by omega] at h
  rw [hlhs, tsY_zero_m hb hc (j + 1), mul_zero, zero_add, ht2, zero_add, ht3, ht4] at h
  exact h

/-- Complete `z`-plane transport-convolution recurrence (`m ≥ 2`) for `tsY b c m j`. -/
theorem tsY_recurrence {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    tsY b c m j =
      ((j + 2 : ℕ) : ℂ) * tsY b c (m - 1) (j + 1) +
        (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r)) +
        (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsU b c (m - 1) (j - r + 1)) +
        (tsEigenvalue b c m : ℂ) * tsPCoeff b c (j + 1) +
        ∑ k ∈ Finset.Icc 1 (m - 1), (tsEigenvalue b c k : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1) := by
  have h := tsYTrunc_pos_ode_coeff hb hc (by omega : 1 ≤ m) (j + 1)
  simp only [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega] at h
  have hlhs : tsTaylorCoeff (fun z ↦ z * tsYTrunc b c m (j + 3) z) (j + 1) = tsY b c m j := by
    rw [tsTaylorCoeff_mul_id (analyticAt_tsYTrunc hb hc m (j + 3)) j,
      tsTaylorCoeff_tsYTrunc_eq_tsY hb hc m (by omega : j + 1 ≤ j + 3)]
  have ht2 : tsTaylorCoeff (fun z ↦ z * (tsA1Tilde b c z * tsYTrunc b c (m - 1) (j + 3) z))
      (j + 1) = ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsY b c (m - 1) (j - r) := by
    have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
      (differentiableOn_tsA1Tilde hb hc).analyticAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
    have hYm_an := analyticAt_tsYTrunc hb hc (m - 1) (j + 3)
    have hprod_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsYTrunc b c (m - 1) (j + 3) z) 0 :=
      hA1T_an.mul hYm_an
    rw [tsTaylorCoeff_mul_id hprod_an j, tsTaylorCoeff_mul hA1T_an hYm_an j]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < j + 1 := Finset.mem_range.mp hr
    rw [← tsA1TildeCoeff_def,
      tsTaylorCoeff_tsYTrunc_eq_tsY hb hc (m - 1) (by omega : j - r + 1 ≤ j + 3)]
  have ht3 : ∑ r ∈ Finset.range (j + 2), tsA0Coeff b c r * tsU b c (m - 1) (j + 1 - r) =
      ∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsU b c (m - 1) (j - r + 1) := by
    rw [Finset.sum_range_succ (n := j + 1), Nat.sub_self, tsU_zero_idx hb hc (m - 1)]
    simp only [show m - 1 ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < j + 1 := Finset.mem_range.mp hr
    rw [show j + 1 - r = j - r + 1 by omega]
  have hsp : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have ht4_top : ∑ r ∈ Finset.range (j + 2), tsPCoeff b c r * tsU b c 0 (j + 1 - r) =
      tsPCoeff b c (j + 1) := by
    rw [Finset.sum_range_succ (n := j + 1), Nat.sub_self, tsU_zero_m hb hc 0]
    simp only [↓reduceIte, mul_one]
    have hzero : ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c 0 (j + 1 - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr_lt : r < j + 1 := Finset.mem_range.mp hr
        rw [tsU_zero_m hb hc (j + 1 - r)]
        simp [show j + 1 - r ≠ 0 by omega]
    rw [hzero, zero_add]
  have ht4_rest : ∀ k ∈ Finset.Icc 1 (m - 1),
      ∑ r ∈ Finset.range (j + 2), tsPCoeff b c r * tsU b c (m - k) (j + 1 - r) =
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1) := by
    intro k hk
    have hk_le : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
    rw [Finset.sum_range_succ (n := j + 1), Nat.sub_self, tsU_zero_idx hb hc (m - k)]
    simp only [show m - k ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < j + 1 := Finset.mem_range.mp hr
    rw [show j + 1 - r = j - r + 1 by omega]
  rw [hlhs, ht2, ht3, hsp, Finset.sum_insert (by simp; omega), Nat.sub_self, ht4_top] at h
  have hsum_congr : ∑ k ∈ Finset.Icc 1 (m - 1), (tsEigenvalue b c k : ℂ) *
      ∑ r ∈ Finset.range (j + 2), tsPCoeff b c r * tsU b c (m - k) (j + 1 - r) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (tsEigenvalue b c k : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsU b c (m - k) (j - r + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [ht4_rest k hk]
  rw [hsum_congr] at h
  linear_combination h

end Papers.arxiv_2509_14763
