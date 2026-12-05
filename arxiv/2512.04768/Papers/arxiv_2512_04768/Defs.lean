module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius

/-!
# Carrier Bridges, Bohr–Rogosinski Functionals, and Möbius Identities

This module bridges the canonical `PaperLib` carriers for bounded analytic functions on the open
unit disc (`Complex.IsDiskSchur`, `Complex.IsBoundedHolomorphicOn`, `Complex.BoundedHolomorphicAlg`,
`Complex.taylorCoeffZero`, `Complex.bohrMajorantSum`, `Complex.bohrRogosinskiSum`,
`Complex.diskDirichletArea`, and `Complex.diskMoebiusSub`) with their `BohrInequality` counterparts,
defines the paper-specific tail, quadratic, and pseudo-area functionals ($B_k$, $\|f_0\|_r^2$,
$\|f_1\|_r^2$, $A(f_0, r)$, and $S_r / (\pi - S_r)$), computes their closed forms on the extremal
Möbius family $f_a(z) = (a - z) / (1 - a z)$, and establishes the combined Schwarz–Pick derivative
distortion estimate $|f(z)| + |f'(z)| r$ used in the main Bohr–Rogosinski theorems.

## Main declarations

- `Papers.arxiv_2512_04768.isDiskSchur_iff_isBoundedByOneOnDisc`,
  `Papers.arxiv_2512_04768.taylorCoeffAtZero_eq_taylorCoeffZero`,
  `Papers.arxiv_2512_04768.discSubdiskArea_eq_diskDirichletArea`,
  `Papers.arxiv_2512_04768.bohrMajorant_eq_bohrMajorantSum`,
  `Papers.arxiv_2512_04768.bohrExtremal_eq_diskMoebiusSub`: canonical carrier bridges.
- `Papers.arxiv_2512_04768.bohrTail`, `Papers.arxiv_2512_04768.normSqSubConst`,
  `Papers.arxiv_2512_04768.normSqTailTwo`, `Papers.arxiv_2512_04768.refinedQuadTerm`,
  `Papers.arxiv_2512_04768.pseudoAreaRatio`: Bohr majorant tails $B_k(f, r)$, quadratic
  remainders $\|f_0\|_r^2$, $\|f_1\|_r^2$, $A(f_0, r)$, and pseudo-area ratio $S_r / (\pi - S_r)$.
- `Papers.arxiv_2512_04768.supNorm_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.bohrTail_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.normSqSubConst_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.refinedQuadTerm_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.bohrTail_two_add_refinedQuadTerm_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.pseudoAreaRatio_diskMoebiusSub`: exact evaluations on
  `Complex.diskMoebiusSub a`.
- `Papers.arxiv_2512_04768.IsDiskSchur.norm_add_norm_deriv_mul_le`: combined Schwarz–Pick
  modulus-derivative estimate for $f \in \mathcal{B}$ and $|z| \le r \le \sqrt{2} - 1$.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1: `isDiskSchur_iff_isBoundedByOneOnDisc`,
  `taylorCoeffAtZero_eq_taylorCoeffZero`, `bohrMajorant_eq_bohrMajorantSum`,
  `bohrTail_zero_eq_bohrMajorantSum`, `bohrMajorantSum_eq_norm_zero_add_bohrTail`.
- Section 1.1: `bohrTail`, `bohrTail_def`, `normSqSubConst`,
  `normSqSubConst_def`, `normSqTailTwo`, `normSqTailTwo_def`, `refinedQuadTerm`,
  `refinedQuadTerm_def`, `bohrRogosinskiSum_eq_norm_add_bohrTail`.
- Section 1.2: `pseudoAreaRatio`, `pseudoAreaRatio_def`,
  `supNorm_diskMoebiusSub`, `bohrTail_diskMoebiusSub`, `normSqSubConst_diskMoebiusSub`,
  `refinedQuadTerm_diskMoebiusSub`, `bohrTail_two_add_refinedQuadTerm_diskMoebiusSub`,
  `pseudoAreaRatio_diskMoebiusSub`, `diskMoebiusSub_neg_ofReal`,
  `deriv_diskMoebiusSub_neg_ofReal`.
- Section 2: `IsDiskSchur.norm_add_norm_deriv_mul_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_04768

/-! ### Canonical `PaperLib` Carrier Bridges -/

/-- `Complex.IsDiskSchur` and `Complex.IsBoundedByOneOnDisc` characterize the same class
$\mathcal{B}$ of holomorphic functions bounded by `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem isDiskSchur_iff_isBoundedByOneOnDisc {f : ℂ → ℂ} :
    Complex.IsDiskSchur f ↔ Complex.IsBoundedByOneOnDisc f := by
  simp [Complex.isDiskSchur_iff, Complex.isBoundedByOneOnDisc_iff, Set.MapsTo]

/-- Convert `Complex.IsDiskSchur f` to `Complex.IsBoundedByOneOnDisc f`. -/
theorem IsDiskSchur.toBoundedByOne {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    Complex.IsBoundedByOneOnDisc f :=
  isDiskSchur_iff_isBoundedByOneOnDisc.mp hf

/-- `Complex.taylorCoeffAtZero` and `Complex.taylorCoeffZero` agree everywhere. -/
@[simp]
theorem taylorCoeffAtZero_eq_taylorCoeffZero (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffAtZero f k = Complex.taylorCoeffZero f k := by
  rw [Complex.taylorCoeffAtZero_def, Complex.taylorCoeffZero_def, div_eq_inv_mul]

/-- `Complex.discSubdiskArea` and `Complex.diskDirichletArea` agree everywhere. -/
@[simp]
theorem discSubdiskArea_eq_diskDirichletArea (f : ℂ → ℂ) (r : ℝ) :
    Complex.discSubdiskArea f r = Complex.diskDirichletArea f r := by
  rw [Complex.discSubdiskArea_def, Complex.diskDirichletArea_def]

/-- `Complex.bohrMajorant` and `Complex.bohrMajorantSum` agree everywhere. -/
@[simp]
theorem bohrMajorant_eq_bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) :
    Complex.bohrMajorant f r = Complex.bohrMajorantSum f r := by
  simp [Complex.bohrMajorant_def, Complex.bohrMajorantSum_def]

/-- `Complex.bohrExtremal` and `Complex.diskMoebiusSub` are identical functions. -/
@[simp]
theorem bohrExtremal_eq_diskMoebiusSub (a : ℝ) :
    Complex.bohrExtremal a = Complex.diskMoebiusSub a := by
  funext z
  rw [Complex.bohrExtremal_apply, Complex.diskMoebiusSub_apply]

/-- For `Complex.IsDiskSchur f`, `‖f 0‖ ≤ 1`. -/
theorem IsDiskSchur.norm_apply_zero_le_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    ‖f 0‖ ≤ 1 :=
  hf.norm_le_one (mem_ball_self one_pos)

/-- If `Complex.IsDiskSchur f` attains `‖f 0‖ = 1`, all higher Taylor coefficients vanish. -/
theorem IsDiskSchur.taylorCoeffZero_eq_zero_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) (h0 : ‖f 0‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    Complex.taylorCoeffZero f k = 0 := by
  rw [← taylorCoeffAtZero_eq_taylorCoeffZero]
  exact (IsDiskSchur.toBoundedByOne hf).taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one h0 hk

/-- If `Complex.IsDiskSchur f` attains `‖f 0‖ = 1`, `Complex.diskDirichletArea f r = 0` for
`r ≤ 1`. -/
theorem IsDiskSchur.diskDirichletArea_eq_zero_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) (h0 : ‖f 0‖ = 1) {r : ℝ} (hr : r ≤ 1) :
    Complex.diskDirichletArea f r = 0 := by
  rw [Complex.diskDirichletArea_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr hz
  have hconst := hf.eqOn_const_of_norm_eq_one (mem_ball_self one_pos) h0
  have hev : f =ᶠ[𝓝 z] Function.const ℂ (f 0) :=
    hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz1)
  have hd : deriv (Function.const ℂ (f 0)) z = 0 := deriv_const z (f 0)
  rw [hev.deriv_eq, hd]
  simp

/-- Monotonicity of `Complex.diskDirichletArea f r` for `Complex.IsDiskSchur f` and `r₁ ≤ r₂ < 1`.
-/
theorem IsDiskSchur.diskDirichletArea_mono {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r₁ r₂ : ℝ}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.diskDirichletArea f r₁ ≤ Complex.diskDirichletArea f r₂ := by
  simpa only [← discSubdiskArea_eq_diskDirichletArea] using
    Complex.discSubdiskArea_mono hf.differentiableOn h12 hr₂

/-- Hardy $H^2$ coefficient bound for `Complex.IsDiskSchur`:
$\sum_{n=0}^\infty |a_n|^2 \le 1$. -/
theorem IsDiskSchur.tsum_norm_taylorCoeffZero_sq_le_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2) ∧
      (∑' n : ℕ, ‖Complex.taylorCoeffZero f n‖ ^ 2) ≤ 1 := by
  have h1 := (IsDiskSchur.toBoundedByOne hf).summable_norm_taylorCoeffAtZero_sq
  have h2 := (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_sq_le_one
  simp only [taylorCoeffAtZero_eq_taylorCoeffZero] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Paper-Specific Tail, Quadratic Remainder, and Pseudo-Area Functionals -/

/-- The `k`-th Bohr majorant tail $B_k(f, r) = \sum_{n=k}^\infty |a_n| r^n$, indexed as
`∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + k)‖ * r ^ (n + k)`. -/
noncomputable def bohrTail (f : ℂ → ℂ) (k : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + k)‖ * r ^ (n + k)

/-- Definitional formula for `bohrTail`. -/
theorem bohrTail_def (f : ℂ → ℂ) (k : ℕ) (r : ℝ) :
    bohrTail f k r = ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + k)‖ * r ^ (n + k) := by
  rfl

/-- For `0 ≤ r`, `bohrTail f k r` is nonnegative. -/
theorem bohrTail_nonneg (f : ℂ → ℂ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ bohrTail f k r :=
  tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

/-- At `r = 0`, every positive-index Bohr tail (`1 ≤ k`) vanishes. -/
@[simp]
theorem bohrTail_zero_right (f : ℂ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    bohrTail f k 0 = 0 := by
  rw [bohrTail_def]
  have h0 : (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + k)‖ * (0 : ℝ) ^ (n + k)) =
      fun _ ↦ 0 := funext fun n ↦ by rw [zero_pow (by omega), mul_zero]
  rw [h0, tsum_zero]

/-- Splitting off the leading term of `bohrTail f k r` for `f` holomorphic on `Metric.ball 0 1`
and `0 ≤ r < 1`. -/
theorem bohrTail_split_first {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    bohrTail f k r = ‖Complex.taylorCoeffZero f k‖ * r ^ k + bohrTail f (k + 1) r := by
  have hsum : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + k)‖ * r ^ (n + k)) :=
    (summable_nat_add_iff k).mpr
      (Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨hr₀, hr₁⟩)
  rw [bohrTail_def, bohrTail_def, hsum.tsum_eq_zero_add, zero_add]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Monotonicity of `bohrTail f k r` in `r` on `[0, 1)`. -/
theorem bohrTail_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    bohrTail f k r₁ ≤ bohrTail f k r₂ := by
  have hs₁ : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + k)‖ * r₁ ^ (n + k)) :=
    (summable_nat_add_iff k).mpr
      (Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨hr₁, h12.trans_lt hr₂⟩)
  have hs₂ : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + k)‖ * r₂ ^ (n + k)) :=
    (summable_nat_add_iff k).mpr
      (Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨hr₁.trans h12, hr₂⟩)
  exact hs₁.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h12 _) (norm_nonneg _)) hs₂

/-- `bohrTail f 0 r` coincides with `Complex.bohrMajorantSum f r`. -/
@[simp]
theorem bohrTail_zero_eq_bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) :
    bohrTail f 0 r = Complex.bohrMajorantSum f r := by
  simp [bohrTail_def, Complex.bohrMajorantSum_def]

/-- Splitting `Complex.bohrMajorantSum f r = ‖f 0‖ + bohrTail f 1 r` on `0 ≤ r < 1`. -/
theorem bohrMajorantSum_eq_norm_zero_add_bohrTail {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Complex.bohrMajorantSum f r = ‖f 0‖ + bohrTail f 1 r := by
  rw [← bohrTail_zero_eq_bohrMajorantSum, bohrTail_split_first hf 0 hr₀ hr₁, pow_zero, mul_one,
    zero_add, Complex.taylorCoeffZero_zero]

/-- Rewriting `Complex.bohrRogosinskiSum f N z` in terms of `bohrTail f N ‖z‖`. -/
theorem bohrRogosinskiSum_eq_norm_add_bohrTail (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    Complex.bohrRogosinskiSum f N z = ‖f z‖ + bohrTail f N ‖z‖ := by
  rw [Complex.bohrRogosinskiSum_apply, bohrTail_def]

/-- Quadratic remainder $\|f_0\|_r^2 = \sum_{n=1}^\infty |a_n|^2 r^{2n}$. -/
noncomputable def normSqSubConst (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))

/-- Definitional formula for `normSqSubConst`. -/
theorem normSqSubConst_def (f : ℂ → ℂ) (r : ℝ) :
    normSqSubConst f r =
      ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  rfl

/-- Nonnegativity of `normSqSubConst f r`. -/
theorem normSqSubConst_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ normSqSubConst f r :=
  tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _)

/-- Second-order quadratic tail $\|f_1\|_r^2 = \sum_{n=2}^\infty |a_n|^2 r^{2n}$. -/
noncomputable def normSqTailTwo (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2))

/-- Definitional formula for `normSqTailTwo`. -/
theorem normSqTailTwo_def (f : ℂ → ℂ) (r : ℝ) :
    normSqTailTwo f r =
      ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
  rfl

/-- Nonnegativity of `normSqTailTwo f r`. -/
theorem normSqTailTwo_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ normSqTailTwo f r :=
  tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _)

/-- Decomposition $\|f_0\|_r^2 = |a_1|^2 r^2 + \|f_1\|_r^2$ on `0 ≤ r < 1`. -/
theorem normSqSubConst_eq_add_normSqTailTwo {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    normSqSubConst f r = ‖Complex.taylorCoeffZero f 1‖ ^ 2 * r ^ 2 + normSqTailTwo f r := by
  have hsum0 : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) := by
    simpa only [taylorCoeffAtZero_eq_taylorCoeffZero] using
      Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf (by rw [abs_of_nonneg hr₀]; exact hr₁)
  have hsum : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) :=
    (summable_nat_add_iff 1).mpr hsum0
  rw [normSqSubConst_def, normSqTailTwo_def, hsum.tsum_eq_zero_add, zero_add, mul_one]

/-- The refined quadratic functional
$A(f_0, r) = \left(\frac{1}{1 + |a_0|} + \frac{r}{1 - r}\right) \|f_0\|_r^2$. -/
noncomputable def refinedQuadTerm (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 / (1 + ‖f 0‖) + r / (1 - r)) * normSqSubConst f r

/-- Definitional formula for `refinedQuadTerm`. -/
theorem refinedQuadTerm_def (f : ℂ → ℂ) (r : ℝ) :
    refinedQuadTerm f r = (1 / (1 + ‖f 0‖) + r / (1 - r)) * normSqSubConst f r := by
  rfl

/-- For `0 ≤ r < 1`, `refinedQuadTerm f r` is nonnegative. -/
theorem refinedQuadTerm_nonneg (f : ℂ → ℂ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    0 ≤ refinedQuadTerm f r := by
  rw [refinedQuadTerm_def]
  have h1 : 0 ≤ 1 / (1 + ‖f 0‖) := by positivity
  have h2 : 0 ≤ r / (1 - r) := div_nonneg hr₀ (sub_pos.mpr hr₁).le
  exact mul_nonneg (add_nonneg h1 h2) (normSqSubConst_nonneg f r)

/-- The pseudo-area ratio $S_r(f) / (\pi - S_r(f))$. -/
noncomputable def pseudoAreaRatio (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Complex.diskDirichletArea f r / (Real.pi - Complex.diskDirichletArea f r)

/-- Definitional formula for `pseudoAreaRatio`. -/
theorem pseudoAreaRatio_def (f : ℂ → ℂ) (r : ℝ) :
    pseudoAreaRatio f r =
      Complex.diskDirichletArea f r / (Real.pi - Complex.diskDirichletArea f r) := by
  rfl

/-- When $S_r(f) < \pi$, `pseudoAreaRatio f r` is nonnegative. -/
theorem pseudoAreaRatio_nonneg_of_lt_pi (f : ℂ → ℂ) {r : ℝ}
    (hlt : Complex.diskDirichletArea f r < Real.pi) : 0 ≤ pseudoAreaRatio f r :=
  div_nonneg (Complex.diskDirichletArea_nonneg f r) (sub_pos.mpr hlt).le

/-- Monotonicity of `pseudoAreaRatio f r` when `Complex.IsDiskSchur f`, `r₁ ≤ r₂ < 1`, and
$S_{r_2}(f) < \pi$. -/
theorem IsDiskSchur.pseudoAreaRatio_mono_of_lt_pi {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hlt : Complex.diskDirichletArea f r₂ < Real.pi) :
    pseudoAreaRatio f r₁ ≤ pseudoAreaRatio f r₂ := by
  have hle := IsDiskSchur.diskDirichletArea_mono hf h12 hr₂
  have hlt1 : Complex.diskDirichletArea f r₁ < Real.pi := hle.trans_lt hlt
  rw [pseudoAreaRatio_def, pseudoAreaRatio_def,
    div_le_div_iff₀ (sub_pos.mpr hlt1) (sub_pos.mpr hlt)]
  nlinarith [Real.pi_pos]

/-! ### Closed-Form Identities on `Complex.diskMoebiusSub a` -/

/-- Evaluation of `Complex.diskMoebiusSub a` at `z = -r`. -/
theorem diskMoebiusSub_neg_ofReal (a r : ℝ) :
    Complex.diskMoebiusSub a (-(r : ℂ)) = (((a + r) / (1 + a * r) : ℝ) : ℂ) := by
  rw [Complex.diskMoebiusSub_apply, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
  push_cast
  rfl

/-- Derivative of `Complex.diskMoebiusSub a` at `z = -r` when `1 + a * r ≠ 0`. -/
theorem deriv_diskMoebiusSub_neg_ofReal {a r : ℝ} (hden : 1 + a * r ≠ 0) :
    deriv (Complex.diskMoebiusSub a) (-(r : ℂ)) =
      (-(((1 - a ^ 2) / (1 + a * r) ^ 2 : ℝ)) : ℂ) := by
  have hz : 1 - (a : ℂ) * -(r : ℂ) ≠ 0 := by
    rw [mul_neg, sub_neg_eq_add]
    exact_mod_cast hden
  rw [Complex.deriv_diskMoebiusSub hz, mul_neg, sub_neg_eq_add]
  push_cast
  rw [neg_div]

/-- For `a ∈ [0, 1)`, `Complex.diskMoebiusSub a` has unit $H^\infty(\mathbb{D})$ supremum norm. -/
theorem supNorm_diskMoebiusSub {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    Complex.BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) (Complex.diskMoebiusSub a) = 1 := by
  have hschur := Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩
  refine le_antisymm hschur.supNorm_le_one ?_
  by_contra hlt
  push Not at hlt
  let S : ℝ := Complex.BoundedHolomorphicAlg.supNorm (Metric.ball 0 1) (Complex.diskMoebiusSub a)
  have hS_nn : 0 ≤ S := Complex.BoundedHolomorphicAlg.supNorm_nonneg _ _
  have hS_lt : S < 1 := hlt
  have h1aS_pos : 0 < 1 - a * S := by nlinarith [ha.1, ha.2]
  have hx_lt_one : (S - a) / (1 - a * S) < 1 := by
    rw [div_lt_one h1aS_pos]
    nlinarith [ha.1, ha.2]
  let r : ℝ := max 0 (((S - a) / (1 - a * S) + 1) / 2)
  have hr₀ : 0 ≤ r := le_max_left _ _
  have hr₁ : r < 1 := max_lt zero_lt_one (by linarith)
  have hx_lt_r : (S - a) / (1 - a * S) < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hzr : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₀]
    exact hr₁
  have hle : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ ≤ S :=
    Complex.BoundedHolomorphicAlg.norm_apply_le_supNorm hschur.isBoundedHolomorphicOn hzr
  have h1ar_pos : 0 < 1 + a * r := by nlinarith [ha.1]
  have hnorm : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (a + r) / (1 + a * r) := by
    rw [diskMoebiusSub_neg_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith [ha.1]) h1ar_pos.le)]
  rw [hnorm, div_le_iff₀ h1ar_pos] at hle
  have hgt : S - a < r * (1 - a * S) := (div_lt_iff₀ h1aS_pos).mp hx_lt_r
  nlinarith

/-- Closed form of `bohrTail (Complex.diskMoebiusSub a) k r` (`1 ≤ k`) for `a, r ∈ [0, 1)`. -/
theorem bohrTail_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ico 0 1)
    {k : ℕ} (hk : 1 ≤ k) :
    bohrTail (Complex.diskMoebiusSub a) k r = (1 - a ^ 2) * a ^ (k - 1) * r ^ k / (1 - a * r) := by
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have har₀ : 0 ≤ a * r := mul_nonneg ha.1 hr.1
  have har₁ : a * r < 1 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  rw [bohrTail_def]
  have hterm : (fun n : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) (n + k)‖ *
        r ^ (n + k)) =
      fun n : ℕ ↦ ((1 - a ^ 2) * a ^ (k - 1) * r ^ k) * (a * r) ^ n := by
    funext n
    rw [Complex.norm_taylorCoeffZero_diskMoebiusSub_succ ha_oo (by omega), abs_of_nonneg ha.1,
      show n + k - 1 = (k - 1) + n by omega, pow_add a (k - 1) n, pow_add r n k, mul_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one har₀ har₁, div_eq_mul_inv]

/-- Closed form of `Complex.bohrMajorantSum (Complex.diskMoebiusSub a) r` for `a, r ∈ [0, 1)`. -/
theorem bohrMajorantSum_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ico 0 1) :
    Complex.bohrMajorantSum (Complex.diskMoebiusSub a) r = a + (1 - a ^ 2) * r / (1 - a * r) := by
  simpa only [bohrMajorant_eq_bohrMajorantSum, bohrExtremal_eq_diskMoebiusSub] using
    Complex.bohrMajorant_bohrExtremal ha hr.1 hr.2

/-- Closed form of `normSqSubConst (Complex.diskMoebiusSub a) r` for `a, r ∈ [0, 1)`. -/
theorem normSqSubConst_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ico 0 1) :
    normSqSubConst (Complex.diskMoebiusSub a) r =
      (1 - a ^ 2) ^ 2 * r ^ 2 / (1 - a ^ 2 * r ^ 2) := by
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hq₀ : 0 ≤ a ^ 2 * r ^ 2 := by positivity
  have hq₁ : a ^ 2 * r ^ 2 < 1 := by
    have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    nlinarith [sq_nonneg a, sq_nonneg r]
  rw [normSqSubConst_def]
  have hterm : (fun n : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) (n + 1)‖ ^ 2 *
        r ^ (2 * (n + 1))) =
      fun n : ℕ ↦ ((1 - a ^ 2) ^ 2 * r ^ 2) * (a ^ 2 * r ^ 2) ^ n := by
    funext n
    rw [Complex.norm_taylorCoeffZero_diskMoebiusSub_succ ha_oo (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, abs_of_nonneg ha.1]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]

/-- Closed form of `refinedQuadTerm (Complex.diskMoebiusSub a) r` for `a, r ∈ [0, 1)`. -/
theorem refinedQuadTerm_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ico 0 1) :
    refinedQuadTerm (Complex.diskMoebiusSub a) r =
      (1 - a) * (1 - a ^ 2) * r ^ 2 / ((1 - r) * (1 - a * r)) := by
  have h1a : 1 + a ≠ 0 := by linarith [ha.1]
  have h1r : 1 - r ≠ 0 := by linarith [hr.2]
  have h1ar : 1 - a * r ≠ 0 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have h1arp : 1 + a * r ≠ 0 := by nlinarith [ha.1, hr.1]
  have h1a2r2 : 1 - a ^ 2 * r ^ 2 = (1 - a * r) * (1 + a * r) := by ring
  rw [refinedQuadTerm_def, Complex.diskMoebiusSub_zero, Complex.norm_real,
    Real.norm_of_nonneg ha.1, normSqSubConst_diskMoebiusSub ha hr, h1a2r2]
  field_simp [h1a, h1r, h1ar, h1arp]
  ring

/-- Cancellation identity $B_2(f_a, r) + A(f_{a,0}, r) = (1 - a^2) r^2 / (1 - r)$ for
`a, r ∈ [0, 1)`. -/
theorem bohrTail_two_add_refinedQuadTerm_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hr : r ∈ Set.Ico 0 1) :
    bohrTail (Complex.diskMoebiusSub a) 2 r + refinedQuadTerm (Complex.diskMoebiusSub a) r =
      (1 - a ^ 2) * r ^ 2 / (1 - r) := by
  have h1r : 1 - r ≠ 0 := by linarith [hr.2]
  have h1ar : 1 - a * r ≠ 0 := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  rw [bohrTail_diskMoebiusSub ha hr (by decide), refinedQuadTerm_diskMoebiusSub ha hr]
  field_simp [h1r, h1ar]
  ring

/-- Algebraic helper relating the normalized area bound $y$ and pseudo-area ratio $y / (1 - y)$. -/
theorem areaBoundRatio_lt_one_and_eq {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 < 1 ∧
      (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) /
          (1 - r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) =
        r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4)) := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have ha4 : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg a]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2a4 : 0 < 1 - r ^ 2 * a ^ 4 := by nlinarith [sq_nonneg r, sq_nonneg a]
  have h1a2r2 : 0 < 1 - a ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hdiff : (1 - a ^ 2 * r ^ 2) ^ 2 - r ^ 2 * (1 - a ^ 2) ^ 2 =
      (1 - r ^ 2) * (1 - r ^ 2 * a ^ 4) := by ring
  have hden_pos : 0 < (1 - a ^ 2 * r ^ 2) ^ 2 := pow_pos h1a2r2 2
  refine ⟨(div_lt_one hden_pos).mpr (by nlinarith [mul_pos h1r2 h1r2a4, hdiff]), ?_⟩
  rw [one_sub_div hden_pos.ne', hdiff, div_div_div_cancel_right₀ hden_pos.ne']

/-- Closed form of `Complex.diskDirichletArea (Complex.diskMoebiusSub a) r / Real.pi` for
`|a| < 1` and `0 ≤ r < 1`. -/
theorem diskDirichletArea_diskMoebiusSub_div_pi {a r : ℝ} (ha : |a| < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Complex.diskDirichletArea (Complex.diskMoebiusSub a) r / Real.pi =
      r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 := by
  simpa only [← discSubdiskArea_eq_diskDirichletArea, ← bohrExtremal_eq_diskMoebiusSub] using
    Complex.discSubdiskArea_bohrExtremal_div_pi ha hr0 hr1

/-- For `a, r ∈ [0, 1)`, `Complex.diskDirichletArea (Complex.diskMoebiusSub a) r < Real.pi`. -/
theorem diskDirichletArea_diskMoebiusSub_lt_pi {a r : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hr : r ∈ Set.Ico 0 1) :
    Complex.diskDirichletArea (Complex.diskMoebiusSub a) r < Real.pi := by
  rw [← div_lt_one Real.pi_pos,
    diskDirichletArea_diskMoebiusSub_div_pi (by rw [abs_of_nonneg ha.1]; exact ha.2) hr.1 hr.2]
  exact (areaBoundRatio_lt_one_and_eq ha.1 ha.2.le hr.1 hr.2).1

/-- Closed form of `pseudoAreaRatio (Complex.diskMoebiusSub a) r` for `a, r ∈ [0, 1)`. -/
theorem pseudoAreaRatio_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1) (hr : r ∈ Set.Ico 0 1) :
    pseudoAreaRatio (Complex.diskMoebiusSub a) r =
      r ^ 2 * (1 - a ^ 2) ^ 2 / ((1 - r ^ 2) * (1 - r ^ 2 * a ^ 4)) := by
  let x : ℝ := Complex.diskDirichletArea (Complex.diskMoebiusSub a) r / Real.pi
  have hx_lt1 : x < 1 := (div_lt_one Real.pi_pos).mpr (diskDirichletArea_diskMoebiusSub_lt_pi ha hr)
  have hS : Complex.diskDirichletArea (Complex.diskMoebiusSub a) r = Real.pi * x :=
    (mul_div_cancel₀ _ Real.pi_pos.ne').symm
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt1.ne'
  have hlhs : pseudoAreaRatio (Complex.diskMoebiusSub a) r = x / (1 - x) := by
    rw [pseudoAreaRatio_def, hS]
    field_simp [Real.pi_pos.ne', h1x]
  rw [hlhs]
  dsimp only [x]
  rw [diskDirichletArea_diskMoebiusSub_div_pi (by rw [abs_of_nonneg ha.1]; exact ha.2) hr.1 hr.2]
  exact (areaBoundRatio_lt_one_and_eq ha.1 ha.2.le hr.1 hr.2).2

/-! ### Combined Schwarz–Pick Distortion Bound on $\mathcal{B}$ -/

/-- Combined Schwarz–Pick distortion bound on $\mathcal{B}$: for `Complex.IsDiskSchur f`,
`‖z‖ ≤ r`, and `r ≤ √2 - 1`,
`‖f z‖ + ‖deriv f z‖ * r ≤ (r + ‖f 0‖) / (1 + r * ‖f 0‖) + r * (1 - ‖f 0‖ ^ 2) /`
`(1 + ‖f 0‖ * r) ^ 2`. -/
theorem IsDiskSchur.norm_add_norm_deriv_mul_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ Real.sqrt 2 - 1) :
    ‖f z‖ + ‖deriv f z‖ * r ≤
      (r + ‖f 0‖) / (1 + r * ‖f 0‖) +
        r * (1 - ‖f 0‖ ^ 2) / (1 + ‖f 0‖ * r) ^ 2 := by
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hr₁ : r < 1 := by linarith
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr₁)
  have h2r : 2 * r ≤ 1 - r ^ 2 := by
    have h1 : (r + 1) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Real.sq_sqrt zero_le_two] at h1
    linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1z2_ge : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 :=
    by nlinarith [norm_nonneg z, pow_le_pow_left₀ (norm_nonneg z) hz 2]
  let u : ℝ := ‖f z‖
  let a : ℝ := ‖f 0‖
  let v : ℝ := (r + a) / (1 + r * a)
  have hu₀ : 0 ≤ u := norm_nonneg _
  have ha₀ : 0 ≤ a := norm_nonneg _
  have ha₁ : a ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  have hden_pos : 0 < 1 + r * a := by positivity
  have hu_le_z : u ≤ (a + ‖z‖) / (1 + a * ‖z‖) := hf.norm_le_add_div_one_add_mul hz_mem
  have hz_le_r : (a + ‖z‖) / (1 + a * ‖z‖) ≤ v := by
    have hdenz : 0 < 1 + a * ‖z‖ := by positivity
    rw [div_le_div_iff₀ hdenz hden_pos]
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) ha2]
  have huv : u ≤ v := hu_le_z.trans hz_le_r
  have hv₁ : v ≤ 1 := by rw [div_le_one hden_pos]; nlinarith
  have hderiv_r : ‖deriv f z‖ * r ≤ (1 - u ^ 2) * r / (1 - r ^ 2) := by
    have hd := hf.norm_deriv_le hz_mem
    have hu₁ : u ≤ 1 := hf.norm_le_one hz_mem
    have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hdiv : (1 - u ^ 2) / (1 - ‖z‖ ^ 2) ≤ (1 - u ^ 2) / (1 - r ^ 2) :=
      div_le_div_of_nonneg_left h1u2 h1r2_pos h1z2_ge
    calc ‖deriv f z‖ * r
        ≤ ((1 - u ^ 2) / (1 - ‖z‖ ^ 2)) * r := mul_le_mul_of_nonneg_right hd hr₀
      _ ≤ ((1 - u ^ 2) / (1 - r ^ 2)) * r := mul_le_mul_of_nonneg_right hdiv hr₀
      _ = (1 - u ^ 2) * r / (1 - r ^ 2) := div_mul_eq_mul_div _ _ _
  have hmono : u + (1 - u ^ 2) * r / (1 - r ^ 2) ≤ v + (1 - v ^ 2) * r / (1 - r ^ 2) := by
    have hdiff : (v + (1 - v ^ 2) * r / (1 - r ^ 2)) - (u + (1 - u ^ 2) * r / (1 - r ^ 2)) =
        (v - u) * ((1 - r ^ 2) - (u + v) * r) / (1 - r ^ 2) := by
      field_simp [h1r2_pos.ne']
      ring
    have hnum_nonneg : 0 ≤ (v - u) * ((1 - r ^ 2) - (u + v) * r) := by
      refine mul_nonneg (sub_nonneg.mpr huv) ?_
      have huv2 : (u + v) * r ≤ 2 * r := mul_le_mul_of_nonneg_right (by linarith) hr₀
      linarith
    linarith [div_nonneg hnum_nonneg h1r2_pos.le]
  have hsimp : (1 - v ^ 2) * r / (1 - r ^ 2) = r * (1 - a ^ 2) / (1 + a * r) ^ 2 := by
    have hden2 : 1 + a * r ≠ 0 := by linarith [mul_comm r a]
    dsimp only [v]
    field_simp [h1r2_pos.ne', hden_pos.ne', hden2]
    ring
  linarith

end Papers.arxiv_2512_04768
