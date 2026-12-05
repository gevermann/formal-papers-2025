module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.Defs

/-!
# Bohr and Bohr–Rogosinski Inequalities for Concave Univalent Subordination

Formalization of Section 2 of Ahamed–Rahman (`arXiv:2508.00012`), establishing sharp Bohr-type and
Bohr–Rogosinski-type inequalities for sense-preserving $K$-quasiconformal harmonic mappings on
$\mathbb{D}$ whose analytic part is subordinate to a concave univalent function with a simple pole
at $p \in (0, 1)$.

## Main declarations

- `lemma_2_1`, `lemma_2_1_of_ball`, `lemma_2_2`: subordination and derivative-ratio Bohr tail
  inequalities (`N ≤ 1` and disk radius `R ∈ (0, 1]`).
- `bohrTailSum_one_le_concaveExtremal`: coefficient majorization of concave univalent maps by
  `Complex.concaveExtremal p` on `[0, p)`.
- `theorem_2_1`, `theorem_2_1_sharp`, `problem_2_1_resolution`: sharp harmonic Bohr inequality at
  radius `concaveBohrRadius K p` and sharpness via meromorphic $K$-quasiconformal harmonic
  mappings on `Metric.ball 0 1 \ {(p : ℂ)}`.
- `remark_K_eq_one_closed_form`: closed-form formula for `concaveBohrRadius 1 p`.
- `theorem_2_2`, `theorem_2_2_sharp`, `problem_2_2_resolution`: repaired harmonic Bohr–Rogosinski
  inequality with boundary term `‖φ 0‖ + Metric.infDist (φ 0) (frontier ...)` at radius
  `concaveBohrRogosinskiRadius K p`, together with extremal sharpness.
- `exists_harmonicConcaveSubordinate_witness`: joint intended-domain inhabitation check on
  `Metric.ball (0 : ℂ) 1`.

## Source correspondence

In `Aha-Rah-P3-21-07-2025.tex` (`arXiv:2508.00012`, lines 352–503):
- `\label{lem-2.1}`: `lemma_2_1` (repaired to `N ≤ 1`) and `lemma_2_1_of_ball`.
- `\label{lem-2.2}`: `lemma_2_2` (extended to `0 ≤ k`).
- `\label{thm-2.1}`: `bohrTailSum_one_le_concaveExtremal`, `theorem_2_1`, `theorem_2_1_sharp`,
  `problem_2_1_resolution`, and `remark_K_eq_one_closed_form` (Remark on $K = 1$).
- `\label{thm-2.2}`: `theorem_2_2`, `theorem_2_2_sharp`, `problem_2_2_resolution`.
- `\label{prob-2.1}`, `\label{prob-2.2}`: `problem_2_1_resolution`, `problem_2_2_resolution`.

## Formalization Notes

1. `\label{lem-2.1}` states the subordination majorant inequality for all `N ∈ ℕ`, whereas it
   fails for every `N ≥ 2`; `lemma_2_1` states the valid range `N ≤ 1`.
2. In `\label{thm-2.2}`, the displayed inequality omits `|\phi(0)| +` on the right-hand side
   (although the proof and introductory definition include it); `theorem_2_2` restores the
   `‖φ 0‖ +` term.
3. In the sharpness proofs of `\label{thm-2.1}` and `\label{thm-2.2}`, the extremal mapping
   $k_p + \overline{k \lambda k_p}$ has a simple pole at $p \in \mathbb{D}$ and is therefore a
   meromorphic $K$-quasiconformal harmonic mapping on $\mathbb{D} \setminus \{p\}$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_00012

/-! ### Subordination and derivative-ratio Bohr tail lemmas -/

section SubordinationAndDerivativeLemmas

/-- Subordination majorant inequality on the unit disk for tail order `N ≤ 1`:
if `h` and `g` are holomorphic on `Metric.ball 0 1` with `IsSubordinate h g`, then
`bohrTailSum h N r ≤ bohrTailSum g N r` for all `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem lemma_2_1 {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hsub : IsSubordinate h g)
    {N : ℕ} (hN : N ≤ 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum h N r ≤ bohrTailSum g N r :=
  hsub.bohrTailSum_le_of_le_one hh hg hN hr

/-- Ball-radius specialization of the subordination Bohr tail inequality: for `R ∈ (0, 1]`,
if `h` and `g` are holomorphic on `Metric.ball 0 R`, `IsSubordinate h g`, `0 ≤ r < R`, and
`r ≤ 1 / 3`, then `bohrTailSum h 1 r ≤ bohrTailSum g 1 r`. -/
theorem lemma_2_1_of_ball {h g : ℂ → ℂ} {R : ℝ} (hR : R ∈ Set.Ioc (0 : ℝ) 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hsub : IsSubordinate h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hr3 : r ≤ 1 / 3) :
    bohrTailSum h 1 r ≤ bohrTailSum g 1 r := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  exact IsSubordinate.bohrTailSum_one_le_of_ball hR.1 hR.2 hh hg
    ⟨ω, hω, fun z hz ↦ heq (ball_subset_ball hR.2 hz)⟩ hr0 hrR hr3

/-- Derivative-ratio Bohr tail inequality on the unit disk: if `h` and `g` are holomorphic on
`Metric.ball 0 1`, `0 ≤ k`, and `‖deriv g z‖ ≤ k * ‖deriv h z‖` on `Metric.ball 0 1`, then
`bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r` for all `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem lemma_2_2 {h g : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r :=
  bohrTailSum_one_le_mul_of_norm_deriv_le_unit hk hh hg hle hr

end SubordinationAndDerivativeLemmas

/-! ### Concave harmonic Bohr inequality, sharpness, and `K = 1` closed form -/

section ConcaveHarmonicBohr

private lemma bohrTailSum_one_concaveExtremal_eq {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) p) :
    bohrTailSum (concaveExtremal p) 1 r = r / ((1 - r / p) * (1 - p * r)) := by
  have hs := summable_bohrTailSum_of_ball
    (isConcaveUnivalent_concaveExtremal hp).differentiableOn_ball_pole 0 hr.1 hr.2
  have hrec := bohrTailSum_succ_add hs
  rw [zero_add, bohrTailSum_zero_eq_bohrMajorantSum, taylorCoeffZero_concaveExtremal_zero,
    norm_zero, zero_mul, add_zero] at hrec
  exact hrec.trans (bohrMajorantSum_concaveExtremal_eq hp hr)

/-- Bohr tail majorization by the concave extremal map: for every concave univalent function
`φ` with simple pole at `p ∈ (0, 1)` and every `r ∈ [0, p)`,
`bohrTailSum φ 1 r ≤ ‖deriv φ 0‖ * (r / ((1 - r / p) * (1 - p * r)))`. -/
theorem bohrTailSum_one_le_concaveExtremal {p r : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConcaveUnivalent p φ) (hr : r ∈ Set.Ico (0 : ℝ) p) :
    bohrTailSum φ 1 r ≤ ‖deriv φ 0‖ * (r / ((1 - r / p) * (1 - p * r))) := by
  have hp := hφ.mem_Ioo
  have h1mp2 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hs_φ := summable_bohrTailSum_of_ball hφ.differentiableOn_ball_pole 1 hr.1 hr.2
  have hs_ext := summable_bohrTailSum_of_ball
    (isConcaveUnivalent_concaveExtremal hp).differentiableOn_ball_pole 1 hr.1 hr.2
  have hterm : ∀ n : ℕ, ‖taylorCoeffZero φ (n + 1)‖ * r ^ (n + 1) ≤
      ‖deriv φ 0‖ * (‖taylorCoeffZero (concaveExtremal p) (n + 1)‖ * r ^ (n + 1)) := fun n ↦ by
    have hcoeff := norm_taylorCoeffZero_le_mul_norm_deriv_of_isConcaveUnivalent hφ
      (Nat.le_add_left 1 n)
    have hext : ‖taylorCoeffZero (concaveExtremal p) (n + 1)‖ =
        (1 - p ^ (2 * (n + 1))) / ((1 - p ^ 2) * p ^ n) := by
      rw [taylorCoeffZero_concaveExtremal_succ hp n, Complex.norm_real, Real.norm_of_nonneg]
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2.le))
        (mul_nonneg h1mp2.le (pow_nonneg hp.1.le n))
    rw [Nat.add_sub_cancel] at hcoeff
    rw [← hext, mul_comm _ ‖deriv φ 0‖] at hcoeff
    calc ‖taylorCoeffZero φ (n + 1)‖ * r ^ (n + 1)
        ≤ (‖deriv φ 0‖ * ‖taylorCoeffZero (concaveExtremal p) (n + 1)‖) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr.1 (n + 1))
      _ = ‖deriv φ 0‖ * (‖taylorCoeffZero (concaveExtremal p) (n + 1)‖ * r ^ (n + 1)) := by ring
  have htsum : bohrTailSum φ 1 r ≤ ‖deriv φ 0‖ * bohrTailSum (concaveExtremal p) 1 r := by
    rw [bohrTailSum_apply, bohrTailSum_apply, ← tsum_mul_left]
    exact hs_φ.tsum_le_tsum hterm (hs_ext.mul_left ‖deriv φ 0‖)
  exact htsum.trans
    (mul_le_mul_of_nonneg_left (bohrTailSum_one_concaveExtremal_eq hp hr).le (norm_nonneg _))

/-- Sharp Bohr inequality for sense-preserving $K$-quasiregular harmonic mappings
$f = h + \overline{g}$ on `Metric.ball 0 1` whose analytic part `h` is subordinate to a concave
univalent function `φ` with simple pole at `p ∈ (0, 1)`: for every
`r ∈ Set.Icc 0 (concaveBohrRadius K p)`, `harmonicBohrSum h g r` is bounded above by
`Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)})))`. -/
theorem theorem_2_1 {K p : ℝ} {φ h g : ℂ → ℂ}
    (hφ : IsConcaveUnivalent p φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (concaveBohrRadius K p)) :
    harmonicBohrSum h g r ≤
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := hφ.mem_Ioo
  have hrad := (concaveBohrRadius_spec hK hp).1
  have hlt3 : concaveBohrRadius K p < 1 / 3 := concaveBohrRadius_lt_one_third hK hp
  have hr_lt_p : r < p := hr.2.trans_lt hrad.2
  have hr_le3 : r ≤ 1 / 3 := hr.2.trans hlt3.le
  have hh_p : DifferentiableOn ℂ h (Metric.ball 0 p) := hh.mono (ball_subset_ball hp.2.le)
  have h_le_φ : bohrTailSum h 1 r ≤ bohrTailSum φ 1 r :=
    lemma_2_1_of_ball ⟨hp.1, hp.2.le⟩ hh_p hφ.differentiableOn_ball_pole hsub hr.1 hr_lt_p hr_le3
  have h_le_ext : bohrTailSum φ 1 r ≤ ‖deriv φ 0‖ * (r / ((1 - r / p) * (1 - p * r))) :=
    bohrTailSum_one_le_concaveExtremal hφ ⟨hr.1, hr_lt_p⟩
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hg_le_h : bohrTailSum g 1 r ≤ ((K - 1) / (K + 1)) * bohrTailSum h 1 r :=
    lemma_2_2 hk_nn hh hg (norm_deriv_le_of_isQuasiregularHarmonicOn isOpen_ball hf hh hg)
      ⟨hr.1, hr_le3⟩
  have hcoeff : 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]
    ring
  have h2K_nn : 0 ≤ 2 * K / (K + 1) := div_nonneg (by linarith) (by linarith)
  have heq_le : (2 * K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) ≤ p / (1 + p) ^ 2 := by
    have hle := (concaveBohrEquation_le_zero_iff hK hp ⟨hr.1, hr_lt_p⟩).mpr hr.2
    rw [concaveBohrEquation_def] at hle
    linarith
  calc harmonicBohrSum h g r
      = bohrTailSum h 1 r + bohrTailSum g 1 r := harmonicBohrSum_apply h g r
    _ ≤ bohrTailSum h 1 r + ((K - 1) / (K + 1)) * bohrTailSum h 1 r := add_le_add le_rfl hg_le_h
    _ = (2 * K / (K + 1)) * bohrTailSum h 1 r := by rw [← hcoeff]; ring
    _ ≤ (2 * K / (K + 1)) * (‖deriv φ 0‖ * (r / ((1 - r / p) * (1 - p * r)))) :=
        mul_le_mul_of_nonneg_left (h_le_φ.trans h_le_ext) h2K_nn
    _ = ‖deriv φ 0‖ * ((2 * K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r)))) := by ring
    _ ≤ ‖deriv φ 0‖ * (p / (1 + p) ^ 2) := mul_le_mul_of_nonneg_left heq_le (norm_nonneg _)
    _ = p / (1 + p) ^ 2 * ‖deriv φ 0‖ := mul_comm _ _
    _ ≤ Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) :=
        hφ.le_infDist_frontier

/-- Sharpness of `concaveBohrRadius K p` (`1 ≤ K`, `p ∈ (0, 1)`): for every `‖lam‖ = 1` and
`r ∈ Set.Ioo (concaveBohrRadius K p) p`, the meromorphic extremal harmonic mapping
`f z = k_p z + conj (k * lam * k_p z)` (`k = (K - 1) / (K + 1)`) is $K$-quasiconformal harmonic on
`Metric.ball 0 1 \ {(p : ℂ)}` and exceeds the boundary distance at radius `r`. -/
theorem theorem_2_1_sharp {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {lam : ℂ}
    (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (concaveBohrRadius K p) p) :
    let φ : ℂ → ℂ := concaveExtremal p
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * φ z
    let f : ℂ → ℂ := fun z ↦ φ z + starRingEnd ℂ (g z)
    IsConcaveUnivalent p φ ∧ IsSubordinate φ φ ∧
      IsQuasiconformalHarmonicOn K f (Metric.ball 0 1 \ {(p : ℂ)})
        (f '' (Metric.ball 0 1 \ {(p : ℂ)})) ∧
      Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) <
        harmonicBohrSum φ g r := by
  dsimp only
  have hconc := isConcaveUnivalent_concaveExtremal hp
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul (isOpen_ball.sdiff isClosed_singleton)
    hconc.differentiableOn hconc.injOn hK hlam
  refine ⟨hconc, IsSubordinate.refl _, hqc, ?_⟩
  have hrad := (concaveBohrRadius_spec hK hp).1
  have hr0 : 0 ≤ r := (hrad.1.trans hr.1).le
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hc_norm : ‖(((K - 1) / (K + 1) : ℝ) : ℂ) * lam‖ = (K - 1) / (K + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nn, hlam, mul_one]
  have hg_sum : bohrTailSum (fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * concaveExtremal p z)
      1 r = ((K - 1) / (K + 1)) * bohrTailSum (concaveExtremal p) 1 r := by
    have hmul := bohrTailSum_const_mul (c := (((K - 1) / (K + 1) : ℝ) : ℂ) * lam)
      hp.1 hconc.differentiableOn_ball_pole 1 r
    simpa only [mul_assoc, hc_norm] using hmul
  have hcoeff : 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]
    ring
  have hpos := (concaveBohrEquation_pos_iff hK hp ⟨hr0, hr.2⟩).mpr hr.1
  rw [concaveBohrEquation_def] at hpos
  rw [concaveExtremal_zero, infDist_frontier_concaveExtremal hp, harmonicBohrSum_apply,
    hg_sum, bohrTailSum_one_concaveExtremal_eq hp ⟨hr0, hr.2⟩]
  have hsum_eq : r / ((1 - r / p) * (1 - p * r)) +
      ((K - 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) =
      (2 * K / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) := by
    rw [← hcoeff]
    ring
  linarith

/-- Affirmative resolution of the concave harmonic Bohr radius problem: for `1 ≤ K` and
`p ∈ (0, 1)`, `concaveBohrRadius K p ∈ (0, p)` solves `concaveBohrEquation K p r = 0` and is the
sharp Bohr radius for $K$-quasiconformal harmonic mappings with analytic part subordinate to
a function in `IsConcaveUnivalent p`. -/
theorem problem_2_1_resolution {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) p, concaveBohrEquation K p r₀ = 0 ∧
      (∀ {φ h g : ℂ → ℂ},
        IsConcaveUnivalent p φ → IsSubordinate h φ →
        DifferentiableOn ℂ h (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        ∀ r ∈ Set.Icc (0 : ℝ) r₀,
          harmonicBohrSum h g r ≤
            Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)})))) ∧
      (∀ r ∈ Set.Ioo r₀ p, ∀ lam : ℂ, ‖lam‖ = 1 →
        let φ : ℂ → ℂ := concaveExtremal p
        let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * φ z
        let f : ℂ → ℂ := fun z ↦ φ z + starRingEnd ℂ (g z)
        IsConcaveUnivalent p φ ∧ IsSubordinate φ φ ∧
          IsQuasiconformalHarmonicOn K f (Metric.ball 0 1 \ {(p : ℂ)})
            (f '' (Metric.ball 0 1 \ {(p : ℂ)})) ∧
          Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) <
            harmonicBohrSum φ g r) :=
  ⟨concaveBohrRadius K p, (concaveBohrRadius_spec hK hp).1, (concaveBohrRadius_spec hK hp).2,
    fun hφ hsub hh hg hf r hr ↦ theorem_2_1 hφ hsub hh hg hf (r := r) hr,
    fun r hr lam hlam ↦ theorem_2_1_sharp hK hp (lam := lam) hlam (r := r) hr⟩

/-- Closed-form identification of the conformal (`K = 1`) concave Bohr radius: for `p ∈ (0, 1)`,
`r₀ = (1 + 1 / p + p) - (Real.sqrt p + 1 / Real.sqrt p) * Real.sqrt (p + 1 / p)` belongs to
`(0, p)`, satisfies `p * r₀ ^ 2 - 2 * (1 + p + p ^ 2) * r₀ + p = 0`, solves
`concaveBohrEquation 1 p r₀ = 0`, and equals `concaveBohrRadius 1 p`. -/
theorem remark_K_eq_one_closed_form {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let r₀ : ℝ := (1 + 1 / p + p) - (Real.sqrt p + 1 / Real.sqrt p) * Real.sqrt (p + 1 / p)
    r₀ ∈ Set.Ioo (0 : ℝ) p ∧
      p * r₀ ^ 2 - 2 * (1 + p + p ^ 2) * r₀ + p = 0 ∧
      concaveBohrEquation 1 p r₀ = 0 ∧
      r₀ = concaveBohrRadius 1 p := by
  dsimp only
  have hp0 : 0 < p := hp.1
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hS : 0 < p + 1 / p := add_pos hp0 (div_pos one_pos hp0)
  let A : ℝ := 1 + 1 / p + p
  let B : ℝ := (Real.sqrt p + 1 / Real.sqrt p) * Real.sqrt (p + 1 / p)
  let r₀ : ℝ := A - B
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hsp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hS_sq : Real.sqrt (p + 1 / p) * Real.sqrt (p + 1 / p) = p + 1 / p :=
    Real.mul_self_sqrt hS.le
  have hB_sq : B ^ 2 = A ^ 2 - 1 := by
    have h1 : (Real.sqrt p + 1 / Real.sqrt p) ^ 2 = p + 2 + 1 / p := by
      calc (Real.sqrt p + 1 / Real.sqrt p) ^ 2
          = Real.sqrt p * Real.sqrt p + 2 * (Real.sqrt p * (1 / Real.sqrt p)) +
            1 / (Real.sqrt p * Real.sqrt p) := by ring
        _ = p + 2 + 1 / p := by rw [hsp_sq, mul_one_div_cancel hsp.ne', mul_one]
    have h2 : B ^ 2 = (Real.sqrt p + 1 / Real.sqrt p) ^ 2 *
        (Real.sqrt (p + 1 / p) * Real.sqrt (p + 1 / p)) := by dsimp [B]; ring
    rw [h2, h1, hS_sq]
    dsimp [A]
    field_simp [hp0.ne']
    ring
  have hr₀_pos : 0 < r₀ := by
    have hlt : B < A := by nlinarith
    dsimp [r₀]
    linarith
  have hr₀_lt_p : r₀ < p := by
    have h1p_pos : 0 < 1 + 1 / p := add_pos one_pos (div_pos one_pos hp0)
    have hdiff : B ^ 2 - (1 + 1 / p) ^ 2 = (p + 1) ^ 2 := by
      rw [hB_sq]
      dsimp [A]
      field_simp [hp0.ne']
      ring
    have hlt : 1 + 1 / p < B := by nlinarith [sq_pos_of_pos (by linarith : 0 < p + 1)]
    dsimp [r₀, A]
    linarith
  have hquad : p * r₀ ^ 2 - 2 * (1 + p + p ^ 2) * r₀ + p = 0 := by
    have hA_eq : 1 + p + p ^ 2 = p * A := by dsimp [A]; field_simp [hp0.ne']; ring
    have hr_sq : r₀ ^ 2 - 2 * A * r₀ + 1 = 0 := by
      dsimp [r₀]
      linarith [hB_sq]
    rw [hA_eq]
    calc p * r₀ ^ 2 - 2 * (p * A) * r₀ + p
        = p * (r₀ ^ 2 - 2 * A * r₀ + 1) := by ring
      _ = 0 := by rw [hr_sq, mul_zero]
  have hden1 : 0 < 1 - r₀ / p := sub_pos.mpr ((div_lt_one hp0).mpr hr₀_lt_p)
  have hden2 : 0 < 1 - p * r₀ := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr₀_pos, hr₀_lt_p])
  have heq_bohr : concaveBohrEquation 1 p r₀ = 0 := by
    rw [concaveBohrEquation_def]
    have hden_eq : (1 - r₀ / p) * (1 - p * r₀) = (1 + p) ^ 2 * r₀ / p := by
      have hid : p * (1 - r₀ / p) * (1 - p * r₀) - (1 + p) ^ 2 * r₀ =
          p * r₀ ^ 2 - 2 * (1 + p + p ^ 2) * r₀ + p := by
        field_simp [hp0.ne']
        ring
      have h0 : p * (1 - r₀ / p) * (1 - p * r₀) = (1 + p) ^ 2 * r₀ := by linarith [hid, hquad]
      field_simp [hp0.ne']
      linarith
    have hratio : r₀ / ((1 - r₀ / p) * (1 - p * r₀)) = p / (1 + p) ^ 2 := by
      rw [hden_eq]
      have hp1_ne : (1 + p) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith)).ne'
      field_simp [hr₀_pos.ne', hp0.ne', hp1_ne]
    rw [hratio]
    norm_num
  exact ⟨⟨hr₀_pos, hr₀_lt_p⟩, hquad, heq_bohr,
    concaveBohrRadius_unique le_rfl hp ⟨hr₀_pos, hr₀_lt_p⟩ heq_bohr⟩

end ConcaveHarmonicBohr

/-! ### Concave harmonic Bohr–Rogosinski inequality and sharpness -/

section ConcaveHarmonicBohrRogosinski

private lemma norm_le_norm_zero_add_bohrTailSum_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖h z‖ ≤ ‖h 0‖ + bohrTailSum h 1 ‖z‖ := by
  have hsum_z : HasSum (fun n : ℕ ↦ taylorCoeffZero h n * z ^ n) (h z) :=
    hasSum_taylorCoeffZero_mul_pow hh hz
  have hsum_tail : HasSum (fun n : ℕ ↦ taylorCoeffZero h (n + 1) * z ^ (n + 1))
      (h z - ∑ k ∈ Finset.range 1, taylorCoeffZero h k * z ^ k) :=
    (hasSum_nat_add_iff' 1).mpr hsum_z
  have hpart : ∑ k ∈ Finset.range 1, taylorCoeffZero h k * z ^ k = h 0 := by
    rw [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one]
  rw [hpart] at hsum_tail
  have hs_tail := summable_bohrTailSum_of_ball hh 1 (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have hs_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1) * z ^ (n + 1)‖) := by
    refine hs_tail.congr fun n ↦ ?_
    rw [norm_mul, norm_pow]
  have hsub_le : ‖h z - h 0‖ ≤ bohrTailSum h 1 ‖z‖ := by
    rw [← hsum_tail.tsum_eq, bohrTailSum_apply]
    refine (norm_tsum_le_tsum_norm hs_norm).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_mul, norm_pow]
  calc ‖h z‖ = ‖h 0 + (h z - h 0)‖ := by ring_nf
    _ ≤ ‖h 0‖ + ‖h z - h 0‖ := norm_add_le _ _
    _ ≤ ‖h 0‖ + bohrTailSum h 1 ‖z‖ := add_le_add le_rfl hsub_le

/-- Repaired Bohr–Rogosinski inequality for sense-preserving $K$-quasiregular harmonic mappings
$f = h + \overline{g}$ on `Metric.ball 0 1` whose analytic part `h` is subordinate to a concave
univalent function `φ` with simple pole at `p ∈ (0, 1)`: for every `z : ℂ` with
`‖z‖ ≤ concaveBohrRogosinskiRadius K p`, `harmonicBohrRogosinskiSum h g z` is bounded above by
`‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)})))`. -/
theorem theorem_2_2 {K p : ℝ} {φ h g : ℂ → ℂ}
    (hφ : IsConcaveUnivalent p φ) (hsub : IsSubordinate h φ)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {z : ℂ} (hz : ‖z‖ ≤ concaveBohrRogosinskiRadius K p) :
    harmonicBohrRogosinskiSum h g z ≤
      ‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := hφ.mem_Ioo
  have hrad := (concaveBohrRogosinskiRadius_spec hK hp).1
  have hlt3 : concaveBohrRogosinskiRadius K p < 1 / 3 :=
    concaveBohrRogosinskiRadius_lt_one_third hK hp
  have hr_lt_p : ‖z‖ < p := hz.trans_lt hrad.2
  have hr_le3 : ‖z‖ ≤ 1 / 3 := hz.trans hlt3.le
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hr_lt_p.trans hp.2)
  have h0_eq : h 0 = φ 0 := hsub.map_zero_eq
  have hnorm_le : ‖h z‖ ≤ ‖φ 0‖ + bohrTailSum h 1 ‖z‖ := by
    simpa only [h0_eq] using norm_le_norm_zero_add_bohrTailSum_one hh hz_ball
  have hh_p : DifferentiableOn ℂ h (Metric.ball 0 p) := hh.mono (ball_subset_ball hp.2.le)
  have h_le_φ : bohrTailSum h 1 ‖z‖ ≤ bohrTailSum φ 1 ‖z‖ :=
    lemma_2_1_of_ball ⟨hp.1, hp.2.le⟩ hh_p hφ.differentiableOn_ball_pole hsub (norm_nonneg z)
      hr_lt_p hr_le3
  have h_le_ext : bohrTailSum φ 1 ‖z‖ ≤ ‖deriv φ 0‖ * (‖z‖ / ((1 - ‖z‖ / p) * (1 - p * ‖z‖))) :=
    bohrTailSum_one_le_concaveExtremal hφ ⟨norm_nonneg z, hr_lt_p⟩
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hg_le_h : bohrTailSum g 1 ‖z‖ ≤ ((K - 1) / (K + 1)) * bohrTailSum h 1 ‖z‖ :=
    lemma_2_2 hk_nn hh hg (norm_deriv_le_of_isQuasiregularHarmonicOn isOpen_ball hf hh hg)
      ⟨norm_nonneg z, hr_le3⟩
  have hcoeff : 1 + 1 + (K - 1) / (K + 1) = (3 * K + 1) / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]
    ring
  have h3K_nn : 0 ≤ (3 * K + 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have heq_le : ((3 * K + 1) / (K + 1)) * (‖z‖ / ((1 - ‖z‖ / p) * (1 - p * ‖z‖))) ≤
      p / (1 + p) ^ 2 := by
    have hle := (concaveBohrRogosinskiEquation_le_zero_iff hK hp ⟨norm_nonneg z, hr_lt_p⟩).mpr hz
    rw [concaveBohrRogosinskiEquation_def] at hle
    linarith
  calc harmonicBohrRogosinskiSum h g z
      = ‖h z‖ + (bohrTailSum h 1 ‖z‖ + bohrTailSum g 1 ‖z‖) := by
        rw [harmonicBohrRogosinskiSum_apply, harmonicBohrSum_apply]
    _ ≤ (‖φ 0‖ + bohrTailSum h 1 ‖z‖) +
          (bohrTailSum h 1 ‖z‖ + ((K - 1) / (K + 1)) * bohrTailSum h 1 ‖z‖) :=
        add_le_add hnorm_le (add_le_add le_rfl hg_le_h)
    _ = ‖φ 0‖ + ((3 * K + 1) / (K + 1)) * bohrTailSum h 1 ‖z‖ := by rw [← hcoeff]; ring
    _ ≤ ‖φ 0‖ + ((3 * K + 1) / (K + 1)) *
          (‖deriv φ 0‖ * (‖z‖ / ((1 - ‖z‖ / p) * (1 - p * ‖z‖)))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_le_φ.trans h_le_ext) h3K_nn)
    _ = ‖φ 0‖ + ‖deriv φ 0‖ *
          (((3 * K + 1) / (K + 1)) * (‖z‖ / ((1 - ‖z‖ / p) * (1 - p * ‖z‖)))) := by ring
    _ ≤ ‖φ 0‖ + ‖deriv φ 0‖ * (p / (1 + p) ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left heq_le (norm_nonneg _))
    _ = ‖φ 0‖ + p / (1 + p) ^ 2 * ‖deriv φ 0‖ := by rw [mul_comm ‖deriv φ 0‖]
    _ ≤ ‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) :=
        add_le_add le_rfl hφ.le_infDist_frontier

/-- Sharpness of `concaveBohrRogosinskiRadius K p` (`1 ≤ K`, `p ∈ (0, 1)`): for every `‖lam‖ = 1`
and `r ∈ Set.Ioo (concaveBohrRogosinskiRadius K p) p`, the meromorphic extremal harmonic mapping
`f z = k_p z + conj (k * lam * k_p z)` (`k = (K - 1) / (K + 1)`) is $K$-quasiconformal harmonic on
`Metric.ball 0 1 \ {(p : ℂ)}` and exceeds `‖k_p 0‖ + Metric.infDist (k_p 0) (frontier ...)` at
`z = (r : ℂ)`. -/
theorem theorem_2_2_sharp {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {lam : ℂ}
    (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (concaveBohrRogosinskiRadius K p) p) :
    let φ : ℂ → ℂ := concaveExtremal p
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * φ z
    let f : ℂ → ℂ := fun z ↦ φ z + starRingEnd ℂ (g z)
    IsConcaveUnivalent p φ ∧ IsSubordinate φ φ ∧
      IsQuasiconformalHarmonicOn K f (Metric.ball 0 1 \ {(p : ℂ)})
        (f '' (Metric.ball 0 1 \ {(p : ℂ)})) ∧
      ‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) <
        harmonicBohrRogosinskiSum φ g (r : ℂ) := by
  dsimp only
  have hconc := isConcaveUnivalent_concaveExtremal hp
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul (isOpen_ball.sdiff isClosed_singleton)
    hconc.differentiableOn hconc.injOn hK hlam
  refine ⟨hconc, IsSubordinate.refl _, hqc, ?_⟩
  have hrad := (concaveBohrRogosinskiRadius_spec hK hp).1
  have hr0 : 0 ≤ r := (hrad.1.trans hr.1).le
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hden1 : 0 < 1 - r / p := sub_pos.mpr ((div_lt_one hp.1).mpr hr.2)
  have hden2 : 0 < 1 - p * r := sub_pos.mpr (by nlinarith [hp.1, hp.2, hr0, hr.2])
  have hval_nn : 0 ≤ r / ((1 - r / p) * (1 - p * r)) :=
    div_nonneg hr0 (mul_pos hden1 hden2).le
  have hnorm_φr : ‖concaveExtremal p (r : ℂ)‖ = r / ((1 - r / p) * (1 - p * r)) := by
    rw [concaveExtremal_apply]
    have hcast : (r : ℂ) / ((1 - (r : ℂ) / (p : ℂ)) * (1 - (p : ℂ) * (r : ℂ))) =
        ((r / ((1 - r / p) * (1 - p * r)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hval_nn]
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hc_norm : ‖(((K - 1) / (K + 1) : ℝ) : ℂ) * lam‖ = (K - 1) / (K + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nn, hlam, mul_one]
  have hg_sum : bohrTailSum (fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * concaveExtremal p z)
      1 r = ((K - 1) / (K + 1)) * bohrTailSum (concaveExtremal p) 1 r := by
    have hmul := bohrTailSum_const_mul (c := (((K - 1) / (K + 1) : ℝ) : ℂ) * lam)
      hp.1 hconc.differentiableOn_ball_pole 1 r
    simpa only [mul_assoc, hc_norm] using hmul
  have hcoeff : 1 + 1 + (K - 1) / (K + 1) = (3 * K + 1) / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]
    ring
  have hpos := (concaveBohrRogosinskiEquation_pos_iff hK hp ⟨hr0, hr.2⟩).mpr hr.1
  rw [concaveBohrRogosinskiEquation_def] at hpos
  rw [concaveExtremal_zero, norm_zero, zero_add, infDist_frontier_concaveExtremal hp,
    harmonicBohrRogosinskiSum_apply, harmonicBohrSum_apply, hnorm_r, hnorm_φr, hg_sum,
    bohrTailSum_one_concaveExtremal_eq hp ⟨hr0, hr.2⟩]
  have hsum_eq : r / ((1 - r / p) * (1 - p * r)) +
      (r / ((1 - r / p) * (1 - p * r)) +
        ((K - 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r)))) =
      ((3 * K + 1) / (K + 1)) * (r / ((1 - r / p) * (1 - p * r))) := by
    rw [← hcoeff]
    ring
  linarith

/-- Affirmative resolution of the concave harmonic Bohr–Rogosinski radius problem: for `1 ≤ K`
and `p ∈ (0, 1)`, `concaveBohrRogosinskiRadius K p ∈ (0, p)` solves
`concaveBohrRogosinskiEquation K p r = 0` and is the sharp Bohr–Rogosinski radius for
$K$-quasiconformal harmonic mappings with analytic part subordinate to `IsConcaveUnivalent p`. -/
theorem problem_2_2_resolution {K p : ℝ} (hK : 1 ≤ K) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) p, concaveBohrRogosinskiEquation K p r₀ = 0 ∧
      (∀ {φ h g : ℂ → ℂ},
        IsConcaveUnivalent p φ → IsSubordinate h φ →
        DifferentiableOn ℂ h (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        ∀ z : ℂ, ‖z‖ ≤ r₀ →
          harmonicBohrRogosinskiSum h g z ≤
            ‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)})))) ∧
      (∀ r ∈ Set.Ioo r₀ p, ∀ lam : ℂ, ‖lam‖ = 1 →
        let φ : ℂ → ℂ := concaveExtremal p
        let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * φ z
        let f : ℂ → ℂ := fun z ↦ φ z + starRingEnd ℂ (g z)
        IsConcaveUnivalent p φ ∧ IsSubordinate φ φ ∧
          IsQuasiconformalHarmonicOn K f (Metric.ball 0 1 \ {(p : ℂ)})
            (f '' (Metric.ball 0 1 \ {(p : ℂ)})) ∧
          ‖φ 0‖ + Metric.infDist (φ 0) (frontier (φ '' (Metric.ball 0 1 \ {(p : ℂ)}))) <
            harmonicBohrRogosinskiSum φ g (r : ℂ)) :=
  ⟨concaveBohrRogosinskiRadius K p, (concaveBohrRogosinskiRadius_spec hK hp).1,
    (concaveBohrRogosinskiRadius_spec hK hp).2,
    fun hφ hsub hh hg hf z hz ↦ theorem_2_2 hφ hsub hh hg hf (z := z) hz,
    fun r hr lam hlam ↦ theorem_2_2_sharp hK hp (lam := lam) hlam (r := r) hr⟩

end ConcaveHarmonicBohrRogosinski

/-! ### Joint non-vacuity check on `Metric.ball (0 : ℂ) 1` -/

section NonVacuityWitness

/-- Intended-domain joint inhabitation check for `theorem_2_1` and `theorem_2_2`: for every
`1 ≤ K` and `p ∈ (0, 1)`, there exist `φ`, `h`, `g` satisfying all unit-disk analyticity,
subordination, concave univalence, and $K$-quasiconformal harmonic hypotheses simultaneously. -/
theorem exists_harmonicConcaveSubordinate_witness {K p : ℝ} (hK : 1 ≤ K)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (φ h g : ℂ → ℂ) (Ω' : Set ℂ),
      IsConcaveUnivalent p φ ∧ IsSubordinate h φ ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z))
        (Metric.ball 0 1) Ω' := by
  let φ : ℂ → ℂ := concaveExtremal p
  let ω : ℂ → ℂ := fun z ↦ ((p / 2 : ℝ) : ℂ) * z
  let h : ℂ → ℂ := fun z ↦ φ (ω z)
  let α : ℂ := (((K - 1) / (K + 1) : ℝ) : ℂ) * (1 : ℂ)
  let g : ℂ → ℂ := fun z ↦ α * h z
  let f : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
  have hp2_pos : 0 < p / 2 := half_pos hp.1
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := differentiableOn_id.const_mul _
  have hω_maps_p : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 p) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [ω]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le]
    nlinarith [norm_nonneg z]
  have hω_maps_1 : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun _ hz ↦ ball_subset_ball hp.2.le (hω_maps_p hz)
  have hω_schwarz : IsSchwarzMap ω :=
    isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps_1, mul_zero _⟩
  have hconc := isConcaveUnivalent_concaveExtremal hp
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hconc.differentiableOn_ball_pole.comp hω_diff hω_maps_p
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hh_diff.const_mul α
  have hsub : IsSubordinate h φ := isSubordinate_iff.mpr ⟨ω, hω_schwarz, fun _ _ ↦ rfl⟩
  have hinj_h : Set.InjOn h (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hm₁ : ω z₁ ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := by
      have h1 := hω_maps_p hz₁
      refine ⟨ball_subset_ball hp.2.le h1, fun hzp ↦ ?_⟩
      rw [mem_ball_zero_iff, hzp, Complex.norm_real, Real.norm_of_nonneg hp.1.le] at h1
      exact lt_irrefl p h1
    have hm₂ : ω z₂ ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} := by
      have h2 := hω_maps_p hz₂
      refine ⟨ball_subset_ball hp.2.le h2, fun hzp ↦ ?_⟩
      rw [mem_ball_zero_iff, hzp, Complex.norm_real, Real.norm_of_nonneg hp.1.le] at h2
      exact lt_irrefl p h2
    have hω_eq := hconc.injOn hm₁ hm₂ heq
    have hp2C : ((p / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp2_pos.ne'
    exact mul_left_cancel₀ hp2C hω_eq
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh_diff hinj_h hK
    (lam := 1) norm_one
  exact ⟨φ, h, g, f '' Metric.ball 0 1, hconc, hsub, hh_diff, hg_diff, hqc⟩

end NonVacuityWitness

end Papers.arxiv_2508_00012
