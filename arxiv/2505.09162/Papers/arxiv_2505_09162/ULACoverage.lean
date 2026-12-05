module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Bozkurt, Hasan Atalay Gunel, Mohaned
   Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb, "Theoretical and Experimental Assessment
   of Large Beam Codebook at mmWave Devices: How Much is Enough?", arXiv:2505.09162 (v1),
   https://arxiv.org/abs/2505.09162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09162.SystemModel
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# ULA Angular Coverage of a Steering Vector (`arXiv:2505.09162v1`, Section III-A)

This module formalizes Section III-A of Bozkurt et al. (`arXiv:2505.09162v1`), including:

* Strict monotonicity (`strictAntiOn_sinc_Icc`) and unique root properties of
  $\mathrm{sinc}(\alpha) = \sin(\alpha)/\alpha$ on $[0, \pi]$ (reusing
  `PaperLib.Analysis.SpecialFunctions.Sinc`).
* The auxiliary function $f_\gamma(\alpha) = 1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma}$
  (Eqs. (14)–(16)), its first and second derivatives (Eqs. (18)–(19)), and its exact identity
  $f_\gamma(\alpha) = \frac{\alpha^2}{2} (\mathrm{sinc}(\alpha / 2)^2 - 1/\gamma)$.
* Existence, positivity, and minimality of the smallest strictly positive root $\alpha^*(\gamma)$
  of $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$.
* **Lemma 1** (`lemma1_ula_phase_coverage`): for $\gamma > 1$ and $N \ge 1$ (including $N > 6$),
  the alignment inequality $\cos(z) - \frac{\gamma}{N^2}(\cos(Nz) - 1) - 1 \ge 0$ (Eq. (11)) and
  the array gain threshold $\mathrm{ulaGainRatio}(N, z) \ge 1/\gamma$ hold for all
  $z \in [-\alpha^*(\gamma)/N, \alpha^*(\gamma)/N]$.
* Critical-root analysis (`ulaAuxFunc_second_deriv_neg_of_nonzero_critical_root` and
  `exists_gamma_nonzero_local_max_root`): no nonzero root of $f_\gamma$ is a local minimum, while
  for a concrete $\gamma > 1$ there exists a nonzero tangent local-maximum root (erratum to the
  intermediate claim in the proof of Lemma 1, Eqs. (20)–(21), `How_much_V7_subm.tex:294-305`).
* **Remark 1** (`remark1_at_least_three_roots`, `remark1_exact_three_roots_of_le_pi_sq`,
  `remark1_exact_three_roots_of_le_two_pi`, `remark1_exact_three_roots_of_dB_le_eight`):
  for $\gamma > 1$, $f_\gamma$ has at least three roots
  $\{-\alpha^*(\gamma), 0, \alpha^*(\gamma)\}$, and when $1 < \gamma \le \pi^2$ (covering both
  $\gamma \le 2\pi$ and $\gamma_{\mathrm{dB}} \le 8$ dB), it has **exactly three real roots** and
  $\{\alpha \in \mathbb{R} \mid f_\gamma(\alpha) \ge 0\} = [-\alpha^*(\gamma), \alpha^*(\gamma)]$.
* The ULA angular coverage bounds $[\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$
  (Eqs. (22)–(25)) across the entire visibility interval $[-\pi/2, \pi/2]$ without artificial
  interior endpoint restrictions, strict monotonicity of coverage width in $|\theta|$, and
  **Remark 2** (`GratingLobeSpacingBound` and `no_grating_lobe_of_gratingLobeSpacingBound`,
  Eq. (26)).
-/

@[expose] public section

namespace Papers.arxiv_2505_09162

open Real Set

/-! ## Sinc Monotonicity and Unique Root on $[0, \pi]$ -/

private theorem hasDerivAt_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
  Real.hasDerivAt_sinc_of_ne_zero hx

/-- The derivative of $\mathrm{sinc}$ is strictly negative on $(0, \pi]$ (Section III-B, p. 5). -/
theorem deriv_sinc_neg_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 Real.pi) :
    deriv Real.sinc x < 0 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [(Real.hasDerivAt_sinc_of_ne_zero (ne_of_gt Real.pi_pos)).deriv,
      Real.cos_pi, Real.sin_pi]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hpi)
  · exact Real.deriv_sinc_neg_of_mem_Ioo ⟨hx.1, hlt⟩

/-- The function $\mathrm{sinc}(\alpha)$ is strictly decreasing on $[0, \pi]$
(from `PaperLib.Analysis.SpecialFunctions.Sinc`). -/
theorem strictAntiOn_sinc_Icc : StrictAntiOn Real.sinc (Set.Icc 0 Real.pi) :=
  Real.strictAntiOn_sinc_Icc

private theorem sinc_pi : Real.sinc Real.pi = 0 :=
  Real.sinc_pi

private theorem sinc_nonneg_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    0 ≤ Real.sinc α :=
  Real.sinc_nonneg_of_abs_le_pi (by rw [abs_of_nonneg hα.1]; exact hα.2)

/-- For all $\alpha \in \mathbb{R}$,
$\mathrm{sinc}(|\alpha|) = \mathrm{sinc}(\alpha)$. -/
theorem sinc_abs_eq_sinc (α : ℝ) : Real.sinc |α| = Real.sinc α := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sinc_neg]

/-- For every target $c \in (0, 1)$, there exists a root $\alpha \in (0, \pi)$ with
$\mathrm{sinc}(\alpha) = c$. -/
theorem exists_sinc_eq_of_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ α ∈ Set.Ioo 0 Real.pi, Real.sinc α = c := by
  have hivt :
      c ∈ Real.sinc '' Set.Icc 0 Real.pi := by
    apply intermediate_value_Icc' (le_of_lt Real.pi_pos) Real.continuous_sinc.continuousOn
    rw [sinc_pi, Real.sinc_zero]
    exact ⟨le_of_lt hc0, le_of_lt hc1⟩
  rcases hivt with ⟨α, hα, hval⟩
  refine ⟨α, ⟨?_, ?_⟩, hval⟩
  · rcases eq_or_lt_of_le hα.1 with rfl | hpos
    · rw [Real.sinc_zero] at hval
      linarith
    · exact hpos
  · rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · rw [sinc_pi] at hval
      linarith
    · exact hlt

/-- The root of $\mathrm{sinc}(\alpha) = c$ in $[0, \pi]$ for $c \in (0, 1)$, selected via
`Classical.choose`. -/
noncomputable def sincRootIcc (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c < 1 then Classical.choose (exists_sinc_eq_of_mem_Ioo h.1 h.2) else 0

theorem sincRootIcc_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    sincRootIcc c ∈ Set.Ioo 0 Real.pi := by
  have h : 0 < c ∧ c < 1 := ⟨hc0, hc1⟩
  simp only [sincRootIcc, h]
  exact (Classical.choose_spec (exists_sinc_eq_of_mem_Ioo hc0 hc1)).1

theorem sincRootIcc_mem_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    sincRootIcc c ∈ Set.Icc 0 Real.pi :=
  Set.Ioo_subset_Icc_self (sincRootIcc_mem_Ioo hc0 hc1)

@[simp]
theorem sinc_sincRootIcc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Real.sinc (sincRootIcc c) = c := by
  have h : 0 < c ∧ c < 1 := ⟨hc0, hc1⟩
  simp only [sincRootIcc, h]
  exact (Classical.choose_spec (exists_sinc_eq_of_mem_Ioo hc0 hc1)).2

/-- Uniqueness of the root of $\mathrm{sinc}(\alpha) = c$ in $[0, \pi]$: for $c \in (0, 1)$
and $\alpha \in [0, \pi]$,
$\mathrm{sinc}(\alpha) = c \iff \alpha = \mathrm{sincRootIcc}(c)$. -/
theorem sinc_eq_iff_eq_sincRootIcc {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hα : α ∈ Set.Icc 0 Real.pi) :
    Real.sinc α = c ↔ α = sincRootIcc c := by
  constructor
  · intro h
    have hroot := sincRootIcc_mem_Icc hc0 hc1
    rcases lt_trichotomy α (sincRootIcc c) with hlt | rfl | hgt
    · have := strictAntiOn_sinc_Icc hα hroot hlt
      rw [h, sinc_sincRootIcc hc0 hc1] at this
      exact False.elim (lt_irrefl _ this)
    · rfl
    · have := strictAntiOn_sinc_Icc hroot hα hgt
      rw [h, sinc_sincRootIcc hc0 hc1] at this
      exact False.elim (lt_irrefl _ this)
  · rintro rfl
    exact sinc_sincRootIcc hc0 hc1

/-- On $[0, \pi]$, $\mathrm{sinc}(\alpha) \ge c \iff \alpha \le \mathrm{sincRootIcc}(c)$. -/
theorem le_sinc_iff_le_sincRootIcc {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hα : α ∈ Set.Icc 0 Real.pi) :
    c ≤ Real.sinc α ↔ α ≤ sincRootIcc c := by
  have hroot := sincRootIcc_mem_Icc hc0 hc1
  have hiff := strictAntiOn_sinc_Icc.le_iff_ge hroot hα
  rwa [sinc_sincRootIcc hc0 hc1] at hiff

/-- On $[0, \pi]$, $\mathrm{sinc}(\alpha) > c \iff \alpha < \mathrm{sincRootIcc}(c)$. -/
theorem lt_sinc_iff_lt_sincRootIcc {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hα : α ∈ Set.Icc 0 Real.pi) :
    c < Real.sinc α ↔ α < sincRootIcc c := by
  have hroot := sincRootIcc_mem_Icc hc0 hc1
  have hiff := strictAntiOn_sinc_Icc.lt_iff_gt hroot hα
  rwa [sinc_sincRootIcc hc0 hc1] at hiff

/-- For all $\alpha \in [-\mathrm{sincRootIcc}(c), \mathrm{sincRootIcc}(c)]$,
$\mathrm{sinc}(\alpha) \ge c$. -/
theorem le_sinc_of_mem_Icc_sincRootIcc {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hα : α ∈ Set.Icc (-sincRootIcc c) (sincRootIcc c)) :
    c ≤ Real.sinc α := by
  have hroot := sincRootIcc_mem_Ioo hc0 hc1
  have habs_le : |α| ≤ sincRootIcc c := abs_le.mpr hα
  have habs_mem : |α| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg α, le_trans habs_le (le_of_lt hroot.2)⟩
  rw [← sinc_abs_eq_sinc]
  exact (le_sinc_iff_le_sincRootIcc hc0 hc1 habs_mem).mpr habs_le

/-! ## Section III-A: The Auxiliary Function $f_\gamma(\alpha)$ and $\alpha^*(\gamma)$ -/

/-- The auxiliary function $f_\gamma(\alpha) = 1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma}$ from
Lemma 1 and Eqs. (15)–(16). -/
noncomputable def ulaAuxFunc (γ α : ℝ) : ℝ :=
  1 - Real.cos α - α ^ 2 / (2 * γ)

@[simp]
theorem ulaAuxFunc_zero (γ : ℝ) : ulaAuxFunc γ 0 = 0 := by
  simp [ulaAuxFunc]

/-- Evenness of $f_\gamma(\alpha)$: $f_\gamma(-\alpha) = f_\gamma(\alpha)$ (Section III-A, p. 4). -/
theorem ulaAuxFunc_neg (γ α : ℝ) : ulaAuxFunc γ (-α) = ulaAuxFunc γ α := by
  unfold ulaAuxFunc
  rw [Real.cos_neg, neg_sq]

/-- First derivative of $f_\gamma(\alpha)$: $f_\gamma'(\alpha) = \sin(\alpha) - \alpha / \gamma$
(Eq. (18)). -/
theorem hasDerivAt_ulaAuxFunc (γ α : ℝ) :
    HasDerivAt (ulaAuxFunc γ) (Real.sin α - α / γ) α := by
  unfold ulaAuxFunc
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (0 - -Real.sin α) α :=
    (hasDerivAt_const α (1 : ℝ)).sub (Real.hasDerivAt_cos α)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * γ)) ((2 : ℝ) * α ^ (2 - 1) / (2 * γ)) α :=
    (hasDerivAt_pow 2 α).div_const (2 * γ)
  convert h1.sub h2 using 1
  ring

theorem deriv_ulaAuxFunc (γ α : ℝ) :
    deriv (ulaAuxFunc γ) α = Real.sin α - α / γ :=
  (hasDerivAt_ulaAuxFunc γ α).deriv

/-- At $\alpha = 0$, the first derivative $f_\gamma'(0) = 0$ vanishes (Eq. (18)). -/
@[simp]
theorem deriv_ulaAuxFunc_zero (γ : ℝ) : deriv (ulaAuxFunc γ) 0 = 0 := by
  rw [deriv_ulaAuxFunc]
  simp

/-- Second derivative of $f_\gamma(\alpha)$: $f_\gamma''(\alpha) = \cos(\alpha) - 1/\gamma$
(Eq. (19)). -/
theorem hasDerivAt_deriv_ulaAuxFunc (γ α : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin x - x / γ) (Real.cos α - 1 / γ) α := by
  have h2 : HasDerivAt (fun x : ℝ => x / γ) (1 / γ) α := by
    simpa using (hasDerivAt_id α).div_const γ
  exact (Real.hasDerivAt_sin α).sub h2

/-- At $\alpha = 0$, the second derivative $f_\gamma''(0) = 1 - 1/\gamma$ is strictly positive
whenever $\gamma > 1$, confirming that $\alpha = 0$ is a strict local minimum (Eq. (19)). -/
theorem second_deriv_ulaAuxFunc_zero_pos {γ : ℝ} (hγ : 1 < γ) :
    0 < deriv (fun x : ℝ => Real.sin x - x / γ) 0 := by
  rw [(hasDerivAt_deriv_ulaAuxFunc γ 0).deriv, Real.cos_zero]
  have : 1 / γ < 1 := div_lt_one (by linarith) |>.mpr hγ
  linarith

/-- Exact factorization
$1 - \cos(\alpha) = \frac{\alpha^2}{2} \mathrm{sinc}(\alpha / 2)^2$. -/
theorem one_sub_cos_eq_half_sq_mul_sinc_sq (α : ℝ) :
    1 - Real.cos α = (α ^ 2 / 2) * Real.sinc (α / 2) ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have h2 : α / 2 ≠ 0 := div_ne_zero hα (by norm_num)
    rw [one_sub_cos_eq_two_sin_sq, Real.sinc_of_ne_zero h2]
    field_simp [hα]

/-- Exact factorization of $f_\gamma(\alpha)$:
$1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} =
  \frac{\alpha^2}{2} \left(\mathrm{sinc}(\alpha / 2)^2 - \frac{1}{\gamma}\right)$. -/
theorem ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub (γ α : ℝ) :
    ulaAuxFunc γ α = (α ^ 2 / 2) * (Real.sinc (α / 2) ^ 2 - 1 / γ) := by
  unfold ulaAuxFunc
  rw [one_sub_cos_eq_half_sq_mul_sinc_sq]
  ring

/-- The constant $\alpha^*(\gamma) = 2 \cdot \mathrm{sincRootIcc}(1 / \sqrt{\gamma})$ from Lemma 1,
defined as twice the unique root in $(0, \pi)$ of $\mathrm{sinc}(x) = 1/\sqrt{\gamma}$. -/
noncomputable def ulaAlphaStar (γ : ℝ) : ℝ :=
  2 * sincRootIcc (1 / Real.sqrt γ)

private theorem one_div_sqrt_mem_Ioo {γ : ℝ} (hγ : 1 < γ) :
    0 < 1 / Real.sqrt γ ∧ 1 / Real.sqrt γ < 1 := by
  have hsqrt : 1 < Real.sqrt γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hγ
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr hsqrt⟩

/-- For $\gamma > 1$, $\alpha^*(\gamma)$ lies strictly inside $(0, 2\pi)$. -/
theorem ulaAlphaStar_mem_Ioo {γ : ℝ} (hγ : 1 < γ) :
    ulaAlphaStar γ ∈ Set.Ioo 0 (2 * Real.pi) := by
  rcases one_div_sqrt_mem_Ioo hγ with ⟨hc0, hc1⟩
  have hmem := sincRootIcc_mem_Ioo hc0 hc1
  unfold ulaAlphaStar
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

theorem ulaAlphaStar_pos {γ : ℝ} (hγ : 1 < γ) : 0 < ulaAlphaStar γ :=
  (ulaAlphaStar_mem_Ioo hγ).1

theorem ulaAlphaStar_lt_two_pi {γ : ℝ} (hγ : 1 < γ) : ulaAlphaStar γ < 2 * Real.pi :=
  (ulaAlphaStar_mem_Ioo hγ).2

@[simp]
theorem sinc_ulaAlphaStar_div_two {γ : ℝ} (hγ : 1 < γ) :
    Real.sinc (ulaAlphaStar γ / 2) = 1 / Real.sqrt γ := by
  rcases one_div_sqrt_mem_Ioo hγ with ⟨hc0, hc1⟩
  unfold ulaAlphaStar
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact sinc_sincRootIcc hc0 hc1

/-- $\alpha^*(\gamma)$ is a root of $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$
(Lemma 1, Eq. (16)). -/
@[simp]
theorem ulaAuxFunc_ulaAlphaStar {γ : ℝ} (hγ : 1 < γ) :
    ulaAuxFunc γ (ulaAlphaStar γ) = 0 := by
  rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub, sinc_ulaAlphaStar_div_two hγ,
    div_pow, one_pow, Real.sq_sqrt (by linarith), sub_self, mul_zero]

/-- By symmetry, $-\alpha^*(\gamma)$ is also a root of $f_\gamma(\alpha) = 0$. -/
@[simp]
theorem ulaAuxFunc_neg_ulaAlphaStar {γ : ℝ} (hγ : 1 < γ) :
    ulaAuxFunc γ (-ulaAlphaStar γ) = 0 := by
  rw [ulaAuxFunc_neg, ulaAuxFunc_ulaAlphaStar hγ]

/-- On $(0, \alpha^*(\gamma))$, $f_\gamma(\alpha) > 0$. -/
theorem ulaAuxFunc_pos_of_mem_Ioo {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo 0 (ulaAlphaStar γ)) :
    0 < ulaAuxFunc γ α := by
  rcases one_div_sqrt_mem_Ioo hγ with ⟨hc0, hc1⟩
  rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub]
  have hhalf_mem : α / 2 ∈ Set.Icc 0 Real.pi := by
    have hlt2pi := ulaAlphaStar_lt_two_pi hγ
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hhalf_lt : α / 2 < sincRootIcc (1 / Real.sqrt γ) := by
    unfold ulaAlphaStar at hα
    linarith [hα.2]
  have hsinc : 1 / Real.sqrt γ < Real.sinc (α / 2) :=
    (lt_sinc_iff_lt_sincRootIcc hc0 hc1 hhalf_mem).mpr hhalf_lt
  have hsq : 1 / γ < Real.sinc (α / 2) ^ 2 := by
    have h1 : (1 / Real.sqrt γ) ^ 2 < Real.sinc (α / 2) ^ 2 :=
      pow_lt_pow_left₀ hsinc (by positivity) (by norm_num)
    rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
  have hαsq : 0 < α ^ 2 / 2 := by
    have : α ≠ 0 := ne_of_gt hα.1
    positivity
  exact mul_pos hαsq (sub_pos.mpr hsq)

/-- $\alpha^*(\gamma)$ is the **smallest strictly positive root** of
$1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$ (Lemma 1): any strictly positive root $\alpha > 0$
satisfies $\alpha^*(\gamma) \le \alpha$. -/
theorem ulaAlphaStar_le_of_pos_root {γ α : ℝ} (hγ : 1 < γ) (hα0 : 0 < α)
    (hroot : ulaAuxFunc γ α = 0) :
    ulaAlphaStar γ ≤ α := by
  by_contra hlt
  have hlt' : α < ulaAlphaStar γ := not_le.mp hlt
  have hpos := ulaAuxFunc_pos_of_mem_Ioo hγ ⟨hα0, hlt'⟩
  linarith

/-- On $[-\alpha^*(\gamma), \alpha^*(\gamma)]$, the inequality
$1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} \ge 0$ holds (Eq. (15) in the proof of Lemma 1). -/
theorem ulaAuxFunc_nonneg_of_mem_Icc {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Icc (-ulaAlphaStar γ) (ulaAlphaStar γ)) :
    0 ≤ ulaAuxFunc γ α := by
  rcases one_div_sqrt_mem_Ioo hγ with ⟨hc0, hc1⟩
  rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub]
  have hhalf :
      α / 2 ∈ Set.Icc (-sincRootIcc (1 / Real.sqrt γ)) (sincRootIcc (1 / Real.sqrt γ)) := by
    unfold ulaAlphaStar at hα
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hsinc : 1 / Real.sqrt γ ≤ Real.sinc (α / 2) :=
    le_sinc_of_mem_Icc_sincRootIcc hc0 hc1 hhalf
  have hsq : 1 / γ ≤ Real.sinc (α / 2) ^ 2 := by
    have h1 : (1 / Real.sqrt γ) ^ 2 ≤ Real.sinc (α / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsinc 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)

/-! ## Section III-A: Proof of Lemma 1 and Remark 1 -/

/-- Exact refactoring of the left-hand side of Eq. (11) matching Eq. (13) in the proof of Lemma 1:
$\cos(z) - \frac{\gamma}{N^2}(\cos(Nz) - 1) - 1 =
  \frac{\gamma}{N^2}\left(1 - \cos(Nz) - \frac{N^2}{\gamma}(1 - \cos(z))\right)$. -/
theorem ulaPhaseIneq_eq_scaled {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : γ ≠ 0) (z : ℝ) :
    ulaPhaseIneq N γ z =
      (γ / (N : ℝ) ^ 2) *
        ((1 - Real.cos ((N : ℝ) * z)) - ((N : ℝ) ^ 2 / γ) * (1 - Real.cos z)) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  rw [ulaPhaseIneq_def]
  field_simp [hγ, hNr]
  ring

/-- Fundamental comparison inequality connecting the exact cosine alignment expression
`ulaPhaseIneq N γ z` (Eq. (11)) to the auxiliary expression `ulaAuxFunc γ (N * z)` (Eq. (14)):
because $1 - \cos(z) \le z^2 / 2$ holds for all $z \in \mathbb{R}$,
$\cos(z) - \frac{\gamma}{N^2}(\cos(Nz) - 1) - 1 \ge
  \frac{\gamma}{N^2}\left(1 - \cos(Nz) - \frac{(Nz)^2}{2\gamma}\right)$ for all $N > 0$ and
$\gamma > 0$. -/
theorem ulaPhaseIneq_ge_ulaAuxFunc {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    (γ / (N : ℝ) ^ 2) * ulaAuxFunc γ ((N : ℝ) * z) ≤ ulaPhaseIneq N γ z := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hcos : 1 - z ^ 2 / 2 ≤ Real.cos z := Real.one_sub_sq_div_two_le_cos
  rw [ulaPhaseIneq_def]
  unfold ulaAuxFunc
  have h1 :
      (γ / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z) - ((N : ℝ) * z) ^ 2 / (2 * γ)) =
        -z ^ 2 / 2 - (γ / (N : ℝ) ^ 2) * (Real.cos ((N : ℝ) * z) - 1) := by
    field_simp [hNr, hγ0]
    ring
  linarith

/-- **Lemma 1** (`arXiv:2505.09162v1`, Section III-A, Eq. (11)):
For any degradation factor $\gamma > 1$ and any positive number of antennas $N \ge 1$
(in particular for $N > 6$), the inequality
$$\cos(z) - \frac{\gamma}{N^2}(\cos(Nz) - 1) - 1 \ge 0$$
holds for all $z \in [-\alpha^*(\gamma)/N, \alpha^*(\gamma)/N]$, where $\alpha^*(\gamma) > 0$ is
the smallest strictly positive root of $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$. -/
theorem lemma1_ula_phase_coverage {N : ℕ} (hN : 0 < N) {γ z : ℝ} (hγ : 1 < γ)
    (hz : z ∈ Set.Icc (-ulaAlphaStar γ / (N : ℝ)) (ulaAlphaStar γ / (N : ℝ))) :
    0 ≤ ulaPhaseIneq N γ z := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNz : (N : ℝ) * z ∈ Set.Icc (-ulaAlphaStar γ) (ulaAlphaStar γ) := by
    rcases hz with ⟨hl, hu⟩
    have hl' := mul_le_mul_of_nonneg_left hl (le_of_lt hNr)
    have hu' := mul_le_mul_of_nonneg_left hu (le_of_lt hNr)
    rw [mul_div_cancel₀ _ (ne_of_gt hNr)] at hl' hu'
    exact ⟨hl', hu'⟩
  have haux : 0 ≤ ulaAuxFunc γ ((N : ℝ) * z) := ulaAuxFunc_nonneg_of_mem_Icc hγ hNz
  have hscale : 0 ≤ (γ / (N : ℝ) ^ 2) * ulaAuxFunc γ ((N : ℝ) * z) :=
    mul_nonneg (by positivity) haux
  exact le_trans hscale (ulaPhaseIneq_ge_ulaAuxFunc hN (by linarith) z)

/-- Corollary of **Lemma 1**: for every $z \in [-\alpha^*(\gamma)/N, \alpha^*(\gamma)/N]$,
the normalized ULA array gain ratio satisfies $\mathrm{ulaGainRatio}(N, z) \ge 1/\gamma$. -/
theorem ulaGainRatio_ge_of_mem_lemma1_interval {N : ℕ} (hN : 0 < N) {γ z : ℝ} (hγ : 1 < γ)
    (hz : z ∈ Set.Icc (-ulaAlphaStar γ / (N : ℝ)) (ulaAlphaStar γ / (N : ℝ))) :
    1 / γ ≤ ulaGainRatio N z := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have habs : |z| < 2 * Real.pi := by
    have hle : |z| ≤ ulaAlphaStar γ / (N : ℝ) := by
      rw [abs_le]
      have hl : -(ulaAlphaStar γ / (N : ℝ)) ≤ z := by
        rw [← neg_div]
        exact hz.1
      exact ⟨hl, hz.2⟩
    have hdiv : ulaAlphaStar γ / (N : ℝ) ≤ ulaAlphaStar γ :=
      div_le_self (le_of_lt (ulaAlphaStar_pos hγ)) hNr
    exact lt_of_le_of_lt (le_trans hle hdiv) (ulaAlphaStar_lt_two_pi hγ)
  exact ulaGainRatio_ge_of_ulaPhaseIneq_nonneg hN (le_of_lt hγ) habs
    (lemma1_ula_phase_coverage hN hγ hz)

/-- **Remark 1 (Part 1)** (`arXiv:2505.09162v1`, Section III-A, p. 4):
For every $\gamma > 1$, the equation $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$ has at
least three distinct real roots $-\alpha^*(\gamma) < 0 < \alpha^*(\gamma)$. -/
theorem remark1_at_least_three_roots {γ : ℝ} (hγ : 1 < γ) :
    -ulaAlphaStar γ < 0 ∧ 0 < ulaAlphaStar γ ∧
      ulaAuxFunc γ (-ulaAlphaStar γ) = 0 ∧
      ulaAuxFunc γ 0 = 0 ∧
      ulaAuxFunc γ (ulaAlphaStar γ) = 0 :=
  ⟨neg_lt_zero.mpr (ulaAlphaStar_pos hγ), ulaAlphaStar_pos hγ,
    ulaAuxFunc_neg_ulaAlphaStar hγ, ulaAuxFunc_zero γ, ulaAuxFunc_ulaAlphaStar hγ⟩

/-- Any nonzero critical root of $f_\gamma(\alpha) = 1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma}$
for $\gamma > 1$ has strictly negative second derivative $f_\gamma''(\alpha) = 1/\gamma - 1 < 0$.
In particular, no nonzero root is a local minimum, whereas any tangent nonzero root is a strict
local maximum (clarifying `How_much_V7_subm.tex:294-305`). -/
theorem ulaAuxFunc_second_deriv_neg_of_nonzero_critical_root {γ α : ℝ} (hγ : 1 < γ) (hα : α ≠ 0)
    (hroot : ulaAuxFunc γ α = 0) (hcrit : deriv (ulaAuxFunc γ) α = 0) :
    deriv (fun x : ℝ => Real.sin x - x / γ) α = 1 / γ - 1 ∧
      deriv (fun x : ℝ => Real.sin x - x / γ) α < 0 := by
  have hγ0 : γ ≠ 0 := by linarith
  rw [deriv_ulaAuxFunc] at hcrit
  have hα_eq : α = γ * Real.sin α := by
    have : Real.sin α = α / γ := sub_eq_zero.mp hcrit
    field_simp [hγ0] at this ⊢
    linarith
  have hroot' : 1 - Real.cos α = α ^ 2 / (2 * γ) := by
    unfold ulaAuxFunc at hroot
    linarith
  have hcos_eq : 1 - Real.cos α = (γ / 2) * Real.sin α ^ 2 := by
    calc
      1 - Real.cos α = α ^ 2 / (2 * γ) := hroot'
      _ = (γ * Real.sin α) ^ 2 / (2 * γ) := by rw [← hα_eq]
      _ = (γ / 2) * Real.sin α ^ 2 := by field_simp [hγ0]
  have hsin_sq : Real.sin α ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
    have htrig := Real.sin_sq_add_cos_sq α
    linarith
  have h1sub_ne : 1 - Real.cos α ≠ 0 := by
    rw [hroot']
    have hpos : 0 < α ^ 2 / (2 * γ) := by positivity
    exact ne_of_gt hpos
  have hcos_val : Real.cos α = 2 / γ - 1 := by
    rw [hsin_sq] at hcos_eq
    have hmul : (1 - Real.cos α) * (1 - (γ / 2) * (1 + Real.cos α)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 h1sub_ne
    · have : γ * (1 + Real.cos α) = 2 := by linarith
      field_simp [hγ0]
      linarith
  rw [(hasDerivAt_deriv_ulaAuxFunc γ α).deriv, hcos_val]
  have hsimp : 2 / γ - 1 - 1 / γ = 1 / γ - 1 := by ring
  rw [hsimp]
  have hlt : 1 / γ < 1 := (div_lt_one (by linarith)).mpr hγ
  exact ⟨rfl, by linarith⟩

/-- Counterexample to the intermediate claim in the proof of Lemma 1
(`How_much_V7_subm.tex:294-305`) that no nonzero root of $f_\gamma$ is a local extremum and that
$f_\gamma$ changes sign at every root: maximizing $\mathrm{sinc}^2$ on $[\pi, 2\pi]$ yields
$\gamma > 1$ and a strictly positive root $\alpha \in (2\pi, 4\pi)$ where $f_\gamma(\alpha) = 0$,
$f_\gamma'(\alpha) = 0$, and $f_\gamma(x) \le 0$ on $[2\pi, 4\pi]$ (a local maximum, with no sign
change). Lemma 1 and Remark 1 themselves remain completely valid. -/
theorem exists_gamma_nonzero_local_max_root :
    ∃ γ α : ℝ, 1 < γ ∧ α ∈ Set.Ioo (2 * Real.pi) (4 * Real.pi) ∧
      ulaAuxFunc γ α = 0 ∧ deriv (ulaAuxFunc γ) α = 0 ∧
      ∀ x ∈ Set.Icc (2 * Real.pi) (4 * Real.pi), ulaAuxFunc γ x ≤ 0 := by
  have hcomp : IsCompact (Set.Icc Real.pi (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc Real.pi (2 * Real.pi)).Nonempty :=
    ⟨Real.pi, le_rfl, by linarith [Real.pi_pos]⟩
  have hcont : ContinuousOn (fun u : ℝ => Real.sinc u ^ 2) (Set.Icc Real.pi (2 * Real.pi)) :=
    (Real.continuous_sinc.pow 2).continuousOn
  rcases hcomp.exists_isMaxOn hne hcont with ⟨u₀, hu₀_mem, hu₀_max⟩
  have h3pi2_mem : 3 * Real.pi / 2 ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h3pi2_pos : 0 < Real.sinc (3 * Real.pi / 2) ^ 2 := by
    have hne0 : 3 * Real.pi / 2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hne0]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have heq : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin]
    positivity
  have hgu₀_pos : 0 < Real.sinc u₀ ^ 2 := lt_of_lt_of_le h3pi2_pos (hu₀_max h3pi2_mem)
  have hu₀_gt_pi : Real.pi < u₀ := by
    rcases eq_or_lt_of_le hu₀_mem.1 with rfl | hlt
    · simp [Real.sinc_pi] at hgu₀_pos
    · exact hlt
  have hu₀_lt_2pi : u₀ < 2 * Real.pi := by
    rcases eq_or_lt_of_le hu₀_mem.2 with rfl | hlt
    · have h2pi : Real.sinc (2 * Real.pi) = 0 := by
        rw [Real.sinc_of_ne_zero (by positivity), Real.sin_two_pi, zero_div]
      simp [h2pi] at hgu₀_pos
    · exact hlt
  have hgu₀_lt_one : Real.sinc u₀ ^ 2 < 1 := by
    have hu₀_pos : 0 < u₀ := lt_trans Real.pi_pos hu₀_gt_pi
    have habs : |Real.sinc u₀| < 1 := by
      rw [Real.sinc_of_ne_zero (ne_of_gt hu₀_pos), abs_div, abs_of_pos hu₀_pos]
      have hsin_le : |Real.sin u₀| ≤ 1 := Real.abs_sin_le_one u₀
      have h1lt : (1 : ℝ) < u₀ := by linarith [Real.two_le_pi]
      exact (div_lt_one hu₀_pos).mpr (lt_of_le_of_lt hsin_le h1lt)
    nlinarith [abs_nonneg (Real.sinc u₀), sq_abs (Real.sinc u₀)]
  refine ⟨1 / Real.sinc u₀ ^ 2, 2 * u₀, (one_lt_div hgu₀_pos).mpr hgu₀_lt_one,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub]
    have hdiv : 2 * u₀ / 2 = u₀ := by ring
    rw [hdiv, one_div_one_div, sub_self, mul_zero]
  · have hloc : IsLocalMax (ulaAuxFunc (1 / Real.sinc u₀ ^ 2)) (2 * u₀) := by
      have hnhds : Set.Icc (2 * Real.pi) (4 * Real.pi) ∈ nhds (2 * u₀) :=
        Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [hnhds] with x hx
      rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub, ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub]
      have hdiv0 : 2 * u₀ / 2 = u₀ := by ring
      rw [hdiv0, one_div_one_div, sub_self, mul_zero]
      have hle : Real.sinc (x / 2) ^ 2 ≤ Real.sinc u₀ ^ 2 :=
        hu₀_max ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
    exact hloc.deriv_eq_zero
  · intro x hx
    rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub, one_div_one_div]
    have hle : Real.sinc (x / 2) ^ 2 ≤ Real.sinc u₀ ^ 2 :=
      hu₀_max ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)

/-- On $(\alpha^*(\gamma), \infty)$ whenever $1 < \gamma \le \pi^2$ (covering both
$\gamma \le 2\pi$ and $\gamma_{\mathrm{dB}} \le 8\text{ dB}$), $f_\gamma(\alpha) < 0$. -/
theorem ulaAuxFunc_neg_of_gt_ulaAlphaStar {γ α : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ Real.pi ^ 2)
    (hα : ulaAlphaStar γ < α) :
    ulaAuxFunc γ α < 0 := by
  rcases le_or_gt α (2 * Real.pi) with hle2pi | hgt2pi
  · rcases one_div_sqrt_mem_Ioo hγ1 with ⟨hc0, hc1⟩
    rw [ulaAuxFunc_eq_half_sq_mul_sinc_sq_sub]
    have hαpos : 0 < α := lt_trans (ulaAlphaStar_pos hγ1) hα
    have hhalf_mem : α / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hroot_mem := sincRootIcc_mem_Icc hc0 hc1
    have hhalf_gt : sincRootIcc (1 / Real.sqrt γ) < α / 2 := by
      unfold ulaAlphaStar at hα
      linarith
    have hsinc_lt : Real.sinc (α / 2) < 1 / Real.sqrt γ := by
      rw [← sinc_sincRootIcc hc0 hc1]
      exact strictAntiOn_sinc_Icc hroot_mem hhalf_mem hhalf_gt
    have hsinc_nonneg : 0 ≤ Real.sinc (α / 2) := sinc_nonneg_of_mem_Icc hhalf_mem
    have hsq : Real.sinc (α / 2) ^ 2 < 1 / γ := by
      have h1 : Real.sinc (α / 2) ^ 2 < (1 / Real.sqrt γ) ^ 2 :=
        pow_lt_pow_left₀ hsinc_lt hsinc_nonneg (by norm_num)
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsq)
  · unfold ulaAuxFunc
    have hcos : -1 ≤ Real.cos α := Real.neg_one_le_cos α
    have hsq : (2 * Real.pi) ^ 2 < α ^ 2 :=
      pow_lt_pow_left₀ hgt2pi (by positivity) (by norm_num)
    have hdiv : 2 < α ^ 2 / (2 * γ) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    linarith

/-- **Remark 1 (Sharp range $1 < \gamma \le \pi^2$)** (`arXiv:2505.09162v1`, Section III-A, p. 4):
Whenever $1 < \gamma \le \pi^2$, $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$ has
**exactly three real roots** $\{-\alpha^*(\gamma), 0, \alpha^*(\gamma)\}$, and the solution set
of $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} \ge 0$ is precisely
$[-\alpha^*(\gamma), \alpha^*(\gamma)]$. -/
theorem remark1_exact_three_roots_of_le_pi_sq {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ Real.pi ^ 2) :
    ({α : ℝ | ulaAuxFunc γ α = 0} = {-ulaAlphaStar γ, 0, ulaAlphaStar γ}) ∧
      ({α : ℝ | 0 ≤ ulaAuxFunc γ α} = Set.Icc (-ulaAlphaStar γ) (ulaAlphaStar γ)) := by
  constructor
  · ext α
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hroot
      rcases lt_trichotomy α 0 with hneg | rfl | hpos
      · left
        have hpos' : 0 < -α := neg_pos.mpr hneg
        have hroot' : ulaAuxFunc γ (-α) = 0 := by rw [ulaAuxFunc_neg, hroot]
        have hle : ulaAlphaStar γ ≤ -α := ulaAlphaStar_le_of_pos_root hγ1 hpos' hroot'
        have hnotgt : ¬ ulaAlphaStar γ < -α := by
          intro hgt
          have := ulaAuxFunc_neg_of_gt_ulaAlphaStar hγ1 hγ2 hgt
          linarith
        linarith
      · right; left; rfl
      · right; right
        have hle : ulaAlphaStar γ ≤ α := ulaAlphaStar_le_of_pos_root hγ1 hpos hroot
        have hnotgt : ¬ ulaAlphaStar γ < α := by
          intro hgt
          have := ulaAuxFunc_neg_of_gt_ulaAlphaStar hγ1 hγ2 hgt
          linarith
        linarith
    · rintro (rfl | rfl | rfl)
      · exact ulaAuxFunc_neg_ulaAlphaStar hγ1
      · exact ulaAuxFunc_zero γ
      · exact ulaAuxFunc_ulaAlphaStar hγ1
  · ext α
    simp only [Set.mem_ofPred, Set.mem_Icc]
    constructor
    · intro hnonneg
      constructor
      · by_contra hlt
        have hgt : ulaAlphaStar γ < -α := by linarith [not_le.mp hlt]
        have hneg := ulaAuxFunc_neg_of_gt_ulaAlphaStar hγ1 hγ2 hgt
        rw [ulaAuxFunc_neg] at hneg
        linarith
      · by_contra hgt
        have hneg := ulaAuxFunc_neg_of_gt_ulaAlphaStar hγ1 hγ2 (not_le.mp hgt)
        linarith
    · intro hmem
      exact ulaAuxFunc_nonneg_of_mem_Icc hγ1 hmem

/-- **Remark 1 (Part 2)** (`arXiv:2505.09162v1`, Section III-A, p. 4):
When $1 < \gamma \le 2\pi$, $1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} = 0$ has **exactly
three real roots** $\{-\alpha^*(\gamma), 0, \alpha^*(\gamma)\}$, and the solution set of
$1 - \cos(\alpha) - \frac{\alpha^2}{2\gamma} \ge 0$ is precisely
$[-\alpha^*(\gamma), \alpha^*(\gamma)]$. -/
theorem remark1_exact_three_roots_of_le_two_pi {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2 * Real.pi) :
    ({α : ℝ | ulaAuxFunc γ α = 0} = {-ulaAlphaStar γ, 0, ulaAlphaStar γ}) ∧
      ({α : ℝ | 0 ≤ ulaAuxFunc γ α} = Set.Icc (-ulaAlphaStar γ) (ulaAlphaStar γ)) :=
  remark1_exact_three_roots_of_le_pi_sq hγ1
    (le_trans hγ2 (by nlinarith [Real.two_le_pi]))

/-- **Remark 1 (8 dB bound)** (`arXiv:2505.09162v1`, Section III-A, p. 4):
For any positive degradation threshold $\gamma_{\mathrm{dB}} \in (0, 8]$, the linear factor
$\gamma_{\mathrm{f}} = 10^{\gamma_{\mathrm{dB}} / 10}$ satisfies
$1 < \gamma_{\mathrm{f}} \le \pi^2$, so $f_{\gamma_{\mathrm{f}}}$ has **exactly three real
roots** $\{-\alpha^*(\gamma_{\mathrm{f}}), 0, \alpha^*(\gamma_{\mathrm{f}})\}$. -/
theorem remark1_exact_three_roots_of_dB_le_eight {γ_dB : ℝ} (hpos : 0 < γ_dB) (hle : γ_dB ≤ 8) :
    let γ_f := degradationFactor γ_dB
    ({α : ℝ | ulaAuxFunc γ_f α = 0} = {-ulaAlphaStar γ_f, 0, ulaAlphaStar γ_f}) ∧
      ({α : ℝ | 0 ≤ ulaAuxFunc γ_f α} = Set.Icc (-ulaAlphaStar γ_f) (ulaAlphaStar γ_f)) := by
  intro γ_f
  have hγ1 : 1 < γ_f := one_lt_degradationFactor hpos
  have hγ2 : γ_f ≤ Real.pi ^ 2 := by
    have hpow : γ_f ≤ (10 : ℝ) ^ ((4 : ℝ) / 5) := by
      dsimp only [γ_f]
      rw [degradationFactor_def]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlt8 : (10 : ℝ) ^ ((4 : ℝ) / 5) ≤ 8 := by
      have h5 : ((10 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) ≤ (8 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h5
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  exact remark1_exact_three_roots_of_le_pi_sq hγ1 hγ2

/-! ## Section III-A: ULA Angular Coverage Interval
$[\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$ (Eqs. (22)–(26)) -/

/-- The ULA sine-domain half-width $\frac{\lambda}{2\pi d N} \alpha^*(\gamma)$ from Eq. (23). -/
noncomputable def ulaSinRadius (N : ℕ) (d lam γ : ℝ) : ℝ :=
  (lam / (2 * Real.pi * d * (N : ℝ))) * ulaAlphaStar γ

theorem ulaSinRadius_pos {N : ℕ} (hN : 0 < N) {d lam γ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ) :
    0 < ulaSinRadius N d lam γ := by
  unfold ulaSinRadius
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα : 0 < ulaAlphaStar γ := ulaAlphaStar_pos hγ
  positivity

/-- The ULA lower angular deviation bound
$\mathrm{L}\Delta_\theta =
  \arcsin\left(-\frac{\lambda}{2\pi d N}\alpha^*(\gamma) + \sin(\theta)\right) - \theta$
from Eq. (24). -/
noncomputable def ulaLowerDelta (N : ℕ) (d lam γ θ : ℝ) : ℝ :=
  Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ) - θ

theorem ulaLowerDelta_def (N : ℕ) (d lam γ θ : ℝ) :
    ulaLowerDelta N d lam γ θ = Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ) - θ := rfl

/-- The ULA upper angular deviation bound
$\mathrm{U}\Delta_\theta =
  \arcsin\left(\frac{\lambda}{2\pi d N}\alpha^*(\gamma) + \sin(\theta)\right) - \theta$
from Eq. (25). -/
noncomputable def ulaUpperDelta (N : ℕ) (d lam γ θ : ℝ) : ℝ :=
  Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ) - θ

theorem ulaUpperDelta_def (N : ℕ) (d lam γ θ : ℝ) :
    ulaUpperDelta N d lam γ θ = Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ) - θ := rfl

/-- Equivalence of the phase-deviation bound $z \in [-\alpha^*(\gamma)/N, \alpha^*(\gamma)/N]$
(Eq. (22)) and the sine-deviation bound Eq. (23). -/
theorem ulaPhaseDev_mem_Icc_iff_sin_mem_Icc {N : ℕ} (hN : 0 < N) {d lam γ θ Δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    ulaPhaseDev d lam θ Δ ∈ Set.Icc (-ulaAlphaStar γ / (N : ℝ)) (ulaAlphaStar γ / (N : ℝ)) ↔
      Real.sin (θ + Δ) ∈
        Set.Icc (-ulaSinRadius N d lam γ + Real.sin θ) (ulaSinRadius N d lam γ + Real.sin θ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfac : (0 : ℝ) < (2 * Real.pi / lam) * d := by positivity
  rw [ulaPhaseDev_def]
  unfold ulaSinRadius
  simp only [Set.mem_Icc]
  have hrel :
      ulaAlphaStar γ / (N : ℝ) / ((2 * Real.pi / lam) * d) =
        lam / (2 * Real.pi * d * (N : ℝ)) * ulaAlphaStar γ := by
    field_simp [ne_of_gt hNr, ne_of_gt hd, ne_of_gt hlam, ne_of_gt hpi]
  constructor
  · rintro ⟨hl, hu⟩
    rw [neg_div] at hl
    have hl' : -(ulaAlphaStar γ / (N : ℝ)) / ((2 * Real.pi / lam) * d) ≤
        Real.sin (θ + Δ) - Real.sin θ := (div_le_iff₀' hfac).mpr hl
    have hu' : Real.sin (θ + Δ) - Real.sin θ ≤
        (ulaAlphaStar γ / (N : ℝ)) / ((2 * Real.pi / lam) * d) := (le_div_iff₀' hfac).mpr hu
    rw [neg_div, hrel] at hl'
    rw [hrel] at hu'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    have hl' : -(lam / (2 * Real.pi * d * (N : ℝ)) * ulaAlphaStar γ) ≤
        Real.sin (θ + Δ) - Real.sin θ := by linarith
    have hu' : Real.sin (θ + Δ) - Real.sin θ ≤
        lam / (2 * Real.pi * d * (N : ℝ)) * ulaAlphaStar γ := by linarith
    rw [← hrel, ← neg_div, div_le_iff₀' hfac] at hl'
    rw [← hrel, le_div_iff₀' hfac] at hu'
    rw [neg_div]
    exact ⟨hl', hu'⟩

/-- General clamping equivalence for `Real.arcsin`: for any positive radius $r > 0$, any steering
angle $\theta \in \mathbb{R}$, and any incident angle $\vartheta \in [-\pi/2, \pi/2]$,
$\vartheta \in [\arcsin(-r + \sin\theta), \arcsin(r + \sin\theta)]$ if and only if
$\sin(\vartheta) \in [-r + \sin\theta, r + \sin\theta]$ — with **no** interior restriction on
$\sin\theta \pm r$. -/
theorem arcsin_interval_mem_iff_sin_mem {r θ ϑ : ℝ} (hr : 0 < r)
    (hvis : ϑ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ϑ ∈ Set.Icc (Real.arcsin (-r + Real.sin θ)) (Real.arcsin (r + Real.sin θ)) ↔
      Real.sin ϑ ∈ Set.Icc (-r + Real.sin θ) (r + Real.sin θ) := by
  have hsin_bounds : -1 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 := Real.sin_mem_Icc θ
  have hsinϑ_bounds : -1 ≤ Real.sin ϑ ∧ Real.sin ϑ ≤ 1 := Real.sin_mem_Icc ϑ
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · rcases le_or_gt (-r + Real.sin θ) (-1) with hle | hgt
      · linarith
      · exact (Real.arcsin_le_iff_le_sin ⟨le_of_lt hgt, by linarith⟩ hvis).mp hl
    · rcases le_or_gt 1 (r + Real.sin θ) with hle | hgt
      · linarith
      · exact (Real.le_arcsin_iff_sin_le hvis ⟨by linarith, le_of_lt hgt⟩).mp hu
  · rintro ⟨hl, hu⟩
    constructor
    · rcases le_or_gt (-r + Real.sin θ) (-1) with hle | hgt
      · rw [Real.arcsin_of_le_neg_one hle]
        exact hvis.1
      · exact (Real.arcsin_le_iff_le_sin ⟨le_of_lt hgt, by linarith⟩ hvis).mpr hl
    · rcases le_or_gt 1 (r + Real.sin θ) with hle | hgt
      · rw [Real.arcsin_of_one_le hle]
        exact hvis.2
      · exact (Real.le_arcsin_iff_sin_le hvis ⟨by linarith, le_of_lt hgt⟩).mpr hu

/-- For any incident direction $\theta + \Delta$ in the ULA visibility range $[-\pi/2, \pi/2]$
(Remark 2), $\Delta \in [\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$ is equivalent to the
sine bound Eq. (23) across the entire visibility range (including boundary angles $\theta$ near
$\pm \pi/2$). -/
theorem ulaDelta_mem_Icc_iff_sin_mem_Icc {N : ℕ} (hN : 0 < N) {d lam γ θ Δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ)
    (hvis : θ + Δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Δ ∈ Set.Icc (ulaLowerDelta N d lam γ θ) (ulaUpperDelta N d lam γ θ) ↔
      Real.sin (θ + Δ) ∈
        Set.Icc (-ulaSinRadius N d lam γ + Real.sin θ) (ulaSinRadius N d lam γ + Real.sin θ) := by
  have hrad : 0 < ulaSinRadius N d lam γ := ulaSinRadius_pos hN hd hlam hγ
  have hshift :
      Δ ∈ Set.Icc (ulaLowerDelta N d lam γ θ) (ulaUpperDelta N d lam γ θ) ↔
        θ + Δ ∈ Set.Icc (Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ))
          (Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ)) := by
    unfold ulaLowerDelta ulaUpperDelta
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hshift]
  exact arcsin_interval_mem_iff_sin_mem hrad hvis

/-- Main ULA Angular Coverage Theorem (Eqs. (24)–(25) combined with Lemma 1):
for any deviation $\Delta \in [\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$ with
$\theta + \Delta \in [-\pi/2, \pi/2]$, the ULA array gain ratio satisfies
$D_\theta(\Delta) \ge 1/\gamma$. -/
theorem ulaDeviationGainRatio_ge_of_mem_coverageInterval {N : ℕ} (hN : 0 < N)
    {d lam γ θ Δ : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ)
    (hvis : θ + Δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hΔ : Δ ∈ Set.Icc (ulaLowerDelta N d lam γ θ) (ulaUpperDelta N d lam γ θ)) :
    1 / γ ≤ ulaDeviationGainRatio N d lam θ Δ := by
  have hsin := (ulaDelta_mem_Icc_iff_sin_mem_Icc hN hd hlam hγ hvis).mp hΔ
  have hz := (ulaPhaseDev_mem_Icc_iff_sin_mem_Icc hN hd hlam).mpr hsin
  exact ulaGainRatio_ge_of_mem_lemma1_interval hN hγ hz

/-- For $\theta \in [-\pi/2, \pi/2]$, the ULA coverage interval
$[\mathrm{L}\Delta_\theta, \mathrm{U}\Delta_\theta]$ always brackets zero:
$\mathrm{L}\Delta_\theta \le 0 \le \mathrm{U}\Delta_\theta$. -/
theorem ulaLowerDelta_nonpos_and_ulaUpperDelta_nonneg {N : ℕ} (hN : 0 < N)
    {d lam γ θ : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ulaLowerDelta N d lam γ θ ≤ 0 ∧ 0 ≤ ulaUpperDelta N d lam γ θ := by
  have hrad : 0 < ulaSinRadius N d lam γ := ulaSinRadius_pos hN hd hlam hγ
  unfold ulaLowerDelta ulaUpperDelta
  have hθ_eq : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin hθ.1 hθ.2
  constructor
  · have hle : Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ) ≤ Real.arcsin (Real.sin θ) :=
      Real.arcsin_le_arcsin (by linarith)
    linarith
  · have hle : Real.arcsin (Real.sin θ) ≤ Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ) :=
      Real.arcsin_le_arcsin (by linarith)
    linarith

/-- Symmetry of the ULA angular coverage bounds under $\theta \mapsto -\theta$:
$\mathrm{L}\Delta_{-\theta} = -\mathrm{U}\Delta_\theta$ and
$\mathrm{U}\Delta_{-\theta} = -\mathrm{L}\Delta_\theta$. -/
theorem ulaLowerDelta_neg (N : ℕ) (d lam γ θ : ℝ) :
    ulaLowerDelta N d lam γ (-θ) = -ulaUpperDelta N d lam γ θ := by
  unfold ulaLowerDelta ulaUpperDelta
  have harg :
      -ulaSinRadius N d lam γ + Real.sin (-θ) = -(ulaSinRadius N d lam γ + Real.sin θ) := by
    rw [Real.sin_neg]
    ring
  rw [harg, Real.arcsin_neg]
  ring

/-- The angular coverage width $\mathrm{U}\Delta_\theta - \mathrm{L}\Delta_\theta$ of a ULA
steering vector pointing toward $\theta$ (Sections I-D, III-A, and IV). -/
noncomputable def ulaCoverageWidth (N : ℕ) (d lam γ θ : ℝ) : ℝ :=
  ulaUpperDelta N d lam γ θ - ulaLowerDelta N d lam γ θ

theorem ulaCoverageWidth_eq_arcsin_sub (N : ℕ) (d lam γ θ : ℝ) :
    ulaCoverageWidth N d lam γ θ =
      Real.arcsin (ulaSinRadius N d lam γ + Real.sin θ) -
        Real.arcsin (-ulaSinRadius N d lam γ + Real.sin θ) := by
  unfold ulaCoverageWidth ulaUpperDelta ulaLowerDelta
  ring

/-- The ULA angular coverage width is an even function of the steering angle $\theta$. -/
theorem ulaCoverageWidth_neg (N : ℕ) (d lam γ θ : ℝ) :
    ulaCoverageWidth N d lam γ (-θ) = ulaCoverageWidth N d lam γ θ := by
  rw [ulaCoverageWidth_eq_arcsin_sub, ulaCoverageWidth_eq_arcsin_sub]
  have h1 : ulaSinRadius N d lam γ + Real.sin (-θ) = -(-ulaSinRadius N d lam γ + Real.sin θ) := by
    rw [Real.sin_neg]; ring
  have h2 : -ulaSinRadius N d lam γ + Real.sin (-θ) = -(ulaSinRadius N d lam γ + Real.sin θ) := by
    rw [Real.sin_neg]; ring
  rw [h1, h2, Real.arcsin_neg, Real.arcsin_neg]
  ring

/-- **Angle-Dependence of ULA Coverage Width** (`arXiv:2505.09162v1`, Section III-A, p. 4 and
Section IV, p. 5): within the unsaturated positive steering regime
($0 \le \theta_1 < \theta_2 \le \pi/2$ with $\sin(\theta_2) + r \le 1$ and $r < 1$), the coverage
width $\mathrm{U}\Delta_\theta - \mathrm{L}\Delta_\theta$ is strictly increasing in $\theta$
(smallest at boresight $\theta = 0$ and larger as $|\theta|$ diverges from $0$), establishing that
non-uniform beam-sweeping steps are required. -/
theorem ulaCoverageWidth_strictMonoOn_nonneg {N : ℕ} (hN : 0 < N) {d lam γ θ₁ θ₂ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hγ : 1 < γ)
    (hr1 : ulaSinRadius N d lam γ < 1)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (h2pi : θ₂ ≤ Real.pi / 2)
    (hunsat : Real.sin θ₂ + ulaSinRadius N d lam γ ≤ 1) :
    ulaCoverageWidth N d lam γ θ₁ < ulaCoverageWidth N d lam γ θ₂ := by
  set r := ulaSinRadius N d lam γ
  have hr0 : 0 < r := ulaSinRadius_pos hN hd hlam hγ
  let g : ℝ → ℝ := fun s => Real.arcsin (r + s) - Real.arcsin (-r + s)
  have hg_mono : StrictMonoOn g (Set.Icc 0 (1 - r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 - r)) ?_ ?_
    · exact ((Real.continuous_arcsin.comp (continuous_const.add continuous_id)).sub
        (Real.continuous_arcsin.comp (continuous_const.add continuous_id))).continuousOn
    · rw [interior_Icc]
      intro s hs
      have hplus_ne1 : r + s ≠ 1 := by linarith [hs.2]
      have hplus_ne_neg1 : r + s ≠ -1 := by linarith [hs.1, hr0]
      have hminus_ne1 : -r + s ≠ 1 := by linarith [hs.2, hr0]
      have hminus_ne_neg1 : -r + s ≠ -1 := by linarith [hs.1, hr1]
      have hd1 : HasDerivAt (fun x : ℝ => Real.arcsin (r + x))
          (1 / Real.sqrt (1 - (r + s) ^ 2)) s := by
        have hcomp := (Real.hasDerivAt_arcsin hplus_ne_neg1 hplus_ne1).comp s
          ((hasDerivAt_const s r).add (hasDerivAt_id s))
        have hfun : (Real.arcsin ∘ fun x : ℝ => r + x) = fun x : ℝ => Real.arcsin (r + x) := rfl
        rw [hfun] at hcomp
        simpa [zero_add, mul_one] using hcomp
      have hd2 : HasDerivAt (fun x : ℝ => Real.arcsin (-r + x))
          (1 / Real.sqrt (1 - (-r + s) ^ 2)) s := by
        have hcomp := (Real.hasDerivAt_arcsin hminus_ne_neg1 hminus_ne1).comp s
          ((hasDerivAt_const s (-r)).add (hasDerivAt_id s))
        have hfun : (Real.arcsin ∘ fun x : ℝ => -r + x) = fun x : ℝ => Real.arcsin (-r + x) := rfl
        rw [hfun] at hcomp
        simpa [zero_add, mul_one] using hcomp
      have hdg : HasDerivAt g
          (1 / Real.sqrt (1 - (r + s) ^ 2) - 1 / Real.sqrt (1 - (-r + s) ^ 2)) s :=
        hd1.sub hd2
      rw [hdg.deriv]
      have h1 : 0 < 1 - (r + s) ^ 2 := by nlinarith [hs.1, hs.2, hr0]
      have h2 : 1 - (r + s) ^ 2 < 1 - (-r + s) ^ 2 := by nlinarith [hs.1, hr0]
      have hsq : Real.sqrt (1 - (r + s) ^ 2) < Real.sqrt (1 - (-r + s) ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt h1) h2
      have hpos1 : 0 < Real.sqrt (1 - (r + s) ^ 2) := Real.sqrt_pos.mpr h1
      have hdiv : 1 / Real.sqrt (1 - (-r + s) ^ 2) < 1 / Real.sqrt (1 - (r + s) ^ 2) :=
        one_div_lt_one_div_of_lt hpos1 hsq
      linarith
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], h2pi⟩ h12
  have hsin1_nonneg : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs1 : Real.sin θ₁ ∈ Set.Icc 0 (1 - r) := ⟨hsin1_nonneg, by linarith⟩
  have hs2 : Real.sin θ₂ ∈ Set.Icc 0 (1 - r) := ⟨by linarith, by linarith⟩
  rw [ulaCoverageWidth_eq_arcsin_sub, ulaCoverageWidth_eq_arcsin_sub]
  exact hg_mono hs1 hs2 hsin_lt

/-- **Remark 2** (`arXiv:2505.09162v1`, Section III-A, Eq. (26)):
The grating-lobe avoidance constraint on inter-antenna spacing $d$ as a function of wavelength
$\lambda$ and maximum steering angle $\theta_{\max} \in [-\pi/2, \pi/2]$. -/
def GratingLobeSpacingBound (d lam θ_max : ℝ) : Prop :=
  d ≤ lam / (1 + |Real.sin θ_max|)

theorem gratingLobeSpacingBound_iff (d lam θ_max : ℝ) :
    GratingLobeSpacingBound d lam θ_max ↔ d ≤ lam / (1 + |Real.sin θ_max|) := Iff.rfl

/-- Under the grating-lobe constraint Eq. (26) with $\lambda > 0$, inter-element spacing satisfies
$d \le \lambda$, and at full visibility $\theta_{\max} = \pi/2$, $d \le \lambda / 2$. -/
theorem gratingLobeSpacingBound_le_lam_and_half_lam {d lam θ_max : ℝ} (hlam : 0 < lam)
    (h : GratingLobeSpacingBound d lam θ_max) :
    d ≤ lam ∧ (θ_max = Real.pi / 2 → d ≤ lam / 2) := by
  unfold GratingLobeSpacingBound at h
  constructor
  · have hdenom : (1 : ℝ) ≤ 1 + |Real.sin θ_max| := by
      linarith [abs_nonneg (Real.sin θ_max)]
    have h1 : lam / (1 + |Real.sin θ_max|) ≤ lam / 1 :=
      div_le_div_of_nonneg_left (le_of_lt hlam) zero_lt_one hdenom
    linarith
  · rintro rfl
    simpa [Real.sin_pi_div_two, one_add_one_eq_two] using h

/-- **No-Grating-Lobe Guarantee of Remark 2** (`arXiv:2505.09162v1`, Eq. (26)):
Under the spacing constraint $d \le \frac{\lambda}{1 + |\sin\theta_{\max}|}$, whenever a steering
angle $\theta \in [-\pi/2, \pi/2]$ satisfies $|\sin\theta| \le |\sin\theta_{\max}|$ and the
incident angle $\theta + \Delta$ lies in the open visibility region $(-\pi/2, \pi/2)$, the phase
deviation satisfies $|z| < 2\pi$ and hence (for $N \ge 2$) $D_\theta(\Delta) = 1 \iff \Delta = 0$
(no grating lobes). -/
theorem no_grating_lobe_of_gratingLobeSpacingBound {N : ℕ} (hN : 2 ≤ N)
    {d lam θ_max θ Δ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hsp : GratingLobeSpacingBound d lam θ_max)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθmax : |Real.sin θ| ≤ |Real.sin θ_max|)
    (hvis : θ + Δ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |ulaPhaseDev d lam θ Δ| < 2 * Real.pi ∧
      (ulaDeviationGainRatio N d lam θ Δ = 1 ↔ Δ = 0) := by
  have hsin_lt1 : |Real.sin (θ + Δ)| < 1 := by
    rw [abs_lt]
    constructor
    · have h1 := Real.strictMonoOn_sin
        ⟨le_rfl, by linarith [Real.pi_pos]⟩ (Set.Ioo_subset_Icc_self hvis) hvis.1
      simpa [Real.sin_neg, Real.sin_pi_div_two] using h1
    · have h2 := Real.strictMonoOn_sin
        (Set.Ioo_subset_Icc_self hvis) ⟨by linarith [Real.pi_pos], le_rfl⟩ hvis.2
      simpa [Real.sin_pi_div_two] using h2
  have hdiff_lt : |Real.sin (θ + Δ) - Real.sin θ| < 1 + |Real.sin θ_max| := by
    calc
      |Real.sin (θ + Δ) - Real.sin θ|
        ≤ |Real.sin (θ + Δ)| + |Real.sin θ| := abs_sub _ _
      _ < 1 + |Real.sin θ_max| := by linarith
  have hdenom_pos : 0 < 1 + |Real.sin θ_max| := by linarith [abs_nonneg (Real.sin θ_max)]
  have hd_mul : d * (1 + |Real.sin θ_max|) ≤ lam := (le_div_iff₀ hdenom_pos).mp hsp
  have hz : |ulaPhaseDev d lam θ Δ| < 2 * Real.pi := by
    rw [ulaPhaseDev_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi / lam) * d)]
    have h1 : (2 * Real.pi / lam) * d * |Real.sin (θ + Δ) - Real.sin θ| <
        (2 * Real.pi / lam) * d * (1 + |Real.sin θ_max|) :=
      mul_lt_mul_of_pos_left hdiff_lt (by positivity)
    have h2 : (2 * Real.pi / lam) * d * (1 + |Real.sin θ_max|) ≤
        (2 * Real.pi / lam) * lam := by
      have hfac : 0 ≤ 2 * Real.pi / lam := by positivity
      calc
        (2 * Real.pi / lam) * d * (1 + |Real.sin θ_max|)
          = (2 * Real.pi / lam) * (d * (1 + |Real.sin θ_max|)) := by ring
        _ ≤ (2 * Real.pi / lam) * lam := mul_le_mul_of_nonneg_left hd_mul hfac
    have h3 : (2 * Real.pi / lam) * lam = 2 * Real.pi := div_mul_cancel₀ _ (ne_of_gt hlam)
    linarith
  exact ⟨hz, ulaDeviationGainRatio_eq_one_iff hN hd hlam hθ (Set.Ioo_subset_Icc_self hvis) hz⟩

end Papers.arxiv_2505_09162
