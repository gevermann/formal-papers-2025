module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_11443.AppellF1
public import Papers.arxiv_2510_11443.EllipticFunctions

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Formulae for Generalized Three-Parameter Jacobi Elliptic Functions

This module formalizes Section 4 (`sec:integral`) of Sato, Suzuki, and Takeuchi
(`arXiv:2510.11443`):

* **Theorem 4.1 (`thm:intformula`) & Corollary 4.2 (`cor:sinacosb`)**: Incomplete and complete
  product integrals of powers of $\sn_{p,q,r}$, $\cn_{p,q,r}$, and $\dn_{p,q,r}$ via Appell's
  $F_1$ and Gauss's ${}_2F_1$, and specializations to $\sin_{p,q}^a \cos_{p,q}^b$.
* **Theorem 4.3 (`thm:choukika`)**: Hypergeometric representations of $K_{p,q,r}(k)$ and
  $E_{p,q,r}(k)$.
* **Theorem 4.4 (`thm:wallisI`), Corollaries 4.5–4.6 (`cor:KT`, `cor:KTcor`), Eq. (1.2), and
  Remark 4.7**: First Wallis-type integral formulae, classical Wallis formulae, and the
  reflection identity between $\sin_{q^*,q}$ and $\cos_{q^*,q}$.
* **Theorem 4.8 (`thm:Iarelation`) & Corollary 4.9**: Three-term recurrence relation for
  $I_a(k) = \int_0^{K_{p,q,r}(k)} \sn_{p,q,r}^a(t, k)\,dt$ and specializations to GTFs and
  classical Jacobi elliptic functions (Byrd–Friedman 310.05–310.06, Eq. (1.3)).
* **Theorem 4.10 (`thm:wallisII`), Remark 4.11, and Examples 4.12–4.13**: Second Wallis-type
  integral formula in terms of $2 \times 2$ matrix products $W_n = A_{n-1}\cdots A_0$ and
  closed-form evaluations of $\int_0^{K(k)} \sn^m(t, k)\,dt$ for $m \le 6$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:integral}`,
  lines 514–1048, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Matrix MeasureTheory Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Private Change-of-Variables, Endpoint-Limit, and Hypergeometric Helpers -/

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide
private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

private lemma rpow_lt_one_of_Ico {k q : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) : k ^ q < 1 := by
  rcases eq_or_lt_of_le hk.1 with rfl | hpos
  · simp [Real.zero_rpow hq.ne']
  · simpa using Real.rpow_lt_rpow hpos.le hk.2 hq

private lemma tendsto_Ioi_zero_of_continuousOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT hb]
  exact (hf.continuousWithinAt ⟨le_rfl, hb.le⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)

private lemma tendsto_Iio_of_continuousOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  rw [← nhdsWithin_Ioo_eq_nhdsLT hb]
  exact (hf.continuousWithinAt ⟨hb.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)

private lemma integral_Ioo_image_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {h f g : ℝ → ℝ}
    (himg : h '' Set.Ioo 0 a = Set.Ioo 0 b) (hinj : Set.InjOn h (Set.Ioo 0 a))
    {h' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Ioo 0 a, HasDerivAt h (h' t) t)
    (heq : ∀ t ∈ Set.Ioo 0 a, |h' t| * (c * g (h t)) = f t) :
    ∫ t in (0 : ℝ)..a, f t = c * ∫ s in (0 : ℝ)..b, g s := by
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hinj (fun s ↦ c * g s)
  rw [himg] at hch
  rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul, hch]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    simpa only [smul_eq_mul] using (heq t ht).symm

private lemma rpow_bij_Ioo_zero_one {q : ℝ} (hq : 0 < q) :
    (fun t : ℝ ↦ t ^ q) '' Set.Ioo 0 1 = Set.Ioo 0 1 ∧
      Set.InjOn (fun t : ℝ ↦ t ^ q) (Set.Ioo 0 1) := by
  refine ⟨?_, fun t₁ ht₁ t₂ ht₂ h_eq ↦ ?_⟩
  · ext s; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos ht0 q, Real.rpow_lt_one ht0.le ht1 hq⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨s ^ (1 / q), ⟨Real.rpow_pos_of_pos hs0 _,
        Real.rpow_lt_one hs0.le hs1 (one_div_pos.mpr hq)⟩, ?_⟩
      rw [← Real.rpow_mul hs0.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  · have h1 := congrArg (fun z : ℝ ↦ z ^ (1 / q)) h_eq; dsimp only at h1
    rwa [← Real.rpow_mul ht₁.1.le, ← Real.rpow_mul ht₂.1.le, mul_one_div_cancel hq.ne',
      Real.rpow_one, Real.rpow_one] at h1

private lemma snPQR_rpow_bij_data {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioc 0 (KPQR p q r k)) :
    (fun t ↦ snPQR p q r t k ^ q) '' Set.Ioo 0 x = Set.Ioo 0 (snPQR p q r x k ^ q) ∧
      Set.InjOn (fun t ↦ snPQR p q r t k ^ q) (Set.Ioo 0 x) := by
  have hxIcc : x ∈ Set.Icc 0 (KPQR p q r k) := ⟨hx.1.le, hx.2⟩
  have hsnx_pos : 0 < snPQR p q r x k := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [snPQR_KPQR hp hq r k hk]; exact zero_lt_one
    · exact snPQR_pos_of_mem_Ioo hp hq r hk ⟨hx.1, hlt⟩
  have hsnx_le : snPQR p q r x k ≤ 1 := (snPQR_mem_Icc hp hq r hk x).2
  refine ⟨?_, fun t₁ ht₁ t₂ ht₂ h_eq ↦ ?_⟩
  · ext s; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨t, ⟨ht0, htx⟩, rfl⟩
      have htK : t ∈ Set.Ioo 0 (KPQR p q r k) := ⟨ht0, htx.trans_le hx.2⟩
      have hst0 := snPQR_pos_of_mem_Ioo hp hq r hk htK
      refine ⟨Real.rpow_pos_of_pos hst0 q, Real.rpow_lt_rpow hst0.le ?_ hq⟩
      by_contra hge; push Not at hge
      have hmon := (strictMonoOn_HPQR (r := r) hp hq hk).monotoneOn
        ⟨hsnx_pos.le, hsnx_le⟩ ⟨hst0.le, (snPQR_mem_Icc hp hq r hk t).2⟩ hge
      rw [HPQR_snPQR_of_mem_Icc hp hq r hk hxIcc,
        HPQR_snPQR_of_mem_Icc hp hq r hk ⟨htK.1.le, htK.2.le⟩] at hmon; linarith
    · rintro ⟨hs0, hsy⟩
      set u := s ^ (1 / q); have hu0 : 0 < u := Real.rpow_pos_of_pos hs0 _
      have hux : u < snPQR p q r x k := by
        have h1 := Real.rpow_lt_rpow hs0.le hsy (one_div_pos.mpr hq)
        rwa [← Real.rpow_mul hsnx_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one] at h1
      have huIcc : u ∈ Set.Icc 0 1 := ⟨hu0.le, (hux.trans_le hsnx_le).le⟩
      refine ⟨HPQR p q r u k, ⟨?_, ?_⟩, ?_⟩
      · rw [← HPQR_zero p q r k]; exact strictMonoOn_HPQR hp hq hk ⟨le_rfl, zero_le_one⟩ huIcc hu0
      · rw [← HPQR_snPQR_of_mem_Icc hp hq r hk hxIcc]
        exact strictMonoOn_HPQR hp hq hk huIcc ⟨hsnx_pos.le, hsnx_le⟩ hux
      · dsimp [u]; rw [snPQR_HPQR hp hq r hk huIcc, ← Real.rpow_mul hs0.le,
          one_div_mul_cancel hq.ne', Real.rpow_one]
  · have ht₁K : t₁ ∈ Set.Ioo 0 (KPQR p q r k) := ⟨ht₁.1, ht₁.2.trans_le hx.2⟩
    have ht₂K : t₂ ∈ Set.Ioo 0 (KPQR p q r k) := ⟨ht₂.1, ht₂.2.trans_le hx.2⟩
    have h1 := congrArg (fun z : ℝ ↦ z ^ (1 / q)) h_eq; dsimp only at h1
    rw [← Real.rpow_mul (snPQR_pos_of_mem_Ioo hp hq r hk ht₁K).le,
      ← Real.rpow_mul (snPQR_pos_of_mem_Ioo hp hq r hk ht₂K).le,
      mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one] at h1
    have h2 := congrArg (fun z : ℝ ↦ HPQR p q r z k) h1
    rwa [HPQR_snPQR_of_mem_Icc hp hq r hk ⟨ht₁K.1.le, ht₁K.2.le⟩,
      HPQR_snPQR_of_mem_Icc hp hq r hk ⟨ht₂K.1.le, ht₂K.2.le⟩] at h2

private lemma snPQR_rpow_jacobian {p q r a b c t k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (ht : t ∈ Set.Ioo 0 (KPQR p q r k)) :
    |cnPQR p q r t k * dnPQR p q r t k * q * snPQR p q r t k ^ (q - 1)| *
        ((1 / q) * ((snPQR p q r t k ^ q) ^ ((a + 1) / q - 1) *
          (1 - snPQR p q r t k ^ q) ^ ((b - 1) / p) *
          (1 - k ^ q * snPQR p q r t k ^ q) ^ ((c - 1) / conjExp r))) =
      snPQR p q r t k ^ a * cnPQR p q r t k ^ b * dnPQR p q r t k ^ c := by
  have htIcc := Ioo_subset_Icc_self ht
  have hs0 := snPQR_pos_of_mem_Ioo hp hq r hk ht
  have hc0 := cnPQR_pos_of_mem_Ioo hp hq r hk ht
  have hd0 := dnPQR_pos hp hq r hk t
  have hsub1 : 0 < 1 - snPQR p q r t k ^ q :=
    sub_pos.mpr (Real.rpow_lt_one hs0.le (snPQR_lt_one_of_mem_Ioo hp hq r hk ht) hq)
  have hsub2 : 0 < 1 - k ^ q * snPQR p q r t k ^ q := by
    have := mul_le_of_le_one_right (Real.rpow_nonneg hk.1 q)
      (Real.rpow_le_one hs0.le (snPQR_lt_one_of_mem_Ioo hp hq r hk ht).le hq.le)
    linarith [rpow_lt_one_of_Ico hq hk]
  have hpow_s : (snPQR p q r t k ^ q) ^ ((a + 1) / q - 1) * snPQR p q r t k ^ (q - 1) =
      snPQR p q r t k ^ a := by
    rw [← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]; congr 1; field_simp [hq.ne']; ring
  have hpow_c : (1 - snPQR p q r t k ^ q) ^ ((b - 1) / p) * cnPQR p q r t k =
      cnPQR p q r t k ^ b := by
    rw [cnPQR_eq_of_mem_Icc hp hq r hk htIcc, ← Real.rpow_mul hsub1.le, ← Real.rpow_add hsub1]
    congr 1; field_simp [(zero_lt_one.trans hp).ne']; ring
  have hpow_d : (1 - k ^ q * snPQR p q r t k ^ q) ^ ((c - 1) / conjExp r) * dnPQR p q r t k =
      dnPQR p q r t k ^ c := by
    rw [dnPQR_eq_of_mem_Icc hp hq hr hk htIcc,
      one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne',
      ← Real.rpow_mul hsub2.le, ← Real.rpow_add hsub2]
    congr 1; field_simp [(conjExp_pos hr).ne']; ring
  rw [abs_of_pos (by positivity),
    show cnPQR p q r t k * dnPQR p q r t k * q * snPQR p q r t k ^ (q - 1) *
        ((1 / q) * ((snPQR p q r t k ^ q) ^ ((a + 1) / q - 1) *
          (1 - snPQR p q r t k ^ q) ^ ((b - 1) / p) *
          (1 - k ^ q * snPQR p q r t k ^ q) ^ ((c - 1) / conjExp r))) =
      (q * (1 / q)) * ((snPQR p q r t k ^ q) ^ ((a + 1) / q - 1) * snPQR p q r t k ^ (q - 1)) *
        ((1 - snPQR p q r t k ^ q) ^ ((b - 1) / p) * cnPQR p q r t k) *
        ((1 - k ^ q * snPQR p q r t k ^ q) ^ ((c - 1) / conjExp r) * dnPQR p q r t k) by ring,
    mul_one_div_cancel hq.ne', one_mul, hpow_s, hpow_c, hpow_d]

private lemma integral_snPQR_cnPQR_dnPQR_eq_rpow_integral {p q r a b c x k : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    ∫ t in (0 : ℝ)..x, snPQR p q r t k ^ a * cnPQR p q r t k ^ b * dnPQR p q r t k ^ c =
      (1 / q) * ∫ s in (0 : ℝ)..(snPQR p q r x k ^ q),
        s ^ ((a + 1) / q - 1) * (1 - s) ^ ((b - 1) / p) *
          (1 - k ^ q * s) ^ ((c - 1) / conjExp r) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [snPQR_zero hp hq r k hk, Real.zero_rpow hq.ne']
  · have hsnx_pos : 0 < snPQR p q r x k := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [snPQR_KPQR hp hq r k hk]; exact zero_lt_one
      · exact snPQR_pos_of_mem_Ioo hp hq r hk ⟨hx0, hlt⟩
    obtain ⟨himg, hinj⟩ := snPQR_rpow_bij_data hp hq hk ⟨hx0, hx.2⟩
    exact integral_Ioo_image_eq hx0 (Real.rpow_pos_of_pos hsnx_pos q) himg hinj
      (fun t ht ↦ (hasDerivAt_snPQR_of_mem_Ioo hp hq hr hk ⟨ht.1, ht.2.trans_le hx.2⟩).rpow_const
        (Or.inl (snPQR_pos_of_mem_Ioo hp hq r hk ⟨ht.1, ht.2.trans_le hx.2⟩).ne'))
      (fun t ht ↦ snPQR_rpow_jacobian hp hq hr hk ⟨ht.1, ht.2.trans_le hx.2⟩)

private lemma beta_mul_gamma_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b * Real.Gamma (a + b) = Real.Gamma a * Real.Gamma b := by
  rw [ProbabilityTheory.beta]; exact div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'

private lemma beta_add_nat_left_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ProbabilityTheory.beta (a + n) b = ProbabilityTheory.beta a b *
      ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have habn : a + (n : ℝ) + b ≠ 0 := by positivity
    rw [show a + ((n + 1 : ℕ) : ℝ) = (a + (n : ℝ)) + 1 by push_cast; ring,
      ProbabilityTheory.beta_add_one_left (by positivity) habn, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    field_simp [habn, (ascPochhammer_pos n (a + b) (add_pos ha hb)).ne']; ring

private lemma ordinaryHypergeometric_zero (a b c : ℝ) :
    ordinaryHypergeometric a b c (0 : ℝ) = 1 := by
  rw [← appellF1_zero_right a b 0 c (0 : ℝ), appellF1_def]
  refine (tsum_eq_single (0, 0) fun p hp ↦ ?_).trans ?_
  · rcases p with ⟨m, n⟩
    rcases eq_or_ne m 0 with rfl | hm
    · have hn : n ≠ 0 := fun h ↦ hp (by simp [h])
      simp [hn]
    · simp [hm]
  · simp [appellF1Coeff_def]

private lemma ordinaryHypergeometric_add_one_add_one {α β γ x : ℝ}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    ordinaryHypergeometric (α + 1) (β + 1) (γ + 1) x = (γ / (α * x)) *
      (ordinaryHypergeometric α (β + 1) γ x - ordinaryHypergeometric α β γ x) := by
  have hsub := ordinaryHypergeometric_sub_left_one (β + 1) α hγ
    (by simpa [Real.norm_eq_abs] using hx1)
  rw [add_sub_cancel_right] at hsub
  rw [ordinaryHypergeometric_symm (α + 1) (β + 1) (γ + 1),
    ordinaryHypergeometric_symm α (β + 1) γ,
    ordinaryHypergeometric_symm α β γ, hsub]; field_simp [hα, hγ, hx0]

/-- Auxiliary constant $\pi_{v^*, q}$ with the convention $1^* = \infty$ and
$\pi_{\infty, q} = 2$. -/
def piConjPQ (v q : ℝ) : ℝ := if v = 1 then 2 else piPQ (conjExp v) q

theorem piConjPQ_def (v q : ℝ) :
    piConjPQ v q = if v = 1 then 2 else piPQ (conjExp v) q := rfl

theorem piConjPQ_div_two_eq_beta {v q : ℝ} (hv : 1 ≤ v) (hq : 0 < q) :
    piConjPQ v q / 2 = (1 / q) * ProbabilityTheory.beta (1 / v) (1 / q) := by
  rcases eq_or_lt_of_le hv with rfl | hgt
  · rw [piConjPQ_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, div_one,
      ProbabilityTheory.beta_one_left (one_div_pos.mpr hq)]; field_simp [hq.ne']
  · rw [piConjPQ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
      piPQ_eq_beta (conjExp_gt_one hgt) hq, conjExp_conjExp hgt.ne']; ring

/-! ### 2. Theorem 4.1 and Corollary 4.2: Incomplete and Complete Integral Formulae -/

/-- **Theorem 4.1 (`thm:intformula`, Eq. (4.1))**: Incomplete product integral of powers of
$\sn_{p,q,r}$, $\cn_{p,q,r}$, and $\dn_{p,q,r}$ on $[0, x)$ expressed via Appell's $F_1$ series. -/
theorem integral_snPQR_cnPQR_dnPQR_eq_appellF1 {p q r a b c x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (ha : -1 < a) (hx : x ∈ Set.Ico 0 (KPQR p q r k)) :
    ∫ t in (0 : ℝ)..x, snPQR p q r t k ^ a * cnPQR p q r t k ^ b * dnPQR p q r t k ^ c =
      (1 / (a + 1)) * snPQR p q r x k ^ (a + 1) *
        appellF1 ((a + 1) / q) ((1 - b) / p) ((1 - c) / conjExp r) ((a + 1) / q + 1)
          (snPQR p q r x k ^ q) (k ^ q * snPQR p q r x k ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha1 : 0 < a + 1 := by linarith
  have hs0 : 0 ≤ snPQR p q r x k := snPQR_nonneg_of_mem_Icc hp hq0 r hk ⟨hx.1, hx.2.le⟩
  have hsq1 : snPQR p q r x k ^ q < 1 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [snPQR_zero hp hq0 r k hk, Real.zero_rpow hq0.ne']
    · exact Real.rpow_lt_one hs0 (snPQR_lt_one_of_mem_Ioo hp hq0 r hk ⟨hx_pos, hx.2⟩) hq0
  have hkq : |k ^ q| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hk.1 q)]; exact rpow_lt_one_of_Ico hq0 hk
  rw [integral_snPQR_cnPQR_dnPQR_eq_rpow_integral (a := a) (b := b) (c := c)
      hp hq0 hr hk ⟨hx.1, hx.2.le⟩,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1
      (β := (b - 1) / p) (γ := (c - 1) / conjExp r) (div_pos ha1 hq0)
      (Real.rpow_nonneg hs0 q) hsq1 hkq,
    show -((b - 1) / p) = (1 - b) / p by ring,
    show -((c - 1) / conjExp r) = (1 - c) / conjExp r by ring,
    show (snPQR p q r x k ^ q) ^ ((a + 1) / q) = snPQR p q r x k ^ (a + 1) by
      rw [← Real.rpow_mul hs0]; congr 1; field_simp [hq0.ne']]
  field_simp [hq0.ne', ha1.ne']

/-- **Theorem 4.1 (`thm:intformula`, Eq. (4.2))**: Complete product integral of powers of
$\sn_{p,q,r}$, $\cn_{p,q,r}$, and $\dn_{p,q,r}$ on $[0, K_{p,q,r}(k)]$. -/
theorem integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric {p q r a b c k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (ha : -1 < a) (hb : 1 - p < b) :
    ∫ t in (0 : ℝ)..KPQR p q r k,
        snPQR p q r t k ^ a * cnPQR p q r t k ^ b * dnPQR p q r t k ^ c =
      (1 / q) * ProbabilityTheory.beta ((a + 1) / q) ((b - 1) / p + 1) *
        ordinaryHypergeometric ((a + 1) / q) ((1 - c) / conjExp r)
          ((a + 1) / q + (b - 1) / p + 1) (k ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  set α := (a + 1) / q; set β := (b - 1) / p + 1
  have hα : 0 < α := div_pos (by linarith) hq0
  have hβ : 0 < β := by
    have : -1 < (b - 1) / p := (lt_div_iff₀ hp0).mpr (by linarith); dsimp [β]; linarith
  have hsub := integral_snPQR_cnPQR_dnPQR_eq_rpow_integral (a := a) (b := b) (c := c)
    hp hq0 hr hk ⟨(KPQR_pos hp hq0 r hk).le, le_rfl⟩
  rw [snPQR_KPQR hp hq0 r k hk, Real.one_rpow] at hsub
  have hkq : |k ^ q| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hk.1 q)]; exact rpow_lt_one_of_Ico hq0 hk
  have heul := Real.ordinaryHypergeometric_eq_euler_integral ((1 - c) / conjExp r)
    (a := α) (c := α + β) hα (by linarith) hkq
  rw [show α + β - α - 1 = (b - 1) / p by dsimp [α, β]; ring,
    show α + β - α = β by dsimp [α, β]; ring,
    show -((1 - c) / conjExp r) = (c - 1) / conjExp r by ring] at heul
  rw [add_assoc α, hsub, heul, mul_assoc (1 / q), ← mul_assoc (ProbabilityTheory.beta α β),
    mul_div_assoc', beta_mul_gamma_add hα hβ,
    div_self (mul_ne_zero (Real.Gamma_pos_of_pos hα).ne' (Real.Gamma_pos_of_pos hβ).ne'), one_mul]

/-- **Corollary 4.2 (`cor:sinacosb`, Kobayashi–Takeuchi Theorem 3.1, part 1)**: Incomplete
integral of $\sin_{p,q}^a t \cos_{p,q}^b t$ on $[0, x)$ for $x \in [0, \pi_{p,q}/2)$. -/
theorem integral_sinPQ_cosPQ_eq_hypergeometric {p q a b x : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : -1 < a) (hx : x ∈ Set.Ico 0 (piPQ p q / 2)) :
    ∫ t in (0 : ℝ)..x, sinPQ p q t ^ a * cosPQ p q t ^ b =
      (1 / (a + 1)) * sinPQ p q x ^ (a + 1) *
        ordinaryHypergeometric ((a + 1) / q) ((1 - b) / p) ((a + 1) / q + 1)
          (sinPQ p q x ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h := integral_snPQR_cnPQR_dnPQR_eq_appellF1 (a := a) (b := b) (c := 0)
    hp hq (by norm_num : (1 : ℝ) < 2) ⟨le_rfl, zero_lt_one⟩ ha (by rwa [KPQR_zero_modulus hp hq0])
  simpa only [snPQR_zero_modulus hp hq0, cnPQR_zero_modulus hp hq0, dnPQR_zero_modulus hq0,
    Real.rpow_zero, mul_one, Real.zero_rpow hq0.ne', zero_mul, appellF1_zero_right] using h

/-- **Corollary 4.2 (`cor:sinacosb`, Kobayashi–Takeuchi Theorem 3.1, part 2)**: Definite
integral of $\sin_{p,q}^a t \cos_{p,q}^b t$ on $[0, \pi_{p,q}/2]$. -/
theorem integral_sinPQ_cosPQ_piPQ_div_two_eq_beta {p q a b : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : -1 < a) (hb : 1 - p < b) :
    ∫ t in (0 : ℝ)..(piPQ p q / 2), sinPQ p q t ^ a * cosPQ p q t ^ b =
      (1 / q) * ProbabilityTheory.beta ((a + 1) / q) ((b - 1) / p + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h := integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric (a := a) (b := b) (c := 0)
    hp hq (by norm_num : (1 : ℝ) < 2) ⟨le_rfl, zero_lt_one⟩ ha hb
  simpa only [KPQR_zero_modulus hp hq0, snPQR_zero_modulus hp hq0, cnPQR_zero_modulus hp hq0,
    dnPQR_zero_modulus hq0, Real.rpow_zero, mul_one, Real.zero_rpow hq0.ne',
    ordinaryHypergeometric_zero] using h

/-! ### 3. Theorem 4.3: Hypergeometric Representations of $K_{p,q,r}(k)$ and $E_{p,q,r}(k)$ -/

private lemma integral_one_sub_rpow_mul_one_sub_mul_rpow_eq_hypergeometric {p q α k : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ α =
      (piPQ p q / 2) *
        ordinaryHypergeometric (1 / q) (-α) (1 / conjExp p + 1 / q) (k ^ q) := by
  have h1q : 0 < 1 / q := one_div_pos.mpr hq
  have h1p : 0 < 1 / conjExp p := one_div_pos.mpr (conjExp_pos hp)
  have hkq : |k ^ q| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hk.1 q)]; exact rpow_lt_one_of_Ico hq hk
  obtain ⟨himg, hinj⟩ := rpow_bij_Ioo_zero_one hq
  have h1p_exp : 1 / conjExp p - 1 = -(1 / p) := by
    rw [← one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hp).ne']; ring
  have hsubst : ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ α =
      (1 / q) * ∫ s in (0 : ℝ)..1,
        s ^ (1 / q - 1) * (1 - s) ^ (1 / conjExp p - 1) * (1 - k ^ q * s) ^ α := by
    refine integral_Ioo_image_eq zero_lt_one zero_lt_one himg hinj
      (fun t ht ↦ (hasDerivAt_id' t).rpow_const (Or.inl ht.1.ne')) fun t ht ↦ ?_
    have hts : (t ^ q) ^ (1 / q - 1) * t ^ (q - 1) = 1 := by
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1,
        show q * (1 / q - 1) + (q - 1) = 0 by field_simp [hq.ne']; ring, Real.rpow_zero]
    rw [abs_of_pos (mul_pos (mul_pos zero_lt_one hq) (Real.rpow_pos_of_pos ht.1 _)), h1p_exp,
      show 1 * q * t ^ (q - 1) * ((1 / q) * ((t ^ q) ^ (1 / q - 1) *
          (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ α)) =
        (q * (1 / q)) * ((t ^ q) ^ (1 / q - 1) * t ^ (q - 1)) *
          (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ α by ring,
      mul_one_div_cancel hq.ne', one_mul, hts, one_mul]
  have heul := Real.ordinaryHypergeometric_eq_euler_integral (-α)
    (a := 1 / q) (c := 1 / conjExp p + 1 / q) h1q (by linarith) hkq
  rw [show 1 / conjExp p + 1 / q - 1 / q = 1 / conjExp p by ring, neg_neg] at heul
  have hγ_ne : Real.Gamma (1 / q) * Real.Gamma (1 / conjExp p) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos h1q).ne' (Real.Gamma_pos_of_pos h1p).ne'
  rw [hsubst, heul, piPQ_eq_beta hp hq, add_comm (1 / conjExp p) (1 / q),
    ProbabilityTheory.beta_comm (1 / conjExp p) (1 / q),
    show 2 / q * ProbabilityTheory.beta (1 / q) (1 / conjExp p) / 2 =
      (1 / q) * ProbabilityTheory.beta (1 / q) (1 / conjExp p) by ring,
    mul_assoc (1 / q), ← mul_assoc (ProbabilityTheory.beta (1 / q) (1 / conjExp p)),
    mul_div_assoc', beta_mul_gamma_add h1q h1p, div_self hγ_ne, one_mul]

/-- Hypergeometric representation of $K_{p,q,r}(k)$ valid for all $q > 0$ (including $q = 1$). -/
theorem KPQR_eq_hypergeometric_of_pos {p q r k : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) :
    KPQR p q r k = (piPQ p q / 2) *
      ordinaryHypergeometric (1 / q) (1 / conjExp r) (1 / conjExp p + 1 / q) (k ^ q) := by
  rw [KPQR_def, show -(1 - 1 / r) = -(1 / conjExp r) by
    rw [one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']]
  simpa only [neg_neg] using
    integral_one_sub_rpow_mul_one_sub_mul_rpow_eq_hypergeometric (α := -(1 / conjExp r)) hp hq hk

/-- Hypergeometric representation of $E_{p,q,r}(k)$ valid for all $q > 0$ (including $q = 1$). -/
theorem EPQR_eq_hypergeometric_of_pos {p q r k : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) :
    EPQR p q r k = (piPQ p q / 2) *
      ordinaryHypergeometric (1 / q) (-(1 / r)) (1 / conjExp p + 1 / q) (k ^ q) := by
  rw [EPQR_def]; simpa only [mul_comm] using
    integral_one_sub_rpow_mul_one_sub_mul_rpow_eq_hypergeometric (α := 1 / r) hp hq hk

/-- **Theorem 4.3 (`thm:choukika`, Takeuchi 2016, part 1)**: Hypergeometric representation of
$K_{p,q,r}(k)$ for $p, q, r > 1$ and $k \in [0, 1)$. -/
theorem KPQR_eq_hypergeometric {p q r k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) :
    KPQR p q r k = (piPQ p q / 2) *
      ordinaryHypergeometric (1 / q) (1 / conjExp r) (1 / conjExp p + 1 / q) (k ^ q) :=
  KPQR_eq_hypergeometric_of_pos hp (zero_lt_one.trans hq) hr hk

/-- **Theorem 4.3 (`thm:choukika`, Takeuchi 2016, part 2)**: Hypergeometric representation of
$E_{p,q,r}(k)$ for $p, q > 1$, $r \in \mathbb{R}$, and $k \in [0, 1)$. -/
theorem EPQR_eq_hypergeometric {p q r k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hk : k ∈ Set.Ico 0 1) :
    EPQR p q r k = (piPQ p q / 2) *
      ordinaryHypergeometric (1 / q) (-(1 / r)) (1 / conjExp p + 1 / q) (k ^ q) :=
  EPQR_eq_hypergeometric_of_pos hp (zero_lt_one.trans hq) hk

/-! ### 4. Theorem 4.4, Corollaries 4.5–4.6, Classical Wallis Formula, and Remark 4.7 -/

/-- **Theorem 4.4 (`thm:wallisI`, Wallis-type integral formula I for $\sn_{p,q,r}$)**: For
$p, q, r > 1$, $k \in [0, 1)$, $n \in \mathbb{N}$, and $R \in (-1, q - 1]$ with
$1/u := (R + 1)/q$. -/
theorem wallisI_snPQR {p q r R k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (n : ℕ) (hR : R ∈ Set.Ioc (-1) (q - 1)) :
    let u := q / (R + 1)
    ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ (q * n + R) =
      (((ascPochhammer ℝ n).eval (1 / u)) /
          ((R + 1) * (ascPochhammer ℝ n).eval (1 / conjExp p + 1 / u))) *
        (piPQ p u / 2) *
        ordinaryHypergeometric (1 / u + n) (1 / conjExp r)
          (1 / conjExp p + 1 / u + n) (k ^ q) := by
  intro u
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR1 : 0 < R + 1 := by linarith [hR.1]
  have hu_pos : 0 < u := div_pos hq0 hR1
  have hinv_u : 1 / u = (R + 1) / q := by dsimp [u]; rw [one_div_div]
  have ha : -1 < q * (n : ℝ) + R := by
    have : 0 ≤ q * (n : ℝ) := mul_nonneg hq0.le (Nat.cast_nonneg n); linarith [hR.1]
  have h := integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric (a := q * n + R) (b := 0) (c := 0)
    hp hq hr hk ha (by linarith)
  simp only [Real.rpow_zero, mul_one] at h
  have hexp1 : (q * (n : ℝ) + R + 1) / q = 1 / u + n := by rw [hinv_u]; field_simp [hq0.ne']; ring
  have hexp2 : (0 - 1) / p + 1 = 1 / conjExp p := by
    rw [show (0 - 1) / p + 1 = 1 - 1 / p by ring, one_sub_one_div_eq_one_div_conjExp hp0.ne']
  rw [show (q * (n : ℝ) + R + 1) / q + (0 - 1) / p + 1 = 1 / conjExp p + 1 / u + n by
      rw [hexp1, add_assoc, hexp2]; ring,
    hexp1, hexp2, show (1 - 0) / conjExp r = 1 / conjExp r by ring,
    beta_add_nat_left_eq (one_div_pos.mpr hu_pos) (one_div_pos.mpr (conjExp_pos hp)) n,
    add_comm (1 / u) (1 / conjExp p), ProbabilityTheory.beta_comm (1 / u) (1 / conjExp p)] at h
  rw [h, piPQ_eq_beta hp hu_pos, hinv_u]; dsimp [u]; field_simp [hq0.ne', hR1.ne']

/-- **Theorem 4.4 (`thm:wallisI`, Wallis-type integral formula I for $\cn_{p,q,r}$)**: For
$p, q, r > 1$, $k \in [0, 1)$, $n \in \mathbb{N}$, and $R \in (1 - p, 1]$ with
$1/v := (R + p - 1)/p$. -/
theorem wallisI_cnPQR {p q r R k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (n : ℕ) (hR : R ∈ Set.Ioc (1 - p) 1) :
    let v := p / (R + p - 1)
    ∫ t in (0 : ℝ)..KPQR p q r k, cnPQR p q r t k ^ (p * n + R) =
      (((ascPochhammer ℝ n).eval (1 / v)) /
          ((ascPochhammer ℝ n).eval (1 / q + 1 / v))) *
        (piConjPQ v q / 2) *
        ordinaryHypergeometric (1 / q) (1 / conjExp r) (1 / q + 1 / v + n) (k ^ q) := by
  intro v
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hv_ge : 1 ≤ v := (one_le_div (by linarith [hR.1])).mpr (by linarith [hR.2])
  have hinv_v : 1 / v = (R + p - 1) / p := by dsimp [v]; rw [one_div_div]
  have hb : 1 - p < p * (n : ℝ) + R := by
    have : 0 ≤ p * (n : ℝ) := mul_nonneg hp0.le (Nat.cast_nonneg n); linarith [hR.1]
  have h := integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric (a := 0) (b := p * n + R) (c := 0)
    hp hq hr hk (by norm_num) hb
  simp only [zero_add, Real.rpow_zero, one_mul, mul_one] at h
  have hexp1 : (p * (n : ℝ) + R - 1) / p + 1 = 1 / v + n := by
    rw [hinv_v]; field_simp [hp0.ne']; ring
  rw [show 1 / q + (p * (n : ℝ) + R - 1) / p + 1 = 1 / q + 1 / v + n by
      rw [add_assoc, hexp1]; ring,
    hexp1, show (1 - 0) / conjExp r = 1 / conjExp r by ring,
    ProbabilityTheory.beta_comm (1 / q) (1 / v + n),
    beta_add_nat_left_eq (one_div_pos.mpr (zero_lt_one.trans_le hv_ge)) (one_div_pos.mpr hq0) n,
    ← mul_assoc (1 / q), ← piConjPQ_div_two_eq_beta hv_ge hq0] at h
  rw [h, add_comm (1 / q) (1 / v), mul_comm (piConjPQ v q / 2)]

/-- **Theorem 4.4 (`thm:wallisI`, Wallis-type integral formula I for $\dn_{p,q,r}$)**: For
$p, q, r > 1$, $k \in [0, 1)$, and $c \in \mathbb{R}$. -/
theorem wallisI_dnPQR {p q r c k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) :
    ∫ t in (0 : ℝ)..KPQR p q r k, dnPQR p q r t k ^ c =
      (piPQ p q / 2) *
        ordinaryHypergeometric (1 / q) ((1 - c) / conjExp r)
          (1 / conjExp p + 1 / q) (k ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := integral_snPQR_cnPQR_dnPQR_KPQR_eq_hypergeometric (a := 0) (b := 0) (c := c)
    hp hq hr hk (by norm_num) (by linarith)
  simp only [zero_add, Real.rpow_zero, one_mul] at h
  have hexp1 : (0 - 1) / p + 1 = 1 / conjExp p := by
    rw [show (0 - 1) / p + 1 = 1 - 1 / p by ring, one_sub_one_div_eq_one_div_conjExp hp0.ne']
  rw [show 1 / q + (0 - 1) / p + 1 = 1 / conjExp p + 1 / q by rw [add_assoc, hexp1]; ring,
    hexp1, ProbabilityTheory.beta_comm (1 / q) (1 / conjExp p)] at h
  rw [h, piPQ_eq_beta hp (zero_lt_one.trans hq)]; ring

/-- **Corollary 4.5 (`cor:KT`, Kobayashi–Takeuchi Theorem 3.2, part 1)**: Wallis-type integral
formula for $\sin_{p,q}^{qn + R} t$ on $[0, \pi_{p,q}/2]$. -/
theorem wallisI_sinPQ {p q R : ℝ} (hp : 1 < p) (hq : 1 < q)
    (n : ℕ) (hR : R ∈ Set.Ioc (-1) (q - 1)) :
    let u := q / (R + 1)
    ∫ t in (0 : ℝ)..(piPQ p q / 2), sinPQ p q t ^ (q * n + R) =
      (((ascPochhammer ℝ n).eval (1 / u)) /
          ((R + 1) * (ascPochhammer ℝ n).eval (1 / conjExp p + 1 / u))) *
        (piPQ p u / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  simpa only [KPQR_zero_modulus hp hq0, snPQR_zero_modulus hp hq0, Real.zero_rpow hq0.ne',
    ordinaryHypergeometric_zero, mul_one] using
    wallisI_snPQR hp hq (by norm_num : (1 : ℝ) < 2) ⟨le_rfl, zero_lt_one⟩ n hR

/-- **Corollary 4.5 (`cor:KT`, Kobayashi–Takeuchi Theorem 3.2, part 2)**: Wallis-type integral
formula for $\cos_{p,q}^{pn + R} t$ on $[0, \pi_{p,q}/2]$. -/
theorem wallisI_cosPQ {p q R : ℝ} (hp : 1 < p) (hq : 1 < q)
    (n : ℕ) (hR : R ∈ Set.Ioc (1 - p) 1) :
    let v := p / (R + p - 1)
    ∫ t in (0 : ℝ)..(piPQ p q / 2), cosPQ p q t ^ (p * n + R) =
      (((ascPochhammer ℝ n).eval (1 / v)) /
          ((ascPochhammer ℝ n).eval (1 / q + 1 / v))) *
        (piConjPQ v q / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  simpa only [KPQR_zero_modulus hp hq0, cnPQR_zero_modulus hp hq0, Real.zero_rpow hq0.ne',
    ordinaryHypergeometric_zero, mul_one] using
    wallisI_cnPQR hp hq (by norm_num : (1 : ℝ) < 2) ⟨le_rfl, zero_lt_one⟩ n hR

/-- **Corollary 4.6 (`cor:KTcor`, part 1a)**: Dual-exponent Wallis integral for
$\sin_{q^*,q}^{qn}$. -/
theorem wallis_sinPQ_mul {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∫ t in (0 : ℝ)..(piPQ (conjExp q) q / 2), sinPQ (conjExp q) q t ^ (q * n) =
      (((ascPochhammer ℝ n).eval (1 / q)) / ((ascPochhammer ℝ n).eval (2 / q))) *
        (piPQ (conjExp q) q / 2) := by
  have h := wallisI_sinPQ (R := 0) (conjExp_gt_one hq) hq n ⟨by norm_num, by linarith⟩
  dsimp only at h
  rwa [add_zero, zero_add, div_one, one_mul, conjExp_conjExp hq.ne',
    show 1 / q + 1 / q = 2 / q by ring] at h

/-- **Corollary 4.6 (`cor:KTcor`, part 1b)**: Dual-exponent Wallis integral for
$\cos_{q^*,q}^{q^*n}$. -/
theorem wallis_cosPQ_mul {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∫ t in (0 : ℝ)..(piPQ (conjExp q) q / 2), cosPQ (conjExp q) q t ^ (conjExp q * n) =
      (((ascPochhammer ℝ n).eval (1 / q)) / ((ascPochhammer ℝ n).eval (2 / q))) *
        (piPQ (conjExp q) q / 2) := by
  have h := wallisI_cosPQ (conjExp_gt_one hq) hq n ⟨sub_neg.mpr (conjExp_gt_one hq), zero_le_one⟩
  dsimp only at h
  rwa [add_zero, show conjExp q / ((0 : ℝ) + conjExp q - 1) = q by
      rw [conjExp_def]; field_simp [sub_ne_zero.mpr hq.ne']; ring,
    piConjPQ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq.ne',
    show 1 / q + 1 / q = 2 / q by ring] at h

/-- **Corollary 4.6 (`cor:KTcor`, part 2a)**: Dual-exponent Wallis integral for
$\sin_{q^*,q}^{qn + q - 1}$. -/
theorem wallis_sinPQ_mul_add_sub_one {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∫ t in (0 : ℝ)..(piPQ (conjExp q) q / 2), sinPQ (conjExp q) q t ^ (q * n + q - 1) =
      ((ascPochhammer ℝ n).eval 1) / ((ascPochhammer ℝ n).eval (1 / q + 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp := conjExp_gt_one hq
  have h := wallisI_sinPQ hp hq n ⟨by linarith, le_rfl⟩
  dsimp only at h
  rw [show q * (n : ℝ) + (q - 1) = q * (n : ℝ) + q - 1 by ring,
    show q / (q - 1 + 1) = 1 by field_simp [hq0.ne']; ring, div_one,
    piPQ_one_right hp, conjExp_conjExp hq.ne'] at h
  rw [h]; field_simp [hq0.ne']; ring

/-- **Corollary 4.6 (`cor:KTcor`, part 2b)**: Dual-exponent Wallis integral for
$\cos_{q^*,q}^{q^*n + 1}$. -/
theorem wallis_cosPQ_mul_add_one {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∫ t in (0 : ℝ)..(piPQ (conjExp q) q / 2), cosPQ (conjExp q) q t ^ (conjExp q * n + 1) =
      ((ascPochhammer ℝ n).eval 1) / ((ascPochhammer ℝ n).eval (1 / q + 1)) := by
  have hp := conjExp_gt_one hq
  have h := wallisI_cosPQ hp hq n ⟨by linarith, le_rfl⟩
  dsimp only at h
  rw [show conjExp q / (1 + conjExp q - 1) = 1 by field_simp [(zero_lt_one.trans hp).ne']; ring,
    div_one, show piConjPQ 1 q = 2 by simp [piConjPQ_def]] at h
  rw [h]; ring

private lemma doubleFactorial_pos (k : ℕ) : 0 < k‼ := by
  induction k using Nat.twoStepInduction with
  | zero | one => decide
  | more k ih _ => rw [Nat.doubleFactorial_add_two]; positivity

private lemma doubleFactorial_two_mul_succ (n : ℕ) :
    ((2 * (n + 1))‼ : ℝ) = (2 * (n : ℝ) + 2) * ((2 * n)‼ : ℝ) := by
  exact_mod_cast (by simp [Nat.mul_add] : (2 * (n + 1))‼ = (2 * n + 2) * (2 * n)‼)

private lemma ascPochhammer_half_div_one (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval 1 =
      ((2 * n - 1)‼ : ℝ) / ((2 * n)‼ : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2n0 : ((2 * n)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    have h2n1 : ((2 * (n + 1) - 1)‼ : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n - 1)‼ : ℝ) := by
      cases n with
      | zero => simp
      | succ m => exact_mod_cast (by
          rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega,
            show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_two]; ring :
          (2 * (m + 1 + 1) - 1)‼ = (2 * (m + 1) + 1) * (2 * (m + 1) - 1)‼)
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, doubleFactorial_two_mul_succ, h2n1,
      mul_div_mul_comm, ih, ← mul_div_mul_comm]
    field_simp [h2n0, (by positivity : ((n : ℝ) + 1) ≠ 0)]; ring

private lemma ascPochhammer_one_div_three_halves (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 / (ascPochhammer ℝ n).eval (1 / 2 + 1) =
      ((2 * n)‼ : ℝ) / ((2 * n + 1)‼ : ℝ) := by
  rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]
  induction n with
  | zero => simp
  | succ n ih =>
    have hden1 : (ascPochhammer ℝ n).eval (3 / 2) ≠ 0 :=
      (ascPochhammer_pos n (3 / 2) (by norm_num)).ne'
    have h2n0 : ((2 * n + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
    have h2n1 : ((2 * (n + 1) + 1)‼ : ℝ) = (2 * (n : ℝ) + 3) * ((2 * n + 1)‼ : ℝ) := by
      exact_mod_cast (by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two] :
        (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼)
    have hih := (div_eq_div_iff hden1 h2n0).mp ih
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, doubleFactorial_two_mul_succ, h2n1]
    field_simp [hden1, (by positivity : (3 / 2 + (n : ℝ)) ≠ 0), h2n0]
    linear_combination (2 * (n : ℝ) + 3) * ((n : ℝ) + 1) * hih

private lemma integral_sinPQ_two_eq_sin_pow (m : ℕ) :
    ∫ x in (0 : ℝ)..(piPQ (conjExp 2) 2 / 2), sinPQ (conjExp 2) 2 x ^ (m : ℝ) =
      ∫ x in (0 : ℝ)..(π / 2), Real.sin x ^ m := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [conjExp_two, piPQ_self_eq_piP h2, Real.piP_two]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [sinPQ_self_eq_sinP h2, Real.sinP_two, Real.rpow_natCast]

private lemma integral_cosPQ_two_eq_cos_pow (m : ℕ) :
    ∫ x in (0 : ℝ)..(piPQ (conjExp 2) 2 / 2), cosPQ (conjExp 2) 2 x ^ (m : ℝ) =
      ∫ x in (0 : ℝ)..(π / 2), Real.cos x ^ m := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [conjExp_two, piPQ_self_eq_piP h2, Real.piP_two,
    intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [cosPQ_self_eq_cosP h2 (by rwa [Real.piP_two]), Real.cosP_two, Real.rpow_natCast]

/-- **Classical Wallis integral formula (Eq. (1.2), even sine)**:
$\int_0^{\pi/2} \sin^{2n} x\,dx = \frac{(2n-1)!!}{(2n)!!} \frac{\pi}{2}$. -/
theorem wallis_sin_even (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), Real.sin x ^ (2 * n) =
      (((2 * n - 1)‼ : ℝ) / ((2 * n)‼ : ℝ)) * (π / 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := wallis_sinPQ_mul h2 n
  rwa [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
    integral_sinPQ_two_eq_sin_pow (2 * n), conjExp_two,
    piPQ_self_eq_piP h2, Real.piP_two, show (2 : ℝ) / 2 = 1 by norm_num,
    ascPochhammer_half_div_one] at h

/-- **Classical Wallis integral formula (Eq. (1.2), even cosine)**:
$\int_0^{\pi/2} \cos^{2n} x\,dx = \frac{(2n-1)!!}{(2n)!!} \frac{\pi}{2}$. -/
theorem wallis_cos_even (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), Real.cos x ^ (2 * n) =
      (((2 * n - 1)‼ : ℝ) / ((2 * n)‼ : ℝ)) * (π / 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := wallis_cosPQ_mul h2 n
  rwa [show conjExp 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by rw [conjExp_two]; push_cast; ring,
    integral_cosPQ_two_eq_cos_pow (2 * n), conjExp_two,
    piPQ_self_eq_piP h2, Real.piP_two, show (2 : ℝ) / 2 = 1 by norm_num,
    ascPochhammer_half_div_one] at h

/-- **Classical Wallis integral formula (Eq. (1.2), odd sine)**:
$\int_0^{\pi/2} \sin^{2n+1} x\,dx = \frac{(2n)!!}{(2n+1)!!}$. -/
theorem wallis_sin_odd (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), Real.sin x ^ (2 * n + 1) =
      ((2 * n)‼ : ℝ) / ((2 * n + 1)‼ : ℝ) := by
  have h := wallis_sinPQ_mul_add_sub_one (by norm_num : (1 : ℝ) < 2) n
  rwa [show (2 : ℝ) * (n : ℝ) + 2 - 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
    integral_sinPQ_two_eq_sin_pow (2 * n + 1), ascPochhammer_one_div_three_halves] at h

/-- **Classical Wallis integral formula (Eq. (1.2), odd cosine)**:
$\int_0^{\pi/2} \cos^{2n+1} x\,dx = \frac{(2n)!!}{(2n+1)!!}$. -/
theorem wallis_cos_odd (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), Real.cos x ^ (2 * n + 1) =
      ((2 * n)‼ : ℝ) / ((2 * n + 1)‼ : ℝ) := by
  have h := wallis_cosPQ_mul_add_one (by norm_num : (1 : ℝ) < 2) n
  rwa [show conjExp 2 * (n : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) by rw [conjExp_two]; push_cast; ring,
    integral_cosPQ_two_eq_cos_pow (2 * n + 1), ascPochhammer_one_div_three_halves] at h

/-- **Remark 4.7 (Kobayashi–Takeuchi Appendix)**: For $q > 1$ and $t \in [0, \pi_{q^*, q}/2]$,
$$\sin_{q^*, q} t = \cos_{q^*, q}^{q^* - 1}\left(\frac{\pi_{q^*, q}}{2} - t\right).$$ -/
theorem sinPQ_conjExp_eq_cosPQ_rpow {q t : ℝ} (hq : 1 < q)
    (ht : t ∈ Set.Icc 0 (piPQ (conjExp q) q / 2)) :
    sinPQ (conjExp q) q t =
      cosPQ (conjExp q) q (piPQ (conjExp q) q / 2 - t) ^ (conjExp q - 1) := by
  set p := conjExp q
  have hp : 1 < p := conjExp_gt_one hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1p : 1 - 1 / p = 1 / q := by
    simpa [p, conjExp_conjExp hq.ne'] using one_sub_one_div_eq_one_div_conjExp hp0.ne'
  set s := piPQ p q / 2 - t
  have hs : s ∈ Set.Icc 0 (piPQ p q / 2) := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rw [cosPQ_eq_of_mem_Icc hp hq0 hs, ← Real.rpow_mul (sub_nonneg.mpr (by
    simpa using Real.rpow_le_rpow (sinPQ_nonneg_of_mem_Icc hp hq0 hs)
      (sinPQ_mem_Icc hp hq0 s).2 hq0.le)),
    show (1 / p) * (p - 1) = 1 / q by rw [← h1p]; field_simp [hp0.ne']]
  set y := sinPQ p q s
  have hy0 : 0 ≤ y := sinPQ_nonneg_of_mem_Icc hp hq0 hs
  have hy1 : y ≤ 1 := (sinPQ_mem_Icc hp hq0 s).2
  let g : ℝ → ℝ := fun u ↦ arcsinPQ p q u + arcsinPQ p q ((1 - u ^ q) ^ (1 / q))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine (continuousOn_arcsinPQ hp hq0 |>.mono (Icc_subset_Icc_left (by norm_num))).add
      ((continuousOn_arcsinPQ hp hq0).comp
        ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le)).rpow_const
          fun _ _ ↦ Or.inr (one_div_nonneg.mpr hq0.le)) fun u hu ↦ ⟨?_, ?_⟩)
    · have := Real.rpow_nonneg
        (sub_nonneg.mpr (by simpa using Real.rpow_le_rpow hu.1 hu.2 hq0.le)) (1 / q); linarith
    · exact Real.rpow_le_one (sub_nonneg.mpr (by simpa using Real.rpow_le_rpow hu.1 hu.2 hq0.le))
        (by linarith [Real.rpow_nonneg hu.1 q]) (one_div_nonneg.mpr hq0.le)
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 u := fun u hu ↦ by
    have h1u : 0 < 1 - u ^ q := sub_pos.mpr (by simpa using Real.rpow_lt_rpow hu.1.le hu.2 hq0)
    set w := (1 - u ^ q) ^ (1 / q)
    have hw0 : 0 < w := Real.rpow_pos_of_pos h1u _
    have hw1 : w < 1 := Real.rpow_lt_one h1u.le (by linarith [Real.rpow_pos_of_pos hu.1 q])
      (one_div_pos.mpr hq0)
    have hd1 : HasDerivAt (arcsinPQ p q) ((1 - u ^ q) ^ (-(1 / p))) u := by
      simpa [abs_of_pos hu.1] using hasDerivAt_arcsinPQ hp hq0 ⟨by linarith [hu.1], hu.2⟩
    have hinner : HasDerivAt (fun z ↦ (1 - z ^ q) ^ (1 / q))
        (-(q * u ^ (q - 1)) * (1 / q) * (1 - u ^ q) ^ (1 / q - 1)) u :=
      ((((hasDerivAt_id' u).rpow_const (Or.inl hu.1.ne')).const_sub 1).congr_deriv
        (by ring)).rpow_const (Or.inl h1u.ne')
    have hd2 : HasDerivAt (arcsinPQ p q) ((1 - w ^ q) ^ (-(1 / p))) w := by
      simpa [abs_of_pos hw0] using hasDerivAt_arcsinPQ hp hq0 ⟨by linarith, hw1⟩
    have hwq : w ^ q = 1 - u ^ q := by
      dsimp [w]; rw [← Real.rpow_mul h1u.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    refine (hd1.add (hd2.comp u hinner)).congr_deriv ?_
    rw [hwq, sub_sub_cancel]
    have hpow_u : (u ^ q) ^ (-(1 / p)) * u ^ (q - 1) = 1 := by
      rw [← Real.rpow_mul hu.1.le, ← Real.rpow_add hu.1,
        show q * (-(1 / p)) + (q - 1) = q * (1 - 1 / p) - 1 by ring, h1p,
        mul_one_div_cancel hq0.ne', sub_self, Real.rpow_zero]
    rw [show 1 / q - 1 = -(1 / p) by linarith [h1p],
      show (1 - u ^ q) ^ (-(1 / p)) +
        (u ^ q) ^ (-(1 / p)) * (-(q * u ^ (q - 1)) * (1 / q) * (1 - u ^ q) ^ (-(1 / p))) =
        (1 - u ^ q) ^ (-(1 / p)) *
          (1 - (q * (1 / q)) * ((u ^ q) ^ (-(1 / p)) * u ^ (q - 1))) by ring,
      mul_one_div_cancel hq0.ne', one_mul, hpow_u, sub_self, mul_zero]
  have hg_const : g y = g 0 := by
    rcases eq_or_lt_of_le hy0 with h0 | hy0'
    · rw [← h0]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy0'
        (fun u hu ↦ hg_deriv u ⟨hu.1, hu.2.trans_le hy1⟩)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 y)
        (tendsto_Ioi_zero_of_continuousOn_Icc zero_lt_one hg_cont)
        (tendsto_Iio_of_continuousOn_Icc hy0' (hg_cont.mono (Icc_subset_Icc_right hy1)))
      simp only [intervalIntegral.integral_zero] at hftc; linarith
  dsimp [g] at hg_const
  rw [arcsinPQ_zero, Real.zero_rpow hq0.ne', sub_zero, Real.one_rpow, zero_add,
    arcsinPQ_one, arcsinPQ_sinPQ_of_mem_Icc hp hq0 ⟨by linarith [hs.1, piPQ_pos hp hq0], hs.2⟩]
    at hg_const
  have harc_eq : arcsinPQ p q ((1 - y ^ q) ^ (1 / q)) = t := by dsimp [s] at hg_const; linarith
  have hw_mem : (1 - y ^ q) ^ (1 / q) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hyq : y ^ q ≤ 1 := by simpa using Real.rpow_le_rpow hy0 hy1 hq0.le
    refine ⟨?_, Real.rpow_le_one (sub_nonneg.mpr hyq) (by linarith [Real.rpow_nonneg hy0 q])
      (one_div_nonneg.mpr hq0.le)⟩
    have := Real.rpow_nonneg (sub_nonneg.mpr hyq) (1 / q); linarith
  rw [← harc_eq, sinPQ_arcsinPQ hp hq0 hw_mem]

/-! ### 5. Theorem 4.8 and Corollary 4.9: Power-Integral Recurrence Relations -/

/-- The $a$-th power integral $I_a(k) := \int_0^{K_{p,q,r}(k)} \sn_{p,q,r}^a(t, k)\,dt$. -/
def snPowerIntegral (p q r a k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ a

theorem snPowerIntegral_def (p q r a k : ℝ) :
    snPowerIntegral p q r a k =
      ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ a := rfl

private lemma hasDerivAt_snPQR_rpow_cnPQR_rpow_dnPQR_rpow {p q r α β γ x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k ^ α * cnPQR p q r t k ^ β * dnPQR p q r t k ^ γ)
      (α * snPQR p q r x k ^ (α - 1) * cnPQR p q r x k ^ (β + 1) * dnPQR p q r x k ^ (γ + 1) -
        β * (q / p) * snPQR p q r x k ^ (α + q - 1) *
          cnPQR p q r x k ^ (β + 1 - p) * dnPQR p q r x k ^ (γ + 1) -
        γ * (q / conjExp r) * k ^ q * snPQR p q r x k ^ (α + q - 1) *
          cnPQR p q r x k ^ (β + 1) * dnPQR p q r x k ^ (γ + 1 - conjExp r)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs0 := snPQR_pos_of_mem_Ioo hp hq0 r hk hx
  have hc0 := cnPQR_pos_of_mem_Ioo hp hq0 r hk hx
  have hd0 := dnPQR_pos hp hq0 r hk x
  refine ((((hasDerivAt_snPQR_of_mem_Ioo hp hq0 hr hk hx).rpow_const
      (p := α) (Or.inl hs0.ne')).mul
    ((hasDerivAt_cnPQR_of_mem_Ioo hp hq0 hr hk hx).rpow_const
      (p := β) (Or.inl hc0.ne'))).mul
    ((hasDerivAt_dnPQR_of_mem_Ioo hp hq0 hr hk hx).rpow_const
      (p := γ) (Or.inl hd0.ne'))).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hs_aq : snPQR p q r x k ^ α * snPQR p q r x k ^ (q - 1) = snPQR p q r x k ^ (α + q - 1) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  have hc_b1 : cnPQR p q r x k * cnPQR p q r x k ^ β = cnPQR p q r x k ^ (β + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hc0.ne']
  have hc_bp : cnPQR p q r x k ^ (2 - p) * cnPQR p q r x k ^ (β - 1) =
      cnPQR p q r x k ^ (β + 1 - p) := by rw [← Real.rpow_add hc0]; congr 1; ring
  have hd_g1 : dnPQR p q r x k * dnPQR p q r x k ^ γ = dnPQR p q r x k ^ (γ + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hd0.ne']
  have hd_gr : dnPQR p q r x k ^ (2 - conjExp r) * dnPQR p q r x k ^ (γ - 1) =
      dnPQR p q r x k ^ (γ + 1 - conjExp r) := by rw [← Real.rpow_add hd0]; congr 1; ring
  rw [← hs_aq, ← hc_b1, ← hc_bp, ← hd_g1, ← hd_gr]; ring

private lemma cnPQR_rpow_p_eq {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    cnPQR p q r x k ^ p = 1 - snPQR p q r x k ^ q := by
  linarith [cnPQR_rpow_add_snPQR_rpow hp hq r hk hx]

private lemma dnPQR_rpow_conjExp_eq {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    dnPQR p q r x k ^ conjExp r = 1 - k ^ q * snPQR p q r x k ^ q := by
  linarith [dnPQR_rpow_add_k_rpow_mul_snPQR_rpow hp hq hr hk hx]

private lemma sub_one_mul_div_eq_div_conjExp {p q : ℝ} (hp : 1 < p) :
    (p - 1) * (q / p) = q / conjExp p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  calc (p - 1) * (q / p) = (1 - 1 / p) * q := by field_simp [hp0]
    _ = (1 / conjExp p) * q := by rw [one_sub_one_div_eq_one_div_conjExp hp0]
    _ = q / conjExp p := one_div_mul_eq_div _ _

/-- Auxiliary derivative identity in the proof of Theorem 4.8 (`thm:Iarelation`). -/
theorem hasDerivAt_snPQR_cnPQR_dnPQR_aux {p q r a x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k ^ (a + 1) * cnPQR p q r t k ^ (p - 1) *
        dnPQR p q r t k ^ (conjExp r - 1))
      ((a + 1) * snPQR p q r x k ^ a -
        (a + 1 + q / conjExp p + (a + 1 + q / r) * k ^ q) * snPQR p q r x k ^ (a + q) +
        (a + 1 + q / conjExp p + q / r) * k ^ q * snPQR p q r x k ^ (a + 2 * q)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hxIcc := Ioo_subset_Icc_self hx
  have hs0 := snPQR_pos_of_mem_Ioo hp hq0 r hk hx
  refine (hasDerivAt_snPQR_rpow_cnPQR_rpow_dnPQR_rpow hp hq hr hk hx).congr_deriv ?_
  have h1r : (conjExp r - 1) * (q / conjExp r) = q / r := by
    simpa [conjExp_conjExp hr.ne'] using sub_one_mul_div_eq_div_conjExp (q := q) (conjExp_gt_one hr)
  have hs_a2q : snPQR p q r x k ^ (a + q) = snPQR p q r x k ^ a * snPQR p q r x k ^ q :=
    Real.rpow_add hs0 a q
  have hs_a3q : snPQR p q r x k ^ (a + 2 * q) =
      snPQR p q r x k ^ a * snPQR p q r x k ^ q * snPQR p q r x k ^ q := by
    rw [show a + 2 * q = a + q + q by ring, Real.rpow_add hs0, hs_a2q]
  rw [show a + 1 - 1 = a by ring, show a + 1 + q - 1 = a + q by ring,
    show p - 1 + 1 - p = 0 by ring, show conjExp r - 1 + 1 - conjExp r = 0 by ring,
    sub_add_cancel, sub_add_cancel, Real.rpow_zero, Real.rpow_zero,
    cnPQR_rpow_p_eq hp hq0 hk hxIcc, dnPQR_rpow_conjExp_eq hp hq0 hr hk hxIcc,
    sub_one_mul_div_eq_div_conjExp hp, h1r, hs_a2q, hs_a3q]; ring

private lemma intervalIntegrable_snPQR_rpow {p q r a k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) (ha : -1 < a) :
    IntervalIntegrable (fun t : ℝ ↦ snPQR p q r t k ^ a) volume 0 (KPQR p q r k) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK := KPQR_pos hp hq0 r hk
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hK.le).mpr ?_
  obtain ⟨himg, hinj⟩ := snPQR_rpow_bij_data hp hq0 hk ⟨hK, le_rfl⟩
  rw [snPQR_KPQR hp hq0 r k hk, Real.one_rpow] at himg
  have hbeta := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
    (a := (a + 1) / q) (b := 1 - 1 / p).mpr
    ⟨div_pos (by linarith) hq0, sub_pos.mpr ((div_lt_one hp0).mpr hp)⟩
  have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ ((hasDerivAt_snPQR_of_mem_Ioo hp hq0 hr hk ht).rpow_const
      (Or.inl (snPQR_pos_of_mem_Ioo hp hq0 r hk ht).ne')).hasDerivWithinAt)
    hinj (fun s : ℝ ↦ (1 / q) * (s ^ ((a + 1) / q - 1) * (1 - s) ^ (1 - 1 / p - 1)))).mp
    (by rw [himg]; exact hbeta.const_mul (1 / q))
  have hint_snd : IntegrableOn (fun t : ℝ ↦ snPQR p q r t k ^ a * dnPQR p q r t k)
      (Set.Ioo 0 (KPQR p q r k)) := by
    refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    have hj := snPQR_rpow_jacobian (a := a) (b := 0) (c := 1) hp hq0 hr hk ht
    rwa [show (0 - 1) / p = 1 - 1 / p - 1 by ring, show (1 - 1) / conjExp r = 0 by ring,
      Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, Real.rpow_one] at hj
  have hc_pos : 0 < (1 - k ^ q) ^ (1 / conjExp r) :=
    Real.rpow_pos_of_pos (sub_pos.mpr (rpow_lt_one_of_Ico hq0 hk)) _
  refine (hint_snd.const_mul ((1 - k ^ q) ^ (1 / conjExp r))⁻¹).mono'
    (((continuous_snPQR hp hq0 r hk).continuousOn.rpow_const fun t ht ↦
      Or.inl (snPQR_pos_of_mem_Ioo hp hq0 r hk ht).ne').aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hs0 := snPQR_pos_of_mem_Ioo hp hq0 r hk ht
  have hdn_ge : (1 - k ^ q) ^ (1 / conjExp r) ≤ dnPQR p q r t k := by
    rw [dnPQR_def, abs_of_pos hs0]
    refine Real.rpow_le_rpow (sub_nonneg.mpr (rpow_lt_one_of_Ico hq0 hk).le) ?_
      (one_div_nonneg.mpr (conjExp_pos hr).le)
    have := mul_le_of_le_one_right (Real.rpow_nonneg hk.1 q)
      (Real.rpow_le_one hs0.le (snPQR_lt_one_of_mem_Ioo hp hq0 r hk ht).le hq0.le); linarith
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs0 a)]
  calc snPQR p q r t k ^ a
      = ((1 - k ^ q) ^ (1 / conjExp r))⁻¹ *
          (snPQR p q r t k ^ a * (1 - k ^ q) ^ (1 / conjExp r)) := by field_simp [hc_pos.ne']
    _ ≤ ((1 - k ^ q) ^ (1 / conjExp r))⁻¹ * (snPQR p q r t k ^ a * dnPQR p q r t k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn_ge (Real.rpow_nonneg hs0.le a))
          (inv_nonneg.mpr hc_pos.le)

/-- **Theorem 4.8 (`thm:Iarelation`, Eq. (4.6))**: Three-term recurrence relation for
$I_a(k) = \int_0^{K_{p,q,r}(k)} \sn_{p,q,r}^a(t, k)\,dt$ for $p, q, r > 1$, $k \in [0, 1)$, and
$a > -1$. -/
theorem snPowerIntegral_recurrence {p q r a k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) (ha : -1 < a) :
    (1 / conjExp p + (a + 1) / q + 1 / r) * k ^ q * snPowerIntegral p q r (a + 2 * q) k -
      (1 / conjExp p + (a + 1) / q + ((a + 1) / q + 1 / r) * k ^ q) *
        snPowerIntegral p q r (a + q) k +
      ((a + 1) / q) * snPowerIntegral p q r a k = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK := KPQR_pos hp hq0 r hk
  let F : ℝ → ℝ := fun t ↦
    snPQR p q r t k ^ (a + 1) * cnPQR p q r t k ^ (p - 1) * dnPQR p q r t k ^ (conjExp r - 1)
  have hF_cont : ContinuousOn F (Set.Icc 0 (KPQR p q r k)) :=
    (((continuous_snPQR hp hq0 r hk).continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      ((continuous_cnPQR hp hq0 r hk).continuousOn.rpow_const fun _ _ ↦
        Or.inr (sub_pos.mpr hp).le)).mul
      ((continuous_dnPQR hp hq0 r hk).continuousOn.rpow_const fun t _ ↦
        Or.inl (dnPQR_pos hp hq0 r hk t).ne')
  have hi0 := intervalIntegrable_snPQR_rpow hp hq hr hk ha
  have hi1 := intervalIntegrable_snPQR_rpow hp hq hr hk (by linarith : -1 < a + q)
  have hi2 := intervalIntegrable_snPQR_rpow hp hq hr hk (by linarith : -1 < a + 2 * q)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hK
    (fun t ht ↦ hasDerivAt_snPQR_cnPQR_dnPQR_aux hp hq hr hk ht)
    (((hi0.const_mul _).sub (hi1.const_mul _)).add (hi2.const_mul _))
    (tendsto_Ioi_zero_of_continuousOn_Icc hK hF_cont)
    (tendsto_Iio_of_continuousOn_Icc hK hF_cont)
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [snPQR_zero hp hq0 r k hk, Real.zero_rpow (by linarith)]; ring
  have hFK : F (KPQR p q r k) = 0 := by
    dsimp [F]; rw [cnPQR_KPQR hp hq0 r k hk, Real.zero_rpow (sub_ne_zero.mpr hp.ne')]; ring
  change _ = F (KPQR p q r k) - F 0 at hftc
  rw [hF0, hFK, sub_zero,
    intervalIntegral.integral_add ((hi0.const_mul _).sub (hi1.const_mul _)) (hi2.const_mul _),
    intervalIntegral.integral_sub (hi0.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  simp only [← snPowerIntegral_def] at hftc
  apply mul_left_cancel₀ hq0.ne'
  rw [mul_zero, ← hftc, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show q * (1 / conjExp p + (a + 1) / q + 1 / r) = a + 1 + q / conjExp p + q / r by
      field_simp [hq0.ne']; ring,
    show q * (1 / conjExp p + (a + 1) / q + ((a + 1) / q + 1 / r) * k ^ q) =
      a + 1 + q / conjExp p + (a + 1 + q / r) * k ^ q by field_simp [hq0.ne']; ring,
    show q * ((a + 1) / q) = a + 1 by field_simp [hq0.ne']]
  ring

/-- **Corollary 4.9 (part 1, Kobayashi–Takeuchi)**: Two-term recurrence for
$I_a = \int_0^{\pi_{p,q}/2} \sin_{p,q}^a t\,dt$ when $p, q > 1$ and $a > -1$. -/
theorem sinPQ_rpow_integral_recurrence {p q a : ℝ} (hp : 1 < p) (hq : 1 < q) (ha : -1 < a) :
    ∫ t in (0 : ℝ)..(piPQ p q / 2), sinPQ p q t ^ (a + q) =
      ((a + 1) / (a + 1 + q / conjExp p)) *
        ∫ t in (0 : ℝ)..(piPQ p q / 2), sinPQ p q t ^ a := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h := snPowerIntegral_recurrence (a := a) hp hq (by norm_num : (1 : ℝ) < 2)
    ⟨le_rfl, zero_lt_one⟩ ha
  simp only [snPowerIntegral_def, KPQR_zero_modulus hp hq0, snPQR_zero_modulus hp hq0,
    Real.zero_rpow hq0.ne', mul_zero, add_zero, zero_mul] at h
  have hden : a + 1 + q / conjExp p ≠ 0 :=
    ne_of_gt (by have := div_pos hq0 (conjExp_pos hp); linarith)
  have hden' : 1 / conjExp p + (a + 1) / q ≠ 0 :=
    ne_of_gt (add_pos (one_div_pos.mpr (conjExp_pos hp)) (div_pos (by linarith : 0 < a + 1) hq0))
  field_simp [hq0.ne', hden, hden'] at h ⊢; linarith

/-- **Corollary 4.9 (part 2, Byrd–Friedman 310.05–310.06, Eq. (1.3))**: Classical Jacobi elliptic
power-integral recurrence for $I_a = \int_0^{K(k)} \sn^a(t, k)\,dt$ when $k \in [0, 1)$ and
$a > -1$. -/
theorem jacobiSn_rpow_integral_recurrence {a k : ℝ} (hk : k ∈ Set.Ico 0 1) (ha : -1 < a) :
    (a + 3) * k ^ 2 *
        (∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (a + 4)) -
      (a + 2) * (1 + k ^ 2) *
        (∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (a + 2)) +
      (a + 1) *
        (∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ a) = 0 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := snPowerIntegral_recurrence (a := a) h2 h2 h2 hk ha
  simp only [snPowerIntegral_def, KPQR_two, conjExp_two, Real.rpow_two] at h
  have hcongr : ∀ b : ℝ,
      ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ b =
        ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, snPQR 2 2 2 t k ^ b := fun b ↦
    intervalIntegral.integral_congr fun t _ ↦ by rw [snPQR_two_eq_jacobiSn hk t]
  rw [hcongr (a + 4), hcongr (a + 2), hcongr a, show (4 : ℝ) = 2 * 2 by norm_num]
  linear_combination 2 * h

/-! ### 6. Theorem 4.10, Remark 4.11, and Examples 4.12–4.13 -/

/-- Step matrix $A_n$ in Theorem 4.10 (`thm:wallisII`, Eq. (4.8)) with $1/u = (R + 1)/q$. -/
def wallisMatrixA (p q r R k : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let invU := (R + 1) / q
  !![(n : ℝ) + invU + 1 / conjExp p + ((n : ℝ) + invU + 1 / r) * k ^ q, -invU - (n : ℝ);
     ((n : ℝ) + invU + 1 / conjExp p + 1 / r) * k ^ q, 0]

theorem wallisMatrixA_def (p q r R k : ℝ) (n : ℕ) : wallisMatrixA p q r R k n =
    let invU := (R + 1) / q
    !![(n : ℝ) + invU + 1 / conjExp p + ((n : ℝ) + invU + 1 / r) * k ^ q, -invU - (n : ℝ);
       ((n : ℝ) + invU + 1 / conjExp p + 1 / r) * k ^ q, 0] := rfl

/-- Accumulated $2 \times 2$ matrix product $W_n = A_{n-1} \cdots A_0$ (with $W_0 = I_2$) in
Theorem 4.10 (`thm:wallisII`, Eq. (4.7)). -/
def wallisMatrixW (p q r R k : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => wallisMatrixA p q r R k n * wallisMatrixW p q r R k n

@[simp] theorem wallisMatrixW_zero (p q r R k : ℝ) : wallisMatrixW p q r R k 0 = 1 := rfl

theorem wallisMatrixW_succ (p q r R k : ℝ) (n : ℕ) :
    wallisMatrixW p q r R k (n + 1) = wallisMatrixA p q r R k n * wallisMatrixW p q r R k n := rfl

/-- **Theorem 4.10 (`thm:wallisII`, Wallis-type integral formula II)**: For $p, q, r > 1$,
$k \in (0, 1)$, $n \in \mathbb{N}$, and $R \in (-1, q - 1]$ with $1/u := (R + 1)/q$. -/
theorem wallisII_snPQR {p q r R k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) (n : ℕ) (hR : R ∈ Set.Ioc (-1) (q - 1)) :
    let u := q / (R + 1)
    let W := wallisMatrixW p q r R k n
    ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ (q * n + R) =
      (1 / ((R + 1) * (ascPochhammer ℝ n).eval (1 / conjExp p + 1 / u + 1 / r))) *
        (((W 1 0 + k ^ q * W 1 1) * KPQR p u r (k ^ (R + 1)) -
            W 1 0 * EPQR p u r (k ^ (R + 1))) /
          k ^ (q * (n + 1 : ℕ))) := by
  intro u W
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hkIco : k ∈ Set.Ico 0 1 := ⟨hk.1.le, hk.2⟩
  have hkq_pos : 0 < k ^ q := Real.rpow_pos_of_pos hk.1 q
  have hkq_lt : |k ^ q| < 1 := by rw [abs_of_pos hkq_pos]; exact rpow_lt_one_of_Ico hq0 hkIco
  have hR1 : 0 < R + 1 := by linarith [hR.1]
  have hu_pos : 0 < u := div_pos hq0 hR1
  have hinv_u : 1 / u = (R + 1) / q := by dsimp [u]; rw [one_div_div]
  have h1u_pos : 0 < 1 / u := one_div_pos.mpr hu_pos
  have h1p_pos : 0 < 1 / conjExp p := one_div_pos.mpr (conjExp_pos hp)
  have h1r_pos : 0 < 1 / r := one_div_pos.mpr hr0
  have hbase_pos : 0 < 1 / u + 1 / conjExp p + 1 / r := by linarith
  have hden1 : ∀ m : ℕ, (m : ℝ) + 1 / u + 1 / conjExp p + 1 / r ≠ 0 := fun m ↦ by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hkpow : ∀ m : ℕ, k ^ (q * ((m + 1 : ℕ) : ℝ)) = k ^ (q * (m : ℝ)) * k ^ q := fun m ↦ by
    rw [← Real.rpow_add hk.1]; congr 1; push_cast; ring
  let I : ℕ → ℝ := fun m ↦ snPowerIntegral p q r (q * m + R) k
  have hstep : ∀ m : ℕ, ![I (m + 2), I (m + 1)] =
      ((1 / (((m : ℝ) + 1 / u + 1 / conjExp p + 1 / r) * k ^ q)) •
        wallisMatrixA p q r R k m).mulVec ![I (m + 1), I m] := fun m ↦ by
    have ha : -1 < q * (m : ℝ) + R := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith [hR.1]
    have hr_eq := snPowerIntegral_recurrence (a := q * m + R) hp hq hr hkIco ha
    rw [show q * (m : ℝ) + R + 2 * q = q * ((m + 2 : ℕ) : ℝ) + R by push_cast; ring,
      show q * (m : ℝ) + R + q = q * ((m + 1 : ℕ) : ℝ) + R by push_cast; ring] at hr_eq
    have hden_ne : ((m : ℝ) + 1 / u + 1 / conjExp p + 1 / r) * k ^ q ≠ 0 :=
      mul_ne_zero (hden1 m) hkq_pos.ne'
    have hden_ur : ((m : ℝ) * u + 1 + u / conjExp p) * r + u ≠ 0 :=
      ne_of_gt (by have := div_pos hu_pos (conjExp_pos hp); positivity)
    ext i; fin_cases i
    · rw [show 1 / conjExp p + (q * (m : ℝ) + R + 1) / q + 1 / r =
          (m : ℝ) + 1 / u + 1 / conjExp p + 1 / r by rw [hinv_u]; field_simp [hq0.ne']; ring,
        show 1 / conjExp p + (q * (m : ℝ) + R + 1) / q +
            ((q * (m : ℝ) + R + 1) / q + 1 / r) * k ^ q =
          (m : ℝ) + 1 / u + 1 / conjExp p + ((m : ℝ) + 1 / u + 1 / r) * k ^ q by
          rw [hinv_u]; field_simp [hq0.ne']; ring,
        show (q * (m : ℝ) + R + 1) / q = 1 / u + (m : ℝ) by
          rw [hinv_u]; field_simp [hq0.ne']; ring] at hr_eq
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wallisMatrixA_def, ← hinv_u]
      dsimp [I] at hr_eq ⊢
      field_simp [hden_ne, hden_ur] at hr_eq ⊢; linear_combination hr_eq
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wallisMatrixA_def]
      field_simp [hden_ne, hden_ur]; dsimp [u]; field_simp [hR1.ne', hq0.ne']
  have hvec : ∀ m : ℕ, ![I (m + 1), I m] =
      ((1 / ((ascPochhammer ℝ m).eval (1 / u + 1 / conjExp p + 1 / r) * k ^ (q * (m : ℝ)))) •
        wallisMatrixW p q r R k m).mulVec ![I 1, I 0] := fun m ↦ by
    induction m with
    | zero => simp [wallisMatrixW_zero]
    | succ m ih =>
      have hmul := (Matrix.mulVec_mulVec ![I 1, I 0]
        (wallisMatrixA p q r R k m) (wallisMatrixW p q r R k m)).symm
      rw [hstep m, ih, wallisMatrixW_succ, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_smul, ← hmul, ← Matrix.smul_mulVec]
      congr 2; rw [ascPochhammer_succ_eval, hkpow]
      field_simp [hden1 m, (ascPochhammer_pos m _ hbase_pos).ne', hkq_pos.ne',
        (Real.rpow_pos_of_pos hk.1 _).ne']; ring
  have hkR : k ^ (R + 1) ∈ Set.Ico 0 1 :=
    ⟨Real.rpow_nonneg hk.1.le _, Real.rpow_lt_one hk.1.le hk.2 hR1⟩
  have hkRu : (k ^ (R + 1)) ^ u = k ^ q := by
    rw [← Real.rpow_mul hk.1.le]; congr 1; dsimp [u]; field_simp [hR1.ne']
  have hI0 : I 0 = (1 / (R + 1)) * KPQR p u r (k ^ (R + 1)) := by
    have hw0 := wallisI_snPQR hp hq hr hkIco 0 hR
    change ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ (q * (0 : ℕ) + R) = _ at hw0
    simp only [I, snPowerIntegral_def, Nat.cast_zero, mul_zero, zero_add, add_zero,
      ascPochhammer_zero, Polynomial.eval_one, show q / (R + 1) = u from rfl] at hw0 ⊢
    rw [hw0, KPQR_eq_hypergeometric_of_pos hp hu_pos hr hkR, hkRu]; field_simp [hR1.ne']
  have hI1 : I 1 = (1 / ((R + 1) * k ^ q)) *
      (KPQR p u r (k ^ (R + 1)) - EPQR p u r (k ^ (R + 1))) := by
    have hw1 := wallisI_snPQR hp hq hr hkIco 1 hR
    change ∫ t in (0 : ℝ)..KPQR p q r k, snPQR p q r t k ^ (q * (1 : ℕ) + R) = _ at hw1
    simp only [I, snPowerIntegral_def, Nat.cast_one, mul_one, ascPochhammer_one,
      Polynomial.eval_X, show q / (R + 1) = u from rfl] at hw1 ⊢
    have hshift := ordinaryHypergeometric_add_one_add_one (α := 1 / u) (β := -(1 / r))
      (γ := 1 / conjExp p + 1 / u) (x := k ^ q) h1u_pos.ne' (by linarith) hkq_pos.ne' hkq_lt
    rw [show -(1 / r) + 1 = 1 / conjExp r by
      rw [← one_sub_one_div_eq_one_div_conjExp hr0.ne']; ring] at hshift
    rw [hw1, hshift, KPQR_eq_hypergeometric_of_pos hp hu_pos hr hkR,
      EPQR_eq_hypergeometric_of_pos hp hu_pos hkR, hkRu]
    field_simp [h1u_pos.ne', hR1.ne', mul_ne_zero hR1.ne' (by linarith : 1 / conjExp p + 1 / u ≠ 0),
      (by linarith : 1 / conjExp p + 1 / u ≠ 0), (add_pos hu_pos (conjExp_pos hp)).ne',
      hkq_pos.ne', (conjExp_pos hp).ne']
  have hrow2 := congrFun (hvec n) 1
  simp only [Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hrow2
  rw [hI0, hI1] at hrow2; change I n = _
  rw [hrow2, show (ascPochhammer ℝ n).eval (1 / u + 1 / conjExp p + 1 / r) =
      (ascPochhammer ℝ n).eval (1 / conjExp p + 1 / u + 1 / r) by congr 1; ring, hkpow]
  field_simp [hR1.ne', (ascPochhammer_pos n (1 / conjExp p + 1 / u + 1 / r) (by positivity)).ne',
    (Real.rpow_pos_of_pos hk.1 (q * (n : ℝ))).ne', hkq_pos.ne']; ring

private lemma hasDerivAt_snPQR_mul_cnPQR_rpow_dnPQR_rpow {p q r β γ x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k * cnPQR p q r t k ^ β * dnPQR p q r t k ^ γ)
      (cnPQR p q r x k ^ (β + 1) * dnPQR p q r x k ^ (γ + 1) -
        β * (q / p) * snPQR p q r x k ^ q * cnPQR p q r x k ^ (β + 1 - p) *
          dnPQR p q r x k ^ (γ + 1) -
        γ * (q / conjExp r) * k ^ q * snPQR p q r x k ^ q * cnPQR p q r x k ^ (β + 1) *
          dnPQR p q r x k ^ (γ + 1 - conjExp r)) x := by
  have h := hasDerivAt_snPQR_rpow_cnPQR_rpow_dnPQR_rpow
    (α := 1) (β := β) (γ := γ) hp hq hr hk hx
  simp only [Real.rpow_one, one_mul, sub_self, Real.rpow_zero, add_sub_cancel_left] at h
  exact h

/-- **Remark 4.11 (part 1)**: Auxiliary derivative identity used to derive the recurrence for
$\int \cn_{p,q,r}^b t\,dt$ on $(0, K_{p,q,r}(k))$. -/
theorem hasDerivAt_snPQR_cnPQR_aux {p q r b x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k * cnPQR p q r t k ^ (b + p - 1) *
        dnPQR p q r t k ^ (conjExp r - 1))
      (cnPQR p q r x k ^ b *
        ((1 - snPQR p q r x k ^ q) * (1 - k ^ q * snPQR p q r x k ^ q) -
          ((b + p - 1) * (q / p)) * snPQR p q r x k ^ q * (1 - k ^ q * snPQR p q r x k ^ q) -
          (q / r) * k ^ q * snPQR p q r x k ^ q * (1 - snPQR p q r x k ^ q))) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hxIcc := Ioo_subset_Icc_self hx
  refine (hasDerivAt_snPQR_mul_cnPQR_rpow_dnPQR_rpow hp hq hr hk hx).congr_deriv ?_
  have hc_p : cnPQR p q r x k ^ (b + p - 1 + 1) =
      cnPQR p q r x k ^ b * (1 - snPQR p q r x k ^ q) := by
    rw [show b + p - 1 + 1 = b + p by ring,
      Real.rpow_add (cnPQR_pos_of_mem_Ioo hp hq0 r hk hx), cnPQR_rpow_p_eq hp hq0 hk hxIcc]
  have h1r : (conjExp r - 1) * (q / conjExp r) = q / r := by
    simpa [conjExp_conjExp hr.ne'] using sub_one_mul_div_eq_div_conjExp (q := q) (conjExp_gt_one hr)
  rw [hc_p, show b + p - 1 + 1 - p = b by ring, show conjExp r - 1 + 1 - conjExp r = 0 by ring,
    sub_add_cancel, Real.rpow_zero, dnPQR_rpow_conjExp_eq hp hq0 hr hk hxIcc, h1r]; ring

/-- **Remark 4.11 (part 2)**: Auxiliary derivative identity used to derive the recurrence for
$\int \dn_{p,q,r}^c t\,dt$ on $(0, K_{p,q,r}(k))$. -/
theorem hasDerivAt_snPQR_dnPQR_aux {p q r c x k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k * cnPQR p q r t k ^ (p - 1) *
        dnPQR p q r t k ^ (c + conjExp r - 1))
      (dnPQR p q r x k ^ c *
        ((1 - snPQR p q r x k ^ q) * (1 - k ^ q * snPQR p q r x k ^ q) -
          (q / conjExp p) * snPQR p q r x k ^ q * (1 - k ^ q * snPQR p q r x k ^ q) -
          ((c + conjExp r - 1) * (q / conjExp r)) * k ^ q * snPQR p q r x k ^ q *
            (1 - snPQR p q r x k ^ q))) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hxIcc := Ioo_subset_Icc_self hx
  refine (hasDerivAt_snPQR_mul_cnPQR_rpow_dnPQR_rpow hp hq hr hk hx).congr_deriv ?_
  have hd_cr : dnPQR p q r x k ^ (c + conjExp r - 1 + 1) =
      dnPQR p q r x k ^ c * (1 - k ^ q * snPQR p q r x k ^ q) := by
    rw [show c + conjExp r - 1 + 1 = c + conjExp r by ring,
      Real.rpow_add (dnPQR_pos hp hq0 r hk x), dnPQR_rpow_conjExp_eq hp hq0 hr hk hxIcc]
  rw [hd_cr, show p - 1 + 1 - p = 0 by ring, show c + conjExp r - 1 + 1 - conjExp r = c by ring,
    sub_add_cancel, Real.rpow_zero, cnPQR_rpow_p_eq hp hq0 hk hxIcc,
    sub_one_mul_div_eq_div_conjExp hp]; ring

private lemma rpow_two_mul_nat (k : ℝ) (m : ℕ) : k ^ ((2 : ℝ) * (m : ℝ)) = k ^ (2 * m) := by
  rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma integral_snPQR_two_eq_jacobiSn_pow {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (m : ℕ) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, snPQR 2 2 2 t k ^ (m : ℝ) =
      ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ m :=
  intervalIntegral.integral_congr fun t _ ↦ by
    rw [snPQR_two_eq_jacobiSn ⟨hk.1.le, hk.2⟩ t, Real.rpow_natCast]

/-- **Example 4.12 (general even power formula)**: For $k \in (0, 1)$ and $n \in \mathbb{N}$,
$$\int_0^{K(k)} \sn^{2n}(t, k)\,dt =
\frac{(w_{2,1}^{(n)} + k^2 w_{2,2}^{(n)}) K(k) - w_{2,1}^{(n)} E(k)}{(3/2)_n k^{2(n+1)}}.$$ -/
theorem jacobiSn_pow_two_mul_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (n : ℕ) :
    let W := wallisMatrixW 2 2 2 0 k n
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (2 * n) =
      ((W 1 0 + k ^ 2 * W 1 1) * TauCeti.Real.legendreK k - W 1 0 * TauCeti.Real.legendreEc k) /
        ((ascPochhammer ℝ n).eval (3 / 2) * k ^ (2 * (n + 1))) := by
  intro W
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h := wallisII_snPQR (p := 2) (q := 2) (r := 2) (R := 0)
    h2 h2 h2 hk n ⟨by norm_num, by norm_num⟩
  dsimp only at h
  have hexp : 1 / conjExp 2 + 1 / (2 : ℝ) + 1 / 2 = 3 / 2 := by rw [conjExp_two]; norm_num
  rw [show (2 : ℝ) / (0 + 1) = 2 by norm_num, zero_add, Real.rpow_one,
    KPQR_two, EPQR_two, hexp] at h
  have hcongr : ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, snPQR 2 2 2 t k ^ ((2 : ℝ) * n + 0) =
      ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (2 * n) := by
    simpa [Nat.cast_mul] using integral_snPQR_two_eq_jacobiSn_pow hk (2 * n)
  dsimp only [W]
  rw [← hcongr, h, rpow_two_mul_nat, one_mul, one_div_mul_eq_div, div_div,
    mul_comm (k ^ (2 * (n + 1))), Real.rpow_two]

/-- **Example 4.12 ($n = 0$)**: $\int_0^{K(k)} \sn^0(t, k)\,dt = K(k)$. -/
theorem jacobiSn_pow_zero_integral (k : ℝ) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 0 =
      TauCeti.Real.legendreK k := by simp

/-- **Example 4.12 ($n = 1$)**: $\int_0^{K(k)} \sn^2(t, k)\,dt = \frac{K(k) - E(k)}{k^2}$ for
$k \in (0, 1)$. -/
theorem jacobiSn_pow_two_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 2 =
      (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) / k ^ 2 := by
  have h := jacobiSn_pow_two_mul_integral hk 1; dsimp only at h
  rw [wallisMatrixW, wallisMatrixW_zero, Matrix.mul_one, wallisMatrixA_def, conjExp_two] at h
  simp only [Nat.cast_zero, zero_add, one_div, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ascPochhammer_one,
    Polynomial.eval_X] at h
  rw [h]; field_simp [hk.1.ne']; norm_num; ring

/-- **Example 4.12 ($n = 2$)**:
$\int_0^{K(k)} \sn^4(t, k)\,dt = \frac{(2 + k^2)K(k) - 2(1 + k^2)E(k)}{3k^4}$ for
$k \in (0, 1)$. -/
theorem jacobiSn_pow_four_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 4 =
      ((2 + k ^ 2) * TauCeti.Real.legendreK k - 2 * (1 + k ^ 2) * TauCeti.Real.legendreEc k) /
        (3 * k ^ 4) := by
  have h := jacobiSn_pow_two_mul_integral hk 2; dsimp only at h
  have hw10 : wallisMatrixW 2 2 2 0 k 2 1 0 = (5 / 2) * k ^ 2 + (5 / 2) * k ^ 4 := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; norm_num; ring
  have hw11 : wallisMatrixW 2 2 2 0 k 2 1 1 = -(5 / 4) * k ^ 2 := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; norm_num; ring
  rw [hw10, hw11, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X] at h
  rw [h]; field_simp [hk.1.ne']; ring

/-- **Example 4.12 ($n = 3$)**:
$\int_0^{K(k)} \sn^6(t, k)\,dt = \frac{(8 + 3k^2 + 4k^4)K(k) - (8 + 7k^2 + 8k^4)E(k)}{15k^6}$ for
$k \in (0, 1)$. -/
theorem jacobiSn_pow_six_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 6 =
      ((8 + 3 * k ^ 2 + 4 * k ^ 4) * TauCeti.Real.legendreK k -
          (8 + 7 * k ^ 2 + 8 * k ^ 4) * TauCeti.Real.legendreEc k) / (15 * k ^ 6) := by
  have h := jacobiSn_pow_two_mul_integral hk 3; dsimp only at h
  have hw10 : wallisMatrixW 2 2 2 0 k 3 1 0 = k ^ 2 * (7 + (49 / 8) * k ^ 2 + 7 * k ^ 4) := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; ring_nf
  have hw11 : wallisMatrixW 2 2 2 0 k 3 1 1 = -(7 / 2) * k ^ 2 * (1 + k ^ 2) := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; ring_nf
  rw [hw10, hw11, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one,
    Polynomial.eval_X, show k ^ (2 * (3 + 1)) = k ^ 6 * k ^ 2 by ring] at h
  rw [h]; field_simp [pow_ne_zero 2 hk.1.ne', pow_ne_zero 6 hk.1.ne']; ring

private lemma intervalIntegrable_one_sub_rpow_mul_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / (2 : ℝ))) * g u) volume 0 1 := by
  refine ((TauCeti.intervalIntegrable_one_sub_rpow_rpow zero_lt_one
    (by norm_num : 0 < 1 - 1 / (2 : ℝ))).congr fun u _ ↦ ?_).mul_continuousOn
    (by rwa [uIcc_of_le zero_le_one])
  simp only [Real.rpow_one]; ring_nf
private lemma continuousOn_KPQR_two_one_two_G {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    let s := Real.sqrt k; let v : ℝ → ℝ := fun u ↦ Real.sqrt ((1 - u) / (1 - k * u))
    ContinuousOn (fun u ↦ (1 / s) * Real.log ((1 + s * v u) / (1 - s * v u))) (Set.Icc 0 1) := by
  intro s v
  have hs0 : 0 < s := Real.sqrt_pos.mpr hk.1
  have hs1 : s < 1 := by simpa [s] using Real.sqrt_lt_sqrt hk.1.le hk.2
  have hv_cont : ContinuousOn v (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun u hu ↦ by change 1 - k * u ≠ 0; nlinarith [hk.1, hk.2, hu.1, hu.2]).sqrt
  have hv_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, v u ≤ 1 := fun u hu ↦ by
    dsimp [v]; rw [Real.sqrt_le_one, div_le_one (by nlinarith [hk.1, hk.2, hu.1, hu.2])]
    nlinarith [hk.2, hu.1]
  refine continuousOn_const.mul (ContinuousOn.log
    ((continuousOn_const.add (continuousOn_const.mul hv_cont)).div
      (continuousOn_const.sub (continuousOn_const.mul hv_cont)) fun u hu ↦ by
        have := hv_le u hu; have : 0 ≤ v u := Real.sqrt_nonneg _; nlinarith)
    fun u hu ↦ ?_)
  have := hv_le u hu; have : 0 ≤ v u := Real.sqrt_nonneg _
  exact (div_pos (by nlinarith) (by nlinarith)).ne'

private lemma hasDerivAt_KPQR_two_one_two_antideriv {k t : ℝ}
    (hk : k ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) :
    let s := Real.sqrt k
    let v : ℝ → ℝ := fun u ↦ Real.sqrt ((1 - u) / (1 - k * u))
    HasDerivAt (fun u ↦ (1 / s) * Real.log ((1 + s * v u) / (1 - s * v u)))
      (-1 / Real.sqrt ((1 - t) * (1 - k * t))) t := by
  intro s v
  have hs0 : 0 < s := Real.sqrt_pos.mpr hk.1
  have hs1 : s < 1 := by simpa [s] using Real.sqrt_lt_sqrt hk.1.le hk.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1kt : 0 < 1 - k * t := by nlinarith [hk.1, hk.2, ht.1, ht.2]
  have hq_pos : 0 < (1 - t) / (1 - k * t) := div_pos h1t h1kt
  have hv0 : 0 < v t := Real.sqrt_pos.mpr hq_pos
  have hv1 : v t < 1 := by
    have h := Real.sqrt_lt_sqrt hq_pos.le (by rw [div_lt_one h1kt]; nlinarith [hk.2, ht.1])
    rwa [Real.sqrt_one] at h
  have h1sv : 0 < 1 - s * v t := by nlinarith
  have h1psv : 0 < 1 + s * v t := by nlinarith
  have hquot : HasDerivAt (fun u ↦ (1 - u) / (1 - k * u)) (-(1 - k) / (1 - k * t) ^ 2) t := by
    refine (((hasDerivAt_id' t).const_sub 1).div
      (((hasDerivAt_id' t).const_mul k).const_sub 1) h1kt.ne').congr_deriv ?_
    field_simp [h1kt.ne']; ring
  have hv_deriv : HasDerivAt v (-(1 - k) / (2 * v t * (1 - k * t) ^ 2)) t := by
    rw [show v = fun u ↦ ((1 - u) / (1 - k * u)) ^ (1 / (2 : ℝ)) by
      ext u; exact Real.sqrt_eq_rpow _]
    refine (hquot.rpow_const (p := 1 / (2 : ℝ)) (Or.inl hq_pos.ne')).congr_deriv ?_
    have hv_half : ((1 - t) / (1 - k * t)) ^ (1 / (2 : ℝ) - 1) = (v t)⁻¹ := by
      rw [show (1 / (2 : ℝ) - 1) = -(1 / 2) by norm_num, Real.rpow_neg hq_pos.le,
        ← Real.sqrt_eq_rpow]
    have hv_eq : ((1 - t) / (1 - k * t)) ^ (1 / (2 : ℝ)) = v t := (Real.sqrt_eq_rpow _).symm
    change _ * ((1 - t) / (1 - k * t)) ^ (1 / (2 : ℝ) - 1) =
      -(1 - k) / (2 * ((1 - t) / (1 - k * t)) ^ (1 / (2 : ℝ)) * (1 - k * t) ^ 2)
    rw [hv_half, hv_eq]; field_simp [hv0.ne', h1kt.ne']
  refine ((((hv_deriv.const_mul s).const_add 1).div ((hv_deriv.const_mul s).const_sub 1)
    h1sv.ne').log (div_pos h1psv h1sv).ne').const_mul (1 / s) |>.congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hsv_sq : 1 - (s * v t) ^ 2 = (1 - k) / (1 - k * t) := by
    calc 1 - (s * v t) ^ 2 = 1 - s ^ 2 * v t ^ 2 := by ring
      _ = 1 - k * ((1 - t) / (1 - k * t)) := by rw [Real.sq_sqrt hk.1.le, Real.sq_sqrt hq_pos.le]
      _ = (1 - k) / (1 - k * t) := by field_simp [h1kt.ne']; ring
  have hsq_rt : v t * (1 - k * t) = Real.sqrt ((1 - k * t) * (1 - t)) := by
    refine (sq_eq_sq₀ (mul_nonneg hv0.le h1kt.le) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt (mul_nonneg h1kt.le h1t.le)]
    field_simp [h1kt.ne']
  have hfrac : (s * (-(1 - k) / (2 * v t * (1 - k * t) ^ 2)) * (1 - s * v t) -
        (1 + s * v t) * -(s * (-(1 - k) / (2 * v t * (1 - k * t) ^ 2)))) /
      (1 - s * v t) ^ 2 / ((1 + s * v t) / (1 - s * v t)) =
      (2 * s * (-(1 - k) / (2 * v t * (1 - k * t) ^ 2))) / (1 - (s * v t) ^ 2) := by
    rw [show 1 - (s * v t) ^ 2 = (1 - s * v t) * (1 + s * v t) by ring]
    field_simp [h1sv.ne', h1psv.ne', hv0.ne', h1kt.ne']; ring
  rw [hfrac, hsv_sq]
  field_simp [hs0.ne', hv0.ne', h1kt.ne', sub_ne_zero.mpr hk.2.ne']; linarith [hsq_rt]

/-- **Example 4.13 ($K_{2,1,2}(k)$)**: For $k \in (0, 1)$,
$$K_{2,1,2}(k) = \frac{1}{\sqrt{k}} \log\frac{1 + \sqrt{k}}{1 - \sqrt{k}}.$$ -/
theorem KPQR_two_one_two {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    KPQR 2 1 2 k = (1 / Real.sqrt k) * Real.log ((1 + Real.sqrt k) / (1 - Real.sqrt k)) := by
  have hint :
      IntervalIntegrable (fun u : ℝ ↦ -1 / Real.sqrt ((1 - u) * (1 - k * u))) volume 0 1 := by
    refine (intervalIntegrable_one_sub_rpow_mul_continuousOn
      (g := fun u ↦ -1 / Real.sqrt (1 - k * u)) (continuousOn_const.div
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt)
        fun u hu ↦ (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2, hu.1, hu.2])).ne')).congr_uIoo
      fun u hu ↦ ?_
    rw [uIoo_of_le zero_le_one] at hu; have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    simp only; rw [Real.sqrt_mul h1u.le, Real.sqrt_eq_rpow, Real.rpow_neg h1u.le,
      ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr h1u).ne',
      (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2, hu.1, hu.2])).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht ↦ hasDerivAt_KPQR_two_one_two_antideriv hk ht) hint
    (tendsto_Ioi_zero_of_continuousOn_Icc zero_lt_one (continuousOn_KPQR_two_one_two_G hk))
    (tendsto_Iio_of_continuousOn_Icc zero_lt_one (continuousOn_KPQR_two_one_two_G hk))
  simp only [sub_zero, mul_zero, add_zero, div_one, Real.sqrt_one, mul_one, sub_self, zero_div,
    Real.sqrt_zero, Real.log_one] at hftc
  have hK_eq : KPQR 2 1 2 k = -(∫ u in (0 : ℝ)..1, -1 / Real.sqrt ((1 - u) * (1 - k * u))) := by
    rw [KPQR_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu; simp only [Real.rpow_one]
    rw [Real.sqrt_mul (sub_nonneg.mpr hu.2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg (sub_nonneg.mpr hu.2), Real.rpow_neg (by nlinarith [hk.1, hk.2, hu.1, hu.2])]
    norm_num; ring
  rw [hK_eq, hftc]; ring

/-- **Example 4.13 ($E_{2,1,2}(k)$)**: For $k \in (0, 1)$,
$$E_{2,1,2}(k) = 1 + \frac{1 - k}{2\sqrt{k}} \log\frac{1 + \sqrt{k}}{1 - \sqrt{k}}.$$ -/
theorem EPQR_two_one_two {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    EPQR 2 1 2 k =
      1 + ((1 - k) / (2 * Real.sqrt k)) * Real.log ((1 + Real.sqrt k) / (1 - Real.sqrt k)) := by
  set s := Real.sqrt k
  let v : ℝ → ℝ := fun u ↦ Real.sqrt ((1 - u) / (1 - k * u))
  let H : ℝ → ℝ := fun u ↦ -Real.sqrt ((1 - u) * (1 - k * u)) -
    ((1 - k) / 2) * ((1 / s) * Real.log ((1 + s * v u) / (1 - s * v u)))
  have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
    (((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).sqrt.neg).sub
      (continuousOn_const.mul (continuousOn_KPQR_two_one_two_G hk))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt H (Real.sqrt ((1 - k * t) / (1 - t))) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1kt : 0 < 1 - k * t := by nlinarith [hk.1, hk.2, ht.1, ht.2]
    have hp_pos : 0 < (1 - t) * (1 - k * t) := mul_pos h1t h1kt
    have hprod : HasDerivAt (fun u ↦ (1 - u) * (1 - k * u)) (-(1 + k - 2 * k * t)) t :=
      (((hasDerivAt_id' t).const_sub 1).mul
        (((hasDerivAt_id' t).const_mul k).const_sub 1)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun u ↦ -Real.sqrt ((1 - u) * (1 - k * u)))
        (-((1 / 2) * ((1 - t) * (1 - k * t)) ^ (1 / (2 : ℝ) - 1) * -(1 + k - 2 * k * t))) t := by
      rw [show (fun u ↦ -Real.sqrt ((1 - u) * (1 - k * u))) =
          fun u ↦ -(((1 - u) * (1 - k * u)) ^ (1 / (2 : ℝ))) by ext u; simp [Real.sqrt_eq_rpow]]
      convert (hprod.rpow_const (p := 1 / (2 : ℝ)) (Or.inl hp_pos.ne')).neg using 1; ring
    refine (hsq.sub ((hasDerivAt_KPQR_two_one_two_antideriv hk ht).const_mul
      ((1 - k) / 2))).congr_deriv ?_
    have hp_half : ((1 - t) * (1 - k * t)) ^ (1 / (2 : ℝ) - 1) =
        (Real.sqrt ((1 - t) * (1 - k * t)))⁻¹ := by
      rw [show (1 / (2 : ℝ) - 1) = -(1 / 2) by norm_num, Real.rpow_neg hp_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hp_half, Real.sqrt_div h1kt.le, Real.sqrt_mul h1t.le]
    have hs1tk : Real.sqrt (1 - t * k) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2, ht.1, ht.2])).ne'
    have hsq_eq : Real.sqrt (1 - t * k) ^ 2 = 1 - t * k :=
      Real.sq_sqrt (by nlinarith [hk.1, hk.2, ht.1, ht.2])
    field_simp [(Real.sqrt_pos.mpr h1t).ne', hs1tk]; linear_combination -2 * hsq_eq
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt ((1 - k * u) / (1 - u))) volume 0 1 := by
    refine (intervalIntegrable_one_sub_rpow_mul_continuousOn (g := fun u ↦ Real.sqrt (1 - k * u))
      ((continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id)).sqrt)).congr_uIoo fun u hu ↦ ?_
    rw [uIoo_of_le zero_le_one] at hu; simp only
    rw [Real.sqrt_div (by nlinarith [hk.1, hk.2, hu.1, hu.2]), Real.sqrt_eq_rpow,
      Real.rpow_neg (sub_pos.mpr hu.2).le, Real.sqrt_eq_rpow, mul_comm, ← div_eq_mul_inv]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv hint (tendsto_Ioi_zero_of_continuousOn_Icc zero_lt_one hH_cont)
    (tendsto_Iio_of_continuousOn_Icc zero_lt_one hH_cont)
  simp only [H, v, sub_zero, mul_zero, add_zero, div_one, Real.sqrt_one, mul_one, sub_self,
    zero_mul, Real.sqrt_zero, neg_zero, zero_div, Real.log_one] at hftc
  have hE_eq : EPQR 2 1 2 k = ∫ u in (0 : ℝ)..1, Real.sqrt ((1 - k * u) / (1 - u)) := by
    rw [EPQR_def]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu; simp only [Real.rpow_one]
    rw [Real.sqrt_div (by nlinarith [hk.1, hk.2, hu.1, hu.2]), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr hu.2)]; norm_num; ring
  rw [hE_eq, hftc]; field_simp [(Real.sqrt_pos.mpr hk.1).ne']; ring

/-- **Example 4.13 (general odd power formula)**: For $k \in (0, 1)$ and $n \in \mathbb{N}$,
$$\int_0^{K(k)} \sn^{2n+1}(t, k)\,dt =
\frac{1}{2(2)_n k^{2(n+1)}} \left(-w_{2,1}^{(n)} +
\left(\frac{1 + k^2}{2k} w_{2,1}^{(n)} + k w_{2,2}^{(n)}\right)
\log\frac{1 + k}{1 - k}\right).$$ -/
theorem jacobiSn_pow_two_mul_add_one_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (n : ℕ) :
    let W := wallisMatrixW 2 2 2 1 k n
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (2 * n + 1) =
      (1 / (2 * (ascPochhammer ℝ n).eval 2 * k ^ (2 * (n + 1)))) *
        (-W 1 0 + ((1 + k ^ 2) / (2 * k) * W 1 0 + k * W 1 1) *
          Real.log ((1 + k) / (1 - k))) := by
  intro W
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hk2 : k ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hk.1, by nlinarith [hk.1, hk.2]⟩
  have h := wallisII_snPQR (p := 2) (q := 2) (r := 2) (R := 1)
    h2 h2 h2 hk n ⟨by norm_num, by norm_num⟩
  dsimp only at h
  have hexp : 1 / conjExp 2 + 1 / (1 : ℝ) + 1 / 2 = 2 := by rw [conjExp_two]; norm_num
  rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.rpow_two k, KPQR_two, hexp, KPQR_two_one_two hk2, EPQR_two_one_two hk2,
    Real.sqrt_sq hk.1.le] at h
  have hcongr : ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, snPQR 2 2 2 t k ^ ((2 : ℝ) * n + 1) =
      ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ (2 * n + 1) := by
    simpa [Nat.cast_add, Nat.cast_mul] using integral_snPQR_two_eq_jacobiSn_pow hk (2 * n + 1)
  have hpoch_ne : (ascPochhammer ℝ n).eval 2 ≠ 0 := (ascPochhammer_pos n 2 zero_lt_two).ne'
  dsimp only [W]; rw [hcongr, rpow_two_mul_nat] at h; rw [h]
  field_simp [hk.1.ne', hpoch_ne]; ring

/-- **Example 4.13 ($n = 0$)**:
$\int_0^{K(k)} \sn(t, k)\,dt = \frac{1}{2k} \log\frac{1 + k}{1 - k}$ for $k \in (0, 1)$. -/
theorem jacobiSn_pow_one_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 1 =
      (1 / (2 * k)) * Real.log ((1 + k) / (1 - k)) := by
  have h := jacobiSn_pow_two_mul_add_one_integral hk 0; dsimp only at h
  simp only [wallisMatrixW_zero, Matrix.one_apply_ne fin2_one_ne_zero,
    Matrix.one_apply_eq, ascPochhammer_zero, Polynomial.eval_one] at h
  rw [h]; field_simp [hk.1.ne']; ring

/-- **Example 4.13 ($n = 1$)**:
$\int_0^{K(k)} \sn^3(t, k)\,dt = -\frac{1}{2k^2} + \frac{1 + k^2}{4k^3} \log\frac{1 + k}{1 - k}$
for $k \in (0, 1)$. -/
theorem jacobiSn_pow_three_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 3 =
      -(1 / (2 * k ^ 2)) + ((1 + k ^ 2) / (4 * k ^ 3)) * Real.log ((1 + k) / (1 - k)) := by
  have h := jacobiSn_pow_two_mul_add_one_integral hk 1; dsimp only at h
  have hw10 : wallisMatrixW 2 2 2 1 k 1 1 0 = 2 * k ^ 2 := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; norm_num
  have hw11 : wallisMatrixW 2 2 2 1 k 1 1 1 = 0 := by simp [wallisMatrixW, wallisMatrixA]
  rw [hw10, hw11, ascPochhammer_one, Polynomial.eval_X] at h; rw [h]; field_simp [hk.1.ne']; ring

/-- **Example 4.13 ($n = 2$)**:
$\int_0^{K(k)} \sn^5(t, k)\,dt = -\frac{3(1 + k^2)}{8k^4} +
\frac{3k^4 + 2k^2 + 3}{16k^5} \log\frac{1 + k}{1 - k}$ for $k \in (0, 1)$. -/
theorem jacobiSn_pow_five_integral {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    ∫ t in (0 : ℝ)..TauCeti.Real.legendreK k, TauCeti.Real.jacobiSn k t ^ 5 =
      -(3 * (1 + k ^ 2) / (8 * k ^ 4)) +
        ((3 * k ^ 4 + 2 * k ^ 2 + 3) / (16 * k ^ 5)) * Real.log ((1 + k) / (1 - k)) := by
  have h := jacobiSn_pow_two_mul_add_one_integral hk 2; dsimp only at h
  have hw10 : wallisMatrixW 2 2 2 1 k 2 1 0 = (9 / 2) * k ^ 2 * (1 + k ^ 2) := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; norm_num; ring
  have hw11 : wallisMatrixW 2 2 2 1 k 2 1 1 = -3 * k ^ 2 := by
    simp [wallisMatrixW, wallisMatrixA, conjExp_two]; norm_num
  rw [hw10, hw11, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X] at h
  rw [h, show k ^ (2 * (2 + 1)) = k ^ 5 * k by ring]; field_simp [hk.1.ne']; ring

end Papers.arxiv_2510_11443
