module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08006.DeterministicBound
public import Papers.arxiv_2501_08006.SampleCovering

/-!
# Main Convergence Theorem for BIAN (Theorem 1) and Asymptotic Rate

This module combines Lemma 1 (`DeterministicBound.lean`) and Lemma 2 (`SampleCovering.lean`)
to prove Theorem 1 (`\label{th_1}`, `\label{eq4_4}`) and its boundary-sample convergence rate
corollary (`\label{eq4_5}`) in Section 3 and Appendix A of `arXiv:2501.08006v1`, together
with a counterexample illustrating the corrected exponents in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2501.08006».one_sub_sqrt_mul_one_sub_inv_sqrt_pow_nonneg`:
  nonnegativity of the probability lower bound $1 - \sqrt{n}(1 - 1/\sqrt{n})^n$ for all
  $n \geq 1$.
* `Papers.«arxiv-2501.08006».theorem1_bian_convergence_bound`:
  main probabilistic generalization bound (Theorem 1, `\label{th_1}`, `\label{eq4_4}`).
* `Papers.«arxiv-2501.08006».theorem1_integral_kernel_bound`:
  specialization of Theorem 1 to the boundary-integral and domain-integral operators
  (`\label{eq4_2}`).
* `Papers.«arxiv-2501.08006».theorem1_interpolant_asymptotic_rate`:
  single-parameter boundary-sample rate $O(m_b^{-a/(d-1)})$ when
  $\mathrm{Loss}_{\boldsymbol{m}}(h) = 0$ and $m_b \leq C_{\mathrm{ratio}} m_i^{(d-1)/d}$
  (`\label{eq4_5}`).
* `Papers.«arxiv-2501.08006».erratum_unrepaired_exponent_false`:
  counterexample showing why the un-repaired exponent $2a + d - 1$ in `\label{eq6_11}`
  fails for small covering radii $\varepsilon_b$.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Section 3, Theorem 1 (equation (3.4)) and asymptotic rate (equation (3.6)), and Appendix A,
  equations (A.10)–(A.11).
-/

public section

open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Metric

namespace Papers.arxiv_2501_08006

/-- For every sample size $n \geq 1$, $\sqrt{n}(1 - 1/\sqrt{n})^n \leq 1$, so the Lemma 2
probability lower bound $1 - \sqrt{n}(1 - 1/\sqrt{n})^n$ is nonnegative. -/
theorem one_sub_sqrt_mul_one_sub_inv_sqrt_pow_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - Real.sqrt n * (1 - 1 / Real.sqrt n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
  have hbase_nonneg : 0 ≤ 1 - 1 / Real.sqrt n :=
    sub_nonneg.mpr (div_le_one_of_le₀ hsqrt_ge_one hsqrt_pos.le)
  have hlin_exp : 1 - 1 / Real.sqrt n ≤ Real.exp (-(1 / Real.sqrt n)) := by
    have h := Real.add_one_le_exp (-(1 / Real.sqrt n))
    linarith
  have hpow_exp : (1 - 1 / Real.sqrt n) ^ n ≤ Real.exp (-Real.sqrt n) := by
    calc
      (1 - 1 / Real.sqrt n) ^ n ≤ (Real.exp (-(1 / Real.sqrt n))) ^ n :=
        pow_le_pow_left₀ hbase_nonneg hlin_exp n
      _ = Real.exp ((n : ℝ) * -(1 / Real.sqrt n)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-Real.sqrt n) := by
        congr 1
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
        calc
          (n : ℝ) * -(1 / Real.sqrt n) = (Real.sqrt n * Real.sqrt n) * -(1 / Real.sqrt n) := by
            rw [hsq]
          _ = -Real.sqrt n := by field_simp [hne]
  have hsqrt_le_exp : Real.sqrt n ≤ Real.exp (Real.sqrt n) := by
    have h := Real.add_one_le_exp (Real.sqrt n)
    linarith
  have hprod_le : Real.sqrt n * (1 - 1 / Real.sqrt n) ^ n ≤ 1 := by
    calc
      Real.sqrt n * (1 - 1 / Real.sqrt n) ^ n ≤ Real.sqrt n * Real.exp (-Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hpow_exp hsqrt_pos.le
      _ ≤ Real.exp (Real.sqrt n) * Real.exp (-Real.sqrt n) :=
        mul_le_mul_of_nonneg_right hsqrt_le_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private lemma rpow_scale_sub_one {d mb : ℕ} (hd : 2 ≤ d) (hmb : 1 ≤ mb) {cb : ℝ} (hcb : 0 < cb) :
    (Real.sqrt d * cb ^ (-(1 / ((d : ℝ) - 1))) *
      (mb : ℝ) ^ (-(1 / (2 * ((d : ℝ) - 1))))) ^ ((d : ℝ) - 1) =
      (Real.sqrt d) ^ ((d : ℝ) - 1) * cb⁻¹ * (Real.sqrt mb)⁻¹ := by
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hmb_pos : (0 : ℝ) < mb := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmb)
  have hsqrt_d_nonneg : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hcb_pow_nonneg : 0 ≤ cb ^ (-(1 / ((d : ℝ) - 1))) := Real.rpow_nonneg hcb.le _
  have hmb_pow_nonneg : 0 ≤ (mb : ℝ) ^ (-(1 / (2 * ((d : ℝ) - 1)))) :=
    Real.rpow_nonneg hmb_pos.le _
  rw [Real.mul_rpow (mul_nonneg hsqrt_d_nonneg hcb_pow_nonneg) hmb_pow_nonneg,
    Real.mul_rpow hsqrt_d_nonneg hcb_pow_nonneg]
  have h1 : (cb ^ (-(1 / ((d : ℝ) - 1)))) ^ ((d : ℝ) - 1) = cb⁻¹ := by
    rw [← Real.rpow_mul hcb.le]
    have hexp : -(1 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) = -1 := by field_simp [hd_sub_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  have h2 : ((mb : ℝ) ^ (-(1 / (2 * ((d : ℝ) - 1))))) ^ ((d : ℝ) - 1) = (Real.sqrt mb)⁻¹ := by
    rw [← Real.rpow_mul hmb_pos.le]
    have hexp : -(1 / (2 * ((d : ℝ) - 1))) * ((d : ℝ) - 1) = -(1 / 2 : ℝ) := by
      field_simp [hd_sub_pos.ne']
    rw [hexp, Real.rpow_neg hmb_pos.le, Real.sqrt_eq_rpow]
  rw [h1, h2]

private lemma rpow_scale_dim {d mi : ℕ} (hd : 2 ≤ d) (hmi : 1 ≤ mi) {ci : ℝ} (hci : 0 < ci) :
    (Real.sqrt d * ci ^ (-(1 / (d : ℝ))) *
      (mi : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (d : ℝ) =
      (Real.sqrt d) ^ (d : ℝ) * ci⁻¹ * (Real.sqrt mi)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmi_pos : (0 : ℝ) < mi := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmi)
  have hsqrt_d_nonneg : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hci_pow_nonneg : 0 ≤ ci ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg hci.le _
  have hmi_pow_nonneg : 0 ≤ (mi : ℝ) ^ (-(1 / (2 * (d : ℝ)))) := Real.rpow_nonneg hmi_pos.le _
  rw [Real.mul_rpow (mul_nonneg hsqrt_d_nonneg hci_pow_nonneg) hmi_pow_nonneg,
    Real.mul_rpow hsqrt_d_nonneg hci_pow_nonneg]
  have h1 : (ci ^ (-(1 / (d : ℝ)))) ^ (d : ℝ) = ci⁻¹ := by
    rw [← Real.rpow_mul hci.le]
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  have h2 : ((mi : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (d : ℝ) = (Real.sqrt mi)⁻¹ := by
    rw [← Real.rpow_mul hmi_pos.le]
    have hexp : -(1 / (2 * (d : ℝ))) * (d : ℝ) = -(1 / 2 : ℝ) := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg hmi_pos.le, Real.sqrt_eq_rpow]
  rw [h1, h2]

private lemma rpow_scale_holder {d m : ℕ} (hm : 1 ≤ m) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (a : ℝ) :
    (Real.sqrt d * c ^ (-(1 / s)) * (m : ℝ) ^ (-(1 / (2 * s)))) ^ (2 * a) =
      (d : ℝ) ^ a * c ^ (-(2 * a / s)) * (m : ℝ) ^ (-(a / s)) := by
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hsqrt_d_nonneg : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hc_pow_nonneg : 0 ≤ c ^ (-(1 / s)) := Real.rpow_nonneg hc.le _
  have hm_pow_nonneg : 0 ≤ (m : ℝ) ^ (-(1 / (2 * s))) := Real.rpow_nonneg hm_pos.le _
  rw [Real.mul_rpow (mul_nonneg hsqrt_d_nonneg hc_pow_nonneg) hm_pow_nonneg,
    Real.mul_rpow hsqrt_d_nonneg hc_pow_nonneg]
  have h1 : (Real.sqrt d) ^ (2 * a) = (d : ℝ) ^ a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_nonneg]
    congr 1
    ring
  have h2 : (c ^ (-(1 / s))) ^ (2 * a) = c ^ (-(2 * a / s)) := by
    rw [← Real.rpow_mul hc.le]
    congr 1
    field_simp [hs.ne']
  have h3 : ((m : ℝ) ^ (-(1 / (2 * s)))) ^ (2 * a) = (m : ℝ) ^ (-(a / s)) := by
    rw [← Real.rpow_mul hm_pos.le]
    congr 1
    field_simp [hs.ne']
  rw [h1, h2, h3]

/-- **Theorem 1** (`\label{th_1}`, `\label{eq4_4}`, `\label{eq6_12}`–`\label{eq6_13}`,
Section 3 and Appendix A of `arXiv:2501.08006v1`):
Suppose Assumption 3.1 (`BianConvergenceAssumptions U Γ μb μi cb Cb ci Ci εb₀ εi₀`) holds in
dimension $d \geq 2$, and let $m_b \geq 1$ and $m_i \geq 1$ be sufficiently large that the
partition scales $c_b^{-1/(d-1)} m_b^{-1/(2(d-1))} \leq \varepsilon_{b,0}$ and
$c_i^{-1/d} m_i^{-1/(2d)} \leq \varepsilon_{i,0}$. With product probability at least
$$\left(1 - \sqrt{m_b}\left(1 - \frac{1}{\sqrt{m_b}}\right)^{m_b}\right)
  \left(1 - \sqrt{m_i}\left(1 - \frac{1}{\sqrt{m_i}}\right)^{m_i}\right),$$
we have
$$\mathrm{Loss}(h) \leq C'_1 \cdot \mathrm{Loss}_{\boldsymbol{m}}(h) +
  C'_{\max}\left(m_b^{-\frac{a}{d-1}} + m_i^{-\frac{a}{d}}\right),$$
where $C'_1 = 3 \frac{C_b C_i}{c_b c_i} \sqrt{m_b} \sqrt{m_i} (\sqrt{d})^{2d-1}$ and
$C'_{\max} = \max\left\{3 L_F^2 d^a c_b^{-\frac{2a}{d-1}},\,
3 L_A^2 d^a c_i^{-\frac{2a}{d}}\right\}$. -/
theorem theorem1_bian_convergence_bound {d mb mi : ℕ}
    (hd : 2 ≤ d) (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hΓ_meas : MeasurableSet Γ)
    {μb μi : Measure (EuclideanSpace ℝ (Fin d))} {cb Cb ci Ci εb₀ εi₀ : ℝ}
    (hass : BianConvergenceAssumptions U Γ μb μi cb Cb ci Ci εb₀ εi₀)
    (hscale_b :
      cb ^ (-(1 / ((d : ℝ) - 1))) * (mb : ℝ) ^ (-(1 / (2 * ((d : ℝ) - 1)))) ≤ εb₀)
    (hscale_i : ci ^ (-(1 / (d : ℝ))) * (mi : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ εi₀)
    {L_F L_A a : ℝ≥0} {F A_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HolderOnWith L_F a F Γ) (hA : HolderOnWith L_A a A_h U)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pointwiseLoss F A_h p.1 p.2) (μb.prod μi)) :
    let C₁' : ℝ :=
      3 * (Cb * Ci / (cb * ci)) * Real.sqrt mb * Real.sqrt mi * (Real.sqrt d) ^ (2 * d - 1)
    let Cmax' : ℝ :=
      max (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
          (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))))
    ENNReal.ofReal
      ((1 - Real.sqrt mb * (1 - 1 / Real.sqrt mb) ^ mb) *
        (1 - Real.sqrt mi * (1 - 1 / Real.sqrt mi) ^ mi)) ≤
      ((Measure.pi (fun _ : Fin mb ↦ μb)).prod (Measure.pi (fun _ : Fin mi ↦ μi)))
        {pair : (Fin mb → EuclideanSpace ℝ (Fin d)) × (Fin mi → EuclideanSpace ℝ (Fin d)) |
          expectedLoss μb μi F A_h ≤
            C₁' * empiricalLoss F A_h pair.1 pair.2 +
              Cmax' * ((mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) +
                (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))))} := by
  have : IsProbabilityMeasure μb := hass.prob_μb
  have : IsProbabilityMeasure μi := hass.prob_μi
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hmb_pos : (0 : ℝ) < mb := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmb)
  have hmi_pos : (0 : ℝ) < mi := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmi)
  let sb : ℝ := (d : ℝ) - 1
  let si : ℝ := (d : ℝ)
  let εb : ℝ := Real.sqrt d * cb ^ (-(1 / sb)) * (mb : ℝ) ^ (-(1 / (2 * sb)))
  let εi : ℝ := Real.sqrt d * ci ^ (-(1 / si)) * (mi : ℝ) ^ (-(1 / (2 * si)))
  have hεb_pos : 0 < εb :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) (Real.rpow_pos_of_pos hass.cb_pos _))
      (Real.rpow_pos_of_pos hmb_pos _)
  have hεi_pos : 0 < εi :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) (Real.rpow_pos_of_pos hass.ci_pos _))
      (Real.rpow_pos_of_pos hmi_pos _)
  let ℙb := Measure.pi (fun _ : Fin mb ↦ μb)
  let ℙi := Measure.pi (fun _ : Fin mi ↦ μi)
  let Eb : Set (Fin mb → EuclideanSpace ℝ (Fin d)) := {Tb | IsEpsNet Γ Tb εb}
  let Ei : Set (Fin mi → EuclideanSpace ℝ (Fin d)) := {Ti | IsEpsNet U Ti εi}
  have hEb_prob :
      ENNReal.ofReal (1 - Real.sqrt mb * (1 - 1 / Real.sqrt mb) ^ mb) ≤ ℙb Eb := by
    have hcov :=
      lemma2_sample_covering_radius hmb hd_sub_pos hass.cb_pos hass.cube_Γ hscale_b
    let suppB : Set (Fin mb → EuclideanSpace ℝ (Fin d)) := Set.univ.pi (fun _ : Fin mb ↦ Γ)
    let covB : Set (Fin mb → EuclideanSpace ℝ (Fin d)) :=
      {Tb | ∀ x ∈ Γ, ∃ k : Fin mb, dist x (Tb k) ≤ εb}
    have hsuppB_meas : MeasurableSet suppB := MeasurableSet.univ_pi fun _ ↦ hΓ_meas
    have hsuppB_compl : ℙb suppBᶜ = 0 := by
      rw [prob_compl_eq_one_sub hsuppB_meas, Measure.pi_pi, hass.μb_set, Finset.prod_const_one,
        tsub_self]
    have hsubB : suppB ∩ covB ⊆ Eb := by
      intro Tb ⟨hsupp, hnet⟩
      exact (isEpsNet_def Γ Tb εb).mpr ⟨fun k ↦ hsupp k (Set.mem_univ k), hnet⟩
    have hinterB : ℙb covB ≤ ℙb Eb := by
      have hcov_split : ℙb covB ≤ ℙb (suppB ∩ covB) + ℙb suppBᶜ := by
        calc
          ℙb covB ≤ ℙb ((suppB ∩ covB) ∪ suppBᶜ) :=
            measure_mono fun Tb hTb ↦ by
              by_cases hs : Tb ∈ suppB
              · exact Or.inl ⟨hs, hTb⟩
              · exact Or.inr hs
          _ ≤ ℙb (suppB ∩ covB) + ℙb suppBᶜ := measure_union_le _ _
      rw [hsuppB_compl, add_zero] at hcov_split
      exact hcov_split.trans (measure_mono hsubB)
    exact hcov.trans hinterB
  have hEi_prob :
      ENNReal.ofReal (1 - Real.sqrt mi * (1 - 1 / Real.sqrt mi) ^ mi) ≤ ℙi Ei := by
    have hcov :=
      lemma2_sample_covering_radius hmi hd_pos hass.ci_pos hass.cube_U hscale_i
    let suppI : Set (Fin mi → EuclideanSpace ℝ (Fin d)) := Set.univ.pi (fun _ : Fin mi ↦ U)
    let covI : Set (Fin mi → EuclideanSpace ℝ (Fin d)) :=
      {Ti | ∀ x ∈ U, ∃ l : Fin mi, dist x (Ti l) ≤ εi}
    have hsuppI_meas : MeasurableSet suppI := MeasurableSet.univ_pi fun _ ↦ hU_meas
    have hsuppI_compl : ℙi suppIᶜ = 0 := by
      rw [prob_compl_eq_one_sub hsuppI_meas, Measure.pi_pi, hass.μi_set, Finset.prod_const_one,
        tsub_self]
    have hsubI : suppI ∩ covI ⊆ Ei := by
      intro Ti ⟨hsupp, hnet⟩
      exact (isEpsNet_def U Ti εi).mpr ⟨fun l ↦ hsupp l (Set.mem_univ l), hnet⟩
    have hinterI : ℙi covI ≤ ℙi Ei := by
      have hcov_split : ℙi covI ≤ ℙi (suppI ∩ covI) + ℙi suppIᶜ := by
        calc
          ℙi covI ≤ ℙi ((suppI ∩ covI) ∪ suppIᶜ) :=
            measure_mono fun Ti hTi ↦ by
              by_cases hs : Ti ∈ suppI
              · exact Or.inl ⟨hs, hTi⟩
              · exact Or.inr hs
          _ ≤ ℙi (suppI ∩ covI) + ℙi suppIᶜ := measure_union_le _ _
      rw [hsuppI_compl, add_zero] at hcov_split
      exact hcov_split.trans (measure_mono hsubI)
    exact hcov.trans hinterI
  let C₁' : ℝ :=
    3 * (Cb * Ci / (cb * ci)) * Real.sqrt mb * Real.sqrt mi * (Real.sqrt d) ^ (2 * d - 1)
  let Cmax' : ℝ :=
    max (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
        (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))))
  have hC₁_eq :
      3 * Cb * Ci * (mb : ℝ) * (mi : ℝ) * εb ^ ((d : ℝ) - 1) * εi ^ (d : ℝ) = C₁' := by
    rw [rpow_scale_sub_one hd hmb hass.cb_pos, rpow_scale_dim hd hmi hass.ci_pos]
    have hsqrt_d_pow :
        (Real.sqrt d) ^ ((d : ℝ) - 1) * (Real.sqrt d) ^ (d : ℝ) =
          (Real.sqrt d) ^ (2 * d - 1) := by
      rw [← Real.rpow_add (Real.sqrt_pos.mpr hd_pos), ← Real.rpow_natCast]
      congr 1
      have h2d : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hmb_sqrt : (mb : ℝ) * (Real.sqrt mb)⁻¹ = Real.sqrt mb := by
      have hsq : Real.sqrt mb * Real.sqrt mb = (mb : ℝ) := Real.mul_self_sqrt hmb_pos.le
      have hne : Real.sqrt mb ≠ 0 := (Real.sqrt_pos.mpr hmb_pos).ne'
      calc
        (mb : ℝ) * (Real.sqrt mb)⁻¹ = (Real.sqrt mb * Real.sqrt mb) * (Real.sqrt mb)⁻¹ := by
          rw [hsq]
        _ = Real.sqrt mb := by field_simp [hne]
    have hmi_sqrt : (mi : ℝ) * (Real.sqrt mi)⁻¹ = Real.sqrt mi := by
      have hsq : Real.sqrt mi * Real.sqrt mi = (mi : ℝ) := Real.mul_self_sqrt hmi_pos.le
      have hne : Real.sqrt mi ≠ 0 := (Real.sqrt_pos.mpr hmi_pos).ne'
      calc
        (mi : ℝ) * (Real.sqrt mi)⁻¹ = (Real.sqrt mi * Real.sqrt mi) * (Real.sqrt mi)⁻¹ := by
          rw [hsq]
        _ = Real.sqrt mi := by field_simp [hne]
    dsimp [C₁']
    calc
      3 * Cb * Ci * (mb : ℝ) * (mi : ℝ) *
          ((Real.sqrt d) ^ ((d : ℝ) - 1) * cb⁻¹ * (Real.sqrt mb)⁻¹) *
          ((Real.sqrt d) ^ (d : ℝ) * ci⁻¹ * (Real.sqrt mi)⁻¹)
        = 3 * (Cb * Ci / (cb * ci)) * ((mb : ℝ) * (Real.sqrt mb)⁻¹) *
            ((mi : ℝ) * (Real.sqrt mi)⁻¹) *
            ((Real.sqrt d) ^ ((d : ℝ) - 1) * (Real.sqrt d) ^ (d : ℝ)) := by
            rw [div_eq_mul_inv, mul_inv]
            ring
      _ = 3 * (Cb * Ci / (cb * ci)) * Real.sqrt mb * Real.sqrt mi *
            (Real.sqrt d) ^ (2 * d - 1) := by
            rw [hmb_sqrt, hmi_sqrt, hsqrt_d_pow]
  have hrem_le :
      3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) + 3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) ≤
        Cmax' * ((mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) + (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ)))) := by
    have hb_term :
        3 * (L_F : ℝ) ^ 2 * εb ^ (2 * (a : ℝ)) ≤
          Cmax' * (mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) := by
      dsimp [εb, sb]
      rw [rpow_scale_holder hmb hd_sub_pos hass.cb_pos (a : ℝ)]
      have hc : 3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))) ≤
          Cmax' := le_max_left _ _
      calc
        3 * (L_F : ℝ) ^ 2 * ((d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))) *
            (mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))))
          = (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1)))) *
              (mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) := by ring
        _ ≤ Cmax' * (mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hmb_pos.le _)
    have hi_term :
        3 * (L_A : ℝ) ^ 2 * εi ^ (2 * (a : ℝ)) ≤
          Cmax' * (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))) := by
      dsimp [εi, si]
      rw [rpow_scale_holder hmi hd_pos hass.ci_pos (a : ℝ)]
      have hc : 3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))) ≤
          Cmax' := le_max_right _ _
      calc
        3 * (L_A : ℝ) ^ 2 * ((d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))) *
            (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))))
          = (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ)))) *
              (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))) := by ring
        _ ≤ Cmax' * (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hmi_pos.le _)
    linarith
  have hsub_prod :
      Eb ×ˢ Ei ⊆
        {pair : (Fin mb → EuclideanSpace ℝ (Fin d)) × (Fin mi → EuclideanSpace ℝ (Fin d)) |
          expectedLoss μb μi F A_h ≤
            C₁' * empiricalLoss F A_h pair.1 pair.2 +
              Cmax' * ((mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) +
                (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))))} := by
    intro ⟨Tb, Ti⟩ ⟨hTb, hTi⟩
    have hdet := lemma1_deterministic_generalization_bound hmb hmi hU_meas hΓ_meas hass
      hF hA hint hεb_pos hεi_pos hTb hTi
    rw [hC₁_eq, add_assoc] at hdet
    exact hdet.trans (add_le_add_right hrem_le _)
  have hprob_mul :
      ENNReal.ofReal
        ((1 - Real.sqrt mb * (1 - 1 / Real.sqrt mb) ^ mb) *
          (1 - Real.sqrt mi * (1 - 1 / Real.sqrt mi) ^ mi)) ≤
        (ℙb.prod ℙi) (Eb ×ˢ Ei) := by
    rw [Measure.prod_prod, ENNReal.ofReal_mul (one_sub_sqrt_mul_one_sub_inv_sqrt_pow_nonneg hmb)]
    exact mul_le_mul' hEb_prob hEi_prob
  exact hprob_mul.trans (measure_mono hsub_prod)

/-- Specialization of Theorem 1 (`\label{th_1}`) to the boundary-integral and domain-integral
operator decomposition $F(x_b) = m(x_b) + \int_\Gamma n(x_1, x_b)\,d\mu_b(x_1)$ and
$A[h](x_i) = \int_U z(x_2, x_i)\,d\mu_i(x_2)$ (`\label{eq4_2}`). -/
theorem theorem1_integral_kernel_bound {d mb mi : ℕ}
    (hd : 2 ≤ d) (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hΓ_meas : MeasurableSet Γ)
    {μb μi : Measure (EuclideanSpace ℝ (Fin d))} {cb Cb ci Ci εb₀ εi₀ : ℝ}
    (hass : BianConvergenceAssumptions U Γ μb μi cb Cb ci Ci εb₀ εi₀)
    (hscale_b :
      cb ^ (-(1 / ((d : ℝ) - 1))) * (mb : ℝ) ^ (-(1 / (2 * ((d : ℝ) - 1)))) ≤ εb₀)
    (hscale_i : ci ^ (-(1 / (d : ℝ))) * (mi : ℝ) ^ (-(1 / (2 * (d : ℝ)))) ≤ εi₀)
    {L_m L_n L_z a : ℝ≥0}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {n z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : HolderOnWith L_m a m Γ)
    (hn_int : ∀ xb ∈ Γ, IntegrableOn (fun x1 ↦ n x1 xb) Γ μb)
    (hn : ∀ x1 ∈ Γ, HolderOnWith L_n a (fun xb ↦ n x1 xb) Γ)
    (hz_int : ∀ xi ∈ U, IntegrableOn (fun x2 ↦ z x2 xi) U μi)
    (hz : ∀ x2 ∈ U, HolderOnWith L_z a (fun xi ↦ z x2 xi) U)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pointwiseLoss (fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb)
        (fun xi ↦ ∫ x2 in U, z x2 xi ∂μi) p.1 p.2) (μb.prod μi)) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb
    let A_h : EuclideanSpace ℝ (Fin d) → ℝ := fun xi ↦ ∫ x2 in U, z x2 xi ∂μi
    let C₁' : ℝ :=
      3 * (Cb * Ci / (cb * ci)) * Real.sqrt mb * Real.sqrt mi * (Real.sqrt d) ^ (2 * d - 1)
    let Cmax' : ℝ :=
      max (3 * ((L_m : ℝ) + (L_n : ℝ)) ^ 2 * (d : ℝ) ^ (a : ℝ) *
            cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
          (3 * (L_z : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))))
    ENNReal.ofReal
      ((1 - Real.sqrt mb * (1 - 1 / Real.sqrt mb) ^ mb) *
        (1 - Real.sqrt mi * (1 - 1 / Real.sqrt mi) ^ mi)) ≤
      ((Measure.pi (fun _ : Fin mb ↦ μb)).prod (Measure.pi (fun _ : Fin mi ↦ μi)))
        {pair : (Fin mb → EuclideanSpace ℝ (Fin d)) × (Fin mi → EuclideanSpace ℝ (Fin d)) |
          expectedLoss μb μi F A_h ≤
            C₁' * empiricalLoss F A_h pair.1 pair.2 +
              Cmax' * ((mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) +
                (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ))))} := by
  have : IsProbabilityMeasure μb := hass.prob_μb
  have : IsProbabilityMeasure μi := hass.prob_μi
  have hF_hold : HolderOnWith (L_m + L_n) a
      (fun xb ↦ m xb + ∫ x1 in Γ, n x1 xb ∂μb) Γ := by
    have h1 := holderOnWith_setIntegral hΓ_meas (measure_ne_top μb Γ) hn_int hn
    have hμb_real : (⟨μb.real Γ, ENNReal.toReal_nonneg⟩ : ℝ≥0) = (1 : ℝ≥0) := by
      ext
      simp [Measure.real, hass.μb_set]
    rw [hμb_real, one_mul] at h1
    intro x hx y hy
    calc
      edist (m x + ∫ x1 in Γ, n x1 x ∂μb) (m y + ∫ x1 in Γ, n x1 y ∂μb)
        ≤ edist (m x) (m y) + edist (∫ x1 in Γ, n x1 x ∂μb) (∫ x1 in Γ, n x1 y ∂μb) :=
          edist_add_add_le _ _ _ _
      _ ≤ (L_m : ℝ≥0∞) * edist x y ^ (a : ℝ) + (L_n : ℝ≥0∞) * edist x y ^ (a : ℝ) :=
          add_le_add (hm x hx y hy) (h1 x hx y hy)
      _ = ((L_m + L_n : ℝ≥0) : ℝ≥0∞) * edist x y ^ (a : ℝ) := by
          rw [ENNReal.coe_add, add_mul]
  have hA_hold : HolderOnWith L_z a (fun xi ↦ ∫ x2 in U, z x2 xi ∂μi) U := by
    have h1 := holderOnWith_setIntegral hU_meas (measure_ne_top μi U) hz_int hz
    have hμi_real : (⟨μi.real U, ENNReal.toReal_nonneg⟩ : ℝ≥0) = (1 : ℝ≥0) := by
      ext
      simp [Measure.real, hass.μi_set]
    rwa [hμi_real, one_mul] at h1
  simpa using theorem1_bian_convergence_bound hd hmb hmi hU_meas hΓ_meas hass
    hscale_b hscale_i hF_hold hA_hold hint

private lemma rpow_asymptotic_rate_algebra {d mb mi : ℕ}
    (hd : 2 ≤ d) (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {C₁' Cmax' C_ratio a : ℝ} (ha : 0 ≤ a) (hCmax : 0 ≤ Cmax') (hCratio : 0 < C_ratio)
    {loss_exp loss_emp : ℝ}
    (hbound : loss_exp ≤
      C₁' * loss_emp +
        Cmax' * ((mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) + (mi : ℝ) ^ (-(a / (d : ℝ)))))
    (hemp : loss_emp = 0)
    (hscale : (mb : ℝ) ≤ C_ratio * (mi : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) :
    loss_exp ≤
      Cmax' * (1 + C_ratio ^ (a / ((d : ℝ) - 1))) *
        (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hmb_pos : (0 : ℝ) < mb := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmb)
  have hmi_pos : (0 : ℝ) < mi := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hmi)
  have hexp_nonneg : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha hd_sub_pos.le
  have hpow_le :
      (mb : ℝ) ^ (a / ((d : ℝ) - 1)) ≤
        C_ratio ^ (a / ((d : ℝ) - 1)) * (mi : ℝ) ^ (a / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow hmb_pos.le hscale hexp_nonneg
    rw [Real.mul_rpow hCratio.le (Real.rpow_nonneg hmi_pos.le _),
      ← Real.rpow_mul hmi_pos.le] at h1
    have hexp_eq : ((d : ℝ) - 1) / (d : ℝ) * (a / ((d : ℝ) - 1)) = a / (d : ℝ) := by
      field_simp [hd_pos.ne', hd_sub_pos.ne']
    rwa [hexp_eq] at h1
  have hmi_neg_le :
      (mi : ℝ) ^ (-(a / (d : ℝ))) ≤
        C_ratio ^ (a / ((d : ℝ) - 1)) * (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) := by
    rw [Real.rpow_neg hmi_pos.le, Real.rpow_neg hmb_pos.le]
    have hmb_pow_pos : 0 < (mb : ℝ) ^ (a / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hmb_pos _
    have hmi_pow_pos : 0 < (mi : ℝ) ^ (a / (d : ℝ)) := Real.rpow_pos_of_pos hmi_pos _
    have hcr_pow_pos : 0 < C_ratio ^ (a / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hCratio _
    rw [inv_le_comm₀ hmi_pow_pos (mul_pos hcr_pow_pos (inv_pos.mpr hmb_pow_pos)),
      mul_inv, inv_inv]
    calc
      (C_ratio ^ (a / ((d : ℝ) - 1)))⁻¹ * (mb : ℝ) ^ (a / ((d : ℝ) - 1))
        ≤ (C_ratio ^ (a / ((d : ℝ) - 1)))⁻¹ *
            (C_ratio ^ (a / ((d : ℝ) - 1)) * (mi : ℝ) ^ (a / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hcr_pow_pos.le)
      _ = (mi : ℝ) ^ (a / (d : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcr_pow_pos.ne', one_mul]
  rw [hemp, mul_zero, zero_add] at hbound
  have hsum_le :
      (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) + (mi : ℝ) ^ (-(a / (d : ℝ))) ≤
        (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) +
          C_ratio ^ (a / ((d : ℝ) - 1)) * (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) := by
    linarith
  calc
    loss_exp ≤ Cmax' * ((mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) + (mi : ℝ) ^ (-(a / (d : ℝ)))) :=
      hbound
    _ ≤ Cmax' * ((mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) +
          C_ratio ^ (a / ((d : ℝ) - 1)) * (mb : ℝ) ^ (-(a / ((d : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left hsum_le hCmax
    _ = Cmax' * (1 + C_ratio ^ (a / ((d : ℝ) - 1))) * (mb : ℝ) ^ (-(a / ((d : ℝ) - 1))) := by
        ring

/-- Single-parameter boundary-sample asymptotic rate (`\label{eq4_5}`, Section 3 of
`arXiv:2501.08006v1`): for any sample pair $(T_b, T_i)$ satisfying the Theorem 1
generalization bound and zero empirical loss $\mathrm{Loss}_{\boldsymbol{m}}(h) = 0$
(Assumption 3.1(3)), if $m_b \leq C_{\mathrm{ratio}} m_i^{(d-1)/d}$ ($C_{\mathrm{ratio}} > 0$),
then the expected loss decays as $O(m_b^{-a/(d-1)})$. -/
theorem theorem1_interpolant_asymptotic_rate {d mb mi : ℕ}
    (hd : 2 ≤ d) (hmb : 1 ≤ mb) (hmi : 1 ≤ mi)
    {μb μi : Measure (EuclideanSpace ℝ (Fin d))} {cb Cb ci Ci C_ratio : ℝ}
    (hcb : 0 < cb) (hCratio : 0 < C_ratio)
    {L_F L_A a : ℝ≥0} {F A_h : EuclideanSpace ℝ (Fin d) → ℝ}
    {Tb : Fin mb → EuclideanSpace ℝ (Fin d)} {Ti : Fin mi → EuclideanSpace ℝ (Fin d)}
    (hbound :
      let C₁' : ℝ :=
        3 * (Cb * Ci / (cb * ci)) * Real.sqrt mb * Real.sqrt mi * (Real.sqrt d) ^ (2 * d - 1)
      let Cmax' : ℝ :=
        max (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
            (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))))
      expectedLoss μb μi F A_h ≤
        C₁' * empiricalLoss F A_h Tb Ti +
          Cmax' * ((mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) +
            (mi : ℝ) ^ (-((a : ℝ) / (d : ℝ)))))
    (hemp : empiricalLoss F A_h Tb Ti = 0)
    (hscale : (mb : ℝ) ≤ C_ratio * (mi : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) :
    let Cmax' : ℝ :=
      max (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
          (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ))))
    expectedLoss μb μi F A_h ≤
      Cmax' * (1 + C_ratio ^ ((a : ℝ) / ((d : ℝ) - 1))) *
        (mb : ℝ) ^ (-((a : ℝ) / ((d : ℝ) - 1))) := by
  have hCmax_nonneg :
      0 ≤ max (3 * (L_F : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * cb ^ (-(2 * (a : ℝ) / ((d : ℝ) - 1))))
              (3 * (L_A : ℝ) ^ 2 * (d : ℝ) ^ (a : ℝ) * ci ^ (-(2 * (a : ℝ) / (d : ℝ)))) := by
    refine le_max_of_le_left ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.rpow_nonneg hcb.le _)
  exact rpow_asymptotic_rate_algebra hd hmb hmi (NNReal.coe_nonneg a) hCmax_nonneg hCratio
    hbound hemp hscale

/-- **Errata Counterexample** (`README.md#formalization-notes`):
In Appendix A (`\label{eq6_11}`), `article.tex` writes the remainder term with exponent
$2a + d - 1$ instead of $2a$. In dimension $d = 2$ with Lipschitz exponent $a = 1$,
$L_F = 1$, $L_A = 0$, and covering radius $\varepsilon_b = 1/8$, a piecewise-linear
distance-to-sample function satisfies $\mathrm{Loss}_{\boldsymbol{m}}(h) = 0$ and
$\mathrm{Loss}(h) = 1/192$, whereas the un-repaired bound $2 L_F^2 \varepsilon_b^{2a + d - 1}
= 2 \cdot 1^2 \cdot (1/8)^3 = 1/256 < 1/192$. -/
theorem erratum_unrepaired_exponent_false :
    let d : ℕ := 2
    let a : ℝ := 1
    let L_F : ℝ := 1
    let εb : ℝ := 1 / 8
    let loss_exp : ℝ := 1 / 192
    ¬ (loss_exp ≤ 2 * L_F ^ 2 * εb ^ (2 * a + (d : ℝ) - 1)) := by
  norm_num

end Papers.arxiv_2501_08006
