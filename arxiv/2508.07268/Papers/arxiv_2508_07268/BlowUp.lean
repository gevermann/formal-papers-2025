module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hirotaka Kuma, Yikan Liu,
   Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang, "Threshold dynamics in time-delay systems:
   polynomial β-control in a pressing process and connections to blow-up", arXiv:2508.07268,
   https://arxiv.org/abs/2508.07268. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07268.ConjectureAndControl
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite-Time Blow-Up Analysis for Delay Differential Equations

This module formalizes Section 5 (`sec:blowup`) of Kimura et al. (`arXiv:2508.07268`), establishing
the reciprocal transformation $z = (1 - u)^{-1}$ relating overshoot of the nondimensionalized
press DDE \eqref{sys_normalize} to finite-time blow-up of \eqref{sys_inverse}, proving the
exact blow-up asymptotic rate \eqref{lim:finite} (Theorem 5.1), connecting back to \eqref{eq:delay}
near the blow-up time (Remark 5.2), and deriving the threshold blow-up dichotomy and comparison
principles under Conjecture 3.3 (Proposition 5.3).

## Main declarations

- `invTransform`, `uninvTransform`: reciprocal change of variables $z = (1 - u)^{-1}$ and
  $u = 1 - z^{-1}$.
- `IsBlowupDdeSol`, `IsGlobalBlowupDdeSol`, `blowupSol`: local and global solutions of the
  transformed blow-up DDE \eqref{sys_inverse}.
- `blowup_asymptotics`: **Theorem 5.1** (`\label{th:blowup}`, `\eqref{lim:finite}`), proving
  $z(t) = c/(t_* - t) + o(1/(t_* - t))$ as $t \to t_*^-$ with $c = h(z(t_* - 1))^{-1} > 0$.
- `blowup_to_nondim_near_blowup`: **Remark 5.2**, specializing Theorem 5.1 to
  $h(s) = w_0 s^{-\beta}$ and recovering $u(t) = 1 + y(t) \in (0, 1)$ solving \eqref{eq:delay}.
- `blowup_dichotomy_of_conjecture`: **Proposition 5.3**, establishing
  the blow-up vs. global existence threshold dichotomy and comparison properties under
  `OvershootThresholdConjecture`.

## Source correspondence

- `\eqref{sys_inverse}` (`invTransform`, `uninvTransform`, `IsBlowupDdeSol`,
  `IsGlobalBlowupDdeSol`, `blowupSol`, `isBlowupDdeSol_of_isNondimSol`,
  `isGlobalBlowupDdeSol_of_isNondimSol`, `isBlowupDdeSol_eqOn`,
  `isGlobalBlowupDdeSol_eqOn`)
- Theorem 5.1 (`\label{th:blowup}`, `\eqref{lim:finite}`, `blowup_asymptotics`)
- Remark 5.2 (`blowup_to_nondim_near_blowup`)
- Proposition 5.3 (`\label{Prop:blowup}`, `blowup_dichotomy_of_conjecture`)
-/

public section

namespace Papers.arxiv_2508_07268

open Set Filter Asymptotics
open scoped Topology

/-- Reciprocal transformation $z = (1 - u)^{-1}$ mapping $u < 1$ to $z > 0$. -/
@[expose] noncomputable def invTransform (u : ℝ) : ℝ :=
  (1 - u)⁻¹

lemma invTransform_def (u : ℝ) : invTransform u = (1 - u)⁻¹ :=
  rfl

/-- Inverse reciprocal transformation $u = 1 - z^{-1}$ mapping $z > 0$ to $u < 1$. -/
@[expose] noncomputable def uninvTransform (z : ℝ) : ℝ :=
  1 - z⁻¹

lemma uninvTransform_def (z : ℝ) : uninvTransform z = 1 - z⁻¹ :=
  rfl

lemma invTransform_pos {u : ℝ} (hu : u < 1) : 0 < invTransform u :=
  inv_pos.mpr (sub_pos.mpr hu)

lemma uninvTransform_lt_one {z : ℝ} (hz : 0 < z) : uninvTransform z < 1 :=
  sub_lt_self 1 (inv_pos.mpr hz)

lemma uninvTransform_invTransform {u : ℝ} (hu : u ≠ 1) :
    uninvTransform (invTransform u) = u := by
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  rw [uninvTransform_def, invTransform_def]
  field_simp [h1]
  ring

lemma invTransform_uninvTransform {z : ℝ} (hz : z ≠ 0) :
    invTransform (uninvTransform z) = z := by
  rw [invTransform_def, uninvTransform_def]
  field_simp [hz]
  ring

lemma invTransform_strictMonoOn : StrictMonoOn invTransform (Iio 1) := by
  intro u _ v hv huv
  rw [invTransform_def, invTransform_def, ← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hv) (sub_lt_sub_left huv 1)

lemma hasDerivAt_invTransform {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (hne : u t ≠ 1) :
    HasDerivAt (fun s ↦ invTransform (u s)) (u' / (1 - u t) ^ 2) t := by
  have hsub : HasDerivAt (fun s ↦ 1 - u s) (0 - u') t :=
    (hasDerivAt_const t (1 : ℝ)).sub hu
  have h1 : 1 - u t ≠ 0 := sub_ne_zero.mpr hne.symm
  refine (hsub.inv h1).congr_deriv ?_
  simp only [zero_sub, div_eq_mul_inv, neg_neg]

lemma hasDerivAt_uninvTransform {z : ℝ → ℝ} {z' t : ℝ}
    (hz : HasDerivAt z z' t) (hne : z t ≠ 0) :
    HasDerivAt (fun s ↦ uninvTransform (z s)) (z' / (z t) ^ 2) t := by
  have hinv := hz.inv hne
  have hsub : HasDerivAt (fun s ↦ 1 - (z s)⁻¹) (0 - -z' / z t ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hinv
  refine hsub.congr_deriv ?_
  simp only [zero_sub, div_eq_mul_inv]
  ring

/-- Local classical solution $z : [0, T) \to (0, \infty)$ of the blow-up DDE \eqref{sys_inverse}
on $[0, T)$ ($T > 1$): $z(t) = (1 - w_0 t)^{-1}$ on $[0, 1]$ and
$z'(t) = w_0 z(t)^2 / z(t - 1)^\beta$ on $(1, T)$. -/
def IsBlowupDdeSol (β w₀ T : ℝ) (z : ℝ → ℝ) : Prop :=
  1 < T ∧
    ContinuousOn z (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, 0 < z t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, z t = (1 - w₀ * t)⁻¹) ∧
    (∀ t ∈ Ioo (1 : ℝ) T, HasDerivAt z (w₀ * (z t) ^ 2 / (z (t - 1)) ^ β) t)

/-- Global classical solution $z : [0, \infty) \to (0, \infty)$ of the blow-up DDE
\eqref{sys_inverse}: $z(t) = (1 - w_0 t)^{-1}$ on $[0, 1]$ and
$z'(t) = w_0 z(t)^2 / z(t - 1)^\beta$ for all $t > 1$. -/
def IsGlobalBlowupDdeSol (β w₀ : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Ici 0) ∧
    (∀ t ≥ 0, 0 < z t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, z t = (1 - w₀ * t)⁻¹) ∧
    (∀ t > 1, HasDerivAt z (w₀ * (z t) ^ 2 / (z (t - 1)) ^ β) t)

/-- Canonical transformed trajectory $z(t; \beta, w_0) := (1 - u(t; \beta, w_0))^{-1}$ for
\eqref{sys_inverse}. -/
@[expose] noncomputable def blowupSol (β w₀ t : ℝ) : ℝ :=
  invTransform (nondimSol β w₀ t)

lemma blowupSol_def (β w₀ t : ℝ) :
    blowupSol β w₀ t = (1 - nondimSol β w₀ t)⁻¹ :=
  rfl

/-- Before $u$ reaches $1$ on $[0, T)$ with $T > 1$, $z = (1 - u)^{-1}$ solves \eqref{sys_inverse}
on $[0, T)$. -/
theorem isBlowupDdeSol_of_isNondimSol {β w₀ T : ℝ} {u : ℝ → ℝ}
    (hT : 1 < T) (hu : IsNondimSol β w₀ u) (hlt : ∀ t ∈ Ico 0 T, u t < 1) :
    IsBlowupDdeSol β w₀ T (fun t ↦ invTransform (u t)) := by
  refine ⟨hT, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.inv₀ (continuousOn_const.sub (hu.continuousOn.mono Ico_subset_Ici_self)) ?_
    intro t ht
    exact sub_ne_zero.mpr (hlt t ht).ne'
  · intro t ht
    exact invTransform_pos (hlt t ht)
  · intro t ht
    dsimp only
    rw [invTransform_def, hu.eq_linear ht]
  · intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have ht_mem : t ∈ Ico 0 T := ⟨ht_pos.le, ht.2⟩
    have htm1_mem : t - 1 ∈ Ico 0 T := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
    have hu_t : u t < 1 := hlt t ht_mem
    have hu_tm1 : u (t - 1) < 1 := hlt (t - 1) htm1_mem
    have hd := hasDerivAt_invTransform (hu.hasDerivAt_of_gt ht.1) hu_t.ne
    refine hd.congr_deriv ?_
    dsimp only
    have h1 : 0 ≤ 1 - u (t - 1) := sub_nonneg.mpr hu_tm1.le
    rw [abs_of_nonneg h1, invTransform_def, invTransform_def, Real.inv_rpow h1]
    have hne1 : 1 - u t ≠ 0 := sub_ne_zero.mpr hu_t.ne'
    have hne2 : (1 - u (t - 1)) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hu_tm1) β).ne'
    field_simp [hne1, hne2]

/-- If $u(t) < 1$ for all $t \ge 0$, then $z = (1 - u)^{-1}$ is a global solution of
\eqref{sys_inverse} on $[0, \infty)$. -/
theorem isGlobalBlowupDdeSol_of_isNondimSol {β w₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsNondimSol β w₀ u) (hlt : ∀ t ≥ 0, u t < 1) :
    IsGlobalBlowupDdeSol β w₀ (fun t ↦ invTransform (u t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.inv₀ (continuousOn_const.sub hu.continuousOn) ?_
    intro t ht
    exact sub_ne_zero.mpr (hlt t ht).ne'
  · intro t ht
    exact invTransform_pos (hlt t ht)
  · intro t ht
    dsimp only
    rw [invTransform_def, hu.eq_linear ht]
  · intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hu_t : u t < 1 := hlt t ht_pos.le
    have hu_tm1 : u (t - 1) < 1 := hlt (t - 1) (sub_nonneg.mpr ht.le)
    have hd := hasDerivAt_invTransform (hu.hasDerivAt_of_gt ht) hu_t.ne
    refine hd.congr_deriv ?_
    dsimp only
    have h1 : 0 ≤ 1 - u (t - 1) := sub_nonneg.mpr hu_tm1.le
    rw [abs_of_nonneg h1, invTransform_def, invTransform_def, Real.inv_rpow h1]
    have hne1 : 1 - u t ≠ 0 := sub_ne_zero.mpr hu_t.ne'
    have hne2 : (1 - u (t - 1)) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hu_tm1) β).ne'
    field_simp [hne1, hne2]

/-- Uniqueness for local solutions of \eqref{sys_inverse}: any positive classical solution on
$[0, T)$ agrees identically with `blowupSol β w₀` on $[0, T)$. -/
theorem isBlowupDdeSol_eqOn {β w₀ T : ℝ} {z : ℝ → ℝ} (hβ : 0 < β)
    (hz : IsBlowupDdeSol β w₀ T z) :
    EqOn z (blowupSol β w₀) (Ico 0 T) := by
  let u : ℝ → ℝ := fun t ↦ uninvTransform (z t)
  have hu_sol : IsNondimSol β w₀ (nondimSol β w₀) := isNondimSol_nondimSol hβ
  have hstep : ∀ k : ℕ, ∀ t ∈ Ico 0 T, t ≤ ((k + 1 : ℕ) : ℝ) → u t = nondimSol β w₀ t := by
    intro k
    induction k with
    | zero =>
      intro t ht htk
      have ht1 : t ≤ 1 := by simpa using htk
      have hzt_pos : 0 < z t := hz.2.2.1 t ht
      have hzt_eq : z t = (1 - w₀ * t)⁻¹ := hz.2.2.2.1 t ⟨ht.1, ht1⟩
      have hne : 1 - w₀ * t ≠ 0 := by
        intro h0
        rw [h0, inv_zero] at hzt_eq
        linarith
      dsimp [u]
      rw [uninvTransform_def, hzt_eq, nondimSol_eq_linear β w₀ ht1]
      field_simp [hne]
      ring
    | succ k ih =>
      set a : ℝ := ((k + 1 : ℕ) : ℝ)
      have ha1 : (1 : ℝ) ≤ a := by simp [a]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      intro t ht htk
      rcases le_or_gt t a with hta | hta
      · exact ih t ht hta
      · have ha_mem : a ∈ Ico 0 T := ⟨ha0, hta.trans ht.2⟩
        have ha_eq : u a = nondimSol β w₀ a := ih a ha_mem le_rfl
        have hsub_Ico : Icc a t ⊆ Ico 0 T := Icc_subset_Ico ha0 ht.2
        have hu_cont : ContinuousOn u (Ico 0 T) :=
          continuousOn_const.sub (hz.2.1.inv₀ fun s hs ↦ (hz.2.2.1 s hs).ne')
        have hcont : ContinuousOn (fun s ↦ u s - nondimSol β w₀ s) (Icc a t) :=
          (hu_cont.mono hsub_Ico).sub (hu_sol.continuousOn.mono fun s hs ↦ ha0.trans hs.1)
        have hdiff : ∀ s ∈ Ioo a t, HasDerivAt (fun r ↦ u r - nondimSol β w₀ r) 0 s := by
          intro s hs
          have hs1 : 1 < s := ha1.trans_lt hs.1
          have hsT : s < T := hs.2.trans ht.2
          have hs_mem : s ∈ Ico 0 T := ⟨zero_le_one.trans hs1.le, hsT⟩
          have hzs_ne : z s ≠ 0 := (hz.2.2.1 s hs_mem).ne'
          have hdu := hasDerivAt_uninvTransform (hz.2.2.2.2 s ⟨hs1, hsT⟩) hzs_ne
          have hsm1_mem : s - 1 ∈ Ico 0 T := ⟨sub_nonneg.mpr hs1.le, by linarith⟩
          have hsm1_le : s - 1 ≤ a := by
            have hsucc : ((k + 1 + 1 : ℕ) : ℝ) = a + 1 := by
              dsimp [a]
              push_cast
              ring
            linarith [hs.2, htk]
          have hsm1_eq : u (s - 1) = nondimSol β w₀ (s - 1) := ih (s - 1) hsm1_mem hsm1_le
          have hzsm1_pos : 0 < z (s - 1) := hz.2.2.1 (s - 1) hsm1_mem
          have h1_sub : 1 - nondimSol β w₀ (s - 1) = (z (s - 1))⁻¹ := by
            rw [← hsm1_eq]
            dsimp [u]
            rw [uninvTransform_def]
            ring
          have hdn := hu_sol.hasDerivAt_of_gt hs1
          have hderiv_eq :
              w₀ * (z s) ^ 2 / (z (s - 1)) ^ β / (z s) ^ 2 =
                w₀ * |1 - nondimSol β w₀ (s - 1)| ^ β := by
            rw [h1_sub, abs_of_pos (inv_pos.mpr hzsm1_pos), Real.inv_rpow hzsm1_pos.le]
            have hzsm1_rpow_ne : (z (s - 1)) ^ β ≠ 0 :=
              (Real.rpow_pos_of_pos hzsm1_pos β).ne'
            field_simp [hzs_ne, hzsm1_rpow_ne]
          exact (hdu.sub hdn).congr_deriv (sub_eq_zero.mpr hderiv_eq)
        rcases exists_hasDerivAt_eq_slope (fun r ↦ u r - nondimSol β w₀ r) (fun _ ↦ 0)
          hta hcont hdiff with ⟨_, _, hc⟩
        have hsub0 : u t - nondimSol β w₀ t - (u a - nondimSol β w₀ a) = 0 := by
          have hmul := (div_eq_iff (sub_ne_zero.mpr hta.ne')).mp hc.symm
          linarith
        linarith [ha_eq]
  intro t ht
  set k : ℕ := ⌊t⌋₊
  have htk : t ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one t).le
  have hu_eq : u t = nondimSol β w₀ t := hstep k t ht htk
  rw [blowupSol, ← hu_eq]
  exact (invTransform_uninvTransform (hz.2.2.1 t ht).ne').symm

/-- Uniqueness for global solutions of \eqref{sys_inverse}: any positive global solution on
$[0, \infty)$ agrees identically with `blowupSol β w₀` on $[0, \infty)$. -/
theorem isGlobalBlowupDdeSol_eqOn {β w₀ : ℝ} {z : ℝ → ℝ} (hβ : 0 < β)
    (hz : IsGlobalBlowupDdeSol β w₀ z) :
    EqOn z (blowupSol β w₀) (Ici 0) := by
  intro t ht
  set T : ℝ := max 2 (t + 1)
  have hT1 : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left 2 (t + 1))
  have htT : t ∈ Ico 0 T := ⟨ht, lt_of_lt_of_le (lt_add_one t) (le_max_right 2 (t + 1))⟩
  have hloc : IsBlowupDdeSol β w₀ T z :=
    ⟨hT1, hz.1.mono Ico_subset_Ici_self, fun s hs ↦ hz.2.1 s hs.1, hz.2.2.1,
      fun s hs ↦ hz.2.2.2 s hs.1⟩
  exact isBlowupDdeSol_eqOn hβ hloc htT

/-- **Theorem 5.1** (`\label{th:blowup}`, `\eqref{lim:finite}`): Suppose $h \in C^0((0, \infty))$
satisfies $h(s) > 0$ for $s > 0$, $a + 1 < t_*$, and $z \in C^0([a, t_*)) \cap C^1([a + 1, t_*))$
satisfies $z(t) > 0$ and $z'(t) = z(t)^2 h(z(t - 1))$ on $[a + 1, t_*)$. If $z(t) \to \infty$ as
$t \to t_*^-$, then
$$z(t) = \frac{c}{t_* - t} + o\left(\frac{1}{t_* - t}\right) \quad \text{as } t \to t_*^-,$$
where $c := h(z(t_* - 1))^{-1} > 0$. -/
theorem blowup_asymptotics {h z : ℝ → ℝ} {a tStar : ℝ}
    (hh_cont : ContinuousOn h (Ioi 0)) (hh_pos : ∀ s > 0, 0 < h s)
    (ha : a + 1 < tStar)
    (hz_cont : ContinuousOn z (Ico a tStar))
    (hz_pos : ∀ t ∈ Ico a tStar, 0 < z t)
    (hz_deriv : ∀ t ∈ Ico (a + 1) tStar,
      HasDerivWithinAt z ((z t) ^ 2 * h (z (t - 1))) (Ico (a + 1) tStar) t)
    (hz_blowup : Tendsto z (nhdsWithin tStar (Iio tStar)) atTop) :
    let c := (h (z (tStar - 1)))⁻¹
    0 < c ∧
      Tendsto (fun t ↦ (tStar - t) * z t) (nhdsWithin tStar (Iio tStar)) (nhds c) ∧
      (fun t ↦ z t - c / (tStar - t)) =o[nhdsWithin tStar (Iio tStar)]
        (fun t ↦ 1 / (tStar - t)) := by
  have htm1_mem : tStar - 1 ∈ Ioo a tStar := ⟨by linarith, by linarith⟩
  have hztm1_pos : 0 < z (tStar - 1) := hz_pos (tStar - 1) ⟨htm1_mem.1.le, htm1_mem.2⟩
  have hc_pos : 0 < (h (z (tStar - 1)))⁻¹ := inv_pos.mpr (hh_pos _ hztm1_pos)
  -- Step 1: Define y(t) = -1/z(t) on [a, t*) and y(t*) = 0; show y ∈ C⁰([a, t*]).
  set y : ℝ → ℝ := fun t ↦ if t = tStar then 0 else -(z t)⁻¹
  have hy_Ico : ∀ t ∈ Ico a tStar, y t = -(z t)⁻¹ := fun t ht ↦ ite_eq_right ht.2.ne
  have hy_at : y tStar = 0 := ite_eq_left rfl
  have hy_tendsto_zero : Tendsto y (nhdsWithin tStar (Iio tStar)) (nhds 0) := by
    have h1 : Tendsto (fun t ↦ -(z t)⁻¹) (nhdsWithin tStar (Iio tStar)) (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hz_blowup).neg
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (ne_of_lt ht)).symm
  have hy_cont : ContinuousOn y (Icc a tStar) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [ContinuousWithinAt, hy_at]
      have hnhds : nhdsWithin t (Icc a t) ≤ nhdsWithin t (Iio t) ⊔ pure t := by
        intro s hs
        rcases mem_sup.mp hs with ⟨hs1, hs2⟩
        rw [mem_nhdsWithin] at hs1 ⊢
        rcases hs1 with ⟨U, hU_open, htU, hU_sub⟩
        refine ⟨U, hU_open, htU, ?_⟩
        intro x hx
        rcases eq_or_lt_of_le hx.2.2 with rfl | hx_lt
        · exact mem_pure.mp hs2
        · exact hU_sub ⟨hx.1, hx_lt⟩
      have hsup : Tendsto y (nhdsWithin t (Iio t) ⊔ pure t) (nhds 0) :=
        tendsto_sup.mpr ⟨hy_tendsto_zero, hy_at ▸ tendsto_pure_nhds y t⟩
      exact hsup.mono_left hnhds
    · have hopen : Ico a tStar ∈ nhdsWithin t (Icc a tStar) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio tStar, isOpen_Iio, ht_lt, fun x hx ↦ ⟨hx.2.1, hx.1⟩⟩
      have hc_on : ContinuousWithinAt (fun s ↦ -(z s)⁻¹) (Ico a tStar) t := by
        refine ((hz_cont t ⟨ht.1, ht_lt⟩).inv₀ (hz_pos t ⟨ht.1, ht_lt⟩).ne').neg
      have hc_y : ContinuousWithinAt y (Ico a tStar) t :=
        hc_on.congr (fun s hs ↦ hy_Ico s hs) (hy_Ico t ⟨ht.1, ht_lt⟩)
      exact hc_y.mono_of_mem_nhdsWithin hopen
  -- Step 2: Differentiate y on (a + 1, t*).
  have hy_deriv : ∀ t ∈ Ioo (a + 1) tStar, HasDerivAt y (h (z (t - 1))) t := by
    intro t ht
    have ht_mem : t ∈ Ico a tStar := ⟨by linarith [ht.1], ht.2⟩
    have hzt_ne : z t ≠ 0 := (hz_pos t ht_mem).ne'
    have hzd : HasDerivAt z ((z t) ^ 2 * h (z (t - 1))) t :=
      (hz_deriv t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
    have hinv0 : HasDerivAt (fun s ↦ -(z s)⁻¹)
        (-(-((z t) ^ 2 * h (z (t - 1))) / z t ^ 2)) t :=
      (hzd.inv hzt_ne).neg
    have hinv : HasDerivAt (fun s ↦ -(z s)⁻¹) (h (z (t - 1))) t := by
      refine hinv0.congr_deriv ?_
      field_simp [hzt_ne]
    refine hinv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hy_Ico s ⟨by linarith [hs.1], hs.2⟩
  -- Step 3: Continuity of t ↦ h(z(t - 1)) as t → t*⁻.
  have hz_cont_tm1 : ContinuousAt z (tStar - 1) :=
    (hz_cont (tStar - 1) ⟨htm1_mem.1.le, htm1_mem.2⟩).continuousAt
      (Ico_mem_nhds htm1_mem.1 htm1_mem.2)
  have hh_cont_ztm1 : ContinuousAt h (z (tStar - 1)) :=
    (hh_cont (z (tStar - 1)) hztm1_pos).continuousAt (Ioi_mem_nhds hztm1_pos)
  have hlim_rhs : Tendsto (fun t ↦ h (z (t - 1)))
      (nhdsWithin tStar (Iio tStar)) (nhds (h (z (tStar - 1)))) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - 1) (nhdsWithin tStar (Iio tStar)) (nhds (tStar - 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.sub continuousAt_const)
    exact hh_cont_ztm1.tendsto.comp (hz_cont_tm1.tendsto.comp hsub)
  -- Step 4: Mean value theorem gives left-derivative of y at t* equal to h(z(t* - 1)).
  have hy_left_deriv : Tendsto (fun t ↦ (y tStar - y t) / (tStar - t))
      (nhdsWithin tStar (Iio tStar)) (nhds (h (z (tStar - 1)))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp hlim_rhs ε hε with ⟨δ₁, hδ₁, hbound⟩
    refine ⟨min δ₁ (tStar - (a + 1)), lt_min hδ₁ (sub_pos.mpr ha), ?_⟩
    intro t ht_lt ht_dist
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub] at ht_dist
    have ht_gt_a1 : a + 1 < t := by
      have : tStar - t < tStar - (a + 1) := lt_of_lt_of_le ht_dist (min_le_right _ _)
      linarith
    have hsub_Icc : Icc t tStar ⊆ Icc a tStar :=
      Icc_subset_Icc (by linarith) le_rfl
    have hy_diff_Ioo : ∀ s ∈ Ioo t tStar, HasDerivAt y (h (z (s - 1))) s := fun s hs ↦
      hy_deriv s ⟨ht_gt_a1.trans hs.1, hs.2⟩
    rcases exists_hasDerivAt_eq_slope y (fun s ↦ h (z (s - 1))) ht_lt
      (hy_cont.mono hsub_Icc) hy_diff_Ioo with ⟨ξ, hξ, hslope⟩
    rw [← hslope]
    refine hbound hξ.2 ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
    exact (sub_lt_sub_left hξ.1 tStar).trans (lt_of_lt_of_le ht_dist (min_le_left _ _))
  -- Step 5: Invert (y(t*) - y(t)) / (t* - t) = 1 / ((t* - t) z(t)) to conclude.
  have hprod : Tendsto (fun t ↦ (tStar - t) * z t)
      (nhdsWithin tStar (Iio tStar)) (nhds (h (z (tStar - 1)))⁻¹) := by
    have hinv := hy_left_deriv.inv₀ (hh_pos _ hztm1_pos).ne'
    refine hinv.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ha),
      self_mem_nhdsWithin] with t hta htT
    have ht_mem : t ∈ Ico a tStar := ⟨by linarith, htT⟩
    have hzt_ne : z t ≠ 0 := (hz_pos t ht_mem).ne'
    have hsub_ne : tStar - t ≠ 0 := sub_ne_zero.mpr htT.ne'
    rw [hy_at, hy_Ico t ht_mem]
    field_simp [hzt_ne, hsub_ne]
    ring
  refine ⟨hc_pos, hprod, ?_⟩
  -- Step 6: Little-o asymptotic expansion \eqref{lim:finite}.
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hdiff_zero : Tendsto (fun t ↦ ‖(tStar - t) * z t - (h (z (tStar - 1)))⁻¹‖)
      (nhdsWithin tStar (Iio tStar)) (nhds 0) := by
    simpa using (hprod.sub_const (h (z (tStar - 1)))⁻¹).norm
  have hev : ∀ᶠ t in nhdsWithin tStar (Iio tStar),
      ‖(tStar - t) * z t - (h (z (tStar - 1)))⁻¹‖ < ε :=
    hdiff_zero.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht_norm htT
  have hne : tStar - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt htT)
  have hident : z t - (h (z (tStar - 1)))⁻¹ / (tStar - t) =
      ((tStar - t) * z t - (h (z (tStar - 1)))⁻¹) * (1 / (tStar - t)) := by
    field_simp [hne]
  rw [hident, norm_mul]
  exact mul_le_mul_of_nonneg_right ht_norm.le (norm_nonneg _)

/-- **Remark 5.2**: Specializing Theorem 5.1 to $h(s) = w_0 s^{-\beta}$ ($w_0 > 0$), for $t$
sufficiently close to $t_*^-$, $u(t) := 1 - z(t)^{-1}$ lies in $(0, 1)$ and satisfies the
delayed differential equation \eqref{eq:delay}: $u'(t) = w_0 (1 - u(t - 1))^\beta$. -/
theorem blowup_to_nondim_near_blowup {z : ℝ → ℝ} {w₀ β a tStar : ℝ}
    (ha : a + 1 < tStar)
    (hz_pos : ∀ t ∈ Ico a tStar, 0 < z t)
    (hz_deriv : ∀ t ∈ Ico (a + 1) tStar,
      HasDerivWithinAt z ((z t) ^ 2 * (w₀ * (z (t - 1)) ^ (-β))) (Ico (a + 1) tStar) t)
    (hz_blowup : Tendsto z (nhdsWithin tStar (Iio tStar)) atTop) :
    ∃ ε > 0, a + 1 ≤ tStar - ε ∧
      ∀ t ∈ Ioo (tStar - ε) tStar,
        uninvTransform (z t) ∈ Ioo 0 1 ∧
          HasDerivAt (fun s ↦ uninvTransform (z s))
            (w₀ * (1 - uninvTransform (z (t - 1))) ^ β) t := by
  have h_one : Tendsto (fun t ↦ (z t)⁻¹) (nhdsWithin tStar (Iio tStar)) (nhds 0) :=
    tendsto_inv_atTop_zero.comp hz_blowup
  have hev : ∀ᶠ t in nhdsWithin tStar (Iio tStar), (z t)⁻¹ < 1 :=
    h_one.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hbound⟩
  refine ⟨min (δ / 2) (tStar - (a + 1)), lt_min (half_pos hδ) (sub_pos.mpr ha),
    by linarith [min_le_right (δ / 2) (tStar - (a + 1))], ?_⟩
  intro t ht
  have ht_gt_a1 : a + 1 < t := by
    have : tStar - (tStar - (a + 1)) ≤ tStar - min (δ / 2) (tStar - (a + 1)) :=
      sub_le_sub_left (min_le_right _ _) tStar
    linarith [ht.1]
  have ht_mem : t ∈ Ico a tStar := ⟨by linarith, ht.2⟩
  have htm1_mem : t - 1 ∈ Ico a tStar := ⟨by linarith, by linarith [ht.2]⟩
  have hzt_pos : 0 < z t := hz_pos t ht_mem
  have hztm1_pos : 0 < z (t - 1) := hz_pos (t - 1) htm1_mem
  have hdist : dist t tStar < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : tStar - t < δ / 2 := by
      have : tStar - min (δ / 2) (tStar - (a + 1)) < t := ht.1
      have : tStar - t < min (δ / 2) (tStar - (a + 1)) := by linarith
      exact lt_of_lt_of_le this (min_le_left _ _)
    linarith
  have hinv_lt : (z t)⁻¹ < 1 := hbound hdist ht.2
  refine ⟨⟨sub_pos.mpr hinv_lt, uninvTransform_lt_one hzt_pos⟩, ?_⟩
  have hzd : HasDerivAt z ((z t) ^ 2 * (w₀ * (z (t - 1)) ^ (-β))) t :=
    (hz_deriv t ⟨ht_gt_a1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht_gt_a1 ht.2)
  refine (hasDerivAt_uninvTransform hzd hzt_pos.ne').congr_deriv ?_
  rw [uninvTransform_def]
  have hsub : 1 - (1 - (z (t - 1))⁻¹) = (z (t - 1))⁻¹ := by ring
  rw [hsub, Real.inv_rpow hztm1_pos.le, ← Real.rpow_neg hztm1_pos.le]
  field_simp [hzt_pos.ne']

/-- **Proposition 5.3**: Assume Conjecture 3.3 (`hConj`) and $\beta \ge 1$,
with threshold $g(\beta) = \text{thresholdVel } hConj\ h\beta$. Then $z(t; \beta, w_0) :=
(1 - u(t; \beta, w_0))^{-1}$ satisfies:
1. For $w_0 \in (g(\beta), 1)$, there exists a blow-up time $T_* > 1$ such that
   $z(\cdot; \beta, w_0)$ solves \eqref{sys_inverse} on $[0, T_*)$, diverges to $+\infty$ as
   $t \to T_*^-$, and admits the asymptotic expansion \eqref{lim:finite} as $t \to T_*^-$.
2. For $w_0 \in (0, g(\beta)]$, $z(\cdot; \beta, w_0)$ is a global solution of \eqref{sys_inverse}
   on $[0, \infty)$ with $z(t; \beta, w_0) \to +\infty$ as $t \to +\infty$.
3. Comparison in $w_0$ holds on the common existence domain $\{t > 0 \mid u(t; \beta, \tilde{w}_0)
   < 1\}$ (which is all of $(0, \infty)$ when $\tilde{w}_0 \le g(\beta)$), and comparison along
   the threshold $z(t; \beta, g(\beta)) < z(t; \tilde{\beta}, g(\tilde{\beta}))$ holds for all
   $t > 0$ whenever $1 \le \beta < \tilde{\beta}$. -/
theorem blowup_dichotomy_of_conjecture (hConj : OvershootThresholdConjecture) :
    (∀ {β w₀ : ℝ} (hβ : 1 ≤ β), w₀ ∈ Ioo (thresholdVel hConj hβ) 1 →
      ∃ TStar > 1,
        nondimSol β w₀ TStar = 1 ∧
          IsBlowupDdeSol β w₀ TStar (blowupSol β w₀) ∧
          Tendsto (blowupSol β w₀) (nhdsWithin TStar (Iio TStar)) atTop ∧
          let c := (w₀ * (blowupSol β w₀ (TStar - 1)) ^ (-β))⁻¹
          0 < c ∧
            (fun t ↦ blowupSol β w₀ t - c / (TStar - t)) =o[nhdsWithin TStar (Iio TStar)]
              (fun t ↦ 1 / (TStar - t))) ∧
    (∀ {β w₀ : ℝ} (hβ : 1 ≤ β), w₀ ∈ Ioc 0 (thresholdVel hConj hβ) →
      IsGlobalBlowupDdeSol β w₀ (blowupSol β w₀) ∧
        Tendsto (blowupSol β w₀) atTop atTop) ∧
    (∀ {β w₀ w₁ : ℝ}, 1 ≤ β → 0 < w₀ → w₀ < w₁ → w₁ < 1 →
      ∀ t > 0, nondimSol β w₁ t < 1 → blowupSol β w₀ t < blowupSol β w₁ t) ∧
    (∀ {β β₁ : ℝ} (hβ : 1 ≤ β) (hβ₁ : 1 ≤ β₁), β < β₁ →
      ∀ t > 0,
        blowupSol β (thresholdVel hConj hβ) t <
          blowupSol β₁ (thresholdVel hConj hβ₁) t) := by
  have hConj' := hConj
  rw [overshootThresholdConjecture_iff] at hConj'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (i): Finite-time blow-up for w₀ ∈ (g(β), 1)
    intro β w₀ hβ hw₀
    have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
    have hg_pos : 0 < thresholdVel hConj hβ := (thresholdVel_mem_Ioo hConj hβ).1
    have hw₀_pos : 0 < w₀ := hg_pos.trans hw₀.1
    have hspec := thresholdVel_spec hConj hβ
    rw [isOvershootThreshold_iff] at hspec
    rcases hspec.2.1 w₀ hw₀ with ⟨TStar, _, hlt_T, hat_T, _⟩
    have hT_gt_one : 1 < TStar := by
      by_contra hle
      push Not at hle
      have hlin := nondimSol_eq_linear β w₀ hle
      have : w₀ * TStar ≤ w₀ * 1 := mul_le_mul_of_nonneg_left hle hw₀_pos.le
      linarith [hw₀.2]
    have hsol : IsBlowupDdeSol β w₀ TStar (blowupSol β w₀) :=
      isBlowupDdeSol_of_isNondimSol hT_gt_one (isNondimSol_nondimSol hβ_pos) hlt_T
    have hu_cont : ContinuousAt (nondimSol β w₀) TStar :=
      (isNondimSol_nondimSol hβ_pos).continuousOn.continuousAt
        (Ici_mem_nhds (zero_lt_one.trans hT_gt_one))
    have hden_tendsto : Tendsto (fun t ↦ 1 - nondimSol β w₀ t)
        (nhdsWithin TStar (Iio TStar)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t ↦ 1 - nondimSol β w₀ t) (nhds TStar) (nhds 0) := by
          have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hu_cont.tendsto
          simpa [hat_T] using hsub
        exact tendsto_nhdsWithin_of_tendsto_nhds h0
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (Ioi_mem_nhds (zero_lt_one.trans hT_gt_one)), self_mem_nhdsWithin] with t ht0 htT
        exact sub_pos.mpr (hlt_T t ⟨ht0.le, htT⟩)
    have hzblow : Tendsto (blowupSol β w₀) (nhdsWithin TStar (Iio TStar)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_tendsto
    let hfn : ℝ → ℝ := fun s ↦ w₀ * s ^ (-β)
    have hh_cont : ContinuousOn hfn (Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.ne')
    have hh_pos : ∀ s > 0, 0 < hfn s := fun s hs ↦
      mul_pos hw₀_pos (Real.rpow_pos_of_pos hs _)
    have hz_deriv_Ico : ∀ t ∈ Ico (1 : ℝ) TStar,
        HasDerivWithinAt (blowupSol β w₀)
          ((blowupSol β w₀ t) ^ 2 * hfn (blowupSol β w₀ (t - 1))) (Ico (1 : ℝ) TStar) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht1
      · -- At t = 1, right-derivative of z = (1 - u)⁻¹ agrees with w₀ * z(1)^2 / z(0)^β.
        have hu1_lt : nondimSol β w₀ 1 < 1 := hlt_T 1 ⟨zero_le_one, hT_gt_one⟩
        have hud1 : HasDerivWithinAt (nondimSol β w₀) w₀ (Ici 1) 1 := by
          have hd0 := (isNondimSol_nondimSol (w₀ := w₀) hβ_pos).hasDerivWithinAt_Ici zero_le_one
          rw [ite_eq_left le_rfl] at hd0
          exact hd0.mono (Ici_subset_Ici.mpr zero_le_one)
        have hsub1 : HasDerivWithinAt (fun s ↦ 1 - nondimSol β w₀ s) (-w₀) (Ici 1) 1 :=
          ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).sub hud1).congr_deriv (zero_sub w₀)
        have hinv1 := hsub1.inv (sub_ne_zero.mpr hu1_lt.ne')
        refine (hinv1.mono Ico_subset_Ici_self).congr_deriv ?_
        dsimp only [hfn]
        simp only [blowupSol_def]
        have h0_eq : nondimSol β w₀ 0 = 0 :=
          (isNondimSol_nondimSol (w₀ := w₀) hβ_pos).at_zero
        rw [sub_self, h0_eq]
        have hne : 1 - nondimSol β w₀ 1 ≠ 0 := sub_ne_zero.mpr hu1_lt.ne'
        simp only [sub_zero, inv_one, Real.one_rpow, mul_one]
        field_simp [hne]
      · refine ((hsol.2.2.2.2 t ⟨ht1, ht.2⟩).hasDerivWithinAt).congr_deriv ?_
        dsimp only [hfn]
        rw [Real.rpow_neg (hsol.2.2.1 (t - 1) ⟨sub_nonneg.mpr ht1.le, by linarith [ht.2]⟩).le]
        ring
    have hasymp := blowup_asymptotics hh_cont hh_pos (by linarith : (0 : ℝ) + 1 < TStar)
      hsol.2.1 hsol.2.2.1 (by simpa only [zero_add] using hz_deriv_Ico) hzblow
    exact ⟨TStar, hT_gt_one, hat_T, hsol, hzblow, hasymp.1, hasymp.2.2⟩
  · -- Part (ii): Global existence and divergence to +∞ for w₀ ∈ (0, g(β)]
    intro β w₀ hβ hw₀
    have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
    have hspec := thresholdVel_spec hConj hβ
    rw [isOvershootThreshold_iff] at hspec
    rcases hspec.2.2 w₀ hw₀ with ⟨hlt_all, htendsto_one⟩
    refine ⟨isGlobalBlowupDdeSol_of_isNondimSol (isNondimSol_nondimSol hβ_pos) hlt_all, ?_⟩
    have hden_tendsto : Tendsto (fun t ↦ 1 - nondimSol β w₀ t) atTop (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub htendsto_one
        simpa using hsub
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact sub_pos.mpr (hlt_all t ht)
    exact tendsto_inv_nhdsGT_zero.comp hden_tendsto
  · -- Part (iii-a): Monotonicity in w₀ on {t > 0 | u(t; β, w₁) < 1}
    intro β w₀ w₁ hβ hw₀ hwlt hw₁ t ht hu₁_lt
    have hu_lt : nondimSol β w₀ t < nondimSol β w₁ t :=
      hConj'.2.1 hβ hw₀ hwlt hw₁ t ht
    exact invTransform_strictMonoOn (hu_lt.trans hu₁_lt) hu₁_lt hu_lt
  · -- Part (iii-b): Monotonicity along the threshold g(β) for 1 ≤ β < β₁ and all t > 0
    intro β β₁ hβ hβ₁ hβlt t ht
    have hg₁_mem := thresholdVel_mem_Ioo hConj hβ₁
    have hspec₁ := thresholdVel_spec hConj hβ₁
    rw [isOvershootThreshold_iff] at hspec₁
    have hu₁_lt : nondimSol β₁ (thresholdVel hConj hβ₁) t < 1 :=
      (hspec₁.2.2 (thresholdVel hConj hβ₁) ⟨hg₁_mem.1, le_rfl⟩).1 t ht.le
    have hu_lt := hConj'.2.2 hβ hβlt (thresholdVel_spec hConj hβ)
      (thresholdVel_spec hConj hβ₁) t ht
    exact invTransform_strictMonoOn (hu_lt.trans hu₁_lt) hu₁_lt hu_lt

/-- **Erratum 1 counterexample (Section 4, line 485)**: In the second branch ($\ell > \ell_1$,
$\ell_1 \ge \ell - X$), the paper prints $\vmax |(\ell - X)/\ell|^\beta$ instead of
$\vmax |(\ell - X)/\ell_1|^\beta$. At the switching point $X = \ell - \ell_1$ with
$0 < \ell_1 < \ell$, $\vmax > 0$, and $\beta \ge 1$, the printed formula evaluates strictly below
$\vmax$, creating a spurious jump discontinuity, whereas \eqref{new_press} equals $\vmax$. -/
theorem erratum_sec4_branch_mismatch {l τ vmax G β : ℝ}
    (hτ : 0 < τ) (hvmax : 0 < vmax) (hG : 0 < G) (hβ : 1 ≤ β)
    (hl : thresholdStroke τ vmax G < l) :
    let l₁ := thresholdStroke τ vmax G
    vmax * |(l - (l - l₁)) / l| ^ β < vmax ∧
      constrainedPressVelocity l τ vmax G β (l - l₁) = vmax := by
  dsimp only
  have hl₁_pos : 0 < thresholdStroke τ vmax G := by
    rw [thresholdStroke_def]
    exact div_pos (mul_pos hτ hvmax) hG
  have hl_pos : 0 < l := hl₁_pos.trans hl
  refine ⟨?_, ?_⟩
  · have hsub : l - (l - thresholdStroke τ vmax G) = thresholdStroke τ vmax G := by ring
    rw [hsub, abs_of_pos (div_pos hl₁_pos hl_pos)]
    have hfrac_lt : thresholdStroke τ vmax G / l < 1 := (div_lt_one hl_pos).mpr hl
    have hrpow_lt : (thresholdStroke τ vmax G / l) ^ β < 1 :=
      Real.rpow_lt_one (div_nonneg hl₁_pos.le hl_pos.le) hfrac_lt (zero_lt_one.trans_le hβ)
    nlinarith
  · rw [constrainedPressVelocity_of_gt_thresholdStroke_of_le hτ hG hl (by linarith)]
    have hsub : l - (l - thresholdStroke τ vmax G) = thresholdStroke τ vmax G := by ring
    rw [hsub, div_self hl₁_pos.ne', abs_one, Real.one_rpow, mul_one]

/-- **Erratum 2 counterexample (Section 5, Proposition 5.3(iii))**: When $\tilde{w}_0 \in
(g(\beta), 1)$, $z(t; \beta, \tilde{w}_0)$ blows up at finite time $T_*(\beta, \tilde{w}_0)$;
for $t > T_*(\beta, \tilde{w}_0)$ one has $u(t; \beta, \tilde{w}_0) > 1$, so the algebraic
expression $(1 - u(t; \beta, \tilde{w}_0))^{-1}$ becomes strictly negative while
$z(t; \beta, w_0) > 0$ for $w_0 \in (0, g(\beta)]$. Thus Proposition 5.3(iii)'s comparison
$z(t; \beta, w_0) < z(t; \beta, \tilde{w}_0)$ holds on the common existence interval
$(0, T_*(\beta, \tilde{w}_0))$, not for all $t > 0$. -/
theorem erratum_prop53_blowup_domain_counterexample (hConj : OvershootThresholdConjecture)
    {β w₀ w₁ : ℝ} (hβ : 1 ≤ β)
    (hw₀ : w₀ ∈ Ioc 0 (thresholdVel hConj hβ))
    (hw₁ : w₁ ∈ Ioo (thresholdVel hConj hβ) 1) :
    ∃ TStar > 1, ∀ t > TStar,
      blowupSol β w₁ t < 0 ∧ 0 < blowupSol β w₀ t := by
  have hspec := thresholdVel_spec hConj hβ
  rw [isOvershootThreshold_iff] at hspec
  rcases hspec.2.1 w₁ hw₁ with ⟨TStar, _, _, hat_T, hgt_T⟩
  refine ⟨TStar, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hw₁_pos : 0 < w₁ := (thresholdVel_mem_Ioo hConj hβ).1.trans hw₁.1
    have hlin := nondimSol_eq_linear β w₁ hle
    have : w₁ * TStar ≤ w₁ * 1 := mul_le_mul_of_nonneg_left hle hw₁_pos.le
    linarith [hw₁.2]
  · intro t ht
    refine ⟨?_, ?_⟩
    · simp only [blowupSol_def]
      exact inv_lt_zero.mpr (sub_neg.mpr (hgt_T t ht))
    · have hu₀_lt : nondimSol β w₀ t < 1 :=
        (hspec.2.2 w₀ hw₀).1 t (by linarith)
      rw [blowupSol_def]
      exact invTransform_pos hu₀_lt

/-- Unconditional non-vacuity witness for Theorem 5.1 (`blowup_asymptotics`) and Remark 5.2
(`blowup_to_nondim_near_blowup`): for $\beta = 1$, $w_0 = 3/4$, and $h(s) = (3/4) s^{-1}$,
`blowupSol 1 (3/4)` satisfies all hypotheses on $[0, t_*)$ for the crossing time
$t_* \in (1, 2)$ from `exists_nondimSol_crossing_beta_one`. -/
theorem nonvacuity_blowup_asymptotics_and_remark52 :
    let h : ℝ → ℝ := fun s ↦ (3 / 4 : ℝ) * s ^ (-(1 : ℝ))
    let z : ℝ → ℝ := blowupSol 1 (3 / 4)
    ∃ tStar ∈ Ioo (1 : ℝ) 2,
      ContinuousOn h (Ioi 0) ∧
      (∀ s > 0, 0 < h s) ∧
      (0 : ℝ) + 1 < tStar ∧
      ContinuousOn z (Ico 0 tStar) ∧
      (∀ t ∈ Ico (0 : ℝ) tStar, 0 < z t) ∧
      (∀ t ∈ Ico ((0 : ℝ) + 1) tStar,
        HasDerivWithinAt z ((z t) ^ 2 * h (z (t - 1))) (Ico ((0 : ℝ) + 1) tStar) t) ∧
      Tendsto z (nhdsWithin tStar (Iio tStar)) atTop := by
  dsimp only
  obtain ⟨tStar, htStar_ioo, hat_T, _, hlt_T, _⟩ := exists_nondimSol_crossing_beta_one
  have hT_gt_one : 1 < tStar := htStar_ioo.1
  have hβ_pos : (0 : ℝ) < 1 := one_pos
  have hw₀_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have hsol : IsBlowupDdeSol 1 (3 / 4) tStar (blowupSol 1 (3 / 4)) :=
    isBlowupDdeSol_of_isNondimSol hT_gt_one (isNondimSol_nondimSol hβ_pos) hlt_T
  refine ⟨tStar, htStar_ioo, ?_, ?_, by linarith, hsol.2.1, hsol.2.2.1, ?_, ?_⟩
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.ne')
  · exact fun s hs ↦ mul_pos hw₀_pos (Real.rpow_pos_of_pos hs _)
  · rw [zero_add]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · have hu1_lt : nondimSol 1 (3 / 4) 1 < 1 := hlt_T 1 ⟨zero_le_one, hT_gt_one⟩
      have hud1 : HasDerivWithinAt (nondimSol 1 (3 / 4)) (3 / 4) (Ici 1) 1 := by
        have hd0 :=
          (isNondimSol_nondimSol (w₀ := (3 / 4 : ℝ)) hβ_pos).hasDerivWithinAt_Ici zero_le_one
        rw [ite_eq_left le_rfl] at hd0
        exact hd0.mono (Ici_subset_Ici.mpr zero_le_one)
      have hsub1 : HasDerivWithinAt (fun s ↦ 1 - nondimSol 1 (3 / 4) s)
          (-(3 / 4 : ℝ)) (Ici 1) 1 :=
        ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).sub hud1).congr_deriv
          (zero_sub (3 / 4 : ℝ))
      have hinv1 := hsub1.inv (sub_ne_zero.mpr hu1_lt.ne')
      refine (hinv1.mono Ico_subset_Ici_self).congr_deriv ?_
      simp only [blowupSol_def]
      have h0_eq : nondimSol 1 (3 / 4) 0 = 0 :=
        (isNondimSol_nondimSol (w₀ := (3 / 4 : ℝ)) hβ_pos).at_zero
      rw [sub_self, h0_eq]
      have hne : 1 - nondimSol 1 (3 / 4) 1 ≠ 0 := sub_ne_zero.mpr hu1_lt.ne'
      simp only [sub_zero, inv_one, Real.one_rpow, mul_one]
      field_simp [hne]
    · refine ((hsol.2.2.2.2 t ⟨ht1, ht.2⟩).hasDerivWithinAt).congr_deriv ?_
      rw [Real.rpow_neg
        (hsol.2.2.1 (t - 1) ⟨sub_nonneg.mpr ht1.le, by linarith [ht.2]⟩).le]
      ring
  · have hu_cont : ContinuousAt (nondimSol 1 (3 / 4)) tStar :=
      (isNondimSol_nondimSol hβ_pos).continuousOn.continuousAt
        (Ici_mem_nhds (zero_lt_one.trans hT_gt_one))
    have hden_tendsto : Tendsto (fun t ↦ 1 - nondimSol 1 (3 / 4) t)
        (nhdsWithin tStar (Iio tStar)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t ↦ 1 - nondimSol 1 (3 / 4) t) (nhds tStar) (nhds 0) := by
          have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hu_cont.tendsto
          simpa [hat_T] using hsub
        exact tendsto_nhdsWithin_of_tendsto_nhds h0
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (Ioi_mem_nhds (zero_lt_one.trans hT_gt_one)), self_mem_nhdsWithin] with t ht0 htT
        exact sub_pos.mpr (hlt_T t ⟨ht0.le, htT⟩)
    exact tendsto_inv_nhdsGT_zero.comp hden_tendsto

/-- Concrete parameter witness for Erratum 1 (`erratum_sec4_branch_mismatch`): $\tau = 40$,
$\vmax = 10$, $G = 1/2$, $\ell = 1000 > \ell_1 = 800$, $\beta = 2$. -/
theorem erratum_sec4_branch_mismatch_witness :
    let l₁ := thresholdStroke 40 10 (1 / 2)
    10 * |(1000 - (1000 - l₁)) / 1000| ^ (2 : ℝ) < 10 ∧
      constrainedPressVelocity 1000 40 10 (1 / 2) 2 (1000 - l₁) = 10 := by
  refine erratum_sec4_branch_mismatch
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [thresholdStroke_def]

/-- Unconditional (conjecture-free) counterexample for Erratum 2 (Proposition 5.3(iii)):
for $\beta = 1$, $w_0 = 1/4 < 3/4 = \tilde{w}_0 < 1$, at $t = 2$ one has
`blowupSol 1 (3/4) 2 < 0 < blowupSol 1 (1/4) 2`, and no global positive solution of
\eqref{sys_inverse} exists for $\beta = 1, \tilde{w}_0 = 3/4$. -/
theorem erratum_prop53_unconditional_counterexample :
    blowupSol 1 (3 / 4) 2 < 0 ∧
      0 < blowupSol 1 (1 / 4) 2 ∧
      ¬ ∃ z, IsGlobalBlowupDdeSol 1 (3 / 4) z := by
  have h1 : blowupSol 1 (3 / 4) 2 < 0 := by
    rw [blowupSol_def, nondimSol_beta_one_three_quarters_at_two]
    norm_num
  have h2 : 0 < blowupSol 1 (1 / 4) 2 := by
    rw [blowupSol_def, nondimSol_beta_one_one_quarter_at_two]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rintro ⟨z, hz⟩
  have hz_pos : 0 < z 2 := hz.2.1 2 (by norm_num)
  have hz_eq : z 2 = blowupSol 1 (3 / 4) 2 :=
    isGlobalBlowupDdeSol_eqOn one_pos hz (by norm_num)
  linarith

end Papers.arxiv_2508_07268
