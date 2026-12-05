module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Support
public import Papers.arxiv_2510_17806.SoninKernels

import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Kicked General Fractional Equations and Distributional Solvability

Formalizes continuous-time kicked general fractional differential and integral equations from
Section 3 ("To General Fractional Dynamics") of Vasily E. Tarasov, *General Fractional Dynamics*,
arXiv:2510.17806v1, under standard Lean axioms: affine Lebesgue scaling and Dirac comb kick
forcing; $L^1(0, s)$ Laplace convolution closure, associativity, Sonin injectivity, and 1D du
Bois-Reymond constancy; genuine distributional uniqueness on sharp inter-kick intervals; and
unconditional causal solvability plus counterexamples refuting the unshifted bound $t < (n + 1) T$.

## Main declarations
- `Papers.«arxiv-2510.17806».openIoo`, `Papers.«arxiv-2510.17806».kickTime`,
  `Papers.«arxiv-2510.17806».kickedImpulseDist`, `Papers.«arxiv-2510.17806».kickedKernelSum`.
- `Papers.«arxiv-2510.17806».IntegrableOn.laplaceConv_Ioo`,
  `Papers.«arxiv-2510.17806».laplaceConv_assoc_ae_Ioo`,
  `Papers.«arxiv-2510.17806».IsSoninPair.ae_eq_zero_of_laplaceConv_ae_eq_zero`,
  `Papers.«arxiv-2510.17806».ae_eq_zero_of_lineDerivOp_ofFun_eq_zero`.
- `Papers.«arxiv-2510.17806».kickedCaputo_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedRL_eq_solution`,
  `Papers.«arxiv-2510.17806».kickedGFI_eq_solution`,
  `Papers.«arxiv-2510.17806».causalKickedPrimitive`,
  `Papers.«arxiv-2510.17806».causalKickedTrajectory`,
  `Papers.«arxiv-2510.17806».not_kickedRL_paper_interval`,
  `Papers.«arxiv-2510.17806».not_kickedGFI_paper_interval`.

## Source correspondence
* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 3,
  lines 362–740): `\eqref{F-N-delta}`, `\eqref{Proof-delta}`, Theorem 1 (`\eqref{EQ-Th1-1}`–
  `\eqref{EQ-Th1-2}`), Theorem 3 Part 1 (`\eqref{EQ-Th3-1}`–`\eqref{EQ-Th3-2}`), and Theorem 4
  (`\label{Theorem-5}`, `\eqref{EQ-Th5-1}`–`\eqref{EQ-Th5-2}`).

## Formalization notes
1. **Section 3, Theorems 1, 3, and 4 (`\label{Theorem-5}`), Equations `\eqref{EQ-Th1-2}`,
   `\eqref{EQ-Th3-2}`, `\eqref{EQ-Th5-2}` (lines 443, 581, 682 of `arXiv:2510.17806v1`)**:
   With $\epsilon$-shifted kicks at $t_k = k T - \epsilon$ ($0 < \epsilon < T$), the $(n + 1)$-st
   kick lies at $(n + 1) T - \epsilon \in (n T, (n + 1) T)$, so the $n$-term sum formulas fail on
   $((n + 1) T - \epsilon, (n + 1) T) \subset (n T, (n + 1) T)$ (`not_kickedRL_paper_interval`,
   `not_kickedGFI_paper_interval`) and hold on $n T - \epsilon < t \le (n + 1) T - \epsilon$
   (and $n T - \epsilon < t < (n + 1) T - \epsilon$ for Theorem 4).
-/

public section
open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Nat Topology
namespace Papers.arxiv_2510_17806

private lemma continuousOn_sum_finset {β : Type*} (s : Finset β) {A : Set ℝ} {f : β → ℝ → ℝ}
    (h : ∀ k ∈ s, ContinuousOn (f k) A) : ContinuousOn (fun t ↦ ∑ k ∈ s, f k t) A := by
  classical induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons k s hk ih =>
    simp_rw [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add (ih fun j hj ↦ h j (Finset.mem_cons.mpr (Or.inr hj)))
private lemma setIntegral_finset_sum_aux {β : Type*} (s : Finset β) {A : Set ℝ} {f : β → ℝ → ℝ}
    (hf : ∀ k ∈ s, IntegrableOn (f k) A) : IntegrableOn (fun x ↦ ∑ k ∈ s, f k x) A ∧
      (∫ x in A, ∑ k ∈ s, f k x) = ∑ k ∈ s, ∫ x in A, f k x := by
  classical induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    rcases ih (fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj))) with ⟨hfs, heq⟩
    have hfk : IntegrableOn (f k) A := hf k (Finset.mem_cons_self k s)
    have hadd : (fun x ↦ ∑ j ∈ Finset.cons k s hk, f j x) = f k + (fun x ↦ ∑ j ∈ s, f j x) := by
      ext x; rw [Finset.sum_cons]; rfl
    exact ⟨hadd ▸ hfk.add hfs, by rw [hadd, Pi.add_def, integral_add hfk hfs, Finset.sum_cons, heq]⟩
private lemma integrableOn_const_Ioo (c a b : ℝ) : IntegrableOn (fun _ ↦ c) (Ioo a b) :=
  integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-! ### Open Interval Domains, Kick Time Arithmetic, and Lebesgue Scaling -/
/-- The open interval $(a, b) \subseteq \mathbb{R}$ bundled as an element of `Opens ℝ`. -/
@[expose] def openIoo (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
/-- Definitional unfolding of `openIoo`. -/
theorem openIoo_def (a b : ℝ) : openIoo a b = ⟨Ioo a b, isOpen_Ioo⟩ := by rfl
/-- Coercion of `openIoo a b` to `Set ℝ` is `Ioo a b`. -/
@[simp, grind =] theorem coe_openIoo (a b : ℝ) : (openIoo a b : Set ℝ) = Ioo a b := by rfl
/-- Membership in `openIoo a b`. -/
@[simp, grind =] theorem mem_openIoo {a b x : ℝ} : x ∈ openIoo a b ↔ a < x ∧ x < b := by rfl
/-- The $k$-th shifted kick time $t_k = k T - \epsilon$. -/
@[expose] def kickTime (T eps : ℝ) (k : ℕ) : ℝ := (k : ℝ) * T - eps
/-- Definitional unfolding of `kickTime`. -/
theorem kickTime_def (T eps : ℝ) (k : ℕ) : kickTime T eps k = (k : ℝ) * T - eps := by rfl
/-- For $T > 0$, $\epsilon < T$, $n T - \epsilon < s$, and $1 \le k \le n$, $t_k \in (0, s)$. -/
theorem kickTime_mem_Ioo_of_lt {s T eps : ℝ} {n k : ℕ} (hT : 0 < T) (hepsT : eps < T)
    (hsn : kickTime T eps n < s) (hk : k ∈ Finset.Icc 1 n) : kickTime T eps k ∈ Ioo 0 s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  refine ⟨?_, ?_⟩ <;> simp only [kickTime_def] at hsn ⊢ <;> nlinarith
/-- For $T > 0$, $n T - \epsilon < s$, and $1 \le k \le n$, $0 < s - (k T - \epsilon)$. -/
theorem sub_kickTime_pos_of_lt {s T eps : ℝ} {n k : ℕ} (hT : 0 < T) (hsn : kickTime T eps n < s)
    (hk : k ∈ Finset.Icc 1 n) : 0 < s - kickTime T eps k := by
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  simp only [kickTime_def] at hsn ⊢; nlinarith
/-- For $T > 0$, $0 < \epsilon < T$, $n T < s$, and $1 \le k \le n$, $k T - \epsilon \in (0, s)$. -/
theorem kickTime_mem_Ioo {s T eps : ℝ} {n k : ℕ} (hT : 0 < T) (hepsT : eps < T)
    (hsn : (n : ℝ) * T < s) (heps0 : 0 < eps) (hk : k ∈ Finset.Icc 1 n) :
    kickTime T eps k ∈ Ioo 0 s :=
  kickTime_mem_Ioo_of_lt hT hepsT (by rw [kickTime_def]; linarith) hk
/-- For $T > 0$, $0 < \epsilon < T$, $n T < s$, and $1 \le k \le n$, $s - t_k \in (0, s)$. -/
theorem sub_kickTime_mem_Ioo {s T eps : ℝ} {n k : ℕ} (hT : 0 < T) (hepsT : eps < T)
    (hsn : (n : ℝ) * T < s) (heps0 : 0 < eps) (hk : k ∈ Finset.Icc 1 n) :
    s - kickTime T eps k ∈ Ioo 0 s :=
  ⟨sub_pos.mpr (kickTime_mem_Ioo hT hepsT hsn heps0 hk).2,
    sub_lt_self s (kickTime_mem_Ioo hT hepsT hsn heps0 hk).1⟩
/-- For $T > 0$, $\epsilon > 0$, $s \le t_{n+1}$, and $k \notin [1, n]$, $t_k \notin (0, s)$. -/
theorem kickTime_notMem_Ioo {s T eps : ℝ} {n k : ℕ} (hT : 0 < T) (heps0 : 0 < eps)
    (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps) (hk : k ∉ Finset.Icc 1 n) :
    kickTime T eps k ∉ Ioo 0 s := by
  rw [Finset.mem_Icc, not_and_or] at hk; intro hmem; rcases hk with hk0 | hkn
  · rcases (show k = 0 by omega) with rfl
    simp only [kickTime_def, Nat.cast_zero, zero_mul, zero_sub, mem_Ioo] at hmem; linarith
  · have hkn1 : ((n + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
    simp only [kickTime_def, mem_Ioo] at hmem; nlinarith
/-- At $t = m T - \epsilon$, $(m T - \epsilon) - (k T - \epsilon) = (m - k) T$ for $k \le m$. -/
theorem sub_kickTime_at_preKick {T eps : ℝ} {m k : ℕ} (hkm : k ≤ m) :
    kickTime T eps m - kickTime T eps k = ((m - k : ℕ) : ℝ) * T := by
  simp only [kickTime_def, Nat.cast_sub hkm]; ring
/-- For $m \ge 1$ and $\epsilon < T$, $m T - \epsilon$ lies strictly above $(m - 1) T$. -/
theorem pred_mul_lt_kickTime {T eps : ℝ} {m : ℕ} (hm : 1 ≤ m) (hepsT : eps < T) :
    ((m - 1 : ℕ) : ℝ) * T < kickTime T eps m := by
  rw [kickTime_def, Nat.cast_sub hm, Nat.cast_one]; linarith
/-- Affine Lebesgue scaling deriving the Jacobian factor $T$ for shifted kick impulses. -/
theorem integral_comp_scaled_kick {T : ℝ} (hT : 0 < T) (eps : ℝ) (k : ℕ) (f η : ℝ → ℝ) :
    (∫ t : ℝ, f t * η ((t + eps) / T - (k : ℝ))) =
      T * ∫ u : ℝ, f ((u + (k : ℝ)) * T - eps) * η u := by
  let g : ℝ → ℝ := fun u ↦ f ((u + (k : ℝ)) * T - eps) * η u
  have hcongr : (fun t : ℝ ↦ f t * η ((t + eps) / T - (k : ℝ))) =
      fun t : ℝ ↦ g ((t + (eps - (k : ℝ) * T)) / T) := by
    ext t; dsimp only [g]
    rw [show (t + (eps - (k : ℝ) * T)) / T = (t + eps) / T - (k : ℝ) by field_simp [hT.ne']; ring,
      show ((t + eps) / T - (k : ℝ) + (k : ℝ)) * T - eps = t by field_simp [hT.ne']; ring]
  rw [hcongr, integral_add_right_eq_self (fun x : ℝ ↦ g (x / T)) (eps - (k : ℝ) * T),
    Measure.integral_comp_div g T, abs_of_pos hT, smul_eq_mul]
/-- Evaluating the scaled integral against $\delta_0$ yields $T\,f(k T - \epsilon)$. -/
theorem integral_dirac_scaled_kick (T eps : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    T * (∫ u : ℝ, f ((u + (k : ℝ)) * T - eps) ∂Measure.dirac 0) = T * f (kickTime T eps k) := by
  rw [integral_dirac, zero_add, kickTime_def]
/-- The power-law kernel $h_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$ is $C^\infty$ on
$(0, \infty)$. -/
theorem contDiffOn_powerKernel_Ioi (α : ℝ) : ContDiffOn ℝ ∞ (powerKernel α) (Ioi 0) := by
  rw [show powerKernel α = fun t : ℝ ↦ t ^ (α - 1) / Real.Gamma α from funext (powerKernel_def α)]
  exact (contDiffOn_id.rpow_const_of_ne fun _ ht ↦ (mem_Ioi.mp ht).ne').div_const (Real.Gamma α)

/-! ### $L^1(0, s)$ Laplace Convolution and 1D du Bois-Reymond Uniqueness Engine -/
private lemma integral_Ioo_ind_right {a b x : ℝ} (hx : x ∈ Ioo a b) (G : ℝ × ℝ → ℝ) :
    (∫ u in Ioo a b, ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G) (x, u)) =
      ∫ u in Ioo a x, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
    ← integral_indicator (s := Ioo a x) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by by_cases h : u < x <;> simp [h, hu.1]
private lemma integral_Ioo_ind_left {a b u : ℝ} (hu : u ∈ Ioo a b) (G : ℝ × ℝ → ℝ) :
    (∫ x in Ioo a b, ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G) (x, u)) =
      ∫ x in Ioo u b, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    ← integral_indicator (s := Ioo u b) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by by_cases h : u < x <;> simp [h, hx.2]
private lemma integral_norm_Ioo_le {f : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (hf : IntegrableOn f (Ioo 0 s)) : (∫ u in Ioo 0 r, ‖f u‖) ≤ ∫ u in Ioo 0 s, ‖f u‖ :=
  setIntegral_mono_set hf.norm (Eventually.of_forall fun u ↦ norm_nonneg (f u))
    (Eventually.of_forall (Ioo_subset_Ioo_right hrs))
private lemma ae_restrict_Ioo_neBot {a b : ℝ} (hab : a < b) :
    NeBot (ae (volume.restrict (Ioo a b))) := by
  rw [ae_neBot]; intro h0; have hm : (volume.restrict (Ioo a b)) univ = 0 := by rw [h0]; simp
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hm
private lemma mk_measurable_integrableOn {f : ℝ → ℝ} {s : ℝ} (hf : IntegrableOn f (Ioo 0 s)) :
    ∃ f₀ : ℝ → ℝ, Measurable f₀ ∧ IntegrableOn f₀ (Ioo 0 s) ∧ f =ᵐ[volume.restrict (Ioo 0 s)] f₀ :=
  ⟨hf.1.mk f, hf.1.stronglyMeasurable_mk.measurable, (integrable_congr hf.1.ae_eq_mk).mp hf,
    hf.1.ae_eq_mk⟩
/-- If $A_1 = A_2$ and $B_1 = B_2$ a.e. on $(0, s)$, then $A_1 * B_1 = A_2 * B_2$ on $(0, s)$. -/
theorem eqOn_laplaceConv_of_ae_eq_Ioo {A₁ A₂ B₁ B₂ : ℝ → ℝ} {s : ℝ}
    (hA : A₁ =ᵐ[volume.restrict (Ioo 0 s)] A₂) (hB : B₁ =ᵐ[volume.restrict (Ioo 0 s)] B₂) :
    EqOn (laplaceConv A₁ B₁) (laplaceConv A₂ B₂) (Ioo 0 s) := fun t ht ↦ by
  rw [laplaceConv_def, laplaceConv_def]; refine integral_congr_ae ((ae_restrict_iff'
    measurableSet_Ioo).mpr ?_)
  filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp hA),
    (ae_restrict_iff' measurableSet_Ioo).mp hB] with τ hτA hτB hτ
  rw [hτA ⟨sub_pos.mpr hτ.2, (sub_lt_self t hτ.1).trans ht.2⟩, hτB ⟨hτ.1, hτ.2.trans ht.2⟩]
private lemma integrable_prod_laplaceConv_measurable {A B : ℝ → ℝ} {s : ℝ} (hmA : Measurable A)
    (hmB : Measurable B) (hA : IntegrableOn A (Ioo 0 s)) (hB : IntegrableOn B (Ioo 0 s)) :
    Integrable ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator fun p ↦ A (p.1 - p.2) * B p.2)
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioo 0 s))) := by
  let S : Set (ℝ × ℝ) := {pair | pair.2 < pair.1}
  let G : ℝ × ℝ → ℝ := fun p ↦ A (p.1 - p.2) * B p.2
  have hG_meas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioo 0 s))) :=
    ((hmA.comp (measurable_fst.sub measurable_snd)).mul
      (hmB.comp measurable_snd)).aestronglyMeasurable.indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hslice_A : ∀ τ ∈ Ioo 0 s, IntegrableOn (fun t ↦ A (t - τ)) (Ioo τ s) ∧
      (∫ t in Ioo τ s, ‖A (t - τ)‖) ≤ ∫ u in Ioo 0 s, ‖A u‖ := fun τ hτ ↦ by
    have hsub : 0 < s - τ := sub_pos.mpr hτ.2
    have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsub.le).mpr
      (hA.mono_set fun u hu ↦ ⟨hu.1, by linarith [hu.2, hτ.1]⟩)).comp_sub_right τ
    rw [zero_add, sub_add_cancel] at hcomp
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.2.le).mp hcomp, ?_⟩
    have heq := intervalIntegral.integral_comp_sub_right (fun u ↦ ‖A u‖) τ (a := τ) (b := s)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le, heq, sub_self,
      intervalIntegral.integral_of_le hsub.le, integral_Ioc_eq_integral_Ioo]
    exact integral_norm_Ioo_le (by linarith [hτ.1]) hA
  rw [integrable_prod_iff' hG_meas]; refine ⟨?_, (hB.norm.const_mul (∫ u in Ioo 0 s, ‖A u‖)).mono'
    hG_meas.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)]
      exact (hslice_A τ hτ).1.mul_const (B τ))).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h : τ < t <;> simp [S, G, h, ht.2])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun x ↦ norm_nonneg (S.indicator G (x, τ))),
      show (∫ t in Ioo 0 s, ‖S.indicator G (t, τ)‖) = ∫ t in Ioo τ s, ‖G (t, τ)‖ by
        simpa only [norm_indicator_eq_indicator_norm] using
          integral_Ioo_ind_left hτ (fun p ↦ ‖G p‖)]
    simp_rw [G, norm_mul]; rw [integral_mul_const ‖B τ‖ (fun t ↦ ‖A (t - τ)‖)]
    exact mul_le_mul_of_nonneg_right (hslice_A τ hτ).2 (norm_nonneg (B τ))
/-- For $A, B \in L^1(0, s)$ and a.e. $t \in (0, s)$, $\tau \mapsto A(t - \tau)\,B(\tau)$ is
integrable on $(0, t)$. -/
theorem ae_integrableOn_laplaceConv_Ioo {A B : ℝ → ℝ} {s : ℝ}
    (hA : IntegrableOn A (Ioo 0 s)) (hB : IntegrableOn B (Ioo 0 s)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 s)), IntegrableOn (fun τ ↦ A (t - τ) * B τ) (Ioo 0 t) := by
  obtain ⟨A₀, hmA, hA₀, hA_eq⟩ := mk_measurable_integrableOn hA
  obtain ⟨B₀, hmB, hB₀, hB_eq⟩ := mk_measurable_integrableOn hB
  have hprod := integrable_prod_laplaceConv_measurable hmA hmB hA₀ hB₀
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ((integrable_prod_iff hprod.1).mp hprod).1]
    with t ht ht_int
  have hind : Integrable ((Ioo 0 t).indicator fun τ ↦ A₀ (t - τ) * B₀ τ)
      (volume.restrict (Ioo 0 s)) := ht_int.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases h : τ < t <;> simp [h, hτ.1])
  rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)] at hind
  refine (integrable_congr ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)).mpr hind
  filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp hA_eq),
    (ae_restrict_iff' measurableSet_Ioo).mp hB_eq] with τ hτA hτB hτ
  rw [hτA ⟨sub_pos.mpr hτ.2, (sub_lt_self t hτ.1).trans ht.2⟩, hτB ⟨hτ.1, hτ.2.trans ht.2⟩]
/-- **Young's $L^1(0, s)$ convolution closure**: if $A, B \in L^1(0, s)$, then
$A * B \in L^1(0, s)$. -/
theorem IntegrableOn.laplaceConv_Ioo {A B : ℝ → ℝ} {s : ℝ}
    (hA : IntegrableOn A (Ioo 0 s)) (hB : IntegrableOn B (Ioo 0 s)) :
    IntegrableOn (laplaceConv A B) (Ioo 0 s) := by
  obtain ⟨A₀, hmA, hA₀, hA_eq⟩ := mk_measurable_integrableOn hA
  obtain ⟨B₀, hmB, hB₀, hB_eq⟩ := mk_measurable_integrableOn hB
  have hint₀ : IntegrableOn (laplaceConv A₀ B₀) (Ioo 0 s) :=
    (integrable_prod_laplaceConv_measurable hmA hmB hA₀ hB₀).integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [integral_Ioo_ind_right ht (fun p ↦ A₀ (p.1 - p.2) * B₀ p.2), laplaceConv_def])
  exact hint₀.congr_fun (eqOn_laplaceConv_of_ae_eq_Ioo hA_eq.symm hB_eq.symm) measurableSet_Ioo
/-- Almost-everywhere subtractivity of `laplaceConv` on $L^1(0, s)$. -/
theorem laplaceConv_sub_ae_Ioo {K X₁ X₂ : ℝ → ℝ} {s : ℝ} (hK : IntegrableOn K (Ioo 0 s))
    (hX₁ : IntegrableOn X₁ (Ioo 0 s)) (hX₂ : IntegrableOn X₂ (Ioo 0 s)) :
    laplaceConv K (X₁ - X₂) =ᵐ[volume.restrict (Ioo 0 s)] laplaceConv K X₁ - laplaceConv K X₂ := by
  filter_upwards [ae_integrableOn_laplaceConv_Ioo hK hX₁,
    ae_integrableOn_laplaceConv_Ioo hK hX₂] with _ h₁ h₂ using laplaceConv_sub h₁ h₂
/-- **Almost-everywhere associativity of Laplace convolution on $L^1(0, s)$**. -/
theorem laplaceConv_assoc_ae_Ioo {C A B : ℝ → ℝ} {s : ℝ} (hC : IntegrableOn C (Ioo 0 s))
    (hA : IntegrableOn A (Ioo 0 s)) (hB : IntegrableOn B (Ioo 0 s)) :
    laplaceConv C (laplaceConv A B) =ᵐ[volume.restrict (Ioo 0 s)]
      laplaceConv (laplaceConv C A) B := by
  obtain ⟨C₀, hmC, hC₀, hC_eq⟩ := mk_measurable_integrableOn hC
  obtain ⟨A₀, hmA, hA₀, hA_eq⟩ := mk_measurable_integrableOn hA
  obtain ⟨B₀, hmB, hB₀, hB_eq⟩ := mk_measurable_integrableOn hB
  have hAB_ae : laplaceConv A B =ᵐ[volume.restrict (Ioo 0 s)] laplaceConv A₀ B₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ eqOn_laplaceConv_of_ae_eq_Ioo hA_eq hB_eq hx
  have hCA_ae : laplaceConv C A =ᵐ[volume.restrict (Ioo 0 s)] laplaceConv C₀ A₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ eqOn_laplaceConv_of_ae_eq_Ioo hC_eq hA_eq hx
  have hab_slice :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_integrableOn_laplaceConv_Ioo hA₀ hB₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_integrableOn_laplaceConv_Ioo hC₀.norm
    (IntegrableOn.laplaceConv_Ioo hA₀.norm hB₀.norm)] with r hr hr_int
  rw [eqOn_laplaceConv_of_ae_eq_Ioo hC_eq hAB_ae hr, eqOn_laplaceConv_of_ae_eq_Ioo hCA_ae hB_eq hr]
  let S : Set (ℝ × ℝ) := {pair | pair.2 < pair.1}
  let G : ℝ × ℝ → ℝ := fun p ↦ C₀ (r - p.1) * (A₀ (p.1 - p.2) * B₀ p.2)
  have hG_meas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo 0 r))) :=
    ((hmC.comp (measurable_const.sub measurable_fst)).mul ((hmA.comp
      (measurable_fst.sub measurable_snd)).mul (hmB.comp measurable_snd))).aestronglyMeasurable
      |>.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hG_int : IntegrableOn (S.indicator G) (Ioo 0 r ×ˢ Ioo 0 r) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hG_meas]
    refine ⟨?_, hr_int.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, (ae_restrict_iff' measurableSet_Ioo).mpr
        (hab_slice.mono fun t ht htr ↦ ht ⟨htr.1, htr.2.trans hr.2⟩)] with t ht ht_ab
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
        exact ht_ab.const_mul (C₀ (r - t)))).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          by_cases h : τ < t <;> simp [S, G, h, hτ.1])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [show (∫ τ in Ioo 0 r, ‖S.indicator G (t, τ)‖) = ∫ τ in Ioo 0 t, ‖G (t, τ)‖ by
        simpa only [norm_indicator_eq_indicator_norm] using
          integral_Ioo_ind_right ht (fun p ↦ ‖G p‖)]
      simp_rw [G, norm_mul]; rw [integral_const_mul, laplaceConv_def]
  have hLHS : laplaceConv C₀ (laplaceConv A₀ B₀) r =
      ∫ t in Ioo 0 r, ∫ τ in Ioo 0 r, S.indicator G (t, τ) := by
    rw [laplaceConv_def]; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [integral_Ioo_ind_right ht G]; dsimp only [G]; rw [integral_const_mul, laplaceConv_def]
  have hRHS : (∫ τ in Ioo 0 r, ∫ t in Ioo 0 r, S.indicator G (t, τ)) =
      laplaceConv (laplaceConv C₀ A₀) B₀ r := by
    rw [laplaceConv_def]; refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [integral_Ioo_ind_left hτ G]; dsimp only [G]; simp_rw [← mul_assoc]; rw [integral_mul_const]
    congr 1; have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ C₀ (r - τ - u) * A₀ u) τ (a := τ) (b := r); simp only [sub_self] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.2.le,
      intervalIntegral.integral_congr fun t _ ↦ by rw [show r - t = r - τ - (t - τ) by ring],
      hcomp, intervalIntegral.integral_of_le (sub_pos.mpr hτ.2).le,
      integral_Ioc_eq_integral_Ioo, laplaceConv_def]
  rw [hLHS, ← setIntegral_prod _ hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ S.indicator G p.swap) hG_int.swap, ← hRHS]; rfl
private lemma ae_eq_zero_of_laplaceConv_powerKernel_one_ae_eq_zero {U : ℝ → ℝ} {s : ℝ}
    (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv (powerKernel 1) U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  change ∀ᵐ x ∂(volume.restrict (Ioo 0 s)), U x = 0; rw [ae_restrict_iff' measurableSet_Ioo]
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU.locallyIntegrableOn ?_
  intro ψ hψ_diff hψ_supp hψ_sub; obtain ⟨U₀, hmU₀, hU₀, hU_eq⟩ := mk_measurable_integrableOn hU
  have hind_eq : (fun x : ℝ ↦ ψ x • U x) = (Ioo 0 s).indicator (fun τ ↦ ψ τ * U τ) := by
    ext x; by_cases hx : x ∈ Ioo 0 s
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm)]
  rw [hind_eq, integral_indicator measurableSet_Ioo,
    integral_congr_ae (hU_eq.mono fun τ hτ ↦ by rw [hτ])]
  have hψs : ψ s = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hψ_sub hm).2.false
  have hftc : ∀ τ ∈ Ioo 0 s, ψ τ = -∫ t in Ioo τ s, deriv ψ t := fun τ hτ ↦ by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hψ_diff.differentiable (by simp) x).hasDerivAt)
      ((hψ_diff.continuous_deriv (by simp)).intervalIntegrable τ s)
    rw [hψs, zero_sub, intervalIntegral.integral_of_le hτ.2.le,
      integral_Ioc_eq_integral_Ioo] at hsub; linarith
  let S : Set (ℝ × ℝ) := {pair | pair.2 < pair.1}; let G : ℝ × ℝ → ℝ := fun p ↦ deriv ψ p.1 * U₀ p.2
  have hcont_d : Continuous (deriv ψ) := hψ_diff.continuous_deriv (by simp)
  have hd_int : IntegrableOn (deriv ψ) (Ioo 0 s) :=
    (hcont_d.integrable_of_hasCompactSupport hψ_supp.deriv).integrableOn
  have hG_meas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioo 0 s))) :=
    ((hcont_d.measurable.comp measurable_fst).mul
      (hmU₀.comp measurable_snd)).aestronglyMeasurable.indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hG_int : IntegrableOn (S.indicator G) (Ioo 0 s ×ˢ Ioo 0 s) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine (hd_int.norm.smul_prod hU₀.norm).mono' hG_meas (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [S, G, hp, norm_mul]
    · rw [indicator_of_notMem hp, norm_zero, smul_eq_mul]
      exact mul_nonneg (norm_nonneg (deriv ψ p.1)) (norm_nonneg (U₀ p.2))
  have hswap : (∫ t in Ioo 0 s, ∫ τ in Ioo 0 s, S.indicator G (t, τ)) =
      ∫ τ in Ioo 0 s, ∫ t in Ioo 0 s, S.indicator G (t, τ) := by
    rw [← setIntegral_prod _ hG_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ S.indicator G p.swap) hG_int.swap]; rfl
  have hleft : (∫ τ in Ioo 0 s, ∫ t in Ioo 0 s, S.indicator G (t, τ)) =
      -∫ τ in Ioo 0 s, ψ τ * U₀ τ := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [integral_Ioo_ind_left hτ G]; dsimp only [G]; rw [integral_mul_const, hftc τ hτ]; ring
  have hconv_eq := eqOn_laplaceConv_of_ae_eq_Ioo (A₁ := powerKernel 1) EventuallyEq.rfl hU_eq
  have hright : (∫ t in Ioo 0 s, ∫ τ in Ioo 0 s, S.indicator G (t, τ)) = 0 := by
    have h0' : (fun t ↦ ∫ τ in Ioo 0 s, S.indicator G (t, τ)) =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h0] with t ht ht0
      rw [integral_Ioo_ind_right ht G]; dsimp only [G]; rw [integral_const_mul,
        show (∫ τ in Ioo 0 t, U₀ τ) = laplaceConv (powerKernel 1) U₀ t by
          rw [laplaceConv_def]; exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
            rw [powerKernel_one (sub_pos.mpr hτ.2), one_mul],
        ← hconv_eq ht, ht0, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae h0']; simp
  linarith [hswap, hleft, hright]
/-- **Injectivity of integer-power Riemann–Liouville convolution on $L^1(0, s)$**. -/
theorem ae_eq_zero_of_laplaceConv_powerKernel_ae_eq_zero {r : ℕ} {U : ℝ → ℝ} {s : ℝ}
    (hr : 1 ≤ r) (hs : 0 < s) (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv (powerKernel (r : ℝ)) U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  have _ := hs; induction r, hr using Nat.le_induction with
  | base =>
    rw [Nat.cast_one] at h0; exact ae_eq_zero_of_laplaceConv_powerKernel_one_ae_eq_zero hU h0
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm).bot_lt
    have hPm := (memCnegOne_powerKernel hm_pos).integrableOn_Ioo hs.le
    refine ih (ae_eq_zero_of_laplaceConv_powerKernel_one_ae_eq_zero
      (IntegrableOn.laplaceConv_Ioo hPm hU) ?_)
    filter_upwards [laplaceConv_assoc_ae_Ioo ((memCnegOne_powerKernel zero_lt_one).integrableOn_Ioo
      hs.le) hPm hU, h0] with t ha ht0
    rw [ha, laplaceConv_congr_left (M₂ := powerKernel ((m + 1 : ℕ) : ℝ)) fun u hu ↦ by
      rw [laplaceConv_powerKernel_powerKernel zero_lt_one hm_pos hu.1, Nat.cast_add,
        Nat.cast_one, add_comm], ht0]
/-- **Injectivity of Sonin-kernel Laplace convolution on $L^1(0, s)$**. -/
theorem IsSoninPair.ae_eq_zero_of_laplaceConv_ae_eq_zero {M K U : ℝ → ℝ} {s : ℝ}
    (hMK : IsSoninPair M K) (hs : 0 < s) (hU : IntegrableOn U (Ioo 0 s))
    (h0 : laplaceConv K U =ᵐ[volume.restrict (Ioo 0 s)] 0) :
    U =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  refine ae_eq_zero_of_laplaceConv_powerKernel_ae_eq_zero (r := 1) le_rfl hs hU ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, laplaceConv_assoc_ae_Ioo
    (hMK.memCnegOne_left.integrableOn_Ioo hs.le) (hMK.memCnegOne_right.integrableOn_Ioo hs.le) hU]
    with t ht ha
  rw [laplaceConv_congr_left (M₂ := laplaceConv M K) fun u hu ↦ by
    rw [Nat.cast_one, powerKernel_one hu.1, ← hMK.2.2 u hu.1],
    ← ha, eqOn_laplaceConv_of_ae_eq_Ioo EventuallyEq.rfl h0 ht, laplaceConv_zero_right]; rfl
/-- **1D du Bois-Reymond distributional constancy lemma on $(0, s)$**. -/
theorem ae_eq_const_of_lineDerivOp_ofFun_eq_zero {F : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hF : LocallyIntegrableOn F (Ioo 0 s) volume)
    (hd : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) F volume ⊤) = 0) :
    ∃ c : ℝ, F =ᵐ[volume.restrict (Ioo 0 s)] fun _ ↦ c := by
  obtain ⟨c, hc, _⟩ := Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero
    (Distribution.ofFun (openIoo 0 s) F volume ⊤) volume (isConnected_Ioo hs) fun v ↦ by
      rw [show v = v • (1 : ℝ) by simp, Distribution.lineDerivOp_eq_lineDerivCLM,
        Distribution.lineDerivCLM_smul, smul_apply, ← Distribution.lineDerivOp_eq_lineDerivCLM,
        hd, smul_zero]
  exact ⟨c, Distribution.ofFun_injective hF (locallyIntegrableOn_const c) hc⟩
/-- **1D du Bois-Reymond uniqueness on $(0, s)$ with vanishing limit at $0^+$**. -/
theorem ae_eq_zero_of_lineDerivOp_ofFun_eq_zero {F : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hF : LocallyIntegrableOn F (Ioo 0 s) volume)
    (hd : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) F volume ⊤) = 0)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) : F =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  obtain ⟨c, hc⟩ := ae_eq_const_of_lineDerivOp_ofFun_eq_zero hs hF hd
  suffices hcz : c = 0 by subst hcz; exact hc
  by_contra hc_ne; obtain ⟨δ₁, hδ₁, hclose⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp h0) (|c| / 2) (half_pos (abs_pos.mpr hc_ne))
  have hc_δ : F =ᵐ[volume.restrict (Ioo 0 (min s δ₁))] fun _ ↦ c :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left s δ₁)) hc
  have hne : NeBot (ae (volume.restrict (Ioo 0 (min s δ₁)))) :=
    ae_restrict_Ioo_neBot (lt_min hs hδ₁)
  obtain ⟨t, ht_mem, hFt⟩ := (ae_restrict_mem measurableSet_Ioo |>.and hc_δ).exists
  have hlt := hclose ht_mem.1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]; exact ht_mem.2.trans_le (min_le_right s δ₁))
  rw [hFt, Real.dist_eq, sub_zero] at hlt; dsimp only at hlt; linarith [abs_nonneg c]
/-- If $U = 0$ a.e. on $(0, s)$ and $U$ is continuous on $(a, s]$ ($0 \le a < s$), $U(s) = 0$. -/
theorem eq_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioc {U : ℝ → ℝ} {a s : ℝ} (ha0 : 0 ≤ a)
    (has : a < s) (hcont : ContinuousOn U (Ioc a s))
    (hae : U =ᵐ[volume.restrict (Ioo 0 s)] 0) : U s = 0 := by
  by_contra hne; obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont s ⟨has, le_rfl⟩) (|U s| / 2)
      (half_pos (abs_pos.mpr hne))
  let m : ℝ := max a (s - δ / 2)
  have hae_m : U =ᵐ[volume.restrict (Ioo m s)] 0 := ae_restrict_of_ae_restrict_of_subset
    (show Ioo m s ⊆ Ioo 0 s from fun t ht ↦
      ⟨ha0.trans_lt ((le_max_left a _).trans_lt ht.1), ht.2⟩) hae
  have hne_bot : NeBot (ae (volume.restrict (Ioo m s))) :=
    ae_restrict_Ioo_neBot (max_lt has (by linarith))
  obtain ⟨t, ht_mem, hUt⟩ := (ae_restrict_mem measurableSet_Ioo |>.and hae_m).exists
  have hlt := hclose ⟨(le_max_left a _).trans_lt ht_mem.1, ht_mem.2.le⟩ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_mem.2)]
    linarith [ht_mem.1, le_max_right a (s - δ / 2)])
  rw [hUt, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hlt; linarith [abs_nonneg (U s)]
/-- If $U = 0$ a.e. on $(0, b)$ and $U$ is continuous on $(a, b)$ ($0 \le a < b$), then $U = 0$ on
$(a, b)$. -/
theorem eqOn_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioo {U : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hcont : ContinuousOn U (Ioo a b))
    (hae : U =ᵐ[volume.restrict (Ioo 0 b)] 0) : EqOn U 0 (Ioo a b) := fun s hs ↦ by
  have _ := hab; exact eq_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioc ha0 hs.1
    (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hs.2⟩)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le) hae)

/-! ### Distributional Periodic Kick Forcing on $(0, s)$ and $\mathbb{R}$ -/
/-- The infinite series of periodic kick impulses in `𝓓'(openIoo 0 s, ℝ)`. -/
noncomputable def kickedImpulseDist (s T lam : ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (eps : ℝ) :
    𝓓'(openIoo 0 s, ℝ) := ∑' k : ℕ, if 1 ≤ k then
  (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
    (Distribution.delta (kickTime T eps k) : 𝓓'(openIoo 0 s, ℝ)) else 0
/-- Definitional unfolding of `kickedImpulseDist`. -/
theorem kickedImpulseDist_def (s T lam : ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (eps : ℝ) :
    kickedImpulseDist s T lam G X eps = ∑' k : ℕ, if 1 ≤ k then
      (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
        (Distribution.delta (kickTime T eps k) : 𝓓'(openIoo 0 s, ℝ)) else 0 := by rfl
/-- When $0 < T$, $0 < \epsilon$, and $s \le t_{n+1}$, `kickedImpulseDist` truncates to
$k \in [1, n]$. -/
theorem kickedImpulseDist_eq_sum {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (heps0 : 0 < eps) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps) :
    kickedImpulseDist s T lam G X eps = ∑ k ∈ Finset.Icc 1 n,
      (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
        (Distribution.delta (kickTime T eps k) : 𝓓'(openIoo 0 s, ℝ)) := by
  rw [kickedImpulseDist_def, tsum_eq_sum (s := Finset.Icc 1 n) fun k hk ↦ by
    split_ifs
    · rw [Distribution.delta_eq_zero_of_notMem _ (kickTime_notMem_Ioo hT heps0 hsn1 hk), smul_zero]
    · rfl]
  exact Finset.sum_congr rfl fun k hk ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h
/-- Evaluation of `kickedImpulseDist` on $\psi \in \mathcal{D}((0, s), \mathbb{R})$ for
$s \le t_{n+1}$. -/
theorem kickedImpulseDist_apply {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (heps0 : 0 < eps) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps)
    (ψ : 𝓓(openIoo 0 s, ℝ)) :
    kickedImpulseDist s T lam G X eps ψ = lam * T * ∑ k ∈ Finset.Icc 1 n,
      ψ (kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by
  rw [kickedImpulseDist_eq_sum hT heps0 hsn1, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [smul_apply, Distribution.delta_apply, smul_eq_mul]; ring
/-- The $n$-kick periodic impulse distribution on $\mathbb{R}$ in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
noncomputable def kickedImpulseDistUniv (T lam : ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ∑ k ∈ Finset.Icc 1 n, (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
    (Distribution.delta (kickTime T eps k) : 𝓓'((⊤ : Opens ℝ), ℝ))
/-- Definitional unfolding of `kickedImpulseDistUniv`. -/
theorem kickedImpulseDistUniv_def (T lam : ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (eps : ℝ) (n : ℕ) :
    kickedImpulseDistUniv T lam G X eps n = ∑ k ∈ Finset.Icc 1 n,
      (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
        (Distribution.delta (kickTime T eps k) : 𝓓'((⊤ : Opens ℝ), ℝ)) := by rfl
/-- Evaluation of `kickedImpulseDistUniv` on $\psi \in \mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
@[simp, grind =] theorem kickedImpulseDistUniv_apply (T lam : ℝ) (G : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    kickedImpulseDistUniv T lam G X eps n ψ = lam * T * ∑ k ∈ Finset.Icc 1 n,
      ψ (kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by
  rw [kickedImpulseDistUniv_def, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [smul_apply, Distribution.delta_apply, smul_eq_mul]; ring
/-- For $\psi \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ supported in $(0, s)$ ($s \le t_{n+1}$), the
infinite series of point-mass pairings on $\mathbb{R}$ truncates to `kickedImpulseDistUniv`. -/
theorem tsum_delta_apply_eq_kickedImpulseDistUniv {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {X : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (heps0 : 0 < eps) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Ioo 0 s) : (∑' k : ℕ, if 1 ≤ k then
      ((lam * T * G (kickTime T eps k) (X (kickTime T eps k))) •
        (Distribution.delta (kickTime T eps k) : 𝓓'((⊤ : Opens ℝ), ℝ))) ψ else 0) =
      kickedImpulseDistUniv T lam G X eps n ψ := by
  rw [tsum_eq_sum (s := Finset.Icc 1 n), kickedImpulseDistUniv_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h]
    simp only [smul_apply, Distribution.delta_apply, smul_eq_mul]; ring
  · intro k hk; split_ifs
    · simp only [smul_apply, Distribution.delta_apply, image_eq_zero_of_notMem_tsupport
        (fun hmem ↦ kickTime_notMem_Ioo hT heps0 hsn1 hk (hsupp hmem)), smul_zero]
    · rfl
/-- The general fractional integral response to $n$ periodic kicks at times $k T - \epsilon$. -/
noncomputable def kickedKernelSum (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : ℝ := lam * T * ∑ k ∈ Finset.Icc 1 n,
  M (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))
/-- Definitional unfolding of `kickedKernelSum`. -/
theorem kickedKernelSum_def (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ) (eps : ℝ) (n : ℕ) (t : ℝ) :
    kickedKernelSum T lam G M X eps n t = lam * T * ∑ k ∈ Finset.Icc 1 n,
      M (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by rfl
/-- Before the first kick ($n = 0$), `kickedKernelSum` vanishes identically. -/
@[simp, grind =] theorem kickedKernelSum_zero (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps t : ℝ) : kickedKernelSum T lam G M X eps 0 t = 0 := by simp [kickedKernelSum_def]
/-- Pairing `kickedImpulseDist` with $\psi$ matching $t \mapsto M(s - t)$ on kicks yields
`kickedKernelSum`. -/
theorem kickedImpulseDist_apply_of_eq_on_kicks {s T lam eps : ℝ} {M : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {X : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (heps0 : 0 < eps) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps)
    (ψ : 𝓓(openIoo 0 s, ℝ))
    (hψ : ∀ k ∈ Finset.Icc 1 n, ψ (kickTime T eps k) = M (s - kickTime T eps k)) :
    kickedImpulseDist s T lam G X eps ψ = kickedKernelSum T lam G M X eps n s := by
  rw [kickedImpulseDist_apply hT heps0 hsn1, kickedKernelSum_def]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun k hk ↦ by rw [hψ k hk])

/-! ### Shifted Sonin Kernels, Heaviside Steps, and Causal Kicked Primitive -/
private lemma tendsto_atTop_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine tendsto_nhds_of_eventually_eq ?_; filter_upwards [eventually_gt_atTop R] with x hx
  by_contra hne; have hmem := hR (subset_tsupport g hne)
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith [le_abs_self x]
/-- Distributional derivative of $\mathbf{1}_{(a, \infty)}$ in $\mathcal{D}'((0, s), \mathbb{R})$ is
$\delta_a$. -/
theorem lineDerivOp_ofFun_indicator_Ioi (s a : ℝ) : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s)
    ((Ioi a).indicator (fun _ ↦ (1 : ℝ))) volume ⊤) =
    (Distribution.delta a : 𝓓'(openIoo 0 s, ℝ)) := by
  have hloc : LocallyIntegrableOn ((Ioi a).indicator (fun _ ↦ (1 : ℝ))) (openIoo 0 s) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi).locallyIntegrableOn _
  ext ψ; rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc,
    Distribution.delta_apply]
  have hfn : (fun x : ℝ ↦ (∂_{(1 : ℝ)} ψ x) • (Ioi a).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Ioi a).indicator (fun x ↦ deriv (ψ : ℝ → ℝ) x) := by
    ext x; rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    by_cases hx : a < x <;> simp [indicator, hx]
  rw [hfn, integral_indicator measurableSet_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ (ψ.contDiff.differentiable (by simp) t).hasDerivAt)
    (((ψ.contDiff.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv).integrableOn)
    (tendsto_atTop_zero_of_hasCompactSupport ψ.hasCompactSupport), zero_sub, neg_neg]
private lemma integrableOn_ite_gt {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : a < b → IntegrableOn (fun u ↦ f (u + a)) (Ioo 0 (b - a))) :
    IntegrableOn (fun τ ↦ if a < τ then f τ else 0) (Ioo 0 b) := by
  rcases le_or_gt b a with hba | hab
  · exact integrableOn_zero.congr_fun (fun _ hτ ↦ by simp [not_lt.mpr (hτ.2.le.trans hba)])
      measurableSet_Ioo
  · have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hab).le).mpr
      (hf hab)).comp_sub_right a; rw [zero_add, sub_add_cancel] at hcomp
    have hind : IntegrableOn ((Ioo a b).indicator f) (Ioo 0 b) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left ha)]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
        (hcomp.congr fun τ _ ↦ by simp [sub_add_cancel])
    exact hind.congr_fun (fun τ hτ ↦ by by_cases h : a < τ <;> simp [indicator, h, hτ.2])
      measurableSet_Ioo
private lemma integrableOn_shifted_cnegOne {W : ℝ → ℝ} {a : ℝ} (hW : MemCnegOne W) (ha : 0 ≤ a)
    (s : ℝ) : IntegrableOn (fun τ ↦ if a < τ then W (τ - a) else 0) (Ioo 0 s) :=
  integrableOn_ite_gt ha fun hab ↦ by
    simpa only [add_sub_cancel_right] using hW.integrableOn_Ioo (sub_pos.mpr hab).le
private lemma integrableOn_shifted_kernel {M K : ℝ → ℝ} {a : ℝ} (hM : MemCnegOne M)
    (hK : MemCnegOne K) (ha : 0 ≤ a) (t : ℝ) :
    IntegrableOn (fun τ ↦ K (t - τ) * (if a < τ then M (τ - a) else 0)) (Ioo 0 t) :=
  (integrableOn_ite_gt (f := fun τ ↦ K (t - τ) * M (τ - a)) ha fun hat ↦
    (hK.integrableOn_laplaceConv hM (sub_pos.mpr hat)).congr_fun (fun u _ ↦ by
      dsimp only; rw [add_sub_cancel_right, show t - (u + a) = t - a - u by ring])
      measurableSet_Ioo).congr_fun (fun τ _ ↦ by by_cases h : a < τ <;> simp [h]) measurableSet_Ioo
/-- Convolving $K$ with $\mathbf{1}_{(a,\infty)}(\cdot)\,M(\cdot - a)$ ($a \ge 0$) for
$(M, K) \in \mathcal{S}_{-1}$ yields $\mathbf{1}_{(a,\infty)}$. -/
theorem laplaceConv_shifted_sonin {M K : ℝ → ℝ} {a : ℝ} (hMK : IsSoninPair M K) (ha : 0 ≤ a)
    (t : ℝ) : laplaceConv K (fun τ ↦ if a < τ then M (τ - a) else 0) t =
      (Ioi a).indicator (fun _ ↦ (1 : ℝ)) t := by
  rcases le_or_gt t a with hta | hat
  · rw [indicator_of_notMem (not_lt.mpr hta), laplaceConv_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hτ ↦ by
      simp [not_lt.mpr (hτ.2.le.trans hta)]
  · rw [indicator_of_mem (show t ∈ Ioi a from hat), laplaceConv_def, setIntegral_congr_fun
      measurableSet_Ioo (g := (Ioo a t).indicator fun τ ↦ K (t - τ) * M (τ - a))
      (fun τ hτ ↦ by by_cases h : a < τ <;> simp [indicator, h, hτ.2]),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left ha),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ K ((t - a) - u) * M u) a (a := a) (b := t); simp only [sub_self] at hcomp
    rw [intervalIntegral.integral_congr fun τ _ ↦ by rw [show t - τ = t - a - (τ - a) by ring],
      hcomp, ← laplaceConv_eq_intervalIntegral (sub_pos.mpr hat).le, laplaceConv_comm,
      hMK.2.2 (t - a) (sub_pos.mpr hat)]
private lemma ofFun_finset_sum_smul_aux {Ω : Opens ℝ} {β : Type*} (s : Finset β) (c : β → ℝ)
    (f : β → ℝ → ℝ) (hf : ∀ k ∈ s, LocallyIntegrableOn (f k) Ω volume) :
    LocallyIntegrableOn (fun x ↦ ∑ k ∈ s, c k * f k x) Ω volume ∧
      Distribution.ofFun Ω (fun x ↦ ∑ k ∈ s, c k * f k x) volume ⊤ =
        ∑ k ∈ s, c k • Distribution.ofFun Ω (f k) volume ⊤ := by
  classical induction s using Finset.cons_induction with
  | empty => exact ⟨by simpa only [Finset.sum_empty] using locallyIntegrableOn_const (0 : ℝ),
      by simpa only [Finset.sum_empty, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] using
        (Distribution.ofFun_zero (Ω := Ω) (F := ℝ) (μ := volume) (n := ⊤))⟩
  | cons k s hk ih =>
    rcases ih (fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj))) with ⟨hfs, heq⟩
    have hfk : LocallyIntegrableOn (fun x ↦ c k * f k x) Ω volume :=
      (hf k (Finset.mem_cons_self k s)).smul (c k)
    have hadd : (fun x ↦ ∑ j ∈ Finset.cons k s hk, c j * f j x) =
        (fun x ↦ c k * f k x) + (fun x ↦ ∑ j ∈ s, c j * f j x) := by
      ext x; rw [Finset.sum_cons]; rfl
    refine ⟨hadd ▸ hfk.add hfs, ?_⟩
    rw [hadd, Distribution.ofFun_add hfk hfs, Finset.sum_cons, ← heq]
    exact congrArg (· + _) (Distribution.ofFun_smul (c k))
private lemma ofFun_sub_eq {Ω : Opens ℝ} {f g : ℝ → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hg : LocallyIntegrableOn g Ω volume) : Distribution.ofFun Ω (f - g) volume ⊤ =
      Distribution.ofFun Ω f volume ⊤ - Distribution.ofFun Ω g volume ⊤ := by
  rw [sub_eq_add_neg, Distribution.ofFun_add hf hg.neg, Distribution.ofFun_neg, ← sub_eq_add_neg]
private lemma exists_nat_le_kickTime_succ {T : ℝ} (hT : 0 < T) (s eps : ℝ) :
    ∃ n : ℕ, s ≤ kickTime T eps (n + 1) := by
  refine ⟨Nat.ceil ((s + eps) / T), ?_⟩
  have hmul : s + eps ≤ (Nat.ceil ((s + eps) / T) : ℝ) * T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
  rw [kickTime_def, Nat.cast_add, Nat.cast_one]; linarith
private lemma tsum_kick_eq_sum_Icc {T eps t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht : t ≤ kickTime T eps (n + 1)) (f : ℕ → ℝ) :
    (∑' k : ℕ, if 1 ≤ k ∧ kickTime T eps k < t then f k else 0) =
      ∑ k ∈ Finset.Icc 1 n, if kickTime T eps k < t then f k else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · exact Finset.sum_congr rfl fun _ hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  · intro k hk; rw [Finset.mem_Icc, not_and_or] at hk; split_ifs with h
    · rcases hk with hk1 | hkn
      · exact False.elim (hk1 h.1)
      · have hkn1 : ((n + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
        have hlt := h.2; rw [kickTime_def] at ht hlt; nlinarith
    · rfl
/-- Global causal primitive
$Y(t) = \lambda\,T \sum_{t_k < t} K(t - t_k)\,\mathcal{G}(t_k, X(t_k))$. -/
noncomputable def causalKickedPrimitive (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ) (eps t : ℝ) : ℝ :=
  lam * T * ∑' k : ℕ, if 1 ≤ k ∧ kickTime T eps k < t then
    K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) else 0
/-- Definitional unfolding of `causalKickedPrimitive`. -/
theorem causalKickedPrimitive_def (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ) (eps t : ℝ) :
    causalKickedPrimitive T lam G K X eps t = lam * T * ∑' k : ℕ,
      if 1 ≤ k ∧ kickTime T eps k < t then
        K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) else 0 := by rfl
/-- For $T > 0$ and $t \le t_{n+1}$, `causalKickedPrimitive` truncates to $k \in [1, n]$. -/
theorem causalKickedPrimitive_eq_sum_Icc {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {K X : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (ht : t ≤ kickTime T eps (n + 1)) :
    causalKickedPrimitive T lam G K X eps t = lam * T * ∑ k ∈ Finset.Icc 1 n,
      if kickTime T eps k < t then
        K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) else 0 := by
  rw [causalKickedPrimitive_def, tsum_kick_eq_sum_Icc hT ht]
/-- On $n T - \epsilon < t \le (n + 1) T - \epsilon$, `causalKickedPrimitive` equals
`kickedKernelSum`. -/
theorem causalKickedPrimitive_eq_kickedKernelSum {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {K X : ℝ → ℝ}
    {n : ℕ} (hT : 0 < T) (ht_gt : kickTime T eps n < t) (ht_le : t ≤ kickTime T eps (n + 1)) :
    causalKickedPrimitive T lam G K X eps t = kickedKernelSum T lam G K X eps n t := by
  rw [causalKickedPrimitive_eq_sum_Icc hT ht_le, kickedKernelSum_def]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun k hk ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mp (sub_kickTime_pos_of_lt hT ht_gt hk)) h)
private lemma continuousOn_causalKickedPrimitive_on {T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {K X : ℝ → ℝ}
    {n : ℕ} (S : Set ℝ) (hK : MemCnegOne K) (hT : 0 < T)
    (hS : ∀ t ∈ S, kickTime T eps n < t ∧ t ≤ kickTime T eps (n + 1)) :
    ContinuousOn (causalKickedPrimitive T lam G K X eps) S := by
  have hcont : ContinuousOn (kickedKernelSum T lam G K X eps n) S := by
    rw [show kickedKernelSum T lam G K X eps n = fun t ↦ lam * T * ∑ k ∈ Finset.Icc 1 n,
      K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))
      from funext (kickedKernelSum_def T lam G K X eps n)]
    exact continuousOn_const.mul (continuousOn_sum_finset (Finset.Icc 1 n) fun k hk ↦
      (hK.continuousOn_Ioi.comp (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ sub_kickTime_pos_of_lt hT (hS t ht).1 hk).mul continuousOn_const)
  exact hcont.congr fun t ht ↦ causalKickedPrimitive_eq_kickedKernelSum hT (hS t ht).1 (hS t ht).2
/-- For $K \in C_{-1}(0, \infty)$, $T > 0$, and $\epsilon < T$, `causalKickedPrimitive` is in
$L^1(0, s)$. -/
theorem integrableOn_causalKickedPrimitive_Ioo {s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {K X : ℝ → ℝ}
    (hK : MemCnegOne K) (hT : 0 < T) (hepsT : eps < T) :
    IntegrableOn (causalKickedPrimitive T lam G K X eps) (Ioo 0 s) := by
  obtain ⟨n, hn⟩ := exists_nat_le_kickTime_succ hT s eps
  have hsum : IntegrableOn (fun τ ↦ lam * T * ∑ k ∈ Finset.Icc 1 n,
      (if kickTime T eps k < τ then K (τ - kickTime T eps k) else 0) *
        G (kickTime T eps k) (X (kickTime T eps k))) (Ioo 0 s) :=
    (setIntegral_finset_sum_aux (Finset.Icc 1 n) fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (integrableOn_shifted_cnegOne hK (by rw [kickTime_def]; nlinarith) s).mul_const
        _).1.const_mul (lam * T)
  refine hsum.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  rw [causalKickedPrimitive_eq_sum_Icc hT (hτ.2.le.trans hn)]
  exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
/-- For $T > 0$ and $\epsilon < T$, `laplaceConv M (causalKickedPrimitive ...)` tends to $0$ at
$0^+$. -/
theorem tendsto_laplaceConv_causalKickedPrimitive_zero {T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {M K X : ℝ → ℝ} (hT : 0 < T) (hepsT : eps < T) :
    Tendsto (laplaceConv M (causalKickedPrimitive T lam G K X eps)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hepsT)] with t ht
  have heq : EqOn (causalKickedPrimitive T lam G K X eps) 0 (Ioo 0 t) := fun τ hτ ↦ by
    have hle : τ ≤ kickTime T eps (0 + 1) := by rw [kickTime_def]; simpa using (hτ.2.trans ht.2).le
    rw [causalKickedPrimitive_eq_sum_Icc (n := 0) hT hle]; simp
  rw [laplaceConv_congr heq, laplaceConv_zero_right]
/-- Convolving $M$ with `causalKickedPrimitive` on $(0, s)$ ($s \le t_{n+1}$) yields shifted
Heaviside steps. -/
theorem laplaceConv_causalKickedPrimitive {M K X : ℝ → ℝ} {s T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (hepsT : eps < T)
    (hsn1 : s ≤ kickTime T eps (n + 1)) (ht : t ∈ Ioo 0 s) :
    laplaceConv M (causalKickedPrimitive T lam G K X eps) t = ∑ k ∈ Finset.Icc 1 n,
      (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) *
        (Ioi (kickTime T eps k)).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hcongr : EqOn (fun τ ↦ M (t - τ) * causalKickedPrimitive T lam G K X eps τ)
      (fun τ ↦ ∑ k ∈ Finset.Icc 1 n, (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) *
        (M (t - τ) * (if kickTime T eps k < τ then K (τ - kickTime T eps k) else 0)))
      (Ioo 0 t) := fun τ hτ ↦ by
    dsimp only; rw [causalKickedPrimitive_eq_sum_Icc hT ((hτ.2.trans ht.2).le.trans hsn1),
      ← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [laplaceConv_def, setIntegral_congr_fun measurableSet_Ioo hcongr,
    (setIntegral_finset_sum_aux (Finset.Icc 1 n) fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (integrableOn_shifted_kernel hMK.memCnegOne_right hMK.memCnegOne_left
        (by rw [kickTime_def]; nlinarith) t).const_mul _).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [integral_const_mul, ← laplaceConv_def,
    laplaceConv_shifted_sonin hMK.symm (by rw [kickTime_def]; nlinarith) t]
/-- **Unconditional distributional solvability of the kicked general fractional integral
equation**. -/
theorem lineDerivOp_ofFun_laplaceConv_causalKickedPrimitive {M K X : ℝ → ℝ} {s T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hsn1 : s ≤ kickTime T eps (n + 1)) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s)
        (laplaceConv M (causalKickedPrimitive T lam G K X eps)) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  have hae : laplaceConv M (causalKickedPrimitive T lam G K X eps) =ᵐ[volume.restrict (openIoo 0 s)]
      fun t ↦ ∑ k ∈ Finset.Icc 1 n, (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) *
        (Ioi (kickTime T eps k)).indicator (fun _ ↦ (1 : ℝ)) t :=
    (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun _ ht ↦
      laplaceConv_causalKickedPrimitive hMK hT hepsT hsn1 ht
  rw [Distribution.ofFun_congr_ae hae, (ofFun_finset_sum_smul_aux (Finset.Icc 1 n)
      (fun k ↦ lam * T * G (kickTime T eps k) (X (kickTime T eps k)))
      (fun k ↦ (Ioi (kickTime T eps k)).indicator (fun _ ↦ (1 : ℝ))) fun _ _ ↦
        ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi).locallyIntegrableOn _).2,
    Distribution.lineDerivOp_eq_lineDerivCLM, map_sum, kickedImpulseDist_eq_sum hT heps0 hsn1]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, ← Distribution.lineDerivOp_eq_lineDerivCLM, lineDerivOp_ofFun_indicator_Ioi]
private lemma ae_sub_causalKickedPrimitive_eq_zero {M K Z X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsn1 : s ≤ kickTime T eps (n + 1))
    (hZ_int : IntegrableOn Z (Ioo 0 s)) (hZ_zero : Tendsto (laplaceConv K Z) (𝓝[>] 0) (𝓝 0))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv K Z) volume ⊤) =
      kickedImpulseDist s T lam G X eps) :
    Z - causalKickedPrimitive T lam G M X eps =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
  let P := causalKickedPrimitive T lam G M X eps
  have hK_int := hMK.memCnegOne_right.integrableOn_Ioo hs0.le
  have hP_int : IntegrableOn P (Ioo 0 s) :=
    integrableOn_causalKickedPrimitive_Ioo hMK.memCnegOne_left hT hepsT
  have hF1_loc : LocallyIntegrableOn (laplaceConv K Z) (openIoo 0 s) volume :=
    (IntegrableOn.laplaceConv_Ioo hK_int hZ_int).locallyIntegrableOn
  have hF2_loc : LocallyIntegrableOn (laplaceConv K P) (openIoo 0 s) volume :=
    (IntegrableOn.laplaceConv_Ioo hK_int hP_int).locallyIntegrableOn
  have hF_deriv : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s)
      (laplaceConv K Z - laplaceConv K P) volume ⊤) = 0 := by
    rw [ofFun_sub_eq hF1_loc hF2_loc, Distribution.lineDerivOp_eq_lineDerivCLM, map_sub,
      ← Distribution.lineDerivOp_eq_lineDerivCLM, ← Distribution.lineDerivOp_eq_lineDerivCLM,
      heq, lineDerivOp_ofFun_laplaceConv_causalKickedPrimitive hMK.symm hT heps0 hepsT hsn1,
      sub_self]
  have hF_zero : Tendsto (laplaceConv K Z - laplaceConv K P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.sub_def, sub_zero] using
      hZ_zero.sub (tendsto_laplaceConv_causalKickedPrimitive_zero hT hepsT)
  exact hMK.ae_eq_zero_of_laplaceConv_ae_eq_zero hs0 (hZ_int.sub hP_int)
    ((laplaceConv_sub_ae_Ioo hK_int hZ_int hP_int).trans
      (ae_eq_zero_of_lineDerivOp_ofFun_eq_zero hs0 (hF1_loc.sub hF2_loc) hF_deriv hF_zero))

/-! ### Continuous-Time Kicked Caputo, Riemann–Liouville, and GFI Uniqueness -/
/-- Continuous-time solution formula for the kicked Caputo GFD equation on $(t_n, t_{n+1}]$. -/
noncomputable def kickedCaputoSolution (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : ℝ := X0 + kickedKernelSum T lam G M X eps n t
/-- Definitional unfolding of `kickedCaputoSolution`. -/
theorem kickedCaputoSolution_def (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : kickedCaputoSolution X0 T lam G M X eps n t =
      X0 + lam * T * ∑ k ∈ Finset.Icc 1 n,
        M (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by rfl
/-- For a constant trajectory $X(t) = X_0$, $D^{t,*}_{(K)} X$ vanishes identically. -/
@[simp] theorem gfdCaputo_const (K : ℝ → ℝ) (X0 t : ℝ) : gfdCaputo K (fun _ ↦ X0) t = 0 := by
  rw [gfdCaputo_def, show deriv (fun _ : ℝ ↦ X0) = 0 from funext fun _ ↦ deriv_const _ X0,
    laplaceConv_zero_right]
/-- If $K \in C_{-1}(0, \infty)$ and $X$ is right-continuous at $0$, $(K * (X - X(0)))(t) \to 0$. -/
theorem tendsto_laplaceConv_sub_zero_of_continuousWithinAt {K X : ℝ → ℝ} (hK : MemCnegOne K)
    (hX0 : ContinuousWithinAt X (Ici 0) 0) :
    Tendsto (laplaceConv K (fun τ ↦ X τ - X 0)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let I1 : ℝ := ∫ u in Ioo (0 : ℝ) 1, ‖K u‖; have hK1 := hK.integrableOn_Ioo zero_le_one
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun u ↦ norm_nonneg (K u)
  let C : ℝ := I1 + 1; have hC_pos : 0 < C := by dsimp [C]; linarith
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousWithinAt_iff.mp hX0 (ε / C) (div_pos hε hC_pos)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun t ht_pos ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp ht_pos)] at ht_dist
  have ht1 : t < 1 := ht_dist.trans_le (min_le_left 1 δ₁)
  have htδ : t < δ₁ := ht_dist.trans_le (min_le_right 1 δ₁)
  rw [Real.dist_eq, sub_zero, laplaceConv_def]
  have hKt_int : IntegrableOn (fun τ ↦ ‖K (t - τ)‖) (Ioo 0 t) := by
    have hiv := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
      ((hK1.mono_set (Ioo_subset_Ioo_right ht1.le)).norm)).comp_sub_left t
    rw [sub_self, sub_zero] at hiv
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp hiv.symm
  have hKt_eq : (∫ τ in Ioo 0 t, ‖K (t - τ)‖) ≤ I1 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ ‖K u‖) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hcomp; rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht_pos.le, hcomp,
      intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    exact integral_norm_Ioo_le ht1.le hK1
  have hbound : (∫ τ in Ioo 0 t, ‖K (t - τ) * (X τ - X 0)‖) ≤ (ε / C) * I1 := by
    by_cases hint : IntegrableOn (fun τ ↦ ‖K (t - τ) * (X τ - X 0)‖) (Ioo 0 t)
    · refine (setIntegral_mono_on hint (hKt_int.const_mul (ε / C)) measurableSet_Ioo fun τ hτ ↦
        ?_).trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hKt_eq (div_nonneg
          hε.le hC_pos.le))
      rw [norm_mul, mul_comm (ε / C)]; exact mul_le_mul_of_nonneg_left ((hclose hτ.1.le (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2.trans htδ)).le)
        (norm_nonneg (K (t - τ)))
    · rw [integral_undef hint]; exact mul_nonneg (div_nonneg hε.le hC_pos.le) hI1_nn
  calc |∫ τ in Ioo 0 t, K (t - τ) * (X τ - X 0)|
      ≤ ∫ τ in Ioo 0 t, ‖K (t - τ) * (X τ - X 0)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ < (ε / C) * C := hbound.trans_lt
        (mul_lt_mul_of_pos_left (by dsimp [C]; linarith) (div_pos hε hC_pos))
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'
/-- **Distributional solution uniqueness for the kicked Caputo GFD equation**. -/
theorem kickedCaputo_eq_solution {M K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {X0 s T lam eps : ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s)
    (hsn : kickTime T eps n < s) (hsn1 : s ≤ kickTime T eps (n + 1))
    (hX_int : IntegrableOn X (Ioo 0 s))
    (hX_zero : Tendsto (laplaceConv K (fun τ ↦ X τ - X0)) (𝓝[>] 0) (𝓝 0))
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps n)) s))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s)
        (laplaceConv K (fun τ ↦ X τ - X0)) volume ⊤) = kickedImpulseDist s T lam G X eps) :
    X s = kickedCaputoSolution X0 T lam G M X eps n s := by
  let P := causalKickedPrimitive T lam G M X eps; let W : ℝ → ℝ := fun τ ↦ X0 + P τ
  have hXW_ae : X - W =ᵐ[volume.restrict (Ioo 0 s)] 0 := by
    rw [show X - W = (fun τ ↦ X τ - X0) - P by ext τ; dsimp [W]; ring]
    exact ae_sub_causalKickedPrimitive_eq_zero hMK hT heps0 hepsT hs0 hsn1
      (hX_int.sub (integrableOn_const_Ioo X0 0 s)) hX_zero heq
  have hzero := eq_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioc (le_max_left 0 _) (max_lt hs0 hsn)
    (hX_cont.sub (ContinuousOn.add continuousOn_const (continuousOn_causalKickedPrimitive_on
      (Ioc (max 0 (kickTime T eps n)) s) hMK.memCnegOne_left hT fun _ ht ↦
        ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.trans hsn1⟩))) hXW_ae
  rw [Pi.sub_apply, sub_eq_zero] at hzero
  simpa [W, P, causalKickedPrimitive_eq_kickedKernelSum hT hsn hsn1, kickedCaputoSolution] using
    hzero
/-- Corollary of `kickedCaputo_eq_solution` when $X$ is right-continuous at $0$. -/
theorem kickedCaputo_eq_solution_of_continuousWithinAt {M K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {s T lam eps : ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hs0 : 0 < s) (hsn : kickTime T eps n < s) (hsn1 : s ≤ kickTime T eps (n + 1))
    (hX_int : IntegrableOn X (Ioo 0 s)) (hX_zero : ContinuousWithinAt X (Ici 0) 0)
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps n)) s))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s)
        (laplaceConv K (fun τ ↦ X τ - X 0)) volume ⊤) = kickedImpulseDist s T lam G X eps) :
    X s = kickedCaputoSolution (X 0) T lam G M X eps n s :=
  kickedCaputo_eq_solution hMK hT heps0 hepsT hs0 hsn hsn1 hX_int
    (tendsto_laplaceConv_sub_zero_of_continuousWithinAt hMK.memCnegOne_right hX_zero) hX_cont heq
/-- Continuous-time solution formula for the kicked Riemann–Liouville GFD equation. -/
noncomputable def kickedRLSolution (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : ℝ := kickedKernelSum T lam G M X eps n t
/-- Definitional unfolding of `kickedRLSolution`. -/
theorem kickedRLSolution_def (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ) (eps : ℝ) (n : ℕ) (t : ℝ) :
    kickedRLSolution T lam G M X eps n t = lam * T * ∑ k ∈ Finset.Icc 1 n,
      M (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by rfl
/-- `kickedRLSolution` coincides with `kickedCaputoSolution` at initial value $X_0 = 0$. -/
theorem kickedRLSolution_eq_kickedCaputoSolution_zero (T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : kickedRLSolution T lam G M X eps n t =
      kickedCaputoSolution 0 T lam G M X eps n t := by
  rw [kickedCaputoSolution, zero_add, kickedRLSolution]
/-- **Distributional solution uniqueness for the kicked Riemann–Liouville GFD equation**. -/
theorem kickedRL_eq_solution {M K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s)
    (hsn : kickTime T eps n < s) (hsn1 : s ≤ kickTime T eps (n + 1))
    (hX_int : IntegrableOn X (Ioo 0 s)) (hX_zero : Tendsto (laplaceConv K X) (𝓝[>] 0) (𝓝 0))
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps n)) s))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv K X) volume ⊤) =
      kickedImpulseDist s T lam G X eps) : X s = kickedRLSolution T lam G M X eps n s := by
  rw [kickedRLSolution_eq_kickedCaputoSolution_zero]
  exact kickedCaputo_eq_solution (X0 := 0) hMK hT heps0 hepsT hs0 hsn hsn1 hX_int
    (by simpa only [sub_zero] using hX_zero) hX_cont (by simpa only [sub_zero] using heq)
/-- Continuous-time solution formula for the kicked general fractional integral equation. -/
noncomputable def kickedGFISolution (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ)
    (eps : ℝ) (n : ℕ) (t : ℝ) : ℝ := kickedKernelSum T lam G (deriv K) X eps n t
/-- Definitional unfolding of `kickedGFISolution`. -/
theorem kickedGFISolution_def (T lam : ℝ) (G : ℝ → ℝ → ℝ) (K X : ℝ → ℝ) (eps : ℝ) (n : ℕ)
    (t : ℝ) : kickedGFISolution T lam G K X eps n t = lam * T * ∑ k ∈ Finset.Icc 1 n,
      deriv K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) := by rfl
/-- Derivative of `kickedKernelSum T lam G K X eps n` at $s > n T - \epsilon$ is
`kickedGFISolution`. -/
theorem hasDerivAt_kickedKernelSum {s T lam eps : ℝ} {K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (hsn : kickTime T eps n < s) (hK : ∀ u > 0, DifferentiableAt ℝ K u) :
    HasDerivAt (kickedKernelSum T lam G K X eps n) (kickedGFISolution T lam G K X eps n s) s := by
  rw [show kickedKernelSum T lam G K X eps n = fun t ↦ (lam * T) * ∑ k ∈ Finset.Icc 1 n,
    K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))
    from funext (kickedKernelSum_def T lam G K X eps n), kickedGFISolution_def]
  refine HasDerivAt.const_mul (lam * T) (HasDerivAt.fun_sum fun k hk ↦ ?_)
  have hcomp := (hK _ (sub_kickTime_pos_of_lt hT hsn hk)).hasDerivAt.comp s
    ((hasDerivAt_id s).sub_const (kickTime T eps k))
  rw [mul_one] at hcomp; exact hcomp.mul_const (G (kickTime T eps k) (X (kickTime T eps k)))
/-- Pointwise derivative of `kickedKernelSum T lam G K X eps n` at $s > n T - \epsilon$. -/
theorem deriv_kickedKernelSum {s T lam eps : ℝ} {K X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (hsn : kickTime T eps n < s) (hK : ∀ u > 0, DifferentiableAt ℝ K u) :
    deriv (kickedKernelSum T lam G K X eps n) s = kickedGFISolution T lam G K X eps n s :=
  (hasDerivAt_kickedKernelSum hT hsn hK).deriv
/-- **Distributional solution uniqueness for the kicked general fractional integral equation**. -/
theorem kickedGFI_eq_solution {M K Y X : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {s T lam eps : ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hs0 : 0 < s)
    (hsn : kickTime T eps n < s) (hsn1 : s < kickTime T eps (n + 1))
    (hK : ∀ u > 0, DifferentiableAt ℝ K u)
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps (n + 1))))
    (hY_zero : Tendsto (laplaceConv M Y) (𝓝[>] 0) (𝓝 0))
    (hY_deriv : ∀ t ∈ Ioo (max 0 (kickTime T eps n)) (kickTime T eps (n + 1)),
      HasDerivAt Y (X t) t)
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 1)))
        (laplaceConv M Y) volume ⊤) = kickedImpulseDist (kickTime T eps (n + 1)) T lam G X eps) :
    X s = kickedGFISolution T lam G K X eps n s := by
  let b := kickTime T eps (n + 1); let J := Ioo (max 0 (kickTime T eps n)) b
  have hs_J : s ∈ J := ⟨max_lt hs0 hsn, hsn1⟩
  have hYW_ae := ae_sub_causalKickedPrimitive_eq_zero hMK.symm hT heps0 hepsT (hs0.trans hsn1)
    le_rfl hY_int hY_zero heq
  have hY_cont : ContinuousOn Y J := fun t ht ↦ (hY_deriv t ht).continuousAt.continuousWithinAt
  have heq_J := eqOn_zero_of_ae_eq_zero_Ioo_of_continuousOn_Ioo (le_max_left 0 _)
    ((max_lt hs0 hsn).trans hsn1) (hY_cont.sub
      (continuousOn_causalKickedPrimitive_on J hMK.memCnegOne_right hT fun _ ht ↦
        ⟨(le_max_right 0 _).trans_lt ht.1, ht.2.le⟩)) hYW_ae
  refine (hY_deriv s hs_J).unique ((hasDerivAt_kickedKernelSum hT hsn hK).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs_J.1 hs_J.2] with t ht
  have hsub := heq_J ht; rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hsub
  exact hsub.trans
    (causalKickedPrimitive_eq_kickedKernelSum hT ((le_max_right 0 _).trans_lt ht.1) ht.2.le)

/-! ### Global Causal Trajectory and Unconditional Distributional Solvability -/
/-- Recursive pre-kick state sequence $X(m T - \epsilon)$ determined causally by earlier kicks. -/
noncomputable def kickedPreKickSeq (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps : ℝ) : ℕ → ℝ
  | m => X0 + lam * T * ∑ k ∈ (Finset.Icc 1 (m - 1)).attach,
      W (((m - k.1 : ℕ) : ℝ) * T) * G (kickTime T eps k.1) (kickedPreKickSeq X0 T lam G W eps k.1)
decreasing_by have hk := Finset.mem_Icc.mp k.2; omega
/-- Unfolding recurrence for `kickedPreKickSeq`. -/
theorem kickedPreKickSeq_apply (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps : ℝ) (m : ℕ) :
    kickedPreKickSeq X0 T lam G W eps m = X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
      W (((m - k : ℕ) : ℝ) * T) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k) := by
  conv_lhs => rw [kickedPreKickSeq]
  rw [Finset.sum_attach (Finset.Icc 1 (m - 1)) fun k ↦
    W (((m - k : ℕ) : ℝ) * T) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k)]
/-- At $m = 0$, `kickedPreKickSeq` equals $X_0$. -/
@[simp, grind =] theorem kickedPreKickSeq_zero (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (eps : ℝ) : kickedPreKickSeq X0 T lam G W eps 0 = X0 := by rw [kickedPreKickSeq_apply]; simp
/-- Before the first kick ($m = 1$), `kickedPreKickSeq` equals the initial value $X_0$. -/
@[simp, grind =] theorem kickedPreKickSeq_one (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (eps : ℝ) : kickedPreKickSeq X0 T lam G W eps 1 = X0 := by rw [kickedPreKickSeq_apply]; simp
/-- Global causal continuous-time kicked trajectory superposing $X_0$ and past kick responses. -/
noncomputable def causalKickedTrajectory (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (eps t : ℝ) : ℝ := X0 + lam * T * ∑' k : ℕ, if 1 ≤ k ∧ kickTime T eps k < t then
  W (t - kickTime T eps k) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k) else 0
/-- Definitional unfolding of `causalKickedTrajectory`. -/
theorem causalKickedTrajectory_def (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (eps t : ℝ) :
    causalKickedTrajectory X0 T lam G W eps t = X0 + lam * T * ∑' k : ℕ,
      if 1 ≤ k ∧ kickTime T eps k < t then
        W (t - kickTime T eps k) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k)
      else 0 := by rfl
/-- For $T > 0$ and $t \le (n + 1) T - \epsilon$, `causalKickedTrajectory` truncates to
$k \in [1, n]$. -/
theorem causalKickedTrajectory_eq_sum_Icc {X0 T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (ht : t ≤ ((n + 1 : ℕ) : ℝ) * T - eps) :
    causalKickedTrajectory X0 T lam G W eps t = X0 + lam * T * ∑ k ∈ Finset.Icc 1 n,
      if kickTime T eps k < t then
        W (t - kickTime T eps k) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k)
      else 0 := by rw [causalKickedTrajectory_def, tsum_kick_eq_sum_Icc hT ht]
/-- On $n T - \epsilon < t \le (n + 1) T - \epsilon$, `causalKickedTrajectory` sums over
$1 \le k \le n$. -/
theorem causalKickedTrajectory_eq_sum_of_mem_kickInterval {X0 T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {W : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (ht_gt : (n : ℝ) * T - eps < t)
    (ht_le : t ≤ ((n + 1 : ℕ) : ℝ) * T - eps) :
    causalKickedTrajectory X0 T lam G W eps t = X0 + lam * T * ∑ k ∈ Finset.Icc 1 n,
      W (t - kickTime T eps k) * G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k) := by
  rw [causalKickedTrajectory_eq_sum_Icc hT ht_le]
  refine congrArg (X0 + lam * T * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  simp [show kickTime T eps k < t by rw [kickTime_def]; nlinarith]
/-- At each kick instant $t = m T - \epsilon$ ($m \ge 1$), `causalKickedTrajectory` equals
`kickedPreKickSeq`. -/
@[simp] theorem causalKickedTrajectory_kickTime {X0 T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
    {m : ℕ} (hT : 0 < T) (hm : 1 ≤ m) :
    causalKickedTrajectory X0 T lam G W eps (kickTime T eps m) =
      kickedPreKickSeq X0 T lam G W eps m := by
  have hgt : ((m - 1 : ℕ) : ℝ) * T - eps < kickTime T eps m := by
    rw [kickTime_def, Nat.cast_sub hm, Nat.cast_one]; linarith
  rw [causalKickedTrajectory_eq_sum_of_mem_kickInterval hT hgt
    (by rw [Nat.sub_add_cancel hm, kickTime_def]), kickedPreKickSeq_apply]
  exact congrArg (X0 + lam * T * ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [sub_kickTime_at_preKick ((Finset.mem_Icc.mp hk).2.trans (Nat.sub_le m 1))])
private lemma causalKickedTrajectory_sub_eq_primitive {X0 T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {W : ℝ → ℝ} (hT : 0 < T) (t : ℝ) : let X := causalKickedTrajectory X0 T lam G W eps
    X t - X0 = causalKickedPrimitive T lam G W X eps t := by
  intro X; dsimp only [X]; rw [causalKickedTrajectory_def, add_sub_cancel_left,
    causalKickedPrimitive_def]; congr 1; refine tsum_congr fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ kickTime T eps k < t
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      causalKickedTrajectory_kickTime hT h.1]
  · simp [h]
/-- For $T > 0$ and $t \le T - \epsilon$, `causalKickedTrajectory` equals $X_0$. -/
theorem causalKickedTrajectory_eq_of_le_first_kick {X0 T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {W : ℝ → ℝ} (hT : 0 < T) (ht : t ≤ T - eps) :
    causalKickedTrajectory X0 T lam G W eps t = X0 := by
  rw [causalKickedTrajectory_eq_sum_Icc (n := 0) hT (by simpa using ht)]; simp
/-- On $n T - \epsilon < t \le (n + 1) T - \epsilon$, `causalKickedTrajectory` satisfies
`kickedCaputoSolution`. -/
theorem causalKickedTrajectory_eq_kickedCaputoSolution {X0 T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {M : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (ht_gt : (n : ℝ) * T - eps < t)
    (ht_le : t ≤ ((n + 1 : ℕ) : ℝ) * T - eps) : causalKickedTrajectory X0 T lam G M eps t =
      kickedCaputoSolution X0 T lam G M (causalKickedTrajectory X0 T lam G M eps) eps n t := by
  rw [causalKickedTrajectory_eq_sum_of_mem_kickInterval hT ht_gt ht_le, kickedCaputoSolution_def]
  exact congrArg (X0 + lam * T * ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hk).1])
/-- At $X_0 = 0$, `causalKickedTrajectory` satisfies `kickedRLSolution` on $(t_n, t_{n+1}]$. -/
theorem causalKickedTrajectory_zero_eq_kickedRLSolution {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {M : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (ht_gt : (n : ℝ) * T - eps < t)
    (ht_le : t ≤ ((n + 1 : ℕ) : ℝ) * T - eps) : causalKickedTrajectory 0 T lam G M eps t =
      kickedRLSolution T lam G M (causalKickedTrajectory 0 T lam G M eps) eps n t := by
  rw [kickedRLSolution_eq_kickedCaputoSolution_zero]
  exact causalKickedTrajectory_eq_kickedCaputoSolution hT ht_gt ht_le
/-- With kernel `deriv K` and $X_0 = 0$, `causalKickedTrajectory` satisfies
`kickedGFISolution`. -/
theorem causalKickedTrajectory_zero_eq_kickedGFISolution {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ} {n : ℕ} (hT : 0 < T) (ht_gt : (n : ℝ) * T - eps < t)
    (ht_le : t ≤ ((n + 1 : ℕ) : ℝ) * T - eps) : causalKickedTrajectory 0 T lam G (deriv K) eps t =
      kickedGFISolution T lam G K (causalKickedTrajectory 0 T lam G (deriv K) eps) eps n t := by
  rw [kickedGFISolution]; exact causalKickedTrajectory_zero_eq_kickedRLSolution hT ht_gt ht_le
/-- On $(t_n, t_{n+1})$, `causalKickedPrimitive` has derivative
`causalKickedTrajectory 0 T lam G (deriv K) eps`. -/
theorem hasDerivAt_causalKickedPrimitive {T lam eps t : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (hK : ∀ u > 0, DifferentiableAt ℝ K u) (ht_gt : kickTime T eps n < t)
    (ht_lt : t < kickTime T eps (n + 1)) : let X := causalKickedTrajectory 0 T lam G (deriv K) eps
    HasDerivAt (causalKickedPrimitive T lam G K X eps) (X t) t := by
  intro X; have hd := (hasDerivAt_kickedKernelSum (X := X) (G := G) (lam := lam) hT ht_gt hK)
    |>.congr_of_eventuallyEq ((Filter.Eventually.mono (Ioo_mem_nhds ht_gt ht_lt) fun _ hu ↦
      causalKickedPrimitive_eq_kickedKernelSum hT hu.1 hu.2.le))
  rwa [← causalKickedTrajectory_zero_eq_kickedGFISolution hT ht_gt ht_lt.le] at hd
/-- For $W \in C_{-1}(0, \infty)$, $T > 0$, and $\epsilon < T$, `causalKickedTrajectory` is in
$L^1(0, s)$. -/
theorem integrableOn_causalKickedTrajectory_Ioo {X0 s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
    (hW : MemCnegOne W) (hT : 0 < T) (hepsT : eps < T) :
    IntegrableOn (causalKickedTrajectory X0 T lam G W eps) (Ioo 0 s) := by
  let X := causalKickedTrajectory X0 T lam G W eps
  have hfn : X = (fun _ ↦ X0) + causalKickedPrimitive T lam G W X eps := by
    ext t; dsimp [Pi.add_apply]; linarith [causalKickedTrajectory_sub_eq_primitive (X0 := X0)
      (lam := lam) (G := G) (W := W) (eps := eps) hT t]
  change IntegrableOn X (Ioo 0 s); rw [hfn]
  exact (integrableOn_const_Ioo X0 0 s).add (integrableOn_causalKickedPrimitive_Ioo hW hT hepsT)
/-- For $T > 0$ and $\epsilon < T$, `laplaceConv K (causalKickedTrajectory ... - X0)` tends to
$0$ at $0^+$. -/
theorem tendsto_laplaceConv_causalKickedTrajectory_sub_zero {X0 T lam eps : ℝ} {G : ℝ → ℝ → ℝ}
    {K W : ℝ → ℝ} (hT : 0 < T) (hepsT : eps < T) :
    Tendsto (laplaceConv K (fun τ ↦ causalKickedTrajectory X0 T lam G W eps τ - X0))
      (𝓝[>] 0) (𝓝 0) := by
  rw [show (fun τ ↦ causalKickedTrajectory X0 T lam G W eps τ - X0) =
    causalKickedPrimitive T lam G W (causalKickedTrajectory X0 T lam G W eps) eps
    from funext (causalKickedTrajectory_sub_eq_primitive hT)]
  exact tendsto_laplaceConv_causalKickedPrimitive_zero hT hepsT
/-- For $W \in C_{-1}(0, \infty)$, `causalKickedTrajectory` is continuous on
$(\max(0, t_n), s]$. -/
theorem continuousOn_causalKickedTrajectory_Ioc {X0 s T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
    {n : ℕ} (hW : MemCnegOne W) (hT : 0 < T) (hsn : kickTime T eps n < s)
    (hsn1 : s ≤ kickTime T eps (n + 1)) :
    ContinuousOn (causalKickedTrajectory X0 T lam G W eps) (Ioc (max 0 (kickTime T eps n)) s) := by
  have _ := hsn; let X := causalKickedTrajectory X0 T lam G W eps
  have hcont : ContinuousOn (fun τ ↦ X0 + causalKickedPrimitive T lam G W X eps τ)
      (Ioc (max 0 (kickTime T eps n)) s) :=
    continuousOn_const.add (continuousOn_causalKickedPrimitive_on
      (Ioc (max 0 (kickTime T eps n)) s) hW hT fun _ hτ ↦
        ⟨(le_max_right 0 _).trans_lt hτ.1, hτ.2.trans hsn1⟩)
  exact hcont.congr fun τ _ ↦ by
    dsimp only
    linarith [causalKickedTrajectory_sub_eq_primitive (X0 := X0) (lam := lam) (G := G)
      (W := W) (eps := eps) hT τ]
/-- Convolving $K$ with $X - X_0$ for `causalKickedTrajectory` yields shifted Heaviside steps on
$(0, s)$. -/
theorem laplaceConv_causalKickedTrajectory_sub {M K : ℝ → ℝ} {X0 s T lam eps t : ℝ}
    {G : ℝ → ℝ → ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (hepsT : eps < T)
    (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps) (ht : t ∈ Ioo 0 s) :
    let X := causalKickedTrajectory X0 T lam G M eps
    laplaceConv K (fun τ ↦ X τ - X0) t = ∑ k ∈ Finset.Icc 1 n,
      (lam * T * G (kickTime T eps k) (X (kickTime T eps k))) *
        (Ioi (kickTime T eps k)).indicator (fun _ ↦ (1 : ℝ)) t := by
  intro X; rw [show (fun τ ↦ X τ - X0) = causalKickedPrimitive T lam G M X eps
    from funext (causalKickedTrajectory_sub_eq_primitive hT)]
  exact laplaceConv_causalKickedPrimitive hMK.symm hT hepsT hsn1 ht
/-- **Unconditional distributional solvability of the kicked Caputo equation on $(0, s)$**. -/
theorem lineDerivOp_ofFun_laplaceConv_causalKickedTrajectory_sub {M K : ℝ → ℝ} {X0 s T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps) :
    let X := causalKickedTrajectory X0 T lam G M eps
    ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv K (fun τ ↦ X τ - X0)) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  intro X; rw [show (fun τ ↦ X τ - X0) = causalKickedPrimitive T lam G M X eps
    from funext (causalKickedTrajectory_sub_eq_primitive hT)]
  exact lineDerivOp_ofFun_laplaceConv_causalKickedPrimitive hMK.symm hT heps0 hepsT hsn1
/-- **Unconditional distributional solvability of the kicked Riemann–Liouville equation**. -/
theorem lineDerivOp_ofFun_laplaceConv_causalKickedTrajectory_zero {M K : ℝ → ℝ} {s T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {n : ℕ} (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hsn1 : s ≤ ((n + 1 : ℕ) : ℝ) * T - eps) :
    let X := causalKickedTrajectory 0 T lam G M eps
    ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv K X) volume ⊤) =
      kickedImpulseDist s T lam G X eps := by
  simpa only [sub_zero] using
    lineDerivOp_ofFun_laplaceConv_causalKickedTrajectory_sub (X0 := 0) hMK hT heps0 hepsT hsn1

/-! ### Counterexamples to the Unshifted Upper Interval Bound $n T < t < (n + 1) T$ -/
private lemma sum_Icc_succ_sub_sum_Icc (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) - (∑ k ∈ Finset.Icc 1 n, f k) = f (n + 1) := by
  have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp), add_sub_cancel_right]
private lemma isSoninPair_half_self :
    IsSoninPair (powerKernel (1 / 2)) (powerKernel (1 / 2)) := by
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    isSoninPair_powerKernel (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
private lemma paper_interval_bounds {T eps s : ℝ} {n : ℕ} (hepsT : eps < T)
    (hs_gt : kickTime T eps (n + 1) < s) (hs_lt : s < ((n + 1 : ℕ) : ℝ) * T) :
    (n : ℝ) * T < s ∧ s < kickTime T eps (n + 2) := by
  refine ⟨?_, ?_⟩
  · simpa using
      (pred_mul_lt_kickTime (T := T) (eps := eps) (m := n + 1) (by omega) hepsT).trans hs_gt
  · rw [kickTime_def, show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]; linarith
/-- **Genuine-carrier counterexample refuting the unshifted interval $n T < t < (n + 1) T$ for
kicked Riemann–Liouville and Caputo equations** on $(h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$. -/
theorem not_kickedRL_paper_interval {T lam eps s : ℝ} {n : ℕ} (hT : 0 < T) (hlam : lam ≠ 0)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs_gt : kickTime T eps (n + 1) < s)
    (hs_lt : s < ((n + 1 : ℕ) : ℝ) * T) :
    let M := powerKernel (1 / 2); let K := powerKernel (1 / 2); let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let X := causalKickedTrajectory 0 T lam G M eps
    IsSoninPair M K ∧ ((n : ℝ) * T < s ∧ s < ((n + 1 : ℕ) : ℝ) * T) ∧ s < kickTime T eps (n + 2) ∧
      X 0 = 0 ∧ IntegrableOn X (Ioo 0 s) ∧ Tendsto (laplaceConv K X) (𝓝[>] 0) (𝓝 0) ∧
      ContinuousOn X (Ioc (kickTime T eps (n + 1)) s) ∧
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 2)))
          (laplaceConv K X) volume ⊤) = kickedImpulseDist (kickTime T eps (n + 2)) T lam G X eps ∧
      X s ≠ kickedRLSolution T lam G M X eps n s ∧
      X s ≠ kickedCaputoSolution (X 0) T lam G M X eps n s := by
  intro M K G X; rcases paper_interval_bounds hepsT hs_gt hs_lt with ⟨hsn_paper, hsn2⟩
  have hX0 : X 0 = 0 := causalKickedTrajectory_eq_of_le_first_kick hT (by linarith)
  have ht1_nn : 0 ≤ kickTime T eps (n + 1) := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [kickTime_def]; nlinarith
  have hXs := causalKickedTrajectory_zero_eq_kickedRLSolution (G := G) (M := M) (lam := lam)
    hT hs_gt hsn2.le
  have hM_pos : 0 < M (s - kickTime T eps (n + 1)) := by
    dsimp [M]; rw [powerKernel_def]
    exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_gt) _) (Real.Gamma_pos_of_pos (by norm_num))
  have hne_rl : X s ≠ kickedRLSolution T lam G M X eps n s := fun heq ↦ by
    have hdiff : kickedRLSolution T lam G M X eps (n + 1) s -
        kickedRLSolution T lam G M X eps n s = 0 := by
      dsimp [X] at heq; rw [← hXs, heq, sub_self]
    rw [kickedRLSolution_def, kickedRLSolution_def, ← mul_sub, sum_Icc_succ_sub_sum_Icc,
      mul_one] at hdiff; exact mul_ne_zero (mul_ne_zero hlam hT.ne') hM_pos.ne' hdiff
  refine ⟨isSoninPair_half_self, ⟨hsn_paper, hs_lt⟩, hsn2, hX0,
    integrableOn_causalKickedTrajectory_Ioo isSoninPair_half_self.memCnegOne_left hT hepsT,
    by
      simpa only [sub_zero] using tendsto_laplaceConv_causalKickedTrajectory_sub_zero
        (X0 := 0) (K := K) (W := M) (lam := lam) (G := G) hT hepsT,
    by
      simpa only [max_eq_right ht1_nn] using continuousOn_causalKickedTrajectory_Ioc
        (X0 := 0) (lam := lam) (G := G) isSoninPair_half_self.memCnegOne_left hT hs_gt hsn2.le,
    lineDerivOp_ofFun_laplaceConv_causalKickedTrajectory_zero isSoninPair_half_self hT heps0
      hepsT le_rfl, hne_rl, ?_⟩
  rw [hX0, ← kickedRLSolution_eq_kickedCaputoSolution_zero]; exact hne_rl
/-- **Genuine-carrier counterexample refuting the unshifted interval $n T < t < (n + 1) T$ for
kicked general fractional integral equations** on $(h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$. -/
theorem not_kickedGFI_paper_interval {T lam eps s : ℝ} {n : ℕ} (hT : 0 < T) (hlam : lam ≠ 0)
    (heps0 : 0 < eps) (hepsT : eps < T) (hs_gt : kickTime T eps (n + 1) < s)
    (hs_lt : s < ((n + 1 : ℕ) : ℝ) * T) :
    let M := powerKernel (1 / 2); let K := powerKernel (1 / 2); let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let X := causalKickedTrajectory 0 T lam G (deriv K) eps
    let Y := causalKickedPrimitive T lam G K X eps
    IsSoninPair M K ∧ (∀ u > 0, DifferentiableAt ℝ K u) ∧
      ((n : ℝ) * T < s ∧ s < ((n + 1 : ℕ) : ℝ) * T) ∧ s < kickTime T eps (n + 2) ∧
      IntegrableOn Y (Ioo 0 (kickTime T eps (n + 2))) ∧ Tendsto (laplaceConv M Y) (𝓝[>] 0) (𝓝 0) ∧
      (∀ t ∈ Ioo (kickTime T eps (n + 1)) (kickTime T eps (n + 2)), HasDerivAt Y (X t) t) ∧
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 2)))
          (laplaceConv M Y) volume ⊤) = kickedImpulseDist (kickTime T eps (n + 2)) T lam G X eps ∧
      X s ≠ kickedGFISolution T lam G K X eps n s := by
  intro M K G X Y; rcases paper_interval_bounds hepsT hs_gt hs_lt with ⟨hsn_paper, hsn2⟩
  have hK_diff : ∀ u > 0, DifferentiableAt ℝ K u := fun u hu ↦
    ((contDiffOn_powerKernel_Ioi (1 / 2)).contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt
      (by simp)
  have hdK_neg : deriv K (s - kickTime T eps (n + 1)) < 0 := by
    let u : ℝ := s - kickTime T eps (n + 1); have hu : 0 < u := sub_pos.mpr hs_gt
    have hd : HasDerivAt K (((1 / 2 - 1 : ℝ) * u ^ ((1 / 2 - 1 : ℝ) - 1)) /
        Real.Gamma (1 / 2)) u := by
      rw [show K = fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)
        from funext (powerKernel_def (1 / 2))]
      exact (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).div_const (Real.Gamma (1 / 2))
    rw [show deriv K (s - kickTime T eps (n + 1)) = deriv K u from rfl, hd.deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hu _))
      (Real.Gamma_pos_of_pos (by norm_num))
  have hXs := causalKickedTrajectory_zero_eq_kickedGFISolution (G := G) (K := K) (lam := lam)
    hT hs_gt hsn2.le
  refine ⟨isSoninPair_half_self, hK_diff, ⟨hsn_paper, hs_lt⟩, hsn2,
    integrableOn_causalKickedPrimitive_Ioo isSoninPair_half_self.memCnegOne_right hT hepsT,
    tendsto_laplaceConv_causalKickedPrimitive_zero hT hepsT,
    fun t ht ↦ hasDerivAt_causalKickedPrimitive hT hK_diff ht.1 ht.2,
    lineDerivOp_ofFun_laplaceConv_causalKickedPrimitive isSoninPair_half_self hT heps0 hepsT le_rfl,
    fun heq ↦ ?_⟩
  have hdiff : kickedGFISolution T lam G K X eps (n + 1) s -
      kickedGFISolution T lam G K X eps n s = 0 := by
    dsimp [X] at heq; rw [← hXs, heq, sub_self]
  rw [kickedGFISolution_def, kickedGFISolution_def, ← mul_sub, sum_Icc_succ_sub_sum_Icc,
    mul_one] at hdiff; exact mul_ne_zero (mul_ne_zero hlam hT.ne') hdK_neg.ne hdiff

end Papers.arxiv_2510_17806
