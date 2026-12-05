module

/- Source paper attribution (adapted work):
   Adapted from: David Loeffler and Michael Stoll, "Formalizing zeta and L-functions in Lean",
   arXiv:2503.00959, https://arxiv.org/abs/2503.00959 (Annals of Formalized Mathematics 1,
   2025, DOI https://doi.org/10.46298/afm.15328). Original paper copyright (c) 2025 David
   Loeffler and Michael Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: AI-generated Lean 4
   formalization adapted from the source article; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Totalized Functions, $\zeta(1)$, and the Section 5 Integral Erratum

Formalization of Section 5 of David Loeffler and Michael Stoll, *Formalizing zeta and
L-functions in Lean* (`arXiv:2503.00959`, DOI `https://doi.org/10.46298/afm.15328`,
`lean_zeta_func.tex`, lines 268–293), together with the formal
counterexample and repair for the omitted Haar factor $1/t$ in the displayed integral for
$\Lambda_0(s)$ on line 283:

1. **Naive vs. valid Riemann hypothesis**: equivalence between `NaiveRiemannHypothesis z` (all
   non-trivial zeros have $\mathrm{Re}(s) = 1/2$) and `_root_.RiemannHypothesis` whenever
   `z = riemannZeta` (or any totalization with `z 1 ≠ 0`), versus the counterexample showing that
   redefining `z 1 = 0` makes `NaiveRiemannHypothesis z` unconditionally false.
2. **Three-step construction of `riemannZeta`**:
   - Step 1: entirety of `completedRiemannZeta₀` and its repaired integral formula
     $\Lambda_0(s) = \int_1^\infty (t^{s/2 - 1} + t^{(1-s)/2 - 1}) \frac{\theta(i t) - 1}{2}\,dt$
     (with Haar measure $\mathrm{d}t / t$).
   - Step 2: $\Lambda(s) = \Lambda_0(s) - 1/s - 1/(1 - s)$, with $\Lambda(1) = \Lambda_0(1) - 1$
     via $1/0 = 0$.
   - Step 3: $\zeta(s) = \frac{\pi^{s/2}}{\Gamma(s/2)} \Lambda(s)$ for $s \ne 0$.
3. **Asymptotics at $s = 1$ and explicit value $\zeta(1)$**:
   $\Lambda_0(1) - 1 = \lim_{s \to 1} (\zeta(s) - \frac{\pi^{s/2}}{(s - 1)\Gamma(s/2)}) =
   \frac{1}{2}(\gamma - \log(4\pi)) \ne 0$, together with the tight numerical enclosure
   $-0.985 < \mathrm{Re}(\zeta(1)) < -0.9729$ (the paper's *"about $-0.98$"*).
4. **Section 5 Erratum (line 283)**: the source formula
   $\Lambda_0(s) = \int_1^\infty (t^{s/2} + t^{(1-s)/2}) \frac{\theta(it) - 1}{2}\,dt$
   omits $1/t$; we prove strictly that at $s = 1$ both the real-valued and complex-valued verbatim
   integrals satisfy $\mathrm{Re}(\text{RHS}(1)) > 0.0275 > 0.0271 > \mathrm{Re}(\Lambda_0(1))$.

## Main declarations

- `NaiveRiemannHypothesis`, `naiveRiemannHypothesis_def`,
  `naiveRiemannHypothesis_iff_riemannHypothesis`, `not_naiveRiemannHypothesis_update_one_zero`:
  formalization of the totalized Riemann hypothesis pitfall from Section 5.
- `completedRiemannZeta_three_steps`, `completedRiemannZeta0_integral_repaired`: the three-step
  construction and repaired `dt/t` integral identity for $\Lambda_0(s)$.
- `completedRiemannZeta_one_eq_sub_one`, `tendsto_riemannZeta_sub_pi_cpow_div_gamma`,
  `riemannZeta_one_formula_and_nonzero`, `riemannZeta_one_re_bounds`: the punctured limit, exact
  formula $\frac{1}{2}(\gamma - \log 4\pi) \ne 0$, and numerical enclosure $(-0.985, -0.9729)$.
- `jacobiTheta_it_sub_one_re_ge`, `integrableOn_errata_real`,
  `completedRiemannZeta0_one_re_lt`, `errata_line283_real_integral_ne`,
  `errata_line283_complex_integral_ne`: compiling counterexamples disproving line 283 verbatim.

## Source correspondence

- `lean_zeta_func.tex` Section 5 (lines 270–279): `NaiveRiemannHypothesis`,
  `naiveRiemannHypothesis_iff_riemannHypothesis`, `not_naiveRiemannHypothesis_update_one_zero`.
- `lean_zeta_func.tex` Section 5 (lines 280–287): `completedRiemannZeta_three_steps`,
  `completedRiemannZeta0_integral_repaired`.
- `lean_zeta_func.tex` Section 5 (lines 288–291): `completedRiemannZeta_one_eq_sub_one`,
  `tendsto_riemannZeta_sub_pi_cpow_div_gamma`, `riemannZeta_one_formula_and_nonzero`,
  `riemannZeta_one_re_bounds`.
- `lean_zeta_func.tex` Section 5 Erratum (line 283): `errata_line283_real_integral_ne`,
  `errata_line283_complex_integral_ne`.

## Formalization Notes

Line 283 of `lean_zeta_func.tex` (`arXiv:2503.00959`) omits the Haar factor $1/t$ in the
integrand for $\Lambda_0(s)$; see `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Real Filter MeasureTheory Set Topology
open scoped Real

namespace Arxiv250300959

section TotalizationPitfall

/-- The naive formulation of the Riemann hypothesis for an arbitrary totalized zeta function
$z : \mathbb{C} \to \mathbb{C}$ (Section 5, lines 274–276): every $s \in \mathbb{C}$ that is not a
strictly negative even integer and satisfies $z(s) = 0$ has $\mathrm{Re}(s) = 1 / 2$. -/
def NaiveRiemannHypothesis (z : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (¬ ∃ n : ℕ, s = -2 * (n + 1)) → z s = 0 → s.re = 1 / 2

/-- Definitional equality for `NaiveRiemannHypothesis`. -/
lemma naiveRiemannHypothesis_def (z : ℂ → ℂ) :
    NaiveRiemannHypothesis z =
      ∀ s : ℂ, (¬ ∃ n : ℕ, s = -2 * (n + 1)) → z s = 0 → s.re = 1 / 2 :=
  rfl

/-- For Mathlib's `riemannZeta` (where `riemannZeta 1 ≠ 0`), `NaiveRiemannHypothesis riemannZeta`
is equivalent to `_root_.RiemannHypothesis`. -/
theorem naiveRiemannHypothesis_iff_riemannHypothesis :
    NaiveRiemannHypothesis riemannZeta ↔ _root_.RiemannHypothesis := by
  refine ⟨fun h s hz htriv hs1 ↦ h s htriv hz, fun h s htriv hz ↦ ?_⟩
  rcases eq_or_ne s 1 with rfl | hs1
  · exact absurd hz riemannZeta_one_ne_zero
  · exact h s hz htriv hs1

/-- **Totalization pitfall** (Section 5, lines 278–279): if a totalized version of $\zeta$
assigns the junk value $0$ at $s = 1$, then `NaiveRiemannHypothesis` becomes unconditionally
false under standard Lean axioms, regardless of the true Riemann hypothesis. -/
theorem not_naiveRiemannHypothesis_update_one_zero :
    ¬ NaiveRiemannHypothesis (Function.update riemannZeta 1 0) := by
  intro h
  have htriv : ¬ ∃ n : ℕ, (1 : ℂ) = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hre := h 1 htriv (Function.update_self 1 0 riemannZeta)
  norm_num at hre

end TotalizationPitfall

section ThreeStepConstructionAndZetaOne

/-- **The three-step construction of `riemannZeta`** (Section 5, lines 281–287):
1. `completedRiemannZeta₀` is entire;
2. `completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)` for all $s$;
3. for $s \ne 0$, `riemannZeta s = (π^(s/2) / Γ(s/2)) * completedRiemannZeta s`. -/
theorem completedRiemannZeta_three_steps :
    Differentiable ℂ completedRiemannZeta₀ ∧
      (∀ s : ℂ, completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) ∧
      (∀ s : ℂ, s ≠ 0 →
        riemannZeta s =
          (Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2) * completedRiemannZeta s) := by
  refine ⟨differentiable_completedZeta₀, completedRiemannZeta_eq, fun s hs ↦ ?_⟩
  rw [riemannZeta_def_of_ne_zero hs, Gammaℝ_def]
  have hpow : (Real.pi : ℂ) ^ (-s / 2) = ((Real.pi : ℂ) ^ (s / 2))⁻¹ := by
    rw [← cpow_neg, neg_div]
  rw [hpow, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_comm (completedRiemannZeta s)]
  ring

private lemma jacobiTheta_it_eq (t : ℝ) :
    jacobiTheta (Complex.I * t) =
      ((HurwitzZeta.hurwitzEvenFEPair 0).f t : ℂ) := by
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
  rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero,
    HurwitzZeta.cosKernel_def, jacobiTheta_eq_jacobiTheta₂, ofReal_zero]

/-- **Repaired integral formula for `completedRiemannZeta₀`** (repairing Section 5, line 283):
for every $s \in \mathbb{C}$,
$$\Lambda_0(s) = \int_1^\infty \left(t^{s/2 - 1} + t^{(1-s)/2 - 1}\right)
  \frac{\theta(i t) - 1}{2}\,\mathrm{d}t.$$ -/
theorem completedRiemannZeta0_integral_repaired (s : ℂ) :
    completedRiemannZeta₀ s =
      ∫ t in Set.Ioi (1 : ℝ),
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) *
          ((jacobiTheta (Complex.I * t) - 1) / 2) := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let s' := s / 2
  have hs_symm : (1 - s) / 2 = 1 / 2 - s' := by
    simp only [s']
    ring
  have hm_eq : completedRiemannZeta₀ s =
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s' - 1) * P.f_modif t) / 2 := rfl
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s' - 1) * P.f_modif t) (Set.Ioi 0) :=
    (mellinConvergent_of_isBigO_rpow P.hf_modif_int
      (by simpa using P.hf_modif_top _) (exists_gt s'.re).choose_spec
      ((P.isStrongFEPair_toStrongFEPair).hf_zero _)
      (exists_lt s'.re).choose_spec)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s' - 1) * P.f_modif t) =
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s' - 1) * P.f_modif t) +
        (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s' - 1) * P.f_modif t) := by
    have hunion : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) \ {1} := by
      ext t
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨ht0, ht1⟩ | ht1)
        · exact ⟨ht0, ht1.ne⟩
        · exact ⟨zero_lt_one.trans ht1, ht1.ne'⟩
      · rintro ⟨ht0, ht1⟩
        rcases lt_or_gt_of_ne ht1 with hlt | hgt
        · exact Or.inl ⟨ht0, hlt⟩
        · exact Or.inr hgt
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht1.2 (le_of_lt ht2)
    have hint_diff : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s' - 1) * P.f_modif t)
        (Set.Ioi 0 \ {1}) := hint.mono_set Set.sdiff_subset
    have hset' : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s' - 1) * P.f_modif t) =
        ∫ t in Set.Ioi (0 : ℝ) \ {1}, (t : ℂ) ^ (s' - 1) * P.f_modif t := by
      refine (MeasureTheory.setIntegral_congr_set ?_).symm
      rw [MeasureTheory.ae_eq_set]
      have hempty : (Set.Ioi (0 : ℝ) \ {1}) \ Set.Ioi 0 = ∅ :=
        Set.sdiff_eq_empty.mpr Set.sdiff_subset
      have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioi (0 : ℝ) \ {1}) ⊆ ({1} : Set ℝ) := fun x hx ↦ by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hx
        exact hx.2 hx.1
      exact ⟨by rw [hempty, measure_empty], measure_mono_null hsub Real.volume_singleton⟩
    rw [hset', ← hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_diff.mono_set (hunion ▸ Set.subset_union_left))
        (hint_diff.mono_set (hunion ▸ Set.subset_union_right)),
      add_comm]
  have hIoo_eq : (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s' - 1) * P.f_modif t) =
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((1 - s) / 2 - 1) * P.f_modif t := by
    let g : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) P.f_modif
    have hcomp := mellin_comp_inv g (s' - 1 / 2)
    have hneg : -(s' - 1 / 2) = (1 - s) / 2 := by
      rw [hs_symm]
      ring
    have hfe : ∀ t : ℝ, 0 < t →
        P.f_modif t⁻¹ = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * P.f_modif t := by
      intro t ht0
      have h1 := P.hf_modif_FE t ht0
      simp only [one_div, smul_eq_mul, P] at h1
      have hsymm : P.g_modif t = P.f_modif t := by
        simp only [WeakFEPair.g_modif, WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair,
          Function.comp_apply, ite_true, inv_one, HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
      rw [hsymm] at h1
      simpa [P, HurwitzZeta.hurwitzEvenFEPair] using h1
    have hm1 : mellin g (-(s' - 1 / 2)) =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ ((1 - s) / 2 - 1) * P.f_modif t := by
      rw [hneg]
      simp only [mellin, smul_eq_mul, g]
      have heq_fn : Set.EqOn
          (fun t : ℝ ↦ (t : ℂ) ^ ((1 - s) / 2 - 1) * Set.indicator (Set.Ioi (1 : ℝ)) P.f_modif t)
          (Set.indicator (Set.Ioi (1 : ℝ)) fun t : ℝ ↦ (t : ℂ) ^ ((1 - s) / 2 - 1) * P.f_modif t)
          (Set.Ioi 0) := by
        intro t _
        by_cases ht1 : 1 < t <;> simp [ht1]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_fn,
        MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi zero_le_one)]
    have hm2 : mellin (fun t : ℝ ↦ g t⁻¹) (s' - 1 / 2) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s' - 1) * P.f_modif t := by
      have hL : (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s' - 1) * P.f_modif t) =
          ∫ t in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) 1)
              (fun u : ℝ ↦ (u : ℂ) ^ (s' - 1) * P.f_modif u) t := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, max_self]
      rw [hL]
      simp only [mellin, smul_eq_mul, g]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      change 0 < t at ht
      rcases lt_or_ge t 1 with ht1 | ht1
      · have hinv : t⁻¹ ∈ Set.Ioi (1 : ℝ) := (one_lt_inv₀ ht).mpr ht1
        have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
        rw [Set.indicator_of_mem hinv, Set.indicator_of_mem hmem, hfe t ht,
          Complex.ofReal_cpow ht.le]
        push_cast
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [← mul_assoc, ← Complex.cpow_add _ _ ht0]
        congr 2
        ring
      · have hinv : t⁻¹ ∉ Set.Ioi (1 : ℝ) := not_lt.mpr (inv_le_one_of_one_le₀ ht1)
        rw [Set.indicator_of_notMem hinv, Set.indicator_of_notMem (Set.notMem_Ioo_of_ge ht1),
          mul_zero]
    exact hm2.symm.trans (hcomp.trans hm1)
  have hIoi1 : ∀ t ∈ Set.Ioi (1 : ℝ),
      P.f_modif t = jacobiTheta (Complex.I * t) - 1 := fun t ht ↦ by
    simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_mem ht,
      Set.indicator_of_notMem (Set.notMem_Ioo_of_ge ht.le), add_zero]
    rw [jacobiTheta_it_eq t]
    simp [P, HurwitzZeta.hurwitzEvenFEPair]
  have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s' - 1) * P.f_modif t) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 - s) / 2 - 1) * P.f_modif t) (Set.Ioi 1) :=
    (mellinConvergent_of_isBigO_rpow P.hf_modif_int
      (by simpa using P.hf_modif_top _) (exists_gt ((1 - s) / 2).re).choose_spec
      ((P.isStrongFEPair_toStrongFEPair).hf_zero _)
      (exists_lt ((1 - s) / 2).re).choose_spec).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [hm_eq, hsplit, hIoo_eq, ← MeasureTheory.integral_add hint1 hint2,
    ← MeasureTheory.integral_div]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [hIoi1 t ht]
  ring

/-- At $s = 1$, $\Lambda_0(1) - 1 = \zeta(1)$ under Mathlib's $1/0 = 0$ convention. -/
theorem completedRiemannZeta_one_eq_sub_one :
    completedRiemannZeta₀ 1 - 1 = riemannZeta 1 := by
  rw [completedRiemannZeta₀_one, riemannZeta_one]
  ring

/-- **Punctured limit at $s = 1$** (Section 5, line 289):
$\lim_{s \to 1,\, s \ne 1} \left(\zeta(s) - \frac{\pi^{s/2}}{(s - 1)\Gamma(s/2)}\right) =
\Lambda_0(1) - 1 = \frac{1}{2}(\gamma - \log(4\pi))$. -/
theorem tendsto_riemannZeta_sub_pi_cpow_div_gamma :
    Tendsto (fun s : ℂ ↦
        riemannZeta s - (Real.pi : ℂ) ^ (s / 2) / ((s - 1) * Complex.Gamma (s / 2)))
      (𝓝[≠] 1) (𝓝 (completedRiemannZeta₀ 1 - 1)) := by
  rw [completedRiemannZeta_one_eq_sub_one, riemannZeta_one]
  refine ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_Gammaℝ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  have hpow : (Real.pi : ℂ) ^ (s / 2) = ((Real.pi : ℂ) ^ (-s / 2))⁻¹ := by
    rw [neg_div, cpow_neg, inv_inv]
  rw [Gammaℝ_def, hpow]
  field_simp

/-- **Exact value and nonvanishing of `riemannZeta 1`** (Section 5, lines 280 & 290):
$\zeta(1) = \frac{1}{2}(\gamma - \log(4\pi))$ and $\zeta(1) \ne 0$. -/
theorem riemannZeta_one_formula_and_nonzero :
    riemannZeta 1 = (Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 ∧
      riemannZeta 1 ≠ 0 := by
  refine ⟨?_, riemannZeta_one_ne_zero⟩
  rw [riemannZeta_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_log (by positivity)]

/-- **Tight numerical enclosure of `riemannZeta 1`** (Section 5, line 290, *"its actual value is
about $-0.98$"*): $-0.985 < \mathrm{Re}(\zeta(1)) < -0.9729$ (and $\mathrm{Im}(\zeta(1)) = 0$). -/
theorem riemannZeta_one_re_bounds :
    -0.985 < (riemannZeta 1).re ∧ (riemannZeta 1).re < -0.9729 ∧ (riemannZeta 1).im = 0 := by
  have hlog2_lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h5_lo : 1.6094379123 < Real.log 5 := Real.log_five_gt_d9
  have h5_hi : Real.log 5 < 1.6094379126 := Real.log_five_lt_d9
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog258 : Real.log (25 / 8 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    norm_num
  have hlog_pi_split : Real.log Real.pi = Real.log (25 / 8) + Real.log (Real.pi / (25 / 8)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have hlog_pi_lo : 1.14468 < Real.log Real.pi := by
    have h1 : Real.log (Real.pi / (25 / 8 : ℝ)) ≥ 1 - (25 / 8 : ℝ) / Real.pi := by
      have hpos : 0 < Real.pi / (25 / 8 : ℝ) := by positivity
      have h := Real.one_sub_inv_le_log_of_pos hpos
      rwa [inv_div] at h
    have h2 : (25 / 8 : ℝ) / Real.pi < (25 / 8 : ℝ) / 3.1415 := by
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
      linarith
    rw [hlog_pi_split, hlog258]
    linarith
  have hlog_pi_hi : Real.log Real.pi < 1.14475 := by
    have h1 : Real.log (Real.pi / (25 / 8 : ℝ)) ≤ Real.pi / (25 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [hlog_pi_split, hlog258]
    linarith
  have hlog4pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    norm_num
  have hharm : (harmonic 64 : ℝ) =
      (623171679694215690971693339 : ℝ) / 131362987122535807501262400 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hγ_lo : (0.569 : ℝ) < Real.eulerMascheroniConstant := by
    have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 64
    have h65_hi : Real.log 65 < 4.1746 := by
      have h1 : Real.log (65 / 64 : ℝ) ≤ (65 / 64 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have hlog65 : Real.log (65 : ℝ) = Real.log 64 + Real.log (65 / 64) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [hlog65, h64]
      linarith
    have hseq : Real.eulerMascheroniSeq 64 > 0.569 := by
      rw [Real.eulerMascheroniSeq, hharm]
      rw [show ((64 : ℕ) : ℝ) + 1 = 65 by norm_num]
      linarith
    linarith
  have hγ_hi : Real.eulerMascheroniConstant < 0.58501 := by
    have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
    have hseq' : Real.eulerMascheroniSeq' 64 < 0.58501 := by
      have hdef : Real.eulerMascheroniSeq' 64 = (harmonic 64 : ℝ) - Real.log 64 := by
        simp [Real.eulerMascheroniSeq']
      rw [hdef, hharm, h64]
      linarith
    linarith
  have hz : (riemannZeta 1).re = (Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 := by
    rw [riemannZeta_one_formula_and_nonzero.1]
    norm_cast
  have him : (riemannZeta 1).im = 0 := by
    rw [riemannZeta_one_formula_and_nonzero.1]
    simp
  exact ⟨by linarith, by linarith, him⟩

end ThreeStepConstructionAndZetaOne

section Line283ErratumCounterexample

/-- For every $t > 0$, $(\mathrm{Re}(\theta(i t)) - 1) \ge 2 e^{-\pi t}$ via the $n = 0$ term of
`hasSum_nat_jacobiTheta`. -/
theorem jacobiTheta_it_sub_one_re_ge {t : ℝ} (ht : 0 < t) :
    2 * Real.exp (-Real.pi * t) ≤ (jacobiTheta (Complex.I * t)).re - 1 := by
  have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have hs := hasSum_nat_jacobiTheta hτ
  have hsum : HasSum (fun n : ℕ ↦ (Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 *
      (Complex.I * t))).re) (((jacobiTheta (Complex.I * t) - 1) / 2).re) := by
    have hlin := Complex.reCLM.hasSum hs
    simpa using hlin
  have hterm : ∀ n : ℕ, (Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 *
      (Complex.I * t))).re = Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) := by
    intro n
    have hexp : Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * t) =
        ((-Real.pi * ((n : ℝ) + 1) ^ 2 * t : ℝ) : ℂ) := by
      push_cast
      calc
        (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ)) =
            (Real.pi : ℂ) * (Complex.I * Complex.I) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) := by ring
        _ = (Real.pi : ℂ) * (-1) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) := by rw [← sq, Complex.I_sq]
        _ = -Real.pi * ((n : ℂ) + 1) ^ 2 * (t : ℂ) := by ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  simp_rw [hterm] at hsum
  have h0 : Real.exp (-Real.pi * t) ≤ ((jacobiTheta (Complex.I * t) - 1) / 2).re := by
    have hle := hsum.summable.le_tsum 0 fun n _ ↦ (Real.exp_pos _).le
    rw [← hsum.tsum_eq]
    simpa using hle
  have hre : ((jacobiTheta (Complex.I * t) - 1) / 2).re =
      ((jacobiTheta (Complex.I * t)).re - 1) / 2 := by
    simp
  linarith

/-- Integrability on $(1, \infty)$ of the verbatim line-283 real integrand
$(t^{1/2} + 1) \frac{\mathrm{Re}(\theta(it)) - 1}{2}$. -/
theorem integrableOn_errata_real :
    IntegrableOn (fun t : ℝ ↦ (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2))
      (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun t : ℝ ↦
      (2 / (1 - Real.exp (-Real.pi))) * t * Real.exp (-Real.pi * t)) (Set.Ioi 1) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := Real.pi)
      (by norm_num) zero_lt_one Real.pi_pos).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have h' : IntegrableOn (fun t : ℝ ↦
        (2 / (1 - Real.exp (-Real.pi))) * (t ^ (1 : ℝ) * Real.exp (-Real.pi * t ^ (1 : ℝ))))
        (Set.Ioi 1) := h.const_mul (2 / (1 - Real.exp (-Real.pi)))
    refine IntegrableOn.congr_fun h' (fun t _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_one, mul_assoc]
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦
        (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2)) (Set.Ioi 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add continuousOn_const
      · refine ((ContinuousOn.sub ?_ continuousOn_const).div_const 2)
        refine continuous_re.comp_continuousOn fun t ht ↦ ?_
        have hτ : 0 < (Complex.I * (t : ℂ)).im := by
          simpa using zero_lt_one.trans (Set.mem_Ioi.mp ht)
        have hcomp : ContinuousAt (fun r : ℝ ↦ jacobiTheta (Complex.I * (r : ℂ))) t :=
          ContinuousAt.comp (g := jacobiTheta) (f := fun r : ℝ ↦ Complex.I * (r : ℂ))
            (continuousAt_jacobiTheta hτ)
            (continuous_const.mul Complex.continuous_ofReal).continuousAt
        exact hcomp.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht0
    have hbd := norm_jacobiTheta_sub_one_le hτ
    simp only [Complex.I_mul_im, Complex.ofReal_re] at hbd
    have hexp_le : Real.exp (-Real.pi * t) ≤ Real.exp (-Real.pi) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hden_pos : 0 < 1 - Real.exp (-Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
    have hden_le : 1 - Real.exp (-Real.pi) ≤ 1 - Real.exp (-Real.pi * t) := by linarith
    have hnorm_re : |((jacobiTheta (Complex.I * t)).re - 1) / 2| ≤
        (1 / (1 - Real.exp (-Real.pi))) * Real.exp (-Real.pi * t) := by
      have h1 : |((jacobiTheta (Complex.I * t)).re - 1) / 2| ≤
          ‖jacobiTheta (Complex.I * t) - 1‖ / 2 := by
        rw [abs_div, abs_two]
        gcongr
        simpa using Complex.abs_re_le_norm (jacobiTheta (Complex.I * t) - 1)
      have h2 : ‖jacobiTheta (Complex.I * t) - 1‖ / 2 ≤
          (1 / (1 - Real.exp (-Real.pi * t))) * Real.exp (-Real.pi * t) :=
        calc ‖jacobiTheta (Complex.I * t) - 1‖ / 2
            ≤ (2 / (1 - Real.exp (-Real.pi * t)) * Real.exp (-Real.pi * t)) / 2 :=
              div_le_div_of_nonneg_right hbd (by norm_num : (0 : ℝ) ≤ 2)
          _ = (1 / (1 - Real.exp (-Real.pi * t))) * Real.exp (-Real.pi * t) := by ring
      have h3 : 1 / (1 - Real.exp (-Real.pi * t)) ≤ 1 / (1 - Real.exp (-Real.pi)) :=
        one_div_le_one_div_of_le hden_pos hden_le
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
    have hsqrt_le : t ^ (1 / 2 : ℝ) + 1 ≤ 2 * t := by
      have hle : t ^ (1 / 2 : ℝ) ≤ t :=
        calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
          _ = t := Real.rpow_one t
      linarith
    have hpos_lhs : 0 ≤ t ^ (1 / 2 : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_lhs]
    have hmul : (t ^ (1 / 2 : ℝ) + 1) * |((jacobiTheta (Complex.I * t)).re - 1) / 2| ≤
        (2 * t) * ((1 / (1 - Real.exp (-Real.pi))) * Real.exp (-Real.pi * t)) :=
      mul_le_mul hsqrt_le hnorm_re (abs_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    ring

/-- Exact upper bound `(completedRiemannZeta₀ 1).re < 0.0271` needed to separate the true value of
`completedRiemannZeta₀ 1` from the verbatim line-283 integral. -/
theorem completedRiemannZeta0_one_re_lt :
    (completedRiemannZeta₀ 1).re < 0.0271 := by
  have h1 : completedRiemannZeta₀ 1 = riemannZeta 1 + 1 := by
    rw [← completedRiemannZeta_one_eq_sub_one]
    ring
  rw [h1, add_re, one_re]
  linarith [riemannZeta_one_re_bounds.2.1]

/-- **Section 5 Erratum Counterexample (real form)** (`lean_zeta_func.tex` line 283):
the verbatim formula without the Haar factor $1/t$ yields a strictly larger real integral at
$s = 1$:
$$\mathrm{Re}(\Lambda_0(1)) < 0.0271 < 0.0275 < \int_1^\infty (t^{1/2} + 1)
  \frac{\mathrm{Re}(\theta(i t)) - 1}{2}\,\mathrm{d}t.$$ -/
theorem errata_line283_real_integral_ne :
    (completedRiemannZeta₀ 1).re <
      ∫ t in Set.Ioi (1 : ℝ),
        (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2) := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-Real.pi * t)) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * t * Real.exp (-Real.pi * t)) (Set.Ioi 1) := by
      have h0 := ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := Real.pi)
        (by norm_num) zero_lt_one Real.pi_pos).mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul
        (2 : ℝ)
      refine IntegrableOn.congr_fun h0 (fun t _ ↦ ?_) measurableSet_Ioi
      simp [Real.rpow_one, mul_assoc]
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [Real.exp_pos (-Real.pi * t)]
  have hval_exp : (∫ t in Set.Ioi (1 : ℝ), 2 * Real.exp (-Real.pi * t)) =
      2 / Real.pi * Real.exp (-Real.pi) := by
    have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(2 / Real.pi) * Real.exp (-Real.pi * x))
          (2 * Real.exp (-Real.pi * t)) t := by
      intro t _
      have hd := ((hasDerivAt_id' t).const_mul (-Real.pi)).exp.const_mul (-(2 / Real.pi))
      convert hd using 1
      field_simp [Real.pi_ne_zero]
    have htend : Tendsto (fun x : ℝ ↦ -(2 / Real.pi) * Real.exp (-Real.pi * x)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-Real.pi * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
      simpa using hexp0.const_mul (-(2 / Real.pi))
    have hcont : ContinuousAt (fun x : ℝ ↦ -(2 / Real.pi) * Real.exp (-Real.pi * x)) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ -(2 / Real.pi) * Real.exp (-Real.pi * x)).continuousAt
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      hcont.continuousWithinAt hderiv hexp_int htend
    simpa [mul_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hint
  have hmono : (∫ t in Set.Ioi (1 : ℝ), 2 * Real.exp (-Real.pi * t)) ≤
      ∫ t in Set.Ioi (1 : ℝ),
        (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2) := by
    refine MeasureTheory.setIntegral_mono_on hexp_int integrableOn_errata_real measurableSet_Ioi
      fun t ht ↦ ?_
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hre := jacobiTheta_it_sub_one_re_ge ht0
    have hsq : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1.le (by norm_num)
    have h2 : 2 ≤ t ^ (1 / 2 : ℝ) + 1 := by linarith
    have hhalf_nonneg : 0 ≤ ((jacobiTheta (Complex.I * t)).re - 1) / 2 :=
      le_trans (Real.exp_pos (-Real.pi * t)).le (by linarith)
    calc
      2 * Real.exp (-Real.pi * t) ≤ 2 * (((jacobiTheta (Complex.I * t)).re - 1) / 2) := by
        linarith
      _ ≤ (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2) :=
        mul_le_mul_of_nonneg_right h2 hhalf_nonneg
  have hexp_neg_pi : 0.0432 < Real.exp (-Real.pi) := by
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 : Real.exp (-Real.pi) > Real.exp (-3.1416) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-3.1416) = Real.exp (-1) ^ 3 * Real.exp (-0.1416) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
    have he1 : 0.36787944116 < Real.exp (-1) := Real.exp_neg_one_gt_d9
    have he_small : Real.exp 0.1416 ≤ 1.1522 := by
      have hb := Real.exp_bound' (x := (0.1416 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have he_neg_small : (1 / 1.1522 : ℝ) ≤ Real.exp (-0.1416) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      exact he_small
    have hpow : (0.36787944116 : ℝ) ^ 3 < Real.exp (-1) ^ 3 := by gcongr
    have hprod : (0.36787944116 : ℝ) ^ 3 * (1 / 1.1522) < Real.exp (-3.1416) := by
      rw [h2]
      exact mul_lt_mul hpow he_neg_small (by positivity) (by positivity)
    linarith [show (0.0432 : ℝ) < (0.36787944116 : ℝ) ^ 3 * (1 / 1.1522) by norm_num]
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hdiv : (2 / 3.1416 : ℝ) * 0.0432 < 2 / Real.pi * Real.exp (-Real.pi) := by
    have h2pi : 2 / (3.1416 : ℝ) < 2 / Real.pi :=
      div_lt_div_of_pos_left zero_lt_two Real.pi_pos hpi_hi
    exact mul_lt_mul'' h2pi hexp_neg_pi (by positivity) (by positivity)
  have hnum : (0.0275 : ℝ) < (2 / 3.1416 : ℝ) * 0.0432 := by norm_num
  linarith [completedRiemannZeta0_one_re_lt, hval_exp, hmono, hdiv, hnum]

/-- **Section 5 Erratum Counterexample (complex verbatim form)** (`lean_zeta_func.tex` line 283):
the verbatim complex-valued integral on line 283 at $s = 1$ (without the Haar factor $1/t$) is
not equal to `completedRiemannZeta₀ 1`. -/
theorem errata_line283_complex_integral_ne :
    (∫ t in Set.Ioi (1 : ℝ),
        ((t : ℂ) ^ ((1 : ℂ) / 2) + (t : ℂ) ^ ((1 - (1 : ℂ)) / 2)) *
          ((jacobiTheta (Complex.I * t) - 1) / 2)) ≠
      completedRiemannZeta₀ 1 := by
  intro heq
  have hre := congrArg Complex.re heq
  have hf_eq : Set.EqOn
      (fun t : ℝ ↦ ((t : ℂ) ^ ((1 : ℂ) / 2) + (t : ℂ) ^ ((1 - (1 : ℂ)) / 2)) *
        ((jacobiTheta (Complex.I * t) - 1) / 2))
      (fun t : ℝ ↦ (((t ^ (1 / 2 : ℝ) + 1) *
        (((jacobiTheta (Complex.I * t)).re - 1) / 2) : ℝ) : ℂ))
      (Set.Ioi 1) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
    have htheta : jacobiTheta (Complex.I * t) = ((jacobiTheta (Complex.I * t)).re : ℂ) := by
      have hj := jacobiTheta_it_eq t
      rw [hj]
      simp [HurwitzZeta.hurwitzEvenFEPair]
    have hpow : (t : ℂ) ^ ((1 : ℂ) / 2) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]
      push_cast
      rfl
    have hzero : (t : ℂ) ^ ((1 - (1 : ℂ)) / 2) = 1 := by simp
    dsimp only
    conv_lhs => rw [hpow, hzero, htheta]
    push_cast
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_complex_ofReal,
    Complex.ofReal_re] at hre
  exact (errata_line283_real_integral_ne).ne hre.symm

end Line283ErratumCounterexample

end Arxiv250300959
